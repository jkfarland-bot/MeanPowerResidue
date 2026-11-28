module

public import MeanPowerResidue.Eval

@[expose] public section

/-!
# The local form as a sum over levels and characters

For a prime `p`, `e ≥ 1` and `k ≥ 1`,

`phi e (p^k) b = ∑_{c ≤ k} ∑_{χ mod p^c} ∑_{a ≤ k} αL c χ a · [p^a ∣ b] χ(b / p^a)`

(`phi_eq_sum_levels`), where the coefficients `αL` are:
* at `c = 0` (the trivial character modulo `1`): the coefficients of `T_k`, that is, at `a = k` and `a = k - 1`;
* at `c ≥ 1`: `p^((e-1)(k-c)/e)` at `a = k - c` if `χ` is primitive, `χ^e = 1` and `e ∣ k - c`, and
  `0` otherwise.
-/

open Finset Classical

namespace MeanPowerResidue

variable (e : ℕ) (p : ℕ) (k : ℕ)

/-- The local coefficients. -/
noncomputable def αL (c : ℕ) (χ : DirichletCharacter ℂ (p ^ c)) (a : ℕ) : ℂ :=
  if c = 0 then
    (if (k - 1) % e = 0 then 0 else
      if a = k then (p : ℂ) ^ (k - (k - 1) / e - 1) else
      if a = k - 1 then -(p : ℂ) ^ (k - (k - 1) / e - 2) else 0)
  else if χ.IsPrimitive ∧ χ ^ e = 1 ∧ e ∣ k - c ∧ a = k - c then
    (p : ℂ) ^ ((e - 1) * ((k - c) / e)) else 0

/-- `[p^a ∣ b] χ(b / p^a)` for a character modulo `p^c`. -/
noncomputable def locL {c : ℕ} (χ : DirichletCharacter ℂ (p ^ c)) (a : ℕ) (b : ℤ) : ℂ :=
  if (p : ℤ) ^ a ∣ b then χ ((b / (p : ℤ) ^ a : ℤ) : ZMod (p ^ c)) else 0

variable [hp : Fact p.Prime]

/-- The sum of the primitive characters of level `p^c` (`c ≥ 1`) with `χ^e = 1`, at any integer. -/
theorem U_eq_sum_primitive' (he : 1 ≤ e) {c : ℕ} (hc : 1 ≤ c) (y : ℤ) :
    (U e p c y : ℂ) = ∑ χ : DirichletCharacter ℂ (p ^ c),
      (if χ.IsPrimitive ∧ χ ^ e = 1 then χ y else 0) := by
  classical
  rw [← sum_filter]
  by_cases hy : (p : ℤ) ∣ y
  · rw [U_of_dvd e p hy, Int.cast_zero]
    symm
    apply sum_eq_zero
    intro χ _
    apply MulChar.map_nonunit
    intro hu
    have hc0 : p ∣ p ^ c := dvd_pow_self p (by omega)
    have h2 := hu.map (ZMod.castHom hc0 (ZMod p))
    rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd y p).2 hy] at h2
    exact not_isUnit_zero h2
  · convert U_eq_sum_primitive e p he hc hy using 2

theorem ej_le {e j k : ℕ} (hj : j < (k - 1) / e + 1) : e * j ≤ k - 1 := by
  have := Nat.mul_le_of_le_div e j (k - 1) (by omega)
  rwa [Nat.mul_comm] at this

/-- The character part at level `p^c`. -/
noncomputable def Hc (b : ℤ) (c : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ (p ^ c),
    if χ.IsPrimitive ∧ χ ^ e = 1 ∧ e ∣ k - c then
      (p : ℂ) ^ ((e - 1) * ((k - c) / e)) * locL p χ (k - c) b else 0

theorem αL_pos {c : ℕ} (hc : c ≠ 0) (χ : DirichletCharacter ℂ (p ^ c)) (a : ℕ) :
    αL e p k c χ a = if χ.IsPrimitive ∧ χ ^ e = 1 ∧ e ∣ k - c ∧ a = k - c then
      (p : ℂ) ^ ((e - 1) * ((k - c) / e)) else 0 := by
  unfold αL; rw [if_neg hc]; congr 1

theorem sum_a_char {c : ℕ} (hc : 1 ≤ c) (hck : c ≤ k) (χ : DirichletCharacter ℂ (p ^ c)) (b : ℤ) :
    ∑ a ∈ range (k + 1), αL e p k c χ a * locL p χ a b =
      if χ.IsPrimitive ∧ χ ^ e = 1 ∧ e ∣ k - c then
        (p : ℂ) ^ ((e - 1) * ((k - c) / e)) * locL p χ (k - c) b else 0 := by
  simp only [αL_pos e p k (show c ≠ 0 by omega)]
  by_cases h : χ.IsPrimitive ∧ χ ^ e = 1 ∧ e ∣ k - c
  · rw [if_pos h, sum_eq_single (k - c)]
    · rw [if_pos ⟨h.1, h.2.1, h.2.2, rfl⟩]
    · intro a _ ha
      rw [if_neg (fun h' => ha h'.2.2.2), zero_mul]
    · intro h'; exact absurd (mem_range.2 (by omega)) h'
  · rw [if_neg h]
    apply sum_eq_zero
    intro a _
    rw [if_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩), zero_mul]

theorem card_level_one : ∀ (g : DirichletCharacter ℂ (p ^ 0) → ℂ), (∀ χ, g χ = g 1) →
    ∑ χ : DirichletCharacter ℂ (p ^ 0), g χ = g 1 := by
  intro g hg
  have : NeZero (p ^ 0) := ⟨by simp⟩
  have hcard : Fintype.card (DirichletCharacter ℂ (p ^ 0)) = 1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      pow_zero, Nat.totient_one]
  rw [sum_congr rfl (fun χ _ => hg χ), sum_const, card_univ, hcard, one_smul]

theorem locL_level_zero (χ : DirichletCharacter ℂ (p ^ 0)) (a : ℕ) (b : ℤ) :
    locL p χ a b = (ind p a b : ℂ) := by
  unfold locL ind
  have h1 : ∀ x : ZMod (p ^ 0), χ x = 1 := by
    intro x
    have : x = 1 := Subsingleton.elim (h := by rw [pow_zero]; infer_instance) _ _
    rw [this, map_one]
  split_ifs
  · rw [h1]; simp
  · simp

/-- **The local form as a sum over levels and characters.** -/
theorem phi_eq_sum_levels (he : 1 ≤ e) (hk : 1 ≤ k) (b : ℤ) :
    (phi e (p ^ k) b : ℂ) = ∑ c ∈ range (k + 1), ∑ χ : DirichletCharacter ℂ (p ^ c),
      ∑ a ∈ range (k + 1), αL e p k c χ a * locL p χ a b := by
  rw [phi_prime_pow_eq_L e p he k hk, sum_range_succ']
  unfold L
  push_cast
  congr 1
  · -- the levels `c ≥ 1`
    have hR : ∀ c ∈ range k, ∑ χ : DirichletCharacter ℂ (p ^ (c + 1)),
        ∑ a ∈ range (k + 1), αL e p k (c + 1) χ a * locL p χ a b = Hc e p k b (c + 1) := by
      intro c hc
      unfold Hc
      apply sum_congr rfl
      intro χ _
      exact sum_a_char e p k (by omega) (by rw [mem_range] at hc; omega) χ b
    rw [sum_congr rfl hR]
    have hL : ∀ j ∈ range ((k - 1) / e + 1), (p : ℂ) ^ ((e - 1) * j) *
        (if (p : ℤ) ^ (e * j) ∣ b then ((U e p (k - e * j) (b / (p : ℤ) ^ (e * j)) : ℤ) : ℂ) else 0) =
        Hc e p k b (k - e * j) := by
      intro j hj
      have hej : e * j ≤ k - 1 := by
        rw [mem_range] at hj
        have := ej_le (e := e) hj
        linarith [this, Nat.mul_comm e j]
      unfold Hc
      rw [show k - (k - e * j) = e * j by omega, Nat.mul_div_cancel_left _ (by omega)]
      split_ifs with hd
      · rw [U_eq_sum_primitive' e p he (by omega), mul_sum]
        apply sum_congr rfl
        intro χ _
        unfold locL
        rw [if_pos hd]
        by_cases h1 : χ.IsPrimitive ∧ χ ^ e = 1
        · rw [if_pos h1, if_pos ⟨h1.1, h1.2, dvd_mul_right e j⟩]
        · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), mul_zero]
      · rw [mul_zero]
        symm
        apply sum_eq_zero
        intro χ _
        unfold locL
        rw [if_neg hd]
        split_ifs <;> simp
    have hL' := sum_congr rfl hL
    push_cast at hL'
    rw [hL']
    -- reindex `j ↦ c = k - e j - 1`
    have hz : ∀ c ∈ range k, ¬ e ∣ k - (c + 1) → Hc e p k b (c + 1) = 0 := by
      intro c _ hc
      unfold Hc
      apply sum_eq_zero
      intro χ _
      rw [if_neg (fun h => hc h.2.2)]
    rw [← sum_filter_of_ne (p := fun c => e ∣ k - (c + 1))
      (fun c hc h0 => by_contra fun h => h0 (hz c hc h))]
    apply sum_nbij' (fun j => k - e * j - 1) (fun c => (k - (c + 1)) / e)
    · intro j hj
      simp only [mem_coe, mem_range, mem_filter] at hj ⊢
      have := ej_le (e := e) hj
      refine ⟨by omega, ?_⟩
      rw [show k - (k - e * j - 1 + 1) = e * j by omega]
      exact dvd_mul_right e j
    · intro c hc
      simp only [mem_coe, mem_range, mem_filter] at hc ⊢
      have := Nat.div_le_div_right (c := e) (show k - (c + 1) ≤ k - 1 by omega)
      omega
    · intro j hj
      simp only [mem_coe, mem_range] at hj
      have := ej_le (e := e) hj
      rw [show k - (k - e * j - 1 + 1) = e * j by omega, Nat.mul_div_cancel_left _ (by omega)]
    · intro c hc
      simp only [mem_coe, mem_range, mem_filter] at hc
      obtain ⟨t, ht⟩ := hc.2
      rw [ht, Nat.mul_div_cancel_left _ (by omega)]
      omega
    · intro j hj
      simp only [mem_coe, mem_range] at hj
      have := ej_le (e := e) hj
      rw [show k - e * j - 1 + 1 = k - e * j by omega]
  · -- the trivial level `c = 0`: the term `T`
    rw [card_level_one p _ (fun χ => by
      apply sum_congr rfl; intro a _; rw [locL_level_zero, locL_level_zero]; rfl)]
    simp only [locL_level_zero]
    unfold αL T
    simp only [if_true]
    split_ifs with h0
    · simp
    · have hne : k ≠ k - 1 := by omega
      rw [sum_eq_add_of_mem k (k - 1) (mem_range.2 (by omega)) (mem_range.2 (by omega)) hne]
      · rw [if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
        push_cast
        ring
      · intro a _ ha
        rw [if_neg (fun h => ha.1 h), if_neg (fun h => ha.2 h), zero_mul]

end MeanPowerResidue
