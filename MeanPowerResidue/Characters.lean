module

public import MeanPowerResidue.LocalForm

@[expose] public section

/-!
# Root counts as sums of characters

(D1) For `e ≥ 1`, `N ≥ 1` and a unit `u` modulo `N`, the number of `e`-th roots of `u` is
`∑_{χ mod N, χ^e = 1} χ(u)` (`card_roots_eq_sum_char`). The proof uses only the orthogonality of
Dirichlet characters.
-/

open Finset

namespace MeanPowerResidue

/-- A character sum over all residues equals the sum over units. -/
theorem sum_char_eq_sum_units {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    ∑ a : ZMod N, ψ a = ∑ g : (ZMod N)ˣ, ψ g := by
  classical
  rw [← Finset.sum_subset (s₁ := univ.map ⟨((↑) : (ZMod N)ˣ → ZMod N), Units.val_injective⟩)
    (subset_univ _) (fun a _ ha => ?_), sum_map]
  · rfl
  · apply MulChar.map_nonunit
    rintro ⟨g, rfl⟩
    exact ha (mem_map.2 ⟨g, mem_univ _, rfl⟩)

/-- Column orthogonality over the units. -/
theorem sum_units_char {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    ∑ g : (ZMod N)ˣ, ψ g = if ψ = 1 then (N.totient : ℂ) else 0 := by
  classical
  rw [← sum_char_eq_sum_units]
  split_ifs with h
  · subst h
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one h

/-- **(D1)** The number of `e`-th roots of a unit `u` modulo `N` is `∑_{χ^e = 1} χ(u)`. -/
theorem card_roots_eq_sum_char (e : ℕ) (he : 1 ≤ e) (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ((Nat.card {x : ZMod N // x ^ e = (u : ZMod N)} : ℕ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ N with χ ^ e = 1, χ u := by
  classical
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  -- the roots of a unit are units
  have hcard : Nat.card {x : ZMod N // x ^ e = (u : ZMod N)} =
      #{g : (ZMod N)ˣ | g ^ e = u} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    symm
    apply card_bij (i := fun (g : (ZMod N)ˣ) _ => (g : ZMod N))
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [← Units.val_pow_eq_pow_val, hg]
    · intro a _ b _ h
      exact Units.val_injective h
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have hxu : IsUnit x := by
        have : IsUnit (x ^ e) := hx ▸ u.isUnit
        exact (isUnit_pow_iff (by omega)).1 this
      refine ⟨hxu.unit, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      apply Units.val_injective
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hx]
  rw [hcard, ← mul_right_inj' hφ]
  -- `φ(N) [g^e = u] = ∑_χ χ(g^e)⁻¹ χ(u)`
  have hkey : ∀ g : (ZMod N)ˣ, (N.totient : ℂ) * (if g ^ e = u then 1 else 0) =
      ∑ χ : DirichletCharacter ℂ N, χ (((g ^ e : (ZMod N)ˣ) : ZMod N)⁻¹) * χ u := by
    intro g
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (g ^ e).isUnit]
    simp only [Units.val_inj]
    split_ifs <;> ring
  rw [card_filter, Nat.cast_sum, mul_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hkey]
  rw [sum_comm]
  -- inner sums over `g`
  have hinner : ∀ χ : DirichletCharacter ℂ N,
      ∑ g : (ZMod N)ˣ, χ (((g ^ e : (ZMod N)ˣ) : ZMod N)⁻¹) * χ u =
        χ u * (if χ ^ e = 1 then (N.totient : ℂ) else 0) := by
    intro χ
    rw [← sum_mul, mul_comm]
    congr 1
    have : ∀ g : (ZMod N)ˣ, χ (((g ^ e : (ZMod N)ˣ) : ZMod N)⁻¹) = (χ ^ e) ((g⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      intro g
      rw [MulChar.pow_apply' χ (by omega), ← map_pow, ← Units.val_pow_eq_pow_val, inv_pow,
        ZMod.inv_coe_unit]
    simp only [this]
    rw [Fintype.sum_bijective (fun g : (ZMod N)ˣ => g⁻¹) (inv_involutive (G := (ZMod N)ˣ)).bijective
      _ (fun g => (χ ^ e) (g : ZMod N)) (fun _ => rfl), sum_units_char]
  simp only [hinner, mul_ite, mul_zero, sum_ite, sum_const_zero, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro χ _
  ring

/-- (D1) for an integer argument coprime to the modulus. -/
theorem cnt_eq_sum_char (e : ℕ) (he : 1 ≤ e) (N : ℕ) [NeZero N] {u : ℤ} (hu : IsCoprime u N) :
    (cnt e N u : ℂ) = ∑ χ : DirichletCharacter ℂ N with χ ^ e = 1, χ u := by
  have h := card_roots_eq_sum_char e he N (ZMod.unitOfIsCoprime u hu)
  rw [ZMod.coe_unitOfIsCoprime] at h
  exact h

variable (e : ℕ) (p : ℕ) [hp : Fact p.Prime]

theorem isCoprime_pow_of_not_dvd {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (m : ℕ) :
    IsCoprime u ((p ^ m : ℕ) : ℤ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  push_cast
  exact ((hpZ.coprime_iff_not_dvd).2 hu).symm.pow_right

/-- A non-primitive character modulo `p^c` (`c ≥ 1`) factors through `p^(c-1)`. -/
theorem factorsThrough_of_not_isPrimitive {c : ℕ} (hc : 1 ≤ c) (χ : DirichletCharacter ℂ (p ^ c))
    (hχ : ¬ χ.IsPrimitive) : χ.FactorsThrough (p ^ (c - 1)) := by
  have : NeZero (p ^ c) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hdvd : p ^ (c - 1) ∣ p ^ c := pow_dvd_pow p (by omega)
  rw [← DirichletCharacter.mem_conductorSet_iff, χ.mem_conductorSet_iff_conductor_dvd hdvd]
  obtain ⟨a, ha, hfa⟩ := (Nat.dvd_prime_pow hp.out).1 χ.conductor_dvd_level
  have hac : a ≠ c := by
    intro h; apply hχ; rw [DirichletCharacter.isPrimitive_def, hfa, h]
  rw [hfa]
  exact pow_dvd_pow p (by omega)

open Classical in
/-- **(D2)** The unit part of the root count at level `p^c` (`c ≥ 1`) is the sum of the primitive
characters of level `p^c` with `χ^e = 1`. -/
theorem U_eq_sum_primitive (he : 1 ≤ e) {c : ℕ} (hc : 1 ≤ c) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    (U e p c u : ℂ) =
      ∑ χ : DirichletCharacter ℂ (p ^ c) with χ.IsPrimitive ∧ χ ^ e = 1, χ u := by
  classical
  have : NeZero (p ^ c) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ (c - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hdvd : p ^ (c - 1) ∣ p ^ c := pow_dvd_pow p (by omega)
  unfold U
  rw [if_neg hu]
  push_cast
  rw [cnt_eq_sum_char e he _ (isCoprime_pow_of_not_dvd p hu c),
    cnt_eq_sum_char e he _ (isCoprime_pow_of_not_dvd p hu (c - 1)), sub_eq_iff_eq_add']
  -- split the characters of level `p^c` into primitive and non-primitive ones
  rw [← sum_filter_add_sum_filter_not (univ.filter fun χ : DirichletCharacter ℂ (p ^ c) => χ ^ e = 1)
    (fun χ => χ.IsPrimitive), filter_filter, filter_filter, add_comm]
  congr 1
  · symm
    apply sum_bij (i := fun χ' _ => DirichletCharacter.changeLevel hdvd χ')
    · intro χ' hχ'
      simp only [mem_filter, mem_univ, true_and] at hχ' ⊢
      refine ⟨by rw [← map_pow, hχ', map_one], fun hprim => ?_⟩
      have h1 := DirichletCharacter.conductor_changeLevel (χ := χ') hdvd
      rw [DirichletCharacter.isPrimitive_def] at hprim
      have h2 : χ'.conductor ≤ p ^ (c - 1) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) χ'.conductor_dvd_level
      have h3 : p ^ (c - 1) < p ^ c := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    · intro a _ b _ h
      exact DirichletCharacter.changeLevel_injective hdvd h
    · intro χ hχ
      simp only [mem_filter, mem_univ, true_and] at hχ
      have hf := factorsThrough_of_not_isPrimitive p hc χ hχ.2
      refine ⟨hf.χ₀, ?_, hf.eq_changeLevel.symm⟩
      simp only [mem_filter, mem_univ, true_and]
      apply DirichletCharacter.changeLevel_injective hdvd
      rw [map_pow, ← hf.eq_changeLevel, hχ.1, map_one]
    · intro χ' _
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hdvd (isCoprime_pow_of_not_dvd p hu c)]
  · apply sum_congr (by ext χ; simp only [mem_filter, mem_univ, true_and]; exact and_comm)
      (fun _ _ => rfl)

end MeanPowerResidue
