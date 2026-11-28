module

public import MeanPowerResidue.Assembly

@[expose] public section

/-!
# The main theorem

For every exponent `e ≥ 1` and modulus `n ≥ 1`:

* **Theorem A** (`defect_eq_sum_G`): `(n - s_e(n))/2 - S_e(n) = ∑_{d ∣ n} G e d`.
* **Theorem B** (`G_closed_form`): with the choices `τ` of `Assembly`,

  `G e n = - ∑_τ [ψτ odd] B1 τ · ∏_{p ∣ n} W e τ p`,

  where `B1 τ = (1/fτ) ∑_{a < fτ} a ψτ(a)` is the first Bernoulli number of `ψτ`, and the local
  weights are (`k = v_p(n)`, `c = cτ p`, `z = ζτ p`, `j = (k-1)/e`):
  * `c = 0`: `0` if `k ≡ 1 (mod e)`, else `p^(k-j-1) z^k - p^(k-j-2) z^(k-1)`;
  * `c ≥ 1`: `p^((e-1)(k-c)/e) z^(k-c)` if `χτ p` is primitive, `(χτ p)^e = 1` and `e ∣ k - c`,
    else `0`.
-/

open Finset Classical

namespace MeanPowerResidue

/-- The first Bernoulli number `B1 τ = (1/f) ∑_{a < f} a ψτ(a)`. -/
noncomputable def B1 {n : ℕ} (τ : Choice n) : ℂ :=
  (∑ a ∈ range (fτ τ), (a : ℂ) * ψτ τ a) / fτ τ

/-- The local weight. -/
noncomputable def W (e : ℕ) {n : ℕ} (τ : Choice n) (p : ℕ) : ℂ :=
  let k := n.factorization p
  let c := cτ τ p
  let z := ζτ τ p
  if c = 0 then
    (if (k - 1) % e = 0 then 0 else
      (p : ℂ) ^ (k - (k - 1) / e - 1) * z ^ k - (p : ℂ) ^ (k - (k - 1) / e - 2) * z ^ (k - 1))
  else if (χτ τ p).IsPrimitive ∧ (χτ τ p) ^ e = 1 ∧ e ∣ k - c then
    (p : ℂ) ^ ((e - 1) * ((k - c) / e)) * z ^ (k - c) else 0

theorem Wraw_eq_W (e : ℕ) {n : ℕ} (τ : Choice n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    Wraw e τ p = W e τ p := by
  have hk : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
      (Nat.mem_primeFactors.1 hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  have hck := cτ_le τ hp
  unfold Wraw W αL
  simp only
  by_cases h0 : cτ τ p = 0
  · simp only [h0, if_true]
    split_ifs with h1
    · simp
    · have hne : n.factorization p ≠ n.factorization p - 1 := by omega
      rw [sum_eq_add_of_mem _ _ (mem_range.2 (by omega)) (mem_range.2 (by omega)) hne]
      · rw [if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
        ring
      · intro a _ ha
        rw [if_neg (fun h => ha.1 h), if_neg (fun h => ha.2 h), zero_mul]
  · simp only [h0, if_false]
    by_cases h : (χτ τ p).IsPrimitive ∧ (χτ τ p) ^ e = 1 ∧ e ∣ n.factorization p - cτ τ p
    · rw [if_pos h, sum_eq_single (n.factorization p - cτ τ p)]
      · rw [if_pos ⟨h.1, h.2.1, h.2.2, rfl⟩]
      · intro a _ ha
        rw [if_neg (fun h' => ha h'.2.2.2), zero_mul]
      · intro h'; exact absurd (mem_range.2 (by omega)) h'
    · rw [if_neg h]
      apply sum_eq_zero
      intro a _
      rw [if_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩), zero_mul]

/-! ### Parity of `ψτ` -/

theorem ψτ_mul_neg_one {n : ℕ} (τ : Choice n) (b : ℤ) : ψτ τ (-b) = ψτ τ (-1) * ψτ τ b := by
  unfold ψτ psiP
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [← map_mul]
  push_cast
  ring_nf

theorem ψτ_neg_one_sq {n : ℕ} (τ : Choice n) : ψτ τ (-1) ^ 2 = 1 := by
  unfold ψτ psiP
  rw [← prod_pow]
  apply prod_eq_one
  intro p _
  rw [← map_pow]
  push_cast
  simp

theorem fτ_pos {n : ℕ} (τ : Choice n) : 0 < fτ τ :=
  prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _)

theorem ψτ_periodic {n : ℕ} (τ : Choice n) (b : ℤ) : ψτ τ (b + fτ τ) = ψτ τ b :=
  psiP_periodic _ _ _ _ (fun p hp => dvd_prod_of_mem (fun p => p ^ cτ τ p) hp) b

/-- The sum of an odd periodic function over `0 < b < m` vanishes. -/
theorem sum_Ico_odd {m : ℕ} {g : ℤ → ℂ} (hg : ∀ b, g (b + m) = g b) (ho : ∀ b, g (-b) = -g b) :
    ∑ b ∈ Ico 1 m, g b = 0 := by
  have h := sum_Ico_reflect (fun x => g x) 1 (show m ≤ m + 1 by omega)
  simp only [show m + 1 - m = 1 by omega, show m + 1 - 1 = m by omega] at h
  have h2 : ∑ b ∈ Ico 1 m, g ((m - b : ℕ) : ℤ) = -∑ b ∈ Ico 1 m, g b := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b hb
    rw [mem_Ico] at hb
    rw [show ((m - b : ℕ) : ℤ) = -(b : ℤ) + m by push_cast [Nat.cast_sub hb.2.le]; ring, hg, ho]
  rw [h2] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- `LamC fτ ψτ` is `-B1 τ` for odd `ψτ` and `0` for even `ψτ`. -/
theorem LamC_ψτ {n : ℕ} (τ : Choice n) :
    LamC (fτ τ) (ψτ τ) = if ψτ τ (-1) = -1 then -B1 τ else 0 := by
  have hsq := ψτ_neg_one_sq τ
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  rcases mul_self_eq_one_iff.1 (show ψτ τ (-1) * ψτ τ (-1) = 1 by rw [← sq]; exact hsq) with h1 | h1
  · rw [if_neg (by rw [h1]; exact hne)]
    exact LamC_even (ψτ_periodic τ) (fun b => by rw [ψτ_mul_neg_one, h1, one_mul])
  · rw [if_pos h1, LamC_eq_range (fτ_pos τ), range_splitC _ (fτ_pos τ) (fun b => ψτ τ b),
      sum_Ico_odd (ψτ_periodic τ) (fun b => by rw [ψτ_mul_neg_one, h1, neg_one_mul])]
    unfold B1
    simp only [Nat.cast_zero]
    ring

/-- **Theorem B**: the closed form of `G e n` for every `e ≥ 1` and `n ≥ 1`. -/
theorem G_closed_form (e : ℕ) (he : 1 ≤ e) {n : ℕ} (hn : 0 < n) :
    (G e n : ℂ) = -∑ τ : Choice n,
      (if ψτ τ (-1) = -1 then B1 τ else 0) * ∏ p ∈ n.primeFactors, W e τ p := by
  rw [G_eq_sum_choice e he hn, ← sum_neg_distrib]
  apply sum_congr rfl
  intro τ _
  rw [LamC_ψτ, prod_congr rfl (fun p hp => Wraw_eq_W e τ hp)]
  split_ifs <;> ring

end MeanPowerResidue
