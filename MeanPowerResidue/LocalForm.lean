module

public import MeanPowerResidue.Local

@[expose] public section

/-!
# The local form of `phi` at a prime power

For a prime `p`, `e ≥ 1` and `k ≥ 1`,

`phi e (p^k) b = ∑_{0 ≤ j ≤ (k-1)/e} p^((e-1)j) [p^(ej) ∣ b] U_(k-ej)(b / p^(ej)) + T_k(b)`,

where `U_c(b) = [p ∤ b] (cnt e (p^c) b - cnt e (p^(c-1)) b)` is the unit part at level `p^c`, and
`T_k = 0` if `k ≡ 1 (mod e)`, otherwise `T_k(b) = p^(k-j-1) [p^k ∣ b] - p^(k-j-2) [p^(k-1) ∣ b]` with
`j = (k-1)/e` (`phi_prime_pow_eq_L`). The characters enter only through `U` (module `Characters`).
-/

open Finset

namespace MeanPowerResidue

variable (e : ℕ) (p : ℕ) [hp : Fact p.Prime]

theorem phi_prime_pow_succ (k : ℕ) (b : ℤ) :
    phi e (p ^ (k + 1)) b = cnt e (p ^ (k + 1)) b - cnt e (p ^ k) b := by
  have h1 := cnt_eq_sum_phi e (pow_ne_zero (k + 1) hp.out.ne_zero) b
  have h2 := cnt_eq_sum_phi e (pow_ne_zero k hp.out.ne_zero) b
  rw [Nat.sum_divisors_prime_pow hp.out] at h1 h2
  rw [sum_range_succ] at h1
  rw [h1, h2]
  ring

theorem phi_prime_pow (k : ℕ) (hk : 1 ≤ k) (b : ℤ) :
    phi e (p ^ k) b = cnt e (p ^ k) b - cnt e (p ^ (k - 1)) b := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [phi_prime_pow_succ, Nat.add_sub_cancel]

/-- The unit part of the root count at level `p^c`. -/
noncomputable def U (c : ℕ) (b : ℤ) : ℤ :=
  if (p : ℤ) ∣ b then 0 else (cnt e (p ^ c) b : ℤ) - cnt e (p ^ (c - 1)) b

/-- The indicator `[p^a ∣ b]`. -/
def ind (a : ℕ) (b : ℤ) : ℤ := if (p : ℤ) ^ a ∣ b then 1 else 0

/-- The non-unit ("trivial character") part `T_k`. -/
def T (k : ℕ) (b : ℤ) : ℤ :=
  if (k - 1) % e = 0 then 0 else
    (p : ℤ) ^ (k - (k - 1) / e - 1) * ind p k b - (p : ℤ) ^ (k - (k - 1) / e - 2) * ind p (k - 1) b

/-- The local form. -/
noncomputable def L (k : ℕ) (b : ℤ) : ℤ :=
  (∑ j ∈ range ((k - 1) / e + 1), (p : ℤ) ^ ((e - 1) * j) *
      (if (p : ℤ) ^ (e * j) ∣ b then U e p (k - e * j) (b / (p : ℤ) ^ (e * j)) else 0)) + T e p k b

/-! ### The recursion -/

theorem phi_dilate (he : 1 ≤ e) (k : ℕ) (hk : 1 ≤ k) (b : ℤ) :
    phi e (p ^ (k + e)) ((p : ℤ) ^ e * b) = (p : ℤ) ^ (e - 1) * phi e (p ^ k) b := by
  rw [phi_prime_pow e p (k + e) (by omega), phi_prime_pow e p k hk,
    show k + e - 1 = (k - 1) + e by omega, cnt_dilate e p he, cnt_dilate e p he]
  push_cast
  ring

theorem U_of_dvd {c : ℕ} {b : ℤ} (h : (p : ℤ) ∣ b) : U e p c b = 0 := by
  simp [U, h]

theorem ind_mul_pow (a : ℕ) (b : ℤ) : ind p (a + e) ((p : ℤ) ^ e * b) = ind p a b := by
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold ind
  simp only [show (p : ℤ) ^ (a + e) = p ^ e * p ^ a by ring, mul_dvd_mul_iff_left (pow_ne_zero e hpZ0)]

theorem T_dilate (he : 1 ≤ e) (k : ℕ) (hk : 1 ≤ k) (b : ℤ) :
    T e p (k + e) ((p : ℤ) ^ e * b) = (p : ℤ) ^ (e - 1) * T e p k b := by
  have h1 : (k + e - 1) % e = (k - 1) % e := by
    rw [show k + e - 1 = (k - 1) + e * 1 by omega, Nat.add_mul_mod_self_left]
  have h2 : (k + e - 1) / e = (k - 1) / e + 1 := by
    rw [show k + e - 1 = (k - 1) + e * 1 by omega, Nat.add_mul_div_left _ _ (by omega)]
  have hj : (k - 1) / e ≤ k - 1 := Nat.div_le_self _ _
  unfold T
  rw [h1, h2]
  split_ifs with h
  · ring
  · have hr : 2 ≤ k - e * ((k - 1) / e) := by
      have := Nat.div_add_mod (k - 1) e
      have : (k - 1) % e ≠ 0 := h
      omega
    rw [show k + e - 1 = (k - 1) + e by omega, ind_mul_pow e p, ind_mul_pow e p,
      show k + e - ((k - 1) / e + 1) - 1 = (k - (k - 1) / e - 1) + (e - 1) by
        have : e * ((k - 1) / e) ≥ (k - 1) / e := Nat.le_mul_of_pos_left _ (by omega)
        omega,
      show k + e - ((k - 1) / e + 1) - 2 = (k - (k - 1) / e - 2) + (e - 1) by
        have : e * ((k - 1) / e) ≥ (k - 1) / e := Nat.le_mul_of_pos_left _ (by omega)
        omega]
    ring

theorem L_dilate (he : 1 ≤ e) (k : ℕ) (hk : 1 ≤ k) (b : ℤ) :
    L e p (k + e) ((p : ℤ) ^ e * b) = (p : ℤ) ^ (e - 1) * L e p k b := by
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h2 : (k + e - 1) / e = (k - 1) / e + 1 := by
    rw [show k + e - 1 = (k - 1) + e * 1 by omega, Nat.add_mul_div_left _ _ (by omega)]
  unfold L
  rw [T_dilate e p he k hk, h2, sum_range_succ', mul_add, mul_sum]
  have hj0 : (p : ℤ) ^ ((e - 1) * 0) *
      (if (p : ℤ) ^ (e * 0) ∣ (p : ℤ) ^ e * b then
        U e p (k + e - e * 0) ((p : ℤ) ^ e * b / (p : ℤ) ^ (e * 0)) else 0) = 0 := by
    simp only [mul_zero, pow_zero, one_mul, one_dvd, ite_true, Nat.sub_zero, Int.ediv_one]
    exact U_of_dvd e p (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) b)
  rw [hj0, add_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  have hdvd : (p : ℤ) ^ (e * (j + 1)) ∣ (p : ℤ) ^ e * b ↔ (p : ℤ) ^ (e * j) ∣ b := by
    rw [show (p : ℤ) ^ (e * (j + 1)) = p ^ e * p ^ (e * j) by ring,
      mul_dvd_mul_iff_left (pow_ne_zero e hpZ0)]
  by_cases hb : (p : ℤ) ^ (e * j) ∣ b
  · rw [if_pos (hdvd.2 hb), if_pos hb,
      show (p : ℤ) ^ (e * (j + 1)) = p ^ e * p ^ (e * j) by ring,
      Int.mul_ediv_mul_of_pos _ _ (pow_pos (by exact_mod_cast hp.out.pos : (0 : ℤ) < p) e),
      show k + e - e * (j + 1) = k - e * j by rw [Nat.mul_succ]; omega,
      show (e - 1) * (j + 1) = (e - 1) * j + (e - 1) by ring, pow_add]
    ring
  · rw [if_neg (fun h => hb (hdvd.1 h)), if_neg hb]
    ring

/-! ### Base cases -/

/-- An exact valuation below `m`. -/
theorem exists_val {m : ℕ} {b : ℤ} (hm : ¬ (p : ℤ) ^ m ∣ b) :
    ∃ v, v < m ∧ (p : ℤ) ^ v ∣ b ∧ ¬ (p : ℤ) ^ (v + 1) ∣ b := by
  induction m with
  | zero => simp at hm
  | succ m ih =>
    by_cases h : (p : ℤ) ^ m ∣ b
    · exact ⟨m, by omega, h, hm⟩
    · obtain ⟨v, hv, h1, h2⟩ := ih h
      exact ⟨v, by omega, h1, h2⟩

/-- `cnt e (p^a) b = 0` for `a ≥ m` if `p ∣ b`, `p^m ∤ b` and `m ≤ e`. -/
theorem cnt_eq_zero_of_not_dvd {m a : ℕ} (hme : m ≤ e) (hma : m ≤ a) {b : ℤ} (hb : (p : ℤ) ∣ b)
    (hm : ¬ (p : ℤ) ^ m ∣ b) : cnt e (p ^ a) b = 0 := by
  obtain ⟨v, hv, h1, h2⟩ := exists_val p hm
  have hv1 : 1 ≤ v := by
    by_contra h0
    have : v = 0 := by omega
    subst this
    exact h2 (by simpa using hb)
  exact cnt_eq_zero_of_val e p hv1 (by omega) (by omega) h1 h2

theorem sum_tail_zero (k : ℕ) {b : ℤ} (hb : ¬ (p : ℤ) ^ e ∣ b) (he : 1 ≤ e) :
    ∑ j ∈ range ((k - 1) / e + 1), (p : ℤ) ^ ((e - 1) * j) *
      (if (p : ℤ) ^ (e * j) ∣ b then U e p (k - e * j) (b / (p : ℤ) ^ (e * j)) else 0) =
      if (p : ℤ) ∣ b then 0 else U e p k b := by
  rw [sum_range_succ']
  rw [sum_eq_zero (fun j _ => by
    rw [if_neg (fun h => hb ((pow_dvd_pow _ (by nlinarith)).trans h)), mul_zero])]
  simp only [mul_zero, pow_zero, one_mul, one_dvd, if_true, Nat.sub_zero, Int.ediv_one, zero_add]
  split_ifs with h
  · exact U_of_dvd e p h
  · rfl

/-- **The local form** `phi e (p^k) = L e p k` for `e ≥ 1`, `k ≥ 1`. -/
theorem phi_prime_pow_eq_L (he : 1 ≤ e) (k : ℕ) (hk : 1 ≤ k) (b : ℤ) :
    phi e (p ^ k) b = L e p k b := by
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
  by_cases hrec : (p : ℤ) ^ e ∣ b ∧ e < k
  · obtain ⟨⟨b', rfl⟩, hek⟩ := hrec
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + e := ⟨k - e, by omega⟩
    rw [phi_dilate e p he k' (by omega), L_dilate e p he k' (by omega), ih k' (by omega) (by omega)]
  · rw [phi_prime_pow e p k hk]
    by_cases hpb : (p : ℤ) ∣ b
    · -- `p ∣ b`: only `T` survives on the right
      have hsum : ∑ j ∈ range ((k - 1) / e + 1), (p : ℤ) ^ ((e - 1) * j) *
          (if (p : ℤ) ^ (e * j) ∣ b then U e p (k - e * j) (b / (p : ℤ) ^ (e * j)) else 0) = 0 := by
        by_cases hk' : k ≤ e
        · rw [show (k - 1) / e = 0 from Nat.div_eq_of_lt (by omega)]
          simp [U_of_dvd e p hpb]
        · have hb : ¬ (p : ℤ) ^ e ∣ b := fun h => hrec ⟨h, by omega⟩
          rw [sum_tail_zero e p k hb he, if_pos hpb]
      unfold L
      rw [hsum, zero_add]
      by_cases hk' : k ≤ e
      · have hj : (k - 1) / e = 0 := Nat.div_eq_of_lt (by omega)
        unfold T ind
        rw [hj]
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · obtain rfl : k = 1 := by omega
          simp only [Nat.sub_self, Nat.zero_mod, if_true, pow_zero]
          rw [cnt_of_dvd_small e p le_rfl he (by simpa using hpb), cnt_one]
          simp
        · rw [if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          simp only [Nat.sub_zero]
          by_cases h1 : (p : ℤ) ^ k ∣ b
          · rw [if_pos h1, if_pos ((pow_dvd_pow _ (by omega)).trans h1),
              cnt_of_dvd_small e p (by omega) hk' h1,
              cnt_of_dvd_small e p (by omega) (by omega) ((pow_dvd_pow _ (by omega)).trans h1)]
            push_cast
            rw [show k - 1 - 1 = k - 2 by omega]
            ring
          · rw [if_neg h1, cnt_eq_zero_of_not_dvd e p hk' le_rfl hpb h1]
            by_cases h2 : (p : ℤ) ^ (k - 1) ∣ b
            · rw [if_pos h2, cnt_of_dvd_small e p (by omega) (by omega) h2]
              push_cast
              rw [show k - 1 - 1 = k - 2 by omega]
              ring
            · rw [if_neg h2, cnt_eq_zero_of_not_dvd e p (by omega) le_rfl hpb h2]
              simp
      · -- `k > e` and `p^e ∤ b`: both counts vanish, and so does `T`
        have hb : ¬ (p : ℤ) ^ e ∣ b := fun h => hrec ⟨h, by omega⟩
        rw [cnt_eq_zero_of_not_dvd e p le_rfl (by omega) hpb hb,
          cnt_eq_zero_of_not_dvd e p le_rfl (by omega) hpb hb]
        unfold T ind
        rw [if_neg (fun h => hb ((pow_dvd_pow _ (by omega)).trans h)),
          if_neg (fun h => hb ((pow_dvd_pow _ (by omega)).trans h))]
        simp
    · -- `p ∤ b`: only the unit part survives
      have hb : ¬ (p : ℤ) ^ e ∣ b := fun h => hpb ((dvd_pow_self (p : ℤ) (by omega)).trans h)
      unfold L
      rw [sum_tail_zero e p k hb he, if_neg hpb]
      have hT : T e p k b = 0 := by
        unfold T ind
        split_ifs with h0 h1 h2 h2
        · rfl
        · exact absurd ((dvd_pow_self (p : ℤ) (by omega)).trans h1) hpb
        · exact absurd ((dvd_pow_self (p : ℤ) (by omega)).trans h1) hpb
        · exfalso
          have : k - 1 ≠ 0 := by
            intro h3; rw [h3, Nat.zero_mod] at h0; exact h0 rfl
          exact hpb ((dvd_pow_self (p : ℤ) this).trans h2)
        · ring
      rw [hT, add_zero]
      unfold U
      rw [if_neg hpb]

end MeanPowerResidue
