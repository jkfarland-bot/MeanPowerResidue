module

public import MeanPowerResidue.Phi

@[expose] public section

/-!
# `e`-th roots modulo prime powers

For a prime `p` and `e ≥ 1`:
* (A) `cnt e (p^(i+e)) (p^e b) = p^(e-1) · cnt e (p^i) b` (`cnt_dilate`);
* (B) if `p^v ∥ b` with `1 ≤ v < e` and `v < m`, then `cnt e (p^m) b = 0` (`cnt_eq_zero_of_val`);
* (C) `cnt e (p^k) b = p^(k-1)` when `1 ≤ k ≤ e` and `p^k ∣ b` (`cnt_of_dvd_small`).
-/

open Finset

namespace MeanPowerResidue

/-- The count `cnt e N b` as a count of `x < N`. -/
theorem cnt_eq_card_range (e : ℕ) {N : ℕ} (hN : N ≠ 0) (b : ℤ) :
    cnt e N b = #{x ∈ range N | (N : ℤ) ∣ ((x : ℕ) : ℤ) ^ e - b} := by
  have : NeZero N := ⟨hN⟩
  unfold cnt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx.symm
  · intro x _ y _ h
    exact ZMod.val_injective N h
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    refine ⟨(k : ZMod N), ?_, ZMod.val_natCast_of_lt hk.1⟩
    simp only [mem_filter, mem_univ, true_and]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 hk.2
    push_cast at this
    exact this.symm

/-- Counting a property that is periodic modulo `M` over `k` periods. -/
theorem card_filter_range_mul {M : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ y, P (y + M) ↔ P y) (k : ℕ) :
    #{y ∈ range (k * M) | P y} = k * #{y ∈ range M | P y} := by
  have hPk : ∀ t y, P (t * M + y) ↔ P y := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro y
      rw [show (t + 1) * M + y = (t * M + y) + M by ring, hP, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_filter, card_filter] at *
    rw [show (k + 1) * M = k * M + M by ring, sum_range_add, ih, add_mul, one_mul]
    congr 1
    apply sum_congr rfl
    intro y _
    simp only [hPk]

variable (e : ℕ) (p : ℕ) [hp : Fact p.Prime]

theorem prime_dvd_of_dvd_pow_sub {e : ℕ} (he : 1 ≤ e) {m : ℕ} (hm : 1 ≤ m) {x b : ℤ}
    (hb : (p : ℤ) ∣ b) (h : (p : ℤ) ^ m ∣ x ^ e - b) : (p : ℤ) ∣ x := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h1 : (p : ℤ) ∣ x ^ e - b := (dvd_pow_self (p : ℤ) (by omega)).trans h
  have h2 : (p : ℤ) ∣ x ^ e := by simpa using dvd_add h1 hb
  exact hpZ.dvd_of_dvd_pow h2

/-- **(A) Dilation**: `cnt e (p^(i+e)) (p^e b) = p^(e-1) · cnt e (p^i) b`, for `e ≥ 1`. -/
theorem cnt_dilate (he : 1 ≤ e) (i : ℕ) (b : ℤ) :
    cnt e (p ^ (i + e)) (p ^ e * b) = p ^ (e - 1) * cnt e (p ^ i) b := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  rw [cnt_eq_card_range e (pow_ne_zero _ hp0), cnt_eq_card_range e (pow_ne_zero _ hp0)]
  have hkey : ∀ y : ℤ, ((p : ℤ) * y) ^ e - p ^ e * b = p ^ e * (y ^ e - b) := by
    intro y; ring
  have hpow : (p : ℤ) ^ (i + e) = p ^ e * p ^ i := by ring
  have step1 : #{x ∈ range (p ^ (i + e)) | ((p ^ (i + e) : ℕ) : ℤ) ∣ ((x : ℕ) : ℤ) ^ e - p ^ e * b} =
      #{y ∈ range (p ^ (i + e - 1)) | ((p ^ i : ℕ) : ℤ) ∣ ((y : ℕ) : ℤ) ^ e - b} := by
    symm
    apply card_bij (fun y _ => p * y)
    · intro y hy
      simp only [mem_filter, mem_range] at hy ⊢
      refine ⟨?_, ?_⟩
      · rw [show i + e = (i + e - 1) + 1 by omega, pow_succ']
        exact Nat.mul_lt_mul_of_pos_left hy.1 hp.out.pos
      · push_cast at hy ⊢
        rw [hkey, hpow]
        exact mul_dvd_mul_left _ hy.2
    · intro a _ c _ h
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos h
    · intro x hx
      simp only [mem_filter, mem_range] at hx
      push_cast at hx
      have h1 : (p : ℤ) ∣ (x : ℤ) :=
        prime_dvd_of_dvd_pow_sub p he (m := i + e) (by omega)
          (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) b) hx.2
      have h2 : p ∣ x := by exact_mod_cast h1
      obtain ⟨y, rfl⟩ := h2
      refine ⟨y, ?_, rfl⟩
      simp only [mem_filter, mem_range]
      refine ⟨?_, ?_⟩
      · have := hx.1
        rw [show i + e = (i + e - 1) + 1 by omega, pow_succ'] at this
        exact Nat.lt_of_mul_lt_mul_left this
      · have h3 := hx.2
        push_cast at h3 ⊢
        rw [hkey, hpow] at h3
        exact (mul_dvd_mul_iff_left (pow_ne_zero e hpZ0)).1 h3
  rw [step1, show p ^ (i + e - 1) = p ^ (e - 1) * p ^ i by rw [← pow_add]; congr 1; omega,
    card_filter_range_mul]
  intro y
  push_cast
  have : ((y : ℤ) + p ^ i) ^ e - b - ((y : ℤ) ^ e - b) = ((y : ℤ) + p ^ i) ^ e - (y : ℤ) ^ e := by ring
  constructor
  · intro h
    have h2 : ((p : ℤ) ^ i) ∣ ((y : ℤ) + p ^ i) ^ e - (y : ℤ) ^ e :=
      by simpa using sub_dvd_pow_sub_pow ((y : ℤ) + p ^ i) (y : ℤ) e
    have := dvd_sub h h2
    rwa [show ((y : ℤ) + p ^ i) ^ e - b - (((y : ℤ) + p ^ i) ^ e - (y : ℤ) ^ e) = (y : ℤ) ^ e - b by
      ring] at this
  · intro h
    have h2 : ((p : ℤ) ^ i) ∣ ((y : ℤ) + p ^ i) ^ e - (y : ℤ) ^ e :=
      by simpa using sub_dvd_pow_sub_pow ((y : ℤ) + p ^ i) (y : ℤ) e
    have := dvd_add h h2
    rwa [show (y : ℤ) ^ e - b + (((y : ℤ) + p ^ i) ^ e - (y : ℤ) ^ e) = ((y : ℤ) + p ^ i) ^ e - b by
      ring] at this

/-- **(C)** For `1 ≤ k ≤ e` and `p^k ∣ b`, `cnt e (p^k) b = p^(k-1)`: the roots are the multiples of `p`. -/
theorem cnt_of_dvd_small {k : ℕ} (hk1 : 1 ≤ k) (hke : k ≤ e) {b : ℤ} (hb : (p : ℤ) ^ k ∣ b) :
    cnt e (p ^ k) b = p ^ (k - 1) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rw [cnt_eq_card_range e (pow_ne_zero _ hp0)]
  have hiff : ∀ x : ℕ, ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) ^ e - b ↔ p ∣ x := by
    intro x
    push_cast
    constructor
    · intro h
      exact_mod_cast prime_dvd_of_dvd_pow_sub p (e := e) (by omega) hk1
        ((dvd_pow_self (p : ℤ) (by omega)).trans hb) h
    · rintro ⟨y, rfl⟩
      have : (p : ℤ) ^ k ∣ ((p * y : ℕ) : ℤ) ^ e := by
        push_cast
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ hke) _
      exact dvd_sub this hb
  simp only [hiff]
  rw [show p ^ k = p ^ (k - 1) * p by rw [← pow_succ]; congr 1; omega, card_filter_range_mul]
  · have : ({y ∈ range p | p ∣ y} : Finset ℕ) = {0} := by
      ext y
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl
        exact ⟨hp.out.pos, dvd_zero _⟩
    rw [this, card_singleton, mul_one]
  · intro y
    exact Nat.dvd_add_self_right

/-- **(B)** If `p^v ∥ b` with `1 ≤ v < e` and `v < m`, there are no `e`-th roots of `b` modulo `p^m`. -/
theorem cnt_eq_zero_of_val {v m : ℕ} (hv1 : 1 ≤ v) (hve : v < e) (hvm : v < m) {b : ℤ}
    (h1 : (p : ℤ) ^ v ∣ b) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ b) : cnt e (p ^ m) b = 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [cnt_eq_card_range e (pow_ne_zero _ hp0), card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  apply h2
  push_cast at hx
  have hpx : (p : ℤ) ∣ (x : ℤ) :=
    prime_dvd_of_dvd_pow_sub p (e := e) (by omega) (m := m) (by omega)
      ((dvd_pow_self (p : ℤ) (by omega)).trans h1) hx
  have h3 : (p : ℤ) ^ (v + 1) ∣ (x : ℤ) ^ e :=
    (pow_dvd_pow _ (by omega : v + 1 ≤ e)).trans (pow_dvd_pow_of_dvd hpx e)
  have h4 : (p : ℤ) ^ (v + 1) ∣ (x : ℤ) ^ e - b := (pow_dvd_pow _ (by omega : v + 1 ≤ m)).trans hx
  simpa using dvd_sub h3 h4

end MeanPowerResidue
