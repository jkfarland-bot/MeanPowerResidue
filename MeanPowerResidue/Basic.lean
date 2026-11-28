module

public import Mathlib

@[expose] public section

/-!
# Definitions and the root count

For an exponent `e` and a modulus `n`:
* `cnt e n a = #{x : ZMod n | x ^ e = a}`, the number of `e`-th roots of `a` modulo `n`;
* `S e n = (1/n) ∑_{k<n} (k^e mod n)`, the mean `e`-th power residue;
* `s e n = #{k < n : n ∣ k^e}`;
* `defect e n = (n - s e n)/2 - S e n`.

`cnt e n` is multiplicative in `n` (Chinese remainder theorem) and depends only on `a` modulo `n`, and
`n · defect e n = -∑_{0<b<n} cnt e n b (b - n/2)`.
-/

open Finset

namespace MeanPowerResidue

/-- The number of `e`-th roots of `a` modulo `n`. -/
noncomputable def cnt (e n : ℕ) (a : ℤ) : ℕ := Nat.card {x : ZMod n // x ^ e = (a : ZMod n)}

/-- The mean `e`-th power residue `S e n = (1/n) ∑_{k<n} (k^e mod n)`. -/
def S (e n : ℕ) : ℚ := (∑ k ∈ range n, ((k ^ e % n : ℕ) : ℚ)) / n

/-- `s e n = #{k < n : n ∣ k^e}`. -/
def s (e n : ℕ) : ℕ := #{k ∈ range n | n ∣ k ^ e}

/-- The defect `(n - s e n)/2 - S e n`. -/
def defect (e n : ℕ) : ℚ := ((n : ℚ) - s e n) / 2 - S e n

theorem cnt_one (e : ℕ) (a : ℤ) : cnt e 1 a = 1 := by
  unfold cnt
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨0, Subsingleton.elim _ _⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩

theorem cnt_mul (e : ℕ) {m n : ℕ} (h : m.Coprime n) (a : ℤ) :
    cnt e (m * n) a = cnt e m a * cnt e n a := by
  unfold cnt
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let E := ZMod.chineseRemainder h
  refine ((E.toEquiv.subtypeEquiv (q := fun y : ZMod m × ZMod n => y ^ e = (a : ZMod m × ZMod n))
    (fun x => ?_)).trans (Equiv.subtypeEquivRight (fun y => ?_))).trans Equiv.subtypeProdEquivProd
  · show x ^ e = (a : ZMod (m * n)) ↔ (E x) ^ e = (a : ZMod m × ZMod n)
    rw [← map_pow, ← map_intCast E]
    exact E.injective.eq_iff.symm
  · show y ^ e = (a : ZMod m × ZMod n) ↔ y.1 ^ e = (a : ZMod m) ∧ y.2 ^ e = (a : ZMod n)
    rw [Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_intCast, Prod.snd_intCast]

/-- `cnt e n a` depends only on `a` modulo `n`. -/
theorem cnt_congr (e : ℕ) {n : ℕ} {a b : ℤ} (h : (n : ℤ) ∣ a - b) : cnt e n a = cnt e n b := by
  unfold cnt
  rw [(ZMod.intCast_eq_intCast_iff_dvd_sub b a n).2 h]

/-- For odd `e`, `x ↦ -x` matches the roots of `a` with those of `-a`. -/
theorem cnt_neg (e : ℕ) (he : Odd e) (n : ℕ) (a : ℤ) : cnt e n (-a) = cnt e n a := by
  unfold cnt
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨-x.1, by rw [he.neg_pow, x.2]; push_cast; ring⟩
      invFun := fun x => ⟨-x.1, by rw [he.neg_pow, x.2]; push_cast; ring⟩
      left_inv := fun x => Subtype.ext (neg_neg _)
      right_inv := fun x => Subtype.ext (neg_neg _) }

/-- The count as a count of `k < n`. -/
theorem cnt_eq_card (e n b : ℕ) (hn : 0 < n) (hb : b < n) :
    cnt e n b = #{k ∈ range n | k ^ e % n = b} := by
  unfold cnt
  have : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    have h : ((x.val ^ e : ℕ) : ZMod n) = ((b : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      simpa using hx
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb] at h
    exact h
  · intro x _ y _ h
    exact ZMod.val_injective n h
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    refine ⟨(k : ZMod n), ?_, ZMod.val_natCast_of_lt hk.1⟩
    simp only [mem_filter, mem_univ, true_and]
    have h : ((k ^ e : ℕ) : ZMod n) = ((b : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff', hk.2, Nat.mod_eq_of_lt hb]
    push_cast at h
    simpa using h

/-- The number of `k < n` with `k^e ≡ b (mod n)`, as a rational number. -/
def cR (e n b : ℕ) : ℚ := (#{k ∈ range n | k ^ e % n = b} : ℚ)

theorem S_mul (e n : ℕ) (hn : 0 < n) :
    S e n * n = ∑ b ∈ range n, (b : ℚ) * cR e n b := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold S
  rw [div_mul_cancel₀ _ hnQ]
  have h := sum_fiberwise_of_maps_to' (s := range n) (t := range n) (g := fun k => k ^ e % n)
    (fun k _ => mem_range.2 (Nat.mod_lt _ hn)) (fun b => (b : ℚ))
  rw [← h]
  apply sum_congr rfl
  intro b _
  rw [sum_const, nsmul_eq_mul, mul_comm, cR]

theorem sum_card_fibers (e n : ℕ) (hn : 0 < n) : ∑ b ∈ range n, cR e n b = n := by
  have h := card_eq_sum_card_fiberwise (s := range n) (t := range n) (f := fun k => k ^ e % n)
    (fun k _ => mem_range.2 (Nat.mod_lt _ hn))
  rw [card_range] at h
  unfold cR
  exact_mod_cast h.symm

theorem s_eq_cR (e n : ℕ) : (s e n : ℚ) = cR e n 0 := by
  simp only [s, cR, Nat.dvd_iff_mod_eq_zero]

theorem range_split (n : ℕ) (hn : 0 < n) (F : ℕ → ℚ) :
    ∑ b ∈ range n, F b = F 0 + ∑ b ∈ Ico 1 n, F b := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]

/-- `n · defect e n = -∑_{0<b<n} c(b) (b - n/2)`. -/
theorem defect_mul (e n : ℕ) (hn0 : 0 < n) :
    n * defect e n = -∑ b ∈ Ico 1 n, cR e n b * ((b : ℚ) - n / 2) := by
  have hS := S_mul e n hn0
  have hT := sum_card_fibers e n hn0
  rw [range_split n hn0] at hS hT
  simp only [Nat.cast_zero, zero_mul, zero_add] at hS
  unfold defect
  rw [s_eq_cR]
  have hT' : ∑ b ∈ Ico 1 n, cR e n b = n - cR e n 0 := by linarith
  calc (n : ℚ) * ((n - cR e n 0) / 2 - S e n)
      = (n / 2) * (∑ b ∈ Ico 1 n, cR e n b) - S e n * n := by rw [hT']; ring
    _ = (n / 2) * (∑ b ∈ Ico 1 n, cR e n b) - ∑ b ∈ Ico 1 n, (b : ℚ) * cR e n b := by rw [hS]
    _ = -∑ b ∈ Ico 1 n, cR e n b * ((b : ℚ) - n / 2) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
        apply sum_congr rfl
        intro b _
        ring

end MeanPowerResidue
