module

public import MeanPowerResidue.Characters

@[expose] public section

/-!
# The sawtooth functional for complex-valued functions

`LamC` is `Lam` for functions `ℤ → ℂ`, with the same inflation, dilation and evenness properties, and
`LamC d (↑g) = ↑(Lam d g)` for rational `g` (`LamC_cast`).
-/

open Finset

namespace MeanPowerResidue

theorem range_splitC (n : ℕ) (hn : 0 < n) (F : ℕ → ℂ) :
    ∑ b ∈ range n, F b = F 0 + ∑ b ∈ Ico 1 n, F b := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]

/-- The sawtooth functional `LamC d g = -(1/d) ∑_{0<b<d} g(b) (b - d/2)`. -/
noncomputable def LamC (d : ℕ) (g : ℤ → ℂ) : ℂ := -(∑ b ∈ Ico 1 d, g b * ((b : ℂ) - d / 2)) / d

theorem LamC_congr {d : ℕ} {g h : ℤ → ℂ} (hgh : ∀ b : ℕ, 0 < b → b < d → g b = h b) :
    LamC d g = LamC d h := by
  unfold LamC
  congr 2
  apply sum_congr rfl
  intro b hb
  rw [mem_Ico] at hb
  rw [hgh b (by omega) hb.2]

theorem LamC_add (d : ℕ) (g h : ℤ → ℂ) : LamC d (fun b => g b + h b) = LamC d g + LamC d h := by
  unfold LamC
  rw [← add_div, ← neg_add, ← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intros
  ring

theorem LamC_smul (d : ℕ) (c : ℂ) (g : ℤ → ℂ) : LamC d (fun b => c * g b) = c * LamC d g := by
  unfold LamC
  have : ∑ b ∈ Ico 1 d, c * g b * ((b : ℂ) - d / 2) = c * ∑ b ∈ Ico 1 d, g b * ((b : ℂ) - d / 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [this]
  ring

theorem LamC_sub (d : ℕ) (g h : ℤ → ℂ) : LamC d (fun b => g b - h b) = LamC d g - LamC d h := by
  have := LamC_add d g (fun b => (-1) * h b)
  rw [LamC_smul] at this
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  exact this

theorem LamC_zero (d : ℕ) : LamC d (fun _ => 0) = 0 := by
  simp [LamC]

theorem LamC_sum {ι : Type*} (s : Finset ι) (d : ℕ) (g : ι → ℤ → ℂ) :
    LamC d (fun b => ∑ i ∈ s, g i b) = ∑ i ∈ s, LamC d (g i) := by
  unfold LamC
  simp only [sum_mul]
  rw [sum_comm, ← sum_neg_distrib, sum_div]

/-- `LamC` over a full period. -/
theorem LamC_eq_range {d : ℕ} (hd : 0 < d) (g : ℤ → ℂ) :
    LamC d g = -(∑ b ∈ range d, (b : ℂ) * g b) / d + ((∑ b ∈ range d, g b) - g 0) / 2 := by
  have h1 := range_splitC d hd (fun b => (b : ℂ) * g b)
  have h2 := range_splitC d hd (fun b => g b)
  simp only [Nat.cast_zero, zero_mul, zero_add] at h1 h2
  have h3 : ∑ b ∈ Ico 1 d, g b * ((b : ℂ) - d / 2) =
      ∑ b ∈ Ico 1 d, (b : ℂ) * g b - d / 2 * ∑ b ∈ Ico 1 d, g b := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  have hdQ : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold LamC
  rw [h3, h1, h2]
  field_simp
  ring

theorem periodic_natC {m : ℕ} {g : ℤ → ℂ} (hg : ∀ b, g (b + m) = g b) (t : ℕ) (b : ℤ) :
    g (b + m * t) = g b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show b + (m : ℤ) * ((t + 1 : ℕ) : ℤ) = (b + m * t) + m by push_cast; ring, hg, ih]

/-- Block sums of a periodic function. -/
theorem sum_range_periodicC {m : ℕ} {g : ℤ → ℂ} (hg : ∀ b, g (b + m) = g b) (t : ℕ) :
    ∑ b ∈ range (m * t), g b = t * ∑ b ∈ range m, g b ∧
      ∑ b ∈ range (m * t), (b : ℂ) * g b =
        t * ∑ b ∈ range m, (b : ℂ) * g b + m * (t * (t - 1) / 2) * ∑ b ∈ range m, g b := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hshift : ∀ x : ℕ, g ((m * t + x : ℕ) : ℤ) = g x := by
      intro x
      rw [show ((m * t + x : ℕ) : ℤ) = (x : ℤ) + m * t by push_cast; ring, periodic_natC hg]
    rw [show m * (t + 1) = m * t + m by ring, sum_range_add, sum_range_add, ih.1, ih.2]
    simp only [hshift]
    constructor
    · push_cast
      ring
    · have : ∑ x ∈ range m, ((m * t + x : ℕ) : ℂ) * g x =
          (m * t : ℂ) * ∑ x ∈ range m, g x + ∑ x ∈ range m, (x : ℂ) * g x := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intros
        push_cast
        ring
      rw [this]
      push_cast
      ring

/-- **Inflation**: a function periodic modulo `m` has the same `LamC` at level `m t`. -/
theorem LamC_inflate {m t : ℕ} (hm : 0 < m) (ht : 0 < t) {g : ℤ → ℂ}
    (hg : ∀ b, g (b + m) = g b) : LamC (m * t) g = LamC m g := by
  have hmQ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have htQ : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [LamC_eq_range (Nat.mul_pos hm ht), LamC_eq_range hm, (sum_range_periodicC hg t).1,
    (sum_range_periodicC hg t).2]
  push_cast
  field_simp
  ring

/-- **Dilation**: `LamC (q m) ([q ∣ b] g(b/q)) = LamC m g`. -/
theorem LamC_dilate {q m : ℕ} (hq : 0 < q) (g : ℤ → ℂ) :
    LamC (q * m) (fun b => if (q : ℤ) ∣ b then g (b / q) else 0) = LamC m g := by
  have hqQ : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have himg : (Ico 1 m).image (fun c => q * c) ⊆ Ico 1 (q * m) := by
    intro b hb
    simp only [mem_image, mem_Ico] at hb ⊢
    obtain ⟨c, hc, rfl⟩ := hb
    constructor
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hq.ne' (by omega))
    · exact Nat.mul_lt_mul_of_pos_left hc.2 hq
  have hzero : ∀ b ∈ Ico 1 (q * m), b ∉ (Ico 1 m).image (fun c => q * c) →
      (if (q : ℤ) ∣ (b : ℤ) then g ((b : ℤ) / q) else 0) * ((b : ℂ) - ↑(q * m) / 2) = 0 := by
    intro b hb hnot
    rw [mem_Ico] at hb
    rw [ite_eq_right (fun h => ?_), zero_mul]
    obtain ⟨c, hc⟩ : q ∣ b := by exact_mod_cast h
    apply hnot
    rw [mem_image]
    refine ⟨c, ?_, hc.symm⟩
    rw [mem_Ico]
    constructor
    · rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, mul_zero] at hc; omega
      · exact h0
    · rw [hc] at hb
      exact Nat.lt_of_mul_lt_mul_left hb.2
  unfold LamC
  rw [← sum_subset himg hzero, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hq h)]
  have : ∀ c ∈ Ico 1 m, (if (q : ℤ) ∣ ((q * c : ℕ) : ℤ) then g (((q * c : ℕ) : ℤ) / q) else 0) *
      (((q * c : ℕ) : ℂ) - ↑(q * m) / 2) = q * (g c * ((c : ℂ) - m / 2)) := by
    intro c _
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [ite_eq_left (by push_cast; exact dvd_mul_right _ _)]
    push_cast
    rw [Int.mul_ediv_cancel_left _ hq0]
    ring
  rw [sum_congr rfl this, ← mul_sum, Nat.cast_mul, neg_div, neg_div,
    mul_div_mul_left _ _ hqQ]

/-- **Even functions**: `LamC m g = 0` if `g` is periodic modulo `m` and even. -/
theorem LamC_even {m : ℕ} {g : ℤ → ℂ} (hg : ∀ b, g (b + m) = g b) (he : ∀ b, g (-b) = g b) :
    LamC m g = 0 := by
  have h := sum_Ico_reflect (fun x => g x * ((x : ℂ) - m / 2)) 1 (show m ≤ m + 1 by omega)
  simp only [show m + 1 - m = 1 by omega, show m + 1 - 1 = m by omega] at h
  have h2 : ∑ b ∈ Ico 1 m, g ((m - b : ℕ) : ℤ) * (((m - b : ℕ) : ℂ) - m / 2) =
      -∑ b ∈ Ico 1 m, g b * ((b : ℂ) - m / 2) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b hb
    rw [mem_Ico] at hb
    have : g ((m - b : ℕ) : ℤ) = g b := by
      rw [show ((m - b : ℕ) : ℤ) = -(b : ℤ) + m by push_cast [Nat.cast_sub hb.2.le]; ring, hg, he]
    rw [this]
    push_cast [Nat.cast_sub hb.2.le]
    ring
  unfold LamC
  rw [h2] at h
  have : ∑ b ∈ Ico 1 m, g b * ((b : ℂ) - m / 2) = 0 := by linear_combination (-1 / 2 : ℂ) * h
  rw [this]
  simp

theorem LamC_cast (d : ℕ) (g : ℤ → ℚ) : LamC d (fun b => (g b : ℂ)) = (Lam d g : ℂ) := by
  unfold LamC Lam
  push_cast
  rfl

end MeanPowerResidue
