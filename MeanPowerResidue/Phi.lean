module

public import MeanPowerResidue.Lambda

@[expose] public section

/-!
# Möbius-inverted root counts and the divisor form (Theorem A)

`phi e d b = ∑_{m ∣ d} μ(d/m) cnt e m b`. It is multiplicative in `d`, periodic modulo `d`, and
`cnt e n = ∑_{d ∣ n} phi e d`. With `G e d = Lam d (phi e d ·)` this gives, for every exponent `e` and
every `n ≥ 1`, `defect e n = ∑_{d ∣ n} G e d` (`defect_eq_sum_G`), and `G e d = 0` for odd `e`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace MeanPowerResidue

/-- `cnt e · b` as a multiplicative arithmetic function. -/
noncomputable def cntAF (e : ℕ) (a : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (cnt e n a : ℤ), by simp⟩

theorem cntAF_apply (e : ℕ) (a : ℤ) {n : ℕ} (hn : n ≠ 0) : cntAF e a n = cnt e n a := by
  simp [cntAF, hn]

theorem isMultiplicative_cntAF (e : ℕ) (a : ℤ) : (cntAF e a).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn hmn => ?_⟩
  · rw [cntAF_apply e a one_ne_zero, cnt_one]; rfl
  · rw [cntAF_apply e a (mul_ne_zero hm hn), cntAF_apply e a hm, cntAF_apply e a hn,
      cnt_mul e hmn]
    push_cast; ring

/-- The Möbius-inverted counts. -/
noncomputable def phiAF (e : ℕ) (b : ℤ) : ArithmeticFunction ℤ := (μ : ArithmeticFunction ℤ) * cntAF e b

/-- `phi e d b = ∑_{m ∣ d} μ(d/m) cnt e m b`. -/
noncomputable def phi (e d : ℕ) (b : ℤ) : ℤ := phiAF e b d

theorem isMultiplicative_phiAF (e : ℕ) (b : ℤ) : (phiAF e b).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (isMultiplicative_cntAF e b)

theorem phi_one (e : ℕ) (b : ℤ) : phi e 1 b = 1 := (isMultiplicative_phiAF e b).map_one

theorem phi_mul (e : ℕ) {m n : ℕ} (h : m.Coprime n) (b : ℤ) :
    phi e (m * n) b = phi e m b * phi e n b :=
  (isMultiplicative_phiAF e b).map_mul_of_coprime h

theorem phiAF_mul_zeta (e : ℕ) (b : ℤ) : phiAF e b * (ζ : ArithmeticFunction ℤ) = cntAF e b := by
  rw [phiAF, mul_comm (μ : ArithmeticFunction ℤ), mul_assoc, moebius_mul_coe_zeta, mul_one]

/-- **Möbius inversion**: `cnt e n b = ∑_{d ∣ n} phi e d b`. -/
theorem cnt_eq_sum_phi (e : ℕ) {n : ℕ} (hn : n ≠ 0) (b : ℤ) :
    (cnt e n b : ℤ) = ∑ d ∈ n.divisors, phi e d b := by
  rw [← cntAF_apply e b hn, ← phiAF_mul_zeta, coe_mul_zeta_apply]
  rfl

/-- `phi e d b` is given by the Möbius sum over the divisors of `d`. -/
theorem phi_eq_sum (e d : ℕ) (b : ℤ) :
    phi e d b = ∑ x ∈ d.divisorsAntidiagonal, (μ x.1 : ℤ) * cntAF e b x.2 := by
  unfold phi phiAF
  rw [mul_apply]

/-- `phi e d b` depends only on `b` modulo `d`. -/
theorem phi_congr (e : ℕ) {d : ℕ} {b b' : ℤ} (h : (d : ℤ) ∣ b - b') : phi e d b = phi e d b' := by
  rw [phi_eq_sum, phi_eq_sum]
  apply sum_congr rfl
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hx2 : (x.2 : ℤ) ∣ (d : ℤ) := by
    rw [← hx.1]; push_cast; exact dvd_mul_left _ _
  simp only [cntAF, coe_mk]
  rw [cnt_congr e (hx2.trans h)]

theorem phi_add_mul (e d : ℕ) (b k : ℤ) : phi e d (b + d * k) = phi e d b :=
  phi_congr e ⟨k, by ring⟩

theorem phi_periodic (e d : ℕ) (b : ℤ) : (phi e d (b + d) : ℚ) = phi e d b := by
  have := phi_add_mul e d b 1
  rw [mul_one] at this
  rw [this]

/-- For odd `e`, `phi e d` is even. -/
theorem phi_neg_of_odd (e : ℕ) (he : Odd e) (d : ℕ) (b : ℤ) : phi e d (-b) = phi e d b := by
  rw [phi_eq_sum, phi_eq_sum]
  apply sum_congr rfl
  intro x _
  simp only [cntAF, coe_mk]
  rw [cnt_neg e he]

/-! ### Theorem A -/

/-- `defect e n` as a sawtooth sum of the root counts. -/
theorem defect_eq_Lam (e : ℕ) {n : ℕ} (hn : 0 < n) :
    defect e n = Lam n (fun b => (cnt e n b : ℚ)) := by
  have h := defect_mul e n hn
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Lam
  rw [eq_div_iff hnQ, mul_comm, h]
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [mem_Ico] at hb
  dsimp only
  rw [cR, cnt_eq_card e n b hn hb.2]

/-- The contribution of the divisor `d`: `G e d = Lam d (phi e d ·)`. -/
noncomputable def G (e d : ℕ) : ℚ := Lam d (fun b => (phi e d b : ℚ))

/-- **Theorem A**: for every exponent `e` and every `n ≥ 1`, `defect e n = ∑_{d ∣ n} G e d`. -/
theorem defect_eq_sum_G (e : ℕ) {n : ℕ} (hn : 0 < n) : defect e n = ∑ d ∈ n.divisors, G e d := by
  rw [defect_eq_Lam e hn]
  have h : (fun b => (cnt e n b : ℚ)) = fun b => ∑ d ∈ n.divisors, (phi e d b : ℚ) := by
    funext b
    exact_mod_cast cnt_eq_sum_phi e hn.ne' b
  rw [h, Lam_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨t, ht⟩ := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht; omega
    · exact h0
  unfold G
  rw [ht]
  exact Lam_inflate hd0 ht0 (phi_periodic e d)

theorem moebius_inversion (g : ℕ → ℚ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * ∑ e ∈ d.divisors, g e = g n := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := g)
    (g := fun m => ∑ e ∈ m.divisors, g e)).1 (fun _ _ => rfl) n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℚ) *
    ∑ e ∈ b.divisors, g e)] at h
  exact h

/-- **Möbius form**: `∑_{d ∣ n} μ(n/d) defect e d = G e n`. -/
theorem moebius_defect (e : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * defect e d = G e n := by
  rw [← moebius_inversion (G e) hn]
  apply sum_congr rfl
  intro d hd
  rw [defect_eq_sum_G e (Nat.pos_of_mem_divisors hd)]

/-- **Odd exponents**: `G e d = 0`. -/
theorem G_of_odd (e : ℕ) (he : Odd e) (d : ℕ) : G e d = 0 :=
  Lam_even (phi_periodic e d) (fun b => by rw [phi_neg_of_odd e he])

/-- **Odd exponents**: the mean `e`-th power residue is `(n - s e n)/2`. -/
theorem S_of_odd (e : ℕ) (he : Odd e) {n : ℕ} (hn : 0 < n) : S e n = ((n : ℚ) - s e n) / 2 := by
  have h := defect_eq_sum_G e hn
  simp only [G_of_odd e he, sum_const_zero] at h
  unfold defect at h
  linarith

end MeanPowerResidue
