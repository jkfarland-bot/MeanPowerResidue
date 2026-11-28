module

public import MeanPowerResidue.LambdaC

@[expose] public section

/-!
# The sawtooth sum of a product of local components

Let `P` be a finite set of primes and, for `p ∈ P`, let `χ p` be a Dirichlet character modulo
`p^(c p)` and `α p : ℕ → ℂ` coefficients with `α p a ≠ 0 → a + c p ≤ k p`. Put

* `comp p b = ∑_{a ≤ k p} α p a [p^a ∣ b] χ_p(b / p^a)`,
* `ψ b = ∏_{p ∈ P} χ_p(b)`, `f = ∏ p^(c p)`, `n = ∏ p^(k p)`,
* `ζ p = ∏_{q ∈ P, q ≠ p} χ_q(p)`.

Then `LamC n (∏_p comp p) = LamC f ψ · ∏_p ∑_a α p a ζ_p^a` (`LamC_prod_comp`).
-/

open Finset

namespace MeanPowerResidue

variable (P : Finset ℕ) (c k : ℕ → ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ (p ^ c p))

/-- `[p^a ∣ b] χ_p(b / p^a)`. -/
noncomputable def locC (p a : ℕ) (b : ℤ) : ℂ :=
  if (p : ℤ) ^ a ∣ b then χ p ((b / (p : ℤ) ^ a : ℤ) : ZMod (p ^ c p)) else 0

/-- The product character `ψ(b) = ∏_{p ∈ P} χ_p(b)`. -/
noncomputable def psiP (b : ℤ) : ℂ := ∏ p ∈ P, χ p (b : ZMod (p ^ c p))

/-- The cross factor `ζ_p = ∏_{q ∈ P, q ≠ p} χ_q(p)`. -/
noncomputable def zeta (p : ℕ) : ℂ := ∏ q ∈ P.erase p, χ q (p : ZMod (q ^ c q))

theorem psiP_periodic (f : ℕ) (hf : ∀ p ∈ P, p ^ c p ∣ f) (b : ℤ) :
    psiP P c χ (b + f) = psiP P c χ b := by
  unfold psiP
  apply prod_congr rfl
  intro p hp
  congr 1
  have : ((f : ℤ) : ZMod (p ^ c p)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hf p hp
  push_cast at this ⊢
  rw [this, add_zero]

variable {P}

theorem pairwise_coprime_pow (hP : ∀ p ∈ P, p.Prime) (A : ℕ → ℕ) :
    (P : Set ℕ).Pairwise (fun p q => IsCoprime ((p : ℤ) ^ A p) ((q : ℤ) ^ A q)) := by
  intro p hp q hq hpq
  apply IsCoprime.pow
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
  exact (Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq

/-- The product of the dilations is a dilation of `ψ`, times the cross factors. -/
theorem prod_locC (hP : ∀ p ∈ P, p.Prime) (A : ℕ → ℕ) (b : ℤ) :
    ∏ p ∈ P, locC c χ p (A p) b =
      (∏ q ∈ P, zeta P c χ q ^ A q) *
        (if ((∏ p ∈ P, p ^ A p : ℕ) : ℤ) ∣ b then psiP P c χ (b / (∏ p ∈ P, p ^ A p : ℕ)) else 0) := by
  set M : ℤ := ((∏ p ∈ P, p ^ A p : ℕ) : ℤ) with hM
  have hMprod : M = ∏ p ∈ P, (p : ℤ) ^ A p := by rw [hM]; push_cast; rfl
  have hiff : M ∣ b ↔ ∀ p ∈ P, (p : ℤ) ^ A p ∣ b := by
    constructor
    · intro h p hp
      exact (hMprod ▸ dvd_prod_of_mem (fun q : ℕ => (q : ℤ) ^ A q) hp).trans h
    · intro h
      rw [hMprod]
      exact Finset.prod_dvd_of_coprime (pairwise_coprime_pow hP A) h
  by_cases hb : M ∣ b
  · rw [if_pos hb]
    obtain ⟨t, rfl⟩ := hb
    have hM0 : M ≠ 0 := by
      rw [hMprod]
      exact prod_ne_zero_iff.2 (fun p hp => pow_ne_zero _ (by exact_mod_cast (hP p hp).ne_zero))
    rw [Int.mul_ediv_cancel_left _ hM0]
    -- each local factor
    have hloc : ∀ p ∈ P, locC c χ p (A p) (M * t) =
        χ p (t : ZMod (p ^ c p)) * ∏ q ∈ P.erase p, χ p (q : ZMod (p ^ c p)) ^ A q := by
      intro p hp
      unfold locC
      have hsplit : M = (p : ℤ) ^ A p * ∏ q ∈ P.erase p, (q : ℤ) ^ A q := by
        rw [hMprod, mul_prod_erase P (fun q => (q : ℤ) ^ A q) hp]
      have hp0 : (p : ℤ) ^ A p ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hP p hp).ne_zero)
      rw [if_pos (hsplit ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) t), hsplit, mul_assoc,
        Int.mul_ediv_cancel_left _ hp0]
      push_cast
      rw [map_mul, mul_comm, map_prod]
      congr 1
      apply prod_congr rfl
      intro q _
      rw [map_pow]
    rw [prod_congr rfl hloc, prod_mul_distrib, mul_comm]
    congr 1
    -- the cross factors
    unfold zeta
    simp only [← prod_pow]
    exact prod_comm' (fun p q => by simp only [mem_erase]; tauto)
  · rw [if_neg hb, mul_zero]
    rw [hiff] at hb
    push_neg at hb
    obtain ⟨p, hp, hpb⟩ := hb
    exact prod_eq_zero hp (by simp [locC, hpb])

/-- The local component `∑_{a ≤ k} α a [p^a ∣ b] χ_p(b / p^a)`. -/
noncomputable def comp (α : ℕ → ℕ → ℂ) (p : ℕ) (b : ℤ) : ℂ :=
  ∑ a ∈ range (k p + 1), α p a * locC c χ p a b

/-- **The evaluation lemma.** -/
theorem LamC_prod_comp (hP : ∀ p ∈ P, p.Prime) (α : ℕ → ℕ → ℂ)
    (hα : ∀ p ∈ P, ∀ a, α p a ≠ 0 → a + c p ≤ k p) :
    LamC (∏ p ∈ P, p ^ k p) (fun b => ∏ p ∈ P, comp c k χ α p b) =
      LamC (∏ p ∈ P, p ^ c p) (psiP P c χ) *
        ∏ p ∈ P, ∑ a ∈ range (k p + 1), α p a * zeta P c χ p ^ a := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  unfold comp
  simp only [prod_sum]
  rw [LamC_sum, mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [mem_pi] at hA
  set A' : ℕ → ℕ := fun p => if h : p ∈ P then A p h else 0 with hA'
  have hconv : ∀ (F : ℕ → ℕ → ℂ), ∏ i ∈ P.attach, F i (A i i.2) = ∏ p ∈ P, F p (A' p) := by
    intro F
    rw [← prod_attach P (fun p => F p (A' p))]
    apply prod_congr rfl
    intro i _
    simp only [hA', dif_pos i.2]
  simp only [prod_mul_distrib]
  rw [hconv (fun p a => α p a), hconv (fun p a => zeta P c χ p ^ a)]
  have hloc : ∀ b, ∏ i ∈ P.attach, locC c χ i (A i i.2) b = ∏ p ∈ P, locC c χ p (A' p) b :=
    fun b => hconv (fun p a => locC c χ p a b)
  simp only [hloc]
  by_cases hz : ∏ p ∈ P, α p (A' p) = 0
  · rw [hz, zero_mul, mul_zero]
    simp only [zero_mul]
    exact LamC_zero _
  · have hbd : ∀ p ∈ P, A' p + c p ≤ k p := fun p hp =>
      hα p hp _ (fun h0 => hz (prod_eq_zero hp h0))
    rw [LamC_smul, funext (prod_locC c χ hP A'), LamC_smul]
    set M := ∏ p ∈ P, p ^ A' p with hM
    have hM0 : 0 < M := prod_pos (fun p hp => pow_pos (hpos p hp) _)
    have hf0 : 0 < ∏ p ∈ P, p ^ c p := prod_pos (fun p hp => pow_pos (hpos p hp) _)
    have ht0 : 0 < ∏ p ∈ P, p ^ (k p - A' p - c p) := prod_pos (fun p hp => pow_pos (hpos p hp) _)
    have hn : ∏ p ∈ P, p ^ k p = M * ((∏ p ∈ P, p ^ c p) * ∏ p ∈ P, p ^ (k p - A' p - c p)) := by
      rw [hM, ← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      rw [← pow_add, ← pow_add]
      congr 1
      have := hbd p hp
      omega
    rw [hn, LamC_dilate hM0, LamC_inflate hf0 ht0
      (psiP_periodic P c χ _ (fun p hp => dvd_prod_of_mem (fun p => p ^ c p) hp))]
    ring

end MeanPowerResidue
