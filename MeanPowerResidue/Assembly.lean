module

public import MeanPowerResidue.Reindex

@[expose] public section

/-!
# Assembly: the closed form of `G e n`

`P = n.primeFactors`, `k p = v_p(n)`. A *choice* `τ` picks, for each `p ∈ P`, a level `c ≤ k p` and
a Dirichlet character `χ_p` modulo `p^c` (`Choice n`). From `τ`:
* `cτ p`, `χτ p`: the level and the character (level `0`, trivial character, off `P`);
* `ψτ b = ∏_p χτ_p(b)` and `fτ = ∏_p p^(cτ p)`;
* `ζτ p = ∏_{q ∈ P, q ≠ p} χτ_q(p)`.

**Raw form** (`G_eq_sum_choice`):

`G e n = ∑_τ LamC fτ ψτ · ∏_{p ∈ P} ∑_{a ≤ k p} αL e p (k p) (cτ p) (χτ p) a · ζτ_p^a`.
-/

open Finset Classical

namespace MeanPowerResidue

/-- The local choices at `p`: a level `c ≤ v_p(n)` and a character modulo `p^c`. -/
abbrev Kappa (n p : ℕ) := Σ c : Fin (n.factorization p + 1), DirichletCharacter ℂ (p ^ (c : ℕ))

/-- A choice of local data at every prime of `n`. -/
abbrev Choice (n : ℕ) := (p : n.primeFactors) → Kappa n p

/-- The local datum of a choice at `p`, as a level and a character (trivial off the primes of `n`). -/
noncomputable def datum {n : ℕ} (τ : Choice n) (p : ℕ) : Σ c : ℕ, DirichletCharacter ℂ (p ^ c) :=
  if h : p ∈ n.primeFactors then ⟨(τ ⟨p, h⟩).1, (τ ⟨p, h⟩).2⟩ else ⟨0, 1⟩

/-- The level of a choice at `p`. -/
noncomputable def cτ {n : ℕ} (τ : Choice n) (p : ℕ) : ℕ := (datum τ p).1

/-- The character of a choice at `p`. -/
noncomputable def χτ {n : ℕ} (τ : Choice n) (p : ℕ) : DirichletCharacter ℂ (p ^ cτ τ p) :=
  (datum τ p).2

/-- The product character `ψτ`. -/
noncomputable def ψτ {n : ℕ} (τ : Choice n) : ℤ → ℂ := psiP n.primeFactors (cτ τ) (χτ τ)

/-- The conductor `fτ = ∏_p p^(cτ p)`. -/
noncomputable def fτ {n : ℕ} (τ : Choice n) : ℕ := ∏ p ∈ n.primeFactors, p ^ cτ τ p

/-- The cross factor `ζτ p = ∏_{q ∈ P, q ≠ p} χτ_q(p)`. -/
noncomputable def ζτ {n : ℕ} (τ : Choice n) (p : ℕ) : ℂ := zeta n.primeFactors (cτ τ) (χτ τ) p

/-- The raw local weight. -/
noncomputable def Wraw (e : ℕ) {n : ℕ} (τ : Choice n) (p : ℕ) : ℂ :=
  ∑ a ∈ range (n.factorization p + 1),
    αL e p (n.factorization p) (cτ τ p) (χτ τ p) a * ζτ τ p ^ a

theorem phi_mul_primeFactors (e : ℕ) {n : ℕ} (hn : n ≠ 0) (b : ℤ) :
    phi e n b = ∏ p ∈ n.primeFactors, phi e (p ^ n.factorization p) b := by
  rw [show phi e n b = phiAF e b n from rfl,
    (isMultiplicative_phiAF e b).multiplicative_factorization _ hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  rfl

theorem sum_kappa (n p : ℕ) (F : (c : ℕ) → DirichletCharacter ℂ (p ^ c) → ℂ) :
    ∑ t : Kappa n p, F t.1 t.2 =
      ∑ c ∈ range (n.factorization p + 1), ∑ χ : DirichletCharacter ℂ (p ^ c), F c χ := by
  rw [Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range (fun c => ∑ χ : DirichletCharacter ℂ (p ^ c), F c χ) _

theorem cτ_le {n : ℕ} (τ : Choice n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    cτ τ p ≤ n.factorization p := by
  unfold cτ datum
  rw [dif_pos hp]
  exact Nat.lt_succ_iff.1 (τ ⟨p, hp⟩).1.2

theorem αL_support (e p k c : ℕ) (hck : c ≤ k) (χ : DirichletCharacter ℂ (p ^ c)) (a : ℕ)
    (h : αL e p k c χ a ≠ 0) : a + c ≤ k := by
  unfold αL at h
  split_ifs at h with h0 h1 h2 h3 h4 <;> first | exact absurd rfl h | omega

theorem datum_of_mem {n : ℕ} (τ : Choice n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    datum τ p = ⟨((τ ⟨p, hp⟩).1 : ℕ), (τ ⟨p, hp⟩).2⟩ := by
  unfold datum; rw [dif_pos hp]

/-- The local factor of a choice, as a function of the local datum. -/
noncomputable def LF (e n p : ℕ) (d : Σ c : ℕ, DirichletCharacter ℂ (p ^ c)) (b : ℤ) : ℂ :=
  ∑ a ∈ range (n.factorization p + 1), αL e p (n.factorization p) d.1 d.2 a * locL p d.2 a b

/-- **Theorem B, raw form.** -/
theorem G_eq_sum_choice (e : ℕ) (he : 1 ≤ e) {n : ℕ} (hn : 0 < n) :
    (G e n : ℂ) = ∑ τ : Choice n, LamC (fτ τ) (ψτ τ) * ∏ p ∈ n.primeFactors, Wraw e τ p := by
  set P := n.primeFactors with hP
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  unfold G
  rw [← LamC_cast]
  have hphi : ∀ b, (((phi e n b : ℤ) : ℚ) : ℂ) =
      ∏ p : P, ∑ t : Kappa n p, ∑ a ∈ range (n.factorization p + 1),
        αL e p (n.factorization p) t.1 t.2 a * locL p t.2 a b := by
    intro b
    rw [Rat.cast_intCast, phi_mul_primeFactors e hn.ne' b, Int.cast_prod, ← prod_coe_sort]
    apply prod_congr rfl
    intro p _
    have := Fact.mk (hPp p p.2)
    rw [sum_kappa n p (fun c χ => ∑ a ∈ range (n.factorization p + 1),
      αL e p (n.factorization p) c χ a * locL p χ a b)]
    exact phi_eq_sum_levels e p _ he
      (Nat.one_le_iff_ne_zero.2 (Nat.pos_of_mem_primeFactors p.2 |> fun _ =>
        (Nat.Prime.factorization_pos_of_dvd (hPp p p.2) hn.ne' (Nat.dvd_of_mem_primeFactors p.2)).ne')) b
  simp only [hphi, Fintype.prod_sum]
  rw [LamC_sum]
  apply sum_congr rfl
  intro τ _
  have hprod : ∀ b, ∏ p : P, ∑ a ∈ range (n.factorization p + 1),
      αL e p (n.factorization p) (τ p).1 (τ p).2 a * locL p (τ p).2 a b =
      ∏ p ∈ P, comp (cτ τ) n.factorization (χτ τ)
        (fun p a => αL e p (n.factorization p) (cτ τ p) (χτ τ p) a) p b := by
    intro b
    rw [← prod_coe_sort P]
    apply prod_congr rfl
    intro p _
    show LF e n p ⟨((τ p).1 : ℕ), (τ p).2⟩ b = LF e n p (datum τ p) b
    rw [datum_of_mem τ p.2]
  rw [funext hprod]
  have hn' : n = ∏ p ∈ P, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn.ne'
  conv_lhs => arg 1; rw [hn']
  rw [LamC_prod_comp (cτ τ) n.factorization (χτ τ) hPp _
    (fun p hp a ha => αL_support e p _ _ (cτ_le τ hp) _ a ha)]
  rfl

end MeanPowerResidue
