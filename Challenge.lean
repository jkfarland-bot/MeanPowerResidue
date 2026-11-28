module

public import Mathlib

@[expose] public section

/-!
# The mean `e`-th power residue modulo any `n`: statements

Statement surface for the Palomar registry. It restates, with their exact library definitions, the objects
the results are about, and states each result with `sorry`. `Solution.lean` proves every statement with the
same name and type, using the development in `MeanPowerResidue/`.

## Definitions

* `cnt e n a = #{x ∈ ℤ/n : x^e = a}`; `S e n = (1/n) ∑_{k<n} (k^e mod n)`, the mean `e`-th power residue;
  `s e n = #{k < n : n ∣ k^e}`; `defect e n = (n - s e n)/2 - S e n`.
* `phi e d b = ∑_{m ∣ d} μ(d/m) cnt e m b` (through `cntAF`, `phiAF`), `Lam d g = -(1/d) ∑_{0<b<d} g(b)(b - d/2)`
  and `G e d = Lam d (phi e d ·)`, the contribution of the divisor `d` (Theorem A).
* A choice `τ : Choice n` picks, for each prime `p ∣ n`, a level `c ≤ v_p(n)` and a Dirichlet character `χ_p`
  modulo `p^c` with values in `ℂ`. From it: the product character `ψτ`, its level `fτ = ∏ p^c`, the cross
  factors `ζτ p = ∏_{q ≠ p} χ_q(p)`, the first Bernoulli number `B1 τ = (1/fτ) ∑_{a<fτ} a ψτ(a)`, and the
  local weights `W e τ p` (Theorem B).
-/

open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace MeanPowerResidue


/-- The number of `e`-th roots of `a` modulo `n`. -/
noncomputable def cnt (e n : ℕ) (a : ℤ) : ℕ := Nat.card {x : ZMod n // x ^ e = (a : ZMod n)}

/-- The mean `e`-th power residue `S e n = (1/n) ∑_{k<n} (k^e mod n)`. -/
def S (e n : ℕ) : ℚ := (∑ k ∈ range n, ((k ^ e % n : ℕ) : ℚ)) / n

/-- `s e n = #{k < n : n ∣ k^e}`. -/
def s (e n : ℕ) : ℕ := #{k ∈ range n | n ∣ k ^ e}

/-- The defect `(n - s e n)/2 - S e n`. -/
def defect (e n : ℕ) : ℚ := ((n : ℚ) - s e n) / 2 - S e n

/-- The sawtooth functional `Lam d g = -(1/d) ∑_{0<b<d} g(b) (b - d/2)`. -/
def Lam (d : ℕ) (g : ℤ → ℚ) : ℚ := -(∑ b ∈ Ico 1 d, g b * ((b : ℚ) - d / 2)) / d

open ArithmeticFunction in
/-- `cnt e · b` as a multiplicative arithmetic function. -/
noncomputable def cntAF (e : ℕ) (a : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (cnt e n a : ℤ), by simp⟩

open ArithmeticFunction in
/-- The Möbius-inverted counts. -/
noncomputable def phiAF (e : ℕ) (b : ℤ) : ArithmeticFunction ℤ := (μ : ArithmeticFunction ℤ) * cntAF e b

/-- `phi e d b = ∑_{m ∣ d} μ(d/m) cnt e m b`. -/
noncomputable def phi (e d : ℕ) (b : ℤ) : ℤ := phiAF e b d

/-- The contribution of the divisor `d`: `G e d = Lam d (phi e d ·)`. -/
noncomputable def G (e d : ℕ) : ℚ := Lam d (fun b => (phi e d b : ℚ))

/-- The product character `ψ(b) = ∏_{p ∈ P} χ_p(b)`. -/
noncomputable def psiP (P : Finset ℕ) (c : ℕ → ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ (p ^ c p)) (b : ℤ) : ℂ := ∏ p ∈ P, χ p (b : ZMod (p ^ c p))

/-- The cross factor `ζ_p = ∏_{q ∈ P, q ≠ p} χ_q(p)`. -/
noncomputable def zeta (P : Finset ℕ) (c : ℕ → ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ (p ^ c p)) (p : ℕ) : ℂ := ∏ q ∈ P.erase p, χ q (p : ZMod (q ^ c q))

section Assembly

open Classical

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

end Assembly

/-! ## Theorem A: the divisor form, for every exponent and modulus -/

/-- **Theorem A**: for every exponent `e` and every `n ≥ 1`, `defect e n = ∑_{d ∣ n} G e d`. -/
theorem defect_eq_sum_G (e : ℕ) {n : ℕ} (hn : 0 < n) : defect e n = ∑ d ∈ n.divisors, G e d := by
  sorry

/-- **Möbius form**: `∑_{d ∣ n} μ(n/d) defect e d = G e n`. -/
theorem moebius_defect (e : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * defect e d = G e n := by
  sorry

/-- **Odd exponents**: `G e d = 0`. -/
theorem G_of_odd (e : ℕ) (he : Odd e) (d : ℕ) : G e d = 0 := by
  sorry

/-- **Odd exponents**: the mean `e`-th power residue is `(n - s e n)/2`. -/
theorem S_of_odd (e : ℕ) (he : Odd e) {n : ℕ} (hn : 0 < n) : S e n = ((n : ℚ) - s e n) / 2 := by
  sorry

/-! ## Root counts -/

/-- **Dilation**: `cnt e (p^(i+e)) (p^e b) = p^(e-1) · cnt e (p^i) b`, for `e ≥ 1`. -/
theorem cnt_dilate (e : ℕ) (p : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e) (i : ℕ) (b : ℤ) :
    cnt e (p ^ (i + e)) (p ^ e * b) = p ^ (e - 1) * cnt e (p ^ i) b := by
  sorry

/-- The number of `e`-th roots of a unit `u` modulo `N` is `∑_{χ^e = 1} χ(u)`. -/
theorem card_roots_eq_sum_char (e : ℕ) (he : 1 ≤ e) (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ((Nat.card {x : ZMod N // x ^ e = (u : ZMod N)} : ℕ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ N with χ ^ e = 1, χ u := by
  sorry

/-! ## Theorem B: the closed form -/

section Main

open Classical

/-- **Theorem B**: the closed form of `G e n` for every `e ≥ 1` and `n ≥ 1`. -/
theorem G_closed_form (e : ℕ) (he : 1 ≤ e) {n : ℕ} (hn : 0 < n) :
    (G e n : ℂ) = -∑ τ : Choice n,
      (if ψτ τ (-1) = -1 then B1 τ else 0) * ∏ p ∈ n.primeFactors, W e τ p := by
  sorry

end Main

end MeanPowerResidue
