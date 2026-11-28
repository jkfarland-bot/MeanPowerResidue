# MeanPowerResidue

Lean 4 / Mathlib formalization of a closed formula for the mean `e`-th power residue modulo any `n`, for
every exponent `e ≥ 1`. For `e = 2` it is the formula of the MeanResidue release
([doi:10.5281/zenodo.24507181](https://doi.org/10.5281/zenodo.24507181)), which is the case `a = 1` of
Proposition A.2 of Skoruppa and Zagier (Invent. Math. 94 (1988)). For prime moduli the evaluation by
Bernoulli numbers of characters is classical. We found no statement in the literature for `e ≥ 3` and
composite `n`, but we make no claim that none exists.

**Software:** Zenodo, all versions [doi:10.5281/zenodo.24616951](https://doi.org/10.5281/zenodo.24616951)
(v1.0.0: [doi:10.5281/zenodo.24616952](https://doi.org/10.5281/zenodo.24616952)).

**Companion note:** J. S. Farland, *The mean e-th power residue modulo any n, formalized in Lean*, preprint, Zenodo,
2026, all versions [doi:10.5281/zenodo.24617087](https://doi.org/10.5281/zenodo.24617087) (v1.0:
[doi:10.5281/zenodo.24617088](https://doi.org/10.5281/zenodo.24617088)). Table 2 in Section 6 of the note lists the
statement of the note that each theorem of `Challenge.lean` formalizes.

## Definitions

For `e, n ≥ 1`:
- `S e n = (1/n) ∑_{k<n} (k^e mod n)`, the mean `e`-th power residue;
- `s e n = #{k < n : n ∣ k^e}`;
- `defect e n = (n - s e n)/2 - S e n`;
- `cnt e n b`, the number of `e`-th roots of `b` modulo `n`;
- `phi e d b = ∑_{m ∣ d} μ(d/m) cnt e m b`;
- `Lam d g = -(1/d) ∑_{0<b<d} g(b)(b - d/2)`;
- `G e d = Lam d (phi e d ·)`.

## Results (`Challenge.lean`)

- **Theorem A, every `e` and every `n ≥ 1`** (`defect_eq_sum_G`, `moebius_defect`):
  `(n - s e n)/2 - S e n = ∑_{d ∣ n} G e d`, so `G e` is the Möbius inverse of the defect.
- **Odd exponents** (`G_of_odd`, `S_of_odd`): `G e d = 0` and `S e n = (n - s e n)/2`.
- **Root counts** (`cnt_dilate`, `card_roots_eq_sum_char`):
  - `cnt e (p^(i+e)) (p^e b) = p^(e-1) cnt e (p^i) b`;
  - the number of `e`-th roots of a unit `u` modulo `N` is `∑_{χ mod N, χ^e = 1} χ(u)`.
- **Theorem B, every `e ≥ 1` and every `n ≥ 1`** (`G_closed_form`):

      G e n = - ∑_τ [ψτ odd] B1(ψτ) ∏_{p ∣ n} W e τ p.

  - A choice `τ` picks, for each prime `p ∣ n`, a level `c ≤ v_p(n)` and a Dirichlet character `χ_p`
    modulo `p^c` (values in `ℂ`).
  - `ψτ = ∏ χ_p` and `fτ = ∏ p^c`.
  - `B1(ψτ) = (1/fτ) ∑_{a<fτ} a ψτ(a)` is the first Bernoulli number.
  - `ζτ p = ∏_{q ≠ p} χ_q(p)`.
  - The local weight is (`k = v_p(n)`, `j = (k-1)/e`, `z = ζτ p`):
    - level `c = 0`: `0` if `k ≡ 1 (mod e)`, otherwise `p^(k-j-1) z^k - p^(k-j-2) z^(k-1)`;
    - level `c ≥ 1`: `p^((e-1)(k-c)/e) z^(k-c)` if `χ_p` is primitive, `χ_p^e = 1` and `e ∣ k - c`,
      otherwise `0`.

  Only odd primitive characters with `ψ^e = 1` contribute. When every `χ_p^e = 1`, the weight at level `0`
  equals `(pz - 1) p^((e-1)j + r - 2) z^(r-1)` with `k = ej + r`, and the factor `z^(k-c)` at level
  `c ≥ 1` is `1`. This is the form given in the companion note.

Nothing is quoted. In particular, the statement uses genuine Dirichlet characters rather than class
numbers. The families of local characters stand in for primitive characters of conductor `fτ`, so that no
CRT theory of characters is needed. That they correspond is standard.

## Proof outline (`MeanPowerResidue/`)

| file | content |
|---|---|
| `Basic` | definitions, `cnt` (multiplicativity, congruence), `n · defect` as a sawtooth sum |
| `Lambda`, `Phi` | the sawtooth functional (inflation, dilation, evenness), `phi`, Theorem A, odd `e` |
| `Local`, `LocalForm` | `e`-th roots modulo `p^m`: dilation, vanishing, small levels; `phi e (p^k) = L` by induction |
| `Characters` | root counts as character sums (orthogonality); the unit part at `p^c` is the sum of the primitive characters (via `changeLevel`) |
| `LambdaC`, `Eval` | the sawtooth sum of a product of local components: `LamC n (∏ comp) = LamC f ψ · ∏ ∑ α ζ^a` |
| `Reindex`, `Assembly`, `Main` | the local form as a sum over levels and characters, the expansion over choices, parity, Theorem B |

## Verification

- Version 1.0.1 is listed in the Palomar registry,
  [entry PALOMAR-2026-11-28-000022](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000022&version=1).

- `lake build` builds everything with no `sorry`.
- The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `lake comparator` (Lean, NanoDa and con-ron kernels) accepts `Solution` against `Challenge`:
  "Your solution is okay!" (27 November 2026, Lean v4.35.0, Mathlib v4.35.0).
- `numerics/` holds independent Python checks:
  - `q4formula.py`: the quartic closed form in exact arithmetic for every `n ≤ 6000`;
  - `qeformula.py`: `e = 2, 3, 4, 5, 6, 8, 12` for `n ≤ 1200`.
  - Outputs are in `*_out.txt`.

## AI assistance

The formula, its proof and the Lean code were developed with Claude (Anthropic) under the author's direction. All
proofs are machine-checked (Lean kernel; Comparator with the Lean, NanoDa and con-ron kernels). No external human
review.

## Author

Joseph S. Farland (ORCID [0009-0007-6809-804X](https://orcid.org/0009-0007-6809-804X)). Apache-2.0.
