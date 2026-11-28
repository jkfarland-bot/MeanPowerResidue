module

public import MeanPowerResidue

public section

/-!
# Proved solution

Every statement of `Challenge.lean` is proved, with the same name and type, in the development
`MeanPowerResidue/`:
* `Basic.lean`: the definitions, the root count `cnt` and its multiplicativity;
* `Lambda.lean`, `Phi.lean`: the sawtooth functional, the Möbius-inverted counts and Theorem A;
* `Local.lean`, `LocalForm.lean`: `e`-th roots modulo prime powers and the local form of `phi`;
* `Characters.lean`: root counts as character sums, and the primitive characters at prime-power level;
* `LambdaC.lean`, `Eval.lean`: the sawtooth sum of a product of local components;
* `Reindex.lean`, `Assembly.lean`, `Main.lean`: the expansion over choices and Theorem B.
-/
