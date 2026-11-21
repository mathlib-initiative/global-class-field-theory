feat(Existence/Kummer): the index of n-th powers, [Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}

## What

This PR adds the exact index of the subgroup of `n`-th powers of a nonarchimedean local field,
sharpening `LocalField.finiteIndex_range_powMonoidHom` (finiteness, already in local-cft). The new
theorem sits next to it in `LocalClassFieldTheory/Existence/Kummer.lean`:

```lean
namespace LocalField
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
open ValuativeRel

-- blueprint: thm:pow-subgroup-index
theorem index_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : Kˣ →* Kˣ).range.index =
      n * Nat.card (rootsOfUnity n K) *
        Nat.card (IsLocalRing.ResidueField (valuation K).integer) ^
          (addVal K (Additive.ofMul (Units.mk0 (n : K) hn))).toNat
```

That is, `[Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}` with `q = #𝓀[K]`, i.e. `n · #μ_n(K) / |n|_K` for
the normalised absolute value `|n|_K = q^{-v_K(n)}`. (In characteristic `p` the hypothesis says
`p ∤ n`, so `v_K(n) = 0` and the index is `n · #μ_n(K)`.) The statement is character-for-character
the one of global-class-field-theory's `GlobalClassFieldTheory/SecondInequality/LocalIndices.lean`.
The two elaborated types are equal as `Expr`s: a probe that imports the patched local-cft states
the global text as `Test.index_range_powMonoidHom := LocalField.index_range_powMonoidHom K n hn`,
and the two types compare `==`.

The PR adds seven declarations, all proved and axiom-clean (`propext`, `Classical.choice`,
`Quot.sound`):

| declaration | statement |
|---|---|
| `LocalField.index_range_powMonoidHom` | the formula above |
| `LocalField.index_range_powMonoidHom_eq_mul_index_integerUnits` | `[Kˣ : Kˣⁿ] = n · [𝒪_Kˣ : 𝒪_Kˣⁿ]` (any `n : ℕ`) |
| `LocalField.index_range_powMonoidHom_integerUnits` | `[𝒪_Kˣ : 𝒪_Kˣⁿ] = #(𝒪_K / n𝒪_K) · #μ_n(𝒪_K)` for `(n : K) ≠ 0` |
| `LocalField.natCard_rootsOfUnity_integer` | `#μ_n(𝒪_K) = #μ_n(K)` for `n ≠ 0` |
| `Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker` | for `f : G →* G`, `H` normal of finite index with `f(H) ≤ H`: `[G : f(G)] = [H : f(H)] · [ker f : ker f ⊓ H]` |
| `IsDiscreteValuationRing.natCard_quotient_span_singleton` | in a DVR, `#(R / xR) = #(R / 𝔪)^{v(x)}` for `x ≠ 0` |
| `one_add_mul_pow_succ` | `(1 + c y)ⁿ⁺¹ = 1 + (n + 1) c y + c² h(y)`, `h = X² ∑_{i<n} C(n+1, i+2) cⁱ Xⁱ` |

The last three are general (group theory, discrete valuation rings, commutative rings) and need no
local field. `one_add_mul_pow_succ` is the binomial expansion that `exists_forall_exists_pow_eq`
used to prove inline as `hbinom`; that proof now calls the lemma. Its statement does not change.

## Proof

The proof compares the Herbrand quotients `[G : Gⁿ] / #G[n]` of the `n`-th power map. It needs no
`p`-adic logarithm.

1. `Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker` comes from `Subgroup.index_map`,
   `relIndex_mul_index` and `relIndex_sup_left`, cancelling `[G : H ⊔ ker f] ≠ 0`.
2. `[Kˣ : Kˣⁿ] = n [𝒪_Kˣ : 𝒪_Kˣⁿ]`. The subgroup `Kˣⁿ` is the intersection of the kernels of
   `ψ₁ : y ↦ v_K(y) mod n` and `ψ₂ : y ↦ y π^{-v_K(y)} mod 𝒪_Kˣⁿ`. The map `ψ₁` is onto `ℤ/n`, and
   `ψ₂` maps `ker ψ₁` onto `𝒪_Kˣ/𝒪_Kˣⁿ`. Both maps are built from `LocalField.addVal` and
   `LocalField.unitPart`.
3. Let `c = nπ`, `V = ker(𝒪_Kˣ → (𝒪_K/c)ˣ) = 1 + c𝒪_K` and `W = 1 + nc𝒪_K`. Then:
   * by `one_add_mul_pow_succ`, `(1 + cy)ⁿ = 1 + nc (y + π h(y))` with `h(y) ∈ y²𝒪_K`. So the
     `n`-th power map sends `V` into `W`, and it is injective on `V`: if `y + π h(y) = 0` then
     `y (1 + π y g(y)) = 0`, so `y = 0`;
   * the power map sends `V` onto `W`: solve `y = t - π h(y)` with
     `IsAdicComplete.exists_eq_add_mul_eval`;
   * the map `1 + cy ↦ y mod n` is a homomorphism `V → 𝒪_K/n𝒪_K`, because `c ∈ n𝒪_K`. It is onto,
     with kernel `W`, so `[V : W] = #(𝒪_K/n𝒪_K)`;
   * `V` has finite index, because `#(𝒪_K/c𝒪_K) = q^{v(c)}` is finite.

   Step 1 then gives `[𝒪_Kˣ : 𝒪_Kˣⁿ] = [V : W] · #μ_n(𝒪_K)`.
4. The roots of unity of `K` have valuation `0`, so they are units of `𝒪_K`. Also
   `n𝒪_K = 𝔪^{v(n)}`, so `#(𝒪_K/n𝒪_K) = q^{v_K(n)}` by Mathlib's `cardQuot_pow_of_prime`.

## Why (global class field theory)

global-class-field-theory proves the second inequality algebraically, by Chevalley's Kummer-theory
argument (NSW (8.1.1), hard node 5 of its spine brief). The index computation needs
`[K_vˣ : K_vˣᵖ] = p · #μ_p(K_v) / |p|_v` at the places of `S`. Blueprint nodes:

* `thm:local-pow-index`. Its declaration `LocalField.index_range_powMonoidHom` is sorried there,
  anchored, with this exact statement (task gcft-227). This PR proves it. The place-level corollary
  `IsGlobalField.Place.index_range_powMonoidHom` (task gcft-228) reduces finite places to it.
* Users: `thm:s-ideles-pow-index`, `[J_{K,S} : E_S] = ∏_{v∈S} [K_vˣ : K_vˣᵖ] = p^{2s}` (gcft-232).
  Through it: `thm:chevalley-units-intersection` (gcft-233), `thm:kummer-norm-group` (gcft-234)
  and `thm:second-inequality-kummer` (gcft-238). After those come the second inequality
  (gcft-241–243) and everything that depends on it: `H¹(C_L) = 0`, the global invariant map, the
  formation module, Artin reciprocity and the existence theorem.

## Files touched (local-class-field-theory)

* `LocalClassFieldTheory/Existence/Kummer.lean` (+273 −17): the seven declarations; the binomial
  step of `exists_forall_exists_pow_eq` now calls `one_add_mul_pow_succ` (statement unchanged); the
  module docstring is updated.
* `blueprint/src/content.tex` (+41 −1): new node `thm:pow-subgroup-index` (`\leanok`, statement and
  proof), and `one_add_mul_pow_succ` added to the `\lean{}` list of `thm:units-pow-hensel`.
  `scripts/blueprint_uses_walk.py` passes: each new declaration's edges are `same-node` or
  `direct`, and there are 0 real unreachable pairs. The PDF blueprint builds with no undefined
  reference.

No other file changes. `dashboard/SUMMARY.md` regenerates identically (0 sorries, 0 strict debt,
23 modules), so the patch does not touch it. The patch adds no `change`/`convert` (soft count
unchanged), no `set_option`, no `erw`, no new instance and no own-module warning.

The statement-change detector reports 7 header lines. All seven are `+theorem` lines for the new
declarations. No existing declaration's statement changes.

## Verification

`bash scripts/upstream_check.sh local-cft upstream/local-cft/0003-local-pow-index` (in
global-class-field-theory; it runs local-cft's own `scripts/local-cft-gate.sh` on the patched
dependency). Final block:

```
(pending)
```

## Adoption diff for the pin bump (global-class-field-theory)

The PR adds `LocalField.index_range_powMonoidHom` with the same name and statement as the sorried
declaration in global-class-field-theory. **The pin bump must land together with this diff.**
Otherwise the two declarations clash: `environment already contains
'LocalField.index_range_powMonoidHom'`. The diff does three things:

1. It deletes the sorried `LocalField.index_range_powMonoidHom` from
   `GlobalClassFieldTheory/SecondInequality/LocalIndices.lean` and updates the module docstring.
   No global-class-field-theory Lean file references the declaration besides its definition, and
   future uses resolve to the upstream theorem, whose type is the identical `Expr`.
2. In `blueprint/src/content.tex` it moves `LocalField.index_range_powMonoidHom` to the reused
   (`\leanok`) node `def:local-kummer`, next to `LocalField.finiteIndex_range_powMonoidHom`.
   `thm:local-pow-index` keeps the label and is reworded as the place-level node of
   `IsGlobalField.Place.index_range_powMonoidHom` (gcft-228); its `\leanok` waits for that proof.
   Without the move, `scripts/blueprint_dag_check.py --lean` reports "NEW NAME ALREADY EXISTS
   UPSTREAM". `\uses{thm:local-pow-index}` of `thm:s-ideles-pow-index` stays correct: that node
   uses the place-level statement.
3. The bump itself is left to the operator, as always: `lake-manifest.json` and
   `scripts/.dependency-pins` move together. Then `python3 scripts/sorry_census.py --set-baseline`
   (369 → 368) and `python3 dashboard/generate.py`, and the operator deletes
   `upstream/local-cft/0003-local-pow-index/`.

The diff was verified in a scratch. The scratch was this repository at the proposal commit with
`.lake/packages/localClassFieldTheory` pointing at local-cft `3a96363` plus this patch, and with
`lake-manifest.json` and `scripts/.dependency-pins` moved to that rev (the simulated bump). Results:
`lake build` completed successfully with 0 own-module warnings. The sorry notices went from 295 to
294. `scripts/global-cft-gate.sh` printed `GLOBAL-CFT GATE PASS` (census 368, axiom sweep 1017
declarations), and `scripts/blueprint_dag_check.py --lean` printed OK (239 `\leanok` names
resolve, none of the 357 new ones exists). `git apply --check` of the diff succeeds on the proposal
commit.

```diff
(pending)
```
