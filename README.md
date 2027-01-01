# Distinguished categories

The Lean 4 formalization was carried out by **Astra** under the guidance of **Fabrizio Barroero**.

This project formalizes the general theory of distinguished categories developed by Fabrizio Barroero and Gabriel Andreas Dill in the following papers.

1. [Distinguished categories and the Zilber–Pink conjecture](https://arxiv.org/abs/2103.07422), especially §§2 and 6–12.
2. [Hecke orbits and the Mordell–Lang conjecture in distinguished categories](https://arxiv.org/abs/2401.11193), especially §§2, 3, 5 and 7.

The current focus is on definitions and results that hold in an arbitrary distinguished category. Concrete examples and their arithmetic applications are outside the present scope.

## Build

Install [elan](https://github.com/leanprover/elan), then run these commands from the repository root.

```sh
lake exe cache get
lake build
```

[Mathlib](https://github.com/leanprover-community/mathlib4) is the only direct Lean dependency. The repository pins Lean in [`lean-toolchain`](lean-toolchain) and the resolved dependencies in [`lake-manifest.json`](lake-manifest.json).

## Using the library

```lean
import DistinguishedCategories

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  {C : Type w} [Category.{v} C] [HasBinaryProducts C] [HasTerminal C]
  (F : C ⥤ Over (Spec ↧K)) [IsDistinguished F]

example {X : C} {S : Set (F.obj X).left} (h : IsSpecial F S) :
    IsWeaklySpecial F S :=
  h.isWeaklySpecial
```

The objects and arrows of `C` are the distinguished varieties and distinguished morphisms. The functor `F` realizes them over an algebraically closed field `K` of characteristic zero. The underlying scheme of `X` is `(F.obj X).left`, and its structure morphism is `(F.obj X).hom`. The variety hypotheses make these schemes integral, separated and of finite type over `K`.

## Repository layout

`import DistinguishedCategories` loads the whole library. For a smaller import, use the folder and file name, for example `import DistinguishedCategories.Foundations.Special`.

| Folder | Contents |
| --- | --- |
| [Foundations](DistinguishedCategories/Foundations/) | Axioms, special and weakly special subvarieties, intersections and closures. |
| [Geometry](DistinguishedCategories/Geometry/) | Subvarieties, smoothness and dimension of fibers. |
| [Optimality](DistinguishedCategories/Optimality/) | Defect, optimality and weak finiteness. |
| [BaseChange](DistinguishedCategories/BaseChange/) | Extension of the ground field, descent and preservation of the axioms. |
| [ZilberPink](DistinguishedCategories/ZilberPink/) | Finiteness statements, reductions and equivalent forms of the conjecture. |
| [Transfer](DistinguishedCategories/Transfer/) | Fields of definition and transfer of Zilber–Pink along field extensions. |
| [Uniform](DistinguishedCategories/Uniform/) | Gabriel Dill adapted the uniform Zilber–Pink results from the OpenAI paper *Effective Zilber–Pink for mixed Shimura varieties* to distinguished categories. |
| [Sigma](DistinguishedCategories/Sigma/) | Finite spans, Σ-orbits and Σ-special subvarieties. |
| [MordellLang](DistinguishedCategories/MordellLang/) | Mordell–Lang, Σ-optimality and finiteness. |

[toMathlib](toMathlib/README.md) collects general results in a separate Lean library, with one folder per proposed Mathlib pull request. Run `lake build toMathlib` to check these results independently of the distinguished-category theory.

## Formalization guide

| Module | Definitions and results |
| --- | --- |
| [Basic](DistinguishedCategories/Foundations/Basic.lean) | `IsDistinguished` (Definition 2.1 in both papers), rational points and their maps, finite fibers and the factorization in (A4). |
| [Special](DistinguishedCategories/Foundations/Special.lean) | Special subvarieties, special points and weakly special subvarieties. Special implies weakly special (first paper, Lemma 6.5). Finite-fiber presentations, point sources and the refined fiber product cover (second paper, Lemmas 2.3–2.4). |
| [Products](DistinguishedCategories/Foundations/Products.lean), [FiberImage](DistinguishedCategories/Foundations/FiberImage.lean) | Closed fiber images and presentations by irreducible fibers (Lemmas 6.2 and 6.6). |
| [Intersection](DistinguishedCategories/Foundations/Intersection.lean), [Closure](DistinguishedCategories/Foundations/Closure.lean) | Images, components of intersections, and the smallest special and weakly special subvarieties containing a given subvariety. |
| [Trdeg](toMathlib/AffineDimension/Trdeg.lean), [PointDimension](toMathlib/PointDimension/PointDimension.lean), [Dimension](DistinguishedCategories/Geometry/Dimension.lean) | Krull dimension via transcendence degree and the dimension formula for points of fibers. |
| [Altitude](toMathlib/AltitudeFormula/Altitude.lean), [FiberLowerBound](DistinguishedCategories/Geometry/FiberLowerBound.lean) | Codimension and the lower bound for dimensions of fiber components (Theorem 7.3(1)). |
| [SmoothLocus](toMathlib/GenericSmoothness/SmoothLocus.lean), [GenericSmooth](DistinguishedCategories/Geometry/GenericSmooth.lean), [FiberDimension](DistinguishedCategories/Geometry/FiberDimension.lean) | Generic smoothness and the expected fiber dimension over a dense open in characteristic zero (Theorem 7.3(2)). |
| [Uniform](DistinguishedCategories/Geometry/Uniform.lean), [Relative](DistinguishedCategories/Geometry/Relative.lean), [Defect](DistinguishedCategories/Optimality/Defect.lean) | Uniform fiber dimensions (Lemmas 7.4–7.6) and the defect condition (Theorem 7.2). |
| [Smooth](DistinguishedCategories/Geometry/Smooth.lean), [Optimal](DistinguishedCategories/Optimality/Optimal.lean) | Optimality, weak optimality, and behavior under distinguished morphisms (Definition 8.1, Proposition 8.2 and Lemma 8.3). |
| [WeakFiniteness](DistinguishedCategories/Optimality/WeakFiniteness.lean) | Weak finiteness (A5), refinement to families with irreducible fibers, base change and very distinguished categories (Definition 9.1). |
| [Reduced](toMathlib/ReducedTensorProduct/Reduced.lean), [ReducedExtension](DistinguishedCategories/BaseChange/ReducedExtension.lean), [Chevalley](toMathlib/ClosedFibers/Chevalley.lean), [ClosedFibers](DistinguishedCategories/BaseChange/ClosedFibers.lean), [FiberIrreducibility](DistinguishedCategories/BaseChange/FiberIrreducibility.lean), [FiberExtension](DistinguishedCategories/BaseChange/FiberExtension.lean) | Reducedness of varieties, irreducibility of fibers and their dimensions under extension of the ground field. |
| [BaseChangeAxioms](DistinguishedCategories/BaseChange/BaseChangeAxioms.lean) | `baseChange_distinguished` proves that (A1)–(A4) hold after every algebraically closed extension. |
| [Subvariety](DistinguishedCategories/Geometry/Subvariety.lean), [Image](toMathlib/IntegralImage/Image.lean), [SubvarietySmooth](DistinguishedCategories/Geometry/SubvarietySmooth.lean) | Strict dimension inequalities, finite covers by subvarieties, integral scheme structures and smooth restrictions (Lemma 10.3). |
| [ZilberPink](DistinguishedCategories/ZilberPink/ZilberPink.lean), [FiniteFibers](DistinguishedCategories/ZilberPink/FiniteFibers.lean) | `ZP F X m d` (Definition 10.1), the component criterion for optimal subvarieties, pullback under finite-fiber morphisms and equivalence in the surjective case (Lemmas 10.5–10.6). |
| [Descent](DistinguishedCategories/BaseChange/Descent.lean), [BaseChange](DistinguishedCategories/BaseChange/BaseChange.lean), [Affine base change](toMathlib/AffineDimension/BaseChange.lean), [BaseChangeDimension](DistinguishedCategories/BaseChange/BaseChangeDimension.lean) | Dimension bound for the closure of a projection (Lemma 10.2), preservation of irreducibility and dimension, and characterization of special subvarieties after field extension. |
| [OptimalDescent](DistinguishedCategories/ZilberPink/OptimalDescent.lean) | Extension and descent of optimal subvarieties with unchanged defect (Lemma 10.4). |
| [OptimalFiber](DistinguishedCategories/ZilberPink/OptimalFiber.lean), [PositiveDimension](DistinguishedCategories/ZilberPink/PositiveDimension.lean) | The finiteness argument in Theorem 10.7 for positive-dimensional optimal subvarieties, including the restriction to a class of objects. |
| [TranscendenceOne](DistinguishedCategories/Transfer/TranscendenceOne.lean) | `zp_extension_one` and `finite_extension_one` prove parts (1) and (2) of Theorem 10.7 when the extension has transcendence degree at most one. |
| [Tower](DistinguishedCategories/Transfer/Tower.lean), [FieldTower](toMathlib/AlgebraicallyClosedTowers/FieldTower.lean) | Comparison of direct and iterated base change, and induction by adjoining one element at a time. |
| [Coefficients](DistinguishedCategories/BaseChange/Coefficients.lean), [AffineExtension](DistinguishedCategories/BaseChange/AffineExtension.lean), [FieldOfDefinition](DistinguishedCategories/Transfer/FieldOfDefinition.lean) | Descent to an intermediate field containing finitely many coefficients. |
| [Transfer](DistinguishedCategories/Transfer/Transfer.lean) | Both conclusions of Theorem 10.7 over arbitrary algebraically closed extensions, assuming the family condition at intermediate algebraically closed fields of finite transcendence degree. |
| [ZeroDefect](DistinguishedCategories/ZilberPink/ZeroDefect.lean) | Optimal enlargements, maximal special subvarieties and descent of defect-zero Zilber–Pink under surjective morphisms (Lemma 10.8). |
| [Singleton](DistinguishedCategories/ZilberPink/Singleton.lean) | Reduction to optimal singletons (Theorem 11.1), including the version for a class of objects. |
| [Conjectures](DistinguishedCategories/ZilberPink/Conjectures.lean) | Zilber's and Pink's formulations (Conjectures 12.1 and 12.2), the implication from finiteness to non-density (Lemma 12.3) and equivalence under (A5) (Theorem 12.4). |
| [FiniteSpan](DistinguishedCategories/Sigma/FiniteSpan.lean), [SigmaOrbit](DistinguishedCategories/Sigma/SigmaOrbit.lean) | Σ-orbits (second paper, Definition 3.1), functoriality, products, special points and the characterization by singleton components of slices (Propositions 3.2–3.5, Remark 3.6 and Lemma 3.7). |
| [SigmaSpecial](DistinguishedCategories/Sigma/SigmaSpecial.lean) | Σ-special and point-special subvarieties, the slice and starting-point criteria, and finite-fiber presentations (Definitions 5.1, 5.5 and 5.7 and Lemmas 5.2–5.4, 5.6, 5.8 and 5.10). |
| [SigmaFunctoriality](DistinguishedCategories/Sigma/SigmaFunctoriality.lean), [SigmaProduct](DistinguishedCategories/Sigma/SigmaProduct.lean) | Images, products and components of inverse images (Proposition 5.11), and enlargement inside weakly special subvarieties (Corollary 5.12). |
| [MordellLang](DistinguishedCategories/MordellLang/MordellLang.lean) | Weak and strong Mordell–Lang, the implication from strong to weak, and equivalence under the density hypothesis and (A5) (Definitions 7.1–7.2 and Lemma 7.3 of the second paper). |
| [SliceDefect](DistinguishedCategories/MordellLang/SliceDefect.lean) | Characterization of Σ-special subvarieties by defect on a slice, and the implication from Zilber–Pink on a product to strong Mordell–Lang (Theorem 7.4). |
| [SigmaOptimal](DistinguishedCategories/MordellLang/SigmaOptimal.lean) | Σ-subvarieties, Σ-atypicality and Σ-optimality, the defect identity and optimality of maximal Σ-atypical subvarieties (Definitions 7.5 and 7.7, Proposition 7.6 and Remark 7.8). |
| [SigmaLift](DistinguishedCategories/MordellLang/SigmaLift.lean), [SigmaFiniteness](DistinguishedCategories/MordellLang/SigmaFiniteness.lean) | Lift Σ-optimal subvarieties, prove their finiteness and the equivalent finite cover statement, and deduce strong Mordell–Lang (Theorems 7.9–7.10 and Corollary 7.11). |
| [WeakFiniteness](DistinguishedCategories/Optimality/WeakFiniteness.lean), [MordellLangTransfer](DistinguishedCategories/MordellLang/MordellLangTransfer.lean) | Choose surjective parameter maps and transfer strong Mordell–Lang along the two maps of a family (Lemmas 7.12–7.13). |

Theorem 10.7 is available as `transfer` for a class of objects and as `transfer_univ` for all objects of a very distinguished category. They package both conclusions as `Transfers.zp` and `Transfers.finite`. Use `Transfers.finite_of_lower_bounds` to omit the hypothesis on a preceding bound when the dimension or defect bound is zero.

Theorem 12.4 is available as `zilber_iff_pink` for fixed bounds and as `zilberConjecture_iff_pinkConjecture` for all bounds. These prove equivalence of the conjectures. Both formulations remain propositions to be established in individual categories. The locus in Pink's formulation uses an integer codimension bound so that a subvariety of defect zero gives the empty locus.

For the second paper, `sigmaOrbit F x Z` is the set of points of `Z` in the orbit of `x`. The two predicates `IsSigmaSpecial F (sigmaOrbit F x) S` and `IsSigmaPointSpecial F (sigmaOrbit F x Z) S` distinguish a presentation by a fiber over an orbit point from the presence of an orbit point in a weakly special subvariety. Under (A5), the latter implies the former. The weaker hypothesis in Remark 5.9 is available as `HasFinitePresentations F`.

The main result of Section 7 of the second paper is `finite_sigmaOptimal`. It uses weak Mordell–Lang on a class of objects satisfying `WeakFinitenessOn`. The theorem `finite_sigmaOptimal_iff_cover` relates this conclusion to the finite cover of Theorem 7.10. For a single object satisfying strong Mordell–Lang in every dimension, `SML.finite_sigmaOptimal` gives the finiteness conclusion under (A5).

### How the axioms are represented

- **(A1)** Mathlib supplies the universal property through `HasBinaryProducts C`. The functor preserves binary products in the category of schemes over `Spec K`.
- **(A2)** `fiberProductLocus` is the underlying set of the scheme equalizer inside the product. Reduction preserves this set. A finite family of distinguished images covers it exactly, and the family may be empty.
- **(A3)** The structure morphism of the image of the terminal object is an isomorphism.
- **(A4)** Each distinguished morphism has closed image and a factorization as in diagram (2.1) of the first paper. We distinguish finite morphisms from morphisms with finite fibers. We use the Krull dimensions of the irreducible scheme fibers of the middle map.
- **(A5)** `WeakFiniteness F` is a separate hypothesis. `IsVeryDistinguished F` requires it after pullback to every algebraically closed extension of finite transcendence degree in the same universe as the base field.

Subvarieties are represented by closed irreducible subsets of the underlying scheme. `Point F X` uses closed points, which Mathlib identifies with rational points via `AlgebraicGeometry.pointEquivClosedPoint`.

### Scope and limitations

The library works in characteristic zero throughout the theory of distinguished categories. The proof of Theorem 7.3(2) uses this assumption for generic smoothness. The positive characteristic version of that supporting result is outside the current scope.

The formalization skips concrete examples and arithmetic applications, including Corollary 10.9 of the first paper and Sections 4, 6 and 8 of the second paper.

## Development

Place new project modules in the relevant topic folder and import them in [`DistinguishedCategories.lean`](DistinguishedCategories.lean). Begin each file with a short module description and cite the relevant paper and statement number where applicable. Run `lake build` to check both libraries before submitting a change.

GitHub Actions checks the build on pushes and pull requests. To publish API documentation, select GitHub Actions as the Pages source and set the repository variable `DEPLOY_DOCS` to `true`. Documentation deployment then runs on pushes to the default branch.

## License

Copyright © 2026 Fabrizio Barroero. Licensed under the [Apache License 2.0](LICENSE).
