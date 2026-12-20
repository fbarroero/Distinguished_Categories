# Proposed Mathlib contributions

Each folder groups the Lean declarations for one proposed pull request. The modules import only Mathlib and other proposals listed here. The proofs use the Mathlib revision pinned in the [Lake configuration](../lakefile.toml).

Each proposal name links to a `PR.txt` with its rationale and a map from every local declaration to a suggested Mathlib file, insertion point and name. The notes distinguish existing files from proposed additions and identify helpers that could stay private. They refer to [Mathlib v4.38.0-rc2](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib).

| Proposed PR and placement notes | Main result | Files |
| --- | --- | --- |
| [IntegralImage](IntegralImage/PR.txt) | For a quasi-compact morphism with integral source, the scheme-theoretic image is integral (`AlgebraicGeometry.integral_image`). | [Image](IntegralImage/Image.lean) |
| [ReducedTensorProduct](ReducedTensorProduct/PR.txt) | Extending scalars preserves reducedness for a finite type reduced algebra over an algebraically closed field (`Algebra.reduced_tensor`). | [Reduced](ReducedTensorProduct/Reduced.lean) |
| [ClosedFibers](ClosedFibers/PR.txt) | For a locally finitely presented morphism of Noetherian schemes with Jacobson target, preirreducibility of all fibers can be checked over closed points (`AlgebraicGeometry.preirreducible_of_closed_fibers`). | [Chevalley](ClosedFibers/Chevalley.lean) |
| [GenericSmoothness](GenericSmoothness/PR.txt) | A dominant morphism of integral schemes locally of finite type over a characteristic-zero field is smooth on a dense open of the source (`AlgebraicGeometry.exists_dense_smooth_open`). | [SmoothLocus](GenericSmoothness/SmoothLocus.lean) |
| [AlgebraicallyClosedTowers](AlgebraicallyClosedTowers/PR.txt) | In an algebraically closed extension, enclose a finite set in an algebraically closed intermediate field of finite transcendence degree, preserving a property stable under steps of transcendence degree at most one (`IntermediateField.exists_intermediate_with`). | [FieldTower](AlgebraicallyClosedTowers/FieldTower.lean) |
| [AffineDimension](AffineDimension/PR.txt) | Compute Krull dimension of finite type domains over a field by transcendence degree (`Algebra.dimension_trdeg`) and prove invariance of dimension under field extension (`Algebra.ring_dimension_baseChange`). | [Trdeg](AffineDimension/Trdeg.lean), [BaseChange](AffineDimension/BaseChange.lean) |
| [AltitudeFormula](AltitudeFormula/PR.txt) | For a finite type domain over a field, the height and coheight of any prime sum to the Krull dimension (`PrimeSpectrum.altitude`). | [Altitude](AltitudeFormula/Altitude.lean) |
| [PointDimension](PointDimension/PR.txt) | Compute the dimension of a point closure by the transcendence degree of its residue field (`AlgebraicGeometry.point_dimension`) and relate transcendence degrees in fibers (`AlgebraicGeometry.pointTrdeg_fiber`). | [PointDimension](PointDimension/PointDimension.lean) |

## Suggested order

**IntegralImage** is a small, independent first PR. **AffineDimension** should precede **AltitudeFormula** and **PointDimension**, which both import `AffineDimension.Trdeg`. All other folders can be reviewed independently.

The notes suggest three new modules. Include each in Mathlib's root `Mathlib.lean` in the same PR that creates it.

| Proposal | New module |
| --- | --- |
| [AffineDimension](AffineDimension/PR.txt) | `Mathlib.RingTheory.KrullDimension.FiniteType` |
| [AltitudeFormula](AltitudeFormula/PR.txt) | `Mathlib.RingTheory.KrullDimension.Altitude` |
| [PointDimension](PointDimension/PR.txt) | `Mathlib.AlgebraicGeometry.Dimension.Point` |

## Checking the proposals

From the repository root, build all proposals or check a single module with its dependencies.

```sh
lake build toMathlib
lake build toMathlib.IntegralImage.Image
```

Before submitting a proposal, check for overlapping results on Mathlib's current branch, adapt the names and imports to the destination modules, and replace any dependencies on earlier proposals with their upstream imports.
