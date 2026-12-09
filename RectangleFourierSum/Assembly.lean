module

public import RectangleFourierSum.Maximal
public import RectangleFourierSum.CarlesonHunt
public import RectangleFourierSum.VectorValued
public import RectangleFourierSum.LpTorus
public import RectangleFourierSum.Diagonal
public import RectangleFourierSum.Discretization

@[expose] public section

/-!
# Unconditional assembly of the main theorem

`parabolic_maximal_conditional` takes four hypotheses. Each is discharged by a
theorem proved elsewhere in the project:

* `hreduce`            : `complete_discretization_given_orientation_bound`, applied to
  `four_orientation_finite_model_bound`
* `hinterp`            : `restricted_interpolation_holds` (from `restricted_weak_interpolation_proof`)
* `htrans`             : `rectangular_transference_holds` (from `rectangular_maximal_transference_proof`)
* `hdense`             : `polynomial_density_holds` (from `torus_polynomial_density_proof`)

-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace RectangleFourierSum.Internal.Assembly

/-- `parabolic_maximal_conditional`, unconditional form: all four main conclusions for every `p > 1`. -/
theorem parabolic_maximal_assembly : ∀ p : ℝ, 1 < p → MainConclusions p :=
  Discretization.parabolic_maximal_conditional_from_discretization
    Maximal.restricted_interpolation_holds
    LpTorus.rectangular_transference_holds
    LpTorus.polynomial_density_holds

end RectangleFourierSum.Internal.Assembly
