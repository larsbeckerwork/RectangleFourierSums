module

public import RectangleFourierSum.Discretization.GenModelTree
public import RectangleFourierSum.Discretization.ConeDiscretization

@[expose] public section

/-! # Discretization and the analytic reduction

The tree modules prove `four_orientation_finite_model_bound`; the cone module
proves `complete_discretization_given_orientation_bound`. Their combination
discharges the finite-model hypotheses of `parabolic_maximal_conditional`. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform

namespace RectangleFourierSum.Internal.Discretization
open RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-- `parabolic_maximal_conditional` with its finite rational bound proved by the
    discretization. -/
theorem parabolic_maximal_conditional_from_discretization
    (hinterp : RestrictedInterpolation)
    (htrans : ∀ p : ℝ, 1 < p → ∃ A > 0, RectangularMaximalTransference p A)
    (hdense : ∀ p : ℝ, 1 < p → PolynomialDensity p) :
    ∀ p : ℝ, 1 < p → MainConclusions p :=
  parabolic_maximal_conditional
    (fun p p₀ h ↦ complete_discretization_given_orientation_bound p p₀ h
      (four_orientation_finite_model_bound p p₀ h))
    hinterp htrans hdense

end RectangleFourierSum.Internal.Discretization
