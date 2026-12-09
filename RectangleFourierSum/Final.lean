module

public import RectangleFourierSum.Assembly

@[expose] public section

/-! # The four main theorems

The four statements, and every definition they use, are in `RectangleFourierSum/Statements.lean`,
which imports only Mathlib. Each theorem below proves one of those statements, and
each proof is a component of `Internal.Assembly.parabolic_maximal_assembly`.

## Integrability

The three Bochner integrands used in the main statements are integrable for every
value of their parameters:

* `fourier2_integrand_integrable` treats the Fourier transform of a Schwartz function;
* `parabolicPartial_integrand_integrableOn` treats its partial Fourier integral;
* `torusFourierCoeff_integrand_integrable` treats the Fourier coefficients of
  `f ∈ L^p(𝕋²)` for `1 < p`.

Thus Mathlib's convention of assigning zero to a non-integrable Bochner integral
does not enter these statements. The lower Lebesgue integrals defining the norms
are extended nonnegative integrals. The maximal bounds imply that the maximal
functions are finite almost everywhere.

For general Euclidean `L^p` inputs, `parabolic_maximal_lp` supplies an extension
`T.S t` agreeing with `parabolicPartial t` on Schwartz functions. Linearity and the
maximal bound imply that, for each `t > 0`, `T.S t f` is the `L^p` limit of
`parabolicPartial t g` as Schwartz functions `g` approach `f` in `L^p`. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators

namespace RectangleFourierSum

/-! ## Integrability of the integrands (see the module docstring) -/

/-- The integrand of `fourier2 f ξ` is integrable for every Schwartz function `f`
    and every frequency `ξ`. -/
theorem fourier2_integrand_integrable (f : SchwartzMap Plane ℂ) (ξ : Plane) :
    Integrable (fun x ↦ f x * character (-(x 0 * ξ 0 + x 1 * ξ 1))) := by
  refine (f.integrable (μ := volume)).mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact f.continuous.aestronglyMeasurable.mul
      ((Internal.continuous_character.comp (by fun_prop)).aestronglyMeasurable)
  · rw [norm_mul, Internal.norm_character, mul_one]

/-- The integrand of `parabolicPartial t f x` is integrable on `parabolicRectangle t`
    for every Schwartz function `f`, radius `t` and point `x`. In fact it is integrable
    on the whole plane, since `fourier2 f` is a Schwartz function. -/
theorem parabolicPartial_integrand_integrableOn (f : SchwartzMap Plane ℂ) (t : ℝ) (x : Plane) :
    IntegrableOn (fun ξ ↦ fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
      (parabolicRectangle t) :=
  (Internal.fourier2_character_integrable f x).integrableOn

/-- The integrand of `torusFourierCoeff f k` is integrable for every `f ∈ L^p(𝕋²)`
    with `1 < p` and every frequency `k`, since `L^p ⊆ L^1` on the probability space `𝕋²`. -/
theorem torusFourierCoeff_integrand_integrable (p : ℝ) (hp : 1 < p) (f : Torus → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) torusMeasure) (k : Fin 2 → ℤ) :
    Integrable (fun x ↦ f x * conj (UnitAddTorus.mFourier k x)) torusMeasure := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  exact Internal.torus_character_mul_integrable f (hf.integrable h1) k

/-! ## The main theorems -/

/-- The Euclidean maximal inequality for Schwartz functions, with a constant
    depending only on `p`. -/
theorem parabolic_maximal_schwartz : ParabolicMaximalSchwartz := fun p hp ↦
  (Internal.Assembly.parabolic_maximal_assembly p hp).1

/-- The Euclidean maximal inequality for an extension to `L^p`, for every real
    `p > 1`. The constant depends only on `p`. -/
theorem parabolic_maximal_lp : ParabolicMaximalLp := fun p hp ↦
  (Internal.Assembly.parabolic_maximal_assembly p hp).2.1

/-- The torus maximal inequality, with a constant depending only on `p`. -/
theorem torus_parabolic_maximal : TorusParabolicMaximal := fun p hp ↦
  (Internal.Assembly.parabolic_maximal_assembly p hp).2.2.1

/-- The parabolic Fourier partial sums converge to `f` almost everywhere on the torus. -/
theorem torus_parabolic_ae_convergence : TorusParabolicAEConvergence := fun p hp ↦
  (Internal.Assembly.parabolic_maximal_assembly p hp).2.2.2

end RectangleFourierSum
