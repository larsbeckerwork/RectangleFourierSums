module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# Statements of the main theorems

This file imports only Mathlib. It contains the four main statements, as the
propositions `ParabolicMaximalSchwartz`, `ParabolicMaximalLp`, `TorusParabolicMaximal`
and `TorusParabolicAEConvergence` at the end of the file, together with every definition
they use. So what is proved can be read here without the rest of the project. The proofs
are in `RectangleFourierSum/Final.lean`.

The integrands in `fourier2`, `parabolicPartial` and `torusFourierCoeff` are
integrable for the inputs used in the main theorems, for every value of the
parameters. The integrability lemmas in `RectangleFourierSum/Final.lean` record these facts.

The Fourier convention is `exp(-2πi x·ξ)`, with Lebesgue measure.
The maximal function takes its supremum over all positive real radii and has values
in `ℝ≥0∞`; the maximal bounds imply finiteness almost everywhere.
The torus has period 1 in each coordinate and probability Haar measure.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators

namespace RectangleFourierSum

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
/-- The torus `(ℝ/ℤ)²`. -/
abbrev Torus := UnitAddTorus (Fin 2)

/-- The character `exp(2πi u)`. -/
def character (u : ℝ) : ℂ := Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)

/-- Explicit Euclidean Fourier integral; applied to Schwartz inputs below.
For Schwartz `f` the integrand is integrable for every `ξ`
(`RectangleFourierSum.fourier2_integrand_integrable` in `Final.lean`). -/
def fourier2 (f : Plane → ℂ) (ξ : Plane) : ℂ :=
  ∫ x, f x * character (-(x 0 * ξ 0 + x 1 * ξ 1))

/-- The closed rectangle `[-t,t] × [-t²,t²]`. -/
def parabolicRectangle (t : ℝ) : Set Plane :=
  {ξ | |ξ 0| ≤ t ∧ |ξ 1| ≤ t ^ 2}

/-- The partial Fourier integral over the parabolic rectangle.
For Schwartz `f` the integrand is integrable on the rectangle for every `t` and `x`
(`RectangleFourierSum.parabolicPartial_integrand_integrableOn` in `Final.lean`). -/
def parabolicPartial (t : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ ξ in parabolicRectangle t,
    fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

/-- The supremum over all positive real radii, with values in `ℝ≥0∞`. -/
def parabolicMaximal (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal ‖parabolicPartial t f x‖

/-- The `L^p` norm of an extended nonnegative function, for a finite real `p > 0`. -/
def nonnegativeLpNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ) (F : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, (F x) ^ p ∂μ) ^ (1 / p)

/-- Concrete Schwartz-class formulation of the Euclidean main theorem. -/
def SchwartzMaximalBound (p C : ℝ) : Prop :=
  ∀ f : SchwartzMap Plane ℂ,
    nonnegativeLpNorm volume p (parabolicMaximal f) ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- An extension of the partial Fourier integrals to `L^p`. For general `L^p` inputs
the Fourier integral need not be defined pointwise, so the extension is stated
explicitly: `S t` is a.e. measurable, respects a.e. equality, is linear a.e., agrees
a.e. with `parabolicPartial t` on Schwartz functions, and for a.e. `x` the trajectory
`t ↦ S t f x` is continuous on `t > 0`. The bound in `ParabolicMaximalLp` makes each
`S t` a bounded operator on `L^p`. -/
structure ParabolicLpExtension (p : ℝ) where
  S : ℝ → (Plane → ℂ) → Plane → ℂ
  measurable : ∀ t, 0 < t → ∀ f, MemLp f (ENNReal.ofReal p) volume →
    AEStronglyMeasurable (S t f) volume
  congr_ae : ∀ t, 0 < t → ∀ f g,
    MemLp f (ENNReal.ofReal p) volume → MemLp g (ENNReal.ofReal p) volume →
    f =ᵐ[volume] g → S t f =ᵐ[volume] S t g
  linear_ae : ∀ t, 0 < t → ∀ (a b : ℂ) f g,
    MemLp f (ENNReal.ofReal p) volume → MemLp g (ENNReal.ofReal p) volume →
    S t (fun x ↦ a * f x + b * g x) =ᵐ[volume]
      fun x ↦ a * S t f x + b * S t g x
  agrees_on_schwartz : ∀ (f : SchwartzMap Plane ℂ) t, 0 < t →
    S t f =ᵐ[volume] parabolicPartial t f
  continuous_trajectory : ∀ f, MemLp f (ENNReal.ofReal p) volume →
    ∀ᵐ x ∂volume, ContinuousOn (fun t ↦ S t f x) (Ioi 0)

/-- The maximal function of an `L^p` extension: the supremum over all real `t > 0`. -/
def ParabolicLpExtension.maximal {p : ℝ} (T : ParabolicLpExtension p)
    (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal ‖T.S t f x‖

/-- Product probability Haar measure on `(ℝ/ℤ)²`. -/
def torusMeasure : Measure Torus :=
  Measure.pi (fun _ : Fin 2 ↦ AddCircle.haarAddCircle)

instance isProbabilityMeasure_torusMeasure : IsProbabilityMeasure torusMeasure := by
  unfold torusMeasure
  infer_instance

/-- Fourier coefficient on the torus.  For `f ∈ L^p`, `1 < p`, the integrand is integrable
for every `k` (`RectangleFourierSum.torusFourierCoeff_integrand_integrable` in `Final.lean`). -/
def torusFourierCoeff (f : Torus → ℂ) (k : Fin 2 → ℤ) : ℂ :=
  ∫ x, f x * conj (UnitAddTorus.mFourier k x) ∂torusMeasure

/-- Fourier partial sum over integer frequencies with `|k₁| ≤ n` and `|k₂| ≤ n²`. -/
def torusPartial (n : ℕ) (f : Torus → ℂ) (x : Torus) : ℂ :=
  ∑ k₁ ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    ∑ k₂ ∈ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2),
      torusFourierCoeff f ![k₁, k₂] * UnitAddTorus.mFourier ![k₁, k₂] x

/-- The maximal function of the torus partial sums: the supremum over all `n ≥ 1`. -/
def torusMaximal (f : Torus → ℂ) (x : Torus) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), ENNReal.ofReal ‖torusPartial n f x‖

/-! ## The four main statements

Each is proved in `RectangleFourierSum/Final.lean`, as the theorem named in its docstring. -/

/-- The Euclidean maximal inequality for Schwartz functions: for every real `p > 1`
there is a constant `C`, depending only on `p`, with `‖M f‖_p ≤ C ‖f‖_p` for all
Schwartz functions `f` on the plane. Proved as `RectangleFourierSum.parabolic_maximal_schwartz`. -/
def ParabolicMaximalSchwartz : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ SchwartzMaximalBound p C

/-- The Euclidean maximal inequality on `L^p`: for every real `p > 1` there are a
constant `C`, depending only on `p`, and an extension `T` of the partial Fourier
integrals to `L^p` whose maximal function satisfies `‖T.maximal f‖_p ≤ C ‖f‖_p` for
all `f ∈ L^p`. Proved as `RectangleFourierSum.parabolic_maximal_lp`. -/
def ParabolicMaximalLp : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ ∃ T : ParabolicLpExtension p,
    ∀ f : Plane → ℂ, MemLp f (ENNReal.ofReal p) volume →
      nonnegativeLpNorm volume p (T.maximal f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- The torus maximal inequality: for every real `p > 1` there is a constant `C`,
depending only on `p`, with `‖sup_{n ≥ 1} |S_n f|‖_p ≤ C ‖f‖_p` for all
`f ∈ L^p(𝕋²)`. Proved as `RectangleFourierSum.torus_parabolic_maximal`. -/
def TorusParabolicMaximal : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ f : Torus → ℂ,
    MemLp f (ENNReal.ofReal p) torusMeasure →
    nonnegativeLpNorm torusMeasure p (torusMaximal f) ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) torusMeasure

/-- Almost-everywhere convergence on the torus: for every real `p > 1` and every
`f ∈ L^p(𝕋²)`, the partial sums `S_n f` converge to `f` almost everywhere.
Proved as `RectangleFourierSum.torus_parabolic_ae_convergence`. -/
def TorusParabolicAEConvergence : Prop :=
  ∀ p : ℝ, 1 < p → ∀ f : Torus → ℂ, MemLp f (ENNReal.ofReal p) torusMeasure →
    ∀ᵐ x ∂torusMeasure,
      Tendsto (fun n : ℕ ↦ torusPartial n f x) atTop (𝓝 (f x))

end RectangleFourierSum
