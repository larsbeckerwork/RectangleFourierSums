module

public import RectangleFourierSum

@[expose] public section

/-! # Axiom check

Run `lake env lean CheckAxioms.lean` after `lake build`.

The file checks the four statements of `RectangleFourierSum/Statements.lean`
and the three integrability signatures. All seven proofs must depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. Lean reports an error, and exits with a
nonzero code, if any of them depends on another axiom (in particular on `sorryAx`). -/

open Lean Elab Command in
/-- Fails unless each listed theorem depends only on the three standard axioms. -/
elab "#assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← liftCoreM <| collectAxioms n
    let bad := axs.filter fun a => a ∉ [``propext, ``Classical.choice, ``Quot.sound]
    unless bad.isEmpty do
      throwError "{n} depends on non-standard axioms: {bad}"
    logInfo m!"{n} depends only on standard axioms: {axs}"

example : RectangleFourierSum.ParabolicMaximalSchwartz := RectangleFourierSum.parabolic_maximal_schwartz
example : RectangleFourierSum.ParabolicMaximalLp := RectangleFourierSum.parabolic_maximal_lp
example : RectangleFourierSum.TorusParabolicMaximal := RectangleFourierSum.torus_parabolic_maximal
example : RectangleFourierSum.TorusParabolicAEConvergence := RectangleFourierSum.torus_parabolic_ae_convergence

section IntegrabilitySignatures

open MeasureTheory RectangleFourierSum
open scoped ENNReal ComplexConjugate

example (f : SchwartzMap Plane ℂ) (ξ : Plane) :
    Integrable (fun x ↦ f x * character (-(x 0 * ξ 0 + x 1 * ξ 1))) :=
  fourier2_integrand_integrable f ξ

example (f : SchwartzMap Plane ℂ) (t : ℝ) (x : Plane) :
    IntegrableOn (fun ξ ↦ fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
      (parabolicRectangle t) :=
  parabolicPartial_integrand_integrableOn f t x

example (p : ℝ) (hp : 1 < p) (f : Torus → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) torusMeasure) (k : Fin 2 → ℤ) :
    Integrable (fun x ↦ f x * conj (UnitAddTorus.mFourier k x)) torusMeasure :=
  torusFourierCoeff_integrand_integrable p hp f hf k

end IntegrabilitySignatures


#assert_standard_axioms
  RectangleFourierSum.parabolic_maximal_schwartz
  RectangleFourierSum.parabolic_maximal_lp
  RectangleFourierSum.torus_parabolic_maximal
  RectangleFourierSum.torus_parabolic_ae_convergence
  RectangleFourierSum.fourier2_integrand_integrable
  RectangleFourierSum.parabolicPartial_integrand_integrableOn
  RectangleFourierSum.torusFourierCoeff_integrand_integrable
