module

public import RectangleFourierSum.CarlesonHunt

@[expose] public section

/-! # Vector-valued bounds

Vector-valued (square-function) bounds via Rubio de Francia weights, weighted
Calderón--Zygmund estimates and `A_q` classes.

* Cubes are the closed axis-parallel cubes `{y | ∀ i, |y i - a i| ≤ h}`, `h > 0`,
  used in `cubeMaximal`; rectangles are the closed boxes `box a b` of `strongMaximal`.
* `A_q` classes are concrete averaged inequalities (`AqWeight`, `AqRectWeight`).
* Weighted norms are `ENNReal` lintegrals `(∫⁻ F^q w)^(1/q)`.
* The general sparse/weighted lemmas (`grand_modulated_operator_weak_bound`,
  `modulated_sparse_domination`, `sparse_weighted_square_bound`,
  `modulated_bounds_for_rubio_weights`) quantify over an explicit operator
  `T0 : (X d → ℂ) → X d → ℂ` subject to concrete hypotheses (CZ kernel bounds, the
  off-support kernel representation, linearity and the scalar weak-type inequality
  on bounded compactly supported measurable inputs). Their constants are chosen before
  the kernel, the operator, the finite modulation set, the weight and the input.
* Vector-valued estimates use square functions of finite families `Fin n → _`, with
  constants chosen before `n`; countable families use `ENNReal` sums. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate FourierTransform
namespace RectangleFourierSum.Internal.Vector
open RectangleFourierSum.Internal.Maximal
attribute [local instance] Classical.propDecidable

/-! ## Weights -/

/-- The closed cube with center `a` and half-side `h` (the cubes of `cubeMaximal`). -/
def cubeSet {d : ℕ} (a : X d) (h : ℝ) : Set (X d) := {y | ∀ i, |y i - a i| ≤ h}

/-- Real average over the closed cube `cubeSet a h`. -/
def cubeAvg {d : ℕ} (w : X d → ℝ) (a : X d) (h : ℝ) : ℝ :=
  (∫ y in cubeSet a h, w y) / (2 * h) ^ d

/-- Real average over the closed box `box a b`. -/
def boxAvg (w : Plane → ℝ) (a b : Plane) : ℝ :=
  (∫ y in box a b, w y) / ((b 0 - a 0) * (b 1 - a 1))

/-- `w ∈ A_q` over cubes with characteristic at most `K`, `σ = w^{-1/(q-1)}`:
positivity a.e., local integrability of `w` and `σ`, and
`(avg_Q w)(avg_Q σ)^{q-1} ≤ K` for every cube `Q`. -/
def AqWeight (d : ℕ) (q : ℝ) (w : X d → ℝ) (K : ℝ) : Prop :=
  (∀ᵐ x ∂volume, 0 < w x) ∧ LocallyIntegrable w volume ∧
  LocallyIntegrable (fun x ↦ w x ^ (-1 / (q - 1))) volume ∧
  ∀ (a : X d) (h : ℝ), 0 < h →
    cubeAvg w a h * cubeAvg (fun x ↦ w x ^ (-1 / (q - 1))) a h ^ (q - 1) ≤ K

/-- The strong (rectangle) `A_q` class on the plane, with characteristic at most `K`. -/
def AqRectWeight (q : ℝ) (w : Plane → ℝ) (K : ℝ) : Prop :=
  (∀ᵐ x ∂volume, 0 < w x) ∧ LocallyIntegrable w volume ∧
  LocallyIntegrable (fun x ↦ w x ^ (-1 / (q - 1))) volume ∧
  ∀ a b : Plane, (∀ i, a i < b i) →
    boxAvg w a b * boxAvg (fun x ↦ w x ^ (-1 / (q - 1))) a b ^ (q - 1) ≤ K

/-- Weighted `L^q(w)` norm of an extended nonnegative function. -/
def weightedNorm {d : ℕ} (w : X d → ℝ) (q : ℝ) (F : X d → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, F x ^ q * ENNReal.ofReal (w x)) ^ (1 / q)

lemma q01_strong {d : ℕ} (μ : Measure (X d)) [IsLocallyFiniteMeasure μ] (r : Fin d → Fin 3)
    (K : Finset ℤ) (φ : X d → ℝ≥0∞) (hφ : Measurable φ) (p : ℝ) (hp : 1 < p) :
    ∫⁻ x, m01Max μ r K φ x ^ p ∂μ ≤ ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, φ x ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hc0 : ENNReal.ofReal (p / (p - 1)) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (by simp; positivity) ENNReal.ofReal_ne_top).ne'
  by_cases hI : ∫⁻ x, φ x ^ p ∂μ = ⊤
  · rw [hI, ENNReal.mul_top hc0]; exact le_top
  have hfin : ∀ᵐ x ∂μ, φ x < ⊤ := by
    filter_upwards [ae_lt_top (hφ.pow_const p) hI] with x hx
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos hp0] at hx
    exact lt_irrefl _ hx
  set h : X d → ℂ := fun y => ((φ y).toReal : ℂ) with hhdef
  have hhm : AEStronglyMeasurable h μ :=
    (Complex.measurable_ofReal.comp hφ.ennreal_toReal).aestronglyMeasurable
  have hae : ∀ᵐ y ∂μ, ‖h y‖ₑ = φ y := by
    filter_upwards [hfin] with y hy
    rw [hhdef, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  have hM : m01Max μ r K φ = dyadicMaximalMeasure μ r K h := by
    funext x
    unfold m01Max dyadicMaximalMeasure
    congr 1; funext Q; congr 1; funext _
    rw [lintegral_congr_ae (ae_restrict_of_ae hae)]
  have key := (dyadic_maximal_arbitrary_measure d μ r K h hhm).2.2 p hp
  rw [← hM, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hhm,
    ENNReal.toReal_ofReal hp0.le, lintegral_congr_ae (hae.mono fun y hy => by rw [hy]),
    nonnegativeLpNorm] at key
  have := ENNReal.rpow_le_rpow key hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one] at this

lemma q01_D_le {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) :
    m02D g x ≤ ⨆ (r : Fin d → Fin 3) (N : ℕ), m01Max volume r (Finset.Icc (-(N:ℤ)) N) g x := by
  unfold m02D
  refine iSup₂_le fun Q hxQ => le_iSup_of_le Q.grid (le_iSup_of_le Q.k.natAbs ?_)
  unfold m01Max
  refine le_iSup₂_of_le (f := fun (Q' : Cube d)
    (_ : Q'.grid = Q.grid ∧ Q'.k ∈ Finset.Icc (-(Q.k.natAbs:ℤ)) Q.k.natAbs ∧ x ∈ Q'.set) =>
      (∫⁻ y in Q'.set, g y) / volume Q'.set) Q ⟨rfl, ?_, hxQ⟩ le_rfl
  simp only [Finset.mem_Icc]; omega

lemma q01_mono {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (g : X d → ℝ≥0∞) (x : X d) :
    Monotone fun N : ℕ => m01Max μ r (Finset.Icc (-(N:ℤ)) N) g x := by
  intro N M hNM
  unfold m01Max
  refine iSup₂_mono' fun Q hQ => ⟨Q, ⟨hQ.1, ?_, hQ.2.2⟩, le_rfl⟩
  have := Finset.mem_Icc.mp hQ.2.1
  simp only [Finset.mem_Icc]; omega

lemma q01_S_ne {d : ℕ} (q : ℝ) (W S : X d → ℝ≥0∞)
    (hW : ∀ᵐ x, W x ≠ 0 ∧ W x ≠ ⊤) (hWS : ∀ᵐ x, S x = W x ^ (-1 / (q - 1))) :
    ∀ᵐ x, S x ≠ 0 ∧ S x ≠ ⊤ := by
  filter_upwards [hW, hWS] with x h1 h2
  rw [h2]
  refine ⟨(ENNReal.rpow_pos (pos_iff_ne_zero.mpr h1.1) h1.2).ne', ?_⟩
  rw [Ne, ENNReal.rpow_eq_top_iff]
  tauto

lemma q01_cube {d : ℕ} (q : ℝ) (hq : 1 < q) (W S g : X d → ℝ≥0∞) (hWm : Measurable W)
    (hSm : Measurable S) (hgm : Measurable g)
    (hW : ∀ᵐ x, W x ≠ 0 ∧ W x ≠ ⊤) (hWS : ∀ᵐ x, S x = W x ^ (-1 / (q - 1)))
    (κ : ℝ≥0∞) (hκ : κ ≠ ⊤) (r : Fin d → Fin 3) (K : Finset ℤ) (Q : Cube d)
    (hQ : Q.grid = r ∧ Q.k ∈ K)
    (hAq : (∫⁻ y in Q.set, W y) / volume Q.set *
      ((∫⁻ y in Q.set, S y) / volume Q.set) ^ (q - 1) ≤ κ) :
    ((∫⁻ y in Q.set, g y) / volume Q.set) ^ (q - 1) ≤
      κ * ((∫⁻ y in Q.set, m01Max (volume.withDensity S) r K (fun z => g z / S z) y ^ (q - 1) /
        W y ∂(volume.withDensity W)) / (volume.withDensity W) Q.set) := by
  have hq1 : 0 < q - 1 := by linarith
  have hS := q01_S_ne q W S hW hWS
  have hQm := m01_measurableSet_cube Q
  set V := volume Q.set with hVdef
  have hV0 : V ≠ 0 := by
    rw [hVdef, m02_volume, Cube.vol]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (pow2_pos Q.k) d)).ne'
  have hVt : V ≠ ⊤ := by rw [hVdef, m02_volume]; exact ENNReal.ofReal_ne_top
  have hpos_int : ∀ F : X d → ℝ≥0∞, Measurable F → (∀ᵐ x, F x ≠ 0) →
      ∫⁻ y in Q.set, F y ≠ 0 := by
    intro F hF hF0 h0
    rw [lintegral_eq_zero_iff hF] at h0
    have h1 : ∀ᵐ y ∂volume.restrict Q.set, False := by
      filter_upwards [h0, ae_restrict_of_ae hF0] with y h1 h2; exact h2 h1
    have h2 := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h1)
    rw [Measure.restrict_eq_zero] at h2; exact hV0 h2
  set wQ := ∫⁻ y in Q.set, W y with hwQ
  set sQ := ∫⁻ y in Q.set, S y with hsQ
  have hw0 : wQ ≠ 0 := hpos_int W hWm (hW.mono fun x hx => hx.1)
  have hs0 : sQ ≠ 0 := hpos_int S hSm (hS.mono fun x hx => hx.1)
  have hwt : wQ ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.top_div_of_ne_top hVt, ENNReal.top_mul
      (ENNReal.rpow_pos_of_nonneg (ENNReal.div_pos hs0 hVt) hq1.le).ne'] at hAq
    exact hκ (top_le_iff.mp hAq)
  have hst : sQ ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.top_div_of_ne_top hVt, ENNReal.top_rpow_of_pos hq1,
      ENNReal.mul_top (ENNReal.div_pos hw0 hVt).ne'] at hAq
    exact hκ (top_le_iff.mp hAq)
  set a := ∫⁻ y in Q.set, g y with ha
  have hIa : ∫⁻ y in Q.set, g y / S y ∂(volume.withDensity S) = a := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hSm (g := fun y => g y / S y)
      (hgm.div hSm) hQm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hS] with y hy
    simp only [Pi.mul_apply]; exact ENNReal.mul_div_cancel hy.1 hy.2
  set v := m01Max (volume.withDensity S) r K (fun z => g z / S z) with hvdef
  have hAv : ∀ y ∈ Q.set, a / sQ ≤ v y := by
    intro y hy
    have := le_iSup₂ (f := fun (Q' : Cube d) (_ : Q'.grid = r ∧ Q'.k ∈ K ∧ y ∈ Q'.set) =>
      (∫⁻ z in Q'.set, g z / S z ∂(volume.withDensity S)) / (volume.withDensity S) Q'.set)
      Q ⟨hQ.1, hQ.2, hy⟩
    rw [hIa, withDensity_apply _ hQm] at this
    exact this
  set B := ∫⁻ y in Q.set, v y ^ (q - 1) with hBdef
  have hB : (a / sQ) ^ (q - 1) * V ≤ B := by
    calc (a / sQ) ^ (q - 1) * V = ∫⁻ y in Q.set, (a / sQ) ^ (q - 1) := by
          rw [setLIntegral_const]
      _ ≤ B := setLIntegral_mono' hQm fun y hy => ENNReal.rpow_le_rpow (hAv y hy) hq1.le
  have hBφ : ∫⁻ y in Q.set, v y ^ (q - 1) / W y ∂(volume.withDensity W) = B := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hWm (g := fun y => v y ^ (q - 1) / W y)
      (((m01_measurable _ r K _).pow_const _).div hWm) hQm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hW] with y hy
    simp only [Pi.mul_apply]; exact ENNReal.mul_div_cancel hy.1 hy.2
  rw [hBφ, withDensity_apply _ hQm]
  have e1 : (sQ / V) * (a / sQ) = a / V := by
    simp only [div_eq_mul_inv]
    calc sQ * V⁻¹ * (a * sQ⁻¹) = a * V⁻¹ * (sQ * sQ⁻¹) := by ring
      _ = a * V⁻¹ := by rw [ENNReal.mul_inv_cancel hs0 hst, mul_one]
  have e2 : (V / wQ) * (wQ / V) = 1 := by
    simp only [div_eq_mul_inv]
    calc V * wQ⁻¹ * (wQ * V⁻¹) = (V * V⁻¹) * (wQ * wQ⁻¹) := by ring
      _ = 1 := by rw [ENNReal.mul_inv_cancel hV0 hVt, ENNReal.mul_inv_cancel hw0 hwt, one_mul]
  have h2 : (sQ / V) ^ (q - 1) ≤ (V / wQ) * κ := by
    calc (sQ / V) ^ (q - 1) = (V / wQ) * ((wQ / V) * (sQ / V) ^ (q - 1)) := by
          rw [← mul_assoc, e2, one_mul]
      _ ≤ (V / wQ) * κ := by gcongr
  have h3 : (a / sQ) ^ (q - 1) ≤ B / V :=
    (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt)).mpr hB
  calc (a / V) ^ (q - 1) = (sQ / V) ^ (q - 1) * (a / sQ) ^ (q - 1) := by
        rw [← e1, ENNReal.mul_rpow_of_nonneg _ _ hq1.le]
    _ ≤ (V / wQ) * κ * (B / V) := mul_le_mul' h2 h3
    _ = κ * (B / wQ) := by
        simp only [div_eq_mul_inv]
        calc V * wQ⁻¹ * κ * (B * V⁻¹) = κ * (B * wQ⁻¹) * (V * V⁻¹) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hV0 hVt, mul_one]

lemma q01_grid {d : ℕ} (q : ℝ) (hq : 1 < q) (W S g : X d → ℝ≥0∞) (hWm : Measurable W)
    (hSm : Measurable S) (hgm : Measurable g)
    (hW : ∀ᵐ x, W x ≠ 0 ∧ W x ≠ ⊤) (hWS : ∀ᵐ x, S x = W x ^ (-1 / (q - 1)))
    [IsLocallyFiniteMeasure (volume.withDensity W)]
    [IsLocallyFiniteMeasure (volume.withDensity S)]
    (κ : ℝ≥0∞) (hκ : κ ≠ ⊤)
    (hAq : ∀ Q : Cube d, (∫⁻ y in Q.set, W y) / volume Q.set *
      ((∫⁻ y in Q.set, S y) / volume Q.set) ^ (q - 1) ≤ κ)
    (r : Fin d → Fin 3) (K : Finset ℤ) :
    ∫⁻ x, m01Max volume r K g x ^ q * W x ≤
      κ ^ (q / (q - 1)) * (ENNReal.ofReal q ^ (q / (q - 1)) * ENNReal.ofReal (q / (q - 1)) ^ q) *
        ∫⁻ x, g x ^ q * W x := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hS := q01_S_ne q W S hW hWS
  set p' := q / (q - 1) with hp'
  have hp'0 : 0 < p' := by positivity
  have hp'1 : 1 < p' := by rw [hp', one_lt_div hq1]; linarith
  set v := m01Max (volume.withDensity S) r K (fun z => g z / S z) with hvdef
  have hvm : Measurable v := m01_measurable _ _ _ _
  set φ := fun y => v y ^ (q - 1) / W y with hφdef
  have hφm : Measurable φ := (hvm.pow_const _).div hWm
  have hMm : Measurable (m01Max volume r K g) := m01_measurable _ _ _ _
  have hpt : ∀ x, m01Max volume r K g x ^ q ≤
      κ ^ p' * m01Max (volume.withDensity W) r K φ x ^ p' := by
    intro x
    have h1 : m01Max volume r K g x ≤ (κ * m01Max (volume.withDensity W) r K φ x) ^ (q - 1)⁻¹ := by
      refine iSup₂_le fun Q hQ => ?_
      rw [ENNReal.le_rpow_inv_iff hq1]
      refine (q01_cube q hq W S g hWm hSm hgm hW hWS κ hκ r K Q ⟨hQ.1, hQ.2.1⟩ (hAq Q)).trans ?_
      gcongr
      exact le_iSup₂ (f := fun (Q' : Cube d) (_ : Q'.grid = r ∧ Q'.k ∈ K ∧ x ∈ Q'.set) =>
        (∫⁻ z in Q'.set, φ z ∂(volume.withDensity W)) / (volume.withDensity W) Q'.set) Q hQ
    calc m01Max volume r K g x ^ q
        ≤ ((κ * m01Max (volume.withDensity W) r K φ x) ^ (q - 1)⁻¹) ^ q :=
          ENNReal.rpow_le_rpow h1 hq0.le
      _ = κ ^ p' * m01Max (volume.withDensity W) r K φ x ^ p' := by
          rw [← ENNReal.rpow_mul, inv_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hp'0.le]
  have hpq : p' / (p' - 1) = q := by
    rw [hp']; field_simp; ring
  have e : (q - 1) * p' = q := by rw [hp']; field_simp
  have e' : 1 + -p' = -1 / (q - 1) := by rw [hp']; field_simp; ring
  calc ∫⁻ x, m01Max volume r K g x ^ q * W x
      = ∫⁻ x, m01Max volume r K g x ^ q ∂(volume.withDensity W) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hWm (hMm.pow_const _)]
        congr 1; funext x; simp only [Pi.mul_apply]; ring
    _ ≤ ∫⁻ x, κ ^ p' * m01Max (volume.withDensity W) r K φ x ^ p' ∂(volume.withDensity W) :=
        lintegral_mono hpt
    _ = κ ^ p' * ∫⁻ x, m01Max (volume.withDensity W) r K φ x ^ p' ∂(volume.withDensity W) :=
        lintegral_const_mul _ ((m01_measurable _ _ _ _).pow_const _)
    _ ≤ κ ^ p' * (ENNReal.ofReal (p' / (p' - 1)) ^ p' *
          ∫⁻ x, φ x ^ p' ∂(volume.withDensity W)) := by
        gcongr; exact q01_strong _ r K φ hφm p' hp'1
    _ = κ ^ p' * (ENNReal.ofReal q ^ p' * ∫⁻ x, v x ^ q ∂(volume.withDensity S)) := by
        rw [hpq]
        congr 2
        rw [lintegral_withDensity_eq_lintegral_mul _ hWm (hφm.pow_const _),
          lintegral_withDensity_eq_lintegral_mul _ hSm (hvm.pow_const _)]
        apply lintegral_congr_ae
        filter_upwards [hW, hWS] with y h1 h2
        simp only [Pi.mul_apply, hφdef]
        rw [h2, ENNReal.div_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul, e, div_eq_mul_inv,
          ← ENNReal.rpow_neg, ← e', ENNReal.rpow_add _ _ h1.1 h1.2, ENNReal.rpow_one]
        ring
    _ ≤ κ ^ p' * (ENNReal.ofReal q ^ p' * (ENNReal.ofReal (q / (q - 1)) ^ q *
          ∫⁻ x, (g x / S x) ^ q ∂(volume.withDensity S))) := by
        gcongr; exact q01_strong _ r K _ (hgm.div hSm) q hq
    _ = _ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hSm (g := fun x => (g x / S x) ^ q)
          ((hgm.div hSm).pow_const _)]
        have : ∫⁻ x, (S * fun x => (g x / S x) ^ q) x = ∫⁻ x, g x ^ q * W x := by
          apply lintegral_congr_ae
          filter_upwards [hS, hWS] with y h1 h2
          simp only [Pi.mul_apply]
          rw [ENNReal.div_rpow_of_nonneg _ _ hq0.le, div_eq_mul_inv, ← ENNReal.rpow_neg]
          have h3 : S y * (g y ^ q * S y ^ (-q)) = g y ^ q * S y ^ (1 + -q) := by
            rw [ENNReal.rpow_add _ _ h1.1 h1.2, ENNReal.rpow_one]; ring
          rw [h3, h2, ← ENNReal.rpow_mul, show -1 / (q - 1) * (1 + -q) = 1 by field_simp; ring,
            ENNReal.rpow_one]
        rw [this]; ring

lemma q01_locFin {d : ℕ} (f f' : X d → ℝ) (hf : LocallyIntegrable f volume)
    (hff : f =ᵐ[volume] f') :
    IsLocallyFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (f' x)) := by
  refine ⟨fun x => ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩⟩
  rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  have hi : IntegrableOn f' (Metric.closedBall x 1) volume :=
    (hf.integrableOn_isCompact (isCompact_closedBall x 1)).congr_fun_ae (ae_restrict_of_ae hff)
  exact hi.lintegral_lt_top

lemma q01_cubeSet_eq {d : ℕ} (c : X d) (h : ℝ) :
    cubeSet c h = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.pi univ fun i => Icc (c i - h) (c i + h)) := by
  ext y
  simp only [cubeSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  change _ ↔ c i - h ≤ y i ∧ y i ≤ c i + h
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma q01_cube_compact {d : ℕ} (c : X d) (h : ℝ) : IsCompact (cubeSet c h) := by
  rw [q01_cubeSet_eq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun i => isCompact_Icc)

lemma q01_cube_volume {d : ℕ} (a : X d) (h : ℝ) (hh : 0 ≤ h) :
    volume (cubeSet a h) = ENNReal.ofReal ((2 * h) ^ d) := by
  have hset : cubeSet a h = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (a i - h) (a i + h)) := q01_cubeSet_eq a h
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_congr rfl (fun x _ => congrArg ENNReal.ofReal
    (show a.ofLp x + h - (a.ofLp x - h) = 2 * h by ring)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by linarith)]

/-- The real cube average of a locally integrable a.e. nonnegative function, as an `ℝ≥0∞`
average of a measurable modification. -/
lemma q01_avg {d : ℕ} (F F' : X d → ℝ) (hF : LocallyIntegrable F volume) (hFF : F =ᵐ[volume] F')
    (hF0 : ∀ᵐ x, 0 ≤ F x) (c : X d) (h : ℝ) (hh : 0 < h) :
    (∫⁻ y in cubeSet c h, ENNReal.ofReal (F' y)) / volume (cubeSet c h) =
      ENNReal.ofReal (cubeAvg F c h) := by
  have hi : IntegrableOn F (cubeSet c h) volume := hF.integrableOn_isCompact (q01_cube_compact c h)
  rw [cubeAvg, ENNReal.ofReal_div_of_pos (by positivity), ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_ae hF0), q01_cube_volume c h hh.le]
  congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae (hFF.mono fun x hx => by simp only [hx]))

lemma q01_dyadic_Aq {d : ℕ} (q : ℝ) (hq : 1 < q) (w w' : X d → ℝ) (K : ℝ)
    (hA : AqWeight d q w K) (hww' : w =ᵐ[volume] w') (Q : Cube d) :
    (∫⁻ y in Q.set, ENNReal.ofReal (w' y)) / volume Q.set *
      ((∫⁻ y in Q.set, ENNReal.ofReal (w' y ^ (-1 / (q - 1)))) / volume Q.set) ^ (q - 1) ≤
        ENNReal.ofReal K := by
  obtain ⟨hpos, hwl, hsl, hineq⟩ := hA
  have hq1 : 0 < q - 1 := by linarith
  have hside : 0 < Q.side := pow2_pos Q.k
  set c : X d := WithLp.toLp 2 (fun i => (Q.axis i).left + Q.side / 2) with hc
  set h : ℝ := Q.side / 2 with hh
  have hh0 : 0 < h := by positivity
  have hsub : Q.set ⊆ cubeSet c h := by
    intro y hy i
    rw [m02_set_eq] at hy
    have hyi := hy i (Set.mem_univ i)
    simp only [Set.mem_Ico] at hyi
    change |y i - ((Q.axis i).left + Q.side / 2)| ≤ Q.side / 2
    rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2]
  have hvol : volume (cubeSet c h) = volume Q.set := by
    rw [q01_cube_volume c h hh0.le, m02_volume, Cube.vol]
    congr 2; rw [hh]; ring
  have hσσ : (fun x => w x ^ (-1 / (q - 1))) =ᵐ[volume] fun x => w' x ^ (-1 / (q - 1)) :=
    hww'.mono fun x hx => by simp only [hx]
  have hσ0 : ∀ᵐ x, 0 ≤ w x ^ (-1 / (q - 1)) :=
    hpos.mono fun x hx => Real.rpow_nonneg hx.le _
  have h1 := q01_avg w w' hwl hww' (hpos.mono fun x hx => hx.le) c h hh0
  have h2 := q01_avg _ _ hsl hσσ hσ0 c h hh0
  have hav0 : 0 ≤ cubeAvg w c h := by
    rw [cubeAvg]; exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae
      (hpos.mono fun x hx => hx.le))) (by positivity)
  have hav1 : 0 ≤ cubeAvg (fun x => w x ^ (-1 / (q - 1))) c h := by
    rw [cubeAvg]; exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hσ0)) (by positivity)
  calc (∫⁻ y in Q.set, ENNReal.ofReal (w' y)) / volume Q.set *
        ((∫⁻ y in Q.set, ENNReal.ofReal (w' y ^ (-1 / (q - 1)))) / volume Q.set) ^ (q - 1)
      ≤ (∫⁻ y in cubeSet c h, ENNReal.ofReal (w' y)) / volume (cubeSet c h) *
        ((∫⁻ y in cubeSet c h, ENNReal.ofReal (w' y ^ (-1 / (q - 1)))) /
          volume (cubeSet c h)) ^ (q - 1) := by
        rw [hvol]
        gcongr
    _ = ENNReal.ofReal (cubeAvg w c h *
          cubeAvg (fun x => w x ^ (-1 / (q - 1))) c h ^ (q - 1)) := by
        rw [h1, h2, ENNReal.ofReal_mul hav0, ENNReal.ofReal_rpow_of_nonneg hav1 hq1.le]
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (hineq c h hh0)

lemma q01_K_nonneg {d : ℕ} (q : ℝ) (w : X d → ℝ) (K : ℝ) (hA : AqWeight d q w K) : 0 ≤ K := by
  obtain ⟨hpos, -, -, hineq⟩ := hA
  refine le_trans ?_ (hineq 0 1 one_pos)
  refine mul_nonneg ?_ (Real.rpow_nonneg ?_ _)
  · rw [cubeAvg]; exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae
      (hpos.mono fun x hx => hx.le))) (by positivity)
  · rw [cubeAvg]; exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae
      (hpos.mono fun x hx => Real.rpow_nonneg hx.le _))) (by positivity)

/-- Buckley-type weighted bound for the uncentered cube maximal operator, with the
explicit power `K^{1/(q-1)}` of the `A_q` characteristic; `C` depends only on `d, q`. -/
theorem weighted_maximal_via_measure_maximals (d : ℕ) (q : ℝ) (hq : 1 < q) :
    ∃ C > 0, ∀ (w : X d → ℝ) (K : ℝ) (f : X d → ℝ),
      AqWeight d q w K → Measurable f →
      weightedNorm w q (cubeMaximal f) ≤
        ENNReal.ofReal (C * K ^ (1 / (q - 1))) * weightedNorm w q (fun x ↦ ENNReal.ofReal |f x|) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨6 ^ d * 3 ^ d * q ^ (1 / (q - 1)) * (q / (q - 1)), by positivity,
    fun w K f hA hf => ?_⟩
  have hK0 := q01_K_nonneg q w K hA
  obtain ⟨hpos, hwl, hsl, hineq⟩ := hA
  set w' := hwl.aestronglyMeasurable.mk w with hw'def
  have hw'm : Measurable w' := hwl.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hww' : w =ᵐ[volume] w' := hwl.aestronglyMeasurable.ae_eq_mk
  set W : X d → ℝ≥0∞ := fun x => ENNReal.ofReal (w' x) with hWdef
  set S : X d → ℝ≥0∞ := fun x => ENNReal.ofReal (w' x ^ (-1 / (q - 1))) with hSdef
  have hWm : Measurable W := ENNReal.measurable_ofReal.comp hw'm
  have hSm : Measurable S := ENNReal.measurable_ofReal.comp (hw'm.pow_const _)
  have hpos' : ∀ᵐ x, 0 < w' x := by
    filter_upwards [hpos, hww'] with x h1 h2; rwa [← h2]
  have hW : ∀ᵐ x, W x ≠ 0 ∧ W x ≠ ⊤ :=
    hpos'.mono fun x hx => ⟨by simpa [hWdef] using hx, ENNReal.ofReal_ne_top⟩
  have hWS : ∀ᵐ x, S x = W x ^ (-1 / (q - 1)) :=
    hpos'.mono fun x hx => (ENNReal.ofReal_rpow_of_pos hx).symm
  have hσσ : (fun x => w x ^ (-1 / (q - 1))) =ᵐ[volume] fun x => w' x ^ (-1 / (q - 1)) :=
    hww'.mono fun x hx => by simp only [hx]
  have : IsLocallyFiniteMeasure (volume.withDensity W) := q01_locFin w w' hwl hww'
  have : IsLocallyFiniteMeasure (volume.withDensity S) := q01_locFin _ _ hsl hσσ
  have hAq := q01_dyadic_Aq q hq w w' K ⟨hpos, hwl, hsl, hineq⟩ hww'
  set g : X d → ℝ≥0∞ := fun x => ENNReal.ofReal |f x| with hgdef
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)
  set κ := ENNReal.ofReal K with hκ
  set p' := q / (q - 1) with hp'
  set A := κ ^ p' * (ENNReal.ofReal q ^ p' * ENNReal.ofReal p' ^ q) with hAdef
  have hgrid := fun (r : Fin d → Fin 3) (N : ℕ) => q01_grid q hq W S g hWm hSm hgm hW hWS κ
    ENNReal.ofReal_ne_top hAq r (Finset.Icc (-(N:ℤ)) N)
  set M := fun (r : Fin d → Fin 3) (N : ℕ) => m01Max volume r (Finset.Icc (-(N:ℤ)) N) g
    with hM
  set c6 := ENNReal.ofReal (6 ^ d) with hc6
  have hpt : ∀ x, cubeMaximal f x ^ q ≤ c6 ^ q * ∑ r, ⨆ N, M r N x ^ q := by
    intro x
    have h1 : cubeMaximal f x ≤ c6 * m02D g x := by
      rw [m02_cubeMaximal_eq]
      have : (fun y => ‖f y‖ₑ) = g := by funext y; exact Real.enorm_eq_ofReal_abs _
      rw [this]; exact m02_cubeMax_le g x
    have h2 : m02D g x ≤ (∑ r, ⨆ N, M r N x ^ q) ^ (1 / q) := by
      refine (q01_D_le g x).trans (iSup₂_le fun r N => ?_)
      calc M r N x = (M r N x ^ q) ^ (1 / q) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
        _ ≤ _ := by
          gcongr
          exact (le_iSup (fun N => M r N x ^ q) N).trans
            (Finset.single_le_sum (f := fun r => ⨆ N, M r N x ^ q) (fun _ _ => bot_le)
              (Finset.mem_univ r))
    calc cubeMaximal f x ^ q ≤ (c6 * (∑ r, ⨆ N, M r N x ^ q) ^ (1 / q)) ^ q :=
          ENNReal.rpow_le_rpow (h1.trans (by gcongr)) hq0.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hMm : ∀ r N, Measurable (M r N) := fun r N => m01_measurable _ _ _ _
  have hmono : ∀ r, Monotone fun N x => M r N x ^ q * W x := by
    intro r N N' h x
    have := ENNReal.rpow_le_rpow (q01_mono volume r g x h) hq0.le
    simp only [hM] at this ⊢
    gcongr
  set I := ∫⁻ x, g x ^ q * W x with hI
  have hcard : (∑ _r : Fin d → Fin 3, A * I) = (3 ^ d : ℝ≥0∞) * (A * I) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmain : ∫⁻ x, cubeMaximal f x ^ q * W x ≤ c6 ^ q * ((3 ^ d : ℝ≥0∞) * (A * I)) := by
    calc ∫⁻ x, cubeMaximal f x ^ q * W x
        ≤ ∫⁻ x, c6 ^ q * ∑ r, ⨆ N, M r N x ^ q * W x := by
          refine lintegral_mono fun x => ?_
          calc cubeMaximal f x ^ q * W x ≤ (c6 ^ q * ∑ r, ⨆ N, M r N x ^ q) * W x :=
                by gcongr; exact hpt x
            _ = _ := by rw [mul_assoc, Finset.sum_mul]; simp_rw [ENNReal.iSup_mul]
      _ = c6 ^ q * ∑ r, ⨆ N, ∫⁻ x, M r N x ^ q * W x := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
            lintegral_finsetSum' _ (f := fun r x => ⨆ N, M r N x ^ q * W x) (fun r _ =>
              (Measurable.iSup fun N => ((hMm r N).pow_const _).mul hWm).aemeasurable)]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          exact lintegral_iSup (fun N => ((hMm r N).pow_const _).mul hWm) (hmono r)
      _ ≤ c6 ^ q * ∑ _r : Fin d → Fin 3, A * I := by
          gcongr with r
          exact iSup_le fun N => hgrid r N
      _ = _ := by rw [hcard]
  have ew : ∀ F : X d → ℝ≥0∞, weightedNorm w q F = (∫⁻ x, F x ^ q * W x) ^ (1 / q) := by
    intro F
    unfold weightedNorm
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hww'] with x hx
    rw [hx]
  rw [ew, ew]
  set c := c6 * ENNReal.ofReal (3 ^ d) * ENNReal.ofReal q ^ (1 / (q - 1)) * ENNReal.ofReal p' *
    κ ^ (1 / (q - 1)) with hcdef
  have hc : ENNReal.ofReal (6 ^ d * 3 ^ d * q ^ (1 / (q - 1)) * p' * K ^ (1 / (q - 1))) = c := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hq0.le (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hK0 (by positivity)]
  have hexp : 1 / (q - 1) * q = p' := by rw [hp']; field_simp
  have hcq : c ^ q = c6 ^ q * ENNReal.ofReal (3 ^ d) ^ q * A := by
    rw [hcdef, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexp, hAdef]
    ring
  have h3 : (3 ^ d : ℝ≥0∞) ≤ ENNReal.ofReal (3 ^ d) ^ q := by
    have e3 : (3 ^ d : ℝ≥0∞) = ENNReal.ofReal (3 ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [e3]
    calc ENNReal.ofReal (3 ^ d) = ENNReal.ofReal (3 ^ d) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le
          (ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))) hq.le
  rw [hc]
  calc (∫⁻ x, cubeMaximal f x ^ q * W x) ^ (1 / q)
      ≤ (c ^ q * I) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow (hmain.trans ?_) (by positivity)
        rw [hcq]
        calc c6 ^ q * ((3 ^ d : ℝ≥0∞) * (A * I))
            ≤ c6 ^ q * (ENNReal.ofReal (3 ^ d) ^ q * (A * I)) := by gcongr
          _ = _ := by ring
    _ = c * I ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

lemma q02_basic {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (V : ℝ) (hV : 0 < V) (hμS : μ S = ENNReal.ofReal V)
    (u : α → ℝ) (hu : Measurable u) (hpos : ∀ᵐ x ∂μ, 0 < u x) (B : ℝ)
    (H : ∀ᵐ y ∂μ.restrict S, (∫⁻ y in S, ENNReal.ofReal |u y| ∂μ) / ENNReal.ofReal V ≤
      ENNReal.ofReal (B * u y)) :
    IntegrableOn u S μ ∧ 0 < (∫ y in S, u y ∂μ) / V ∧ 0 < B ∧
      ∀ᵐ y ∂μ.restrict S, (∫ y in S, u y ∂μ) / V ≤ B * u y := by
  have hVt : ENNReal.ofReal V ≠ 0 := by simpa using hV
  have hS0 : μ.restrict S ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, hμS]; exact hVt
  have : (ae (μ.restrict S)).NeBot := ae_neBot.mpr hS0
  set I := ∫⁻ y in S, ENNReal.ofReal |u y| ∂μ with hI
  have hIfin : I ≠ ⊤ := by
    obtain ⟨y, hy⟩ := H.exists
    intro htop
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hy
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hy)
  have hposS : ∀ᵐ y ∂μ.restrict S, 0 < u y := ae_restrict_of_ae hpos
  have hint : IntegrableOn u S μ := by
    refine ⟨hu.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact lt_top_iff_ne_top.mpr hIfin
  have hIeq : ∫ y in S, u y ∂μ = I.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (hposS.mono fun y hy => hy.le) hu.aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hposS] with y hy
    rw [abs_of_pos hy]
  have hI0 : I ≠ 0 := by
    intro h0
    have h1 : (fun y => ENNReal.ofReal |u y|) =ᵐ[μ.restrict S] 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp hu))).mp h0
    have hF : ∀ᵐ y ∂μ.restrict S, False := by
      filter_upwards [h1, hposS] with y h1 h2
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
      have := abs_pos.mpr h2.ne'
      linarith
    exact hS0 (ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hF))
  set m := (∫ y in S, u y ∂μ) / V with hmdef
  have hm : 0 < m := div_pos (by rw [hIeq]; exact ENNReal.toReal_pos hI0 hIfin) hV
  have hmI : ENNReal.ofReal m = I / ENNReal.ofReal V := by
    rw [hmdef, hIeq, ENNReal.ofReal_div_of_pos hV, ENNReal.ofReal_toReal hIfin]
  have hle : ∀ᵐ y ∂μ.restrict S, m ≤ B * u y := by
    filter_upwards [H] with y hy
    rw [← hmI] at hy
    by_contra hc
    push Not at hc
    exact absurd hy (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff hm).mpr hc))
  refine ⟨hint, hm, ?_, hle⟩
  obtain ⟨y, hy1, hy2⟩ := (hle.and hposS).exists
  by_contra hB
  push Not at hB
  have := mul_nonpos_of_nonpos_of_nonneg hB hy2.le
  linarith

lemma q02_neg_pow {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (V : ℝ) (hV : 0 < V) (hμS : μ S = ENNReal.ofReal V)
    (u : α → ℝ) (L : ℝ) (hL : 0 < L) (hLu : ∀ᵐ y ∂μ.restrict S, L ≤ u y)
    (b : ℝ) (hb : 0 ≤ b) (f : α → ℝ) (hf : Measurable f)
    (hfeq : ∀ᵐ y ∂μ.restrict S, f y = u y ^ (-b)) :
    IntegrableOn f S μ ∧ 0 ≤ (∫ y in S, f y ∂μ) / V ∧ (∫ y in S, f y ∂μ) / V ≤ L ^ (-b) := by
  have hbd : ∀ᵐ y ∂μ.restrict S, 0 ≤ f y ∧ f y ≤ L ^ (-b) := by
    filter_upwards [hLu, hfeq] with y h1 h2
    rw [h2]
    exact ⟨Real.rpow_nonneg (hL.le.trans h1) _,
      Real.rpow_le_rpow_of_nonpos hL h1 (by linarith)⟩
  have hfin : μ S < ⊤ := by rw [hμS]; exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn f S μ := by
    refine Integrable.mono' (integrableOn_const (C := L ^ (-b)) hfin.ne) hf.aestronglyMeasurable ?_
    filter_upwards [hbd] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
  have hμr : μ.real S = V := by
    rw [Measure.real, hμS, ENNReal.toReal_ofReal hV.le]
  refine ⟨hint, div_nonneg (integral_nonneg_of_ae (hbd.mono fun y hy => hy.1)) hV.le, ?_⟩
  rw [div_le_iff₀ hV]
  calc ∫ y in S, f y ∂μ ≤ ∫ y in S, L ^ (-b) ∂μ :=
        integral_mono_ae hint (integrableOn_const (C := L ^ (-b)) hfin.ne) (hbd.mono fun y hy => hy.2)
    _ = _ := by rw [setIntegral_const, hμr, smul_eq_mul, mul_comm]

lemma q02_jensen {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (V : ℝ) (hV : 0 < V) (hμS : μ S = ENNReal.ofReal V)
    (u : α → ℝ) (hint : IntegrableOn u S μ) (hpos : ∀ᵐ y ∂μ.restrict S, 0 < u y) (hm : 0 < (∫ y in S, u y ∂μ) / V)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (f : α → ℝ) (hf : Measurable f)
    (hfeq : ∀ᵐ y ∂μ.restrict S, f y = u y ^ a) :
    IntegrableOn f S μ ∧ 0 ≤ (∫ y in S, f y ∂μ) / V ∧
      (∫ y in S, f y ∂μ) / V ≤ ((∫ y in S, u y ∂μ) / V) ^ a := by
  have hfin : μ S < ⊤ := by rw [hμS]; exact ENNReal.ofReal_lt_top
  have hμr : μ.real S = V := by
    rw [Measure.real, hμS, ENNReal.toReal_ofReal hV.le]
  have hbd : ∀ᵐ y ∂μ.restrict S, 0 ≤ f y ∧ f y ≤ 1 + u y := by
    filter_upwards [hpos, hfeq] with y h1 h2
    rw [h2]
    refine ⟨Real.rpow_nonneg h1.le _, ?_⟩
    rcases le_total (u y) 1 with h | h
    · have := Real.rpow_le_one h1.le h ha0
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h ha1
      rw [Real.rpow_one] at this
      linarith
  have hfi : IntegrableOn f S μ := by
    refine Integrable.mono' ((integrableOn_const (C := (1:ℝ)) hfin.ne).add hint) hf.aestronglyMeasurable ?_
    filter_upwards [hbd] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
  set m := (∫ y in S, u y ∂μ) / V with hmdef
  have hmV : ∫ y in S, u y ∂μ = m * V := by rw [hmdef]; field_simp
  have hpt : ∀ᵐ y ∂μ.restrict S, f y * m ^ (1 - a) ≤ a * u y + (1 - a) * m := by
    filter_upwards [hpos, hfeq] with y h1 h2
    rw [h2]
    exact Real.geom_mean_le_arith_mean2_weighted ha0 (by linarith) h1.le hm.le (by ring)
  have hI : (∫ y in S, f y ∂μ) * m ^ (1 - a) ≤ m * V := by
    rw [← integral_mul_const]
    calc ∫ y in S, f y * m ^ (1 - a) ∂μ ≤ ∫ y in S, (a * u y + (1 - a) * m) ∂μ :=
          integral_mono_ae (hfi.mul_const _)
            ((hint.const_mul a).add (integrableOn_const (C := (1 - a) * m) hfin.ne)) hpt
      _ = m * V := by
          rw [integral_add (hint.const_mul a) (integrableOn_const (C := (1 - a) * m) hfin.ne),
            integral_const_mul, setIntegral_const, hμr, smul_eq_mul, hmV]
          ring
  have hma : 0 < m ^ (1 - a) := Real.rpow_pos_of_pos hm _
  refine ⟨hfi, div_nonneg (integral_nonneg_of_ae (hbd.mono fun y hy => hy.1)) hV.le, ?_⟩
  rw [div_le_iff₀ hV]
  have e : m ^ a * V * m ^ (1 - a) = m * V := by
    rw [mul_right_comm, ← Real.rpow_add hm, show a + (1 - a) = 1 by ring, Real.rpow_one]
  have : (∫ y in S, f y ∂μ) * m ^ (1 - a) ≤ m ^ a * V * m ^ (1 - a) := by rw [e]; exact hI
  exact le_of_mul_le_mul_right this hma

lemma q02_set_theta {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (V : ℝ) (hV : 0 < V) (hμS : μ S = ENNReal.ofReal V)
    (u : α → ℝ) (hu : Measurable u) (hpos : ∀ᵐ x ∂μ, 0 < u x) (B : ℝ)
    (H : ∀ᵐ y ∂μ.restrict S, (∫⁻ y in S, ENNReal.ofReal |u y| ∂μ) / ENNReal.ofReal V ≤
      ENNReal.ofReal (B * u y))
    (θ q : ℝ) (hθ0 : 0 ≤ θ) (hq : 1 + θ < q) :
    IntegrableOn (fun x => u x ^ (-θ)) S μ ∧
    IntegrableOn (fun x => (u x ^ (-θ)) ^ (-1 / (q - 1))) S μ ∧
    (∫ y in S, u y ^ (-θ) ∂μ) / V *
      ((∫ y in S, (u y ^ (-θ)) ^ (-1 / (q - 1)) ∂μ) / V) ^ (q - 1) ≤ B ^ θ := by
  obtain ⟨hint, hm, hB, hle⟩ := q02_basic μ S V hV hμS u hu hpos B H
  set m := (∫ y in S, u y ∂μ) / V with hmdef
  have hq1 : 0 < q - 1 := by linarith
  have hLu : ∀ᵐ y ∂μ.restrict S, m / B ≤ u y := by
    filter_upwards [hle] with y hy
    rw [div_le_iff₀' hB]; exact hy
  have hposS : ∀ᵐ y ∂μ.restrict S, 0 < u y := ae_restrict_of_ae hpos
  obtain ⟨hw1, hw2, hw3⟩ := q02_neg_pow μ S V hV hμS u (m / B) (div_pos hm hB) hLu θ hθ0
    (fun x => u x ^ (-θ)) (hu.pow_const _) (Eventually.of_forall fun _ => rfl)
  have ha1 : θ / (q - 1) ≤ 1 := by rw [div_le_one hq1]; linarith
  obtain ⟨hs1, hs2, hs3⟩ := q02_jensen μ S V hV hμS u hint hposS hm (θ / (q - 1))
    (div_nonneg hθ0 hq1.le) ha1 (fun x => (u x ^ (-θ)) ^ (-1 / (q - 1)))
    ((hu.pow_const _).pow_const _) (by
      filter_upwards [hposS] with y hy
      rw [← Real.rpow_mul hy.le]; congr 1; field_simp)
  refine ⟨hw1, hs1, ?_⟩
  calc (∫ y in S, u y ^ (-θ) ∂μ) / V *
        ((∫ y in S, (u y ^ (-θ)) ^ (-1 / (q - 1)) ∂μ) / V) ^ (q - 1)
      ≤ (m / B) ^ (-θ) * (m ^ (θ / (q - 1))) ^ (q - 1) :=
        mul_le_mul hw3 (Real.rpow_le_rpow hs2 hs3 hq1.le) (Real.rpow_nonneg hs2 _)
          (Real.rpow_nonneg (div_pos hm hB).le _)
    _ = B ^ θ := by
        rw [← Real.rpow_mul hm.le, show θ / (q - 1) * (q - 1) = θ by field_simp,
          Real.div_rpow hm.le hB.le, Real.rpow_neg hm.le, Real.rpow_neg hB.le]
        have : 0 < m ^ θ := Real.rpow_pos_of_pos hm _
        have : 0 < B ^ θ := Real.rpow_pos_of_pos hB _
        field_simp

lemma q02_set_one {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (V : ℝ) (hV : 0 < V) (hμS : μ S = ENNReal.ofReal V)
    (u : α → ℝ) (hu : Measurable u) (hpos : ∀ᵐ x ∂μ, 0 < u x) (B : ℝ)
    (H : ∀ᵐ y ∂μ.restrict S, (∫⁻ y in S, ENNReal.ofReal |u y| ∂μ) / ENNReal.ofReal V ≤
      ENNReal.ofReal (B * u y))
    (q : ℝ) (hq : 1 < q) :
    IntegrableOn u S μ ∧ IntegrableOn (fun x => u x ^ (-1 / (q - 1))) S μ ∧
    (∫ y in S, u y ∂μ) / V * ((∫ y in S, u y ^ (-1 / (q - 1)) ∂μ) / V) ^ (q - 1) ≤ B := by
  obtain ⟨hint, hm, hB, hle⟩ := q02_basic μ S V hV hμS u hu hpos B H
  set m := (∫ y in S, u y ∂μ) / V with hmdef
  have hq1 : 0 < q - 1 := by linarith
  have hLu : ∀ᵐ y ∂μ.restrict S, m / B ≤ u y := by
    filter_upwards [hle] with y hy
    rw [div_le_iff₀' hB]; exact hy
  obtain ⟨hw1, hw2, hw3⟩ := q02_neg_pow μ S V hV hμS u (m / B) (div_pos hm hB) hLu (1 / (q - 1))
    (by positivity) (fun x => u x ^ (-1 / (q - 1))) (hu.pow_const _)
    (Eventually.of_forall fun _ => by simp only [neg_div])
  refine ⟨hint, hw1, ?_⟩
  calc m * ((∫ y in S, u y ^ (-1 / (q - 1)) ∂μ) / V) ^ (q - 1)
      ≤ m * ((m / B) ^ (-(1 / (q - 1)))) ^ (q - 1) := by
        gcongr
    _ = B := by
        rw [← Real.rpow_mul (div_pos hm hB).le, show -(1 / (q - 1)) * (q - 1) = -1 by field_simp,
          Real.rpow_neg_one]
        field_simp

lemma q02_cube_volume {d : ℕ} (a : X d) (h : ℝ) (hh : 0 ≤ h) :
    volume (cubeSet a h) = ENNReal.ofReal ((2 * h) ^ d) := by
  have hset : cubeSet a h = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (a i - h) (a i + h)) := by
    ext y
    simp only [cubeSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Icc, abs_le]
    refine forall_congr' fun i => ?_
    change _ ↔ a i - h ≤ y i ∧ y i ≤ a i + h
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_congr rfl (fun x _ => congrArg ENNReal.ofReal
    (show a.ofLp x + h - (a.ofLp x - h) = 2 * h by ring)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by linarith)]

lemma q02_box_volume (a b : Plane) (hab : ∀ i, a i < b i) :
    volume (box a b) = ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
  have hset : box a b = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (a i) (b i)) := by
    ext y
    simp only [box, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (by linarith [hab 0])]

lemma q02_locInt {d : ℕ} (f : X d → ℝ)
    (h : ∀ R : ℝ, 0 < R → IntegrableOn f {y : X d | ∀ i, |y i| ≤ R} volume) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall (0 : X d)
  refine (h (max r 1) (by positivity)).mono_set fun y hy i => ?_
  have h1 := hr hy
  rw [Metric.mem_closedBall] at h1
  have h2 : dist (y i) ((0 : X d) i) ≤ dist y 0 := PiLp.dist_apply_le y 0 i
  rw [Real.dist_eq] at h2
  have h3 : (0 : X d) i = 0 := rfl
  rw [h3, sub_zero] at h2
  linarith [le_max_left r 1]

lemma q02_cube_H {d : ℕ} (u : X d → ℝ) (B : ℝ)
    (hM : ∀ᵐ x ∂volume, cubeMaximal u x ≤ ENNReal.ofReal (B * u x)) (a : X d) (h : ℝ)
    (hh : 0 < h) :
    ∀ᵐ y ∂volume.restrict (cubeSet a h), (∫⁻ y in cubeSet a h, ENNReal.ofReal |u y|) /
      ENNReal.ofReal ((2 * h) ^ d) ≤ ENNReal.ofReal (B * u y) := by
  have hS : MeasurableSet (cubeSet a h) := by
    have : cubeSet a h = ⋂ i, {y : X d | |y i - a i| ≤ h} := by ext y; simp [cubeSet]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  refine (ae_restrict_iff' hS).mpr (hM.mono fun y hy hyS => le_trans ?_ hy)
  unfold cubeMaximal
  exact le_iSup_of_le a (le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le hyS le_rfl)))

lemma q02_box_H (u : Plane → ℝ) (B : ℝ)
    (hM : ∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) (a b : Plane)
    (hab : ∀ i, a i < b i) :
    ∀ᵐ y ∂volume.restrict (box a b), (∫⁻ y in box a b, ENNReal.ofReal |u y|) /
      ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) ≤ ENNReal.ofReal (B * u y) := by
  have hS : MeasurableSet (box a b) := by
    have : box a b = ⋂ i, {y : Plane | y i ∈ Icc (a i) (b i)} := by ext y; simp [box]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (by fun_prop)
  refine (ae_restrict_iff' hS).mpr (hM.mono fun y hy hyS => le_trans ?_ hy)
  unfold strongMaximal
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hyS le_rfl)))

lemma q02_cube_sub {d : ℕ} (R : ℝ) : {y : X d | ∀ i, |y i| ≤ R} ⊆ cubeSet 0 R := by
  intro y hy i
  have h3 : (0 : X d) i = 0 := rfl
  rw [h3, sub_zero]; exact hy i

lemma q02_box_sub (R : ℝ) : {y : Plane | ∀ i, |y i| ≤ R} ⊆
    box (WithLp.toLp 2 (fun _ => -R)) (WithLp.toLp 2 (fun _ => R)) := by
  intro y hy i
  exact ⟨by have := abs_le.mp (hy i); exact this.1, by have := abs_le.mp (hy i); exact this.2⟩

/-- Rubio weights: if `u > 0` and `Mu ≤ Bu` a.e., then `u^{-θ} ∈ A_q` with
characteristic `≤ B^θ` for `0 ≤ θ < 1 < 1+θ < q`, and `u ∈ A_q` with characteristic `≤ B`
for all `q > 1`; the second conjunct is the same assertion for rectangles and `M_S`. -/
theorem rubio_weight_classes :
    (∀ (d : ℕ) (u : X d → ℝ) (B : ℝ), Measurable u → (∀ᵐ x ∂volume, 0 < u x) →
      (∀ᵐ x ∂volume, cubeMaximal u x ≤ ENNReal.ofReal (B * u x)) →
      (∀ θ q : ℝ, 0 ≤ θ → θ < 1 → 1 + θ < q → AqWeight d q (fun x ↦ u x ^ (-θ)) (B ^ θ)) ∧
      (∀ q : ℝ, 1 < q → AqWeight d q u B)) ∧
    (∀ (u : Plane → ℝ) (B : ℝ), Measurable u → (∀ᵐ x ∂volume, 0 < u x) →
      (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) →
      (∀ θ q : ℝ, 0 ≤ θ → θ < 1 → 1 + θ < q → AqRectWeight q (fun x ↦ u x ^ (-θ)) (B ^ θ)) ∧
      (∀ q : ℝ, 1 < q → AqRectWeight q u B)) := by
  refine ⟨fun d u B hu hpos hM => ⟨fun θ q hθ0 hθ1 hq => ?_, fun q hq => ?_⟩,
    fun u B hu hpos hM => ⟨fun θ q hθ0 hθ1 hq => ?_, fun q hq => ?_⟩⟩
  · have key := fun (a : X d) (h : ℝ) (hh : 0 < h) => q02_set_theta volume (cubeSet a h)
      ((2 * h) ^ d) (by positivity) (q02_cube_volume a h hh.le) u hu hpos B
      (q02_cube_H u B hM a h hh) θ q hθ0 hq
    refine ⟨hpos.mono fun x hx => Real.rpow_pos_of_pos hx _, q02_locInt _ fun R hR =>
      (key 0 R hR).1.mono_set (q02_cube_sub R), q02_locInt _ fun R hR =>
      (key 0 R hR).2.1.mono_set (q02_cube_sub R), fun a h hh => ?_⟩
    exact (key a h hh).2.2
  · have key := fun (a : X d) (h : ℝ) (hh : 0 < h) => q02_set_one volume (cubeSet a h)
      ((2 * h) ^ d) (by positivity) (q02_cube_volume a h hh.le) u hu hpos B
      (q02_cube_H u B hM a h hh) q hq
    refine ⟨hpos, q02_locInt _ fun R hR =>
      (key 0 R hR).1.mono_set (q02_cube_sub R), q02_locInt _ fun R hR =>
      (key 0 R hR).2.1.mono_set (q02_cube_sub R), fun a h hh => ?_⟩
    exact (key a h hh).2.2
  · have key := fun (a b : Plane) (hab : ∀ i, a i < b i) => q02_set_theta volume (box a b)
      ((b 0 - a 0) * (b 1 - a 1)) (mul_pos (by linarith [hab 0]) (by linarith [hab 1]))
      (q02_box_volume a b hab) u hu hpos B (q02_box_H u B hM a b hab) θ q hθ0 hq
    have hR : ∀ R : ℝ, 0 < R → ∀ i, (WithLp.toLp 2 (fun _ => -R) : Plane) i <
        (WithLp.toLp 2 (fun _ => R) : Plane) i := fun R hR i => by
      change -R < R; linarith
    refine ⟨hpos.mono fun x hx => Real.rpow_pos_of_pos hx _, q02_locInt _ fun R hR' =>
      (key _ _ (hR R hR')).1.mono_set (q02_box_sub R), q02_locInt _ fun R hR' =>
      (key _ _ (hR R hR')).2.1.mono_set (q02_box_sub R), fun a b hab => ?_⟩
    exact (key a b hab).2.2
  · have key := fun (a b : Plane) (hab : ∀ i, a i < b i) => q02_set_one volume (box a b)
      ((b 0 - a 0) * (b 1 - a 1)) (mul_pos (by linarith [hab 0]) (by linarith [hab 1]))
      (q02_box_volume a b hab) u hu hpos B (q02_box_H u B hM a b hab) q hq
    have hR : ∀ R : ℝ, 0 < R → ∀ i, (WithLp.toLp 2 (fun _ => -R) : Plane) i <
        (WithLp.toLp 2 (fun _ => R) : Plane) i := fun R hR i => by
      change -R < R; linarith
    refine ⟨hpos, q02_locInt _ fun R hR' =>
      (key _ _ (hR R hR')).1.mono_set (q02_box_sub R), q02_locInt _ fun R hR' =>
      (key _ _ (hR R hR')).2.1.mono_set (q02_box_sub R), fun a b hab => ?_⟩
    exact (key a b hab).2.2

/-! ## Finitely modulated CZ operators -/

/-- Bounded, measurable, compactly supported inputs. -/
def TestFn {d : ℕ} (f : X d → ℂ) : Prop :=
  Measurable f ∧ HasCompactSupport f ∧ ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M

def dot {d : ℕ} (ξ x : X d) : ℝ := ∑ i, ξ i * x i

/-- `Tf(x) = max_{ξ ∈ Ξ} |e^{2πiξ·x} T₀(e^{-2πiξ·(·)} f)(x)|` for a finite set `Ξ`. -/
def modMax {d : ℕ} (T0 : (X d → ℂ) → X d → ℂ) (Ξ : Finset (X d)) (f : X d → ℂ) (x : X d) :
    ℝ≥0∞ :=
  ⨆ ξ ∈ Ξ, ENNReal.ofReal ‖character (dot ξ x) * T0 (fun y ↦ character (-dot ξ y) * f y) x‖

/-- Convolution CZ kernel bounds `|K(z)| ≤ A|z|^{-d}`, `|∇K(z)| ≤ A|z|^{-d-1}`. -/
def CZKernel {d : ℕ} (K : X d → ℂ) (A : ℝ) : Prop :=
  ∀ z : X d, z ≠ 0 → DifferentiableAt ℝ K z ∧ ‖K z‖ ≤ A * ‖z‖ ^ (-(d : ℤ)) ∧
    ‖fderiv ℝ K z‖ ≤ A * ‖z‖ ^ (-(d : ℤ) - 1)

/-- Off-support kernel representation: at almost every point near which the input
vanishes identically, `T₀ g(x) = ∫ K(x-y) g(y) dy`. -/
def OffSupportRep {d : ℕ} (T0 : (X d → ℂ) → X d → ℂ) (K : X d → ℂ) : Prop :=
  ∀ g : X d → ℂ, TestFn g → ∀ᵐ x ∂volume,
    (∃ δ > 0, ∀ y, dist y x < δ → g y = 0) → T0 g x = ∫ y, K (x - y) * g y

/-- Linearity of `T₀` on test inputs, almost everywhere. -/
def LinearOnTest {d : ℕ} (T0 : (X d → ℂ) → X d → ℂ) : Prop :=
  ∀ (f g : X d → ℂ) (c : ℂ), TestFn f → TestFn g →
    T0 (fun y ↦ f y + c * g y) =ᵐ[volume] fun x ↦ T0 f x + c * T0 g x

/-- Weak type `(r,r)` with constant `B` on test inputs:
`|{S f > a}| ≤ (B ‖f‖_r / a)^r`. -/
def WeakTypeTest {d : ℕ} (r B : ℝ) (S : (X d → ℂ) → X d → ℝ≥0∞) : Prop :=
  ∀ f : X d → ℂ, TestFn f → ∀ a : ℝ, 0 < a →
    volume {x | ENNReal.ofReal a < S f x} ≤
      (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal r) volume / ENNReal.ofReal a) ^ r

/-- The local tail grand operator
`𝒢_T f(x) = sup_{Q ∋ x} esssup_{z ∈ Q} T(f 1_{(3Q)^c})(z)`. -/
def grandOp {d : ℕ} (T0 : (X d → ℂ) → X d → ℂ) (Ξ : Finset (X d)) (f : X d → ℂ) (x : X d) :
    ℝ≥0∞ :=
  ⨆ (a : X d) (h : ℝ) (_ : 0 < h) (_ : x ∈ cubeSet a h),
    essSup (fun z ↦ modMax T0 Ξ ((cubeSet a (3 * h))ᶜ.indicator f) z)
      (volume.restrict (cubeSet a h))

lemma q04_cube_volume {d : ℕ} (a : X d) (h : ℝ) (hh : 0 ≤ h) :
    volume (cubeSet a h) = ENNReal.ofReal ((2 * h) ^ d) := by
  have hset : cubeSet a h = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (a i - h) (a i + h)) := by
    ext y
    simp only [cubeSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
    refine forall_congr' fun i => ?_
    change _ ↔ a i - h ≤ y i ∧ y i ≤ a i + h
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_congr rfl (fun x _ => congrArg ENNReal.ofReal
    (show a.ofLp x + h - (a.ofLp x - h) = 2 * h by ring)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by linarith)]

lemma q04_cube_closed {d : ℕ} (a : X d) (h : ℝ) : IsClosed (cubeSet a h) := by
  have : cubeSet a h = ⋂ i, {y : X d | |y i - a i| ≤ h} := by
    ext y; simp [cubeSet]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma q04_cube_meas {d : ℕ} (a : X d) (h : ℝ) : MeasurableSet (cubeSet a h) :=
  (q04_cube_closed a h).measurableSet

lemma q04_continuous_dot {d : ℕ} (ξ : X d) : Continuous (dot ξ) := by
  unfold dot; fun_prop

lemma q04_testFn {d : ℕ} {f : X d → ℂ} (hf : TestFn f) (S : Set (X d)) (hS : MeasurableSet S)
    (ξ : X d) : TestFn (fun y ↦ character (-dot ξ y) * S.indicator f y) := by
  obtain ⟨hm, hc, M, hM⟩ := hf
  refine ⟨?_, ?_, M, fun x => ?_⟩
  · exact (continuous_character.comp (q04_continuous_dot ξ).neg).measurable.mul
      (hm.indicator hS)
  · refine hc.mono ?_
    intro y hy
    by_contra h0
    exact hy (by simp [Function.notMem_support.mp h0])
  · rw [norm_mul, norm_character, one_mul]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hM x
    · rw [indicator_of_notMem hx, norm_zero]; exact (norm_nonneg _).trans (hM x)

lemma q04_K_meas {d : ℕ} {K : X d → ℂ} {A : ℝ} (hK : CZKernel K A) : Measurable K := by
  have h1 : ContinuousOn K ({0} : Set (X d))ᶜ := fun z hz =>
    ((hK z hz).1.continuousAt).continuousWithinAt
  have h2 : ContinuousOn K ({0} : Set (X d)) := by
    intro z hz; rw [mem_singleton_iff.mp hz]; exact continuousWithinAt_singleton
  have := ContinuousOn.measurable_piecewise h2 h1 (measurableSet_singleton (0 : X d))
  simpa using this

lemma q04_coord_le {d : ℕ} (y z : X d) (i : Fin d) : |y i - z i| ≤ dist y z := by
  have := PiLp.dist_apply_le y z i
  rwa [Real.dist_eq] at this

lemma q04_norm_le {d : ℕ} (v : X d) (h : ℝ) (hh : 0 ≤ h) (hv : ∀ i, |v i| ≤ 2 * h) :
    ‖v‖ ≤ 2 * h * d := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖v i‖ ^ 2 ≤ (2 * h * d) ^ 2 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, (2 * h) ^ 2 := by
          gcongr with i
          rw [Real.norm_eq_abs]; exact hv i
      _ = d * (2 * h) ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * (2 * h) ^ 2 := by
          gcongr
          rcases Nat.eq_zero_or_pos d with hd | hd
          · simp [hd]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            nlinarith
      _ = _ := by ring
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt ((2 * h * d) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 2 * h * d := Real.sqrt_sq (by positivity)

/-- Pointwise kernel difference bound on the annulus at scale `t ≥ 3h`. -/
lemma q04_kernel_pt {d : ℕ} {K : X d → ℂ} {A : ℝ} (hK : CZKernel K A) (c : X d) (h : ℝ)
    (hh : 0 < h) (z z0 : X d) (hz : z ∈ cubeSet c h) (hz0 : z0 ∈ cubeSet c h) (y : X d) (t : ℝ)
    (ht : 3 * h ≤ t) (hy : y ∉ cubeSet c t) :
    ‖K (z - y) - K (z0 - y)‖ ≤
      max A 0 * (2 * d * (3 / 2) ^ (d + 1) * 6 ^ d) * (h / t) / (6 * t) ^ d := by
  have ht0 : 0 < t := by linarith
  obtain ⟨i, hi⟩ : ∃ i, t < |y i - c i| := by
    by_contra hcon; push Not at hcon; exact hy hcon
  set s := segment ℝ (z0 - y) (z - y)
  have hseg : ∀ u ∈ s, 2 * t / 3 ≤ ‖u‖ := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    have hz' := hz i; have hz0' := hz0 i
    have e : (a • (z0 - y) + b • (z - y)) i =
        (a * (z0 i - c i) + b * (z i - c i)) - (y i - c i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]; ring
    have h1 : |a * (z0 i - c i) + b * (z i - c i)| ≤ h := by
      calc _ ≤ |a * (z0 i - c i)| + |b * (z i - c i)| := abs_add_le _ _
        _ = a * |z0 i - c i| + b * |z i - c i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * h + b * h := by gcongr
        _ = h := by rw [← add_mul, hab, one_mul]
    have h2 : |(a • (z0 - y) + b • (z - y)) i| ≤ ‖a • (z0 - y) + b • (z - y)‖ := by
      have := PiLp.norm_apply_le (a • (z0 - y) + b • (z - y)) i
      rwa [Real.norm_eq_abs] at this
    rw [e] at h2
    have h3 : t - h ≤ |a * (z0 i - c i) + b * (z i - c i) - (y i - c i)| := by
      have := abs_sub_abs_le_abs_sub (y i - c i) (a * (z0 i - c i) + b * (z i - c i))
      rw [abs_sub_comm (y i - c i) (a * (z0 i - c i) + b * (z i - c i))] at this
      linarith
    linarith
  set A' := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  have hbound : ∀ u ∈ s, ‖fderiv ℝ K u‖ ≤ A' * ((2 * t / 3) ^ (d + 1))⁻¹ := by
    intro u hu
    have hu1 := hseg u hu
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu1; linarith
    have hpos : 0 < 2 * t / 3 := by positivity
    calc ‖fderiv ℝ K u‖ ≤ A * ‖u‖ ^ (-(d : ℤ) - 1) := (hK u hu0).2.2
      _ = A * (‖u‖ ^ (d + 1))⁻¹ := by
          rw [show -(d : ℤ) - 1 = -((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      _ ≤ A' * (‖u‖ ^ (d + 1))⁻¹ := by gcongr; exact le_max_left _ _
      _ ≤ A' * ((2 * t / 3) ^ (d + 1))⁻¹ := by
          gcongr
  have hdiff : ∀ u ∈ s, DifferentiableAt ℝ K u := by
    intro u hu
    have hu1 := hseg u hu
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu1; linarith
    exact (hK u hu0).1
  have hmv := (convex_segment (z0 - y) (z - y)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hzz : ‖(z - y) - (z0 - y)‖ ≤ 2 * h * d := by
    rw [sub_sub_sub_cancel_right]
    refine q04_norm_le _ h hh.le fun j => ?_
    have := hz j; have := hz0 j
    simp only [PiLp.sub_apply]
    rw [abs_le] at *; constructor <;> linarith
  calc ‖K (z - y) - K (z0 - y)‖ ≤ A' * ((2 * t / 3) ^ (d + 1))⁻¹ * (2 * h * d) :=
        hmv.trans (by gcongr)
    _ = _ := by
        have e : ((2:ℝ) / 3) ^ d * (3 / 2) ^ d = 1 := by rw [← mul_pow]; norm_num
        field_simp
        linear_combination (-(A' * t * t ^ d * d * 6 ^ d)) * e

lemma q04_le_cubeMaximal {d : ℕ} (F : X d → ℝ) (c : X d) (h : ℝ) (hh : 0 < h) (x : X d)
    (hx : x ∈ cubeSet c h) :
    (∫⁻ y in cubeSet c h, ENNReal.ofReal |F y|) / ENNReal.ofReal ((2 * h) ^ d) ≤
      cubeMaximal F x :=
  le_iSup_of_le c (le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le hx le_rfl)))

lemma q04_cube_mono {d : ℕ} (c : X d) {h h' : ℝ} (hle : h ≤ h') : cubeSet c h ⊆ cubeSet c h' :=
  fun _ hy i => (hy i).trans hle

/-- The kernel constant. -/
def q04_kappa (d : ℕ) (A : ℝ) : ℝ := max A 0 * (2 * d * (3 / 2) ^ (d + 1) * 6 ^ d)

lemma q04_kappa_nonneg (d : ℕ) (A : ℝ) : 0 ≤ q04_kappa d A := by
  unfold q04_kappa; have := le_max_right A 0; positivity

/-- Pointwise annular majorant of the kernel difference against the tail input. -/
lemma q04_pt_tsum {d : ℕ} {K : X d → ℂ} {A : ℝ} (hK : CZKernel K A) (c : X d) (h : ℝ)
    (hh : 0 < h) (z z0 : X d) (hz : z ∈ cubeSet c h) (hz0 : z0 ∈ cubeSet c h)
    (f : X d → ℂ) (ξ : X d) (y : X d) :
    ‖(K (z - y) - K (z0 - y)) *
        (character (-dot ξ y) * (cubeSet c (3 * h))ᶜ.indicator f y)‖ₑ ≤
      ∑' k : ℕ, ENNReal.ofReal (q04_kappa d A * (h / (3 ^ k * h)) / (6 * (3 ^ k * h)) ^ d) *
        (cubeSet c (3 * (3 ^ k * h))).indicator (fun y ↦ ‖f y‖ₑ) y := by
  by_cases hy3 : y ∈ cubeSet c (3 * h)
  · rw [indicator_of_notMem (show y ∉ (cubeSet c (3 * h))ᶜ from fun h' => h' hy3)]
    simp
  have hex : ∃ k : ℕ, y ∈ cubeSet c (3 ^ (k + 1) * h) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖y - c‖ / h) (by norm_num : (1:ℝ) < 3)
    refine ⟨n, fun i => ?_⟩
    have h1 : |y i - c i| ≤ ‖y - c‖ := by
      have := PiLp.norm_apply_le (y - c) i
      rwa [Real.norm_eq_abs, PiLp.sub_apply] at this
    have h2 : ‖y - c‖ ≤ 3 ^ n * h := by
      rw [div_lt_iff₀ hh] at hn; linarith
    have h3 : (3:ℝ) ^ n * h ≤ 3 ^ (n + 1) * h := by
      gcongr; norm_num; omega
    linarith
  set k := Nat.find hex with hkdef
  have hk := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    have := hk; rw [← hkdef, h0] at this
    exact hy3 (by simpa using this)
  have hkout : y ∉ cubeSet c (3 ^ k * h) := by
    have := Nat.find_min hex (show k - 1 < k by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  have ht : 3 * h ≤ 3 ^ k * h := by
    have : (3:ℝ) ^ 1 ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hpt := q04_kernel_pt hK c h hh z z0 hz hz0 y (3 ^ k * h) ht hkout
  refine le_trans ?_ (ENNReal.le_tsum k)
  rw [indicator_of_mem (show y ∈ (cubeSet c (3 * h))ᶜ from hy3),
    indicator_of_mem (show y ∈ cubeSet c (3 * (3 ^ k * h)) by
      rw [← mul_assoc, ← pow_succ']; exact hk), enorm_mul, enorm_mul, ← ofReal_norm (character _),
    norm_character, ENNReal.ofReal_one, one_mul, ← ofReal_norm (K _ - K _)]
  gcongr
  unfold q04_kappa
  exact hpt

lemma q04_tail_lintegral {d : ℕ} {K : X d → ℂ} {A : ℝ} (hK : CZKernel K A) (c : X d) (h : ℝ)
    (hh : 0 < h) (z z0 x : X d) (hz : z ∈ cubeSet c h) (hz0 : z0 ∈ cubeSet c h)
    (hx : x ∈ cubeSet c h) (f : X d → ℂ) (hf : Measurable f) (ξ : X d) :
    ∫⁻ y, ‖(K (z - y) - K (z0 - y)) *
        (character (-dot ξ y) * (cubeSet c (3 * h))ᶜ.indicator f y)‖ₑ ≤
      ENNReal.ofReal (q04_kappa d A * (3 / 2)) * cubeMaximal (fun y ↦ ‖f y‖) x := by
  have hκ := q04_kappa_nonneg d A
  calc _ ≤ ∫⁻ y, ∑' k : ℕ,
        ENNReal.ofReal (q04_kappa d A * (h / (3 ^ k * h)) / (6 * (3 ^ k * h)) ^ d) *
          (cubeSet c (3 * (3 ^ k * h))).indicator (fun y ↦ ‖f y‖ₑ) y :=
        lintegral_mono fun y => q04_pt_tsum hK c h hh z z0 hz hz0 f ξ y
    _ = ∑' k : ℕ, ∫⁻ y,
        ENNReal.ofReal (q04_kappa d A * (h / (3 ^ k * h)) / (6 * (3 ^ k * h)) ^ d) *
          (cubeSet c (3 * (3 ^ k * h))).indicator (fun y ↦ ‖f y‖ₑ) y := by
        refine lintegral_tsum fun k => ?_
        exact (measurable_const.mul (hf.enorm.indicator (q04_cube_meas _ _))).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (q04_kappa d A) * ENNReal.ofReal (1 / 3) ^ k *
          cubeMaximal (fun y ↦ ‖f y‖) x := by
        gcongr with k
        have htk : 0 < (3:ℝ) ^ k * h := by positivity
        rw [lintegral_const_mul _ (hf.enorm.indicator (q04_cube_meas _ _)),
          lintegral_indicator (q04_cube_meas _ _)]
        have hM := q04_le_cubeMaximal (fun y ↦ ‖f y‖) c (3 * (3 ^ k * h)) (by positivity) x
          (q04_cube_mono c (by have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := k); nlinarith) hx)
        simp only [abs_norm, ofReal_norm] at hM
        have e1 : ENNReal.ofReal (q04_kappa d A * (h / (3 ^ k * h)) / (6 * (3 ^ k * h)) ^ d) =
            ENNReal.ofReal (q04_kappa d A) * ENNReal.ofReal (1 / 3) ^ k *
              (ENNReal.ofReal ((2 * (3 * (3 ^ k * h))) ^ d))⁻¹ := by
          rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul hκ,
            ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e : (1 / 3 : ℝ) ^ k * 3 ^ k = 1 := by rw [← mul_pow]; norm_num
          field_simp
          linear_combination (-(q04_kappa d A * h ^ d * 3 ^ (k * d) * 6 ^ d)) * e
        rw [e1, mul_assoc, mul_comm _ (∫⁻ _ in _, _), ← div_eq_mul_inv]
        gcongr
    _ = ENNReal.ofReal (q04_kappa d A * (3 / 2)) * cubeMaximal (fun y ↦ ‖f y‖) x := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        congr 1
        rw [ENNReal.ofReal_mul hκ]
        congr 1
        rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num

lemma q04_integrable {d : ℕ} {K : X d → ℂ} {A : ℝ} (hK : CZKernel K A) (c : X d) (h : ℝ)
    (hh : 0 < h) (z : X d) (hz : z ∈ cubeSet c h) {f : X d → ℂ} (hf : TestFn f) (ξ : X d) :
    Integrable (fun y ↦ K (z - y) *
      (character (-dot ξ y) * (cubeSet c (3 * h))ᶜ.indicator f y)) := by
  obtain ⟨hm, hc, M, hM⟩ := hf
  set M' := max M 0
  set C := max A 0 * ((2 * h) ^ d)⁻¹ * M'
  have hC : 0 ≤ C := by
    have := le_max_right A 0; have := le_max_right M 0; positivity
  refine Integrable.mono' (g := (tsupport f).indicator (fun _ ↦ C)) ?_ ?_ ?_
  · rw [integrable_indicator_iff (isClosed_tsupport f).measurableSet]
    exact integrableOn_const (hc.measure_lt_top.ne)
  · exact (((q04_K_meas hK).comp (measurable_const.sub measurable_id)).mul
      ((continuous_character.comp (q04_continuous_dot ξ).neg).measurable.mul
        (hm.indicator (q04_cube_meas c (3 * h)).compl))).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    by_cases hy3 : y ∈ cubeSet c (3 * h)
    · rw [indicator_of_notMem (show y ∉ (cubeSet c (3 * h))ᶜ from fun h' => h' hy3)]
      simp only [mul_zero, norm_zero]
      by_cases hs : y ∈ tsupport f
      · rw [indicator_of_mem hs]; exact hC
      · rw [indicator_of_notMem hs]
    by_cases hs : y ∈ tsupport f
    swap
    · rw [indicator_of_notMem hs, indicator_of_mem (show y ∈ (cubeSet c (3 * h))ᶜ from hy3),
        image_eq_zero_of_notMem_tsupport hs]; simp
    rw [indicator_of_mem hs, indicator_of_mem (show y ∈ (cubeSet c (3 * h))ᶜ from hy3),
      norm_mul, norm_mul, norm_character, one_mul]
    obtain ⟨i, hi⟩ : ∃ i, 3 * h < |y i - c i| := by
      by_contra hcon; push Not at hcon; exact hy3 hcon
    have hzi := hz i
    have hu : 2 * h ≤ ‖z - y‖ := by
      have h1 : |z i - y i| ≤ ‖z - y‖ := by
        have := PiLp.norm_apply_le (z - y) i
        rwa [Real.norm_eq_abs, PiLp.sub_apply] at this
      have h2 := abs_sub_abs_le_abs_sub (y i - c i) (z i - c i)
      have h3 : |y i - c i - (z i - c i)| = |z i - y i| := by
        rw [abs_sub_comm]; ring_nf
      linarith
    have hu0 : z - y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu; linarith
    have hK1 : ‖K (z - y)‖ ≤ max A 0 * ((2 * h) ^ d)⁻¹ := by
      calc ‖K (z - y)‖ ≤ A * ‖z - y‖ ^ (-(d : ℤ)) := (hK _ hu0).2.1
        _ = A * (‖z - y‖ ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
        _ ≤ max A 0 * (‖z - y‖ ^ d)⁻¹ := by gcongr; exact le_max_left _ _
        _ ≤ max A 0 * ((2 * h) ^ d)⁻¹ := by
            have := le_max_right A 0
            gcongr
    have hfM : ‖f y‖ ≤ M' := (hM y).trans (le_max_left _ _)
    calc ‖K (z - y)‖ * ‖f y‖ ≤ max A 0 * ((2 * h) ^ d)⁻¹ * M' := by
          have := le_max_right A 0
          gcongr
      _ = C := rfl

lemma q04_testFn_ind {d : ℕ} {f : X d → ℂ} (hf : TestFn f) (S : Set (X d))
    (hS : MeasurableSet S) : TestFn (S.indicator f) := by
  have := q04_testFn hf S hS 0
  simpa [dot, character] using this

/-- The core comparison: under the three smallness conditions, the tail is small on `Q`. -/
lemma q04_core {d : ℕ} {K : X d → ℂ} {A : ℝ} {T0 : (X d → ℂ) → X d → ℂ} (hK : CZKernel K A)
    (hrep : OffSupportRep T0 K) (hlin : LinearOnTest T0) (Ξ : Finset (X d)) {f : X d → ℂ}
    (hf : TestFn f) (b : ℝ) (c : X d) (h : ℝ) (hh : 0 < h) (x : X d) (hx : x ∈ cubeSet c h)
    (h1 : ENNReal.ofReal (q04_kappa d A * (3 / 2)) * cubeMaximal (fun y ↦ ‖f y‖) x ≤
      ENNReal.ofReal b)
    (h3 : volume (cubeSet c h ∩ {z | ENNReal.ofReal b < modMax T0 Ξ f z}) <
      volume (cubeSet c h) / 2)
    (h2 : volume {z | ENNReal.ofReal b < modMax T0 Ξ ((cubeSet c (3 * h)).indicator f) z} ≤
      volume (cubeSet c h) / 2) :
    essSup (fun z ↦ modMax T0 Ξ ((cubeSet c (3 * h))ᶜ.indicator f) z)
      (volume.restrict (cubeSet c h)) ≤
      ENNReal.ofReal b + ENNReal.ofReal b + ENNReal.ofReal b := by
  set S := cubeSet c (3 * h) with hSdef
  set Q := cubeSet c h with hQdef
  have hSm : MeasurableSet S := q04_cube_meas _ _
  set g : X d → X d → ℂ := fun ξ y ↦ character (-dot ξ y) * Sᶜ.indicator f y with hg
  set k : X d → X d → ℂ := fun ξ y ↦ character (-dot ξ y) * S.indicator f y with hk
  set I : X d → X d → ℂ := fun ξ z ↦ ∫ y, K (z - y) * g ξ y with hI
  set P : X d → Prop := fun z ↦ ∀ ξ ∈ Ξ, (z ∈ Q → T0 (g ξ) z = I ξ z) ∧
    T0 (fun y ↦ character (-dot ξ y) * f y) z = T0 (g ξ) z + 1 * T0 (k ξ) z with hP
  have hPae : ∀ᵐ z ∂volume, P z := by
    rw [eventually_all_finset]
    intro ξ _
    have tg := q04_testFn hf Sᶜ hSm.compl ξ
    have tk := q04_testFn hf S hSm ξ
    filter_upwards [hrep (g ξ) tg, hlin (g ξ) (k ξ) 1 tg tk] with z hz1 hz2
    refine ⟨fun hzQ => hz1 ⟨h, hh, fun y hy => ?_⟩, ?_⟩
    · have hyS : y ∈ S := by
        intro i
        have := q04_coord_le y z i
        have := hzQ i
        have : |y i - c i| ≤ |y i - z i| + |z i - c i| := by
          have := abs_add_le (y i - z i) (z i - c i); ring_nf at this ⊢; linarith
        linarith
      simp only [hg, indicator_of_notMem (show y ∉ Sᶜ from fun h' => h' hyS), mul_zero]
    · rw [← hz2]
      congr 1
      funext y
      by_cases hy : y ∈ S
      · simp [hg, hk, hy]
      · simp [hg, hk, hy]
  have hN0 : volume {z | ¬ P z} = 0 := ae_iff.mp hPae
  set E1 := {z | ENNReal.ofReal b < modMax T0 Ξ f z}
  set E2 := {z | ENNReal.ofReal b < modMax T0 Ξ (S.indicator f) z}
  have hQ0 : volume Q ≠ 0 := by
    rw [hQdef, q04_cube_volume c h hh.le]; simp; positivity
  have hQt : volume Q ≠ ⊤ := by rw [hQdef, q04_cube_volume c h hh.le]; simp
  obtain ⟨z0, hz0Q, hz0E1, hz0E2, hz0P⟩ : ∃ z0 ∈ Q, z0 ∉ E1 ∧ z0 ∉ E2 ∧ P z0 := by
    by_contra hcon
    push Not at hcon
    have hsub : Q ⊆ (Q ∩ E1) ∪ E2 ∪ {z | ¬ P z} := by
      intro z hzQ
      by_cases e1 : z ∈ E1
      · exact Or.inl (Or.inl ⟨hzQ, e1⟩)
      by_cases e2 : z ∈ E2
      · exact Or.inl (Or.inr e2)
      exact Or.inr (fun hPz => (hcon z hzQ e1 e2) hPz)
    have := measure_mono (μ := volume) hsub
    have h4 := (measure_union_le (μ := volume) ((Q ∩ E1) ∪ E2) {z | ¬ P z}).trans
      (add_le_add_left (measure_union_le (μ := volume) (Q ∩ E1) E2) _)
    rw [hN0, add_zero] at h4
    have h5 : volume (Q ∩ E1) + volume E2 < volume Q / 2 + volume Q / 2 :=
      ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENNReal.div_ne_top hQt (by norm_num))
        h2) h3 h2
    rw [ENNReal.add_halves] at h5
    exact absurd (this.trans h4) (not_le.mpr h5)
  have hz0bound : ∀ ξ ∈ Ξ, ‖I ξ z0‖ₑ ≤ ENNReal.ofReal b + ENNReal.ofReal b := by
    intro ξ hξ
    have e := hz0P ξ hξ
    have e' : I ξ z0 = T0 (fun y ↦ character (-dot ξ y) * f y) z0 - T0 (k ξ) z0 := by
      rw [← e.1 hz0Q, e.2]; ring
    rw [e']
    refine (enorm_sub_le).trans (add_le_add ?_ ?_)
    · have := not_lt.mp (show ¬ ENNReal.ofReal b < modMax T0 Ξ f z0 from hz0E1)
      refine le_trans ?_ this
      refine le_trans ?_ (le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) => ENNReal.ofReal
        ‖character (dot ξ z0) * T0 (fun y ↦ character (-dot ξ y) * f y) z0‖) ξ hξ)
      rw [norm_mul, norm_character, one_mul, ofReal_norm]
    · have := not_lt.mp (show ¬ ENNReal.ofReal b < modMax T0 Ξ (S.indicator f) z0 from hz0E2)
      refine le_trans ?_ this
      refine le_trans ?_ (le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) => ENNReal.ofReal
        ‖character (dot ξ z0) * T0 (fun y ↦ character (-dot ξ y) * S.indicator f y) z0‖) ξ hξ)
      rw [norm_mul, norm_character, one_mul, ofReal_norm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem (μ := volume) (q04_cube_meas c h),
    ae_restrict_of_ae (s := Q) hPae] with z hzQ hPz
  refine iSup₂_le fun ξ hξ => ?_
  have hgz : (fun y ↦ character (-dot ξ y) * Sᶜ.indicator f y) = g ξ := rfl
  rw [hgz, norm_mul, norm_character, one_mul, (hPz ξ hξ).1 hzQ, ofReal_norm]
  have hdiff : I ξ z - I ξ z0 = ∫ y, (K (z - y) - K (z0 - y)) * g ξ y := by
    simp only [hI]
    rw [← integral_sub (q04_integrable hK c h hh z hzQ hf ξ)
      (q04_integrable hK c h hh z0 hz0Q hf ξ)]
    congr 1; funext y; ring
  calc ‖I ξ z‖ₑ = ‖I ξ z0 + (I ξ z - I ξ z0)‖ₑ := by rw [add_sub_cancel]
    _ ≤ ‖I ξ z0‖ₑ + ‖I ξ z - I ξ z0‖ₑ := enorm_add_le _ _
    _ ≤ (ENNReal.ofReal b + ENNReal.ofReal b) + ENNReal.ofReal b := by
        refine add_le_add (hz0bound ξ hξ) ?_
        rw [hdiff]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        refine le_trans ?_ h1
        exact q04_tail_lintegral hK c h hh z z0 x hzQ hz0Q hx f hf.1 ξ

lemma q04_rpow_split (b a r : ℝ) (hb : 0 ≤ b) (ha : 0 < a) (hr : 0 ≤ r) (N : ℝ≥0∞) :
    (ENNReal.ofReal b * N / ENNReal.ofReal a) ^ r = ENNReal.ofReal ((b / a) ^ r) * N ^ r := by
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos ha, ENNReal.mul_rpow_of_nonneg _ _ hr,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg hb ha.le) hr]

lemma q04_eLp_pow {d : ℕ} (f : X d → ℂ) (hf : Measurable f) (r : ℝ) (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) volume ^ r = ∫⁻ y, ‖f y‖ₑ ^ r := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_one]

lemma q04_enorm_rpow {d : ℕ} (f : X d → ℂ) (r : ℝ) (hr : 0 ≤ r) (y : X d) :
    ENNReal.ofReal |‖f y‖ ^ r| = ‖f y‖ₑ ^ r := by
  rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr, ofReal_norm]

lemma q04_h3 {d : ℕ} (E Et : Set (X d)) (hEt : MeasurableSet Et) (hsub : E ⊆ Et) (c : X d)
    (h : ℝ) (hh : 0 < h) (x : X d) (hx : x ∈ cubeSet c h)
    (hM : cubeMaximal (Et.indicator (fun _ ↦ (1:ℝ))) x ≤ ENNReal.ofReal (1 / 4)) :
    volume (cubeSet c h ∩ E) < volume (cubeSet c h) / 2 := by
  have hQ := q04_cube_volume c h hh.le
  have hQ0 : volume (cubeSet c h) ≠ 0 := by rw [hQ]; simp; positivity
  have hQt : volume (cubeSet c h) ≠ ⊤ := by rw [hQ]; simp
  have h1 := (q04_le_cubeMaximal _ c h hh x hx).trans hM
  have e : ∫⁻ y in cubeSet c h, ENNReal.ofReal |Et.indicator (fun _ ↦ (1:ℝ)) y| =
      volume (Et ∩ cubeSet c h) := by
    have : (fun y ↦ ENNReal.ofReal |Et.indicator (fun _ ↦ (1:ℝ)) y|) = Et.indicator 1 := by
      funext y; by_cases hy : y ∈ Et <;> simp [hy]
    rw [this, lintegral_indicator_one hEt, Measure.restrict_apply hEt]
  rw [e, ← hQ, ENNReal.div_le_iff hQ0 hQt] at h1
  calc volume (cubeSet c h ∩ E) ≤ volume (Et ∩ cubeSet c h) :=
        measure_mono fun y hy => ⟨hsub hy.2, hy.1⟩
    _ ≤ ENNReal.ofReal (1 / 4) * volume (cubeSet c h) := h1
    _ < 2⁻¹ * volume (cubeSet c h) := by
        refine ENNReal.mul_lt_mul_left hQ0 hQt ?_
        rw [show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ = volume (cubeSet c h) / 2 := by rw [div_eq_mul_inv, mul_comm]

lemma q04_h2 {d : ℕ} {T0 : (X d → ℂ) → X d → ℂ} (r B B'' : ℝ) (hr : 1 < r) (hB : B ≤ B'')
    (hB'' : 0 < B'') (Ξ : Finset (X d)) (hWT : WeakTypeTest r B (modMax T0 Ξ)) {f : X d → ℂ}
    (hf : TestFn f) (a : ℝ) (ha : 0 < a) (c : X d) (h : ℝ) (hh : 0 < h) (x : X d)
    (hx : x ∈ cubeSet c h)
    (hM : cubeMaximal (fun y ↦ ‖f y‖ ^ r) x ≤
      ENNReal.ofReal ((a / (4 * B'')) ^ r / (2 * 3 ^ d))) :
    volume {z | ENNReal.ofReal (a / 4) < modMax T0 Ξ ((cubeSet c (3 * h)).indicator f) z} ≤
      volume (cubeSet c h) / 2 := by
  have hr0 : 0 < r := by linarith
  set S := cubeSet c (3 * h)
  set s2 := (a / (4 * B'')) ^ r / (2 * 3 ^ d) with hs2
  have hs2p : 0 ≤ s2 := by positivity
  have hW := hWT (S.indicator f) (q04_testFn_ind hf S (q04_cube_meas _ _)) (a / 4) (by positivity)
  set N2 := eLpNorm (S.indicator f) (ENNReal.ofReal r) volume
  have hN2 : N2 ^ r ≤ ENNReal.ofReal s2 * ENNReal.ofReal ((2 * (3 * h)) ^ d) := by
    rw [q04_eLp_pow _ (hf.1.indicator (q04_cube_meas _ _)) r hr0]
    have e : (fun y ↦ ‖S.indicator f y‖ₑ ^ r) = S.indicator (fun y ↦ ‖f y‖ₑ ^ r) := by
      funext y; by_cases hy : y ∈ S
      · simp [hy]
      · simp [hy, ENNReal.zero_rpow_of_pos hr0]
    rw [e, lintegral_indicator (q04_cube_meas _ _)]
    have h1 := (q04_le_cubeMaximal (fun y ↦ ‖f y‖ ^ r) c (3 * h) (by positivity) x
      (q04_cube_mono c (by linarith) hx)).trans hM
    simp only [q04_enorm_rpow f r hr0.le] at h1
    rwa [ENNReal.div_le_iff (by simp; positivity) (by simp)] at h1
  have hu : (B'' / (a / 4)) ^ r * (a / (4 * B'')) ^ r = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    rw [show B'' / (a / 4) * (a / (4 * B'')) = 1 by field_simp]
    exact Real.one_rpow r
  have hreal : (B'' / (a / 4)) ^ r * s2 * (2 * (3 * h)) ^ d = (2 * h) ^ d / 2 := by
    have e3 : (2 * (3 * h)) ^ d = 3 ^ d * (2 * h) ^ d := by rw [← mul_pow]; ring
    calc (B'' / (a / 4)) ^ r * s2 * (2 * (3 * h)) ^ d
        = ((B'' / (a / 4)) ^ r * (a / (4 * B'')) ^ r) * (3 ^ d * (2 * h) ^ d) / (2 * 3 ^ d) := by
          rw [hs2, e3]; ring
      _ = _ := by rw [hu]; field_simp
  calc _ ≤ (ENNReal.ofReal B * N2 / ENNReal.ofReal (a / 4)) ^ r := hW
    _ ≤ (ENNReal.ofReal B'' * N2 / ENNReal.ofReal (a / 4)) ^ r := by
        gcongr
    _ = ENNReal.ofReal ((B'' / (a / 4)) ^ r) * N2 ^ r :=
        q04_rpow_split _ _ _ hB''.le (by positivity) hr0.le _
    _ ≤ ENNReal.ofReal ((B'' / (a / 4)) ^ r) *
          (ENNReal.ofReal s2 * ENNReal.ofReal ((2 * (3 * h)) ^ d)) := by gcongr
    _ = ENNReal.ofReal ((2 * h) ^ d / 2) := by
        rw [← ENNReal.ofReal_mul hs2p, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, hreal]
    _ = volume (cubeSet c h) / 2 := by
        rw [q04_cube_volume c h hh.le, ENNReal.ofReal_div_of_pos two_pos]; simp

/-- Chebyshev for the cube maximal function from its strong `(r,r)` bound. -/
lemma q04_m1 {d : ℕ} (r C2 : ℝ) (hr : 1 < r) (hC2 : 0 < C2)
    (hS : StrongPP (cubeMaximal (d := d)) r C2) (f : X d → ℂ) (hf : Measurable f) (s : ℝ)
    (hs : 0 < s) :
    volume {x | ENNReal.ofReal s < cubeMaximal (fun y ↦ ‖f y‖) x} ≤
      ENNReal.ofReal ((C2 / s) ^ r) * eLpNorm f (ENNReal.ofReal r) volume ^ r := by
  have hr0 : 0 < r := by linarith
  set F : X d → ℝ := fun y ↦ ‖f y‖
  have hFm : Measurable F := hf.norm
  have hMm : Measurable (cubeMaximal F) := (m02_cube_bounds d).1 F hFm
  have h1 := mul_meas_ge_le_lintegral₀ (μ := volume)
    (hMm.pow_const r).aemeasurable (ENNReal.ofReal s ^ r)
  have h2 : ∫⁻ x, cubeMaximal F x ^ r ≤ (ENNReal.ofReal C2 * eLpNorm f (ENNReal.ofReal r) volume) ^ r := by
    have := hS F hFm
    rw [eLpNorm_norm f hf.aestronglyMeasurable] at this
    unfold nonnegativeLpNorm at this
    have := ENNReal.rpow_le_rpow this hr0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at this
  have hsub : {x | ENNReal.ofReal s < cubeMaximal F x} ⊆
      {x | ENNReal.ofReal s ^ r ≤ cubeMaximal F x ^ r} := fun x hx =>
    ENNReal.rpow_le_rpow (le_of_lt hx) hr0.le
  have h3 : ENNReal.ofReal s ^ r * volume {x | ENNReal.ofReal s < cubeMaximal F x} ≤
      (ENNReal.ofReal C2 * eLpNorm f (ENNReal.ofReal r) volume) ^ r :=
    (by have := measure_mono (μ := volume) hsub; gcongr : _ ≤ ENNReal.ofReal s ^ r *
      volume {x | ENNReal.ofReal s ^ r ≤ cubeMaximal F x ^ r}) |>.trans h1 |>.trans h2
  rw [← q04_rpow_split C2 s r hC2.le hs hr0.le, ENNReal.div_rpow_of_nonneg _ _ hr0.le,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.rpow_pos (by simpa using hs) ENNReal.ofReal_ne_top).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)), mul_comm]
  exact h3

/-- The grand operator is weak `(r,r)`, with constant depending only on `d, r, A, B`
(chosen before the kernel, the operator and the finite modulation set). -/
theorem grand_modulated_operator_weak_bound (d : ℕ) (r A B : ℝ) (hr : 1 < r) :
    ∃ C > 0, ∀ (K : X d → ℂ) (T0 : (X d → ℂ) → X d → ℂ),
      CZKernel K A → OffSupportRep T0 K → LinearOnTest T0 →
      (∀ Ξ : Finset (X d), WeakTypeTest r B (modMax T0 Ξ)) →
      ∀ Ξ : Finset (X d), WeakTypeTest r C (grandOp T0 Ξ) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨_, ⟨C1, hC1, hW⟩, hSP, _⟩ := m02_cube_bounds d
  obtain ⟨C2, hC2, hS⟩ := hSP r hr
  set κ' := q04_kappa d A * (3 / 2) + 1 with hκ'
  have hκ'p : 0 < κ' := by have := q04_kappa_nonneg d A; positivity
  set B'' := max B 1 with hB''
  have hB''p : 0 < B'' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c1 := (4 * κ' * C2) ^ r
  set c2 := 2 * 3 ^ d * C1 * (4 * B'') ^ r
  set c3 := 4 * C1 * (4 * B'') ^ r
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  refine ⟨(c1 + c2 + c3) ^ (1 / r), ?_, ?_⟩
  · have : 0 < c1 := by positivity
    positivity
  intro K T0 hK hrep hlin hWT Ξ f hf a ha
  set N := eLpNorm f (ENNReal.ofReal r) volume
  set s1 := a / (4 * κ')
  set s2 := (a / (4 * B'')) ^ r / (2 * 3 ^ d)
  set E1 := {z | ENNReal.ofReal (a / 4) < modMax T0 Ξ f z}
  set Et := toMeasurable volume E1
  set S1 := {x | ENNReal.ofReal s1 < cubeMaximal (fun y ↦ ‖f y‖) x}
  set S2 := {x | ENNReal.ofReal s2 < cubeMaximal (fun y ↦ ‖f y‖ ^ r) x}
  set S3 := {x | ENNReal.ofReal (1 / 4) < cubeMaximal (Et.indicator (fun _ ↦ (1:ℝ))) x}
  have hincl : {x | ENNReal.ofReal a < grandOp T0 Ξ f x} ⊆ S1 ∪ S2 ∪ S3 := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨n1, n2⟩, n3⟩ := hcon
    have n1' : cubeMaximal (fun y ↦ ‖f y‖) x ≤ ENNReal.ofReal s1 := not_lt.mp n1
    have n2' : cubeMaximal (fun y ↦ ‖f y‖ ^ r) x ≤ ENNReal.ofReal s2 := not_lt.mp n2
    have n3' : cubeMaximal (Et.indicator (fun _ ↦ (1:ℝ))) x ≤ ENNReal.ofReal (1 / 4) :=
      not_lt.mp n3
    simp only [Set.mem_ofPred_eq, grandOp, lt_iSup_iff] at hx
    obtain ⟨c, h, hh, hxQ, hlt⟩ := hx
    have h1 : ENNReal.ofReal (q04_kappa d A * (3 / 2)) * cubeMaximal (fun y ↦ ‖f y‖) x ≤
        ENNReal.ofReal (a / 4) := by
      calc _ ≤ ENNReal.ofReal κ' * ENNReal.ofReal s1 := by
            gcongr; exact le_add_of_nonneg_right zero_le_one
        _ = ENNReal.ofReal (a / 4) := by
            rw [← ENNReal.ofReal_mul hκ'p.le]; congr 1; simp only [s1]; field_simp
    have h3 := q04_h3 E1 Et (measurableSet_toMeasurable _ _) (subset_toMeasurable _ _) c h hh x
      hxQ n3'
    have h2 := q04_h2 r B B'' hr (le_max_left _ _) hB''p Ξ (hWT Ξ) hf a ha c h hh x hxQ n2'
    have hcore := q04_core hK hrep hlin Ξ hf (a / 4) c h hh x hxQ h1 h3 h2
    have : ENNReal.ofReal (a / 4) + ENNReal.ofReal (a / 4) + ENNReal.ofReal (a / 4) <
        ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)
    exact absurd (hlt.trans_le hcore) (not_lt.mpr this.le)
  -- the three measure bounds
  have m1 : volume S1 ≤ ENNReal.ofReal (c1 / a ^ r) * N ^ r := by
    refine (q04_m1 r C2 hr hC2 hS f hf.1 s1 (by positivity)).trans (le_of_eq ?_)
    congr 2
    rw [show C2 / s1 = 4 * κ' * C2 / a by simp only [s1]; field_simp, Real.div_rpow (by positivity) ha.le]
  have hNr : ∫⁻ y, ‖f y‖ₑ ^ r = N ^ r := (q04_eLp_pow f hf.1 r hr0).symm
  have m2 : volume S2 ≤ ENNReal.ofReal (c2 / a ^ r) * N ^ r := by
    have := hW (fun y ↦ ‖f y‖ ^ r) (hf.1.norm.pow_const r) s2 (by positivity)
    refine this.trans (le_of_eq ?_)
    have e : ∫⁻ y, ‖(fun y ↦ ‖f y‖ ^ r) y‖ₑ = N ^ r := by
      rw [← hNr]; congr 1; funext y
      rw [Real.enorm_eq_ofReal_abs, q04_enorm_rpow f r hr0.le]
    rw [e]
    congr 2
    rw [show s2 = (a / (4 * B'')) ^ r / (2 * 3 ^ d) from rfl,
      Real.div_rpow ha.le (by positivity)]
    field_simp
    simp only [c2]; ring
  have m3 : volume S3 ≤ ENNReal.ofReal (c3 / a ^ r) * N ^ r := by
    have := hW (Et.indicator (fun _ ↦ (1:ℝ)))
      (measurable_const.indicator (measurableSet_toMeasurable _ _)) (1 / 4) (by norm_num)
    refine this.trans ?_
    have e : ∫⁻ y, ‖Et.indicator (fun _ ↦ (1:ℝ)) y‖ₑ = volume E1 := by
      have : (fun y ↦ ‖Et.indicator (fun _ ↦ (1:ℝ)) y‖ₑ) = Et.indicator 1 := by
        funext y; by_cases hy : y ∈ Et <;> simp [hy]
      rw [this, lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    rw [e]
    have hE1 := hWT Ξ f hf (a / 4) (by positivity)
    calc ENNReal.ofReal (C1 / (1 / 4)) * volume E1
        ≤ ENNReal.ofReal (C1 / (1 / 4)) * (ENNReal.ofReal B'' * N / ENNReal.ofReal (a / 4)) ^ r := by
          gcongr
          exact hE1.trans (by gcongr; exact le_max_left _ _)
      _ = ENNReal.ofReal (C1 / (1 / 4)) * (ENNReal.ofReal ((B'' / (a / 4)) ^ r) * N ^ r) := by
          rw [q04_rpow_split _ _ _ hB''p.le (by positivity) hr0.le]
      _ = ENNReal.ofReal (c3 / a ^ r) * N ^ r := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show B'' / (a / 4) = 4 * B'' / a by field_simp, Real.div_rpow (by positivity) ha.le]
          field_simp
          simp only [c3]; ring
  calc volume {x | ENNReal.ofReal a < grandOp T0 Ξ f x} ≤ volume (S1 ∪ S2 ∪ S3) :=
        measure_mono hincl
    _ ≤ volume S1 + volume S2 + volume S3 :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (c1 / a ^ r) * N ^ r + ENNReal.ofReal (c2 / a ^ r) * N ^ r +
          ENNReal.ofReal (c3 / a ^ r) * N ^ r := add_le_add (add_le_add m1 m2) m3
    _ = (ENNReal.ofReal ((c1 + c2 + c3) ^ (1 / r)) * N / ENNReal.ofReal a) ^ r := by
        rw [q04_rpow_split _ _ _ (by positivity) ha hr0.le, ← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        rw [Real.div_rpow (by positivity) ha.le, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hr0.ne', Real.rpow_one]
        ring

/-- `(avg_{3Q} |f|^r)^{1/r}` over the concentric triple of a grid cube. -/
def tripleAvgPow {d : ℕ} (r : ℝ) (f : X d → ℂ) (Q : Cube d) : ℝ≥0∞ :=
  ((∫⁻ y in Q.dilate 3, ENNReal.ofReal ‖f y‖ ^ r) / volume (Q.dilate 3)) ^ (1 / r)

lemma q05_cube_meas {d : ℕ} (Q : Cube d) : MeasurableSet Q.set := by
  have : Q.set = ⋂ i, (fun x : X d ↦ x i) ⁻¹' (Q.axis i).set := by
    ext x; simp [Cube.set]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

lemma q05_cube_volume {d : ℕ} (Q : Cube d) : volume Q.set = ENNReal.ofReal (Q.side ^ d) := by
  have hset : Q.set = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico ((Q.axis i).left) ((Q.axis i).left + (Q.axis i).length)) := by
    ext y; simp [Cube.set, Cell.set]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  have e : ∀ x : Fin d, (Q.axis x).length = Q.side := fun _ => rfl
  simp only [e]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow]
  exact (pow2_pos _).le

lemma q05_cube_vol_pos {d : ℕ} (Q : Cube d) : volume Q.set ≠ 0 := by
  rw [q05_cube_volume]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact pow_pos (pow2_pos _) _

lemma q05_cube_vol_ne_top {d : ℕ} (Q : Cube d) : volume Q.set ≠ ⊤ := by
  rw [q05_cube_volume]; exact ENNReal.ofReal_ne_top

lemma q05_cube_nonempty {d : ℕ} (Q : Cube d) : Q.set.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  exact q05_cube_vol_pos Q (by rw [h, measure_empty])

/-! ### The one-step sparse estimate -/

lemma q05s_testFn_mod {d : ℕ} {g : X d → ℂ} (hg : TestFn g) (ξ : X d) :
    TestFn (fun y ↦ character (-dot ξ y) * g y) := by
  have := q04_testFn hg univ MeasurableSet.univ ξ
  simpa using this

lemma q05s_testFn_add {d : ℕ} {g h : X d → ℂ} (hg : TestFn g) (hh : TestFn h) (c : ℂ) :
    TestFn (fun y ↦ g y + c * h y) := by
  obtain ⟨hm, hc, M, hM⟩ := hg
  obtain ⟨hm', hc', M', hM'⟩ := hh
  refine ⟨hm.add (measurable_const.mul hm'), hc.add (hc'.mul_left), M + ‖c‖ * M', fun x => ?_⟩
  calc ‖g x + c * h x‖ ≤ ‖g x‖ + ‖c‖ * ‖h x‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ M + ‖c‖ * M' := by gcongr; exacts [hM x, hM' x]

lemma q05s_hyperplane_null {d : ℕ} (i : Fin d) (t : ℝ) :
    volume {y : X d | y i = t} = 0 := by
  have hset : {y : X d | y i = t} ⊆ (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ (Function.update (fun _ => (univ : Set ℝ)) i {t})) := by
    intro y hy j _
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, mem_singleton_iff]; exact hy
    · simp [Function.update_of_ne hj]
  refine le_antisymm ((measure_mono hset).trans (le_of_eq ?_)) bot_le
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun j => by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact measurableSet_singleton t
      · simp only [Function.update_of_ne hj]; exact MeasurableSet.univ).nullMeasurableSet,
    volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The face set `{y | ∃ i, y i = c i + s}`: closed and null. -/
def q05s_face {d : ℕ} (c : X d) (s : ℝ) : Set (X d) := {y | ∃ i, y i = c i + s}

lemma q05s_face_closed {d : ℕ} (c : X d) (s : ℝ) : IsClosed (q05s_face c s) := by
  have : q05s_face c s = ⋃ i, {y : X d | y i = c i + s} := by ext y; simp [q05s_face]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (by fun_prop) continuous_const

lemma q05s_face_null {d : ℕ} (c : X d) (s : ℝ) : volume (q05s_face c s) = 0 := by
  have : q05s_face c s = ⋃ i, {y : X d | y i = c i + s} := by ext y; simp [q05s_face]
  rw [this]
  exact measure_iUnion_null fun i => q05s_hyperplane_null i _

/-- Splitting `u = t + v + w` with `w` supported on a closed null set:
`T u ≤ T t + T v` almost everywhere. -/
lemma q05s_sub3 {d : ℕ} {K : X d → ℂ} {T0 : (X d → ℂ) → X d → ℂ}
    (hrep : OffSupportRep T0 K) (hlin : LinearOnTest T0) (Ξ : Finset (X d))
    {u t v w : X d → ℂ} (ht : TestFn t) (hv : TestFn v) (hw : TestFn w)
    (huw : ∀ y, u y = t y + v y + w y) (F : Set (X d)) (hF : IsClosed F)
    (hF0 : volume F = 0) (hwF : ∀ y ∉ F, w y = 0) :
    ∀ᵐ x ∂volume, modMax T0 Ξ u x ≤ modMax T0 Ξ t x + modMax T0 Ξ v x := by
  have hall : ∀ᵐ x ∂volume, ∀ ξ ∈ Ξ,
      T0 (fun y ↦ character (-dot ξ y) * u y) x =
        T0 (fun y ↦ character (-dot ξ y) * t y) x +
          T0 (fun y ↦ character (-dot ξ y) * v y) x := by
    rw [eventually_all_finset]
    intro ξ _
    set tξ := fun y ↦ character (-dot ξ y) * t y
    set vξ := fun y ↦ character (-dot ξ y) * v y
    set wξ := fun y ↦ character (-dot ξ y) * w y
    have htt := q05s_testFn_mod ht ξ
    have hvt := q05s_testFn_mod hv ξ
    have hwt := q05s_testFn_mod hw ξ
    have hvw := q05s_testFn_add hvt hwt 1
    have e : (fun y ↦ character (-dot ξ y) * u y) =
        fun y ↦ tξ y + 1 * (fun y ↦ vξ y + 1 * wξ y) y := by
      funext y; simp only [tξ, vξ, wξ, huw]; ring
    have hwae : ∀ᵐ x ∂volume, x ∉ F := measure_eq_zero_iff_ae_notMem.mp hF0
    filter_upwards [hlin tξ _ 1 htt hvw, hlin vξ wξ 1 hvt hwt, hrep wξ hwt, hwae]
      with x h1 h2 h3 hxF
    have hw0 : T0 wξ x = 0 := by
      rw [h3]
      · refine integral_eq_zero_of_ae ?_
        filter_upwards [hwae] with y hy
        simp [wξ, hwF y hy]
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl x hxF
        refine ⟨δ, hδ, fun y hy => ?_⟩
        have : y ∈ Fᶜ := hball (by rw [Metric.mem_ball]; exact hy)
        simp [wξ, hwF y this]
    rw [e, h1, h2, hw0]; ring
  filter_upwards [hall] with x hx
  refine iSup₂_le fun ξ hξ => ?_
  rw [hx ξ hξ, mul_add]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add
    (le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) => ENNReal.ofReal
      ‖character (dot ξ x) * T0 (fun y ↦ character (-dot ξ y) * t y) x‖) ξ hξ)
    (le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) => ENNReal.ofReal
      ‖character (dot ξ x) * T0 (fun y ↦ character (-dot ξ y) * v y) x‖) ξ hξ)

lemma q05s_center_apply {d : ℕ} (P : Cube d) (i : Fin d) : P.center i = (P.axis i).center := rfl

lemma q05s_len {d : ℕ} (P : Cube d) (i : Fin d) : (P.axis i).length = P.side := rfl

lemma q05s_set_sub {d : ℕ} (P : Cube d) : P.set ⊆ cubeSet P.center (P.side / 2) := by
  intro x hx i
  have h := hx i
  simp only [Cell.set, mem_Ico] at h
  rw [q05s_center_apply, Cell.center, q05s_len]
  rw [q05s_len] at h
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

lemma q05s_dilate_sub {d : ℕ} (P : Cube d) :
    P.dilate 3 ⊆ cubeSet P.center (3 * (P.side / 2)) := by
  intro x hx i
  have h := hx i
  simp only [Cell.dilate, mem_Ico, q05s_len] at h
  rw [q05s_center_apply, abs_le]; constructor <;> linarith [h.1, h.2]

lemma q05s_diff_face {d : ℕ} (P : Cube d) :
    cubeSet P.center (3 * (P.side / 2)) \ P.dilate 3 ⊆
      q05s_face P.center (3 * (P.side / 2)) := by
  rintro x ⟨hx, hx'⟩
  simp only [Cube.dilate, mem_ofPred_eq, not_forall] at hx'
  obtain ⟨i, hi⟩ := hx'
  refine ⟨i, ?_⟩
  rw [q05s_center_apply]
  have h := hx i
  simp only [Cell.dilate, mem_Ico, q05s_len, not_and_or, not_le, not_lt] at hi
  rw [q05s_center_apply, abs_le] at h
  rcases hi with hi | hi <;> linarith [h.1, h.2]

lemma q05s_dilate_meas {d : ℕ} (P : Cube d) (a : ℝ) : MeasurableSet (P.dilate a) := by
  have : P.dilate a = ⋂ i, (fun x : X d ↦ x i) ⁻¹' (P.axis i).dilate a := by
    ext x; simp [Cube.dilate]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

lemma q05s_dilate_volume {d : ℕ} (P : Cube d) :
    volume (P.dilate 3) = ENNReal.ofReal ((3 * P.side) ^ d) := by
  have hset : P.dilate 3 = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico ((P.axis i).center - 3 * P.side / 2)
        ((P.axis i).center + 3 * P.side / 2)) := by
    ext y; simp [Cube.dilate, Cell.dilate, q05s_len]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico]
  have e : ∀ x : Fin d, (P.axis x).center + 3 * P.side / 2 - ((P.axis x).center - 3 * P.side / 2)
      = 3 * P.side := fun _ => by ring
  simp only [e]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow]
  have := pow2_pos P.k
  unfold Cube.side; positivity

lemma q05s_dilate_vol_eq {d : ℕ} (P : Cube d) :
    volume (P.dilate 3) = 3 ^ d * volume P.set := by
  rw [q05s_dilate_volume, q05_cube_volume, mul_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  simp

lemma q05s_axis_le {d : ℕ} (P Q : Cube d) (h : P.set ⊆ Q.set) (i : Fin d) :
    (Q.axis i).left ≤ (P.axis i).left ∧
      (P.axis i).left + P.side ≤ (Q.axis i).left + Q.side := by
  have hs := Cube.axis_subset_of_subset P Q h i
  simp only [Cell.set, q05s_len] at hs
  have hp : (P.axis i).left < (P.axis i).left + P.side := by
    have := pow2_pos P.k; unfold Cube.side; linarith
  exact (Set.Ico_subset_Ico_iff hp).mp hs

lemma q05s_dilate_mono {d : ℕ} (P Q : Cube d) (h : P.set ⊆ Q.set) :
    P.dilate 3 ⊆ Q.dilate 3 := by
  intro x hx i
  have hi := hx i
  obtain ⟨h1, h2⟩ := q05s_axis_le P Q h i
  simp only [Cell.dilate, Cell.center, mem_Ico, q05s_len] at hi ⊢
  have := pow2_pos P.k
  have hP : 0 < P.side := this
  constructor <;> linarith [hi.1, hi.2]

lemma q05s_k_le {d : ℕ} (hd : d ≠ 0) (P Q : Cube d) (h : P.set ⊆ Q.set) : P.k ≤ Q.k := by
  obtain ⟨h1, h2⟩ := q05s_axis_le P Q h ⟨0, Nat.pos_of_ne_zero hd⟩
  exact Cube.k_le_of_side_le P Q (by linarith)

lemma q05s_nested {d : ℕ} (P P' : Cube d) (hg : P.grid = P'.grid) (hk : P.k ≤ P'.k) :
    Disjoint P.set P'.set ∨ P.set ⊆ P'.set := by
  by_cases h : ∃ i, Disjoint (P.axis i).set (P'.axis i).set
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Set.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp hi (hx i) (hx' i))
  · push Not at h
    refine Or.inr fun x hx i => ?_
    rcases Cell.nested_aux (P.axis i) (P'.axis i) (by simp [Cube.axis, hg]) hk with h' | h'
    · exact absurd h' (h i)
    · exact h' (hx i)

lemma q05s_parent {d : ℕ} (P : Cube d) :
    ∃ P' : Cube d, P'.grid = P.grid ∧ P'.k = P.k + 1 ∧ P.set ⊆ P'.set := by
  choose m hm using fun i => Cell.exists_parent P.k (P.index i) (P.grid i)
  exact ⟨⟨P.k + 1, m, P.grid⟩, rfl, rfl, fun x hx i => hm i (hx i)⟩

/-- The grid cube of grid `g` and scale `k` containing `x`. -/
def q05s_cubeAt {d : ℕ} (g : Fin d → Fin 3) (k : ℤ) (x : X d) : Cube d :=
  ⟨k, fun i => (cellAt (g i) k (x i)).index, g⟩

lemma q05s_mem_cubeAt {d : ℕ} (g : Fin d → Fin 3) (k : ℤ) (x : X d) :
    x ∈ (q05s_cubeAt g k x).set := by
  intro i
  show x i ∈ (Cell.mk k (cellAt (g i) k (x i)).index (g i)).set
  rw [Cell.mem_set_iff]
  simp only [cellAt, ← neg_one_zpow_eq_gridSign]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma q05s_cubeAt_side {d : ℕ} (g : Fin d → Fin 3) (k : ℤ) (x : X d) :
    (q05s_cubeAt g k x).side = pow2 k := rfl

lemma q05s_cubeAt_ball {d : ℕ} (g : Fin d → Fin 3) (k : ℤ) (x : X d) :
    (q05s_cubeAt g k x).set ⊆ Metric.closedBall x ((d + 1) * pow2 k) := by
  intro y hy
  have hx := q05s_mem_cubeAt g k x
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hp := pow2_pos k
  have h1 : ‖y - x‖ ≤ 2 * (pow2 k / 2) * d := by
    refine q04_norm_le _ _ (by positivity) fun i => ?_
    have a := hy i; have b := hx i
    simp only [Cell.set, mem_Ico] at a b
    rw [q05s_len, q05s_cubeAt_side] at a b
    simp only [PiLp.sub_apply]
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  nlinarith

lemma q05s_ball_vol {d : ℕ} (x : X d) (R : ℝ) (hR : 0 ≤ R) :
    volume (Metric.closedBall x R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
  rw [← q04_cube_volume x R hR]
  refine measure_mono fun y hy i => ?_
  rw [Metric.mem_closedBall] at hy
  exact (q04_coord_le y x i).trans hy

/-- Dyadic density: a.e. point of a measurable set has density `> 1/2` in all small grid
cubes containing it. -/
lemma q05s_density {d : ℕ} (g : Fin d → Fin 3) (Et : Set (X d)) (hEt : MeasurableSet Et) :
    ∀ᵐ x ∂volume, x ∈ Et → ∃ k0 : ℤ, ∀ k ≤ k0,
      volume (q05s_cubeAt g k x).set < 2 * volume (Et ∩ (q05s_cubeAt g k x).set) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hEt.compl]
    with x hx hxE
  rw [indicator_of_notMem (show x ∉ Etᶜ from fun h => h hxE)] at hx
  set m : ℝ := (2 * (d + 1)) ^ d with hm
  have hm0 : 0 < m := by positivity
  set η : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * m))
  have hη : (0 : ℝ≥0∞) < η := by simp [η]; positivity
  have hev := (tendsto_order.1 hx).2 η hη
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hε0 : (0:ℝ) < ε := hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (d + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨-(n : ℤ), fun k hk => ?_⟩
  set P := q05s_cubeAt g k x
  have hp := pow2_pos k
  have hpk : pow2 k < ε / (d + 1) := by
    calc pow2 k ≤ pow2 (-(n : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hk
      _ = (1 / 2) ^ n := by unfold pow2; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      _ < _ := hn
  set R := (d + 1) * pow2 k
  have hR : 0 < R := by positivity
  have hRε : R < ε := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < d + 1)).mp hpk
    simp only [R]; linarith
  have hratio := hεs ⟨hR, hRε⟩
  simp only [mem_ofPred_eq] at hratio
  set B := Metric.closedBall x R
  have hB0 : volume B ≠ 0 := (Metric.measure_closedBall_pos volume x hR).ne'
  have hBt : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hPvol : volume P.set = ENNReal.ofReal (pow2 k ^ d) := q05_cube_volume P
  have hPt : volume P.set ≠ ⊤ := q05_cube_vol_ne_top P
  have h1 : volume (P.set \ Et) < volume P.set / 2 := by
    calc volume (P.set \ Et) ≤ volume (Etᶜ ∩ B) :=
          measure_mono fun y hy => ⟨hy.2, q05s_cubeAt_ball g k x hy.1⟩
      _ = volume (Etᶜ ∩ B) / volume B * volume B := (ENNReal.div_mul_cancel hB0 hBt).symm
      _ < η * volume B := ENNReal.mul_lt_mul_left hB0 hBt hratio
      _ ≤ η * ENNReal.ofReal ((2 * R) ^ d) := by gcongr; exact q05s_ball_vol x R hR.le
      _ = ENNReal.ofReal (pow2 k ^ d / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [R, hm]
          rw [show (2 * ((d + 1 : ℝ) * pow2 k)) ^ d = (2 * (d + 1)) ^ d * pow2 k ^ d by
            rw [← mul_pow]; ring]
          field_simp
      _ = volume P.set / 2 := by
          rw [hPvol, ENNReal.ofReal_div_of_pos two_pos]; simp
  have h2 := measure_inter_add_sdiff (μ := volume) P.set hEt
  have h3 : volume P.set / 2 + volume P.set / 2 < volume (P.set ∩ Et) + volume P.set / 2 := by
    rw [ENNReal.add_halves]
    calc volume P.set = volume (P.set ∩ Et) + volume (P.set \ Et) := h2.symm
      _ < _ := by
        refine ENNReal.add_lt_add_left ?_ h1
        exact ne_top_of_le_ne_top hPt (measure_mono inter_subset_left)
  have h4 := (ENNReal.add_lt_add_iff_right (ENNReal.div_ne_top hPt (by norm_num))).mp h3
  rw [inter_comm] at h4
  calc volume P.set = 2 * (volume P.set / 2) := (ENNReal.mul_div_cancel two_ne_zero
        (by norm_num)).symm
    _ < 2 * volume (Et ∩ P.set) := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) h4

lemma q05s_parent_vol {d : ℕ} (P P' : Cube d) (hk : P'.k = P.k + 1) :
    volume P'.set = 2 ^ d * volume P.set := by
  rw [q05_cube_volume, q05_cube_volume]
  have : P'.side = 2 * P.side := by
    unfold Cube.side pow2; rw [hk, zpow_add_one₀ (by norm_num)]; ring
  rw [this, mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- Dyadic Calderón–Zygmund selection inside a grid cube for a set of small density. -/
lemma q05s_cz {d : ℕ} (Q : Cube d) (Et : Set (X d)) (hEt : MeasurableSet Et)
    (hsmall : 2 ^ (d + 2) * volume (Et ∩ Q.set) ≤ volume Q.set) :
    ∃ Ch : Set (Cube d),
      (∀ P ∈ Ch, P.grid = Q.grid ∧ P.set ⊆ Q.set ∧ 2 * volume (Et ∩ P.set) ≤ volume P.set) ∧
      Ch.PairwiseDisjoint Cube.set ∧ 2 * volume (⋃ P ∈ Ch, P.set) ≤ volume Q.set ∧
      ∀ᵐ x ∂volume, x ∈ Q.set → x ∈ Et → x ∈ ⋃ P ∈ Ch, P.set := by
  set D : Set (Cube d) := {P | P.grid = Q.grid ∧ P.set ⊆ Q.set ∧
    volume P.set < 2 ^ (d + 1) * volume (Et ∩ P.set)} with hD
  have hQt := q05_cube_vol_ne_top Q
  have hnotQ : ∀ P ∈ D, ¬ Q.set ⊆ P.set := by
    intro P hP hQP
    have he : P.set = Q.set := subset_antisymm hP.2.1 hQP
    have h1 := hP.2.2
    rw [he] at h1
    have h2 : 2 ^ (d + 1) * volume (Et ∩ Q.set) ≤ 2 ^ (d + 2) * volume (Et ∩ Q.set) := by
      gcongr; · norm_num
      · omega
    exact absurd (h1.trans_le (h2.trans hsmall)) (lt_irrefl _)
  have hkle : ∀ P ∈ D, P.k ≤ Q.k := by
    intro P hP
    by_cases hd : d = 0
    · subst hd
      exact absurd (fun x _ i => Fin.elim0 i) (hnotQ P hP)
    · exact q05s_k_le hd P Q hP.2.1
  set Ch : Set (Cube d) := {P | P ∈ D ∧ ∀ P' ∈ D, P.set ⊆ P'.set → P'.k ≤ P.k} with hCh
  have hmax : ∀ x, ∀ P0 ∈ D, x ∈ P0.set → ∃ P ∈ Ch, x ∈ P.set := by
    intro x P0 hP0 hx
    obtain ⟨k, ⟨P, hP, hxP, rfl⟩, hk⟩ := Int.exists_greatest_of_bdd
      (P := fun k => ∃ P ∈ D, x ∈ P.set ∧ P.k = k)
      ⟨Q.k, fun z ⟨P, hP, _, hz⟩ => hz ▸ hkle P hP⟩ ⟨P0.k, P0, hP0, hx, rfl⟩
    exact ⟨P, ⟨hP, fun P' hP' hPP' => hk P'.k ⟨P', hP', hPP' hxP, rfl⟩⟩, hxP⟩
  have hdisj : Ch.PairwiseDisjoint Cube.set := by
    have key : ∀ P ∈ Ch, ∀ P' ∈ Ch, P ≠ P' → P.k ≤ P'.k → Disjoint P.set P'.set := by
      intro P hP P' hP' hne hk
      rcases q05s_nested P P' (hP.1.1.trans hP'.1.1.symm) hk with h | h
      · exact h
      · have hk' := hP.2 P' hP'.1 h
        obtain ⟨x, hx⟩ := q05_cube_nonempty P
        exact absurd (Cube.eq_of_k_eq P P' x (hP.1.1.trans hP'.1.1.symm) (le_antisymm hk hk')
          hx (h hx)) hne
    intro P hP P' hP' hne
    rcases le_total P.k P'.k with h | h
    · exact key P hP P' hP' hne h
    · exact (key P' hP' P hP (Ne.symm hne) h).symm
  refine ⟨Ch, ?_, hdisj, ?_, ?_⟩
  · intro P hP
    refine ⟨hP.1.1, hP.1.2.1, ?_⟩
    obtain ⟨P', hg', hk', hPP'⟩ := q05s_parent P
    have hP'Q : P'.set ⊆ Q.set := by
      by_contra hcon
      have hkQ := hkle P hP.1
      rcases lt_or_eq_of_le hkQ with hlt | heq
      · rcases q05s_nested P' Q (hg'.trans hP.1.1) (by omega) with h | h
        · obtain ⟨x, hx⟩ := q05_cube_nonempty P
          exact Set.disjoint_left.mp h (hPP' hx) (hP.1.2.1 hx)
        · exact hcon h
      · obtain ⟨x, hx⟩ := q05_cube_nonempty P
        have := Cube.eq_of_k_eq P Q x hP.1.1 heq hx (hP.1.2.1 hx)
        exact hnotQ P hP.1 (this ▸ subset_rfl)
    have hP'D : P' ∉ D := by
      intro h
      have := hP.2 P' h hPP'
      omega
    have h1 : 2 ^ (d + 1) * volume (Et ∩ P'.set) ≤ volume P'.set := by
      by_contra hcon
      exact hP'D ⟨hg'.trans hP.1.1, hP'Q, not_le.mp hcon⟩
    refine (ENNReal.mul_le_mul_iff_right (a := 2 ^ d) (by simp) (by simp)).mp ?_
    calc 2 ^ d * (2 * volume (Et ∩ P.set)) ≤ 2 ^ d * (2 * volume (Et ∩ P'.set)) := by
          gcongr
      _ = 2 ^ (d + 1) * volume (Et ∩ P'.set) := by ring
      _ ≤ volume P'.set := h1
      _ = 2 ^ d * volume P.set := q05s_parent_vol P P' hk'
  · have hm : ∀ P ∈ Ch, MeasurableSet P.set := fun P _ => q05_cube_meas P
    calc 2 * volume (⋃ P ∈ Ch, P.set) = 2 * ∑' P : Ch, volume (P : Cube d).set := by
          rw [measure_biUnion (Set.to_countable _) hdisj hm]
      _ ≤ 2 * ∑' P : Ch, 2 ^ (d + 1) * volume (Et ∩ (P : Cube d).set) := by
          gcongr with P
          exact P.2.1.2.2.le
      _ = 2 * 2 ^ (d + 1) * volume (⋃ P ∈ Ch, Et ∩ P.set) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion (Set.to_countable _)
            (hdisj.mono fun P => inter_subset_right) (fun P hP => hEt.inter (hm P hP)), mul_assoc]
      _ ≤ 2 ^ (d + 2) * volume (Et ∩ Q.set) := by
          rw [show (2 : ℝ≥0∞) * 2 ^ (d + 1) = 2 ^ (d + 2) by ring]
          gcongr
          exact iUnion₂_subset fun P hP => inter_subset_inter_right _ hP.1.2.1
      _ ≤ volume Q.set := hsmall
  · filter_upwards [q05s_density Q.grid Et hEt] with x hx hxQ hxE
    obtain ⟨k0, hk0⟩ := hx hxE
    set k := min k0 Q.k
    set P := q05s_cubeAt Q.grid k x
    have hxP := q05s_mem_cubeAt Q.grid k x
    have hPQ : P.set ⊆ Q.set := by
      rcases q05s_nested P Q rfl (min_le_right _ _) with h | h
      · exact absurd (Set.disjoint_left.mp h hxP) (not_not.mpr hxQ)
      · exact h
    have hPD : P ∈ D := by
      refine ⟨rfl, hPQ, (hk0 k (min_le_left _ _)).trans_le ?_⟩
      gcongr
      calc (2 : ℝ≥0∞) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨P', hP', hxP'⟩ := hmax x P hPD hxP
    exact mem_iUnion₂.mpr ⟨P', hP', hxP'⟩

/-- On a subcube `P ⊆ Q`, the local operator splits into the grand tail at any point of `P`
plus the local operator of `P`. -/
lemma q05s_local {d : ℕ} {K : X d → ℂ} {T0 : (X d → ℂ) → X d → ℂ}
    (hrep : OffSupportRep T0 K) (hlin : LinearOnTest T0) (Ξ : Finset (X d)) {f : X d → ℂ}
    (hf : TestFn f) (Q P : Cube d) (hPQ : P.set ⊆ Q.set) (z : X d) (hz : z ∈ P.set) :
    ∀ᵐ x ∂volume, x ∈ P.set →
      modMax T0 Ξ ((Q.dilate 3).indicator f) x ≤
        grandOp T0 Ξ ((Q.dilate 3).indicator f) z + modMax T0 Ξ ((P.dilate 3).indicator f) x := by
  set g := (Q.dilate 3).indicator f with hgdef
  set c := P.center
  set h := P.side / 2 with hhdef
  have hh : 0 < h := half_pos (pow2_pos P.k)
  set S3 := cubeSet c (3 * h) with hS3
  set D3 := P.dilate 3 with hD3
  have hg : TestFn g := q04_testFn_ind hf _ (q05s_dilate_meas Q 3)
  have hS3m : MeasurableSet S3 := q04_cube_meas _ _
  have hD3m : MeasurableSet D3 := q05s_dilate_meas P 3
  have hDS : D3 ⊆ S3 := q05s_dilate_sub P
  have hDQ : D3 ⊆ Q.dilate 3 := q05s_dilate_mono P Q hPQ
  have hsplit := q05s_sub3 hrep hlin Ξ (u := g) (t := S3ᶜ.indicator g) (v := D3.indicator f)
    (w := (S3 \ D3).indicator g) (q04_testFn_ind hg _ hS3m.compl)
    (q04_testFn_ind hf _ hD3m) (q04_testFn_ind hg _ (hS3m.diff hD3m))
    (fun y => by
      by_cases h1 : y ∈ D3
      · have h2 : y ∈ S3 := hDS h1
        simp [h1, h2, hgdef, hDQ h1]
      · by_cases h2 : y ∈ S3
        · simp [h1, h2]
        · simp [h1, h2])
    (q05s_face c (3 * h)) (q05s_face_closed _ _) (q05s_face_null _ _)
    (fun y hy => by
      rw [indicator_of_notMem]
      exact fun hy' => hy (q05s_diff_face P hy'))
  have hess := (ae_restrict_iff' (μ := volume) (q04_cube_meas c h)).mp
    (ENNReal.ae_le_essSup (μ := volume.restrict (cubeSet c h))
      (fun x => modMax T0 Ξ (S3ᶜ.indicator g) x))
  have hG : essSup (fun x => modMax T0 Ξ (S3ᶜ.indicator g) x) (volume.restrict (cubeSet c h)) ≤
      grandOp T0 Ξ g z :=
    le_iSup_of_le c (le_iSup_of_le h (le_iSup_of_le hh
      (le_iSup_of_le (q05s_set_sub P hz) le_rfl)))
  filter_upwards [hsplit, hess] with x hx1 hx2 hxP
  exact hx1.trans (add_le_add ((hx2 (q05s_set_sub P hxP)).trans hG) le_rfl)

lemma q05s_dil_ne_zero {d : ℕ} (Q : Cube d) : volume (Q.dilate 3) ≠ 0 := by
  rw [q05s_dilate_vol_eq]; exact mul_ne_zero (by simp) (q05_cube_vol_pos Q)

lemma q05s_dil_ne_top {d : ℕ} (Q : Cube d) : volume (Q.dilate 3) ≠ ⊤ := by
  rw [q05s_dilate_vol_eq]; exact ENNReal.mul_ne_top (by simp) (q05_cube_vol_ne_top Q)

lemma q05s_Npow {d : ℕ} (r : ℝ) (hr0 : 0 < r) {f : X d → ℂ} (hf : Measurable f) (Q : Cube d) :
    eLpNorm ((Q.dilate 3).indicator f) (ENNReal.ofReal r) volume ^ r =
      tripleAvgPow r f Q ^ r * volume (Q.dilate 3) := by
  rw [q04_eLp_pow _ (hf.indicator (q05s_dilate_meas Q 3)) r hr0, tripleAvgPow,
    ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
    ENNReal.div_mul_cancel (q05s_dil_ne_zero Q) (q05s_dil_ne_top Q)]
  have e : (fun y ↦ ‖(Q.dilate 3).indicator f y‖ₑ ^ r) =
      (Q.dilate 3).indicator (fun y ↦ ENNReal.ofReal ‖f y‖ ^ r) := by
    funext y
    by_cases hy : y ∈ Q.dilate 3
    · simp [hy, ofReal_norm]
    · simp [hy, ENNReal.zero_rpow_of_pos hr0]
  rw [e, lintegral_indicator (q05s_dilate_meas Q 3)]

/-- One stopping step of the sparse domination (Lerner's argument): for each grid cube `Q`
there are pairwise disjoint same-grid subcubes `P ⊆ Q` of total measure at most `|Q|/2`
such that, a.e. on `Q`,
`T(f 1_{3Q}) ≤ C (avg_{3Q}|f|^r)^{1/r} + Σ_P 1_P T(f 1_{3P})`. -/
theorem q05_step (d : ℕ) (r A B : ℝ) (hr : 1 < r) :
    ∃ C > 0, ∀ (K : X d → ℂ) (T0 : (X d → ℂ) → X d → ℂ) (Ξ : Finset (X d))
      (f : X d → ℂ),
      CZKernel K A → OffSupportRep T0 K → LinearOnTest T0 →
      (∀ Ξ' : Finset (X d), WeakTypeTest r B (modMax T0 Ξ')) → TestFn f →
      ∀ Q : Cube d, ∃ Ch : Set (Cube d),
        (∀ P ∈ Ch, P.grid = Q.grid ∧ P.set ⊆ Q.set) ∧ Ch.PairwiseDisjoint Cube.set ∧
        2 * volume (⋃ P ∈ Ch, P.set) ≤ volume Q.set ∧
        ∀ᵐ x ∂volume, x ∈ Q.set →
          modMax T0 Ξ ((Q.dilate 3).indicator f) x ≤
            ENNReal.ofReal C * tripleAvgPow r f Q +
              ∑' P : Cube d, if P ∈ Ch ∧ x ∈ P.set then
                modMax T0 Ξ ((P.dilate 3).indicator f) x else 0 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨C4, hC4, hQ4⟩ := grand_modulated_operator_weak_bound d r A B hr
  set B'' := max B 1 with hB''
  have hB''p : 0 < B'' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set X0 : ℝ := 2 ^ (d + 2) * 3 ^ d * (B'' ^ r + C4 ^ r) with hX0
  have hX0p : 0 < X0 := by positivity
  set α : ℝ := X0 ^ (1 / r) with hα
  have hαp : 0 < α := by positivity
  have hαr : α ^ r = X0 := by
    rw [hα, ← Real.rpow_mul hX0p.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  refine ⟨α, hαp, ?_⟩
  intro K T0 Ξ f hK hrep hlin hWT hf Q
  set g := (Q.dilate 3).indicator f with hgdef
  have hg : TestFn g := q04_testFn_ind hf _ (q05s_dilate_meas Q 3)
  set AQ := tripleAvgPow r f Q with hAQ
  -- trivial cases
  by_cases htop : AQ = ⊤
  · refine ⟨∅, by simp, by simp, by simp, Eventually.of_forall fun x _ => ?_⟩
    rw [htop, ENNReal.mul_top (by simpa using hαp)]
    simp
  have hN := q05s_Npow r hr0 hf.1 Q
  by_cases hzero : AQ = 0
  · refine ⟨∅, by simp, by simp, by simp, ?_⟩
    have hN0 : eLpNorm g (ENNReal.ofReal r) volume = 0 := by
      rw [← hAQ, hzero, ENNReal.zero_rpow_of_pos hr0, zero_mul] at hN
      exact (ENNReal.rpow_eq_zero_iff.mp hN).elim (fun h => h.1) (fun h => absurd h.2 (by linarith))
    have hlev : ∀ n : ℕ, volume {x | ENNReal.ofReal (1 / (n + 1)) < modMax T0 Ξ g x} = 0 := by
      intro n
      refine le_antisymm ((hWT Ξ g hg _ (by positivity)).trans (le_of_eq ?_)) bot_le
      rw [hN0, mul_zero, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hr0]
    have hnull : volume (⋃ n : ℕ, {x | ENNReal.ofReal (1 / (n + 1)) < modMax T0 Ξ g x}) = 0 :=
      measure_iUnion_null hlev
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx _
    have h0 : modMax T0 Ξ g x = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      refine hx (mem_iUnion.mpr ⟨n, lt_of_le_of_lt ?_ hn⟩)
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      exact ENNReal.inv_le_inv.mpr le_self_add
    rw [h0]; exact bot_le
  -- main case
  set a := AQ.toReal with ha
  have hap : 0 < a := ENNReal.toReal_pos hzero htop
  have hAa : AQ = ENNReal.ofReal a := (ENNReal.ofReal_toReal htop).symm
  set lam := α * a with hlam
  have hlam0 : 0 < lam := by positivity
  set N := eLpNorm g (ENNReal.ofReal r) volume
  set E1 := {x | ENNReal.ofReal lam < modMax T0 Ξ g x}
  set E2 := {x | ENNReal.ofReal lam < grandOp T0 Ξ g x}
  set Et := toMeasurable volume (E1 ∪ E2)
  have hEtm : MeasurableSet Et := measurableSet_toMeasurable _ _
  set s := Q.side
  have hs : 0 < s := pow2_pos Q.k
  have hNr : N ^ r = ENNReal.ofReal (a ^ r * (3 * s) ^ d) := by
    rw [hN, ← hAQ, q05s_dilate_volume, hAa, ENNReal.ofReal_rpow_of_nonneg hap.le hr0.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have hE1 : volume E1 ≤ ENNReal.ofReal ((B'' / lam) ^ r * (a ^ r * (3 * s) ^ d)) := by
    calc volume E1 ≤ (ENNReal.ofReal B * N / ENNReal.ofReal lam) ^ r := hWT Ξ g hg lam hlam0
      _ ≤ (ENNReal.ofReal B'' * N / ENNReal.ofReal lam) ^ r := by
          gcongr; exact le_max_left _ _
      _ = _ := by
          rw [q04_rpow_split _ _ _ hB''p.le hlam0 hr0.le, hNr, ← ENNReal.ofReal_mul (by positivity)]
  have hE2 : volume E2 ≤ ENNReal.ofReal ((C4 / lam) ^ r * (a ^ r * (3 * s) ^ d)) := by
    calc volume E2 ≤ (ENNReal.ofReal C4 * N / ENNReal.ofReal lam) ^ r :=
          hQ4 K T0 hK hrep hlin hWT Ξ g hg lam hlam0
      _ = _ := by
          rw [q04_rpow_split _ _ _ hC4.le hlam0 hr0.le, hNr, ← ENNReal.ofReal_mul (by positivity)]
  have hreal : 2 ^ (d + 2) * ((B'' / lam) ^ r * (a ^ r * (3 * s) ^ d) +
      (C4 / lam) ^ r * (a ^ r * (3 * s) ^ d)) = s ^ d := by
    rw [hlam, Real.div_rpow hB''p.le (by positivity), Real.div_rpow hC4.le (by positivity),
      Real.mul_rpow hαp.le hap.le, hαr, mul_pow]
    have : 0 < a ^ r := by positivity
    rw [hX0]
    field_simp
  have hsmall : 2 ^ (d + 2) * volume (Et ∩ Q.set) ≤ volume Q.set := by
    calc 2 ^ (d + 2) * volume (Et ∩ Q.set) ≤ 2 ^ (d + 2) * (volume E1 + volume E2) := by
          gcongr
          calc volume (Et ∩ Q.set) ≤ volume Et := measure_mono inter_subset_left
            _ = volume (E1 ∪ E2) := measure_toMeasurable _
            _ ≤ _ := measure_union_le _ _
      _ ≤ 2 ^ (d + 2) * (ENNReal.ofReal ((B'' / lam) ^ r * (a ^ r * (3 * s) ^ d)) +
            ENNReal.ofReal ((C4 / lam) ^ r * (a ^ r * (3 * s) ^ d))) := by gcongr
      _ = volume Q.set := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            show (2 : ℝ≥0∞) ^ (d + 2) = ENNReal.ofReal (2 ^ (d + 2)) by
              rw [ENNReal.ofReal_pow (by norm_num)]; simp,
            ← ENNReal.ofReal_mul (by positivity), hreal, q05_cube_volume]
  obtain ⟨Ch, hCh1, hdisj, hhalf, hae⟩ := q05s_cz Q Et hEtm hsmall
  refine ⟨Ch, fun P hP => ⟨(hCh1 P hP).1, (hCh1 P hP).2.1⟩, hdisj, hhalf, ?_⟩
  have hloc : ∀ P : Cube d, ∀ᵐ x ∂volume, P ∈ Ch → x ∈ P.set →
      modMax T0 Ξ g x ≤ ENNReal.ofReal lam + modMax T0 Ξ ((P.dilate 3).indicator f) x := by
    intro P
    by_cases hP : P ∈ Ch
    · obtain ⟨hPg, hPQ, hPd⟩ := hCh1 P hP
      obtain ⟨z, hzP, hzE⟩ : ∃ z ∈ P.set, z ∉ Et := by
        by_contra hcon
        push Not at hcon
        have h1 : Et ∩ P.set = P.set := inter_eq_right.mpr hcon
        rw [h1] at hPd
        have h0 := q05_cube_vol_pos P
        have ht := q05_cube_vol_ne_top P
        have : 2 * volume P.set ≤ 1 * volume P.set := by rwa [one_mul]
        have := (ENNReal.mul_le_mul_iff_left h0 ht).mp this
        norm_num at this
      have hz2 : grandOp T0 Ξ g z ≤ ENNReal.ofReal lam := by
        by_contra hcon
        exact hzE (subset_toMeasurable _ _ (Or.inr (not_le.mp hcon)))
      filter_upwards [q05s_local hrep hlin Ξ hf Q P hPQ z hzP] with x hx _ hxP
      exact (hx hxP).trans (add_le_add hz2 le_rfl)
    · exact Eventually.of_forall fun x h => absurd h hP
  filter_upwards [ae_all_iff.mpr hloc, hae] with x hx1 hx2 hxQ
  have hlamA : ENNReal.ofReal lam = ENNReal.ofReal α * AQ := by
    rw [hAa, ← ENNReal.ofReal_mul hαp.le]
  rw [← hlamA]
  by_cases hxU : x ∈ ⋃ P ∈ Ch, P.set
  · obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp hxU
    refine (hx1 P hP hxP).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ (ENNReal.le_tsum P)
    simp [hP, hxP]
  · have hxE : x ∉ Et := fun h => hxU (hx2 hxQ h)
    have : modMax T0 Ξ g x ≤ ENNReal.ofReal lam := by
      by_contra hcon
      exact hxE (subset_toMeasurable _ _ (Or.inl (not_le.mp hcon)))
    exact this.trans le_self_add

/-! ### Iteration of the stopping step -/

/-- Generations of stopping cubes. -/
def q05_gen {d : ℕ} (ch : Cube d → Set (Cube d)) (Q₀ : Cube d) : ℕ → Set (Cube d)
  | 0 => {Q₀}
  | n + 1 => ⋃ Q ∈ q05_gen ch Q₀ n, ch Q

section Gen
variable {d : ℕ} (ch : Cube d → Set (Cube d)) (Q₀ : Cube d)
  (hsub : ∀ Q, ∀ P ∈ ch Q, P.grid = Q.grid ∧ P.set ⊆ Q.set)
  (hdisj : ∀ Q, (ch Q).PairwiseDisjoint Cube.set)
  (hhalf : ∀ Q, 2 * volume (⋃ P ∈ ch Q, P.set) ≤ volume Q.set)
include hsub

lemma q05_gen_sub (n : ℕ) : ∀ Q ∈ q05_gen ch Q₀ n, Q.grid = Q₀.grid ∧ Q.set ⊆ Q₀.set := by
  induction n with
  | zero => intro Q hQ; rw [q05_gen, mem_singleton_iff] at hQ; subst hQ; exact ⟨rfl, subset_rfl⟩
  | succ n ih =>
    intro P hP
    simp only [q05_gen, mem_iUnion] at hP
    obtain ⟨Q, hQ, hPQ⟩ := hP
    obtain ⟨h1, h2⟩ := hsub Q P hPQ
    obtain ⟨h3, h4⟩ := ih Q hQ
    exact ⟨h1.trans h3, h2.trans h4⟩

include hdisj in
lemma q05_gen_disj (n : ℕ) : (q05_gen ch Q₀ n).PairwiseDisjoint Cube.set := by
  induction n with
  | zero => simp [q05_gen]
  | succ n ih =>
    intro P hP P' hP' hne
    simp only [q05_gen, mem_iUnion] at hP hP'
    obtain ⟨Q, hQ, hPQ⟩ := hP
    obtain ⟨Q', hQ', hPQ'⟩ := hP'
    by_cases hq : Q = Q'
    · subst hq; exact hdisj Q hPQ hPQ' hne
    · exact (ih hQ hQ' hq).mono (hsub Q P hPQ).2 (hsub Q' P' hPQ').2

lemma q05_gen_anc (n j : ℕ) : ∀ Q' ∈ q05_gen ch Q₀ (n + 1 + j),
    ∃ Q'' ∈ q05_gen ch Q₀ n, ∃ P ∈ ch Q'', Q'.set ⊆ P.set := by
  induction j with
  | zero =>
    intro Q' hQ'
    simp only [q05_gen, mem_iUnion] at hQ'
    obtain ⟨Q'', hQ'', hP⟩ := hQ'
    exact ⟨Q'', hQ'', Q', hP, subset_rfl⟩
  | succ j ih =>
    intro Q' hQ'
    rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by ring] at hQ'
    simp only [q05_gen, mem_iUnion] at hQ'
    obtain ⟨R, hR, hQ'R⟩ := hQ'
    obtain ⟨Q'', hQ'', P, hP, hRP⟩ := ih R hR
    exact ⟨Q'', hQ'', P, hP, (hsub R Q' hQ'R).2.trans hRP⟩

include hdisj hhalf in
lemma q05_gen_vol (n : ℕ) :
    volume (⋃ Q ∈ q05_gen ch Q₀ n, Q.set) ≤ (2⁻¹) ^ n * volume Q₀.set := by
  induction n with
  | zero => simp [q05_gen]
  | succ n ih =>
    have e : (⋃ P ∈ q05_gen ch Q₀ (n + 1), P.set) = ⋃ Q ∈ q05_gen ch Q₀ n, ⋃ P ∈ ch Q, P.set := by
      ext x; simp only [q05_gen, mem_iUnion]
      constructor
      · rintro ⟨P, ⟨Q, hQ, hP⟩, hx⟩; exact ⟨Q, hQ, P, hP, hx⟩
      · rintro ⟨Q, hQ, P, hP, hx⟩; exact ⟨P, ⟨Q, hQ, hP⟩, hx⟩
    rw [e]
    calc volume (⋃ Q ∈ q05_gen ch Q₀ n, ⋃ P ∈ ch Q, P.set)
        ≤ ∑' Q : q05_gen ch Q₀ n, volume (⋃ P ∈ ch (Q : Cube d), P.set) :=
          measure_biUnion_le volume (Set.to_countable _) _
      _ ≤ ∑' Q : q05_gen ch Q₀ n, 2⁻¹ * volume (Q : Cube d).set := by
          gcongr with Q
          have := hhalf Q
          calc volume (⋃ P ∈ ch (Q : Cube d), P.set)
              = 2⁻¹ * (2 * volume (⋃ P ∈ ch (Q : Cube d), P.set)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
            _ ≤ _ := by gcongr
      _ = 2⁻¹ * volume (⋃ Q ∈ q05_gen ch Q₀ n, Q.set) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion (Set.to_countable _)
            (q05_gen_disj ch Q₀ hsub hdisj n) (fun Q _ => q05_cube_meas Q)]
      _ ≤ 2⁻¹ * ((2⁻¹) ^ n * volume Q₀.set) := by gcongr
      _ = _ := by rw [pow_succ]; ring

include hdisj hhalf in
lemma q05_gen_unique (n m : ℕ) (Q : Cube d) (hn : Q ∈ q05_gen ch Q₀ n)
    (hm : Q ∈ q05_gen ch Q₀ m) : n = m := by
  by_contra hne
  wlog hlt : n < m generalizing n m
  · exact this m n hm hn (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨j, rfl⟩ : ∃ j, m = n + 1 + j := ⟨m - n - 1, by omega⟩
  obtain ⟨Q'', hQ'', P, hP, hQP⟩ := q05_gen_anc ch Q₀ hsub n j Q hm
  have hQQ : Q = Q'' := by
    by_contra h
    have hd := q05_gen_disj ch Q₀ hsub hdisj n hn hQ'' h
    obtain ⟨x, hx⟩ := q05_cube_nonempty Q
    exact Set.disjoint_left.mp hd hx ((hQP.trans (hsub Q'' P hP).2) hx)
  subst hQQ
  have h1 : volume Q.set ≤ volume (⋃ P ∈ ch Q, P.set) :=
    measure_mono (hQP.trans (subset_biUnion_of_mem (u := Cube.set) hP))
  have h2 := hhalf Q
  have h3 : 2 * volume Q.set ≤ volume Q.set := (by gcongr : 2 * volume Q.set ≤ 2 * volume (⋃ P ∈ ch Q, P.set)).trans h2
  have h0 := q05_cube_vol_pos Q
  have ht := q05_cube_vol_ne_top Q
  rw [two_mul] at h3
  have : volume Q.set + volume Q.set ≤ 0 + volume Q.set := by rwa [zero_add]
  have := (ENNReal.add_le_add_iff_right ht).mp this
  exact h0 (le_antisymm this bot_le)

end Gen

/-- Sparse domination of `T(f 1_{3Q₀})` on a grid cube `Q₀`, by a family of grid
subcubes of `Q₀` with disjoint sets `E_Q ⊆ Q`, `|E_Q| ≥ |Q|/2`. -/
theorem modulated_sparse_domination (d : ℕ) (r A B : ℝ) (hr : 1 < r) :
    ∃ C > 0, ∀ (K : X d → ℂ) (T0 : (X d → ℂ) → X d → ℂ) (Ξ : Finset (X d))
      (f : X d → ℂ) (Q₀ : Cube d),
      CZKernel K A → OffSupportRep T0 K → LinearOnTest T0 →
      (∀ Ξ' : Finset (X d), WeakTypeTest r B (modMax T0 Ξ')) → TestFn f →
      ∃ (S : Set (Cube d)) (E : Cube d → Set (X d)),
        (∀ Q ∈ S, Q.grid = Q₀.grid ∧ Q.set ⊆ Q₀.set ∧ MeasurableSet (E Q) ∧
          E Q ⊆ Q.set ∧ volume Q.set ≤ 2 * volume (E Q)) ∧
        S.PairwiseDisjoint E ∧
        ∀ᵐ x ∂volume, x ∈ Q₀.set →
          modMax T0 Ξ ((Q₀.dilate 3).indicator f) x ≤
            ENNReal.ofReal C * ∑' Q : Cube d, if Q ∈ S ∧ x ∈ Q.set then tripleAvgPow r f Q else 0 := by
  obtain ⟨C, hC, hstep⟩ := q05_step d r A B hr
  refine ⟨C, hC, ?_⟩
  intro K T0 Ξ f Q₀ hK hrep hlin hWT hf
  have hst := fun Q => hstep K T0 Ξ f hK hrep hlin hWT hf Q
  choose ch hsub hdisj hhalf hae using hst
  set G := q05_gen ch Q₀ with hG
  set S := ⋃ n, G n with hS
  set E : Cube d → Set (X d) := fun Q => Q.set \ ⋃ P ∈ ch Q, P.set with hE
  refine ⟨S, E, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨n, hn⟩ := mem_iUnion.mp hQ
    obtain ⟨h1, h2⟩ := q05_gen_sub ch Q₀ hsub n Q hn
    refine ⟨h1, h2, (q05_cube_meas Q).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun P _ => q05_cube_meas P), sdiff_subset, ?_⟩
    have hv : volume Q.set ≤ volume (E Q) + volume (⋃ P ∈ ch Q, P.set) := by
      calc volume Q.set ≤ volume (E Q ∪ ⋃ P ∈ ch Q, P.set) := by
            refine measure_mono fun x hx => ?_
            by_cases h : x ∈ ⋃ P ∈ ch Q, P.set
            · exact Or.inr h
            · exact Or.inl ⟨hx, h⟩
        _ ≤ _ := measure_union_le _ _
    have h2' := hhalf Q
    have ht := q05_cube_vol_ne_top Q
    have : volume Q.set + volume Q.set ≤ 2 * volume (E Q) + volume Q.set := by
      calc volume Q.set + volume Q.set = 2 * volume Q.set := (two_mul _).symm
        _ ≤ 2 * (volume (E Q) + volume (⋃ P ∈ ch Q, P.set)) := by gcongr
        _ = 2 * volume (E Q) + 2 * volume (⋃ P ∈ ch Q, P.set) := mul_add _ _ _
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_right ht).mp this
  · intro Q hQ Q' hQ' hne
    obtain ⟨n, hn⟩ := mem_iUnion.mp hQ
    obtain ⟨m, hm⟩ := mem_iUnion.mp hQ'
    have key : ∀ (n m : ℕ) (Q Q' : Cube d), Q ∈ G n → Q' ∈ G m → Q ≠ Q' → n < m →
        Disjoint (E Q) (E Q') := by
      intro n m Q Q' hn hm hne hlt
      obtain ⟨j, rfl⟩ : ∃ j, m = n + 1 + j := ⟨m - n - 1, by omega⟩
      obtain ⟨Q'', hQ'', P, hP, hQP⟩ := q05_gen_anc ch Q₀ hsub n j Q' hm
      by_cases hq : Q = Q''
      · subst hq
        refine Set.disjoint_left.mpr fun x hx hx' => hx.2 ?_
        exact mem_biUnion hP (hQP hx'.1)
      · have hd := q05_gen_disj ch Q₀ hsub hdisj n hn hQ'' hq
        exact hd.mono sdiff_subset (sdiff_subset.trans (hQP.trans (hsub Q'' P hP).2))
    rcases lt_trichotomy n m with h | rfl | h
    · exact key n m Q Q' hn hm hne h
    · exact (q05_gen_disj ch Q₀ hsub hdisj n hn hm hne).mono sdiff_subset sdiff_subset
    · exact (key m n Q' Q hm hn (Ne.symm hne) h).symm
  · set T : Cube d → X d → ℝ≥0∞ := fun Q x => modMax T0 Ξ ((Q.dilate 3).indicator f) x with hT
    have hZ : volume (⋂ n, ⋃ Q ∈ G n, Q.set) = 0 := by
      have hle : ∀ n, volume (⋂ n, ⋃ Q ∈ G n, Q.set) ≤ 2⁻¹ ^ n * volume Q₀.set := fun n =>
        (measure_mono (iInter_subset _ n)).trans (q05_gen_vol ch Q₀ hsub hdisj hhalf n)
      have ht : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n * volume Q₀.set) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num))
          (Or.inr (q05_cube_vol_ne_top Q₀))
        simpa using this
      exact le_antisymm (ge_of_tendsto' ht hle) bot_le
    filter_upwards [ae_all_iff.mpr hae, measure_eq_zero_iff_ae_notMem.mp hZ] with x hx hxZ hxQ₀
    obtain ⟨N, hN⟩ : ∃ N, x ∉ ⋃ Q ∈ G N, Q.set := by
      by_contra h; push Not at h; exact hxZ (mem_iInter.mpr h)
    have hsingle : ∀ n (Q : Cube d) (g : Cube d → ℝ≥0∞), Q ∈ G n → x ∈ Q.set →
        (∑' Q', if Q' ∈ G n ∧ x ∈ Q'.set then g Q' else 0) = g Q := by
      intro n Q g hQ hxQ
      rw [tsum_eq_single Q]
      · simp [hQ, hxQ]
      · intro Q' hne
        rw [ite_eq_right]
        rintro ⟨hQ', hxQ'⟩
        exact Set.disjoint_left.mp (q05_gen_disj ch Q₀ hsub hdisj n hQ' hQ hne) hxQ' hxQ
    have hzero : ∀ n (g : Cube d → ℝ≥0∞), (¬ ∃ Q ∈ G n, x ∈ Q.set) →
        (∑' Q', if Q' ∈ G n ∧ x ∈ Q'.set then g Q' else 0) = 0 := by
      intro n g h
      refine ENNReal.tsum_eq_zero.mpr fun Q' => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h ⟨Q', h1, h2⟩
    set R : ℕ → ℝ≥0∞ := fun n => ∑' Q, if Q ∈ G n ∧ x ∈ Q.set then T Q x else 0 with hR
    set α : ℕ → ℝ≥0∞ := fun n => ∑' Q, if Q ∈ G n ∧ x ∈ Q.set then tripleAvgPow r f Q else 0
      with hα
    have hstepR : ∀ n, R n ≤ ENNReal.ofReal C * α n + R (n + 1) := by
      intro n
      by_cases hex : ∃ Q ∈ G n, x ∈ Q.set
      · obtain ⟨Q, hQ, hxQ⟩ := hex
        rw [hR, hα]
        simp only
        rw [hsingle n Q (fun Q => T Q x) hQ hxQ, hsingle n Q (fun Q => tripleAvgPow r f Q) hQ hxQ]
        refine (hx Q hxQ).trans (add_le_add le_rfl ?_)
        refine ENNReal.tsum_le_tsum fun P => ?_
        by_cases hP : P ∈ ch Q ∧ x ∈ P.set
        · have hPG : P ∈ G (n + 1) := by
            show P ∈ q05_gen ch Q₀ (n + 1)
            simp only [q05_gen, mem_iUnion]
            exact ⟨Q, hQ, hP.1⟩
          rw [ite_eq_left hP, ite_eq_left ⟨hPG, hP.2⟩]
        · rw [ite_eq_right hP]; exact bot_le
      · rw [show R n = 0 from hzero n _ hex]; exact bot_le
    have hind : ∀ n, T Q₀ x ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal C * α j + R n := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        rw [hR]; simp only
        rw [hsingle 0 Q₀ (fun Q => T Q x) (by simp [hG, q05_gen]) hxQ₀]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        calc T Q₀ x ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal C * α j + R n := ih
          _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal C * α j +
                (ENNReal.ofReal C * α n + R (n + 1)) := by gcongr; exact hstepR n
          _ = _ := by ring
    have hRN : R N = 0 := hzero N _ (fun ⟨Q, hQ, hxQ⟩ => hN (mem_iUnion₂.mpr ⟨Q, hQ, hxQ⟩))
    have h1 := hind N
    rw [hRN, add_zero, ← Finset.mul_sum] at h1
    refine h1.trans ?_
    gcongr
    rw [hα]
    simp only
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine ENNReal.tsum_le_tsum fun Q => ?_
    by_cases hex : ∃ j ∈ Finset.range N, Q ∈ G j ∧ x ∈ Q.set
    · obtain ⟨j, hj, hQj, hxQ⟩ := hex
      rw [Finset.sum_eq_single j, ite_eq_left ⟨hQj, hxQ⟩, ite_eq_left ⟨mem_iUnion.mpr ⟨j, hQj⟩, hxQ⟩]
      · intro i _ hij
        rw [ite_eq_right]
        rintro ⟨hQi, _⟩
        exact hij (q05_gen_unique ch Q₀ hsub hdisj hhalf i j Q hQi hQj)
      · intro hj'; exact absurd hj hj'
    · rw [Finset.sum_eq_zero]
      · exact bot_le
      · intro i hi
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hex ⟨i, hi, h1, h2⟩

lemma q06_avgQ_le {d : ℕ} (F : X d → ℝ) (Q : Cube d) (x : X d) (hx : x ∈ Q.set) :
    (∫⁻ y in Q.set, ENNReal.ofReal |F y|) / volume Q.set ≤ cubeMaximal F x := by
  have hpos : 0 < Q.side / 2 := by have := pow2_pos Q.k; unfold Cube.side; positivity
  refine le_trans ?_ (q04_le_cubeMaximal F Q.center (Q.side / 2) hpos x (q05s_set_sub Q hx))
  rw [q05_cube_volume, show 2 * (Q.side / 2) = Q.side by ring]
  exact ENNReal.div_le_div_right (lintegral_mono_set (q05s_set_sub Q)) _

lemma q06_dil_le {d : ℕ} (F : X d → ℝ) (Q : Cube d) (x : X d) (hx : x ∈ Q.set) :
    (∫⁻ y in Q.dilate 3, ENNReal.ofReal |F y|) / volume (Q.dilate 3) ≤ cubeMaximal F x := by
  have h2 : 0 < Q.side := by have := pow2_pos Q.k; unfold Cube.side; positivity
  have hpos : 0 < 3 * (Q.side / 2) := by positivity
  have hx' : x ∈ cubeSet Q.center (3 * (Q.side / 2)) := fun i => by
    have := q05s_set_sub Q hx i
    linarith
  refine le_trans ?_ (q04_le_cubeMaximal F Q.center _ hpos x hx')
  rw [q05s_dilate_volume, show 2 * (3 * (Q.side / 2)) = 3 * Q.side by ring]
  exact ENNReal.div_le_div_right (lintegral_mono_set (q05s_dilate_sub Q)) _

lemma q06_tri_le {d : ℕ} (r : ℝ) (hr : 0 < r) (f : X d → ℂ) (Q : Cube d) (x : X d)
    (hx : x ∈ Q.set) :
    tripleAvgPow r f Q ≤ cubeMaximal (fun y ↦ ‖f y‖ ^ r) x ^ (1 / r) := by
  unfold tripleAvgPow
  refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) (q06_dil_le _ Q x hx)) (by positivity)
  congr 1
  refine lintegral_congr fun y => ?_
  rw [abs_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]

lemma q06_pow (a b c : ℝ≥0∞) (q : ℝ) (hq : 0 < q) (h : a ^ (1 / q) ≤ c * b ^ (1 / q)) :
    a ≤ c ^ q * b := by
  have := ENNReal.rpow_le_rpow h hq.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one] at this

lemma q06_core {d : ℕ} (S : Set (Cube d)) (E : Cube d → Set (X d))
    (hS : ∀ Q ∈ S, MeasurableSet (E Q) ∧ E Q ⊆ Q.set ∧ volume Q.set ≤ 2 * volume (E Q))
    (hdisj : S.PairwiseDisjoint E)
    (a : Cube d → ℝ≥0∞) (M1 : X d → ℝ≥0∞) (hM1m : Measurable M1)
    (ha : ∀ Q ∈ S, ∀ x ∈ Q.set, a Q ≤ M1 x)
    (v : X d → ℝ) (hv : Measurable v) (hvpos : ∀ x, 0 < v x) (k₁ k₂ : ℝ≥0∞)
    (hM1 : ∫⁻ x, M1 x ^ (2:ℝ) * ENNReal.ofReal (v x) ≤ k₁)
    (hM2 : ∀ G : X d → ℝ, Measurable G →
      ∫⁻ x, cubeMaximal G x ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹) ≤
        k₂ * ∫⁻ x, ENNReal.ofReal |G x| ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹))
    (Φ : X d → ℝ≥0∞) (hΦm : Measurable Φ) (hΦt : ∀ x, Φ x ≠ ⊤)
    (hΦ : ∀ x, Φ x ≤ ∑' Q : Cube d, if Q ∈ S ∧ x ∈ Q.set then a Q else 0)
    (hfin : ∫⁻ x, Φ x ^ (2:ℝ) * ENNReal.ofReal (v x) ≠ ⊤) :
    ∫⁻ x, Φ x ^ (2:ℝ) * ENNReal.ofReal (v x) ≤ 4 * k₁ * k₂ := by
  set I := ∫⁻ x, Φ x ^ (2:ℝ) * ENNReal.ofReal (v x) with hI
  set G : X d → ℝ := fun x => (Φ x).toReal * v x with hG
  have hGm : Measurable G := hΦm.ennreal_toReal.mul hv
  set g : X d → ℝ≥0∞ := fun x => Φ x * ENNReal.ofReal (v x) with hg
  have hgm : Measurable g := hΦm.mul (ENNReal.measurable_ofReal.comp hv)
  have hgG : ∀ x, ENNReal.ofReal |G x| = g x := by
    intro x
    simp only [hG, hg]
    rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hvpos x).le),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hΦt x)]
  set h : X d → ℝ≥0∞ := fun x => M1 x * cubeMaximal G x with hh
  have hMGm : Measurable (cubeMaximal G) := (m02_cube_bounds d).1 G hGm
  -- step 1
  have s1 : I ≤ ∫⁻ x, (∑' Q : Cube d, if Q ∈ S ∧ x ∈ Q.set then a Q else 0) * g x := by
    refine lintegral_mono fun x => ?_
    simp only [hg]
    rw [ENNReal.rpow_two, sq, mul_assoc]
    gcongr
    exact hΦ x
  -- step 2
  have s2 : ∫⁻ x, (∑' Q : Cube d, if Q ∈ S ∧ x ∈ Q.set then a Q else 0) * g x =
      ∑' Q : Cube d, ∫⁻ x, (if Q ∈ S ∧ x ∈ Q.set then a Q else 0) * g x := by
    simp_rw [← ENNReal.tsum_mul_right]
    refine lintegral_tsum fun Q => ?_
    refine (Measurable.mul ?_ hgm).aemeasurable
    by_cases hQ : Q ∈ S
    · simp only [hQ, true_and]
      exact Measurable.ite (q05_cube_meas Q) measurable_const measurable_const
    · simp only [hQ, false_and, ite_false]; exact measurable_const
  -- step 3
  have s3 : ∀ Q : Cube d, ∫⁻ x, (if Q ∈ S ∧ x ∈ Q.set then a Q else 0) * g x ≤
      2 * ∫⁻ x in (if Q ∈ S then E Q else ∅), h x := by
    intro Q
    by_cases hQ : Q ∈ S
    · obtain ⟨hEm, hEQ, hvol⟩ := hS Q hQ
      simp only [hQ, true_and, ite_true]
      have e1 : (fun x => (if x ∈ Q.set then a Q else 0) * g x) =
          Q.set.indicator (fun x => a Q * g x) := by
        funext x; by_cases hx : x ∈ Q.set <;> simp [hx]
      rw [e1, lintegral_indicator (q05_cube_meas Q), lintegral_const_mul _ hgm]
      set avg := (∫⁻ x in Q.set, g x) / volume Q.set with havg
      have e2 : ∫⁻ x in Q.set, g x = avg * volume Q.set :=
        (ENNReal.div_mul_cancel (q05_cube_vol_pos Q) (q05_cube_vol_ne_top Q)).symm
      calc a Q * ∫⁻ x in Q.set, g x = a Q * avg * volume Q.set := by rw [e2, mul_assoc]
        _ ≤ a Q * avg * (2 * volume (E Q)) := by gcongr
        _ = 2 * ∫⁻ x in E Q, a Q * avg := by rw [setLIntegral_const]; ring
        _ ≤ 2 * ∫⁻ x in E Q, h x := by
          gcongr 2 * ?_
          refine setLIntegral_mono' hEm fun x hx => ?_
          have hxQ := hEQ hx
          refine mul_le_mul' (ha Q hQ x hxQ) ?_
          have := q06_avgQ_le G Q x hxQ
          simp only [hgG] at this
          exact this
    · simp [hQ]
  -- step 4
  have hE'm : ∀ Q, MeasurableSet (if Q ∈ S then E Q else ∅) := fun Q => by
    by_cases hQ : Q ∈ S
    · simp only [hQ, ite_true]; exact (hS Q hQ).1
    · simp only [hQ, ite_false]; exact MeasurableSet.empty
  have hE'd : Pairwise (Function.onFun Disjoint fun Q => if Q ∈ S then E Q else ∅) := by
    intro Q Q' hne
    by_cases hQ : Q ∈ S <;> by_cases hQ' : Q' ∈ S
    · simp [Function.onFun, hQ, hQ', hdisj hQ hQ' hne]
    all_goals simp [Function.onFun, hQ, hQ']
  have s4 : ∑' Q : Cube d, 2 * ∫⁻ x in (if Q ∈ S then E Q else ∅), h x ≤ 2 * ∫⁻ x, h x := by
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hE'm hE'd]
    gcongr
    exact Measure.restrict_le_self
  -- step 5 (Cauchy-Schwarz)
  have s5 : ∫⁻ x, h x ≤ (∫⁻ x, M1 x ^ (2:ℝ) * ENNReal.ofReal (v x)) ^ (1/2:ℝ) *
      (∫⁻ x, cubeMaximal G x ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹)) ^ (1/2:ℝ) := by
    set U : X d → ℝ≥0∞ := fun x => M1 x * ENNReal.ofReal (Real.sqrt (v x)) with hU
    set V : X d → ℝ≥0∞ := fun x => cubeMaximal G x * ENNReal.ofReal (Real.sqrt (v x))⁻¹ with hV
    have hUm : Measurable U := hM1m.mul (ENNReal.measurable_ofReal.comp hv.sqrt)
    have hVm : Measurable V := hMGm.mul (ENNReal.measurable_ofReal.comp hv.sqrt.inv)
    have hUV : ∀ x, h x = (U * V) x := by
      intro x
      simp only [Pi.mul_apply, hh, hU, hV]
      have : ENNReal.ofReal (Real.sqrt (v x)) * ENNReal.ofReal (Real.sqrt (v x))⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          mul_inv_cancel₀ (Real.sqrt_pos.2 (hvpos x)).ne', ENNReal.ofReal_one]
      calc M1 x * cubeMaximal G x = M1 x * cubeMaximal G x * 1 := (mul_one _).symm
        _ = _ := by rw [← this]; ring
    have hU2 : ∀ x, U x ^ (2:ℝ) = M1 x ^ (2:ℝ) * ENNReal.ofReal (v x) := by
      intro x
      simp only [hU]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two (ENNReal.ofReal _),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hvpos x).le]
    have hV2 : ∀ x, V x ^ (2:ℝ) = cubeMaximal G x ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹) := by
      intro x
      simp only [hV]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two (ENNReal.ofReal _),
        ← ENNReal.ofReal_pow (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (hvpos x).le]
    rw [lintegral_congr hUV, ← lintegral_congr hU2, ← lintegral_congr hV2]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hUm.aemeasurable hVm.aemeasurable
  -- step 6
  have s6 : ∫⁻ x, ENNReal.ofReal |G x| ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹) = I := by
    refine lintegral_congr fun x => ?_
    rw [hgG]
    simp only [hg]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]
    congr 1
    rw [ENNReal.rpow_two, sq, mul_assoc, ← ENNReal.ofReal_mul (hvpos x).le,
      mul_inv_cancel₀ (hvpos x).ne', ENNReal.ofReal_one, mul_one]
  have hB : ∫⁻ x, cubeMaximal G x ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹) ≤ k₂ * I := by
    have := hM2 G hGm; rwa [s6] at this
  have key : I ≤ 2 * (k₁ ^ (1/2:ℝ) * (k₂ * I) ^ (1/2:ℝ)) := by
    calc I ≤ _ := s1
      _ = _ := s2
      _ ≤ ∑' Q : Cube d, 2 * ∫⁻ x in (if Q ∈ S then E Q else ∅), h x := ENNReal.tsum_le_tsum s3
      _ ≤ 2 * ∫⁻ x, h x := s4
      _ ≤ _ := by
        gcongr 2 * ?_
        refine s5.trans ?_
        gcongr
  have sq' : I * I ≤ (4 * k₁ * k₂) * I := by
    calc I * I ≤ (2 * (k₁ ^ (1/2:ℝ) * (k₂ * I) ^ (1/2:ℝ))) *
          (2 * (k₁ ^ (1/2:ℝ) * (k₂ * I) ^ (1/2:ℝ))) := mul_le_mul' key key
      _ = 4 * (k₁ ^ (1/2:ℝ) * k₁ ^ (1/2:ℝ)) * ((k₂ * I) ^ (1/2:ℝ) * (k₂ * I) ^ (1/2:ℝ)) := by
        ring
      _ = (4 * k₁ * k₂) * I := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
        ring
  by_cases hI0 : I = 0
  · rw [hI0]; exact zero_le
  · exact (ENNReal.mul_le_mul_iff_left hI0 hfin).1 sq'

lemma q06_trunc {d : ℕ} (P : Set (X d)) (hP : MeasurableSet P) (Fs : X d → ℝ≥0∞)
    (hFs : Measurable Fs) (v : X d → ℝ) (hv : Measurable v) (K : ℝ≥0∞)
    (hK : ∀ N : ℕ, ∫⁻ x, (P.indicator (fun y => Fs y ⊓ (N : ℝ≥0∞)) x) ^ (2:ℝ) *
      ENNReal.ofReal (v x) ≤ K) :
    ∫⁻ x in P, Fs x ^ (2:ℝ) * ENNReal.ofReal (v x) ≤ K := by
  rw [← lintegral_indicator hP]
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun N => ?_) ?_ ?_) hK
  · exact ((((hFs.inf measurable_const).indicator hP).pow_const _).mul
      (ENNReal.measurable_ofReal.comp hv)).aemeasurable
  · refine Eventually.of_forall fun x m n hmn => ?_
    by_cases hx : x ∈ P
    · simp only [indicator_of_mem hx]
      have : Fs x ⊓ (m : ℝ≥0∞) ≤ Fs x ⊓ (n : ℝ≥0∞) := inf_le_inf_left _ (by exact_mod_cast hmn)
      gcongr
    · simp [indicator_of_notMem hx]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ P
    · simp only [indicator_of_mem hx]
      have hm : Monotone (fun N : ℕ => Fs x ⊓ (N : ℝ≥0∞)) := fun m n hmn =>
        inf_le_inf_left _ (by exact_mod_cast hmn)
      have h1 : Tendsto (fun N : ℕ => Fs x ⊓ (N : ℝ≥0∞)) atTop (𝓝 (Fs x)) := by
        have := tendsto_atTop_iSup hm
        rwa [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq] at this
      have h2 := ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp h1
      exact ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    · simp [indicator_of_notMem hx]

lemma q06_cube {d : ℕ} (Q₀ : Cube d) (S : Set (Cube d)) (E : Cube d → Set (X d))
    (hS : ∀ Q ∈ S, MeasurableSet (E Q) ∧ E Q ⊆ Q.set ∧ volume Q.set ≤ 2 * volume (E Q))
    (hdisj : S.PairwiseDisjoint E)
    (a : Cube d → ℝ≥0∞) (M1 : X d → ℝ≥0∞) (hM1m : Measurable M1)
    (ha : ∀ Q ∈ S, ∀ x ∈ Q.set, a Q ≤ M1 x)
    (v : X d → ℝ) (hv : Measurable v) (hvpos : ∀ x, 0 < v x)
    (hvQ : ∫⁻ x in Q₀.set, ENNReal.ofReal (v x) ≠ ⊤) (k₁ k₂ : ℝ≥0∞)
    (hM1 : ∫⁻ x, M1 x ^ (2:ℝ) * ENNReal.ofReal (v x) ≤ k₁)
    (hM2 : ∀ G : X d → ℝ, Measurable G →
      ∫⁻ x, cubeMaximal G x ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹) ≤
        k₂ * ∫⁻ x, ENNReal.ofReal |G x| ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹))
    (c : ℝ≥0∞) (H : X d → ℝ≥0∞)
    (hH : ∀ᵐ x ∂volume, x ∈ Q₀.set →
      H x ≤ c * ∑' Q : Cube d, if Q ∈ S ∧ x ∈ Q.set then a Q else 0) :
    ∫⁻ x in Q₀.set, H x ^ (2:ℝ) * ENNReal.ofReal (v x) ≤ c ^ (2:ℝ) * (4 * k₁ * k₂) := by
  set Fs : X d → ℝ≥0∞ := fun x => ∑' Q : Cube d, if Q ∈ S ∧ x ∈ Q.set then a Q else 0
    with hFs
  have hFsm : Measurable Fs := by
    refine Measurable.tsum fun Q => ?_
    by_cases hQ : Q ∈ S
    · simp only [hQ, true_and]
      exact Measurable.ite (q05_cube_meas Q) measurable_const measurable_const
    · simp only [hQ, false_and, ite_false]; exact measurable_const
  have hQm := q05_cube_meas Q₀
  calc ∫⁻ x in Q₀.set, H x ^ (2:ℝ) * ENNReal.ofReal (v x)
      ≤ ∫⁻ x in Q₀.set, c ^ (2:ℝ) * (Fs x ^ (2:ℝ) * ENNReal.ofReal (v x)) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hQm).2 (hH.mono fun x hx hxQ => ?_))
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        gcongr
        exact hx hxQ
    _ = c ^ (2:ℝ) * ∫⁻ x in Q₀.set, Fs x ^ (2:ℝ) * ENNReal.ofReal (v x) :=
        lintegral_const_mul _ ((hFsm.pow_const _).mul (ENNReal.measurable_ofReal.comp hv))
    _ ≤ c ^ (2:ℝ) * (4 * k₁ * k₂) := by
        gcongr c ^ (2:ℝ) * ?_
        refine q06_trunc Q₀.set hQm Fs hFsm v hv _ fun N => ?_
        set Φ : X d → ℝ≥0∞ := Q₀.set.indicator (fun y => Fs y ⊓ (N : ℝ≥0∞)) with hΦ
        have hΦm : Measurable Φ := (hFsm.inf measurable_const).indicator hQm
        have hΦt : ∀ x, Φ x ≠ ⊤ := by
          intro x
          by_cases hx : x ∈ Q₀.set
          · simp only [hΦ, indicator_of_mem hx]
            exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) inf_le_right
          · simp [hΦ, indicator_of_notMem hx]
        have hΦle : ∀ x, Φ x ≤ Fs x := by
          intro x
          by_cases hx : x ∈ Q₀.set
          · simp only [hΦ, indicator_of_mem hx]; exact inf_le_left
          · simp [hΦ, indicator_of_notMem hx]
        have hfin : ∫⁻ x, Φ x ^ (2:ℝ) * ENNReal.ofReal (v x) ≠ ⊤ := by
          have : ∫⁻ x, Φ x ^ (2:ℝ) * ENNReal.ofReal (v x) ≤
              ∫⁻ x in Q₀.set, (N : ℝ≥0∞) ^ (2:ℝ) * ENNReal.ofReal (v x) := by
            rw [← lintegral_indicator hQm]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Q₀.set
            · simp only [hΦ, indicator_of_mem hx]
              have : Fs x ⊓ (N : ℝ≥0∞) ≤ N := inf_le_right
              gcongr
            · simp [hΦ, indicator_of_notMem hx]
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top N))] at this
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top N)) hvQ) this
        exact q06_core S E hS hdisj a M1 hM1m ha v hv hvpos k₁ k₂ hM1 hM2 Φ hΦm hΦt hΦle hfin

/-- For `1 < r < 2`, `w ∈ A_{2/r}` and `w⁻¹ ∈ A_2`, the operator is bounded on
`L^2(w)`; the constant depends only on the characteristics `K₁, K₂` and `d, r, A, B`. -/
theorem sparse_weighted_square_bound (d : ℕ) (r A B K₁ K₂ : ℝ) (hr : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ (K : X d → ℂ) (T0 : (X d → ℂ) → X d → ℂ) (Ξ : Finset (X d))
      (w : X d → ℝ) (f : X d → ℂ),
      CZKernel K A → OffSupportRep T0 K → LinearOnTest T0 →
      (∀ Ξ' : Finset (X d), WeakTypeTest r B (modMax T0 Ξ')) →
      AqWeight d (2 / r) w K₁ → AqWeight d 2 (fun x ↦ (w x)⁻¹) K₂ → TestFn f →
      weightedNorm w 2 (modMax T0 Ξ f) ≤
        ENNReal.ofReal C * weightedNorm w 2 (fun x ↦ ENNReal.ofReal ‖f x‖) := by
  have hr0 : 0 < r := by linarith
  have hq1 : 1 < 2 / r := by rw [lt_div_iff₀ hr0]; linarith
  obtain ⟨C1, hC1, hQ1⟩ := weighted_maximal_via_measure_maximals d (2 / r) hq1
  obtain ⟨C2, hC2, hQ2⟩ := weighted_maximal_via_measure_maximals d 2 (by norm_num)
  obtain ⟨C5, hC5, hQ5⟩ := modulated_sparse_domination d r A B hr
  obtain ⟨c1, hc1d⟩ : ∃ c1 : ℝ, c1 = C1 * K₁ ^ (1 / (2 / r - 1)) := ⟨_, rfl⟩
  obtain ⟨c2, hc2d⟩ : ∃ c2 : ℝ, c2 = C2 * K₂ ^ (1 / ((2:ℝ) - 1)) := ⟨_, rfl⟩
  obtain ⟨C0, hC0d⟩ : ∃ C0 : ℝ, C0 = 2 ^ d * C5 ^ 2 * 4 * c1 ^ (2 / r) * c2 ^ 2 := ⟨_, rfl⟩
  refine ⟨Real.sqrt C0 + 1, by positivity, ?_⟩
  intro K T0 Ξ w f hK hrep hlin hWT hA1 hA2 hf
  have hK1 := q01_K_nonneg _ _ _ hA1
  have hK2 := q01_K_nonneg _ _ _ hA2
  have hc1 : 0 ≤ c1 := by rw [hc1d]; exact mul_nonneg hC1.le (Real.rpow_nonneg hK1 _)
  have hc2 : 0 ≤ c2 := by rw [hc2d]; exact mul_nonneg hC2.le (Real.rpow_nonneg hK2 _)
  have hc1q : 0 ≤ c1 ^ (2 / r) := Real.rpow_nonneg hc1 _
  have hC0 : 0 ≤ C0 := by rw [hC0d]; positivity
  -- a measurable, everywhere positive version of the weight
  have hwae := hA1.2.1.aestronglyMeasurable
  set w' := hwae.mk w with hw'd
  have hw'm : Measurable w' := hwae.stronglyMeasurable_mk.measurable
  have hww' : w =ᵐ[volume] w' := hwae.ae_eq_mk
  set v : X d → ℝ := fun x => if 0 < w' x then w' x else 1 with hvd
  have hvm : Measurable v :=
    Measurable.ite (measurableSet_lt measurable_const hw'm) hw'm measurable_const
  have hvpos : ∀ x, 0 < v x := fun x => by
    simp only [hvd]; split_ifs with h
    · exact h
    · exact one_pos
  have hwv : w =ᵐ[volume] v := by
    filter_upwards [hA1.1, hww'] with x h1 h2
    simp only [hvd]; rw [← h2, ite_eq_left h1]
  have hvloc : LocallyIntegrable v volume := hA1.2.1.congr hwv
  have eW : ∀ Φ : X d → ℝ≥0∞,
      ∫⁻ x, Φ x * ENNReal.ofReal (w x) = ∫⁻ x, Φ x * ENNReal.ofReal (v x) :=
    fun Φ => lintegral_congr_ae (hwv.mono fun x hx => by simp only [hx])
  have eWi : ∀ Φ : X d → ℝ≥0∞,
      ∫⁻ x, Φ x * ENNReal.ofReal ((w x)⁻¹) = ∫⁻ x, Φ x * ENNReal.ofReal ((v x)⁻¹) :=
    fun Φ => lintegral_congr_ae (hwv.mono fun x hx => by simp only [hx])
  -- the `r`-maximal function and the two weighted maximal bounds
  set F : X d → ℝ := fun y => ‖f y‖ ^ r with hFd
  have hFm : Measurable F := hf.1.norm.pow_const r
  set M1 : X d → ℝ≥0∞ := fun x => cubeMaximal F x ^ (1 / r) with hM1d
  have hM1m : Measurable M1 := ((m02_cube_bounds d).1 F hFm).pow_const _
  set Nf := ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (v x) with hNf
  have hM1 : ∫⁻ x, M1 x ^ (2:ℝ) * ENNReal.ofReal (v x) ≤ ENNReal.ofReal c1 ^ (2 / r) * Nf := by
    have h := hQ1 w K₁ F hA1 hFm
    rw [← hc1d] at h
    simp only [weightedNorm] at h
    have h' := q06_pow _ _ _ (2 / r) (by positivity) h
    have eL : ∫⁻ x, M1 x ^ (2:ℝ) * ENNReal.ofReal (v x) =
        ∫⁻ x, cubeMaximal F x ^ (2 / r) * ENNReal.ofReal (w x) := by
      rw [eW (fun x => cubeMaximal F x ^ (2 / r))]
      refine lintegral_congr fun x => ?_
      simp only [hM1d]
      rw [← ENNReal.rpow_mul]
      congr 2; field_simp
    have eR : ∫⁻ x, ENNReal.ofReal |F x| ^ (2 / r) * ENNReal.ofReal (w x) = Nf := by
      rw [eW (fun x => ENNReal.ofReal |F x| ^ (2 / r)), hNf]
      refine lintegral_congr fun x => ?_
      simp only [hFd]
      rw [abs_of_nonneg (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le,
        ← ENNReal.rpow_mul]
      congr 2; field_simp
    rw [eL, ← eR]; exact h'
  have hM2 : ∀ G : X d → ℝ, Measurable G →
      ∫⁻ x, cubeMaximal G x ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹) ≤
        ENNReal.ofReal c2 ^ (2:ℝ) *
          ∫⁻ x, ENNReal.ofReal |G x| ^ (2:ℝ) * ENNReal.ofReal ((v x)⁻¹) := by
    intro G hG
    have h := hQ2 (fun x => (w x)⁻¹) K₂ G hA2 hG
    rw [← hc2d] at h
    simp only [weightedNorm] at h
    have h' := q06_pow _ _ _ 2 (by norm_num) h
    rw [← eWi (fun x => cubeMaximal G x ^ (2:ℝ)),
      ← eWi (fun x => ENNReal.ofReal |G x| ^ (2:ℝ))]
    exact h'
  -- the bound on one large grid cube
  obtain ⟨ρ, hρ⟩ := isBounded_iff_forall_norm_le.1 hf.2.1.isCompact.isBounded
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ρ (by norm_num : (1:ℝ) < 2)
  have hcoord : ∀ (y : X d) (i : Fin d), |y i| ≤ ‖y‖ := fun y i => by
    have := PiLp.norm_apply_le y i; rwa [Real.norm_eq_abs] at this
  set K' : ℝ≥0∞ := ENNReal.ofReal C5 ^ (2:ℝ) *
    (4 * (ENNReal.ofReal c1 ^ (2 / r) * Nf) * ENNReal.ofReal c2 ^ (2:ℝ)) with hK'
  set Hv : X d → ℝ≥0∞ := fun x => modMax T0 Ξ f x ^ (2:ℝ) * ENNReal.ofReal (v x) with hHv
  have hcubeb : ∀ Q₀ : Cube d, (∀ y, f y ≠ 0 → y ∈ Q₀.dilate 3) →
      ∫⁻ x in Q₀.set, Hv x ≤ K' := by
    intro Q₀ hQ₀
    obtain ⟨S, E, hSp, hdisj, hae⟩ := hQ5 K T0 Ξ f Q₀ hK hrep hlin hWT hf
    have hind : (Q₀.dilate 3).indicator f = f := by
      funext y
      by_cases hy : f y = 0
      · simp [Set.indicator_apply, hy]
      · exact indicator_of_mem (hQ₀ y hy) _
    rw [hind] at hae
    have hvQ : ∫⁻ x in Q₀.set, ENNReal.ofReal (v x) ≠ ⊤ :=
      (((hvloc.integrableOn_isCompact (q01_cube_compact Q₀.center (Q₀.side / 2))).mono_set
        (q05s_set_sub Q₀)).lintegral_lt_top).ne
    exact q06_cube Q₀ S E (fun Q hQ => (hSp Q hQ).2.2) hdisj (tripleAvgPow r f) M1 hM1m
      (fun Q _ x hx => q06_tri_le r hr0 f Q x hx) v hvm hvpos hvQ _ _ hM1 hM2
      (ENNReal.ofReal C5) (modMax T0 Ξ f) hae
  -- covering by `2^d` grid cubes and exhaustion
  set Bx : ℕ → Set (X d) := fun m => ⋂ i : Fin d, {x : X d | |x i| < (2:ℝ) ^ (m + k)} with hBx
  have hBm : ∀ m, MeasurableSet (Bx m) := fun m =>
    MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
  have hBcov : ∀ m, Bx m ⊆ ⋃ σ : Fin d → Bool,
      (⟨((m + k : ℕ) : ℤ), fun i => if σ i then 0 else -1, fun _ => 0⟩ : Cube d).set := by
    intro m x hx
    simp only [hBx, mem_iInter, mem_ofPred_eq] at hx
    refine mem_iUnion.2 ⟨fun i => decide (0 ≤ x i), ?_⟩
    simp only [Cube.set, mem_ofPred_eq]
    intro i
    have h := abs_lt.1 (hx i)
    simp only [Cube.axis, Cell.set, Cell.left, Cell.length, pow2, mem_Ico]
    have e : (2:ℝ) ^ ((m:ℤ) + (k:ℤ)) = 2 ^ (m + k) := by rw [← zpow_natCast]; push_cast; rfl
    by_cases h0 : 0 ≤ x i
    · simp [h0, e]; linarith
    · simp [h0, e]; constructor <;> linarith
  have hdil : ∀ m (σ : Fin d → Bool) (y : X d), f y ≠ 0 →
      y ∈ (⟨((m + k : ℕ) : ℤ), fun i => if σ i then 0 else -1, fun _ => 0⟩ : Cube d).dilate 3 := by
    intro m σ y hy
    simp only [Cube.dilate, mem_ofPred_eq]
    intro i
    have hyρ : ‖y‖ ≤ ρ := hρ y (subset_tsupport f hy)
    have hpow : (2:ℝ) ^ k ≤ 2 ^ (m + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := abs_lt.1 (lt_of_le_of_lt (hcoord y i) (by linarith : ‖y‖ < 2 ^ (m + k)))
    simp only [Cube.axis, Cell.dilate, Cell.center, Cell.left, Cell.length, pow2, mem_Ico]
    have e : (2:ℝ) ^ ((m:ℤ) + (k:ℤ)) = 2 ^ (m + k) := by rw [← zpow_natCast]; push_cast; rfl
    by_cases h0 : σ i = true
    · simp [h0, e]; constructor <;> linarith
    · simp [h0, e]; constructor <;> linarith
  have hmono : Monotone Bx := by
    intro m n hmn x hx
    simp only [hBx, mem_iInter, mem_ofPred_eq] at hx ⊢
    intro i
    exact lt_of_lt_of_le (hx i) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmain : ∫⁻ x, Hv x ≤ 2 ^ d * K' := by
    obtain ⟨g, hgm, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq volume Hv
    rw [hgeq]
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
      (f := fun m => (Bx m).indicator g) (fun m => (hgm.indicator (hBm m)).aemeasurable) ?_ ?_)
      fun m => ?_
    · exact Eventually.of_forall fun x m n hmn =>
        indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) x
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1:ℝ) < 2)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => indicator_of_mem ?_ _
      simp only [hBx, mem_iInter, mem_ofPred_eq]
      intro i
      exact lt_of_le_of_lt (hcoord x i)
        (lt_of_lt_of_le hN (pow_le_pow_right₀ (by norm_num) (by omega)))
    · calc ∫⁻ x, (Bx m).indicator g x = ∫⁻ x in Bx m, g x := lintegral_indicator (hBm m) _
        _ ≤ ∫⁻ x in Bx m, Hv x := lintegral_mono fun x => hgle x
        _ ≤ ∫⁻ x in ⋃ σ : Fin d → Bool, (⟨((m + k : ℕ) : ℤ), fun i => if σ i then 0 else -1,
              fun _ => 0⟩ : Cube d).set, Hv x := lintegral_mono_set (hBcov m)
        _ ≤ ∑' σ : Fin d → Bool, ∫⁻ x in (⟨((m + k : ℕ) : ℤ), fun i => if σ i then 0 else -1,
              fun _ => 0⟩ : Cube d).set, Hv x := lintegral_iUnion_le _ _
        _ ≤ ∑' σ : Fin d → Bool, K' := ENNReal.tsum_le_tsum fun σ => hcubeb _ (hdil m σ)
        _ = 2 ^ d * K' := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
  have hfinal : ∫⁻ x, Hv x ≤ ENNReal.ofReal C0 * Nf := by
    refine hmain.trans (le_of_eq ?_)
    rw [hK', hC0d, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow hC5.le, ENNReal.ofReal_pow hc2,
      ← ENNReal.ofReal_rpow_of_nonneg hc1 (by positivity), ENNReal.rpow_two, ENNReal.rpow_two]
    simp only [ENNReal.ofReal_ofNat]
    ring
  have eL : weightedNorm w 2 (modMax T0 Ξ f) = (∫⁻ x, Hv x) ^ (1 / (2:ℝ)) := by
    simp only [weightedNorm]; rw [eW (fun x => modMax T0 Ξ f x ^ (2:ℝ))]
  have eR : weightedNorm w 2 (fun x ↦ ENNReal.ofReal ‖f x‖) = Nf ^ (1 / (2:ℝ)) := by
    simp only [weightedNorm]; rw [eW (fun x => ENNReal.ofReal ‖f x‖ ^ (2:ℝ))]
  rw [eL, eR]
  calc (∫⁻ x, Hv x) ^ (1 / (2:ℝ)) ≤ (ENNReal.ofReal C0 * Nf) ^ (1 / (2:ℝ)) :=
        ENNReal.rpow_le_rpow hfinal (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt C0) * Nf ^ (1 / (2:ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hC0 (by norm_num), Real.sqrt_eq_rpow]
    _ ≤ ENNReal.ofReal (Real.sqrt C0 + 1) * Nf ^ (1 / (2:ℝ)) := by
      gcongr; linarith

lemma q07_A2_inv {d : ℕ} (w : X d → ℝ) (K : ℝ) (h : AqWeight d 2 w K) :
    AqWeight d 2 (fun x ↦ (w x)⁻¹) K := by
  obtain ⟨hpos, hwl, hsl, hineq⟩ := h
  have e1 : (fun x ↦ w x ^ (-1 / ((2:ℝ) - 1))) = fun x ↦ (w x)⁻¹ := by
    funext x; rw [show (-1 / ((2:ℝ) - 1)) = -1 by norm_num, Real.rpow_neg_one]
  have e2 : (fun x ↦ (w x)⁻¹ ^ (-1 / ((2:ℝ) - 1))) = w := by
    funext x; rw [show (-1 / ((2:ℝ) - 1)) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  rw [e1] at hsl hineq
  refine ⟨hpos.mono fun x hx => inv_pos.mpr hx, hsl, ?_, fun a r hr => ?_⟩
  · rw [e2]; exact hwl
  · rw [e2]
    have := hineq a r hr
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one] at this ⊢
    linarith [mul_comm (cubeAvg w a r) (cubeAvg (fun x ↦ (w x)⁻¹) a r)]

/-- Scalar weak type for every `1 < r < 2` (constants `Bw r`) gives `L^2(u)` and
`L^2(u^{-θ})` bounds for every Rubio weight `u > 0`, `Mu ≤ Bu`; the constants depend on
`d, A, Bw, B` and (second part) `θ`, and are chosen before `K, T₀, Ξ, u, f`. -/
theorem modulated_bounds_for_rubio_weights (d : ℕ) (A B : ℝ) (Bw : ℝ → ℝ) :
    (∃ C > 0, ∀ (K : X d → ℂ) (T0 : (X d → ℂ) → X d → ℂ) (Ξ : Finset (X d))
      (u : X d → ℝ) (f : X d → ℂ),
      CZKernel K A → OffSupportRep T0 K → LinearOnTest T0 →
      (∀ r ∈ Ioo (1 : ℝ) 2, ∀ Ξ' : Finset (X d), WeakTypeTest r (Bw r) (modMax T0 Ξ')) →
      Measurable u → (∀ᵐ x ∂volume, 0 < u x) →
      (∀ᵐ x ∂volume, cubeMaximal u x ≤ ENNReal.ofReal (B * u x)) → TestFn f →
      weightedNorm u 2 (modMax T0 Ξ f) ≤
        ENNReal.ofReal C * weightedNorm u 2 (fun x ↦ ENNReal.ofReal ‖f x‖)) ∧
    ∀ θ ∈ Ioo (0 : ℝ) 1,
    ∃ C > 0, ∀ (K : X d → ℂ) (T0 : (X d → ℂ) → X d → ℂ) (Ξ : Finset (X d))
      (u : X d → ℝ) (f : X d → ℂ),
      CZKernel K A → OffSupportRep T0 K → LinearOnTest T0 →
      (∀ r ∈ Ioo (1 : ℝ) 2, ∀ Ξ' : Finset (X d), WeakTypeTest r (Bw r) (modMax T0 Ξ')) →
      Measurable u → (∀ᵐ x ∂volume, 0 < u x) →
      (∀ᵐ x ∂volume, cubeMaximal u x ≤ ENNReal.ofReal (B * u x)) → TestFn f →
      weightedNorm (fun x ↦ u x ^ (-θ)) 2 (modMax T0 Ξ f) ≤
        ENNReal.ofReal C * weightedNorm (fun x ↦ u x ^ (-θ)) 2 (fun x ↦ ENNReal.ofReal ‖f x‖) := by
  refine ⟨?_, fun θ hθ => ?_⟩
  · obtain ⟨C, hC, hQ⟩ := sparse_weighted_square_bound d (3 / 2) A (Bw (3 / 2)) B B
      (by norm_num) (by norm_num)
    refine ⟨C, hC, fun K T0 Ξ u f hK hrep hlin hWT hu hpos hM hf => ?_⟩
    have hR := rubio_weight_classes.1 d u B hu hpos hM
    exact hQ K T0 Ξ u f hK hrep hlin (hWT (3 / 2) ⟨by norm_num, by norm_num⟩)
      (hR.2 (2 / (3 / 2)) (by norm_num)) (q07_A2_inv _ _ (hR.2 2 (by norm_num))) hf
  · obtain ⟨hθ0, hθ1⟩ := hθ
    set r : ℝ := (1 + 2 / (1 + θ)) / 2 with hrd
    have h1θ : 0 < 1 + θ := by linarith
    have ha : 1 < 2 / (1 + θ) := by rw [lt_div_iff₀ h1θ]; linarith
    have hb : 2 / (1 + θ) < 2 := by rw [div_lt_iff₀ h1θ]; linarith
    have hr1 : 1 < r := by rw [hrd]; linarith
    have hr2 : r < 2 := by rw [hrd]; linarith
    have hr0 : 0 < r := by linarith
    have hrq : 1 + θ < 2 / r := by
      have hrl : r < 2 / (1 + θ) := by rw [hrd]; linarith
      rw [lt_div_iff₀ hr0]
      rw [lt_div_iff₀ h1θ] at hrl
      linarith
    obtain ⟨C, hC, hQ⟩ := sparse_weighted_square_bound d r A (Bw r) (B ^ θ) (B ^ θ) hr1 hr2
    refine ⟨C, hC, fun K T0 Ξ u f hK hrep hlin hWT hu hpos hM hf => ?_⟩
    have hR := rubio_weight_classes.1 d u B hu hpos hM
    exact hQ K T0 Ξ (fun x ↦ u x ^ (-θ)) f hK hrep hlin (hWT r ⟨hr1, hr2⟩)
      (hR.1 θ (2 / r) hθ0.le hθ1 hrq)
      (q07_A2_inv _ _ (hR.1 θ 2 hθ0.le hθ1 (by linarith))) hf

/-! ## Extrapolation and the vector estimates on the plane -/

lemma q08_box_volume (a b : Plane) (hab : ∀ i, a i < b i) :
    volume (box a b) = ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
  have hset : box a b = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (a i) (b i)) := by
    ext y; simp only [box, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 (hab 0).le)]

lemma q08_M_congr (f g : Plane → ℝ) (hfg : f =ᵐ[volume] g) :
    strongMaximal f = strongMaximal g := by
  funext x
  simp only [strongMaximal]
  refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => iSup_congr fun _ => ?_
  congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun y hy => by simp only [hy]))

lemma q08_M_one (x : Plane) : strongMaximal (fun _ ↦ (1:ℝ)) x ≤ ENNReal.ofReal (1 * 1) := by
  simp only [strongMaximal]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun _ => ?_
  have hv := q08_box_volume a b hab
  simp only [box] at hv
  simp only [abs_one, ENNReal.ofReal_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, one_mul, hv, mul_one]
  have hD : 0 < (b 0 - a 0) * (b 1 - a 1) := mul_pos (sub_pos.2 (hab 0)) (sub_pos.2 (hab 1))
  rw [ENNReal.div_self (ENNReal.ofReal_pos.2 hD).ne' ENNReal.ofReal_ne_top]

lemma q08_norm_eq (g : Plane → ℝ) (hgm : AEStronglyMeasurable g volume) (hg : ∀ x, 0 ≤ g x)
    (p : ℝ) (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) volume = (∫⁻ x, ENNReal.ofReal (g x) ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hgm,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hg x)]

lemma q08_h0 (q : ℝ) (hq : 1 ≤ q) :
    ∃ h₀ : Plane → ℝ, Measurable h₀ ∧ (∀ x, 0 < h₀ x) ∧ MemLp h₀ (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hm : Measurable fun x : Plane => (1 + ‖x‖) ^ (-3:ℝ) := by fun_prop
  refine ⟨fun x => (1 + ‖x‖) ^ (-3:ℝ), hm, fun x => by positivity, ?_⟩
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  have hI := integrable_one_add_norm (E := Plane) (μ := volume) (r := 3 * q) (by simp; linarith)
  refine hI.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by positivity)]
  ring_nf

lemma q08_majorant (q : ℝ) (hq : 1 < q) : ∃ B : ℝ, 1 ≤ B ∧ ∀ h : Plane → ℝ, Measurable h →
    MemLp h (ENNReal.ofReal q) volume → (∀ x, 0 < h x) →
    ∃ u : Plane → ℝ, Measurable u ∧ (∀ x, 0 < u x) ∧ (∀ᵐ x ∂volume, h x ≤ u x) ∧
      eLpNorm u (ENNReal.ofReal q) volume ≤ 2 * eLpNorm h (ENNReal.ofReal q) volume ∧
      (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (2 * B * u x)) := by
  obtain ⟨B, hB, hR⟩ := r04_strong_rubio_majorant q hq
  refine ⟨B, hB, fun h _ hL hpos => ?_⟩
  obtain ⟨hu0L, hle, hnorm, hM, -⟩ := hR h hL (Eventually.of_forall fun x => (hpos x).le)
  set u0 := fun x ↦ ∑' n : ℕ, (2*B)^(-(n:ℤ))*((realStrong^[n]) h) x with hu0
  set u1 := hu0L.aestronglyMeasurable.mk u0 with hu1
  have hu1m : Measurable u1 := hu0L.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu01 : u0 =ᵐ[volume] u1 := hu0L.aestronglyMeasurable.ae_eq_mk
  set u : Plane → ℝ := fun x => if 0 < u1 x then u1 x else 1 with hud
  have hum : Measurable u :=
    Measurable.ite (measurableSet_lt measurable_const hu1m) hu1m measurable_const
  have huu0 : u =ᵐ[volume] u0 := by
    filter_upwards [hu01, hle] with x h1 h2
    have : 0 < u1 x := h1 ▸ (hpos x).trans_le h2
    simp only [hud, ite_eq_left this, h1]
  refine ⟨u, hum, fun x => ?_, ?_, ?_, ?_⟩
  · by_cases hx : 0 < u1 x
    · simp only [hud, ite_eq_left hx]; exact hx
    · simp only [hud, ite_eq_right hx]; exact one_pos
  · filter_upwards [huu0, hle] with x h1 h2; rw [h1]; exact h2
  · rw [eLpNorm_congr_ae huu0]; exact hnorm
  · rw [q08_M_congr _ _ huu0]
    filter_upwards [hM, huu0] with x h1 h2; rw [h2]; exact h1

lemma q08_lim (X c Y Z : ℝ≥0∞) (hc : c ≠ ⊤) (hZ : Z ≠ ⊤)
    (h : ∀ δ : ℝ, 0 < δ → X ≤ c * (Y + ENNReal.ofReal δ * Z)) : X ≤ c * Y := by
  have ht : Tendsto (fun δ : ℝ => c * (Y + ENNReal.ofReal δ * Z)) (𝓝[>] 0)
      (𝓝 (c * (Y + 0 * Z))) := by
    refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
      (ENNReal.Tendsto.mul_const ?_ (Or.inr hZ))) (Or.inr hc)
    have := ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
    simpa using this
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => h δ hδ)

lemma q08_sq {n : ℕ} (s : Fin n → ℝ) (w : ℝ) :
    ENNReal.ofReal ((∑ j, s j ^ 2) * w) =
      ENNReal.ofReal (Real.sqrt (∑ j, s j ^ 2)) ^ (2:ℝ) * ENNReal.ofReal w := by
  have h0 : 0 ≤ ∑ j, s j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
    Real.rpow_two, Real.sq_sqrt h0]

lemma q08_ofReal_max (A : ℝ) : ENNReal.ofReal A = ENNReal.ofReal (max A 0) := by
  rcases le_total A 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h, max_eq_right h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

lemma q08_holder_lt2 (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (a : ℝ≥0∞) (F G : Plane → ℝ≥0∞)
    (hF : Measurable F) (u : Plane → ℝ) (hu : Measurable u) (hpos : ∀ x, 0 < u x)
    (hGu : ∀ᵐ x ∂volume, G x ≤ ENNReal.ofReal (u x))
    (hw : ∫⁻ x, F x ^ (2:ℝ) * ENNReal.ofReal (u x) ^ (p - 2) ≤
      a * ∫⁻ x, G x ^ (2:ℝ) * ENNReal.ofReal (u x) ^ (p - 2)) :
    ∫⁻ x, F x ^ p ≤ a ^ (p / 2) * ∫⁻ x, ENNReal.ofReal (u x) ^ p := by
  set V : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (u x) with hV
  have hVm : Measurable V := ENNReal.measurable_ofReal.comp hu
  have hV0 : ∀ x, V x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (hpos x)).ne'
  have hVt : ∀ x, V x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  set J := ∫⁻ x, V x ^ p with hJ
  have s1 : ∫⁻ x, G x ^ (2:ℝ) * V x ^ (p - 2) ≤ J := by
    refine lintegral_mono_ae (hGu.mono fun x hx => ?_)
    calc G x ^ (2:ℝ) * V x ^ (p - 2) ≤ V x ^ (2:ℝ) * V x ^ (p - 2) := by gcongr
      _ = V x ^ p := by rw [← ENNReal.rpow_add _ _ (hV0 x) (hVt x)]; ring_nf
  have hfac : ∀ x, F x ^ p =
      (F x ^ (2:ℝ) * V x ^ (p - 2)) ^ (p / 2) * (V x ^ p) ^ (1 - p / 2) := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_assoc, ← ENNReal.rpow_add _ _ (hV0 x) (hVt x)]
    have h0 : (p - 2) * (p / 2) + p * (1 - p / 2) = 0 := by ring
    rw [h0, ENNReal.rpow_zero, mul_one]; congr 1; ring
  have hp0 : 0 < p := by linarith
  have hhc : (2 / p).HolderConjugate (2 / (2 - p)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; field_simp; ring, by positivity,
      div_pos two_pos (by linarith)⟩
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc
    (f := fun x => (F x ^ (2:ℝ) * V x ^ (p - 2)) ^ (p / 2))
    (g := fun x => (V x ^ p) ^ (1 - p / 2))
    (((hF.pow_const _).mul (hVm.pow_const _)).pow_const _).aemeasurable
    ((hVm.pow_const _).pow_const _).aemeasurable
  have e0 : ∫⁻ x, ((fun x => (F x ^ (2:ℝ) * V x ^ (p - 2)) ^ (p / 2)) *
      (fun x => (V x ^ p) ^ (1 - p / 2))) x = ∫⁻ x, F x ^ p :=
    lintegral_congr fun x => (hfac x).symm
  have e1 : ∫⁻ x, ((F x ^ (2:ℝ) * V x ^ (p - 2)) ^ (p / 2)) ^ (2 / p) =
      ∫⁻ x, F x ^ (2:ℝ) * V x ^ (p - 2) := lintegral_congr fun x => by
    rw [← ENNReal.rpow_mul, show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one]
  have e2 : ∫⁻ x, ((V x ^ p) ^ (1 - p / 2)) ^ (2 / (2 - p)) = J := lintegral_congr fun x => by
    rw [← ENNReal.rpow_mul, show (1 - p / 2) * (2 / (2 - p)) = 1 by
      field_simp [show (2 - p) ≠ 0 by linarith], ENNReal.rpow_one]
  rw [e0, e1, e2, one_div_div, one_div_div] at hH
  have hexp : (2 - p) / 2 = 1 - p / 2 := by ring
  rw [hexp] at hH
  calc ∫⁻ x, F x ^ p ≤ (∫⁻ x, F x ^ (2:ℝ) * V x ^ (p - 2)) ^ (p / 2) * J ^ (1 - p / 2) := hH
    _ ≤ (a * J) ^ (p / 2) * J ^ (1 - p / 2) := by
        gcongr
        exact hw.trans (mul_le_mul_right s1 a)
    _ = a ^ (p / 2) * (J ^ (p / 2) * J ^ (1 - p / 2)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]
    _ = a ^ (p / 2) * J := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith),
          show p / 2 + (1 - p / 2) = 1 by ring, ENNReal.rpow_one]

lemma q08_holder_gt2 (p : ℝ) (hp : 2 < p) (G V : Plane → ℝ≥0∞) (hG : Measurable G)
    (hV : Measurable V) :
    ∫⁻ x, G x ^ (2:ℝ) * V x ≤
      (∫⁻ x, G x ^ p) ^ (2 / p) * (∫⁻ x, V x ^ (p / (p - 2))) ^ ((p - 2) / p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hhc : (p / 2).HolderConjugate (p / (p - 2)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; field_simp; ring, by positivity, by positivity⟩
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc
    (f := fun x => G x ^ (2:ℝ)) (g := V) (hG.pow_const _).aemeasurable hV.aemeasurable
  have e1 : ∫⁻ x, (G x ^ (2:ℝ)) ^ (p / 2) = ∫⁻ x, G x ^ p := lintegral_congr fun x => by
    rw [← ENNReal.rpow_mul, show (2:ℝ) * (p / 2) = p by ring]
  rw [e1, one_div_div, one_div_div] at hH
  exact hH

lemma q08_gt2_core (p : ℝ) (hp : 2 < p) (B : ℝ)
    (hMaj : ∀ h : Plane → ℝ, Measurable h → MemLp h (ENNReal.ofReal (p / (p - 2))) volume →
      (∀ x, 0 < h x) →
      ∃ u : Plane → ℝ, Measurable u ∧ (∀ x, 0 < u x) ∧ (∀ᵐ x ∂volume, h x ≤ u x) ∧
        eLpNorm u (ENNReal.ofReal (p / (p - 2))) volume ≤
          2 * eLpNorm h (ENNReal.ofReal (p / (p - 2))) volume ∧
        (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (2 * B * u x)))
    (h₀ : Plane → ℝ) (hh₀m : Measurable h₀) (hh₀p : ∀ x, 0 < h₀ x)
    (hh₀L : MemLp h₀ (ENNReal.ofReal (p / (p - 2))) volume)
    (a : ℝ≥0∞) (ha : a ≠ ⊤) (Φ F G : Plane → ℝ≥0∞) (hΦm : Measurable Φ) (hGm : Measurable G)
    (hΦt : ∀ x, Φ x ≠ ⊤) (hΦF : ∀ x, Φ x ≤ F x) (hI : ∫⁻ x, Φ x ^ p ≠ ⊤)
    (hGt : ∫⁻ x, G x ^ p ≠ ⊤)
    (hyp : ∀ u : Plane → ℝ, Measurable u → (∀ x, 0 < u x) →
      (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (2 * B * u x)) →
      ∫⁻ x, F x ^ (2:ℝ) * ENNReal.ofReal (u x) ≤ a * ∫⁻ x, G x ^ (2:ℝ) * ENNReal.ofReal (u x)) :
    (∫⁻ x, Φ x ^ p) ^ (1 / p) ≤ (2 * a) ^ (1 / 2 : ℝ) * (∫⁻ x, G x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set q := p / (p - 2) with hqd
  have hq0 : 0 < q := by positivity
  have hq1 : 1 < q := by rw [hqd, lt_div_iff₀ hp2]; linarith
  have h1q : 1 / q = (p - 2) / p := by rw [hqd, one_div_div]
  set I := ∫⁻ x, Φ x ^ p with hId
  by_cases hI0 : I = 0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
  set hN : Plane → ℝ := fun x => (Φ x).toReal ^ (p - 2) with hNd
  have hNm : Measurable hN := hΦm.ennreal_toReal.pow_const _
  have hNnn : ∀ x, 0 ≤ hN x := fun x => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hNof : ∀ x, ENNReal.ofReal (hN x) = Φ x ^ (p - 2) := fun x => by
    rw [hNd, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp2.le,
      ENNReal.ofReal_toReal (hΦt x)]
  have hNnorm : eLpNorm hN (ENNReal.ofReal q) volume = I ^ (1 / q) := by
    rw [q08_norm_eq _ hNm.aestronglyMeasurable hNnn q hq0]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [hNof, ← ENNReal.rpow_mul, show (p - 2) * q = p by rw [hqd]; field_simp]
  have hNL : MemLp hN (ENNReal.ofReal q) volume :=
    by rw [memLp_iff, hNnorm]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hI
  set Y2 := (∫⁻ x, G x ^ p) ^ (2 / p) with hY2
  set c := a * Y2 * 2 with hcd
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ha
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hGt)) ENNReal.ofNat_ne_top
  have key : I ≤ c * I ^ (1 / q) := by
    refine q08_lim I c (I ^ (1 / q)) (eLpNorm h₀ (ENNReal.ofReal q) volume) hc hh₀L.eLpNorm_ne_top
      fun δ hδ => ?_
    set h : Plane → ℝ := fun x => hN x + δ * h₀ x with hhd
    have hhm : Measurable h := hNm.add (hh₀m.const_mul δ)
    have hhL : MemLp h (ENNReal.ofReal q) volume := hNL.add (hh₀L.const_mul δ)
    have hhpos : ∀ x, 0 < h x := fun x =>
      add_pos_of_nonneg_of_pos (hNnn x) (mul_pos hδ (hh₀p x))
    obtain ⟨u, hum, hupos, hhu, hnu, hMu⟩ := hMaj h hhm hhL hhpos
    set V : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (u x) with hVd
    have hVm : Measurable V := ENNReal.measurable_ofReal.comp hum
    have hw := hyp u hum hupos hMu
    have hnh : eLpNorm h (ENNReal.ofReal q) volume ≤
        I ^ (1 / q) + ENNReal.ofReal δ * eLpNorm h₀ (ENNReal.ofReal q) volume := by
      have e : h = hN + δ • h₀ := by funext x; simp [hhd, smul_eq_mul]
      rw [e]
      refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq1.le)).trans ?_
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hδ.le, hNnorm]
    have hVq : (∫⁻ x, V x ^ q) ^ (1 / q) = eLpNorm u (ENNReal.ofReal q) volume :=
      (q08_norm_eq u hum.aestronglyMeasurable (fun x => (hupos x).le) q hq0).symm
    calc I = ∫⁻ x, Φ x ^ (2:ℝ) * Φ x ^ (p - 2) := lintegral_congr fun x => by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hp2.le]; ring_nf
      _ ≤ ∫⁻ x, F x ^ (2:ℝ) * V x := by
          refine lintegral_mono_ae (hhu.mono fun x hx => mul_le_mul'
            (ENNReal.rpow_le_rpow (hΦF x) (by norm_num)) ?_)
          rw [← hNof]
          exact ENNReal.ofReal_le_ofReal (le_trans (le_add_of_nonneg_right
            (mul_nonneg hδ.le (hh₀p x).le)) hx)
      _ ≤ a * ∫⁻ x, G x ^ (2:ℝ) * V x := hw
      _ ≤ a * (Y2 * (∫⁻ x, V x ^ q) ^ ((p - 2) / p)) := by
          gcongr; exact q08_holder_gt2 p hp G V hGm hVm
      _ = a * Y2 * eLpNorm u (ENNReal.ofReal q) volume := by
          rw [← hVq, h1q, mul_assoc]
      _ ≤ a * Y2 * (2 * (I ^ (1 / q) +
            ENNReal.ofReal δ * eLpNorm h₀ (ENNReal.ofReal q) volume)) := by
          gcongr; exact hnu.trans (by gcongr)
      _ = c * (I ^ (1 / q) + ENNReal.ofReal δ * eLpNorm h₀ (ENNReal.ofReal q) volume) := by
          rw [hcd]; ring
  have hsplit : I ^ (2 / p) * I ^ (1 / q) = I := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      show 2 / p + 1 / q = 1 by rw [h1q]; field_simp; ring, ENNReal.rpow_one]
  have hIq0 : I ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hI).ne'
  have hIqt : I ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hI
  have h2 : I ^ (2 / p) ≤ c := by
    have k2 : I ^ (2 / p) * I ^ (1 / q) ≤ c * I ^ (1 / q) := hsplit.trans_le key
    exact (ENNReal.mul_le_mul_iff_left hIq0 hIqt).1 k2
  calc I ^ (1 / p) = (I ^ (2 / p)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; congr 1; ring
    _ ≤ c ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = (2 * a) ^ (1 / 2 : ℝ) * (∫⁻ x, G x ^ p) ^ (1 / p) := by
        rw [show c = (2 * a) * Y2 by rw [hcd]; ring, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          hY2, ← ENNReal.rpow_mul]
        congr 2; ring

lemma q08_trunc (p : ℝ) (hp : 0 < p) (F : Plane → ℝ≥0∞) (hF : Measurable F)
    (hFt : ∀ x, F x ≠ ⊤) (K : ℝ≥0∞)
    (hb : ∀ Φ : Plane → ℝ≥0∞, Measurable Φ → (∀ x, Φ x ≠ ⊤) → (∀ x, Φ x ≤ F x) →
      ∫⁻ x, Φ x ^ p ≠ ⊤ → (∫⁻ x, Φ x ^ p) ^ (1 / p) ≤ K) :
    (∫⁻ x, F x ^ p) ^ (1 / p) ≤ K := by
  set Φ : ℕ → Plane → ℝ≥0∞ := fun N x => if ‖x‖ < N then min (F x) N else 0 with hΦd
  have hΦm : ∀ N, Measurable (Φ N) := fun N =>
    Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      (hF.min measurable_const) measurable_const
  have hΦt : ∀ N x, Φ N x ≠ ⊤ := fun N x => by
    simp only [hΦd]
    split_ifs
    · exact ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top N)).ne
    · exact ENNReal.zero_ne_top
  have hΦF : ∀ N x, Φ N x ≤ F x := fun N x => by
    simp only [hΦd]
    split_ifs
    · exact min_le_left _ _
    · exact bot_le
  have hΦI : ∀ N, ∫⁻ x, Φ N x ^ p ≠ ⊤ := by
    intro N
    have hle : ∀ x, Φ N x ^ p ≤
        (Metric.ball (0:Plane) N).indicator (fun _ => (N:ℝ≥0∞) ^ p) x := by
      intro x
      by_cases hx : ‖x‖ < N
      · rw [indicator_of_mem (by simpa using hx)]
        simp only [hΦd, ite_eq_left hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hp.le
      · simp only [hΦd, ite_eq_right hx, ENNReal.zero_rpow_of_pos hp]
        exact bot_le
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_indicator_const measurableSet_ball]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top N))
      measure_ball_lt_top.ne
  have hmono : ∀ x, Monotone fun N => Φ N x ^ p := by
    intro x N M hNM
    refine ENNReal.rpow_le_rpow ?_ hp.le
    have hNM' : (N:ℝ) ≤ M := Nat.cast_le.2 hNM
    by_cases hx : ‖x‖ < N
    · have hx' : ‖x‖ < M := lt_of_lt_of_le hx hNM'
      simp only [hΦd, ite_eq_left hx, ite_eq_left hx']
      exact min_le_min le_rfl (Nat.cast_le.2 hNM)
    · simp only [hΦd, ite_eq_right hx]
      exact bot_le
  have htend : ∀ x, Tendsto (fun N => Φ N x ^ p) atTop (𝓝 (F x ^ p)) := by
    intro x
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max ‖x‖ (F x).toReal)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N0, fun N hN => ?_⟩)
    have hN' : (N0:ℝ) ≤ N := Nat.cast_le.2 hN
    have h1 : ‖x‖ < N := lt_of_le_of_lt (le_max_left _ _) (hN0.trans_le hN')
    have h2 : F x ≤ N := by
      have h3 : (F x).toReal ≤ N := (le_max_right _ _).trans (hN0.le.trans hN')
      rw [← ENNReal.ofReal_toReal (hFt x)]
      exact (ENNReal.ofReal_le_ofReal h3).trans (by rw [ENNReal.ofReal_natCast])
    simp only [hΦd, ite_eq_left h1, min_eq_left h2]
  have ht := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
    (fun N => ((hΦm N).pow_const p).aemeasurable) (Eventually.of_forall hmono)
    (Eventually.of_forall htend)
  have hbN : ∀ N, ∫⁻ x, Φ N x ^ p ≤ K ^ p := fun N => by
    have := ENNReal.rpow_le_rpow (hb _ (hΦm N) (hΦt N) (hΦF N) (hΦI N)) hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at this
  have hlim := le_of_tendsto' ht hbN
  calc (∫⁻ x, F x ^ p) ^ (1 / p) ≤ (K ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlim (by positivity)
    _ = K := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Extrapolation from the two Rubio weight classes only. `A₁ B` is the constant for
`w = u`, `A₂ B θ` the constant for `w = u^{-θ}`; the hypothesis is required for every
measurable `u > 0` with `M_S u ≤ B u` a.e. -/
theorem rubio_weight_only_vector_extrapolation (A₁ : ℝ → ℝ) (A₂ : ℝ → ℝ → ℝ)
    (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ (n : ℕ) (U V : Fin n → Plane → ℝ),
    (∀ j, Measurable (U j) ∧ Measurable (V j) ∧ ∀ x, 0 ≤ U j x ∧ 0 ≤ V j x) →
    (∀ (u : Plane → ℝ) (B : ℝ), Measurable u → (∀ x, 0 < u x) →
      (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) →
      ((∫⁻ x, ENNReal.ofReal ((∑ j, U j x ^ 2) * u x)) ≤
          ENNReal.ofReal (A₁ B) * ∫⁻ x, ENNReal.ofReal ((∑ j, V j x ^ 2) * u x)) ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1,
        (∫⁻ x, ENNReal.ofReal ((∑ j, U j x ^ 2) * u x ^ (-θ))) ≤
          ENNReal.ofReal (A₂ B θ) * ∫⁻ x, ENNReal.ofReal ((∑ j, V j x ^ 2) * u x ^ (-θ))) →
    eLpNorm (fun x ↦ Real.sqrt (∑ j, U j x ^ 2)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm (fun x ↦ Real.sqrt (∑ j, V j x ^ 2)) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hconv : ∀ (n : ℕ) (W : Fin n → Plane → ℝ) (w : Plane → ℝ),
      (fun x => ENNReal.ofReal ((∑ j, W j x ^ 2) * w x)) =
        fun x => ENNReal.ofReal (Real.sqrt (∑ j, W j x ^ 2)) ^ (2:ℝ) * ENNReal.ofReal (w x) :=
    fun n W w => funext fun x => q08_sq _ _
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · -- `1 < p < 2`
    obtain ⟨B, -, hMaj⟩ := q08_majorant p hp
    obtain ⟨h₀, hh₀m, hh₀p, hh₀L⟩ := q08_h0 p hp.le
    set A := A₂ (2 * B) (2 - p) with hAd
    refine ⟨2 * (max A 0) ^ (1 / 2 : ℝ) + 1, by positivity, fun n U V hUV hyp => ?_⟩
    set SU : Plane → ℝ := fun x => Real.sqrt (∑ j, U j x ^ 2) with hSU
    set SV : Plane → ℝ := fun x => Real.sqrt (∑ j, V j x ^ 2) with hSV
    have hSUm : Measurable SU :=
      (Finset.measurable_sum _ fun j _ => (hUV j).1.pow_const 2).sqrt
    have hSVm : Measurable SV :=
      (Finset.measurable_sum _ fun j _ => (hUV j).2.1.pow_const 2).sqrt
    by_cases hY : eLpNorm SV (ENNReal.ofReal p) volume = ⊤
    · rw [hY, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
    have hSVL : MemLp SV (ENNReal.ofReal p) volume := lt_top_iff_ne_top.2 hY
    set a := ENNReal.ofReal A with had
    have key : ∀ δ : ℝ, 0 < δ → eLpNorm SU (ENNReal.ofReal p) volume ≤
        (2 * a ^ (1 / 2 : ℝ)) * (eLpNorm SV (ENNReal.ofReal p) volume +
          ENNReal.ofReal δ * eLpNorm h₀ (ENNReal.ofReal p) volume) := by
      intro δ hδ
      set h : Plane → ℝ := fun x => SV x + δ * h₀ x with hhd
      have hhm : Measurable h := hSVm.add (hh₀m.const_mul δ)
      have hhL : MemLp h (ENNReal.ofReal p) volume := hSVL.add (hh₀L.const_mul δ)
      have hhpos : ∀ x, 0 < h x := fun x =>
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hδ (hh₀p x))
      obtain ⟨u, hum, hupos, hhu, hnu, hMu⟩ := hMaj h hhm hhL hhpos
      have hw := (hyp u (2 * B) hum hupos hMu).2 (2 - p) ⟨by linarith, by linarith⟩
      rw [hconv n U (fun x => u x ^ (-(2 - p))), hconv n V (fun x => u x ^ (-(2 - p)))] at hw
      have hpw : ∀ x, ENNReal.ofReal (u x ^ (-(2 - p))) = ENNReal.ofReal (u x) ^ (p - 2) :=
        fun x => by rw [ENNReal.ofReal_rpow_of_pos (hupos x), neg_sub]
      simp only [hpw] at hw
      have hGu : ∀ᵐ x ∂volume, ENNReal.ofReal (SV x) ≤ ENNReal.ofReal (u x) :=
        hhu.mono fun x hx => ENNReal.ofReal_le_ofReal
          ((le_add_of_nonneg_right (mul_nonneg hδ.le (hh₀p x).le)).trans hx)
      have hI := q08_holder_lt2 p hp hp2 a (fun x => ENNReal.ofReal (SU x))
        (fun x => ENNReal.ofReal (SV x)) (ENNReal.measurable_ofReal.comp hSUm) u hum hupos hGu hw
      have hJ : (∫⁻ x, ENNReal.ofReal (u x) ^ p) ^ (1 / p) = eLpNorm u (ENNReal.ofReal p) volume :=
        (q08_norm_eq u hum.aestronglyMeasurable (fun x => (hupos x).le) p hp0).symm
      have hnh : eLpNorm h (ENNReal.ofReal p) volume ≤ eLpNorm SV (ENNReal.ofReal p) volume +
          ENNReal.ofReal δ * eLpNorm h₀ (ENNReal.ofReal p) volume := by
        have e : h = SV + δ • h₀ := by funext x; simp [hhd, smul_eq_mul]
        rw [e]
        refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp.le)).trans ?_
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hδ.le]
      rw [q08_norm_eq SU hSUm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) p hp0]
      calc (∫⁻ x, ENNReal.ofReal (SU x) ^ p) ^ (1 / p)
          ≤ (a ^ (p / 2) * ∫⁻ x, ENNReal.ofReal (u x) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hI (by positivity)
        _ = a ^ (1 / 2 : ℝ) * eLpNorm u (ENNReal.ofReal p) volume := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hJ]
            congr 2; field_simp
        _ ≤ a ^ (1 / 2 : ℝ) * (2 * eLpNorm h (ENNReal.ofReal p) volume) := by gcongr
        _ ≤ a ^ (1 / 2 : ℝ) * (2 * (eLpNorm SV (ENNReal.ofReal p) volume +
            ENNReal.ofReal δ * eLpNorm h₀ (ENNReal.ofReal p) volume)) := by gcongr
        _ = _ := by ring
    have hfin := q08_lim _ _ _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
      hh₀L.eLpNorm_ne_top key
    refine hfin.trans (mul_le_mul_left ?_ _)
    rw [q08_ofReal_max A, ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by norm_num),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · -- `p = 2`
    set A := A₁ 1 with hAd
    refine ⟨(max A 0) ^ (1 / 2 : ℝ) + 1, by positivity, fun n U V hUV hyp => ?_⟩
    set SU : Plane → ℝ := fun x => Real.sqrt (∑ j, U j x ^ 2) with hSU
    set SV : Plane → ℝ := fun x => Real.sqrt (∑ j, V j x ^ 2) with hSV
    have hSUm : Measurable SU :=
      (Finset.measurable_sum _ fun j _ => (hUV j).1.pow_const 2).sqrt
    have hSVm : Measurable SV :=
      (Finset.measurable_sum _ fun j _ => (hUV j).2.1.pow_const 2).sqrt
    have hw := (hyp (fun _ => 1) 1 measurable_const (fun _ => one_pos)
      (Eventually.of_forall q08_M_one)).1
    rw [hconv n U (fun _ => 1), hconv n V (fun _ => 1)] at hw
    simp only [ENNReal.ofReal_one, mul_one] at hw
    rw [q08_norm_eq SU hSUm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) 2 two_pos,
      q08_norm_eq SV hSVm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) 2 two_pos]
    calc (∫⁻ x, ENNReal.ofReal (SU x) ^ (2:ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (SV x) ^ (2:ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hw (by norm_num)
      _ = ENNReal.ofReal A ^ (1 / 2 : ℝ) * (∫⁻ x, ENNReal.ofReal (SV x) ^ (2:ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ ≤ _ := by
          refine mul_le_mul_left ?_ _
          rw [q08_ofReal_max A, ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · -- `p > 2`
    have hp2' : 0 < p - 2 := by linarith
    have hq1 : 1 < p / (p - 2) := by rw [lt_div_iff₀ hp2']; linarith
    obtain ⟨B, -, hMaj⟩ := q08_majorant (p / (p - 2)) hq1
    obtain ⟨h₀, hh₀m, hh₀p, hh₀L⟩ := q08_h0 (p / (p - 2)) hq1.le
    set A := A₁ (2 * B) with hAd
    refine ⟨(2 * max A 0) ^ (1 / 2 : ℝ) + 1, by positivity, fun n U V hUV hyp => ?_⟩
    set SU : Plane → ℝ := fun x => Real.sqrt (∑ j, U j x ^ 2) with hSU
    set SV : Plane → ℝ := fun x => Real.sqrt (∑ j, V j x ^ 2) with hSV
    have hSUm : Measurable SU :=
      (Finset.measurable_sum _ fun j _ => (hUV j).1.pow_const 2).sqrt
    have hSVm : Measurable SV :=
      (Finset.measurable_sum _ fun j _ => (hUV j).2.1.pow_const 2).sqrt
    by_cases hY : eLpNorm SV (ENNReal.ofReal p) volume = ⊤
    · rw [hY, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
    rw [q08_norm_eq SU hSUm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) p hp0,
      q08_norm_eq SV hSVm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) p hp0] at *
    have hGt : ∫⁻ x, ENNReal.ofReal (SV x) ^ p ≠ ⊤ := by
      intro h; apply hY; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
    set a := ENNReal.ofReal A with had
    have hyp' : ∀ u : Plane → ℝ, Measurable u → (∀ x, 0 < u x) →
        (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (2 * B * u x)) →
        ∫⁻ x, ENNReal.ofReal (SU x) ^ (2:ℝ) * ENNReal.ofReal (u x) ≤
          a * ∫⁻ x, ENNReal.ofReal (SV x) ^ (2:ℝ) * ENNReal.ofReal (u x) := by
      intro u hum hupos hMu
      have hw := (hyp u (2 * B) hum hupos hMu).1
      rw [hconv n U u, hconv n V u] at hw
      exact hw
    have hmain := q08_trunc p hp0 (fun x => ENNReal.ofReal (SU x))
      (ENNReal.measurable_ofReal.comp hSUm) (fun x => ENNReal.ofReal_ne_top)
      ((2 * a) ^ (1 / 2 : ℝ) * (∫⁻ x, ENNReal.ofReal (SV x) ^ p) ^ (1 / p))
      fun Φ hΦm hΦt hΦF hI => q08_gt2_core p hp2 B hMaj h₀ hh₀m hh₀p hh₀L a
        ENNReal.ofReal_ne_top Φ _ _ hΦm (ENNReal.measurable_ofReal.comp hSVm) hΦt hΦF hI hGt hyp'
    refine hmain.trans (mul_le_mul_left ?_ _)
    rw [had, q08_ofReal_max A, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The line through `x` in coordinate direction `i`, parametrized by that coordinate. -/
def slice (i : Fin 2) (x : Plane) (y : ℝ) : Plane :=
  if i = 0 then point y (x 1) else point (x 0) y

/-- `C_H^{(i)}`: the Carleson operator (supremum over all real modulations of the
Hilbert multiplier) in coordinate `i`. For `i = 0` this is `horizontalCarleson`
before `toReal`. -/
def coordCarleson (i : Fin 2) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  carleson1 (fun y ↦ f (slice i x y)) (x i)

/-- `M^{(i)}`: the uncentered interval maximal operator in coordinate `i`. -/
def coordMaximal (i : Fin 2) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  maximal1 (fun y ↦ f (slice i x y)) (x i)

/-- The operators of `vector_carleson_and_strong_maximal`: `C_H^{(i)}`, `M^{(i)}`, `M_S`, and the compositions `M_S C_H^{(i)}`. -/
inductive VecOp
  | carleson (i : Fin 2)
  | coordMax (i : Fin 2)
  | strong
  | strongCarleson (i : Fin 2)

def VecOp.apply : VecOp → (Plane → ℂ) → Plane → ℝ≥0∞
  | .carleson i, f => coordCarleson i f
  | .coordMax i, f => coordMaximal i f
  | .strong, f => strongMaximal (fun y ↦ ‖f y‖)
  | .strongCarleson i, f => strongMaximal (fun y ↦ (coordCarleson i f y).toReal)

/-- `ENNReal` square function of a finite family. -/
def sqFun {α : Type*} {n : ℕ} (F : Fin n → α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  (∑ j, F j x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Admissible weight exponents: `u` itself (`e = 1`) or `u^{-θ}`, `0 ≤ θ < 1`. -/
def q09_ex (e : ℝ) : Prop := e = 1 ∨ (-1 < e ∧ e ≤ 0)

lemma q09_norm_mono {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 0 < p)
    {F G : α → ℝ≥0∞} (h : ∀ x, F x ≤ G x) :
    nonnegativeLpNorm μ p F ≤ nonnegativeLpNorm μ p G := by
  unfold nonnegativeLpNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp.le)
    (by positivity)

lemma q09_norm_mono_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 0 < p)
    {F G : α → ℝ≥0∞} (h : ∀ᵐ x ∂μ, F x ≤ G x) :
    nonnegativeLpNorm μ p F ≤ nonnegativeLpNorm μ p G := by
  unfold nonnegativeLpNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun x hx => ENNReal.rpow_le_rpow hx hp.le))
    (by positivity)

lemma q09_sqFun_mono {α : Type*} {n : ℕ} {F G : Fin n → α → ℝ≥0∞}
    (h : ∀ j x, F j x ≤ G j x) (x : α) : sqFun F x ≤ sqFun G x := by
  unfold sqFun
  exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (h j x)
    (by norm_num)) (by norm_num)

lemma q09_sqFun_meas {α : Type*} [MeasurableSpace α] {n : ℕ} {F : Fin n → α → ℝ≥0∞}
    (h : ∀ j, Measurable (F j)) : Measurable (sqFun F) := by
  unfold sqFun
  exact (Finset.measurable_sum _ fun j _ => (h j).pow_const _).pow_const _

/-- Pointwise comparison of real and `ENNReal` weighted squares. -/
lemma q09_sum_le {n : ℕ} (c : Fin n → ℝ≥0∞) (w : ℝ) :
    ENNReal.ofReal ((∑ j, (c j).toReal ^ 2) * w) ≤ (∑ j, c j ^ (2:ℝ)) * ENNReal.ofReal w := by
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
  refine mul_le_mul_left (Finset.sum_le_sum fun j _ => ?_) _
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.rpow_two]
  exact pow_le_pow_left₀ bot_le ENNReal.ofReal_toReal_le 2

lemma q09_sum_eq {n : ℕ} (c : Fin n → ℝ≥0∞) (hc : ∀ j, c j ≠ ⊤) (w : ℝ) :
    ENNReal.ofReal ((∑ j, (c j).toReal ^ 2) * w) = (∑ j, c j ^ (2:ℝ)) * ENNReal.ofReal w := by
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.rpow_two, ENNReal.ofReal_toReal (hc j)]

lemma q09_sqrt_eq {n : ℕ} (c : Fin n → ℝ≥0∞) (hc : ∀ j, c j ≠ ⊤) :
    ENNReal.ofReal (Real.sqrt (∑ j, (c j).toReal ^ 2)) = (∑ j, c j ^ (2:ℝ)) ^ (1 / 2 : ℝ) := by
  have h := q09_sum_eq c hc 1
  rw [mul_one, ENNReal.ofReal_one, mul_one] at h
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (by norm_num), h]

lemma q09_eLpNorm_eq (g : Plane → ℝ) (hgm : AEStronglyMeasurable g volume) (hg : ∀ x, 0 ≤ g x)
    (p : ℝ) (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) volume = nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal (g x)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hgm,
    ENNReal.toReal_ofReal hp.le]
  unfold nonnegativeLpNorm
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hg x)]

/-- `min c N → c` as `N → ∞`. -/
lemma q09_tendsto_min (c : ℝ≥0∞) :
    Tendsto (fun N : ℕ => min c (N : ℝ≥0∞)) atTop (𝓝 c) := by
  have h : Tendsto (fun N : ℕ => min c (N : ℝ≥0∞)) atTop (𝓝 (min c ⊤)) :=
    ((continuous_const.min continuous_id).tendsto ⊤).comp ENNReal.tendsto_nat_nhds_top
  simpa using h

/-- Truncation: a bound for all truncations `min U N` gives a bound for `U`. -/
lemma q09_trunc {n : ℕ} (p : ℝ) (hp : 0 < p) (U : Fin n → Plane → ℝ≥0∞)
    (hU : ∀ j, Measurable (U j)) (R : ℝ≥0∞)
    (h : ∀ N : ℕ, nonnegativeLpNorm volume p (sqFun fun j x => min (U j x) (N : ℝ≥0∞)) ≤ R) :
    nonnegativeLpNorm volume p (sqFun U) ≤ R := by
  set F : ℕ → Plane → ℝ≥0∞ := fun N x => sqFun (fun j x => min (U j x) (N : ℝ≥0∞)) x ^ p
    with hF
  have hFm : ∀ N, Measurable (F N) := fun N =>
    (q09_sqFun_meas fun j => (hU j).min measurable_const).pow_const _
  have hmono : Monotone F := by
    intro N M hNM x
    refine ENNReal.rpow_le_rpow (q09_sqFun_mono (fun j y => ?_) x) hp.le
    exact min_le_min le_rfl (by exact_mod_cast hNM)
  have hcont : Continuous fun c : Fin n → ℝ≥0∞ => ((∑ j, c j ^ (2:ℝ)) ^ (1 / 2 : ℝ)) ^ p := by
    refine (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_rpow_const.comp
      (continuous_finsetSum _ fun j _ => ENNReal.continuous_rpow_const.comp (continuous_apply j))))
  have hlim : ∀ x, sqFun U x ^ p = ⨆ N, F N x := by
    intro x
    have ht : Tendsto (fun N : ℕ => fun j => min (U j x) (N : ℝ≥0∞)) atTop (𝓝 fun j => U j x) :=
      tendsto_pi_nhds.2 fun j => q09_tendsto_min _
    have h1 := (hcont.tendsto _).comp ht
    exact tendsto_nhds_unique h1 (tendsto_atTop_iSup fun N M hNM => hmono hNM x)
  have hint : ∀ N, ∫⁻ x, F N x ≤ R ^ p := by
    intro N
    have h2 := ENNReal.rpow_le_rpow (h N) hp.le
    unfold nonnegativeLpNorm at h2
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h2
  have hU' : ∫⁻ x, sqFun U x ^ p ≤ R ^ p := by
    simp_rw [hlim]
    rw [lintegral_iSup hFm hmono]
    exact iSup_le hint
  unfold nonnegativeLpNorm
  calc (∫⁻ x, sqFun U x ^ p) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hU' (by positivity)
    _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- The vector principle: per-member weighted `L²` bounds for all Rubio weights give the
`L^p` square-function bound (`rubio_weight_only_vector_extrapolation` plus summation and
truncation). -/
theorem q09_vec (p : ℝ) (hp : 1 < p) (A : ℝ → ℝ → ℝ) :
    ∃ C > 0, ∀ (n : ℕ) (U V : Fin n → Plane → ℝ≥0∞),
      (∀ j, Measurable (U j)) → (∀ j, Measurable (V j)) → (∀ j x, V j x ≠ ⊤) →
      (∀ (u : Plane → ℝ) (B : ℝ), Measurable u → (∀ x, 0 < u x) →
        (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) →
        ∀ e, q09_ex e → ∀ j,
          ∫⁻ x, U j x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) ≤
            ENNReal.ofReal (A B e) * ∫⁻ x, V j x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e)) →
      nonnegativeLpNorm volume p (sqFun U) ≤ ENNReal.ofReal C * nonnegativeLpNorm volume p (sqFun V) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hQ⟩ := rubio_weight_only_vector_extrapolation (fun B => A B 1)
    (fun B θ => A B (-θ)) p hp
  refine ⟨C, hC, fun n U V hU hV hVt hW => ?_⟩
  refine q09_trunc p hp0 U hU _ fun N => ?_
  set UN : Fin n → Plane → ℝ := fun j x => (min (U j x) (N : ℝ≥0∞)).toReal with hUN
  set VR : Fin n → Plane → ℝ := fun j x => (V j x).toReal with hVR
  have hUNm : ∀ j, Measurable (UN j) := fun j => ((hU j).min measurable_const).ennreal_toReal
  have hVRm : ∀ j, Measurable (VR j) := fun j => (hV j).ennreal_toReal
  -- the summed weighted inequality for a weight `w = u^e`
  have key : ∀ (u : Plane → ℝ) (B : ℝ), Measurable u → (∀ x, 0 < u x) →
      (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) → ∀ e, q09_ex e →
      (∫⁻ x, ENNReal.ofReal ((∑ j, UN j x ^ 2) * u x ^ e)) ≤
        ENNReal.ofReal (A B e) * ∫⁻ x, ENNReal.ofReal ((∑ j, VR j x ^ 2) * u x ^ e) := by
    intro u B hu hpos hM e he
    have hwm : Measurable fun x => ENNReal.ofReal (u x ^ e) :=
      ENNReal.measurable_ofReal.comp (hu.pow_const _)
    calc (∫⁻ x, ENNReal.ofReal ((∑ j, UN j x ^ 2) * u x ^ e))
        ≤ ∫⁻ x, (∑ j, U j x ^ (2:ℝ)) * ENNReal.ofReal (u x ^ e) := by
          refine lintegral_mono fun x => (q09_sum_le _ _).trans ?_
          refine mul_le_mul_left (Finset.sum_le_sum fun j _ => ?_) _
          exact ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num)
      _ = ∑ j, ∫⁻ x, U j x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) := by
          simp_rw [Finset.sum_mul]
          exact lintegral_finsetSum _ fun j _ => ((hU j).pow_const _).mul hwm
      _ ≤ ∑ j, ENNReal.ofReal (A B e) * ∫⁻ x, V j x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) :=
          Finset.sum_le_sum fun j _ => hW u B hu hpos hM e he j
      _ = ENNReal.ofReal (A B e) * ∫⁻ x, (∑ j, V j x ^ (2:ℝ)) * ENNReal.ofReal (u x ^ e) := by
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_mul]
          exact (lintegral_finsetSum _ fun j _ => ((hV j).pow_const _).mul hwm).symm
      _ = ENNReal.ofReal (A B e) * ∫⁻ x, ENNReal.ofReal ((∑ j, VR j x ^ 2) * u x ^ e) := by
          congr 1
          exact lintegral_congr fun x => (q09_sum_eq _ (fun j => hVt j x) _).symm
  have h := hQ n UN VR (fun j => ⟨hUNm j, hVRm j, fun x => ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_nonneg⟩⟩) fun u B hu hpos hM => ⟨by
      have := key u B hu hpos hM 1 (Or.inl rfl)
      simpa only [Real.rpow_one] using this, fun θ hθ =>
      key u B hu hpos hM (-θ) (Or.inr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)⟩
  have hsU : ∀ x, ENNReal.ofReal (Real.sqrt (∑ j, UN j x ^ 2)) =
      sqFun (fun j x => min (U j x) (N : ℝ≥0∞)) x := fun x =>
    q09_sqrt_eq _ fun j => ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
  have hsV : ∀ x, ENNReal.ofReal (Real.sqrt (∑ j, VR j x ^ 2)) = sqFun V x := fun x =>
    q09_sqrt_eq _ fun j => hVt j x
  have hmU : AEStronglyMeasurable (fun x ↦ Real.sqrt (∑ j, UN j x ^ 2)) volume :=
    ((Finset.measurable_sum _ fun j _ => (hUNm j).pow_const 2).sqrt).aestronglyMeasurable
  have hmV : AEStronglyMeasurable (fun x ↦ Real.sqrt (∑ j, VR j x ^ 2)) volume :=
    ((Finset.measurable_sum _ fun j _ => (hVRm j).pow_const 2).sqrt).aestronglyMeasurable
  rw [q09_eLpNorm_eq _ hmU (fun x => Real.sqrt_nonneg _) p hp0,
    q09_eLpNorm_eq _ hmV (fun x => Real.sqrt_nonneg _) p hp0] at h
  simp_rw [hsU, hsV] at h
  exact h

/-- The point with `i`-th coordinate `s` and other coordinate `t`. -/
def q09_pt (i : Fin 2) (s t : ℝ) : Plane := if i = 0 then point s t else point t s

lemma q09_slice_pt (i : Fin 2) (s t y : ℝ) : slice i (q09_pt i s t) y = q09_pt i y t := by
  fin_cases i <;> simp [slice, q09_pt]

lemma q09_pt_i (i : Fin 2) (s t : ℝ) : (q09_pt i s t) i = s := by
  fin_cases i <;> simp [q09_pt]

lemma q09_pt_meas (i : Fin 2) : Measurable (fun q : ℝ × ℝ => q09_pt i q.2 q.1) := by
  fin_cases i
  · change Measurable fun q : ℝ × ℝ => m02P (q.2, q.1)
    exact m02P.measurable.comp measurable_swap
  · change Measurable fun q : ℝ × ℝ => m02P (q.1, q.2)
    exact m02P.measurable

lemma q09_plane_int (i : Fin 2) (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ t, ∫⁻ s, F (q09_pt i s t) := by
  fin_cases i
  · simpa [q09_pt] using m02_plane_int' F hF
  · simpa [q09_pt] using m02_plane_int F hF

/-- Fubini step: fiberwise weighted bounds integrate to a plane bound. -/
lemma q09_fubini (i : Fin 2) (F G : Plane → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G)
    (A : ℝ≥0∞) (h : ∀ᵐ t, ∫⁻ s, F (q09_pt i s t) ≤ A * ∫⁻ s, G (q09_pt i s t)) :
    ∫⁻ z, F z ≤ A * ∫⁻ z, G z := by
  have hm : Measurable fun t => ∫⁻ s, G (q09_pt i s t) :=
    Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => G (q09_pt i q.2 q.1)) (hG.comp (q09_pt_meas i))
  rw [q09_plane_int i F hF, q09_plane_int i G hG, ← lintegral_const_mul A hm]
  exact lintegral_mono_ae h

/-- `M^{(i)}` acting on `ENNReal`-valued inputs. -/
def q09_cmax (i : Fin 2) (G : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  maximal1E (fun y ↦ G (slice i x y)) (x i)

lemma q09_cmax_pt (i : Fin 2) (G : Plane → ℝ≥0∞) (s t : ℝ) :
    q09_cmax i G (q09_pt i s t) = maximal1E (fun y ↦ G (q09_pt i y t)) s := by
  simp only [q09_cmax, q09_slice_pt, q09_pt_i]

lemma q09_cmax_meas (i : Fin 2) (G : Plane → ℝ≥0∞) (hG : Measurable G) :
    Measurable (q09_cmax i G) := by
  fin_cases i
  · -- `x ↦ maximal1E (Φ (x 1)) (x 0)`: compose with the coordinate swap
    set Φ : ℝ → ℝ → ℝ≥0∞ := fun t y => G (point y t) with hΦ
    have hΦm : Measurable (Function.uncurry Φ) := by
      change Measurable fun q : ℝ × ℝ => G (m02P (q.2, q.1))
      exact hG.comp (m02P.measurable.comp measurable_swap)
    have hsw : Measurable fun x : Plane => point (x 1) (x 0) := by
      change Measurable fun x : Plane => m02P (x 1, x 0)
      exact m02P.measurable.comp (by fun_prop)
    have h := (m02_joint Φ hΦm).comp hsw
    convert h using 1
    funext x
    simp [q09_cmax, slice, Φ]
  · set Φ : ℝ → ℝ → ℝ≥0∞ := fun t y => G (point t y) with hΦ
    have hΦm : Measurable (Function.uncurry Φ) := by
      change Measurable fun q : ℝ × ℝ => G (m02P (q.1, q.2))
      exact hG.comp m02P.measurable
    convert m02_joint Φ hΦm using 1
    funext x
    simp [q09_cmax, slice, Φ]

/-! ### The one-dimensional weighted maximal bound (from `weighted_maximal_via_measure_maximals`,
`rubio_weight_classes`) -/

lemma q09_E (z : X 1) : m02E1 z = z 0 := rfl

lemma q09_cube_le_max1E (g : ℝ → ℝ≥0∞) (z : X 1) :
    m02CubeMax (fun z => g (m02E1 z)) z ≤ maximal1E g (m02E1 z) := by
  unfold m02CubeMax
  refine iSup_le fun a => iSup_le fun h => iSup_le fun hh => iSup_le fun hx => ?_
  have hset : m02CubeSet a h = m02E1 ⁻¹' Icc (a 0 - h) (a 0 + h) := by
    ext y
    simp only [Set.mem_preimage, m02CubeSet, Set.mem_ofPred_eq, Fin.forall_fin_one, q09_E,
      Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hint : ∫⁻ y in m02CubeSet a h, g (m02E1 y) = ∫⁻ s in Icc (a 0 - h) (a 0 + h), g s := by
    rw [hset, m02_E1_mp.setLIntegral_comp_preimage_emb m02E1.measurableEmbedding]
  have hden : ENNReal.ofReal ((2 * h) ^ 1) = ENNReal.ofReal (a 0 + h - (a 0 - h)) := by
    congr 1; ring
  rw [hint, hden]
  have hx0 := hx 0
  rw [abs_le] at hx0
  exact m02_avg_le_max1E g (m02E1 z) _ _ (by linarith) ⟨by rw [q09_E]; linarith,
    by rw [q09_E]; linarith⟩

lemma q09_ofReal_sq_le (c : ℝ) : ENNReal.ofReal c ^ (2:ℝ) ≤ ENNReal.ofReal (c ^ 2 + 1) := by
  rcases le_or_gt 0 c with hc | hc
  · rw [ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_cast; linarith)
  · rw [ENNReal.ofReal_of_nonpos hc.le, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact bot_le

/-- Squared form of a `weightedNorm` inequality with exponent `2`. -/
lemma q09_sq_of_wn {a b : ℝ≥0∞} (c : ℝ) (h : a ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal c * b ^ (1 / 2 : ℝ)) :
    a ≤ ENNReal.ofReal (c ^ 2 + 1) * b := by
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_inv_rpow (by norm_num)] at h
  exact h.trans (mul_le_mul_left (q09_ofReal_sq_le c) _)

/-- The characteristic used for the weight `w^e`. -/
def q09_K (B e : ℝ) : ℝ := if e = 1 then B else B ^ (-e)

/-- Core one-dimensional weighted maximal bound for real inputs. -/
lemma q09_line_max_core (C₁ : ℝ)
    (hQ1 : ∀ (w : X 1 → ℝ) (K : ℝ) (f : X 1 → ℝ),
      AqWeight 1 2 w K → Measurable f →
      weightedNorm w 2 (cubeMaximal f) ≤
        ENNReal.ofReal (C₁ * K ^ (1 / ((2:ℝ) - 1))) * weightedNorm w 2 (fun x ↦ ENNReal.ofReal |f x|))
    (B e : ℝ) (he : q09_ex e) (w : ℝ → ℝ) (hw : Measurable w) (hpos : ∀ s, 0 < w s)
    (hM : ∀ᵐ s, maximal1E (fun y => ENNReal.ofReal (w y)) s ≤ ENNReal.ofReal (B * w s))
    (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫⁻ s, maximal1E (fun y => ENNReal.ofReal |φ y|) s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) ≤
      ENNReal.ofReal ((C₁ * q09_K B e ^ (1 / ((2:ℝ) - 1))) ^ 2 + 1) *
        ∫⁻ s, ENNReal.ofReal |φ s| ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) := by
  set E := m02E1 with hE
  set W : X 1 → ℝ := fun z => w (E z) with hW
  set Wt : X 1 → ℝ := fun z => w (E z) ^ e with hWt
  set f : X 1 → ℝ := fun z => φ (E z) with hf
  have hWm : Measurable W := hw.comp E.measurable
  have hcube : ∀ᵐ z ∂volume, cubeMaximal W z ≤ ENNReal.ofReal (B * W z) := by
    filter_upwards [m02_E1_mp.quasiMeasurePreserving.ae hM] with z hz
    rw [m02_cubeMaximal_eq]
    have h1 : (fun y => ‖W y‖ₑ) = fun y => ENNReal.ofReal (w (E y)) := by
      funext y; rw [Real.enorm_eq_ofReal (hpos _).le]
    rw [h1]
    exact (q09_cube_le_max1E (fun y => ENNReal.ofReal (w y)) z).trans hz
  have hR := rubio_weight_classes.1 1 W B hWm (Eventually.of_forall fun z => hpos _) hcube
  have hA : AqWeight 1 2 Wt (q09_K B e) := by
    rcases he with rfl | ⟨he1, he2⟩
    · have : Wt = W := by funext z; simp [hWt, hW]
      rw [this]; simpa [q09_K] using hR.2 2 (by norm_num)
    · have hne : e ≠ 1 := by linarith
      have h := hR.1 (-e) 2 (by linarith) (by linarith) (by linarith)
      simp only [neg_neg] at h
      simpa [q09_K, hne] using h
  have hQ := hQ1 Wt (q09_K B e) f hA (hφ.comp E.measurable)
  unfold weightedNorm at hQ
  have hsq := q09_sq_of_wn _ hQ
  calc ∫⁻ s, maximal1E (fun y => ENNReal.ofReal |φ y|) s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e)
      ≤ ∫⁻ s, cubeMaximal f (E.symm s) ^ (2:ℝ) * ENNReal.ofReal (Wt (E.symm s)) := by
        refine lintegral_mono fun s => ?_
        have h1 := m02_max1E_le_cube (fun y => ENNReal.ofReal |φ y|) s
        rw [m02_cubeMaximal_eq]
        have h2 : (fun y => ‖f y‖ₑ) = fun z => ENNReal.ofReal |φ (m02E1 z)| := by
          funext y; rw [Real.enorm_eq_ofReal_abs]
        rw [h2]
        simp only [hWt, MeasurableEquiv.apply_symm_apply]
        gcongr
    _ = ∫⁻ z, cubeMaximal f z ^ (2:ℝ) * ENNReal.ofReal (Wt z) :=
        m02_E1_mp.symm.lintegral_comp_emb E.symm.measurableEmbedding
          (fun z => cubeMaximal f z ^ (2:ℝ) * ENNReal.ofReal (Wt z))
    _ ≤ _ := hsq
    _ = _ := by
        congr 1
        exact m02_E1_mp.lintegral_comp_emb E.measurableEmbedding
          (fun s => ENNReal.ofReal |φ s| ^ (2:ℝ) * ENNReal.ofReal (w s ^ e))

lemma q09_max1E_congr {g g' : ℝ → ℝ≥0∞} (h : g =ᵐ[volume] g') : maximal1E g = maximal1E g' := by
  funext x
  unfold maximal1E
  refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [lintegral_congr_ae (ae_restrict_of_ae h)]

/-- If `∫⁻ g² w < ∞` with `w > 0`, then `g` is a.e. finite. -/
lemma q09_ae_fin {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ≥0∞) (W : α → ℝ)
    (hg : Measurable g) (hW : Measurable W) (hWp : ∀ s, 0 < W s)
    (hI : ∫⁻ s, g s ^ (2:ℝ) * ENNReal.ofReal (W s) ∂μ ≠ ⊤) :
    ∀ᵐ s ∂μ, g s = ENNReal.ofReal |(g s).toReal| := by
  filter_upwards [ae_lt_top ((hg.pow_const _).mul (ENNReal.measurable_ofReal.comp hW)) hI] with s hs
  simp only [Pi.mul_apply, Function.comp_apply] at hs
  have hW0 : ENNReal.ofReal (W s) ≠ 0 := (ENNReal.ofReal_pos.2 (hWp s)).ne'
  have h2 : g s ^ (2:ℝ) ≠ ⊤ := by
    intro h; rw [h, ENNReal.top_mul hW0] at hs; exact lt_irrefl _ hs
  have h3 : g s ≠ ⊤ := by
    intro h; rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at h2; exact h2 rfl
  rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h3]

/-- One-dimensional weighted `L²` bound for `maximal1E`, weights `w` and `w^{-θ}`. -/
lemma q09_line_max : ∃ A : ℝ → ℝ → ℝ, ∀ B e, q09_ex e → 0 < A B e ∧
    ∀ w : ℝ → ℝ, Measurable w → (∀ s, 0 < w s) →
    (∀ᵐ s, maximal1E (fun y => ENNReal.ofReal (w y)) s ≤ ENNReal.ofReal (B * w s)) →
    ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ s, maximal1E g s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) ≤
        ENNReal.ofReal (A B e) * ∫⁻ s, g s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) := by
  obtain ⟨C₁, -, hQ1⟩ := weighted_maximal_via_measure_maximals 1 2 (by norm_num)
  refine ⟨fun B e => (C₁ * q09_K B e ^ (1 / ((2:ℝ) - 1))) ^ 2 + 1, fun B e he => ⟨by positivity,
    fun w hw hpos hM g hg => ?_⟩⟩
  have hWm : Measurable fun s => w s ^ e := hw.pow_const _
  by_cases hI : ∫⁻ s, g s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) = ⊤
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hae := q09_ae_fin g _ hg hWm (fun s => Real.rpow_pos_of_pos (hpos s) _) hI
  have hR : ∫⁻ s, g s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) =
      ∫⁻ s, ENNReal.ofReal |(g s).toReal| ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) :=
    lintegral_congr_ae (hae.mono fun s hs => by simp only; rw [← hs])
  rw [q09_max1E_congr hae, hR]
  exact q09_line_max_core C₁ (hQ1 · · ·) B e he w hw hpos hM _ hg.ennreal_toReal

/-! ### Slices of strong `A₁` weights -/

lemma q09_pt_meas_s (i : Fin 2) (t : ℝ) : Measurable fun s => q09_pt i s t :=
  (q09_pt_meas i).comp measurable_prodMk_left

/-- The closed box with `i`-th side `[a,b]` and other side `[c,d]`. -/
def q09_box (i : Fin 2) (a b c d : ℝ) : Set Plane :=
  {y | ∀ k, y k ∈ Icc ((q09_pt i a c) k) ((q09_pt i b d) k)}

lemma q09_box_mem (i : Fin 2) (a b c d s t : ℝ) :
    q09_pt i s t ∈ q09_box i a b c d ↔ s ∈ Icc a b ∧ t ∈ Icc c d := by
  (fin_cases i <;> simp [q09_box, q09_pt, Fin.forall_fin_two]); tauto

lemma q09_box_meas (i : Fin 2) (a b c d : ℝ) : MeasurableSet (q09_box i a b c d) := by
  have : q09_box i a b c d =
      ⋂ k, (fun y : Plane => y k) ⁻¹' Icc ((q09_pt i a c) k) ((q09_pt i b d) k) := by
    ext y; simp [q09_box]
  rw [this]
  exact MeasurableSet.iInter fun k => measurableSet_Icc.preimage (by fun_prop)

lemma q09_box_int (i : Fin 2) (F : Plane → ℝ≥0∞) (hF : Measurable F) (a b c d : ℝ) :
    ∫⁻ y in q09_box i a b c d, F y = ∫⁻ t in Icc c d, ∫⁻ s in Icc a b, F (q09_pt i s t) := by
  rw [← lintegral_indicator (q09_box_meas i a b c d),
    q09_plane_int i _ (hF.indicator (q09_box_meas i a b c d)), ← lintegral_indicator measurableSet_Icc]
  congr 1; funext t
  by_cases ht : t ∈ Icc c d
  · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Icc]
    congr 1; funext s
    by_cases hs : s ∈ Icc a b
    · rw [indicator_of_mem hs, indicator_of_mem ((q09_box_mem i a b c d s t).2 ⟨hs, ht⟩)]
    · rw [indicator_of_notMem hs,
        indicator_of_notMem fun h => hs ((q09_box_mem i a b c d s t).1 h).1]
  · rw [indicator_of_notMem ht]
    refine (lintegral_congr fun s => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h => ht ((q09_box_mem i a b c d s t).1 h).2) _

lemma q09_box_den (i : Fin 2) (a b c d : ℝ) :
    ((q09_pt i b d) 0 - (q09_pt i a c) 0) * ((q09_pt i b d) 1 - (q09_pt i a c) 1) =
      (b - a) * (d - c) := by
  (fin_cases i <;> simp [q09_pt]); ring

lemma q09_avg_le (i : Fin 2) (u : Plane → ℝ) (x : Plane) (a b c d : ℝ) (hab : a < b)
    (hcd : c < d) (hx : x ∈ q09_box i a b c d) :
    (∫⁻ y in q09_box i a b c d, ENNReal.ofReal |u y|) / ENNReal.ofReal ((b - a) * (d - c)) ≤
      strongMaximal u x := by
  unfold strongMaximal
  have hlt : ∀ k, (q09_pt i a c) k < (q09_pt i b d) k := by
    fin_cases i <;> intro k <;> fin_cases k <;> simp [q09_pt, hab, hcd]
  refine le_iSup_of_le (q09_pt i a c) (le_iSup_of_le (q09_pt i b d) (le_iSup_of_le hlt
    (le_iSup_of_le hx (le_of_eq ?_))))
  rw [q09_box_den]
  rfl

lemma q09_leb (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfi : ∫⁻ y, f y ≠ ⊤) :
    ∀ᵐ τ : ℝ, Tendsto (fun n : ℕ => (∫⁻ y in Icc (τ - 1 / ((n:ℝ) + 1)) (τ + 1 / ((n:ℝ) + 1)), f y) /
      ENNReal.ofReal (2 * (1 / ((n:ℝ) + 1)))) atTop (𝓝 (f τ)) := by
  have hδ : Tendsto (fun n : ℕ => (1:ℝ) / (n + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => ?_⟩
    change (0:ℝ) < 1 / (n + 1); positivity
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_lintegral_div'
    hf hfi] with τ hτ
  have h := hτ.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (volume : Measure ℝ)
    (fun _ => τ) _ hδ (Eventually.of_forall fun n => by
      rw [Metric.mem_closedBall, dist_self]; positivity))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.closedBall_eq_Icc, Real.volume_Icc]
  congr 2; ring

lemma q09_div_aux (X : ℝ≥0∞) (l δ c : ℝ) (hl : 0 < l) (hδ : 0 < δ)
    (h : X / ENNReal.ofReal (l * δ) ≤ ENNReal.ofReal c) : X / ENNReal.ofReal δ ≤ ENNReal.ofReal (l * c) := by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (mul_pos hl hδ)).ne' ENNReal.ofReal_ne_top] at h
  apply ENNReal.div_le_of_le_mul
  calc X ≤ ENNReal.ofReal c * ENNReal.ofReal (l * δ) := h
    _ = ENNReal.ofReal (l * c) * ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul hl.le]; ring

/-- Almost every coordinate slice of a strong `A₁` weight is an `A₁` weight on the line with
the same constant. -/
lemma q09_slice_A1 (i : Fin 2) (u : Plane → ℝ) (B : ℝ) (hu : Measurable u) (hpos : ∀ x, 0 < u x)
    (hM : ∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) :
    ∀ᵐ t, ∀ᵐ s, maximal1E (fun y => ENNReal.ofReal (u (q09_pt i y t))) s ≤
      ENNReal.ofReal (B * u (q09_pt i s t)) := by
  set G := {x : Plane | strongMaximal u x ≤ ENNReal.ofReal (B * u x)} with hGdef
  have hGm : MeasurableSet G :=
    measurableSet_le (m02_strong_measurable u) (ENNReal.measurable_ofReal.comp (hu.const_mul B))
  have hGnull : volume Gᶜ = 0 := ae_iff.1 hM
  -- Fubini for the good set
  have hGsl : ∀ᵐ t, ∀ᵐ s, q09_pt i s t ∈ G := by
    have hIm : Measurable (Gᶜ.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hGm.compl
    have h0 : ∫⁻ x, Gᶜ.indicator (1 : Plane → ℝ≥0∞) x = 0 := by
      rw [lintegral_indicator_one hGm.compl]; exact hGnull
    rw [q09_plane_int i _ hIm, lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
      (f := fun q : ℝ × ℝ => Gᶜ.indicator (1 : Plane → ℝ≥0∞) (q09_pt i q.2 q.1))
      (hIm.comp (q09_pt_meas i)))] at h0
    filter_upwards [h0] with t ht
    have ht' : ∫⁻ s, Gᶜ.indicator (1 : Plane → ℝ≥0∞) (q09_pt i s t) = 0 := ht
    filter_upwards [(lintegral_eq_zero_iff (hIm.comp (q09_pt_meas_s i t))).1 ht'] with s hs
    by_contra hn
    have : Gᶜ.indicator (1 : Plane → ℝ≥0∞) (q09_pt i s t) = 1 := indicator_of_mem hn _
    simp only [Function.comp_apply, Pi.zero_apply] at hs
    rw [hs] at this
    exact zero_ne_one this
  -- slice integrals
  set H : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a b t => ∫⁻ y in Icc a b, ENNReal.ofReal (u (q09_pt i y t))
    with hHdef
  have hum : Measurable fun x => ENNReal.ofReal (u x) := ENNReal.measurable_ofReal.comp hu
  have hHm : ∀ a b, Measurable (H a b) := fun a b =>
    Measurable.lintegral_prod_right' (ν := volume.restrict (Icc a b))
      (f := fun q : ℝ × ℝ => ENNReal.ofReal (u (q09_pt i q.2 q.1))) (hum.comp (q09_pt_meas i))
  have hbox : ∀ a b c d, ∫⁻ y in q09_box i a b c d, ENNReal.ofReal |u y| =
      ∫⁻ t in Icc c d, H a b t := by
    intro a b c d
    rw [q09_box_int i (fun y => ENNReal.ofReal |u y|) (ENNReal.measurable_ofReal.comp hu.abs)]
    simp only [hHdef, abs_of_pos (hpos _)]
  have hfin : ∀ a b c d, a < b → c < d → ∫⁻ t in Icc c d, H a b t ≠ ⊤ := by
    intro a b c d hab hcd
    rw [← hbox]
    have hvol : volume (q09_box i a b c d) ≠ 0 := by
      have h1 := q09_box_int i 1 measurable_one a b c d
      simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, one_mul, Real.volume_Icc] at h1
      rw [h1]
      refine mul_ne_zero ?_ ?_ <;> exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    obtain ⟨x, hxB, hxG⟩ : (q09_box i a b c d ∩ G).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      apply hvol
      refine measure_mono_null (show q09_box i a b c d ⊆ Gᶜ from fun x hx hxG => ?_) hGnull
      have : x ∈ q09_box i a b c d ∩ G := ⟨hx, hxG⟩
      rw [h] at this; exact this
    have h1 := (q09_avg_le i u x a b c d hab hcd hxB).trans hxG
    intro htop
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1
  -- Lebesgue points
  have hleb : ∀ᵐ t : ℝ, ∀ q : ℚ × ℚ × ℕ, (q.1 : ℝ) < q.2.1 →
      Tendsto (fun n : ℕ => (∫⁻ y in Icc (t - 1 / ((n:ℝ) + 1)) (t + 1 / ((n:ℝ) + 1)),
        (Icc (-((q.2.2 : ℝ) + 1)) ((q.2.2 : ℝ) + 1)).indicator (H q.1 q.2.1) y) /
          ENNReal.ofReal (2 * (1 / ((n:ℝ) + 1)))) atTop
        (𝓝 ((Icc (-((q.2.2 : ℝ) + 1)) ((q.2.2 : ℝ) + 1)).indicator (H q.1 q.2.1) t)) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q.1 : ℝ) < q.2.1
    · have hfi : ∫⁻ y, (Icc (-((q.2.2 : ℝ) + 1)) ((q.2.2 : ℝ) + 1)).indicator (H q.1 q.2.1) y ≠ ⊤ := by
        rw [lintegral_indicator measurableSet_Icc]
        exact hfin _ _ _ _ hq (by linarith)
      filter_upwards [q09_leb _ ((hHm _ _).indicator measurableSet_Icc) hfi] with t ht _
      exact ht
    · exact ae_of_all _ fun t h => absurd h hq
  filter_upwards [hleb, hGsl] with t hleb hGs
  filter_upwards [hGs] with s hsG
  set c := B * u (q09_pt i s t) with hc
  -- rational intervals
  have hrat : ∀ a b : ℚ, (a : ℝ) < b → s ∈ Icc (a : ℝ) b →
      H a b t ≤ ENNReal.ofReal ((b - a) * c) := by
    intro a b hab hs
    obtain ⟨R, hR⟩ := exists_nat_gt |t|
    have hT := hleb (a, b, R) hab
    have htR : ∀ y, |y - t| ≤ 1 → y ∈ Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1) := by
      intro y hy
      rw [abs_le] at hy
      have := abs_lt.1 hR
      constructor <;> linarith
    have hval : (Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1)).indicator (H a b) t = H a b t :=
      indicator_of_mem (htR t (by simp)) _
    rw [← hval]
    refine le_of_tendsto' hT fun n => ?_
    have hδ : (0:ℝ) < 1 / (n + 1) := by positivity
    have hδ1 : (1:ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hcongr : ∫⁻ y in Icc (t - 1 / (n + 1)) (t + 1 / (n + 1)),
        (Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1)).indicator (H a b) y =
        ∫⁻ y in Icc (t - 1 / (n + 1)) (t + 1 / (n + 1)), H a b y := by
      refine setLIntegral_congr_fun measurableSet_Icc fun y hy => indicator_of_mem (htR y ?_) _
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    rw [hcongr]
    have hx : q09_pt i s t ∈ q09_box i a b (t - 1 / (n + 1)) (t + 1 / (n + 1)) :=
      (q09_box_mem i _ _ _ _ s t).2 ⟨hs, by constructor <;> linarith⟩
    have h1 := (q09_avg_le i u _ _ _ _ _ hab (by linarith) hx).trans hsG
    rw [hbox] at h1
    have e : (t + 1 / (↑n + 1) - (t - 1 / (↑n + 1))) = 2 * (1 / (n + 1)) := by ring
    rw [e] at h1
    exact q09_div_aux _ _ _ _ (by linarith) (by positivity) h1
  -- arbitrary intervals
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hs => ?_
  have key : ∀ ε > 0, H a b t ≤ ENNReal.ofReal ((b - a + 2 * ε) * c) := by
    intro ε hε
    obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (show a - ε < a by linarith)
    obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show b < b + ε by linarith)
    have hsub : Icc a b ⊆ Icc (a' : ℝ) b' := Icc_subset_Icc ha2.le hb1.le
    calc H a b t ≤ H a' b' t := lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal ((b' - a') * c) :=
          hrat a' b' (by linarith) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      _ ≤ ENNReal.ofReal ((b - a + 2 * ε) * c) := by
          rcases le_or_gt 0 c with hc0 | hc0
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hc0)
          · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hc0.le)]
            exact bot_le
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ((b - a + 2 * ε) * c)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((b - a) * c))) := by
    have hc0 : Continuous fun ε : ℝ => ENNReal.ofReal ((b - a + 2 * ε) * c) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h : Tendsto (fun ε : ℝ => ENNReal.ofReal ((b - a + 2 * ε) * c)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((b - a + 2 * 0) * c))) :=
      (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [mul_zero, add_zero] at h
  have hH : H a b t ≤ ENNReal.ofReal ((b - a) * c) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  apply ENNReal.div_le_of_le_mul
  rwa [← ENNReal.ofReal_mul' (by linarith : (0:ℝ) ≤ b - a), mul_comm]

/-- Weighted `L²` bound for `M^{(i)}` on the plane, weights `u` and `u^{-θ}`. -/
lemma q09_plane_max : ∃ A : ℝ → ℝ → ℝ, ∀ B e, q09_ex e → 0 < A B e ∧
    ∀ (i : Fin 2) (u : Plane → ℝ), Measurable u → (∀ x, 0 < u x) →
    (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) →
    ∀ G : Plane → ℝ≥0∞, Measurable G →
      ∫⁻ x, q09_cmax i G x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) ≤
        ENNReal.ofReal (A B e) * ∫⁻ x, G x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) := by
  obtain ⟨A, hA⟩ := q09_line_max
  refine ⟨A, fun B e he => ⟨(hA B e he).1, fun i u hu hpos hM G hG => ?_⟩⟩
  have hwm : Measurable fun x => ENNReal.ofReal (u x ^ e) :=
    ENNReal.measurable_ofReal.comp (hu.pow_const _)
  refine q09_fubini i (fun x => q09_cmax i G x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e))
    (fun x => G x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e)) (((q09_cmax_meas i G hG).pow_const _).mul hwm)
    ((hG.pow_const _).mul hwm) _ ?_
  filter_upwards [q09_slice_A1 i u B hu hpos hM] with t ht
  simp only [q09_cmax_pt]
  exact (hA B e he).2 (fun s => u (q09_pt i s t)) (hu.comp (q09_pt_meas_s i t)) (fun s => hpos _)
    ht _ (hG.comp (q09_pt_meas_s i t))

lemma q09_sqFun_ne_top {α : Type*} {n : ℕ} (F : Fin n → α → ℝ≥0∞) (x : α)
    (h : sqFun F x ≠ ⊤) (j : Fin n) : F j x ≠ ⊤ := by
  intro hj
  apply h
  unfold sqFun
  have : ∑ k, F k x ^ (2:ℝ) = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = F j x ^ (2:ℝ) := by rw [hj, ENNReal.top_rpow_of_pos (by norm_num)]
      _ ≤ ∑ k, F k x ^ (2:ℝ) :=
        Finset.single_le_sum (f := fun k => F k x ^ (2:ℝ)) (fun k _ => bot_le) (Finset.mem_univ j)
  rw [this, ENNReal.top_rpow_of_pos (by norm_num)]

/-- Replace an `L^p`-finite family by an everywhere finite a.e.-equal family. -/
lemma q09_finite_version {n : ℕ} (p : ℝ) (hp : 0 < p) (G : Fin n → Plane → ℝ≥0∞)
    (hG : ∀ j, Measurable (G j)) (hN : nonnegativeLpNorm volume p (sqFun G) ≠ ⊤) :
    ∀ j, G j =ᵐ[volume] fun x => ENNReal.ofReal (G j x).toReal := by
  have hI : ∫⁻ x, sqFun G x ^ p ≠ ⊤ := by
    intro h; apply hN; unfold nonnegativeLpNorm; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  have hae := ae_lt_top ((q09_sqFun_meas hG).pow_const p) hI
  intro j
  filter_upwards [hae] with x hx
  have h1 : sqFun G x ≠ ⊤ := by
    intro h; rw [h, ENNReal.top_rpow_of_pos hp] at hx; exact lt_irrefl _ hx
  rw [ENNReal.ofReal_toReal (q09_sqFun_ne_top G x h1 j)]

/-- The vector-valued bound for `M^{(i)}` on arbitrary measurable `ENNReal` inputs. -/
lemma q09_vec_max (p : ℝ) (hp : 1 < p) : ∃ C > 0, ∀ (i : Fin 2) (n : ℕ)
    (G : Fin n → Plane → ℝ≥0∞), (∀ j, Measurable (G j)) →
    nonnegativeLpNorm volume p (sqFun fun j => q09_cmax i (G j)) ≤
      ENNReal.ofReal C * nonnegativeLpNorm volume p (sqFun G) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA⟩ := q09_plane_max
  obtain ⟨C, hC, hV⟩ := q09_vec p hp A
  refine ⟨C, hC, fun i n G hG => ?_⟩
  by_cases hN : nonnegativeLpNorm volume p (sqFun G) = ⊤
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']; exact le_top
  have hae := q09_finite_version p hp0 G hG hN
  set G' : Fin n → Plane → ℝ≥0∞ := fun j x => ENNReal.ofReal (G j x).toReal with hG'
  have hsq : sqFun G' =ᵐ[volume] sqFun G := by
    filter_upwards [ae_all_iff.2 hae] with x hx
    unfold sqFun; simp only [hG', ← hx]
  have hnorm : nonnegativeLpNorm volume p (sqFun G') = nonnegativeLpNorm volume p (sqFun G) :=
    le_antisymm (q09_norm_mono_ae _ hp0 (hsq.mono fun x hx => hx.le))
      (q09_norm_mono_ae _ hp0 (hsq.mono fun x hx => hx.ge))
  rw [← hnorm]
  refine hV n _ G' (fun j => q09_cmax_meas i _ (hG j)) (fun j => (hG j).ennreal_toReal.ennreal_ofReal)
    (fun j x => ENNReal.ofReal_ne_top) fun u B hu hpos hM e he j => ?_
  have hR : ∫⁻ x, G' j x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) =
      ∫⁻ x, G j x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) :=
    lintegral_congr_ae ((hae j).mono fun x hx => by simp only [hG'] at hx ⊢; rw [← hx])
  rw [hR]
  exact (hA B e he).2 i u hu hpos hM (G j) (hG j)

/-! ### The coordinate Carleson operators -/

lemma q09_pt_affine (i : Fin 2) (t : ℝ) : (fun s => q09_pt i s t) =
    fun s => s • q09_pt i 1 0 + q09_pt i 0 t := by
  funext s
  ext k
  fin_cases i <;> fin_cases k <;> simp [q09_pt, point]

/-- Slices of a Schwartz function on the plane are Schwartz functions on the line. -/
lemma q09_slice_schwartz (f : SchwartzMap Plane ℂ) (i : Fin 2) (t : ℝ) :
    ∃ φ : SchwartzMap ℝ ℂ, ∀ y, φ y = f (q09_pt i y t) := by
  have hg : Function.HasTemperateGrowth (fun s : ℝ => s • q09_pt i 1 0 + q09_pt i 0 t) := by
    fun_prop
  have ha : AntilipschitzWith 1 (fun s : ℝ => s • q09_pt i 1 0 + q09_pt i 0 t) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have e := congrFun (q09_pt_affine i t)
    rw [← e x, ← e y, NNReal.coe_one, one_mul]
    have h := PiLp.dist_apply_le (q09_pt i x t) (q09_pt i y t) i
    rwa [q09_pt_i, q09_pt_i] at h
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℝ hg ha f, fun y => ?_⟩
  simp [← q09_pt_affine]

/-- The sign function is continuous away from zero. -/
lemma q09_realSign_contAt {a : ℝ} (ha : a ≠ 0) : ContinuousAt realSign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · have e : (fun _ : ℝ => (-1 : ℝ)) =ᶠ[𝓝 a] realSign := by
      filter_upwards [Iio_mem_nhds h] with y hy
      have hy' : y < 0 := hy
      simp [realSign, hy', not_lt.2 hy'.le]
    exact continuousAt_const.congr e
  · have e : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 a] realSign := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      have hy' : 0 < y := hy
      simp [realSign, hy']
    exact continuousAt_const.congr e

lemma q09_mult_tau_cont (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    Continuous fun τ => multiplier1 (hilbertSymbol τ) g x := by
  have hG : fourier1 g = ⇑(𝓕 g : SchwartzMap ℝ ℂ) := by
    rw [l10_fourier1_eq, SchwartzMap.fourier_coe]
  unfold multiplier1 inverse1
  rw [hG]
  refine continuous_iff_continuousAt.2 fun τ0 => continuousAt_of_dominated
    (bound := fun ξ => ‖(𝓕 g : SchwartzMap ℝ ℂ) ξ‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun τ => (((Hunt.h12_hilbert_meas τ).mul (𝓕 g).continuous.measurable).mul
      ((continuous_character.comp (by fun_prop)).measurable)).aestronglyMeasurable
  · refine Eventually.of_forall fun τ => ae_of_all _ fun ξ => ?_
    rw [norm_mul, norm_mul, norm_character, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (Hunt.h12_norm_hilbert τ ξ)
  · exact (𝓕 g).integrable.norm
  · have hne : ∀ᵐ ξ ∂volume, ξ ≠ τ0 := by simp [ae_iff]
    filter_upwards [hne] with ξ hξ
    refine ContinuousAt.mul (ContinuousAt.mul ?_ continuousAt_const) continuousAt_const
    unfold hilbertSymbol
    exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      ((q09_realSign_contAt (sub_ne_zero.2 hξ)).comp (continuousAt_const.sub continuousAt_id)))

lemma q09_iSup_rat (h : ℝ → ℝ≥0∞) (hc : Continuous h) : ⨆ τ, h τ = ⨆ q : ℚ, h q := by
  refine le_antisymm (iSup_le fun τ => ?_) (iSup_le fun q => le_iSup h (q:ℝ))
  have hcl : IsClosed {τ | h τ ≤ ⨆ q : ℚ, h q} := isClosed_le hc continuous_const
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {τ | h τ ≤ ⨆ q : ℚ, h q} := by
    rintro _ ⟨q, rfl⟩; exact le_iSup (fun q : ℚ => h q) q
  exact hcl.closure_subset_iff.2 hsub (Rat.denseRange_cast τ)

lemma q09_point_cont : Continuous fun p : ℝ × ℝ => point p.1 p.2 := by
  unfold point
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k <;> simp <;> fun_prop

lemma q09_slice_cont (i : Fin 2) : Continuous fun z : Plane × ℝ => slice i z.1 z.2 := by
  fin_cases i
  · simp only [slice, Fin.zero_eta, Fin.isValue, ite_true]
    have h : Continuous fun z : Plane × ℝ => (z.2, z.1 1) := by fun_prop
    exact q09_point_cont.comp h
  · simp only [slice, Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    have h : Continuous fun z : Plane × ℝ => (z.1 0, z.2) := by fun_prop
    exact q09_point_cont.comp h

lemma q09_slice_eq (i : Fin 2) (x : Plane) : ∃ t, ∀ y, slice i x y = q09_pt i y t := by
  fin_cases i
  · exact ⟨x 1, fun y => by simp [slice, q09_pt]⟩
  · exact ⟨x 0, fun y => by simp [slice, q09_pt]⟩

/-- Measurability of the coordinate Carleson operator of a Schwartz function: for fixed `x`,
`τ ↦ multiplier1 (hilbertSymbol τ) g x` is continuous, so the supremum is over rational `τ`. -/
lemma q09_carl_meas (i : Fin 2) (f : SchwartzMap Plane ℂ) : Measurable (coordCarleson i f) := by
  have hrep : ∀ x, coordCarleson i f x = ⨆ q : ℚ,
      ENNReal.ofReal ‖multiplier1 (hilbertSymbol q) (fun y => f (slice i x y)) (x i)‖ := by
    intro x
    obtain ⟨t, ht⟩ := q09_slice_eq i x
    obtain ⟨φ, hφ⟩ := q09_slice_schwartz f i t
    have e : (fun y => f (slice i x y)) = ⇑φ := funext fun y => by rw [hφ, ht]
    unfold coordCarleson carleson1
    rw [e]
    exact q09_iSup_rat _ (ENNReal.continuous_ofReal.comp (q09_mult_tau_cont φ (x i)).norm)
  rw [funext hrep]
  refine Measurable.iSup fun q => ENNReal.measurable_ofReal.comp (Measurable.norm ?_)
  unfold multiplier1 inverse1 fourier1
  refine StronglyMeasurable.measurable ?_
  have hin : StronglyMeasurable fun p : Plane × ℝ => ∫ y, f (slice i p.1 y) * character (-y * p.2) :=
    StronglyMeasurable.integral_prod_right
      (f := fun (p : Plane × ℝ) y => f (slice i p.1 y) * character (-y * p.2))
      (Continuous.stronglyMeasurable ((f.continuous.comp ((q09_slice_cont i).comp
        (continuous_fst.fst.prodMk continuous_snd))).mul
        (continuous_character.comp (continuous_snd.neg.mul continuous_fst.snd))))
  refine StronglyMeasurable.integral_prod_right
    (f := fun x ξ => hilbertSymbol q ξ * (∫ y, f (slice i x y) * character (-y * ξ)) *
      character (x i * ξ)) ?_
  exact ((((Hunt.h12_hilbert_meas q).comp measurable_snd).stronglyMeasurable.mul hin).mul
    (Continuous.stronglyMeasurable (continuous_character.comp
      (((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul continuous_snd))))

abbrev q09l_L2 := Lp ℂ 2 (volume : Measure ℝ)

lemma q09l_memLp_mul (F : q09l_L2) : MemLp (fun ξ => hilbertSymbol 0 ξ * F ξ) 2 volume :=
  (Lp.memLp F).of_le (((Hunt.h12_hilbert_meas 0).aestronglyMeasurable).mul (Lp.aestronglyMeasurable F))
    (ae_of_all _ fun ξ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (Hunt.h12_norm_hilbert 0 ξ))

def q09l_Mlin : q09l_L2 →ₗ[ℂ] q09l_L2 where
  toFun F := (q09l_memLp_mul F).toLp _
  map_add' F G := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (q09l_memLp_mul (F+G)),
      Lp.coeFn_add ((q09l_memLp_mul F).toLp _) ((q09l_memLp_mul G).toLp _),
      MemLp.coeFn_toLp (q09l_memLp_mul F), MemLp.coeFn_toLp (q09l_memLp_mul G),
      Lp.coeFn_add F G] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c F := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (q09l_memLp_mul (c • F)),
      Lp.coeFn_smul c ((q09l_memLp_mul F).toLp _),
      MemLp.coeFn_toLp (q09l_memLp_mul F), Lp.coeFn_smul c F] with ξ h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

def q09l_M : q09l_L2 →L[ℂ] q09l_L2 :=
  q09l_Mlin.mkContinuous 1 fun F => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [MemLp.coeFn_toLp (q09l_memLp_mul F)] with ξ h1
    show ‖((q09l_memLp_mul F).toLp _ : ℝ → ℂ) ξ‖ ≤ _
    rw [h1, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Hunt.h12_norm_hilbert 0 ξ)

lemma q09l_M_ae (F : q09l_L2) : (q09l_M F : ℝ → ℂ) =ᵐ[volume] fun ξ => hilbertSymbol 0 ξ * F ξ :=
  MemLp.coeFn_toLp (q09l_memLp_mul F)

lemma q09l_M_norm (F : q09l_L2) : ‖q09l_M F‖ ≤ ‖F‖ := by
  refine (q09l_M.le_opNorm F).trans ?_
  have : ‖q09l_M‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖q09l_M‖ * ‖F‖ ≤ 1 * ‖F‖ := by gcongr
    _ = ‖F‖ := one_mul _

/-- The L² Hilbert transform with multiplier `i sgn ξ`. -/
def q09l_T (F : q09l_L2) : q09l_L2 := 𝓕⁻ (q09l_M (𝓕 F))

lemma q09l_T_add (F G : q09l_L2) (c : ℂ) : q09l_T (F + c • G) = q09l_T F + c • q09l_T G := by
  unfold q09l_T
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, map_add, map_smul,
    FourierInvAdd.fourierInv_add, FourierInvSMul.fourierInv_smul]

lemma q09l_T_norm (F : q09l_L2) : ‖q09l_T F‖ ≤ ‖F‖ := by
  unfold q09l_T
  have h1 : ‖𝓕⁻ (q09l_M (𝓕 F))‖ = ‖q09l_M (𝓕 F)‖ := by
    rw [← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  rw [h1]
  exact (q09l_M_norm _).trans (Lp.norm_fourier_eq F).le

/-- The Hilbert transform (multiplier `i sgn ξ`) of an `L²` function, as a function. -/
def q09l_H (g : ℝ → ℂ) : ℝ → ℂ :=
  if hg : MemLp g 2 volume then ⇑(q09l_T (hg.toLp g)) else 0

lemma q09l_H_eq {g : ℝ → ℂ} (hg : MemLp g 2 volume) : q09l_H g = ⇑(q09l_T (hg.toLp g)) :=
  by rw [q09l_H, dite_eq_left hg]

lemma q09l_H_lin {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (c : ℂ) :
    q09l_H (fun y => f y + c * g y) =ᵐ[volume] fun x => q09l_H f x + c * q09l_H g x := by
  have hs : MemLp (fun y => f y + c * g y) 2 volume := hf.add (hg.const_smul c)
  rw [q09l_H_eq hs, q09l_H_eq hf, q09l_H_eq hg]
  have : hs.toLp _ = hf.toLp f + c • hg.toLp g := by
    rw [Lp.ext_iff]
    filter_upwards [hs.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (c • hg.toLp g),
      Lp.coeFn_smul c (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  rw [this, q09l_T_add]
  filter_upwards [Lp.coeFn_add (q09l_T (hf.toLp f)) (c • q09l_T (hg.toLp g)),
    Lp.coeFn_smul c (q09l_T (hg.toLp g))] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]

lemma q09l_H_memLp (g : ℝ → ℂ) : MemLp (q09l_H g) 2 volume := by
  unfold q09l_H
  split_ifs with hg
  · exact Lp.memLp _
  · exact MemLp.zero

lemma q09l_H_eLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    eLpNorm (q09l_H g) 2 volume ≤ eLpNorm g 2 volume := by
  rw [q09l_H_eq hg, ← Lp.enorm_def, ← eLpNorm_congr_ae hg.coeFn_toLp, ← Lp.enorm_def]
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (q09l_T_norm (hg.toLp g))

/-- Fubini for a unimodular continuous kernel. -/
lemma q09l_dual (k : ℝ → ℝ → ℂ) (hk : Continuous (Function.uncurry k)) (hk1 : ∀ x ξ, ‖k x ξ‖ = 1)
    (h ψ : ℝ → ℂ) (hh : Integrable h) (hψ : Integrable ψ) :
    ∫ x, ψ x * (∫ ξ, h ξ * k x ξ) = ∫ ξ, h ξ * (∫ x, ψ x * k x ξ) := by
  have hint : Integrable (Function.uncurry fun x ξ => ψ x * (h ξ * k x ξ)) (volume.prod volume) := by
    refine Integrable.mono' (hψ.norm.mul_prod hh.norm) ?_ (ae_of_all _ fun p => ?_)
    · exact (hψ.1.comp_fst).mul ((hh.1.comp_snd).mul hk.aestronglyMeasurable)
    · simp [Function.uncurry, hk1]
  calc ∫ x, ψ x * (∫ ξ, h ξ * k x ξ) = ∫ x, ∫ ξ, ψ x * (h ξ * k x ξ) := by
        congr 1; funext x; rw [integral_const_mul]
    _ = ∫ ξ, ∫ x, ψ x * (h ξ * k x ξ) := integral_integral_swap hint
    _ = ∫ ξ, h ξ * (∫ x, ψ x * k x ξ) := by
        congr 1; funext ξ; rw [← integral_const_mul]; congr 1; funext x; ring

lemma q09l_conj_fourier (g : ℝ → ℝ) (ξ : ℝ) :
    conj (fourier1 (fun x => (g x : ℂ)) ξ) = inverse1 (fun x => (g x : ℂ)) ξ := by
  unfold fourier1 inverse1
  rw [← integral_conj]
  congr 1; funext x
  rw [map_mul, Complex.conj_ofReal, l10_char_conj]; ring_nf

lemma q09l_conj_inverse (g : ℝ → ℝ) (ξ : ℝ) :
    conj (inverse1 (fun x => (g x : ℂ)) ξ) = fourier1 (fun x => (g x : ℂ)) ξ := by
  rw [← q09l_conj_fourier, Complex.conj_conj]

/-- Schwartz map attached to a real smooth compactly supported function. -/
def q09l_S (g : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) : SchwartzMap ℝ ℂ :=
  (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)

lemma q09l_S_apply (g : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) (x : ℝ) :
    q09l_S g hg hgc x = (g x : ℂ) := rfl

lemma q09l_inner_eq (g : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) (F : q09l_L2) :
    inner ℂ ((q09l_S g hg hgc).toLp 2) F = ∫ x, g x • F x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(q09l_S g hg hgc).coeFn_toLp 2] with x hx
  rw [hx, q09l_S_apply, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

lemma q09l_cont {g : ℝ → ℂ} (hg : Integrable g) (c : ℝ) :
    Continuous (fun x => ∫ ξ, g ξ * character (c * (x * ξ))) := by
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖) (fun x => ?_) (fun x => ?_)
    hg.norm (ae_of_all _ fun ξ => ?_)
  · exact hg.aestronglyMeasurable.mul
      (continuous_character.comp (continuous_const.mul (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact ae_of_all _ fun ξ => by rw [norm_mul, norm_character, mul_one]
  · exact continuous_const.mul (continuous_character.comp (continuous_const.mul (continuous_id.mul continuous_const)))

lemma q09l_inverse1_eq (h : ℝ → ℂ) : inverse1 h = fun x => ∫ ξ, h ξ * character (1 * (x * ξ)) := by
  funext x; unfold inverse1; simp only [one_mul]

lemma q09l_fourier1_eq (h : ℝ → ℂ) : fourier1 h = fun x => ∫ ξ, h ξ * character ((-1) * (x * ξ)) := by
  funext x; unfold fourier1; congr 1; funext ξ; ring_nf

lemma q09l_inv_ae {h : ℝ → ℂ} (hh1 : Integrable h) (hh2 : MemLp h 2 volume) :
    ((𝓕⁻ (hh2.toLp h) : q09l_L2) : ℝ → ℂ) =ᵐ[volume] inverse1 h := by
  have hc : Continuous (inverse1 h) := by rw [q09l_inverse1_eq]; exact q09l_cont hh1 1
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable ?_
  intro g hg hgc
  rw [← q09l_inner_eq g hg hgc, ← Lp.inner_fourier_eq, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.toLp_fourier_eq, L2.inner_def]
  set Ψ := q09l_S g hg hgc
  have hΨ : (Ψ : ℝ → ℂ) = fun x => (g x : ℂ) := rfl
  calc ∫ a, inner ℂ (((𝓕 Ψ).toLp 2 volume : q09l_L2) a) ((hh2.toLp h : q09l_L2) a)
      = ∫ ξ, h ξ * inverse1 (fun x => (g x : ℂ)) ξ := by
        refine integral_congr_ae ?_
        filter_upwards [(𝓕 Ψ).coeFn_toLp 2, hh2.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, RCLike.inner_apply, SchwartzMap.fourier_coe, hΨ, ← l10_fourier1_eq,
          q09l_conj_fourier, mul_comm]
    _ = ∫ x, (g x : ℂ) * inverse1 h x := by
        have hd := q09l_dual (fun x ξ => character (x * ξ)) (continuous_character.comp continuous_mul)
          (fun x ξ => norm_character _) h (fun x => (g x : ℂ)) hh1 (by rw [← hΨ]; exact Ψ.integrable)
        unfold inverse1
        rw [hd]; congr 1; funext ξ; congr 2; funext x; rw [mul_comm ξ x]
    _ = ∫ x, g x • inverse1 h x := by simp only [Complex.real_smul]

lemma q09l_fwd_ae {h : ℝ → ℂ} (hh1 : Integrable h) (hh2 : MemLp h 2 volume) :
    ((𝓕 (hh2.toLp h) : q09l_L2) : ℝ → ℂ) =ᵐ[volume] fourier1 h := by
  have hc : Continuous (fourier1 h) := by rw [q09l_fourier1_eq]; exact q09l_cont hh1 (-1)
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable ?_
  intro g hg hgc
  set Ψ := q09l_S g hg hgc
  have hΨ : (Ψ : ℝ → ℂ) = fun x => (g x : ℂ) := rfl
  have e1 : (Ψ.toLp 2 : q09l_L2) = 𝓕 (𝓕⁻ (Ψ.toLp 2 : q09l_L2)) :=
    (FourierTransform.fourier_fourierInv_eq _).symm
  rw [← q09l_inner_eq g hg hgc, e1, Lp.inner_fourier_eq, SchwartzMap.toLp_fourierInv_eq, L2.inner_def]
  calc ∫ a, inner ℂ (((𝓕⁻ Ψ).toLp 2 volume : q09l_L2) a) ((hh2.toLp h : q09l_L2) a)
      = ∫ ξ, h ξ * fourier1 (fun x => (g x : ℂ)) ξ := by
        refine integral_congr_ae ?_
        filter_upwards [(𝓕⁻ Ψ).coeFn_toLp 2, hh2.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, RCLike.inner_apply, SchwartzMap.fourierInv_coe, hΨ, ← l10_inverse1_eq,
          q09l_conj_inverse, mul_comm]
    _ = ∫ x, (g x : ℂ) * fourier1 h x := by
        have hd := q09l_dual (fun x ξ => character (-ξ * x)) (continuous_character.comp (by fun_prop))
          (fun x ξ => norm_character _) h (fun x => (g x : ℂ)) hh1 (by rw [← hΨ]; exact Ψ.integrable)
        unfold fourier1
        refine Eq.trans ?_ hd.symm; congr 1; funext ξ; congr 2; funext x; ring_nf
    _ = ∫ x, g x • fourier1 h x := by simp only [Complex.real_smul]

/-- On nice inputs the L² Hilbert transform is the multiplier operator `multiplier1`. -/
lemma q09l_H_mult {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2 volume)
    (hg3 : Integrable (fourier1 g)) :
    q09l_H g =ᵐ[volume] multiplier1 (hilbertSymbol 0) g := by
  rw [q09l_H_eq hg2]
  unfold q09l_T
  set F : q09l_L2 := 𝓕 (hg2.toLp g)
  set h : ℝ → ℂ := fun ξ => hilbertSymbol 0 ξ * fourier1 g ξ with hh
  have hFe : (q09l_M F : ℝ → ℂ) =ᵐ[volume] h := by
    filter_upwards [q09l_M_ae F, q09l_fwd_ae hg1 hg2] with ξ h1 h2
    rw [h1, h2]
  have hm : MemLp h 2 volume := (Lp.memLp (q09l_M F)).ae_eq hFe
  have hi : Integrable h :=
    Hunt.h12_int_bdd hg3 (Hunt.h12_hilbert_meas 0).aestronglyMeasurable (Hunt.h12_norm_hilbert 0)
  have e : q09l_M F = hm.toLp h := by
    rw [Lp.ext_iff]; exact hFe.trans hm.coeFn_toLp.symm
  rw [e]
  exact q09l_inv_ae hi hm

lemma q09l_fourier_mod (g : ℝ → ℂ) (τ ξ : ℝ) :
    fourier1 (fun y => character (-(τ * y)) * g y) ξ = fourier1 g (ξ + τ) := by
  unfold fourier1
  congr 1; funext y
  rw [show -y * (ξ + τ) = -(τ * y) + -y * ξ by ring, character_add]; ring

lemma q09l_mult_mod (g : ℝ → ℂ) (τ x : ℝ) :
    multiplier1 (hilbertSymbol 0) (fun y => character (-(τ * y)) * g y) x =
      character (-(τ * x)) * multiplier1 (hilbertSymbol τ) g x := by
  unfold multiplier1 inverse1
  simp_rw [q09l_fourier_mod]
  rw [← integral_sub_right_eq_self _ τ, ← integral_const_mul]
  congr 1; funext η
  rw [sub_add_cancel, show x * η = x * (η - τ) + τ * x by ring, character_add,
    show -(τ * x) = -(τ * x) by rfl]
  have h1 : hilbertSymbol 0 (η - τ) = hilbertSymbol τ η := by simp [hilbertSymbol]
  have h2 : character (-(τ * x)) * character (τ * x) = 1 := by
    rw [← character_add, neg_add_cancel]; simp [character]
  rw [h1]
  linear_combination (hilbertSymbol τ η * fourier1 g η * character (x * (η - τ))) * h2.symm

lemma q09l_mod_props {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2 volume)
    (hg3 : Integrable (fourier1 g)) (τ : ℝ) :
    Integrable (fun y => character (-(τ * y)) * g y) ∧
    MemLp (fun y => character (-(τ * y)) * g y) 2 volume ∧
    Integrable (fourier1 (fun y => character (-(τ * y)) * g y)) := by
  have hm : AEStronglyMeasurable (fun y => character (-(τ * y))) volume :=
    (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  have hn : ∀ y, ‖character (-(τ * y)) * g y‖ = ‖g y‖ := fun y => by
    rw [norm_mul, norm_character, one_mul]
  refine ⟨Integrable.mono hg1 (hm.mul hg1.aestronglyMeasurable) (ae_of_all _ fun y => (hn y).le),
    hg2.of_le (hm.mul hg2.aestronglyMeasurable) (ae_of_all _ fun y => (hn y).le), ?_⟩
  have : fourier1 (fun y => character (-(τ * y)) * g y) = fun ξ => fourier1 g (ξ + τ) :=
    funext fun ξ => q09l_fourier_mod g τ ξ
  rw [this]; exact hg3.comp_add_right τ

lemma q09l_H_mod {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2 volume)
    (hg3 : Integrable (fourier1 g)) (τ : ℝ) :
    q09l_H (fun y => character (-(τ * y)) * g y) =ᵐ[volume]
      fun x => character (-(τ * x)) * multiplier1 (hilbertSymbol τ) g x := by
  obtain ⟨h1, h2, h3⟩ := q09l_mod_props hg1 hg2 hg3 τ
  filter_upwards [q09l_H_mult h1 h2 h3] with x hx
  rw [hx, q09l_mult_mod]

lemma q09l_char_exp (t ξ : ℝ) :
    character (t * ξ) = Complex.exp ((2 * Real.pi * t * Complex.I) * ξ) := by
  unfold character; congr 1; push_cast; ring

lemma q09l_hilb_ii (t : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun ξ => hilbertSymbol 0 ξ * character (t * ξ)) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' ?_ (ae_of_all _ fun ξ => ?_)
  · exact ((Hunt.h12_hilbert_meas 0).mul (continuous_character.comp (continuous_const.mul
      continuous_id)).measurable).aestronglyMeasurable
  · simp only [norm_mul, norm_character, mul_one]; exact Hunt.h12_norm_hilbert 0 ξ

lemma q09l_S_formula (t R : ℝ) (ht : t ≠ 0) (hR : 0 ≤ R) :
    ∫ ξ in -R..R, hilbertSymbol 0 ξ * character (t * ξ) =
      (character (t * R) + character (-(t * R)) - 2) / (2 * Real.pi * t) := by
  set c : ℂ := 2 * Real.pi * t * Complex.I with hc
  have hc0 : c ≠ 0 := by
    simp [hc, Real.pi_ne_zero, ht, Complex.I_ne_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (q09l_hilb_ii t (-R) 0) (q09l_hilb_ii t 0 R)]
  have h1 : ∫ ξ in (0:ℝ)..R, hilbertSymbol 0 ξ * character (t * ξ) =
      ∫ ξ in (0:ℝ)..R, Complex.I * Complex.exp (c * ξ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hR] at hξ
    have : 0 < ξ := hξ.1
    simp [hilbertSymbol, realSign, this, q09l_char_exp, hc]
  have h2 : ∫ ξ in (-R)..0, hilbertSymbol 0 ξ * character (t * ξ) =
      ∫ ξ in (-R)..0, (-Complex.I) * Complex.exp (c * ξ) := by
    have hne : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton]
    refine intervalIntegral.integral_congr_ae (hne.mono fun ξ hξ0 hξ => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hξ
    have : ξ < 0 := lt_of_le_of_ne hξ.2 hξ0
    simp [hilbertSymbol, realSign, this, not_lt.2 this.le, q09l_char_exp, hc]
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hc0, integral_exp_mul_complex hc0, q09l_char_exp,
    show -(t * R) = t * (-R) by ring, q09l_char_exp]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg, hc]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  field_simp
  ring_nf

lemma q09l_trunc_eq {g : ℝ → ℂ} (hg1 : Integrable g) (x R : ℝ) :
    ∫ ξ in -R..R, hilbertSymbol 0 ξ * fourier1 g ξ * character (x * ξ) =
      ∫ y, g y * ∫ ξ in -R..R, hilbertSymbol 0 ξ * character ((x - y) * ξ) := by
  have e1 : ∀ ξ, hilbertSymbol 0 ξ * fourier1 g ξ * character (x * ξ) =
      ∫ y, hilbertSymbol 0 ξ * (g y * character (-y * ξ)) * character (x * ξ) := by
    intro ξ; unfold fourier1; rw [← integral_const_mul, ← integral_mul_const]
  simp_rw [e1]
  rw [intervalIntegral_integral_swap ?_]
  · congr 1; funext y
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext ξ
    rw [show (x - y) * ξ = -y * ξ + x * ξ by ring, character_add]; ring
  · refine Integrable.mono' ((integrableOn_const (C := (1:ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod hg1.norm) ?_
      (ae_of_all _ fun p => ?_)
    · exact ((((Hunt.h12_hilbert_meas 0).comp measurable_fst).aestronglyMeasurable).mul
        ((hg1.aestronglyMeasurable.comp_snd).mul
          (continuous_character.comp (by fun_prop)).aestronglyMeasurable)).mul
        (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, norm_character, mul_one, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Hunt.h12_norm_hilbert 0 p.1)

/-- The kernel `-1/(π t)` of the multiplier `i sgn ξ`. -/
def q09l_k (t : ℝ) : ℂ := ((-(Real.pi * t)⁻¹ : ℝ) : ℂ)

lemma q09l_far {g : ℝ → ℂ} {x δ : ℝ} (hz : ∀ y, |y - x| < δ → g y = 0) {y : ℝ} (hy : g y ≠ 0) :
    δ ≤ |x - y| := by
  rw [abs_sub_comm]; by_contra h; exact hy (hz y (not_le.1 h))

lemma q09l_kernel {g : ℝ → ℂ} (hg1 : Integrable g) (hg3 : Integrable (fourier1 g)) (x δ : ℝ)
    (hδ : 0 < δ) (hz : ∀ y, |y - x| < δ → g y = 0) :
    multiplier1 (hilbertSymbol 0) g x = ∫ y, q09l_k (x - y) * g y := by
  have hF : Integrable (fun ξ => hilbertSymbol 0 ξ * fourier1 g ξ * character (x * ξ)) := by
    refine Integrable.mono' hg3.norm (((Hunt.h12_hilbert_meas 0).aestronglyMeasurable.mul
      hg3.aestronglyMeasurable).mul (continuous_character.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    simp only [norm_mul, norm_character, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (Hunt.h12_norm_hilbert 0 ξ)
  have hlim1 : Tendsto (fun R => ∫ ξ in -R..R, hilbertSymbol 0 ξ * fourier1 g ξ * character (x * ξ))
      atTop (𝓝 (multiplier1 (hilbertSymbol 0) g x)) :=
    intervalIntegral_tendsto_integral hF tendsto_neg_atTop_atBot tendsto_id
  set ψ : ℝ → ℂ := fun y => g y * (((x - y : ℝ)) : ℂ)⁻¹ with hψdef
  have hmeas_inv : Measurable fun y : ℝ => (((x - y : ℝ)) : ℂ)⁻¹ :=
    (Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)).inv
  have hψ : Integrable ψ := by
    refine Integrable.mono' (hg1.norm.const_mul δ⁻¹) (hg1.aestronglyMeasurable.mul
      hmeas_inv.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    by_cases hy : g y = 0
    · simp [hψdef, hy]
    · have h1 := q09l_far hz hy
      simp only [hψdef, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ h1) (norm_nonneg _)
  have hk : Integrable (fun y => q09l_k (x - y) * g y) := by
    refine Integrable.mono' (hg1.norm.const_mul (Real.pi * δ)⁻¹) ((Complex.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.sub measurable_id)).inv.neg)).aestronglyMeasurable.mul
      hg1.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    by_cases hy : g y = 0
    · simp [hy]
    · have h1 := q09l_far hz hy
      simp only [q09l_k, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv, abs_mul,
        abs_of_pos Real.pi_pos]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  have hψc : ∀ s : ℝ, Integrable (fun y => ψ y * character (-y * s)) := fun s =>
    Integrable.mono hψ (hψ.aestronglyMeasurable.mul (continuous_character.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [norm_mul, norm_character, mul_one])
  have hpt : ∀ R, 0 ≤ R → ∀ y, g y * ∫ ξ in -R..R, hilbertSymbol 0 ξ * character ((x - y) * ξ) =
      q09l_k (x - y) * g y + (1 / (2 * Real.pi) : ℂ) * (character (x * R) * (ψ y * character (-y * R))
        + character (-(x * R)) * (ψ y * character (-y * (-R)))) := by
    intro R hR y
    by_cases hy : g y = 0
    · simp [hψdef, hy]
    · have hxy : x - y ≠ 0 := by
        have := q09l_far hz hy; intro h; rw [h, abs_zero] at this; linarith
      rw [q09l_S_formula (x - y) R hxy hR]
      have c1 : character ((x - y) * R) = character (x * R) * character (-y * R) := by
        rw [← character_add]; ring_nf
      have c2 : character (-((x - y) * R)) = character (-(x * R)) * character (-y * (-R)) := by
        rw [← character_add]; ring_nf
      rw [c1, c2]
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hxy' : ((x - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxy
      simp only [hψdef, q09l_k]
      push_cast
      push_cast at hxy'
      field_simp
      ring
  have hval : ∀ R, 0 ≤ R →
      ∫ ξ in -R..R, hilbertSymbol 0 ξ * fourier1 g ξ * character (x * ξ) =
        (∫ y, q09l_k (x - y) * g y) + (1 / (2 * Real.pi) : ℂ) *
          (character (x * R) * fourier1 ψ R + character (-(x * R)) * fourier1 ψ (-R)) := by
    intro R hR
    have i1 : Integrable fun y => character (x * R) * (ψ y * character (-y * R)) :=
      (hψc R).const_mul _
    have i2 : Integrable fun y => character (-(x * R)) * (ψ y * character (-y * (-R))) :=
      (hψc (-R)).const_mul _
    have i3 : Integrable fun y => (1 / (2 * Real.pi) : ℂ) * (character (x * R) * (ψ y * character (-y * R))
        + character (-(x * R)) * (ψ y * character (-y * (-R)))) := (i1.add i2).const_mul _
    rw [q09l_trunc_eq hg1, integral_congr_ae (ae_of_all _ (hpt R hR)), integral_add hk i3,
      integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul]
    rfl
  have hRL : Tendsto (fourier1 ψ) (cocompact ℝ) (𝓝 0) := by
    rw [l10_fourier1_eq]; exact Real.zero_at_infty_fourier ψ
  have t1 : Tendsto (fun R => character (x * R) * fourier1 ψ R) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => le_of_eq ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (hRL.mono_left atTop_le_cocompact))
    rw [norm_mul, norm_character, one_mul]
  have t2 : Tendsto (fun R => character (-(x * R)) * fourier1 ψ (-R)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => le_of_eq ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 (hRL.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)))
    rw [norm_mul, norm_character, one_mul]; rfl
  have hlim2 : Tendsto (fun R => ∫ ξ in -R..R, hilbertSymbol 0 ξ * fourier1 g ξ * character (x * ξ))
      atTop (𝓝 (∫ y, q09l_k (x - y) * g y)) := by
    have := tendsto_const_nhds (x := ∫ y, q09l_k (x - y) * g y) |>.add
      ((t1.add t2).const_mul (1 / (2 * Real.pi) : ℂ))
    rw [add_zero, mul_zero, add_zero] at this
    exact this.congr' ((eventually_ge_atTop 0).mono fun R hR => (hval R hR).symm)
  exact tendsto_nhds_unique hlim1 hlim2

/-- Bounded measurable compactly supported functions on the line. -/
def q09l_Test (g : ℝ → ℂ) : Prop :=
  Measurable g ∧ HasCompactSupport g ∧ ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M

def q09l_ρ (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith⟩

lemma q09l_ρ_rOut (n : ℕ) : (q09l_ρ n).rOut = 1 / (n + 1) := rfl

/-- Mollification. -/
def q09l_mol (n : ℕ) (g : ℝ → ℂ) : ℝ → ℂ :=
  MeasureTheory.convolution ((q09l_ρ n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma q09l_mol_apply (n : ℕ) (g : ℝ → ℂ) (y : ℝ) :
    q09l_mol n g y = ∫ t, (q09l_ρ n).normed volume t • g (y - t) := by
  rw [q09l_mol, convolution_def]; rfl

lemma q09l_test_li {g : ℝ → ℂ} (hg : q09l_Test g) : LocallyIntegrable g volume := by
  obtain ⟨hm, -, M, hM⟩ := hg
  exact (memLp_top_of_bound hm.aestronglyMeasurable M (ae_of_all _ hM)).locallyIntegrable le_top

lemma q09l_test_memLp {g : ℝ → ℂ} (hg : q09l_Test g) (p : ℝ≥0∞) : MemLp g p volume := by
  obtain ⟨hm, hc, M, hM⟩ := hg
  exact hc.memLp_of_bound hm.aestronglyMeasurable M (ae_of_all _ hM)

lemma q09l_mol_zero (n : ℕ) (g : ℝ → ℂ) (y : ℝ)
    (h : ∀ t : ℝ, |t| < 1 / (n + 1) → g (y - t) = 0) : q09l_mol n g y = 0 := by
  rw [q09l_mol_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  by_cases ht : |t| < 1 / (n + 1)
  · simp [h t ht]
  · have : (q09l_ρ n).normed volume t = 0 := by
      rw [← Function.notMem_support, ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, q09l_ρ_rOut]
      exact ht
    simp [this]

lemma q09l_mol_bound (n : ℕ) {g : ℝ → ℂ} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (y : ℝ) :
    ‖q09l_mol n g y‖ ≤ M := by
  rw [q09l_mol_apply]
  calc ‖∫ t, (q09l_ρ n).normed volume t • g (y - t)‖
      ≤ ∫ t, (q09l_ρ n).normed volume t * M := by
        refine norm_integral_le_of_norm_le ((q09l_ρ n).integrable_normed.mul_const M)
          (ae_of_all _ fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg ((q09l_ρ n).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hM _) ((q09l_ρ n).nonneg_normed t)
    _ = M := by rw [integral_mul_const, ContDiffBump.integral_normed, one_mul]

lemma q09l_mol_smooth (n : ℕ) {g : ℝ → ℂ} (hg : q09l_Test g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (q09l_mol n g) :=
  (q09l_ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (q09l_ρ n).contDiff_normed
    (q09l_test_li hg)

lemma q09l_mol_cs (n : ℕ) {g : ℝ → ℂ} (hg : q09l_Test g) : HasCompactSupport (q09l_mol n g) :=
  (q09l_ρ n).hasCompactSupport_normed.convolution _ hg.2.1

/-- The mollified function as a Schwartz function. -/
def q09l_molS (n : ℕ) {g : ℝ → ℂ} (hg : q09l_Test g) : SchwartzMap ℝ ℂ :=
  (q09l_mol_cs n hg).toSchwartzMap (q09l_mol_smooth n hg)

lemma q09l_molS_apply (n : ℕ) {g : ℝ → ℂ} (hg : q09l_Test g) : ⇑(q09l_molS n hg) = q09l_mol n g := rfl

lemma q09l_mol_test (n : ℕ) {g : ℝ → ℂ} (hg : q09l_Test g) : q09l_Test (q09l_mol n g) := by
  obtain ⟨M, hM⟩ := hg.2.2
  exact ⟨(q09l_mol_smooth n hg).continuous.measurable, q09l_mol_cs n hg, M, q09l_mol_bound n hM⟩

lemma q09l_mol_ae {g : ℝ → ℂ} (hg : q09l_Test g) :
    ∀ᵐ y, Tendsto (fun n => q09l_mol n g y) atTop (𝓝 (g y)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := q09l_ρ) (l := atTop) (K := 2) ?_ ?_ (q09l_test_li hg)
  · exact h
  · simp only [q09l_ρ_rOut]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  · refine Eventually.of_forall fun n => le_of_eq ?_
    show 1 / ((n:ℝ) + 1) = 2 * (1 / (2 * (n + 1)))
    field_simp

/-- Bounds for the support. -/
lemma q09l_test_supp {g : ℝ → ℂ} (hg : q09l_Test g) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y, L < |y| → g y = 0 := by
  obtain ⟨L, hL⟩ := hg.2.1.isCompact.isBounded.subset_closedBall 0
  refine ⟨max L 0, le_max_right _ _, fun y hy => ?_⟩
  by_contra h
  have : y ∈ tsupport g := subset_tsupport _ h
  have h2 := hL this
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h2
  linarith [le_max_left L 0]

lemma q09l_mol_supp {g : ℝ → ℂ} {L : ℝ} (hL : ∀ y, L < |y| → g y = 0) (n : ℕ) (y : ℝ)
    (hy : L + 1 < |y|) : q09l_mol n g y = 0 := by
  refine q09l_mol_zero n g y fun t ht => hL _ ?_
  have h1 : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have := abs_sub_abs_le_abs_sub y t
  linarith

lemma q09l_mol_near {g : ℝ → ℂ} {x δ : ℝ} (hz : ∀ y, |y - x| < δ → g y = 0) (n : ℕ)
    (hn : 1 / ((n:ℝ) + 1) < δ / 2) (y : ℝ) (hy : |y - x| < δ / 2) : q09l_mol n g y = 0 := by
  refine q09l_mol_zero n g y fun t ht => hz _ ?_
  calc |y - t - x| = |(y - x) - t| := by ring_nf
    _ ≤ |y - x| + |t| := abs_sub _ _
    _ < δ := by linarith

/-- Dominated `L^p` convergence for uniformly bounded, uniformly supported sequences. -/
lemma q09l_Lp_tendsto (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (hFm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hfm : AEStronglyMeasurable f volume) (M L : ℝ) (hL0 : 0 ≤ L)
    (hb : ∀ n y, ‖F n y - f y‖ ≤ M) (hs : ∀ n y, L < |y| → F n y - f y = 0)
    (hlim : ∀ᵐ y, Tendsto (fun n => F n y) atTop (𝓝 (f y))) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n => eLpNorm (F n - f) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have he : ∀ n, eLpNorm (F n - f) (ENNReal.ofReal p) volume = (∫⁻ y, ‖(F n - f) y‖ₑ ^ p) ^ (1 / p) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top ((hFm n).sub hfm),
      ENNReal.toReal_ofReal hp.le]
  simp_rw [he]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / p) := (ENNReal.zero_rpow_of_pos (by positivity)).symm
  rw [h0]
  refine ((ENNReal.continuous_rpow_const).tendsto 0).comp ?_
  set K : Set ℝ := Icc (-L) L
  have hint : ∫⁻ y, K.indicator (fun _ => ENNReal.ofReal M ^ p) y ≠ ⊤ := by
    rw [lintegral_indicator_const measurableSet_Icc]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      measure_Icc_lt_top.ne
  have := tendsto_lintegral_of_dominated_convergence' (fun y => K.indicator (fun _ => ENNReal.ofReal M ^ p) y)
    (F := fun n y => ‖(F n - f) y‖ₑ ^ p) (f := fun _ => 0)
    (fun n => (((hFm n).sub hfm).enorm.pow_const p)) ?_ hint ?_
  · simpa using this
  · intro n
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ K
    · show ‖(F n - f) y‖ₑ ^ p ≤ K.indicator _ y
      rw [indicator_of_mem hy]
      refine ENNReal.rpow_le_rpow ?_ hp.le
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb n y)
    · have : L < |y| := by
        simp only [K, mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hs n y this, ENNReal.zero_rpow_of_pos hp]
  · filter_upwards [hlim] with y hy
    have h1 : Tendsto (fun n => ‖(F n - f) y‖ₑ) atTop (𝓝 0) := by
      have := (hy.sub_const (f y))
      rw [sub_self] at this
      have h3 := (continuous_enorm.tendsto (0:ℂ)).comp this
      simp only [Function.comp_def, enorm_zero] at h3
      exact h3
    have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1
    rwa [Function.comp_def, ENNReal.zero_rpow_of_pos hp] at h2

lemma q09l_mol_Lp {g : ℝ → ℂ} (hg : q09l_Test g) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n => eLpNorm (q09l_mol n g - g) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  obtain ⟨L, hL0, hL⟩ := q09l_test_supp hg
  obtain ⟨M, hM⟩ := hg.2.2
  refine q09l_Lp_tendsto _ g (fun n => (q09l_mol_test n hg).1.aestronglyMeasurable)
    hg.1.aestronglyMeasurable (M + M) (L + 1) (by linarith) (fun n y => (norm_sub_le _ _).trans
      (add_le_add (q09l_mol_bound n hM y) (hM y))) (fun n y hy => ?_) (q09l_mol_ae hg) p hp
  rw [q09l_mol_supp hL n y hy, hL y (by linarith), sub_zero]

lemma q09l_mol_props (n : ℕ) {g : ℝ → ℂ} (hg : q09l_Test g) :
    Integrable (q09l_mol n g) ∧ MemLp (q09l_mol n g) 2 volume ∧
      Integrable (fourier1 (q09l_mol n g)) := by
  rw [← q09l_molS_apply n hg]
  refine ⟨(q09l_molS n hg).integrable, (q09l_molS n hg).memLp 2, ?_⟩
  rw [l10_fourier1_eq, ← SchwartzMap.fourier_coe]
  exact (𝓕 (q09l_molS n hg)).integrable

lemma q09l_H_sub {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    q09l_H f =ᵐ[volume] fun x => q09l_H g x + q09l_H (fun y => f y - g y) x := by
  have h := q09l_H_lin hg (hf.sub hg) 1
  have e : (fun y => g y + 1 * (f - g) y) = f := by funext y; simp
  rw [e] at h
  filter_upwards [h] with x hx
  rw [hx, one_mul]; rfl

lemma q09l_H_Lp {g : ℝ → ℂ} (hg : q09l_Test g) :
    Tendsto (fun n => eLpNorm (q09l_H (q09l_mol n g) - q09l_H g) 2 volume) atTop (𝓝 0) := by
  have h2 := q09l_mol_Lp hg 2 two_pos
  rw [ENNReal.ofReal_ofNat] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le)
    (fun n => ?_)
  have hm := (q09l_mol_props n hg).2.1
  have hgm := q09l_test_memLp hg 2
  have e : q09l_H (q09l_mol n g) - q09l_H g =ᵐ[volume] q09l_H (fun y => q09l_mol n g y - g y) := by
    filter_upwards [q09l_H_sub hm hgm] with x hx
    rw [Pi.sub_apply, hx]; ring
  rw [eLpNorm_congr_ae e]
  exact q09l_H_eLp (hm.sub hgm)

lemma q09l_offR {g : ℝ → ℂ} (hg : q09l_Test g) :
    ∀ᵐ x, (∃ δ > 0, ∀ y, |y - x| < δ → g y = 0) → q09l_H g x = ∫ y, q09l_k (x - y) * g y := by
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (q09l_H_Lp hg)).exists_seq_tendsto_ae
  have hmult : ∀ᵐ x, ∀ n, q09l_H (q09l_mol n g) x = multiplier1 (hilbertSymbol 0) (q09l_mol n g) x :=
    ae_all_iff.2 fun n => q09l_H_mult (q09l_mol_props n hg).1 (q09l_mol_props n hg).2.1
      (q09l_mol_props n hg).2.2
  filter_upwards [hae, hmult] with x hx hxm
  rintro ⟨δ, hδ, hz⟩
  obtain ⟨L, hL0, hL⟩ := q09l_test_supp hg
  obtain ⟨M, hM⟩ := hg.2.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hns' : Tendsto ns atTop atTop := hns.tendsto_atTop
  have hev : ∀ᶠ k in atTop, 1 / ((ns k : ℝ) + 1) < δ / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns').eventually (gt_mem_nhds (half_pos hδ))
  set C : ℝ := (Real.pi * (δ / 2))⁻¹ * M
  have hC : 0 ≤ C := by positivity
  have hlimK : Tendsto (fun k => ∫ y, q09l_k (x - y) * q09l_mol (ns k) g y) atTop
      (𝓝 (∫ y, q09l_k (x - y) * g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (Icc (-(L + 1)) (L + 1)).indicator (fun _ => C) y) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      exact (Complex.measurable_ofReal.comp ((measurable_const.mul (measurable_const.sub
        measurable_id)).inv.neg)).aestronglyMeasurable.mul
        (q09l_mol_test (ns k) hg).1.aestronglyMeasurable
    · filter_upwards [hev] with k hk
      refine ae_of_all _ fun y => ?_
      by_cases h1 : |y - x| < δ / 2
      · rw [q09l_mol_near hz (ns k) hk y h1, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => hC) _
      by_cases h2 : L + 1 < |y|
      · rw [q09l_mol_supp hL (ns k) y h2, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => hC) _
      · have hy : y ∈ Icc (-(L + 1)) (L + 1) := by
          rw [not_lt, abs_le] at h2; exact h2
        rw [indicator_of_mem hy, norm_mul]
        refine mul_le_mul ?_ (q09l_mol_bound _ hM y) (norm_nonneg _) (by positivity)
        simp only [q09l_k, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv, abs_mul,
          abs_of_pos Real.pi_pos]
        refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
        rw [abs_sub_comm]; exact not_lt.1 h1
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne))
    · filter_upwards [q09l_mol_ae hg] with y hy
      exact ((hy.comp hns').const_mul _)
  refine tendsto_nhds_unique hx (hlimK.congr' ?_)
  filter_upwards [hev] with k hk
  rw [hxm, q09l_kernel (q09l_mol_props _ hg).1 (q09l_mol_props _ hg).2.2 x (δ / 2) (half_pos hδ)
    (q09l_mol_near hz (ns k) hk)]

/-- The finitely modulated Hilbert maximal operator on the line (frequencies `ξ 0`, `ξ ∈ Ξ`). -/
def q09l_mm (Ξ : Finset (X 1)) (g : ℝ → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ ξ ∈ Ξ, ENNReal.ofReal ‖character (ξ 0 * s) * q09l_H (fun t => character (-(ξ 0 * t)) * g t) s‖

/-- Error term. -/
def q09l_err (Ξ : Finset (X 1)) (f g : ℝ → ℂ) (s : ℝ) : ℝ :=
  ∑ ξ ∈ Ξ, ‖q09l_H (fun t => character (-(ξ 0 * t)) * f t - character (-(ξ 0 * t)) * g t) s‖

lemma q09l_mod_memLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) (τ : ℝ) :
    MemLp (fun t => character (-(τ * t)) * g t) 2 volume :=
  hg.of_le ((continuous_character.comp (by fun_prop)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [norm_mul, norm_character, one_mul])

lemma q09l_mm_le {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (Ξ : Finset (X 1)) :
    ∀ᵐ s, q09l_mm Ξ f s ≤ q09l_mm Ξ g s + ENNReal.ofReal (q09l_err Ξ f g s) := by
  have h : ∀ᵐ s, ∀ ξ ∈ Ξ, q09l_H (fun t => character (-(ξ 0 * t)) * f t) s =
      q09l_H (fun t => character (-(ξ 0 * t)) * g t) s +
        q09l_H (fun t => character (-(ξ 0 * t)) * f t - character (-(ξ 0 * t)) * g t) s :=
    (eventually_all_finset Ξ).2 fun ξ _ => q09l_H_sub (q09l_mod_memLp hf _) (q09l_mod_memLp hg _)
  filter_upwards [h] with s hs
  refine iSup₂_le fun ξ hξ => ?_
  rw [hs ξ hξ, norm_mul, norm_character, one_mul]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_)
  · have h3 : ENNReal.ofReal ‖character (ξ 0 * s) * q09l_H (fun t => character (-(ξ 0 * t)) * g t) s‖
        ≤ q09l_mm Ξ g s := le_iSup₂ (f := fun ξ (_ : ξ ∈ Ξ) =>
          ENNReal.ofReal ‖character (ξ 0 * s) * q09l_H (fun t => character (-(ξ 0 * t)) * g t) s‖) ξ hξ
    rwa [norm_mul, norm_character, one_mul] at h3
  · unfold q09l_err
    exact Finset.single_le_sum (fun (i : X 1) _ => norm_nonneg (q09l_H (fun t => character (-(i 0 * t)) * f t - character (-(i 0 * t)) * g t) s)) hξ

lemma q09l_err_eLp {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (Ξ : Finset (X 1)) :
    eLpNorm (q09l_err Ξ f g) 2 volume ≤ Ξ.card * eLpNorm (f - g) 2 volume := by
  have e : q09l_err Ξ f g = ∑ ξ ∈ Ξ, fun s => ‖q09l_H (fun t => character (-(ξ 0 * t)) * f t -
      character (-(ξ 0 * t)) * g t) s‖ := by
    funext s; simp [q09l_err, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ξ _ => ?_
  rw [eLpNorm_norm]
  refine (q09l_H_eLp ((q09l_mod_memLp hf _).sub (q09l_mod_memLp hg _))).trans (le_of_eq ?_)
  refine eLpNorm_congr_norm_ae ((q09l_mod_memLp hf _).sub (q09l_mod_memLp hg _)).aestronglyMeasurable
    (hf.sub hg).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Pi.sub_apply, ← mul_sub, norm_mul, norm_character, one_mul]; rfl
  exact (q09l_H_memLp _).aestronglyMeasurable

lemma q09l_mm_schw {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2 volume)
    (hg3 : Integrable (fourier1 g)) (Ξ : Finset (X 1)) :
    ∀ᵐ s, q09l_mm Ξ g s = ⨆ ξ ∈ Ξ, ENNReal.ofReal ‖multiplier1 (hilbertSymbol (ξ 0)) g s‖ := by
  have h := (eventually_all_finset Ξ).2 fun ξ (_ : ξ ∈ Ξ) => q09l_H_mod hg1 hg2 hg3 (ξ 0)
  filter_upwards [h] with s hs
  refine iSup_congr fun ξ => iSup_congr fun hξ => ?_
  rw [hs ξ hξ, ← mul_assoc, ← character_add, add_neg_cancel]
  simp [character]

lemma q09l_mult_cont (φ : SchwartzMap ℝ ℂ) (τ : ℝ) :
    Continuous (multiplier1 (hilbertSymbol τ) φ) :=
  Hunt.h12_cont_int (Hunt.h12_int_bdd (Hunt.h12_fourier_int φ)
    (Hunt.h12_hilbert_meas τ).aestronglyMeasurable (Hunt.h12_norm_hilbert τ))

lemma q09l_carl_meas (φ : SchwartzMap ℝ ℂ) : Measurable (carleson1 φ) := by
  have : LowerSemicontinuous (carleson1 φ) := by
    unfold carleson1
    exact lowerSemicontinuous_iSup fun τ => Continuous.lowerSemicontinuous
      (ENNReal.continuous_ofReal.comp (continuous_norm.comp (q09l_mult_cont φ τ)))
  exact this.measurable

lemma q09l_mm_carl (φ : SchwartzMap ℝ ℂ) (Ξ : Finset (X 1)) :
    ∀ᵐ s, q09l_mm Ξ φ s ≤ carleson1 φ s := by
  have hf : fourier1 φ = ⇑(𝓕 φ : SchwartzMap ℝ ℂ) := by rw [l10_fourier1_eq, SchwartzMap.fourier_coe]
  filter_upwards [q09l_mm_schw φ.integrable (φ.memLp 2)
    (by rw [hf]; exact (𝓕 φ : SchwartzMap ℝ ℂ).integrable) Ξ]
    with s hs
  rw [hs]
  exact iSup₂_le fun ξ _ => le_iSup (fun τ => ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ) φ s‖) (ξ 0)

/-- Chebyshev from an `L^r` Carleson bound. -/
lemma q09l_cheb_carl (r C : ℝ) (hr : 1 < r) (hC : CarlesonBound r C) (φ : SchwartzMap ℝ ℂ)
    (b : ℝ≥0∞) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    volume {s | b ≤ carleson1 φ s} ≤
      (ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal r) volume) ^ r / b ^ r := by
  have hr0 : 0 < r := by linarith
  have hint : ∫⁻ s, carleson1 φ s ^ r ≤ (ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal r) volume) ^ r :=
    Hunt.h11_pow_of_le hr0 (hC φ)
  refine le_trans (measure_mono fun s (hs : b ≤ carleson1 φ s) =>
    (show b ^ r ≤ carleson1 φ s ^ r from ENNReal.rpow_le_rpow hs hr0.le)) ?_
  refine (meas_ge_le_lintegral_div ((q09l_carl_meas φ).pow_const r).aemeasurable
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hbt).ne' (ENNReal.rpow_ne_top_of_nonneg hr0.le hbt)).trans ?_
  exact ENNReal.div_le_div_right hint _

/-- Chebyshev for the error term. -/
lemma q09l_cheb_err (F : ℝ → ℝ) (hF : ∀ s, 0 ≤ F s) (b : ℝ≥0∞) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    volume {s | b ≤ ENNReal.ofReal (F s)} ≤ b⁻¹ ^ (2:ℝ) * eLpNorm F 2 volume ^ (2:ℝ) := by
  have h := meas_ge_le_mul_pow_eLpNorm_enorm (μ := volume) (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (f := F) hb0 (fun h => absurd h hbt)
  have e : {s | b ≤ ENNReal.ofReal (F s)} = {s | b ≤ ‖F s‖ₑ} := by
    ext s; simp [Real.enorm_of_nonneg (hF s)]
  rw [e]; simpa using h

lemma q09l_weakR (r C : ℝ) (hr : 1 < r) (hC : CarlesonBound r C) (Ξ : Finset (X 1))
    {g : ℝ → ℂ} (hg : q09l_Test g) (a : ℝ) (ha : 0 < a) :
    volume {s | ENNReal.ofReal a < q09l_mm Ξ g s} ≤
      (ENNReal.ofReal (2 * C) * eLpNorm g (ENNReal.ofReal r) volume / ENNReal.ofReal a) ^ r := by
  have hr0 : 0 < r := by linarith
  set b := ENNReal.ofReal (a / 2) with hbdef
  have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos ha)).ne'
  have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbb : b + b = ENNReal.ofReal a := by
    rw [hbdef, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  set N := eLpNorm g (ENNReal.ofReal r) volume with hNdef
  set e1 : ℕ → ℝ≥0∞ := fun n => eLpNorm (q09l_mol n g - g) (ENNReal.ofReal r) volume
  set e2 : ℕ → ℝ≥0∞ := fun n => eLpNorm (q09l_mol n g - g) 2 volume
  have he1 : Tendsto e1 atTop (𝓝 0) := q09l_mol_Lp hg r hr0
  have he2 : Tendsto e2 atTop (𝓝 0) := by
    have := q09l_mol_Lp hg 2 two_pos; rwa [ENNReal.ofReal_ofNat] at this
  set V : ℕ → ℝ≥0∞ := fun n => (ENNReal.ofReal C * (N + e1 n)) ^ r / b ^ r +
    b⁻¹ ^ (2:ℝ) * ((Ξ.card : ℝ≥0∞) * e2 n) ^ (2:ℝ)
  have hbound : ∀ n, volume {s | ENNReal.ofReal a < q09l_mm Ξ g s} ≤ V n := by
    intro n
    have hGm := (q09l_mol_props n hg).2.1
    have hgm := q09l_test_memLp hg 2
    have hae1 := q09l_mm_le hgm hGm Ξ
    have hae2 := q09l_mm_carl (q09l_molS n hg) Ξ
    rw [q09l_molS_apply] at hae2
    have hsub : {s | ENNReal.ofReal a < q09l_mm Ξ g s} ≤ᵐ[volume]
        ({s | b ≤ carleson1 (q09l_molS n hg) s} ∪
          {s | b ≤ ENNReal.ofReal (q09l_err Ξ g (q09l_mol n g) s)} : Set ℝ) := by
      filter_upwards [hae1, hae2] with s h1 h2
      intro hs
      have hs' : ENNReal.ofReal a < q09l_mm Ξ g s := hs
      by_contra hn
      have hn' : ¬ (b ≤ carleson1 (q09l_molS n hg) s ∨
          b ≤ ENNReal.ofReal (q09l_err Ξ g (q09l_mol n g) s)) := hn
      push Not at hn'
      have h2' : q09l_mm Ξ (q09l_mol n g) s ≤ carleson1 (q09l_molS n hg) s := by
        rw [q09l_molS_apply]; exact h2
      have : q09l_mm Ξ g s < ENNReal.ofReal a :=
        calc q09l_mm Ξ g s ≤ q09l_mm Ξ (q09l_mol n g) s +
              ENNReal.ofReal (q09l_err Ξ g (q09l_mol n g) s) := h1
          _ ≤ carleson1 (q09l_molS n hg) s + ENNReal.ofReal (q09l_err Ξ g (q09l_mol n g) s) :=
              add_le_add_left h2' _
          _ < b + b := ENNReal.add_lt_add hn'.1 hn'.2
          _ = ENNReal.ofReal a := hbb
      exact absurd hs' (not_lt.2 this.le)
    calc volume {s | ENNReal.ofReal a < q09l_mm Ξ g s}
        ≤ volume ({s | b ≤ carleson1 (q09l_molS n hg) s} ∪
          {s | b ≤ ENNReal.ofReal (q09l_err Ξ g (q09l_mol n g) s)}) := measure_mono_ae hsub
      _ ≤ volume {s | b ≤ carleson1 (q09l_molS n hg) s} +
          volume {s | b ≤ ENNReal.ofReal (q09l_err Ξ g (q09l_mol n g) s)} := measure_union_le _ _
      _ ≤ V n := by
        refine add_le_add ?_ ?_
        · refine (q09l_cheb_carl r C hr hC (q09l_molS n hg) b hb0 hbt).trans ?_
          refine ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left ?_ zero_le) hr0.le) _
          rw [q09l_molS_apply]
          calc eLpNorm (q09l_mol n g) (ENNReal.ofReal r) volume
              = eLpNorm (g + (q09l_mol n g - g)) (ENNReal.ofReal r) volume := by
                congr 1; abel
            _ ≤ N + e1 n := eLpNorm_add_le (ENNReal.one_le_ofReal.2 hr.le)
        · refine (q09l_cheb_err _ (fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _) b hb0 hbt).trans ?_
          refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) zero_le
          refine (q09l_err_eLp hgm hGm Ξ).trans (le_of_eq ?_)
          rw [eLpNorm_sub_comm]
  have hV : Tendsto V atTop (𝓝 ((ENNReal.ofReal C * N) ^ r / b ^ r)) := by
    have t1 : Tendsto (fun n => (ENNReal.ofReal C * (N + e1 n)) ^ r / b ^ r) atTop
        (𝓝 ((ENNReal.ofReal C * N) ^ r / b ^ r)) := by
      have h1 : Tendsto (fun n => N + e1 n) atTop (𝓝 N) := by
        simpa using (tendsto_const_nhds (x := N)).add he1
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
      have h3 := ((ENNReal.continuous_rpow_const (y := r)).tendsto _).comp h2
      exact ENNReal.Tendsto.div_const h3
        (Or.inr (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hbt).ne')
    have t2 : Tendsto (fun n => b⁻¹ ^ (2:ℝ) * ((Ξ.card : ℝ≥0∞) * e2 n) ^ (2:ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (Ξ.card : ℝ≥0∞) * e2 n) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul he2 (Or.inr (ENNReal.natCast_ne_top Ξ.card))
      have h3 := ((ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto _).comp h1
      rw [ENNReal.zero_rpow_of_pos two_pos] at h3
      have h4 := ENNReal.Tendsto.const_mul h3
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 2) (ENNReal.inv_ne_top.2 hb0)))
      simpa using h4
    have := t1.add t2
    rw [add_zero] at this
    exact this
  have hfin := ge_of_tendsto' hV hbound
  refine hfin.trans (le_of_eq ?_)
  rw [← ENNReal.div_rpow_of_nonneg _ _ hr0.le]
  congr 1
  have e3 : ENNReal.ofReal (2 * C) * N = (ENNReal.ofReal C * N) * 2 := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  have e4 : ENNReal.ofReal a = b * 2 := by rw [← hbb]; ring
  rw [e3, e4, ENNReal.mul_div_mul_right _ _ two_ne_zero ENNReal.ofNat_ne_top]

/-! ### Transfer to `X 1` -/

lemma q09l_norm1 (z : X 1) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

lemma q09l_dist1 (y z : X 1) : dist y z = |y 0 - z 0| := by
  rw [dist_eq_norm, q09l_norm1]; rfl

lemma q09l_iso_symm : Isometry (m02E1.symm : ℝ → X 1) :=
  Isometry.of_dist_eq fun s t => by rw [q09l_dist1, Real.dist_eq]; rfl

lemma q09l_iso : Isometry (m02E1 : X 1 → ℝ) :=
  Isometry.of_dist_eq fun y z => by rw [q09l_dist1, Real.dist_eq]; rfl

lemma q09l_test_of {f : X 1 → ℂ} (hf : TestFn f) : q09l_Test (fun t => f (m02E1.symm t)) := by
  obtain ⟨hm, hc, M, hM⟩ := hf
  exact ⟨hm.comp m02E1.symm.measurable, hc.comp_isClosedEmbedding q09l_iso_symm.isClosedEmbedding,
    M, fun t => hM _⟩

lemma q09l_test_to {g : ℝ → ℂ} (hg : q09l_Test g) : TestFn (fun z => g (m02E1 z)) := by
  obtain ⟨hm, hc, M, hM⟩ := hg
  exact ⟨hm.comp m02E1.measurable, hc.comp_isClosedEmbedding q09l_iso.isClosedEmbedding,
    M, fun t => hM _⟩

/-- The Hilbert transform on `X 1`. -/
def q09l_T0 (f : X 1 → ℂ) (z : X 1) : ℂ := q09l_H (fun t => f (m02E1.symm t)) (m02E1 z)

/-- Its kernel. -/
def q09l_K (z : X 1) : ℂ := q09l_k (z 0)

lemma q09l_modMax_eq (Ξ : Finset (X 1)) (f : X 1 → ℂ) (z : X 1) :
    modMax q09l_T0 Ξ f z = q09l_mm Ξ (fun t => f (m02E1.symm t)) (m02E1 z) := by
  unfold modMax q09l_mm q09l_T0 dot
  simp only [Fin.sum_univ_one]
  rfl

lemma q09l_offX : OffSupportRep q09l_T0 q09l_K := by
  intro f hf
  have h := m02_E1_mp.quasiMeasurePreserving.ae (q09l_offR (q09l_test_of hf))
  filter_upwards [h] with z hz
  rintro ⟨δ, hδ, hzδ⟩
  have hz' := hz ⟨δ, hδ, fun t ht => hzδ _ (by rw [q09l_dist1]; exact ht)⟩
  show q09l_H _ (m02E1 z) = _
  rw [hz', ← m02_E1_mp.integral_comp m02E1.measurableEmbedding]
  congr 1; funext y
  simp only [q09l_K, MeasurableEquiv.symm_apply_apply]
  rfl

lemma q09l_linX : LinearOnTest q09l_T0 := by
  intro f g c hf hg
  have h := m02_E1_mp.quasiMeasurePreserving.ae (q09l_H_lin (q09l_test_memLp (q09l_test_of hf) 2)
    (q09l_test_memLp (q09l_test_of hg) 2) c)
  filter_upwards [h] with z hz
  exact hz

lemma q09l_czX : CZKernel q09l_K 1 := by
  intro z hz
  set t := z 0 with htdef
  have ht : t ≠ 0 := by
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [q09l_norm1] at this; exact abs_ne_zero.1 this
  set P : X 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hPz : ∀ v : X 1, P v = v 0 := fun v => rfl
  set kr : ℝ → ℝ := fun s => -(Real.pi * s)⁻¹ with hkr
  have hπt : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
  have hd : HasDerivAt kr (Real.pi / (Real.pi * t) ^ 2) t := by
    have h1 := ((hasDerivAt_id t).const_mul Real.pi).inv (by simpa using hπt)
    have h2 := h1.neg
    convert h2 using 1
    · funext s; simp [hkr]
    · simp only [id, mul_one, neg_div, neg_neg]
  have hdc : HasDerivAt (fun s => ((kr s : ℝ) : ℂ)) ((Real.pi / (Real.pi * t) ^ 2 : ℝ) : ℂ) t :=
    hd.ofReal_comp
  have hK : q09l_K = (fun s => ((kr s : ℝ) : ℂ)) ∘ P := rfl
  have hF := hdc.hasFDerivAt.comp z P.hasFDerivAt
  rw [← hK] at hF
  have hval : 0 < Real.pi / (Real.pi * t) ^ 2 := by positivity
  refine ⟨hF.differentiableAt, ?_, ?_⟩
  · rw [q09l_norm1]
    simp only [q09l_K, q09l_k, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv, abs_mul,
      abs_of_pos Real.pi_pos, Nat.cast_one, zpow_neg, zpow_one, one_mul, ← htdef]
    exact inv_anti₀ (abs_pos.2 ht) (le_mul_of_one_le_left (abs_nonneg _)
      (by linarith [Real.pi_gt_three]))
  · rw [hF.fderiv]
    have hb : ∀ v : X 1, ‖(ContinuousLinearMap.toSpanSingleton ℝ (((Real.pi / (Real.pi * t) ^ 2 : ℝ)) : ℂ)).comp P v‖
        ≤ (Real.pi / (Real.pi * t) ^ 2) * ‖v‖ := by
      intro v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, norm_smul,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hval, hPz, q09l_norm1, mul_comm]
    refine (ContinuousLinearMap.opNorm_le_bound _ hval.le hb).trans ?_
    · rw [q09l_norm1, show (-((1:ℕ):ℤ) - 1) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast,
        one_mul, ← htdef, sq_abs]
      rw [show Real.pi / (Real.pi * t) ^ 2 = (Real.pi * t ^ 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity)
        (by linarith [Real.pi_gt_three]))

/-- The weak-type constants. -/
def q09l_Bw (r : ℝ) : ℝ :=
  if h : 1 < r then 2 * Classical.choose (Hunt.carleson_bound_holds r h) else 0

lemma q09l_weakX (r : ℝ) (hr : r ∈ Ioo (1 : ℝ) 2) (Ξ : Finset (X 1)) :
    WeakTypeTest r (q09l_Bw r) (modMax q09l_T0 Ξ) := by
  intro f hf a ha
  have hr1 : 1 < r := hr.1
  obtain ⟨hC0, hC⟩ := Classical.choose_spec (Hunt.carleson_bound_holds r hr1)
  have hB : q09l_Bw r = 2 * Classical.choose (Hunt.carleson_bound_holds r hr1) := by
    simp [q09l_Bw, hr1]
  rw [hB]
  have e1 : {x | ENNReal.ofReal a < modMax q09l_T0 Ξ f x} =
      m02E1 ⁻¹' {s | ENNReal.ofReal a < q09l_mm Ξ (fun t => f (m02E1.symm t)) s} := by
    ext z; simp [q09l_modMax_eq]
  rw [e1, m02_E1_mp.measure_preimage_equiv,
    ← eLpNorm_comp_measurePreserving hf.1.aestronglyMeasurable m02_E1_mp.symm]
  exact q09l_weakR r _ hr1 hC Ξ (q09l_test_of hf) a ha

/-! ### Assembly -/

/-- The constants. -/
def q09l_C (B e : ℝ) : ℝ :=
  if e = 1 then Classical.choose (modulated_bounds_for_rubio_weights 1 1 B q09l_Bw).1
  else if h : -e ∈ Ioo (0 : ℝ) 1 then
    Classical.choose ((modulated_bounds_for_rubio_weights 1 1 B q09l_Bw).2 (-e) h)
  else Classical.choose (Hunt.carleson_bound_holds 2 one_lt_two)

lemma q09l_fin (B e : ℝ) (he : q09_ex e) (he0 : e ≠ 0) (w : ℝ → ℝ) (hw : Measurable w)
    (hpos : ∀ s, 0 < w s)
    (hM : ∀ᵐ s, maximal1E (fun y => ENNReal.ofReal (w y)) s ≤ ENNReal.ofReal (B * w s))
    (Ξ : Finset (X 1)) {g : ℝ → ℂ} (hg : q09l_Test g) :
    ∫⁻ s, q09l_mm Ξ g s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) ≤
      ENNReal.ofReal (q09l_C B e ^ 2 + 1) * ∫⁻ s, ENNReal.ofReal ‖g s‖ ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) := by
  set W : X 1 → ℝ := fun z => w (m02E1 z) with hW
  set f : X 1 → ℂ := fun z => g (m02E1 z) with hf
  have hWm : Measurable W := hw.comp m02E1.measurable
  have hcube : ∀ᵐ z ∂volume, cubeMaximal W z ≤ ENNReal.ofReal (B * W z) := by
    filter_upwards [m02_E1_mp.quasiMeasurePreserving.ae hM] with z hz
    rw [m02_cubeMaximal_eq]
    have h1 : (fun y => ‖W y‖ₑ) = fun y => ENNReal.ofReal (w (m02E1 y)) := by
      funext y; rw [Real.enorm_eq_ofReal (hpos _).le]
    rw [h1]
    exact (q09_cube_le_max1E (fun y => ENNReal.ofReal (w y)) z).trans hz
  have hQ7 := modulated_bounds_for_rubio_weights 1 1 B q09l_Bw
  have hhyp : ∀ r ∈ Ioo (1 : ℝ) 2, ∀ Ξ' : Finset (X 1), WeakTypeTest r (q09l_Bw r) (modMax q09l_T0 Ξ') :=
    fun r hr Ξ' => q09l_weakX r hr Ξ'
  have hft : TestFn f := q09l_test_to hg
  have hposW : ∀ᵐ z ∂volume, 0 < W z := Eventually.of_forall fun z => hpos _
  have hwn : weightedNorm (fun z => w (m02E1 z) ^ e) 2 (modMax q09l_T0 Ξ f) ≤
      ENNReal.ofReal (q09l_C B e) *
        weightedNorm (fun z => w (m02E1 z) ^ e) 2 (fun z => ENNReal.ofReal ‖f z‖) := by
    rcases he with rfl | ⟨he1, he2⟩
    · have hc : q09l_C B 1 = Classical.choose hQ7.1 := by simp [q09l_C]
      have h := (Classical.choose_spec hQ7.1).2 q09l_K q09l_T0 Ξ W f q09l_czX q09l_offX q09l_linX
        hhyp hWm hposW hcube hft
      have e1 : (fun z => w (m02E1 z) ^ (1:ℝ)) = W := by funext z; simp [hW]
      rw [e1, hc]; exact h
    · have hne : e ≠ 1 := by linarith
      have hθ : -e ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [lt_of_le_of_ne he2 he0], by linarith⟩
      have hc : q09l_C B e = Classical.choose (hQ7.2 (-e) hθ) := by simp [q09l_C, hne, hθ]
      have h := (Classical.choose_spec (hQ7.2 (-e) hθ)).2 q09l_K q09l_T0 Ξ W f q09l_czX q09l_offX
        q09l_linX hhyp hWm hposW hcube hft
      rw [hc]; simpa only [hW, neg_neg] using h
  unfold weightedNorm at hwn
  have hsq := q09_sq_of_wn _ hwn
  have hfg : (fun t => f (m02E1.symm t)) = g := funext fun t => by simp [hf]
  have hL : ∫⁻ z, modMax q09l_T0 Ξ f z ^ (2:ℝ) * ENNReal.ofReal (w (m02E1 z) ^ e) =
      ∫⁻ s, q09l_mm Ξ g s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) := by
    simp_rw [q09l_modMax_eq, hfg]
    exact m02_E1_mp.lintegral_comp_emb m02E1.measurableEmbedding
      (fun s => q09l_mm Ξ g s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e))
  have hR : ∫⁻ z, ENNReal.ofReal ‖f z‖ ^ (2:ℝ) * ENNReal.ofReal (w (m02E1 z) ^ e) =
      ∫⁻ s, ENNReal.ofReal ‖g s‖ ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) :=
    m02_E1_mp.lintegral_comp_emb m02E1.measurableEmbedding
      (fun s => ENNReal.ofReal ‖g s‖ ^ (2:ℝ) * ENNReal.ofReal (w s ^ e))
  rw [← hL, ← hR]; exact hsq

/-- Lower semicontinuity of `Φ` along perturbed sequences. -/
lemma q09l_liminf (Φ : ℝ≥0∞ → ℝ≥0∞) (hΦm : Monotone Φ) (hΦc : Continuous Φ) (x : ℝ≥0∞)
    (a b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0)) (h : ∀ k, x ≤ a k + b k) :
    Φ x ≤ liminf (fun k => Φ (a k)) atTop := by
  have hx : x ≤ liminf a atTop := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hev : ∀ᶠ k in atTop, b k < ε := (tendsto_order.1 hb).2 _ (by exact_mod_cast hε)
    calc x ≤ liminf (fun k => a k + ε) atTop :=
          le_liminf_of_le (by isBoundedDefault) (hev.mono fun k hk => (h k).trans (add_le_add le_rfl hk.le))
      _ = liminf a atTop + ε := liminf_add_const atTop a _ (by isBoundedDefault) (by isBoundedDefault)
  calc Φ x ≤ Φ (liminf a atTop) := hΦm hx
    _ = liminf (Φ ∘ a) atTop := hΦm.map_liminf_of_continuousAt a hΦc.continuousAt

lemma q09l_Φ_mono (W : ℝ≥0∞) : Monotone fun t : ℝ≥0∞ => t ^ (2:ℝ) * W :=
  fun _ _ h => mul_le_mul_left (ENNReal.rpow_le_rpow h (by norm_num)) _

lemma q09l_Φ_cont {W : ℝ≥0∞} (hW : W ≠ ⊤) : Continuous fun t : ℝ≥0∞ => t ^ (2:ℝ) * W :=
  (ENNReal.continuous_mul_const hW).comp (ENNReal.continuous_rpow_const)

lemma q09l_mm_aem (Ξ : Finset (X 1)) (g : ℝ → ℂ) : AEMeasurable (q09l_mm Ξ g) volume := by
  have e : q09l_mm Ξ g = fun s => ⨆ ξ : Ξ, ENNReal.ofReal ‖character ((ξ : X 1) 0 * s) *
      q09l_H (fun t => character (-((ξ : X 1) 0 * t)) * g t) s‖ := by
    funext s; unfold q09l_mm; rw [iSup_subtype']
  rw [e]
  refine AEMeasurable.iSup fun ξ => ENNReal.measurable_ofReal.comp_aemeasurable ?_
  exact ((continuous_character.comp (by fun_prop)).aestronglyMeasurable.mul
    (q09l_H_memLp _).aestronglyMeasurable).norm.aemeasurable

/-- Cutoffs of a Schwartz function. -/
def q09l_cut (φ : SchwartzMap ℝ ℂ) (n : ℕ) : ℝ → ℂ := (Icc (-(n:ℝ)) n).indicator φ

lemma q09l_cut_test (φ : SchwartzMap ℝ ℂ) (n : ℕ) : q09l_Test (q09l_cut φ n) := by
  obtain ⟨C, -, hC⟩ := φ.decay 0 0
  refine ⟨φ.continuous.measurable.indicator measurableSet_Icc,
    HasCompactSupport.intro isCompact_Icc fun x hx => indicator_of_notMem hx _, C, fun x => ?_⟩
  refine (norm_indicator_le_norm_self _ _).trans ?_
  simpa using hC x

lemma q09l_cut_Lp (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun n => eLpNorm (⇑φ - q09l_cut φ n) 2 volume) atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (⇑φ - q09l_cut φ n) volume := fun n =>
    φ.continuous.aestronglyMeasurable.sub (q09l_cut_test φ n).1.aestronglyMeasurable
  have he : ∀ n, eLpNorm (⇑φ - q09l_cut φ n) 2 volume =
      (∫⁻ y, ‖(⇑φ - q09l_cut φ n) y‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hm n)]
    norm_num
  simp_rw [he]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / (2:ℝ)) := (ENNReal.zero_rpow_of_pos (by norm_num)).symm
  rw [h0]
  refine ((ENNReal.continuous_rpow_const).tendsto 0).comp ?_
  have hfin : ∫⁻ y, ‖φ y‖ₑ ^ (2:ℝ) ≠ ⊤ := by
    have h := (φ.memLp 2).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      φ.continuous.aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h |>.ne
  have := tendsto_lintegral_of_dominated_convergence' (fun y => ‖φ y‖ₑ ^ (2:ℝ))
    (F := fun n y => ‖(⇑φ - q09l_cut φ n) y‖ₑ ^ (2:ℝ)) (f := fun _ => 0)
    (fun n => (hm n).enorm.pow_const _) ?_ hfin ?_
  · simpa using this
  · intro n
    refine ae_of_all _ fun y => ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    by_cases hy : y ∈ Icc (-(n:ℝ)) n
    · simp [q09l_cut, indicator_of_mem hy]
    · simp [q09l_cut, indicator_of_notMem hy]
  · refine ae_of_all _ fun y => ?_
    have hev : ∀ᶠ n : ℕ in atTop, ‖(⇑φ - q09l_cut φ n) y‖ₑ ^ (2:ℝ) = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_ge |y|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hy : y ∈ Icc (-(n:ℝ)) n := by
        rw [mem_Icc, ← abs_le]; exact hN.trans (by exact_mod_cast hn)
      simp [q09l_cut, indicator_of_mem hy, ENNReal.zero_rpow_of_pos two_pos]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)

lemma q09l_stepA (B e : ℝ) (he : q09_ex e) (he0 : e ≠ 0) (w : ℝ → ℝ) (hw : Measurable w)
    (hpos : ∀ s, 0 < w s)
    (hM : ∀ᵐ s, maximal1E (fun y => ENNReal.ofReal (w y)) s ≤ ENNReal.ofReal (B * w s))
    (Ξ : Finset (X 1)) (φ : SchwartzMap ℝ ℂ) :
    ∫⁻ s, (⨆ ξ ∈ Ξ, ENNReal.ofReal ‖multiplier1 (hilbertSymbol (ξ 0)) φ s‖) ^ (2:ℝ) *
        ENNReal.ofReal (w s ^ e) ≤
      ENNReal.ofReal (q09l_C B e ^ 2 + 1) *
        ∫⁻ s, ENNReal.ofReal ‖φ s‖ ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) := by
  have hφm : MemLp (⇑φ) 2 volume := φ.memLp 2
  have hcm : ∀ n, MemLp (q09l_cut φ n) 2 volume := fun n => q09l_test_memLp (q09l_cut_test φ n) 2
  have herr : Tendsto (fun n => eLpNorm (q09l_err Ξ φ (q09l_cut φ n) - 0) 2 volume) atTop (𝓝 0) := by
    have hb : ∀ n, eLpNorm (q09l_err Ξ φ (q09l_cut φ n) - 0) 2 volume ≤
        Ξ.card * eLpNorm (⇑φ - q09l_cut φ n) 2 volume := fun n => by
      rw [sub_zero]; exact q09l_err_eLp hφm (hcm n) Ξ
    have ht : Tendsto (fun n => (Ξ.card : ℝ≥0∞) * eLpNorm (⇑φ - q09l_cut φ n) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (q09l_cut_Lp φ) (Or.inr (ENNReal.natCast_ne_top Ξ.card))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => zero_le) hb
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero herr).exists_seq_tendsto_ae
  have hle := ae_all_iff.2 fun k => q09l_mm_le hφm (hcm (ns k)) Ξ
  have hf : fourier1 φ = ⇑(𝓕 φ : SchwartzMap ℝ ℂ) := by
    rw [l10_fourier1_eq, SchwartzMap.fourier_coe]
  have hsch := q09l_mm_schw φ.integrable hφm
    (by rw [hf]; exact (𝓕 φ : SchwartzMap ℝ ℂ).integrable) Ξ
  have hpt : ∀ᵐ s, (⨆ ξ ∈ Ξ, ENNReal.ofReal ‖multiplier1 (hilbertSymbol (ξ 0)) φ s‖) ^ (2:ℝ) *
      ENNReal.ofReal (w s ^ e) ≤
      liminf (fun k => q09l_mm Ξ (q09l_cut φ (ns k)) s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e)) atTop := by
    filter_upwards [hae, hle, hsch] with s h1 h2 h3
    rw [← h3]
    refine q09l_liminf (fun t => t ^ (2:ℝ) * ENNReal.ofReal (w s ^ e)) (q09l_Φ_mono _)
      (q09l_Φ_cont ENNReal.ofReal_ne_top) _ _
      (fun k => ENNReal.ofReal (q09l_err Ξ φ (q09l_cut φ (ns k)) s)) ?_ h2
    have := ENNReal.tendsto_ofReal h1
    simpa [Function.comp_def] using this
  calc ∫⁻ s, (⨆ ξ ∈ Ξ, ENNReal.ofReal ‖multiplier1 (hilbertSymbol (ξ 0)) φ s‖) ^ (2:ℝ) *
        ENNReal.ofReal (w s ^ e)
      ≤ ∫⁻ s, liminf (fun k => q09l_mm Ξ (q09l_cut φ (ns k)) s ^ (2:ℝ) *
          ENNReal.ofReal (w s ^ e)) atTop := lintegral_mono_ae hpt
    _ ≤ liminf (fun k => ∫⁻ s, q09l_mm Ξ (q09l_cut φ (ns k)) s ^ (2:ℝ) *
          ENNReal.ofReal (w s ^ e)) atTop :=
        lintegral_liminf_le' fun k => ((q09l_mm_aem Ξ _).pow_const _).mul
          (ENNReal.measurable_ofReal.comp (hw.pow_const e)).aemeasurable
    _ ≤ _ := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
        refine (q09l_fin B e he he0 w hw hpos hM Ξ (q09l_cut_test φ (ns k))).trans ?_
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun s => ?_) zero_le
        exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (norm_indicator_le_norm_self _ _)) (by norm_num)) _

/-- The one-dimensional weighted `L²` Carleson bound for weights `w ∈ A₁` (in the
`maximal1E` sense) and `w^{-θ}`, `0 ≤ θ < 1`, with constants depending only on `B` and the
exponent (`carleson_hilbert_and_smooth_truncation` inserted in
`modulated_bounds_for_rubio_weights` for `C_H` on the line). -/
lemma q09_line_carl : ∃ A : ℝ → ℝ → ℝ, ∀ B e, q09_ex e → 0 < A B e ∧
    ∀ w : ℝ → ℝ, Measurable w → (∀ s, 0 < w s) →
    (∀ᵐ s, maximal1E (fun y => ENNReal.ofReal (w y)) s ≤ ENNReal.ofReal (B * w s)) →
    ∀ φ : SchwartzMap ℝ ℂ,
      ∫⁻ s, carleson1 φ s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) ≤
        ENNReal.ofReal (A B e) * ∫⁻ s, ENNReal.ofReal ‖φ s‖ ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) := by
  refine ⟨fun B e => q09l_C B e ^ 2 + 1, fun B e he => ⟨by positivity, fun w hw hpos hM φ => ?_⟩⟩
  by_cases he0 : e = 0
  · subst he0
    have hc : q09l_C B 0 = Classical.choose (Hunt.carleson_bound_holds 2 one_lt_two) := by
      simp [q09l_C]
    obtain ⟨-, hC⟩ := Classical.choose_spec (Hunt.carleson_bound_holds 2 one_lt_two)
    show _ ≤ ENNReal.ofReal (q09l_C B 0 ^ 2 + 1) * _
    rw [hc]
    set C := Classical.choose (Hunt.carleson_bound_holds 2 one_lt_two)
    simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    have h1 := Hunt.h11_pow_of_le (A := ∫⁻ x, carleson1 φ x ^ (2:ℝ)) two_pos (hC φ)
    have h2 : eLpNorm (⇑φ) (ENNReal.ofReal 2) volume ^ (2:ℝ) = ∫⁻ s, ENNReal.ofReal ‖φ s‖ ^ (2:ℝ) := by
      rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        φ.continuous.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        show (1 / (2:ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one]
      simp_rw [ofReal_norm]
    calc ∫⁻ s, carleson1 φ s ^ (2:ℝ)
        ≤ (ENNReal.ofReal C * eLpNorm (⇑φ) (ENNReal.ofReal 2) volume) ^ (2:ℝ) := h1
      _ = ENNReal.ofReal C ^ (2:ℝ) * ∫⁻ s, ENNReal.ofReal ‖φ s‖ ^ (2:ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h2]
      _ ≤ ENNReal.ofReal (C ^ 2 + 1) * ∫⁻ s, ENNReal.ofReal ‖φ s‖ ^ (2:ℝ) :=
          mul_le_mul_left (q09_ofReal_sq_le C) _
  · obtain ⟨qe, hqe⟩ := exists_surjective_nat ℚ
    set F : ℕ → ℝ → ℝ≥0∞ := fun j s => ENNReal.ofReal ‖multiplier1 (hilbertSymbol (qe j)) φ s‖
      with hF
    set G : ℕ → ℝ → ℝ≥0∞ := fun N s => ⨆ j ∈ Finset.range N, F j s with hG
    have hcar : ∀ s, carleson1 φ s = ⨆ j, F j s := by
      intro s
      unfold carleson1
      rw [q09_iSup_rat (fun τ => ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ) φ s‖)
        (ENNReal.continuous_ofReal.comp (q09_mult_tau_cont φ s).norm)]
      exact (hqe.iSup_comp (fun q : ℚ => ENNReal.ofReal ‖multiplier1 (hilbertSymbol q) φ s‖)).symm
    have hGmono : ∀ s, Monotone fun N => G N s := fun s N M hNM =>
      biSup_mono fun j hj => Finset.range_mono hNM hj
    have hGsup : ∀ s, ⨆ N, G N s = carleson1 φ s := by
      intro s; rw [hcar]
      refine le_antisymm (iSup_le fun N => iSup₂_le fun j _ => le_iSup (fun j => F j s) j)
        (iSup_le fun j => ?_)
      exact le_iSup_of_le (j + 1) (le_iSup₂_of_le j (Finset.mem_range.2 (Nat.lt_succ_self j)) le_rfl)
    have hlimG : ∀ s, Tendsto (fun N => G N s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e)) atTop
        (𝓝 (carleson1 φ s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e))) := by
      intro s
      have := tendsto_atTop_iSup (hGmono s)
      rw [hGsup] at this
      exact ((q09l_Φ_cont ENNReal.ofReal_ne_top).tendsto _).comp this
    have hGm : ∀ N, Measurable (G N) := fun N => Measurable.iSup fun j => Measurable.iSup fun _ =>
      ENNReal.measurable_ofReal.comp ((q09l_mult_cont φ _).measurable.norm)
    have hGle : ∀ N, ∫⁻ s, G N s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) ≤
        ENNReal.ofReal (q09l_C B e ^ 2 + 1) *
          ∫⁻ s, ENNReal.ofReal ‖φ s‖ ^ (2:ℝ) * ENNReal.ofReal (w s ^ e) := by
      intro N
      refine le_trans (lintegral_mono fun s => ?_) (q09l_stepA B e he he0 w hw hpos hM
        ((Finset.range N).image (fun j => m02E1.symm (qe j : ℝ))) φ)
      refine q09l_Φ_mono _ ?_
      refine iSup₂_le fun j hj => ?_
      exact le_iSup₂_of_le (m02E1.symm (qe j : ℝ)) (Finset.mem_image_of_mem _ hj) le_rfl
    calc ∫⁻ s, carleson1 φ s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e)
        = ∫⁻ s, liminf (fun N => G N s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e)) atTop :=
          lintegral_congr fun s => ((hlimG s).liminf_eq).symm
      _ ≤ liminf (fun N => ∫⁻ s, G N s ^ (2:ℝ) * ENNReal.ofReal (w s ^ e)) atTop :=
          lintegral_liminf_le fun N => ((hGm N).pow_const _).mul
            (ENNReal.measurable_ofReal.comp (hw.pow_const e))
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hGle)

/-- Weighted `L²` bound for `C_H^{(i)}` on the plane. -/
lemma q09_plane_carl : ∃ A : ℝ → ℝ → ℝ, ∀ B e, q09_ex e → 0 < A B e ∧
    ∀ (i : Fin 2) (u : Plane → ℝ), Measurable u → (∀ x, 0 < u x) →
    (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) →
    ∀ f : SchwartzMap Plane ℂ,
      ∫⁻ x, coordCarleson i f x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) ≤
        ENNReal.ofReal (A B e) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (u x ^ e) := by
  obtain ⟨A, hA⟩ := q09_line_carl
  refine ⟨A, fun B e he => ⟨(hA B e he).1, fun i u hu hpos hM f => ?_⟩⟩
  have hwm : Measurable fun x => ENNReal.ofReal (u x ^ e) :=
    ENNReal.measurable_ofReal.comp (hu.pow_const _)
  have hfm : Measurable fun x => ENNReal.ofReal ‖f x‖ :=
    ENNReal.measurable_ofReal.comp f.continuous.norm.measurable
  refine q09_fubini i (fun x => coordCarleson i f x ^ (2:ℝ) * ENNReal.ofReal (u x ^ e))
    (fun x => ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (u x ^ e))
    (((q09_carl_meas i f).pow_const _).mul hwm) ((hfm.pow_const _).mul hwm) _ ?_
  filter_upwards [q09_slice_A1 i u B hu hpos hM] with t ht
  obtain ⟨φ, hφ⟩ := q09_slice_schwartz f i t
  have hC : ∀ s, coordCarleson i f (q09_pt i s t) = carleson1 φ s := by
    intro s
    simp only [coordCarleson, q09_slice_pt, q09_pt_i]
    congr 1
    funext y; rw [hφ]
  simp only [hC, ← hφ]
  exact (hA B e he).2 (fun s => u (q09_pt i s t)) (hu.comp (q09_pt_meas_s i t)) (fun s => hpos _)
    ht φ

/-- The vector-valued bound for `C_H^{(i)}` on Schwartz inputs. -/
lemma q09_vec_carl (p : ℝ) (hp : 1 < p) : ∃ C > 0, ∀ (i : Fin 2) (n : ℕ)
    (f : Fin n → SchwartzMap Plane ℂ),
    nonnegativeLpNorm volume p (sqFun fun j => coordCarleson i (f j)) ≤
      ENNReal.ofReal C * nonnegativeLpNorm volume p (sqFun fun j x => ENNReal.ofReal ‖f j x‖) := by
  obtain ⟨A, hA⟩ := q09_plane_carl
  obtain ⟨C, hC, hV⟩ := q09_vec p hp A
  refine ⟨C, hC, fun i n f => hV n _ _ (fun j => q09_carl_meas i (f j))
    (fun j => ENNReal.measurable_ofReal.comp (f j).continuous.norm.measurable)
    (fun j x => ENNReal.ofReal_ne_top) fun u B hu hpos hM e he j => ?_⟩
  exact (hA B e he).2 i u hu hpos hM (f j)

/-! ### Assembly -/

lemma q09_strong_le (g : Plane → ℝ) (hg : Measurable g) (x : Plane) :
    strongMaximal g x ≤ q09_cmax 0 (q09_cmax 1 fun z => ENNReal.ofReal |g z|) x := by
  refine (m02_strong_le g hg x).trans (le_of_eq ?_)
  simp [firstMaximalE, secondMaximal, q09_cmax, slice]

lemma q09_coordMax_eq (i : Fin 2) (f : Plane → ℂ) :
    coordMaximal i f = q09_cmax i fun z => ENNReal.ofReal ‖f z‖ := by
  funext x
  simp only [coordMaximal, q09_cmax, m02_maximal1_eq, ofReal_norm]

/-- Finite-family square estimates for every operator in `VecOp`, `1 < p < ∞`,
uniformly in the family (constant chosen before the operator, `n` and the inputs). -/
theorem vector_carleson_and_strong_maximal (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ (T : VecOp) (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ),
      nonnegativeLpNorm volume p (sqFun (fun j ↦ T.apply (f j))) ≤
        ENNReal.ofReal C *
          nonnegativeLpNorm volume p (sqFun (fun j x ↦ ENNReal.ofReal ‖f j x‖)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨Cm, hCm, hM⟩ := q09_vec_max p hp
  obtain ⟨Cc, hCc, hCa⟩ := q09_vec_carl p hp
  refine ⟨(1 + Cm) ^ 2 * (1 + Cc), by positivity, fun T n f => ?_⟩
  set N := nonnegativeLpNorm volume p (sqFun (fun j x ↦ ENNReal.ofReal ‖f j x‖)) with hN
  have hfm : ∀ j, Measurable fun x => ENNReal.ofReal ‖f j x‖ := fun j =>
    ENNReal.measurable_ofReal.comp (f j).continuous.norm.measurable
  -- `M_S` applied to a family of measurable real functions
  have hS : ∀ g : Fin n → Plane → ℝ, (∀ j, Measurable (g j)) →
      nonnegativeLpNorm volume p (sqFun fun j => strongMaximal (g j)) ≤
        ENNReal.ofReal (Cm * Cm) *
          nonnegativeLpNorm volume p (sqFun fun j x => ENNReal.ofReal |g j x|) := by
    intro g hg
    have hgm : ∀ j, Measurable fun z => ENNReal.ofReal |g j z| := fun j =>
      ENNReal.measurable_ofReal.comp (hg j).abs
    calc nonnegativeLpNorm volume p (sqFun fun j => strongMaximal (g j))
        ≤ nonnegativeLpNorm volume p
            (sqFun fun j => q09_cmax 0 (q09_cmax 1 fun z => ENNReal.ofReal |g j z|)) :=
          q09_norm_mono _ hp0 (q09_sqFun_mono fun j x => q09_strong_le (g j) (hg j) x)
      _ ≤ ENNReal.ofReal Cm * nonnegativeLpNorm volume p
            (sqFun fun j => q09_cmax 1 fun z => ENNReal.ofReal |g j z|) :=
          hM 0 n _ fun j => q09_cmax_meas 1 _ (hgm j)
      _ ≤ ENNReal.ofReal Cm * (ENNReal.ofReal Cm * nonnegativeLpNorm volume p
            (sqFun fun j x => ENNReal.ofReal |g j x|)) := by
          gcongr; exact hM 1 n _ hgm
      _ = _ := by rw [ENNReal.ofReal_mul hCm.le, mul_assoc]
  have hA1 : 1 ≤ (1 + Cm) ^ 2 := by nlinarith
  have hA2 : Cm * Cm ≤ (1 + Cm) ^ 2 := by nlinarith
  have hB1 : (1 + Cm) ^ 2 ≤ (1 + Cm) ^ 2 * (1 + Cc) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hB2 : 1 + Cc ≤ (1 + Cm) ^ 2 * (1 + Cc) := le_mul_of_one_le_left (by positivity) hA1
  have h1 : Cc ≤ (1 + Cm) ^ 2 * (1 + Cc) := by linarith
  have h2 : Cm ≤ (1 + Cm) ^ 2 * (1 + Cc) := by nlinarith
  have h3 : Cm * Cm ≤ (1 + Cm) ^ 2 * (1 + Cc) := by linarith
  have h4 : Cm * Cm * Cc ≤ (1 + Cm) ^ 2 * (1 + Cc) :=
    mul_le_mul hA2 (by linarith) hCc.le (by positivity)
  cases T with
  | carleson i =>
    exact (hCa i n f).trans (by gcongr)
  | coordMax i =>
    simp only [VecOp.apply, q09_coordMax_eq]
    exact (hM i n _ hfm).trans (by gcongr)
  | strong =>
    simp only [VecOp.apply]
    refine (hS (fun j y => ‖f j y‖) fun j => (f j).continuous.norm.measurable).trans ?_
    simp only [abs_norm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h3) _
  | strongCarleson i =>
    simp only [VecOp.apply]
    refine (hS (fun j y => (coordCarleson i (f j) y).toReal)
      fun j => (q09_carl_meas i (f j)).ennreal_toReal).trans ?_
    calc ENNReal.ofReal (Cm * Cm) * nonnegativeLpNorm volume p
          (sqFun fun j x => ENNReal.ofReal |(coordCarleson i (f j) x).toReal|)
        ≤ ENNReal.ofReal (Cm * Cm) * nonnegativeLpNorm volume p
          (sqFun fun j => coordCarleson i (f j)) := by
          gcongr
          refine q09_norm_mono _ hp0 (q09_sqFun_mono fun j x => ?_)
          rw [abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      _ ≤ ENNReal.ofReal (Cm * Cm) * (ENNReal.ofReal Cc * N) := by gcongr; exact hCa i n f
      _ = ENNReal.ofReal (Cm * Cm * Cc) * N := by
          rw [ENNReal.ofReal_mul (mul_nonneg hCm.le hCm.le : 0 ≤ Cm * Cm), ENNReal.ofReal_mul hCm.le]; ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal h4) _

lemma q10_apply_meas (T : VecOp) (f : SchwartzMap Plane ℂ) : Measurable (T.apply f) := by
  cases T with
  | carleson i => exact q09_carl_meas i f
  | coordMax i =>
    simp only [VecOp.apply, q09_coordMax_eq]
    exact q09_cmax_meas i _ (ENNReal.measurable_ofReal.comp f.continuous.norm.measurable)
  | strong => exact m02_strong_measurable _
  | strongCarleson i => exact m02_strong_measurable _

/-- Monotone convergence for `ENNReal` square functions of countable families. -/
lemma q10_mct {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 0 < p)
    (g : ℕ → α → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) (X : ℝ≥0∞)
    (h : ∀ n, nonnegativeLpNorm μ p
      (fun x ↦ (∑ j ∈ Finset.range n, g j x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤ X) :
    nonnegativeLpNorm μ p (fun x ↦ (∑' j, g j x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤ X := by
  set φ : ℝ≥0∞ → ℝ≥0∞ := fun t => (t ^ (1 / 2 : ℝ)) ^ p with hφ
  have hφm : Monotone φ := fun a b hab =>
    ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow hab (by norm_num)) hp.le
  have hφc : Continuous φ :=
    (ENNReal.continuous_rpow_const).comp ENNReal.continuous_rpow_const
  have hφ0 : φ ⊥ = ⊥ := by
    simp only [hφ, bot_eq_zero]
    rw [ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_rpow_of_pos hp]
  set G : ℕ → α → ℝ≥0∞ := fun n x => φ (∑ j ∈ Finset.range n, g j x ^ (2 : ℝ)) with hG
  have hGm : ∀ n, Measurable (G n) := fun n =>
    ((Finset.measurable_sum _ fun j _ => (hg j).pow_const _).pow_const _).pow_const _
  have hGmono : Monotone G := fun m n hmn x =>
    hφm (Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
  have hpt : ∀ x, ((∑' j, g j x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p = ⨆ n, G n x := by
    intro x
    rw [ENNReal.tsum_eq_iSup_nat]
    exact hφm.map_iSup_of_continuousAt hφc.continuousAt hφ0
  have hle : ∀ n, ∫⁻ x, G n x ∂μ ≤ X ^ p := by
    intro n
    have h1 := h n
    unfold nonnegativeLpNorm at h1
    have h2 := ENNReal.rpow_le_rpow h1 hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
  unfold nonnegativeLpNorm
  simp_rw [hpt]
  rw [lintegral_iSup hGm hGmono]
  calc (⨆ n, ∫⁻ x, G n x ∂μ) ^ (1 / p) ≤ (X ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (iSup_le hle) (by positivity)
    _ = X := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

lemma q10_eLp {g : Plane → ℝ} (hg : AEStronglyMeasurable g volume) (h0 : ∀ x, 0 ≤ g x)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) volume =
      nonnegativeLpNorm volume p (fun x => ENNReal.ofReal (g x)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp.le]
  unfold nonnegativeLpNorm
  simp_rw [Real.enorm_of_nonneg (h0 _)]

lemma q10_ofReal_sqrt {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ENNReal.ofReal (Real.sqrt (∑ i, t i ^ 2)) =
      (∑ i, ENNReal.ofReal (t i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (ht i) (by norm_num), Real.rpow_two]

/-- Minkowski for finite `ℓ²` sums. -/
lemma q10_mink {n : ℕ} (a b : Fin n → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  have hY : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hZ : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hexp : ∑ i, (a i + b i) ^ 2 = ∑ i, a i ^ 2 + ∑ i, b i ^ 2 + 2 * ∑ i, a i * b i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc Real.sqrt (∑ i, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hexp, add_sq, Real.sq_sqrt hY, Real.sq_sqrt hZ]
        linarith
    _ = _ := Real.sqrt_sq (by positivity)

lemma q10_hc_eq (f : Plane → ℂ) :
    horizontalCarleson f = fun y => (coordCarleson 0 f y).toReal := by
  funext y
  simp [horizontalCarleson, coordCarleson, carleson1, horizontalMultiplier, slice]

/-- Part (a) of `vector_countable_and_exceptional_envelope`: countable families. -/
lemma q10_partA : ∀ p : ℝ, 1 < p → ∃ C > 0, ∀ (T : VecOp) (f : ℕ → SchwartzMap Plane ℂ),
      nonnegativeLpNorm volume p (fun x ↦ (∑' j, T.apply (f j) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal C * nonnegativeLpNorm volume p
          (fun x ↦ (∑' j, ENNReal.ofReal ‖f j x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
  intro p hp
  obtain ⟨C, hC, hQ⟩ := vector_carleson_and_strong_maximal p hp
  have hp0 : 0 < p := by linarith
  refine ⟨C, hC, fun T f => ?_⟩
  refine q10_mct volume hp0 (fun j => T.apply (f j)) (fun j => q10_apply_meas T (f j)) _
    fun n => ?_
  have h1 := hQ T n (fun j => f j)
  have e1 : (fun x ↦ (∑ j ∈ Finset.range n, T.apply (f j) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) =
      sqFun (fun (j : Fin n) ↦ T.apply (f j)) := by
    funext x
    simp only [sqFun]
    rw [Fin.sum_univ_eq_sum_range (fun j => T.apply (f j) x ^ (2 : ℝ)) n]
  rw [e1]
  refine h1.trans ?_
  gcongr
  refine q09_norm_mono _ hp0 fun x => ?_
  simp only [sqFun]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [Fin.sum_univ_eq_sum_range (fun j => ENNReal.ofReal ‖f j x‖ ^ (2 : ℝ)) n]
  exact ENNReal.sum_le_tsum _

/-- Part (b) of `vector_countable_and_exceptional_envelope`: the exceptional-set envelope. -/
lemma q10_partB : ∀ p₀ : ℝ, 1 < p₀ → ∃ C > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ),
      MemLp (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ∧
      eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume +
          nonnegativeLpNorm volume p₀ (strongMaximal (exceptionalEnvelope f)) ≤
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p₀) volume := by
  intro p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨C9, hC9, hQ⟩ := vector_carleson_and_strong_maximal p hp
  set K := m02K1 p * m02K1 p with hK
  have hKpos : 0 < K := mul_pos (m02_K1_pos p hp) (m02_K1_pos p hp)
  refine ⟨(1 + K ^ (1 / p)) * (2 * C9), by positivity, fun n f => ?_⟩
  have hHm : Measurable (exceptionalEnvelope f) := (v07_env_lsc f).measurable
  have hSm : Measurable fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ => (f i).continuous.norm.measurable.pow_const 2)
  have hAm : Measurable fun x ↦ Real.sqrt (∑ i, (realStrong (horizontalCarleson (f i)) x) ^ 2) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ => (v07_realStrong_meas _).pow_const 2)
  have hBm : Measurable fun x ↦ Real.sqrt (∑ i, (realStrong (fun y ↦ ‖f i y‖) x) ^ 2) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ => (v07_realStrong_meas _).pow_const 2)
  have hS_eq : eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume =
      nonnegativeLpNorm volume p (sqFun fun j x => ENNReal.ofReal ‖f j x‖) := by
    rw [q10_eLp hSm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) hp0]
    congr 1
    funext x
    exact q10_ofReal_sqrt (fun i => ‖f i x‖) (fun i => norm_nonneg _)
  have hA : eLpNorm (fun x ↦ Real.sqrt (∑ i, (realStrong (horizontalCarleson (f i)) x) ^ 2))
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C9 *
        eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume := by
    rw [q10_eLp hAm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) hp0, hS_eq]
    refine le_trans (q09_norm_mono _ hp0 fun x => ?_) (hQ (VecOp.strongCarleson 0) n f)
    rw [q10_ofReal_sqrt (fun i => realStrong (horizontalCarleson (f i)) x)
      (fun i => v07_realStrong_nonneg _ _)]
    refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ =>
      ENNReal.rpow_le_rpow ?_ (by norm_num)) (by norm_num)
    simp only [VecOp.apply, realStrong, q10_hc_eq]
    exact ENNReal.ofReal_toReal_le
  have hB : eLpNorm (fun x ↦ Real.sqrt (∑ i, (realStrong (fun y ↦ ‖f i y‖) x) ^ 2))
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C9 *
        eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume := by
    rw [q10_eLp hBm.aestronglyMeasurable (fun x => Real.sqrt_nonneg _) hp0, hS_eq]
    refine le_trans (q09_norm_mono _ hp0 fun x => ?_) (hQ VecOp.strong n f)
    rw [q10_ofReal_sqrt (fun i => realStrong (fun y ↦ ‖f i y‖) x)
      (fun i => v07_realStrong_nonneg _ _)]
    refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ =>
      ENNReal.rpow_le_rpow ?_ (by norm_num)) (by norm_num)
    simp only [VecOp.apply, realStrong]
    exact ENNReal.ofReal_toReal_le
  have hpt : ∀ x, ‖exceptionalEnvelope f x‖ ≤
      ((fun x ↦ Real.sqrt (∑ i, (realStrong (horizontalCarleson (f i)) x) ^ 2)) +
        (fun x ↦ Real.sqrt (∑ i, (realStrong (fun y ↦ ‖f i y‖) x) ^ 2))) x := by
    intro x
    rw [Real.norm_of_nonneg (v07_env_nonneg f x)]
    exact q10_mink (fun i => realStrong (horizontalCarleson (f i)) x)
      (fun i => realStrong (fun y ↦ ‖f i y‖) x)
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hH : eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * C9) *
        eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume :=
    calc eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume
        ≤ eLpNorm ((fun x ↦ Real.sqrt (∑ i, (realStrong (horizontalCarleson (f i)) x) ^ 2)) +
            (fun x ↦ Real.sqrt (∑ i, (realStrong (fun y ↦ ‖f i y‖) x) ^ 2)))
            (ENNReal.ofReal p) volume := eLpNorm_mono_real hHm.aestronglyMeasurable hpt
      _ ≤ _ := eLpNorm_add_le hP1
      _ ≤ _ := add_le_add hA hB
      _ = _ := by
        rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hM : nonnegativeLpNorm volume p (strongMaximal (exceptionalEnvelope f)) ≤
      ENNReal.ofReal (K ^ (1 / p)) * eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume := by
    have hint := m02_strong_int (exceptionalEnvelope f) hHm p hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hHm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    unfold nonnegativeLpNorm
    rw [← ENNReal.ofReal_rpow_of_nonneg hKpos.le (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow hint (by positivity)
  have hsum : MemLp (fun x => ∑ i, ‖f i x‖) (ENNReal.ofReal p) volume :=
    memLp_finsetSum _ fun i _ => ((f i).memLp (ENNReal.ofReal p) volume).norm
  have hSmem : MemLp (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume := by
    refine hsum.mono' hSm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (∑ i, ‖f i x‖ ^ 2) ≤ Real.sqrt ((∑ i, ‖f i x‖) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
      _ = _ := Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hSfin := hSmem.eLpNorm_lt_top
  have hHfin : eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume < ⊤ :=
    lt_of_le_of_lt hH (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSfin)
  refine ⟨hHfin, ?_⟩
  calc eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume +
        nonnegativeLpNorm volume p (strongMaximal (exceptionalEnvelope f))
      ≤ eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume +
        ENNReal.ofReal (K ^ (1 / p)) * eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume := by
        gcongr
    _ = (1 + ENNReal.ofReal (K ^ (1 / p))) *
        eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p) volume := by ring
    _ ≤ (1 + ENNReal.ofReal (K ^ (1 / p))) * (ENNReal.ofReal (2 * C9) *
        eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- (a) Countable families, as increasing finite sums (`ENNReal` series).
(b) The envelope `H` of the exceptional set (`common_exceptional_set`):
`‖H‖_{p₀} + ‖M_S H‖_{p₀} ≤ C ‖(∑|f_ℓ|²)^{1/2}‖_{p₀}`, and `H ∈ L^{p₀}`. (c) Given the
Littlewood–Paley input square bound `‖(∑|f_ℓ|²)^{1/2}‖_{p₀} ≤ B|F|^{1/p₀}`, the exact norm
hypotheses of the exceptional-set construction (`common_exceptional_set`,
`RestrictedModelBound`) hold with an explicit `A`, and the
exceptional set at `λ = C₀(|F|/|G|)^{1/p₀}` has measure at most `|G|/40`. -/
theorem vector_countable_and_exceptional_envelope :
    (∀ p : ℝ, 1 < p → ∃ C > 0, ∀ (T : VecOp) (f : ℕ → SchwartzMap Plane ℂ),
      nonnegativeLpNorm volume p (fun x ↦ (∑' j, T.apply (f j) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal C * nonnegativeLpNorm volume p
          (fun x ↦ (∑' j, ENNReal.ofReal ‖f j x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) ∧
    (∀ p₀ : ℝ, 1 < p₀ → ∃ C > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ),
      MemLp (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ∧
      eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume +
          nonnegativeLpNorm volume p₀ (strongMaximal (exceptionalEnvelope f)) ≤
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p₀) volume) ∧
    (∀ p₀ B : ℝ, 1 < p₀ → 0 < B → ∃ A > 0, ∃ C₀ > 0,
      ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (F G : Set Plane),
      finitePositive F → finitePositive G →
      eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p₀) volume ≤
        ENNReal.ofReal B * (volume F) ^ (1 / p₀) →
      MemLp (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ∧
      eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ≤
        ENNReal.ofReal A * (volume F) ^ (1 / p₀) ∧
      volume (exceptionalSet (exceptionalEnvelope f) (C₀ * (volumeR F / volumeR G) ^ (1 / p₀))) ≤
        volume G / 40) := by
  refine ⟨q10_partA, q10_partB, ?_⟩
  intro p₀ B hp₀ hB
  obtain ⟨C, hC, hb⟩ := q10_partB p₀ hp₀
  obtain ⟨C₀, hC₀, hmeas⟩ := v07_measure p₀ (C * B) hp₀ (mul_pos hC hB)
  refine ⟨C * B, mul_pos hC hB, C₀, hC₀, fun n f F G hF hG hin => ?_⟩
  obtain ⟨hmem, hle⟩ := hb n f
  have hH : eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ≤
      ENNReal.ofReal (C * B) * (volume F) ^ (1 / p₀) :=
    calc eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume
        ≤ eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume +
          nonnegativeLpNorm volume p₀ (strongMaximal (exceptionalEnvelope f)) := le_self_add
      _ ≤ _ := hle
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal B * (volume F) ^ (1 / p₀)) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  exact ⟨hmem, hH, hmeas _ (v07_env_lsc f).measurable F G hF hG hH⟩

end RectangleFourierSum.Internal.Vector
