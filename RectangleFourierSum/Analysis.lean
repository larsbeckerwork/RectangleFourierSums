module

public import RectangleFourierSum.Completion
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
/-! # Analytic reduction

The analytic reduction: dyadic and Littlewood--Paley decompositions, density, the
torus transference, and `parabolic_maximal_conditional`, which proves the main
conclusions from finite rational restricted bounds, interpolation, transference and density. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate FourierTransform NNReal
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

def carleson1 (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ τ : ℝ, ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ) f x‖
def CarlesonBound (p C : ℝ) : Prop := ∀ f : SchwartzMap ℝ ℂ,
  nonnegativeLpNorm volume p (carleson1 f) ≤ ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume

lemma d01_eLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℂ)
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2:ℝ≥0)) (by norm_num) hf
  simpa using h

lemma d01_finv (h : ℝ → ℂ) (x : ℝ) : 𝓕⁻ h x = ∫ ξ, h ξ * character (x * ξ) := by
  rw [Real.fourierInv_eq]
  congr 1; ext ξ
  rw [Circle.smul_def, w08_char_eq, smul_eq_mul, mul_comm]
  congr 3

lemma d01_planch_eq (h : ℝ → ℂ) (h1 : Integrable h) (h2 : MemLp h 2) :
    ∫⁻ x, ‖∫ ξ, h ξ * character (x * ξ)‖ₑ ^ 2 = ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 := by
  have hae := w08_L2inv_ae h h1 h2
  set g := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (h2.toLp h)
  have e1 : eLpNorm (𝓕⁻ h) 2 volume = eLpNorm h 2 volume := by
    rw [← eLpNorm_congr_ae hae]
    have := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map (h2.toLp h)
    rw [Lp.norm_def, Lp.norm_def] at this
    rw [← eLpNorm_congr_ae h2.coeFn_toLp]
    exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp this
  have hm : AEStronglyMeasurable (𝓕⁻ h) volume :=
    (Lp.aestronglyMeasurable g).congr hae
  rw [← d01_eLp2 h h2.aestronglyMeasurable]
  rw [← e1, d01_eLp2 _ hm]
  simp_rw [d01_finv]

lemma d01_planch (h : ℝ → ℂ) (h1 : Integrable h) :
    ∫⁻ x, ‖∫ ξ, h ξ * character (x * ξ)‖ₑ ^ 2 ≤ ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 := by
  by_cases hfin : ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 = (∞:ℝ≥0∞)
  · rw [hfin]; exact le_top
  have h2 : MemLp h 2 := by
    rw [memLp_iff]
    have := d01_eLp2 h h1.1
    rw [lt_top_iff_ne_top]
    intro htop; rw [htop] at this; simp at this; exact hfin this.symm
  exact (d01_planch_eq h h1 h2).le

lemma d01_tail (u : ℝ → ℝ≥0∞) (hu : AEMeasurable u) (hfin : ∫⁻ ξ, u ξ ≠ (∞:ℝ≥0∞))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∫⁻ ξ, (Icc (-R) R)ᶜ.indicator u ξ ≤ ε := by
  have ht : Tendsto (fun n : ℕ ↦ ∫⁻ ξ, (Icc (-(n:ℝ)) n)ᶜ.indicator u ξ) atTop
      (𝓝 (∫⁻ _ : ℝ, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence' u
      (fun n ↦ hu.indicator measurableSet_Icc.compl)
      (fun n ↦ Filter.Eventually.of_forall fun ξ ↦ indicator_le_self _ _ ξ) hfin
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil |ξ|)] with n hn
    have hξ : ξ ∈ Icc (-(n:ℝ)) n := by
      have := (Nat.ceil_le).1 hn
      exact abs_le.1 this
    simp [hξ]
  rw [lintegral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, by positivity, hn⟩

lemma d01_approx (h : ℝ → ℂ) (h1 : Integrable h) (h2 : MemLp h 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ψ : SchwartzMap ℝ ℂ,
      eLpNorm (fun ξ ↦ ψ ξ - h ξ) 1 volume ≤ ENNReal.ofReal (2 * δ) ∧
      eLpNorm (fun ξ ↦ ψ ξ - h ξ) 2 volume ≤ ENNReal.ofReal (2 * δ) := by
  have hm := h1.aestronglyMeasurable
  -- tail
  have hfin1 : ∫⁻ ξ, ‖h ξ‖ₑ ≠ (∞:ℝ≥0∞) := h1.2.ne
  have hfin2 : ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 ≠ (∞:ℝ≥0∞) := by
    rw [← d01_eLp2 h hm]; exact ENNReal.pow_ne_top h2.ne
  obtain ⟨R, hR0, hR⟩ := d01_tail (fun ξ ↦ ‖h ξ‖ₑ + ‖h ξ‖ₑ ^ 2)
    (hm.enorm.add (hm.enorm.pow_const 2))
    (by rw [lintegral_add_left' hm.enorm]; exact ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩)
    (ENNReal.ofReal (min δ (δ ^ 2))) (by simp [hδ])
  set S := Icc (-R) R with hS
  set hR' := S.indicator h with hhR'
  have hdiff : (fun ξ ↦ hR' ξ - h ξ) = fun ξ ↦ -(Sᶜ.indicator h ξ) := by
    ext ξ; by_cases hξ : ξ ∈ S <;> simp [hhR', hξ]
  have hdiff' : ∀ ξ, hR' ξ - h ξ = -(Sᶜ.indicator h ξ) := fun ξ ↦ congrFun hdiff ξ
  have hcm : AEStronglyMeasurable (fun ξ ↦ hR' ξ - h ξ) volume :=
    (hm.indicator measurableSet_Icc).sub hm
  have hR1 : eLpNorm (fun ξ ↦ hR' ξ - h ξ) 1 volume ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_one_eq_lintegral_enorm hcm]; simp_rw [hdiff']
    refine le_trans ?_ (hR.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    refine lintegral_mono fun ξ ↦ ?_
    by_cases hξ : ξ ∈ S <;> simp [hξ]
  have hR2 : eLpNorm (fun ξ ↦ hR' ξ - h ξ) 2 volume ≤ ENNReal.ofReal δ := by
    have : eLpNorm (fun ξ ↦ hR' ξ - h ξ) 2 volume ^ 2 ≤ ENNReal.ofReal δ ^ 2 := by
      rw [d01_eLp2 _ hcm, ← ENNReal.ofReal_pow hδ.le]; simp_rw [hdiff']
      refine le_trans ?_ (hR.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      refine lintegral_mono fun ξ ↦ ?_
      by_cases hξ : ξ ∈ S <;> simp [hξ]
    exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 this
  -- smooth approximation of hR'
  have hR'2 : MemLp hR' 2 := h2.indicator (measurableSet_Icc : MeasurableSet (Icc (-R) R)).nullMeasurableSet
  have hB : (0:ℝ) < 2 * (R + 2) := by positivity
  obtain ⟨g, hgc, hgs, hg⟩ := hR'2.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    (ε := δ / (2 * (R + 2))) (by positivity)
  let χ : ContDiffBump (0:ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hψc : HasCompactSupport (fun ξ ↦ (χ ξ : ℂ) * g ξ) := hgc.mul_left
  have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ ↦ (χ ξ : ℂ) * g ξ) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hgs
  set ψ := hψc.toSchwartzMap hψs
  have hψapp : ∀ ξ, ψ ξ = (χ ξ : ℂ) * g ξ := fun ξ ↦ rfl
  have hpt : ∀ ξ, ψ ξ - hR' ξ = (χ ξ : ℂ) * (g ξ - hR' ξ) := by
    intro ξ
    rw [hψapp]
    by_cases hξ : ξ ∈ S
    · have : χ ξ = 1 := χ.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have := abs_le.2 hξ; show |ξ| ≤ R + 1; linarith)
      simp [this]
    · simp [hhR', hξ]
  have hgm : AEStronglyMeasurable g volume := hgs.continuous.aestronglyMeasurable
  have hψm : AEStronglyMeasurable (fun ξ ↦ ψ ξ - hR' ξ) volume :=
    ψ.continuous.aestronglyMeasurable.sub (hm.indicator measurableSet_Icc)
  have hA2 : eLpNorm (fun ξ ↦ ψ ξ - hR' ξ) 2 volume ≤ ENNReal.ofReal (δ / (2 * (R + 2))) := by
    refine le_trans ?_ hg
    refine eLpNorm_mono hψm fun ξ ↦ ?_
    rw [hpt, norm_mul, Pi.sub_apply, norm_sub_rev]
    have h0 := χ.nonneg (x := ξ); have h1' := χ.le_one (x := ξ)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1'
  have hsupp : Function.support (fun ξ ↦ ψ ξ - hR' ξ) ⊆ Metric.ball 0 (R + 2) := by
    intro ξ hξ
    by_contra hb
    apply hξ
    simp only [hpt]
    have : χ ξ = 0 := by
      have := χ.support_eq
      by_contra hne
      exact hb (this ▸ (Function.mem_support.2 hne))
    simp [this]
  have hA1 : eLpNorm (fun ξ ↦ ψ ξ - hR' ξ) 1 volume ≤ ENNReal.ofReal δ := by
    rw [← eLpNorm_restrict_eq_of_support_subset hψm hsupp]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hψm.restrict).trans ?_
    rw [Measure.restrict_apply_univ, Real.volume_ball]
    have hv : ENNReal.ofReal (2 * (R + 2)) ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)
        ≤ ENNReal.ofReal (2 * (R + 2)) := by
      calc _ ≤ ENNReal.ofReal (2 * (R + 2)) ^ (1:ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le
              (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
              (by norm_num)
        _ = _ := ENNReal.rpow_one _
    calc _ ≤ ENNReal.ofReal (δ / (2 * (R + 2))) * ENNReal.ofReal (2 * (R + 2)) := by
          gcongr
          · exact (eLpNorm_restrict_le _ _ _ _).trans hA2
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hB.ne']
  refine ⟨ψ, ?_, ?_⟩
  · rw [show (2:ℝ) * δ = δ + δ by ring, ENNReal.ofReal_add hδ.le hδ.le]
    calc _ = eLpNorm ((fun ξ ↦ ψ ξ - hR' ξ) + fun ξ ↦ hR' ξ - h ξ) 1 volume := by
          congr 1; ext ξ; simp
      _ ≤ _ := eLpNorm_add_le le_rfl
      _ ≤ _ := add_le_add hA1 hR1
  · rw [show (2:ℝ) * δ = δ + δ by ring, ENNReal.ofReal_add hδ.le hδ.le]
    have hA2' : eLpNorm (fun ξ ↦ ψ ξ - hR' ξ) 2 volume ≤ ENNReal.ofReal δ := by
      refine hA2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ hB]; nlinarith
    calc _ = eLpNorm ((fun ξ ↦ ψ ξ - hR' ξ) + fun ξ ↦ hR' ξ - h ξ) 2 volume := by
          congr 1; ext ξ; simp
      _ ≤ _ := eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add hA2' hR2

def d01_M (h : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ τ : ℝ, ‖∫ ξ in Iic τ, h ξ * character (x * ξ)‖ₑ

lemma d01_cont_set {α : Type*} [MeasurableSpace α] (μ : Measure α) (h : α → ℂ)
    (h1 : Integrable h μ) (L : ℝ × ℝ → α → ℝ) (hL : ∀ ξ, Continuous fun x ↦ L x ξ)
    (hLm : ∀ x, Measurable (L x)) :
    Continuous fun x : ℝ × ℝ ↦ ∫ ξ, h ξ * character (L x ξ) ∂μ := by
  refine continuous_of_dominated (bound := fun ξ ↦ ‖h ξ‖) (fun x ↦ ?_) (fun x ↦ ?_) h1.norm
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact h1.1.mul (continuous_character.measurable.comp (hLm x)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ ↦ by simp [norm_character]
  · exact continuous_const.mul (continuous_character.comp (hL ξ))

lemma d01_M_meas (h : ℝ → ℂ) (h1 : Integrable h) : Measurable (d01_M h) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun τ ↦ Continuous.lowerSemicontinuous ?_
  have := d01_cont_set (volume.restrict (Iic τ)) h h1.integrableOn (fun x ξ ↦ x.1 * ξ)
    (fun ξ ↦ by fun_prop) (fun x ↦ by fun_prop)
  exact (this.comp (Continuous.prodMk_left (0:ℝ)) |>.congr fun x ↦ rfl).enorm

lemma d01_fourier1_inv (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    fourier1 ((𝓕⁻ ψ : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ = ψ ξ := by
  have h := congrArg (fun g : SchwartzMap ℝ ℂ ↦ (g : ℝ → ℂ) ξ)
    (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap ℝ ℂ) ψ)
  rw [← h, SchwartzMap.fourier_coe, Real.fourier_real_eq]
  unfold fourier1
  congr 1; ext y
  rw [Circle.smul_def, w08_char_eq, smul_eq_mul, mul_comm]
  congr 3; ring

lemma d01_inv_apply (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    (𝓕⁻ ψ : SchwartzMap ℝ ℂ) x = ∫ ξ, ψ ξ * character (x * ξ) := by
  rw [SchwartzMap.fourierInv_coe, d01_finv]

lemma d01_half (f : ℝ → ℂ) (hf : Integrable f) (τ : ℝ) :
    ∫ ξ in Iic τ, f ξ = (1/2 : ℂ) * ((∫ ξ, f ξ) + Complex.I *
      ∫ ξ, (Complex.I * (realSign (ξ - τ) : ℂ)) * f ξ) := by
  have hs : Integrable fun ξ ↦ (Complex.I * (realSign (ξ - τ) : ℂ)) * f ξ := by
    refine hf.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · refine (measurable_const.mul (Complex.measurable_ofReal.comp ?_)).aestronglyMeasurable
      unfold realSign
      refine Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const) |>.comp
        (measurable_id.sub_const τ)
    · unfold realSign; split_ifs <;> simp
  rw [← integral_const_mul Complex.I, ← integral_add hf (hs.const_mul _), ← integral_const_mul,
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae ?_
  have : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ τ := by
    exact compl_mem_ae_iff.2 (measure_singleton τ)
  filter_upwards [this] with ξ hξ
  rcases lt_or_gt_of_ne hξ with h | h
  · have h' : ¬ 0 < ξ - τ := by linarith
    have h'' : ξ - τ < 0 := by linarith
    simp only [indicator_of_mem (show ξ ∈ Iic τ from h.le), realSign, h', h'', ite_false, ite_true]
    ring_nf; rw [Complex.I_sq]; push_cast; ring
  · have h' : 0 < ξ - τ := by linarith
    simp only [indicator_of_notMem (show ξ ∉ Iic τ from not_le.2 h), realSign, h', ite_true]
    ring_nf; rw [Complex.I_sq]; push_cast; ring

lemma d01_maxsq (a b : ℝ≥0∞) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

lemma d01_sq_of_rpow (Y Z : ℝ≥0∞) (h : Y ^ (1 / (2:ℝ)) ≤ Z) : Y ≤ Z ^ 2 := by
  have : Y = (Y ^ (1 / (2:ℝ))) ^ (2:ℕ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [this]; gcongr

lemma d01_M_schwartz (C : ℝ) (hC : 0 < C) (hCarl : CarlesonBound 2 C) (ψ : SchwartzMap ℝ ℂ) :
    ∫⁻ x, d01_M ψ x ^ 2 ≤ ENNReal.ofReal (1 + C ^ 2) * ∫⁻ ξ, ‖ψ ξ‖ₑ ^ 2 := by
  set φ : SchwartzMap ℝ ℂ := 𝓕⁻ ψ
  have hφ1 : ∀ ξ, fourier1 (φ : ℝ → ℂ) ξ = ψ ξ := d01_fourier1_inv ψ
  have hφx : ∀ x, φ x = ∫ ξ, ψ ξ * character (x * ξ) := d01_inv_apply ψ
  have hpt : ∀ x, d01_M ψ x ≤ max ‖φ x‖ₑ (carleson1 φ x) := by
    intro x
    refine iSup_le fun τ ↦ ?_
    have hint : Integrable fun ξ ↦ ψ ξ * character (x * ξ) :=
      ψ.integrable.mul_bdd (c := 1) (continuous_character.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ ↦ by simp [norm_character])
    rw [d01_half _ hint τ]
    have hmult : multiplier1 (hilbertSymbol τ) φ x =
        ∫ ξ, (Complex.I * (realSign (ξ - τ) : ℂ)) * (ψ ξ * character (x * ξ)) := by
      unfold multiplier1 inverse1 hilbertSymbol
      congr 1; ext ξ; beta_reduce; rw [hφ1]; ring
    rw [← hφx, ← hmult]
    have hb : ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ) φ x‖ ≤ carleson1 φ x :=
      le_iSup (fun τ ↦ ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ) φ x‖) τ
    refine le_trans ?_ (max_le_max le_rfl hb)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_max]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := φ x; set b := multiplier1 (hilbertSymbol τ) φ x
    have h1 : ‖a + Complex.I * b‖ ≤ ‖a‖ + ‖b‖ := (norm_add_le _ _).trans (by simp)
    have h2 : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    rw [norm_mul, h2]
    have := le_max_left ‖a‖ ‖b‖; have := le_max_right ‖a‖ ‖b‖
    linarith
  have hA : ∫⁻ x, ‖φ x‖ₑ ^ 2 = ∫⁻ ξ, ‖ψ ξ‖ₑ ^ 2 := by
    simp_rw [hφx]; exact d01_planch_eq ψ ψ.integrable (ψ.memLp 2)
  have hB : ∫⁻ x, carleson1 φ x ^ 2 ≤ ENNReal.ofReal C ^ 2 * ∫⁻ ξ, ‖ψ ξ‖ₑ ^ 2 := by
    have h := hCarl φ
    unfold nonnegativeLpNorm at h
    rw [ENNReal.ofReal_ofNat] at h
    have h2 := d01_sq_of_rpow _ _ h
    rw [mul_pow, d01_eLp2 _ φ.continuous.aestronglyMeasurable, hA] at h2
    simpa [ENNReal.rpow_two] using h2
  calc ∫⁻ x, d01_M ψ x ^ 2 ≤ ∫⁻ x, (‖φ x‖ₑ ^ 2 + carleson1 φ x ^ 2) :=
        lintegral_mono fun x ↦ (pow_le_pow_left' (hpt x) 2).trans (d01_maxsq _ _)
    _ = (∫⁻ x, ‖φ x‖ₑ ^ 2) + ∫⁻ x, carleson1 φ x ^ 2 :=
        lintegral_add_left (φ.continuous.measurable.enorm.pow_const 2) _
    _ ≤ (∫⁻ ξ, ‖ψ ξ‖ₑ ^ 2) + ENNReal.ofReal C ^ 2 * ∫⁻ ξ, ‖ψ ξ‖ₑ ^ 2 := by rw [hA]; gcongr
    _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_pow hC.le, add_mul, one_mul]

lemma d01_sq_le_liminf (a : ℝ≥0∞) (b ε : ℕ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, a ≤ b n + ε n) : a ^ 2 ≤ liminf (fun n ↦ b n ^ 2) atTop := by
  have key : ∀ δ : ℝ≥0∞, 0 < δ → (a - δ) ^ 2 ≤ liminf (fun n ↦ b n ^ 2) atTop := by
    intro δ hδ
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_order.1 hε).2 δ hδ] with n hn
    exact pow_le_pow_left' (tsub_le_iff_right.2 ((h n).trans (add_le_add le_rfl hn.le))) 2
  by_cases ha : a = ⊤
  · have := key 1 one_pos
    rw [ha, ENNReal.sub_eq_top_iff.2 ⟨rfl, ENNReal.one_ne_top⟩] at this
    rw [ha]; simpa using this
  have ht : Tendsto (fun n : ℕ ↦ (a - (n : ℝ≥0∞)⁻¹) ^ 2) atTop (𝓝 ((a - 0) ^ 2)) :=
    ENNReal.Tendsto.pow (ENNReal.Tendsto.sub tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inl ha))
  rw [tsub_zero] at ht
  exact le_of_tendsto' ht (fun n ↦
    key _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)))

lemma d01_M_bound (C : ℝ) (hC : 0 < C) (hCarl : CarlesonBound 2 C) (h : ℝ → ℂ)
    (h1 : Integrable h) :
    ∫⁻ x, d01_M h x ^ 2 ≤ ENNReal.ofReal (1 + C ^ 2) * ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 := by
  have hK : ENNReal.ofReal (1 + C ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases hfin : ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 = (∞:ℝ≥0∞)
  · rw [hfin, ENNReal.mul_top hK]; exact le_top
  have h2 : MemLp h 2 := by
    rw [memLp_iff]
    have := d01_eLp2 h h1.1
    rw [lt_top_iff_ne_top]
    intro htop; rw [htop] at this; simp at this; exact hfin this.symm
  have hδ : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n ↦ by positivity
  choose ψ hψ1 hψ2 using fun n : ℕ ↦ d01_approx h h1 h2 _ (hδ n)
  set ε : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * (1 / ((n:ℝ) + 1)))
  have hε : Tendsto ε atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2:ℝ)
  have hpt : ∀ x n, d01_M h x ≤ d01_M (ψ n) x + ε n := by
    intro x n
    refine iSup_le fun τ ↦ ?_
    have hc : ∀ (g : ℝ → ℂ), Integrable g → IntegrableOn (fun ξ ↦ g ξ * character (x * ξ)) (Iic τ) :=
      fun g hg ↦ (hg.mul_bdd (c := 1) (continuous_character.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ ↦ by simp [norm_character])).integrableOn
    have hsplit : ∫ ξ in Iic τ, h ξ * character (x * ξ) =
        (∫ ξ in Iic τ, (ψ n) ξ * character (x * ξ)) -
          ∫ ξ in Iic τ, ((ψ n) ξ - h ξ) * character (x * ξ) := by
      rw [← integral_sub (hc _ (ψ n).integrable)]
      · congr 1; ext ξ; ring
      · have := hc _ ((ψ n).integrable.sub h1)
        exact this
    rw [hsplit]
    refine (enorm_sub_le).trans (add_le_add ?_ ?_)
    · exact le_iSup (fun τ ↦ ‖∫ ξ in Iic τ, (ψ n) ξ * character (x * ξ)‖ₑ) τ
    · refine (enorm_integral_le_lintegral_enorm _).trans ?_
      refine (setLIntegral_le_lintegral _ _).trans ?_
      refine le_trans ?_ (hψ1 n)
      rw [eLpNorm_one_eq_lintegral_enorm (f := fun ξ ↦ (ψ n) ξ - h ξ) ((ψ n).continuous.aestronglyMeasurable.sub h1.1)]
      refine lintegral_mono fun ξ ↦ ?_
      simp [norm_character, ← ofReal_norm]
  have hmeas : ∀ n, AEMeasurable (fun x ↦ d01_M (ψ n) x ^ 2) :=
    fun n ↦ ((d01_M_meas _ (ψ n).integrable).pow_const 2).aemeasurable
  have hL2 : ∀ n, ∫⁻ ξ, ‖(ψ n) ξ‖ₑ ^ 2 ≤ (eLpNorm h 2 volume + ε n) ^ 2 := by
    intro n
    rw [← d01_eLp2 _ (ψ n).continuous.aestronglyMeasurable]
    gcongr
    calc eLpNorm (fun ξ ↦ (ψ n) ξ) 2 volume
        = eLpNorm ((fun ξ ↦ (ψ n) ξ - h ξ) + h) 2 volume := by congr 1; ext ξ; simp
      _ ≤ eLpNorm (fun ξ ↦ (ψ n) ξ - h ξ) 2 volume + eLpNorm h 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ ≤ ε n + eLpNorm h 2 volume := by gcongr; exact hψ2 n
      _ = _ := add_comm _ _
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (1 + C ^ 2) * (eLpNorm h 2 volume + ε n) ^ 2)
      atTop (𝓝 (ENNReal.ofReal (1 + C ^ 2) * (eLpNorm h 2 volume + 0) ^ 2)) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (tendsto_const_nhds.add hε)) (Or.inr ENNReal.ofReal_ne_top)
  rw [add_zero, d01_eLp2 h h1.1] at hlim
  calc ∫⁻ x, d01_M h x ^ 2 ≤ ∫⁻ x, liminf (fun n ↦ d01_M (ψ n) x ^ 2) atTop :=
        lintegral_mono fun x ↦ d01_sq_le_liminf _ _ _ hε (hpt x)
    _ ≤ liminf (fun n ↦ ∫⁻ x, d01_M (ψ n) x ^ 2) atTop := lintegral_liminf_le' hmeas
    _ ≤ liminf (fun n ↦ ENNReal.ofReal (1 + C ^ 2) * (eLpNorm h 2 volume + ε n) ^ 2) atTop := by
        refine liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
        exact (d01_M_schwartz C hC hCarl (ψ n)).trans (by gcongr; exact hL2 n)
    _ = _ := hlim.liminf_eq

def d01_M2 (G : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ τ : ℝ, ‖∫ p in Iic τ ×ˢ (univ : Set ℝ), G p * character (x.1 * p.1 + x.2 * p.2)‖ₑ

def d01_g (G : ℝ × ℝ → ℂ) (y ξ₁ : ℝ) : ℂ := ∫ ξ₂, G (ξ₁, ξ₂) * character (y * ξ₂)

lemma d01_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} (G : α → ℂ) (hG : Integrable G μ)
    (L : α → ℝ) (hL : Measurable L) : Integrable (fun p ↦ G p * character (L p)) μ :=
  hG.mul_bdd (c := 1) (continuous_character.measurable.comp hL).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ by simp [norm_character])

lemma d01_M2_meas (G : ℝ × ℝ → ℂ) (hG : Integrable G) : Measurable (d01_M2 G) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun τ ↦ Continuous.lowerSemicontinuous ?_
  exact (d01_cont_set (volume.restrict (Iic τ ×ˢ (univ : Set ℝ))) G hG.integrableOn
    (fun x p ↦ x.1 * p.1 + x.2 * p.2) (fun p ↦ by fun_prop) (fun x ↦ by fun_prop)).enorm

lemma d01_M2_eq (G : ℝ × ℝ → ℂ) (hG : Integrable G) (x₁ x₂ : ℝ) :
    d01_M2 G (x₁, x₂) = d01_M (d01_g G x₂) x₁ := by
  unfold d01_M2 d01_M d01_g
  refine iSup_congr fun τ ↦ ?_
  congr 1
  rw [Measure.volume_eq_prod, setIntegral_prod]
  · simp only [Measure.restrict_univ]
    congr 1; ext ξ₁
    rw [← integral_mul_const]
    congr 1; ext ξ₂
    rw [character_add]; ring
  · rw [← Measure.volume_eq_prod]
    exact (d01_bdd G hG _ (by fun_prop)).integrableOn

lemma d01_g_meas (G : ℝ × ℝ → ℂ) (hGm : Measurable G) :
    StronglyMeasurable (fun q : ℝ × ℝ ↦ d01_g G q.1 q.2) := by
  unfold d01_g
  have hf : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦ G (r.1.2, r.2) * character (r.1.1 * r.2)) :=
    (hGm.comp (by fun_prop)).mul (continuous_character.measurable.comp (by fun_prop)) |>.stronglyMeasurable
  exact hf.integral_prod_right'

lemma d01_g_int (G : ℝ × ℝ → ℂ) (hG : Integrable G) (hGm : Measurable G) (y : ℝ) :
    Integrable (d01_g G y) := by
  refine Integrable.mono' hG.integral_norm_prod_left ?_ (Filter.Eventually.of_forall fun ξ₁ ↦ ?_)
  · exact ((d01_g_meas G hGm).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · unfold d01_g
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext ξ₂; simp [norm_character]

lemma d01_L2D (C : ℝ) (hC : 0 < C) (hCarl : CarlesonBound 2 C) (G : ℝ × ℝ → ℂ)
    (hG : Integrable G) (hGm : Measurable G) :
    ∫⁻ x, d01_M2 G x ^ 2 ≤ ENNReal.ofReal (1 + C ^ 2) * ∫⁻ p, ‖G p‖ₑ ^ 2 := by
  have hgm : Measurable (fun q : ℝ × ℝ ↦ ‖d01_g G q.1 q.2‖ₑ ^ 2) :=
    ((d01_g_meas G hGm).measurable.enorm.pow_const 2)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _
    (by rw [← Measure.volume_eq_prod]; exact ((d01_M2_meas G hG).pow_const 2).aemeasurable)]
  calc ∫⁻ x₂, ∫⁻ x₁, d01_M2 G (x₁, x₂) ^ 2
      ≤ ∫⁻ x₂, ENNReal.ofReal (1 + C ^ 2) * ∫⁻ ξ₁, ‖d01_g G x₂ ξ₁‖ₑ ^ 2 := by
        refine lintegral_mono fun x₂ ↦ ?_
        simp_rw [d01_M2_eq G hG]
        exact d01_M_bound C hC hCarl _ (d01_g_int G hG hGm x₂)
    _ = ENNReal.ofReal (1 + C ^ 2) * ∫⁻ x₂, ∫⁻ ξ₁, ‖d01_g G x₂ ξ₁‖ₑ ^ 2 :=
        lintegral_const_mul _ (hgm.lintegral_prod_right')
    _ = ENNReal.ofReal (1 + C ^ 2) * ∫⁻ ξ₁, ∫⁻ x₂, ‖d01_g G x₂ ξ₁‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hgm.aemeasurable]
    _ ≤ ENNReal.ofReal (1 + C ^ 2) * ∫⁻ ξ₁, ∫⁻ ξ₂, ‖G (ξ₁, ξ₂)‖ₑ ^ 2 := by
        refine mul_le_mul (le_refl _) ?_ zero_le zero_le
        refine lintegral_mono_ae ?_
        filter_upwards [hG.prod_right_ae] with ξ₁ hξ
        exact d01_planch _ hξ
    _ = _ := by
        rw [lintegral_prod _ (hGm.enorm.pow_const 2).aemeasurable]

lemma d01_planch2 (f : SchwartzMap Plane ℂ) :
    ∫⁻ ξ, ‖𝓕 (f : Plane → ℂ) ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := SchwartzMap.norm_fourier_toL2_eq f
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  have hA : eLpNorm (((𝓕 f : SchwartzMap Plane ℂ)) : Plane → ℂ) 2 volume ≠ (∞:ℝ≥0∞) :=
    ((𝓕 f : SchwartzMap Plane ℂ).memLp 2 volume).ne
  have hB : eLpNorm (⇑f) 2 volume ≠ (∞:ℝ≥0∞) := (f.memLp 2 volume).ne
  have h' := (ENNReal.toReal_eq_toReal_iff' hA hB).mp h
  rw [← SchwartzMap.fourier_coe, ← d01_eLp2 _ (𝓕 f).continuous.aestronglyMeasurable,
    ← d01_eLp2 _ f.continuous.aestronglyMeasurable, h']

lemma d01_fourier2 (f : Plane → ℂ) (ξ : Plane) : fourier2 f ξ = 𝓕 f ξ := by
  rw [Real.fourier_eq]
  unfold fourier2
  congr 1; ext x
  rw [Circle.smul_def, w08_char_eq, smul_eq_mul, mul_comm]
  congr 3
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma d01_split (a b t : ℝ) (ht : 0 < t) (z : ℂ) :
    (if |a| ≤ t ∧ |b| ≤ t ^ 2 then z else 0) =
      ((if a ≤ t then 1 else 0) - (if a < -t then 1 else 0)) * (if |b| ≤ a ^ 2 then z else 0) +
      ((if b ≤ t ^ 2 then 1 else 0) - (if b < -t ^ 2 then 1 else 0)) *
        (if a ^ 2 < |b| then z else 0) := by
  have ht2 : 0 < t ^ 2 := by positivity
  by_cases hab : |b| ≤ a ^ 2
  · rw [ite_eq_left hab, ite_eq_right (not_lt.2 hab), mul_zero, add_zero]
    by_cases h1 : |a| ≤ t
    · have hb : |b| ≤ t ^ 2 := hab.trans (sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2)
      rw [ite_eq_left ⟨h1, hb⟩, ite_eq_left (abs_le.1 h1).2, ite_eq_right (not_lt.2 (abs_le.1 h1).1)]; ring
    · rw [ite_eq_right (fun h ↦ h1 h.1)]
      by_cases h2 : a ≤ t
      · have : a < -t := by
          by_contra h; exact h1 (abs_le.2 ⟨not_lt.1 h, h2⟩)
        rw [ite_eq_left h2, ite_eq_left this]; ring
      · rw [ite_eq_right h2, ite_eq_right (by linarith [not_le.1 h2])]; ring
  · have hab' : a ^ 2 < |b| := not_le.1 hab
    rw [ite_eq_right hab, ite_eq_left hab', mul_zero, zero_add]
    by_cases h1 : |b| ≤ t ^ 2
    · have ha : |a| ≤ t := (sq_le_sq.1 (hab'.le.trans h1)).trans (abs_of_pos ht).le
      rw [ite_eq_left ⟨ha, h1⟩, ite_eq_left (abs_le.1 h1).2, ite_eq_right (not_lt.2 (abs_le.1 h1).1)]; ring
    · rw [ite_eq_right (fun h ↦ h1 h.2)]
      by_cases h2 : b ≤ t ^ 2
      · have : b < -t ^ 2 := by
          by_contra h; exact h1 (abs_le.2 ⟨not_lt.1 h, h2⟩)
        rw [ite_eq_left h2, ite_eq_left this]; ring
      · rw [ite_eq_right h2, ite_eq_right (by linarith [not_le.1 h2])]; ring

lemma d01_swap_int (k : ℝ × ℝ → ℂ) (S : Set ℝ) (hS : MeasurableSet S) :
    ∫ p in (univ : Set ℝ) ×ˢ S, k p = ∫ q in S ×ˢ (univ : Set ℝ), k q.swap := by
  rw [← integral_indicator (MeasurableSet.univ.prod hS),
    ← integral_indicator (hS.prod MeasurableSet.univ), Measure.volume_eq_prod,
    ← integral_prod_swap]
  congr 1; ext q
  simp only [indicator, mem_prod, mem_univ, true_and, and_true, Prod.fst_swap, Prod.snd_swap]

lemma d01_pt_bound (f : SchwartzMap Plane ℂ) (G H : ℝ × ℝ → ℂ)
    (hG : Integrable G) (hH : Integrable H)
    (hGd : ∀ p : ℝ × ℝ, G p = if |p.2| ≤ p.1 ^ 2 then 𝓕 (f : Plane → ℂ) (point p.1 p.2) else 0)
    (hHd : ∀ p : ℝ × ℝ, H p = if p.1 ^ 2 < |p.2| then 𝓕 (f : Plane → ℂ) (point p.1 p.2) else 0)
    (x : ℝ × ℝ) :
    parabolicMaximal f (point x.1 x.2) ≤
      2 * d01_M2 G x + 2 * d01_M2 (fun q ↦ H q.swap) x.swap := by
  refine iSup₂_le fun t ht ↦ ?_
  set kG : ℝ × ℝ → ℂ := fun p ↦ G p * character (x.1 * p.1 + x.2 * p.2) with hkG
  set kH : ℝ × ℝ → ℂ := fun p ↦ H p * character (x.1 * p.1 + x.2 * p.2) with hkH
  have hkGi : Integrable kG := d01_bdd G hG _ (by fun_prop)
  have hkHi : Integrable kH := d01_bdd H hH _ (by fun_prop)
  have hrect : MeasurableSet (parabolicRectangle t) := by
    have hc0 : Continuous (fun ξ : Plane ↦ ξ 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun ξ : Plane ↦ ξ 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    unfold parabolicRectangle
    exact (measurableSet_le (f := fun ξ : Plane ↦ |ξ 0|) hc0.abs.measurable measurable_const).inter
      (measurableSet_le (f := fun ξ : Plane ↦ |ξ 1|) hc1.abs.measurable measurable_const)
  have hpp : parabolicPartial t f (point x.1 x.2) =
      (∫ p in Iic t ×ˢ (univ : Set ℝ), kG p) - (∫ p in Iio (-t) ×ˢ (univ : Set ℝ), kG p) +
      (∫ p in (univ : Set ℝ) ×ˢ Iic (t ^ 2), kH p) -
      ∫ p in (univ : Set ℝ) ×ˢ Iio (-t ^ 2), kH p := by
    unfold parabolicPartial
    rw [← integral_indicator hrect, ← w08_P_mp.integral_comp' (g := fun v : Plane ↦
      (parabolicRectangle t).indicator (fun ξ ↦ fourier2 (⇑f) ξ *
        character ((point x.1 x.2) 0 * ξ 0 + (point x.1 x.2) 1 * ξ 1)) v)]
    have hi1 := hkGi.indicator (measurableSet_Iic.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)) (t := univ) (s := Iic t))
    have hi2 := hkGi.indicator (measurableSet_Iio.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)) (t := univ) (s := Iio (-t)))
    have hi3 := hkHi.indicator ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod measurableSet_Iic (s := univ) (t := Iic (t ^ 2)))
    have hi4 := hkHi.indicator ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod measurableSet_Iio (s := univ) (t := Iio (-t ^ 2)))
    rw [← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ),
      ← integral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
      ← integral_indicator (MeasurableSet.univ.prod measurableSet_Iic),
      ← integral_indicator (MeasurableSet.univ.prod measurableSet_Iio)]
    rw [← integral_sub hi1 hi2, ← integral_add (f := fun a ↦ (Iic t ×ˢ univ).indicator kG a - (Iio (-t) ×ˢ univ).indicator kG a) (hi1.sub hi2) hi3,
      ← integral_sub (f := fun a ↦ (Iic t ×ˢ univ).indicator kG a - (Iio (-t) ×ˢ univ).indicator kG a + (univ ×ˢ Iic (t ^ 2)).indicator kH a) ((hi1.sub hi2).add hi3) hi4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hs := d01_split p.1 p.2 t ht (𝓕 (f : Plane → ℂ) (point p.1 p.2) *
      character (x.1 * p.1 + x.2 * p.2))
    simp only [indicator, parabolicRectangle, mem_ofPred_eq, w08_P_apply, w08_point0, w08_point1,
      d01_fourier2, mem_prod, mem_Iic, mem_Iio, mem_univ, and_true, true_and,
      hkG, hkH, hGd, hHd] at hs ⊢
    split_ifs at hs ⊢ <;> linear_combination hs
  have hae : ∀ s : ℝ, (Iio s ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)) =ᵐ[volume] Iic s ×ˢ univ := by
    intro s; rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Iio_ae_eq_Iic (ae_eq_refl _)
  have hA1 : ‖∫ p in Iic t ×ˢ (univ : Set ℝ), kG p‖ₑ ≤ d01_M2 G x :=
    le_iSup (fun τ ↦ ‖∫ p in Iic τ ×ˢ (univ : Set ℝ), G p * character (x.1 * p.1 + x.2 * p.2)‖ₑ) t
  have hA2 : ‖∫ p in Iio (-t) ×ˢ (univ : Set ℝ), kG p‖ₑ ≤ d01_M2 G x := by
    rw [setIntegral_congr_set (hae _)]
    exact le_iSup (fun τ ↦ ‖∫ p in Iic τ ×ˢ (univ : Set ℝ), G p * character (x.1 * p.1 + x.2 * p.2)‖ₑ) (-t)
  have hJ : ∀ S : Set ℝ, MeasurableSet S → ∫ p in (univ : Set ℝ) ×ˢ S, kH p =
      ∫ q in S ×ˢ (univ : Set ℝ), H q.swap * character (x.swap.1 * q.1 + x.swap.2 * q.2) := by
    intro S hS; rw [d01_swap_int _ S hS]; congr 1; ext q
    simp only [hkH, Prod.fst_swap, Prod.snd_swap]; congr 2; ring
  have hB1 : ‖∫ p in (univ : Set ℝ) ×ˢ Iic (t ^ 2), kH p‖ₑ ≤ d01_M2 (fun q ↦ H q.swap) x.swap := by
    rw [hJ _ measurableSet_Iic]
    exact le_iSup (fun τ ↦ ‖∫ p in Iic τ ×ˢ (univ : Set ℝ),
      H p.swap * character (x.swap.1 * p.1 + x.swap.2 * p.2)‖ₑ) (t ^ 2)
  have hB2 : ‖∫ p in (univ : Set ℝ) ×ˢ Iio (-t ^ 2), kH p‖ₑ ≤ d01_M2 (fun q ↦ H q.swap) x.swap := by
    rw [hJ _ measurableSet_Iio, setIntegral_congr_set (hae _)]
    exact le_iSup (fun τ ↦ ‖∫ p in Iic τ ×ˢ (univ : Set ℝ),
      H p.swap * character (x.swap.1 * p.1 + x.swap.2 * p.2)‖ₑ) (-t ^ 2)
  rw [ofReal_norm, hpp]
  calc _ ≤ ‖∫ p in Iic t ×ˢ (univ : Set ℝ), kG p‖ₑ + ‖∫ p in Iio (-t) ×ˢ (univ : Set ℝ), kG p‖ₑ +
        ‖∫ p in (univ : Set ℝ) ×ˢ Iic (t ^ 2), kH p‖ₑ +
        ‖∫ p in (univ : Set ℝ) ×ˢ Iio (-t ^ 2), kH p‖ₑ := by
        refine enorm_sub_le.trans (add_le_add ?_ le_rfl)
        exact (enorm_add_le _ _).trans (add_le_add enorm_sub_le le_rfl)
    _ ≤ d01_M2 G x + d01_M2 G x + d01_M2 (fun q ↦ H q.swap) x.swap +
        d01_M2 (fun q ↦ H q.swap) x.swap := by gcongr
    _ = _ := by ring

lemma d01_main_bound (C : ℝ) (hC : 0 < C) (hCarl : CarlesonBound 2 C) (f : SchwartzMap Plane ℂ) :
    ∫⁻ y, parabolicMaximal f y ^ 2 ≤
      16 * ENNReal.ofReal (1 + C ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  set Fh : Plane → ℂ := 𝓕 (f : Plane → ℂ) with hFh
  have hFhc : Continuous Fh := by
    rw [hFh, ← SchwartzMap.fourier_coe]; exact (𝓕 f : SchwartzMap Plane ℂ).continuous
  set F' : ℝ × ℝ → ℂ := fun p ↦ Fh (point p.1 p.2) with hF'
  have hF'c : Continuous F' := hFhc.comp w08_point_cont
  have hF'i : Integrable F' := w08_F2_int f
  set G : ℝ × ℝ → ℂ := fun p ↦ if |p.2| ≤ p.1 ^ 2 then F' p else 0 with hGdef
  set H : ℝ × ℝ → ℂ := fun p ↦ if p.1 ^ 2 < |p.2| then F' p else 0 with hHdef
  have hGm : Measurable G :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) hF'c.measurable measurable_const
  have hHm : Measurable H :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) hF'c.measurable measurable_const
  have hGi : Integrable G := hF'i.mono hGm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by simp only [hGdef]; split_ifs <;> simp)
  have hHi : Integrable H := hF'i.mono hHm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by simp only [hHdef]; split_ifs <;> simp)
  set H' : ℝ × ℝ → ℂ := fun q ↦ H q.swap with hH'
  have hH'm : Measurable H' := hHm.comp measurable_swap
  have hH'i : Integrable H' := by
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding (g := H)
    rw [← Measure.volume_eq_prod] at this
    exact this.2 hHi
  have hpt := d01_pt_bound f G H hGi hHi (fun p ↦ rfl) (fun p ↦ rfl)
  set A := d01_M2 G
  set B := d01_M2 H'
  have hAm : Measurable A := d01_M2_meas G hGi
  have hBm : Measurable fun x : ℝ × ℝ ↦ B x.swap := (d01_M2_meas H' hH'i).comp measurable_swap
  have hswapL : ∀ g : ℝ × ℝ → ℝ≥0∞, ∫⁻ x : ℝ × ℝ, g x.swap = ∫⁻ x, g x := by
    intro g; rw [Measure.volume_eq_prod]; exact lintegral_prod_swap g
  have hK := d01_L2D C hC hCarl G hGi hGm
  have hK' := d01_L2D C hC hCarl H' hH'i hH'm
  have hH'n : ∫⁻ p, ‖H' p‖ₑ ^ 2 = ∫⁻ p, ‖H p‖ₑ ^ 2 := hswapL (fun p ↦ ‖H p‖ₑ ^ 2)
  have hGH : (∫⁻ p, ‖G p‖ₑ ^ 2) + ∫⁻ p, ‖H p‖ₑ ^ 2 = ∫⁻ p, ‖F' p‖ₑ ^ 2 := by
    rw [← lintegral_add_left (hGm.enorm.pow_const 2)]
    congr 1; ext p
    simp only [hGdef, hHdef]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_lt.2 h1)
    · simp
    · simp
    · exact absurd (not_le.1 h1) h2
  have hF'n : ∫⁻ p, ‖F' p‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [← d01_planch2 f]
    exact w08_P_mp.lintegral_comp_emb w08P.measurableEmbedding (fun v ↦ ‖Fh v‖ₑ ^ 2)
  rw [← w08_P_mp.lintegral_comp_emb w08P.measurableEmbedding (fun y ↦ parabolicMaximal f y ^ 2)]
  calc ∫⁻ x, parabolicMaximal f (w08P x) ^ 2
      ≤ ∫⁻ x, 16 * (A x ^ 2 + B x.swap ^ 2) := by
        refine lintegral_mono fun x ↦ ?_
        rw [w08_P_apply]
        have h1 : parabolicMaximal f (point x.1 x.2) ≤ 4 * max (A x) (B x.swap) := by
          refine (hpt x).trans ?_
          have := le_max_left (A x) (B x.swap); have := le_max_right (A x) (B x.swap)
          calc 2 * A x + 2 * B x.swap ≤ 2 * max (A x) (B x.swap) + 2 * max (A x) (B x.swap) := by
                gcongr
            _ = _ := by ring
        calc _ ≤ (4 * max (A x) (B x.swap)) ^ 2 := pow_le_pow_left' h1 2
          _ = 16 * max (A x) (B x.swap) ^ 2 := by ring
          _ ≤ _ := by gcongr; exact d01_maxsq _ _
    _ = 16 * ((∫⁻ x, A x ^ 2) + ∫⁻ x : ℝ × ℝ, B x.swap ^ 2) := by
        rw [lintegral_const_mul _ (f := fun x ↦ A x ^ 2 + B x.swap ^ 2) ((hAm.pow_const 2).add (hBm.pow_const 2)),
          lintegral_add_left (hAm.pow_const 2)]
    _ = 16 * ((∫⁻ x, A x ^ 2) + ∫⁻ x, B x ^ 2) := by rw [hswapL (fun x ↦ B x ^ 2)]
    _ ≤ 16 * ((ENNReal.ofReal (1 + C ^ 2) * ∫⁻ p, ‖G p‖ₑ ^ 2) +
          ENNReal.ofReal (1 + C ^ 2) * ∫⁻ p, ‖H' p‖ₑ ^ 2) := by
          gcongr
    _ = _ := by rw [hH'n, ← mul_add, hGH, hF'n, mul_assoc]

lemma d01_rpow_of_sq (X Z : ℝ≥0∞) (h : X ≤ Z ^ 2) : X ^ (1 / (2:ℝ)) ≤ Z := by
  have : Z = (Z ^ (2:ℕ)) ^ (1 / (2:ℝ)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [this]; gcongr

/-- Scalar Carleson on L2 suffices; no curved Lp projection is assumed. -/
theorem quadrant_split_and_l2_maximal (C : ℝ) (hC : 0 < C) (hCarl : CarlesonBound 2 C) :
    (∀ t a b : ℝ, 0 < t → 0 < a → 0 < b →
      ((a ≤ t ∧ b ≤ t^2) ↔ ((a ≤ t ∧ b ≤ a^2) ∨ (b ≤ t^2 ∧ a^2 < b)))) ∧
    ∃ C' > 0, SchwartzMaximalBound 2 C' := by
  refine ⟨?_, ?_⟩
  · intro t a b ht ha hb
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hab : b ≤ a ^ 2
      · exact Or.inl ⟨h1, hab⟩
      · exact Or.inr ⟨h2, not_le.1 hab⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (pow_le_pow_left₀ ha.le h1 2)⟩
      · refine ⟨?_, h1⟩
        by_contra h
        have : t ^ 2 < a ^ 2 := pow_lt_pow_left₀ (not_le.1 h) ht.le (by norm_num)
        linarith
  · refine ⟨4 * Real.sqrt (1 + C ^ 2), by positivity, fun f ↦ ?_⟩
    unfold nonnegativeLpNorm
    rw [ENNReal.ofReal_ofNat]
    have hb := d01_main_bound C hC hCarl f
    rw [← d01_eLp2 _ f.continuous.aestronglyMeasurable] at hb
    have e : 16 * ENNReal.ofReal (1 + C ^ 2) * eLpNorm (⇑f) 2 volume ^ 2 =
        (ENNReal.ofReal (4 * Real.sqrt (1 + C ^ 2)) * eLpNorm (⇑f) 2 volume) ^ 2 := by
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), mul_pow,
        Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [e] at hb
    simp_rw [ENNReal.rpow_two]
    exact d01_rpow_of_sq _ _ hb

/-- The partition identity for the three frequency cones `j ≤ k+7`, `k ≤ j+7`, `|j-k| ≤ 7`,
    and the telescoping identity for the dyadic Hilbert pieces. -/
theorem cone_partition_and_telescoping :
    (∀ j k : ℤ, (if j ≤ k+7 then (1:ℤ) else 0)+(if k ≤ j+7 then 1 else 0)-
      (if |j-k| ≤ 7 then 1 else 0) = 1) ∧
    ∀ (β : ℝ → ℂ) (u : ℝ) (N : ℕ),
      (∑ s ∈ Finset.range N, -(Real.pi:ℂ)*Complex.I*(realSign u:ℂ)*
        (β ((2:ℝ)^s*u)-β ((2:ℝ)^(s+1)*u))) =
      -(Real.pi:ℂ)*Complex.I*(realSign u:ℂ)*(β u-β ((2:ℝ)^N*u)) := by
  refine ⟨?_, ?_⟩
  · intro j k
    simp only [abs_le]
    split_ifs <;> omega
  · intro β u N
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun s ↦ β ((2:ℝ)^s*u)) N]
    simp

def Annular (ψ : SchwartzMap ℝ ℂ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport (fourier1 ψ) ⊆ {ξ | a ≤ |ξ| ∧ |ξ| ≤ b}
def diagonalKernel (ψ : SchwartzMap ℝ ℂ) (y : Plane) : ℂ :=
  ∑' jk : ℕ × ℕ, if |(jk.1:ℤ)-(jk.2:ℤ)| ≤ 7 then
    dilation ((2:ℝ)^(jk.1+1)) ψ (y 0)*dilation ((2:ℝ)^(jk.2+1)) ψ (y 1) else 0
def diagonalSymbol (ψ : SchwartzMap ℝ ℂ) (ξ : Plane) : ℂ :=
  ∑' jk : ℕ × ℕ, if |(jk.1:ℤ)-(jk.2:ℤ)| ≤ 7 then
    fourier1 ψ ((2:ℝ)^(jk.1+1)*ξ 0)*fourier1 ψ ((2:ℝ)^(jk.2+1)*ξ 1) else 0

lemma d03_decay (g : SchwartzMap ℝ ℂ) (r : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ u : ℝ, ‖iteratedDeriv r g u‖ * (1 + |u|) ^ 4 ≤ A := by
  refine ⟨2 ^ 4 * (Finset.Iic (4, r)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g,
    by positivity, fun u => ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, r)) le_rfl le_rfl g u
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
  rw [mul_comm]; exact h1

lemma d03_scale_bound (G : ℝ → ℂ) (A : ℝ) (hA : ∀ u, ‖G u‖ * (1 + |u|) ^ 4 ≤ A)
    (s u : ℝ) (hs : 0 < s) : ‖G (u / s)‖ ≤ A * s ^ 4 / (s + |u|) ^ 4 := by
  have h := hA (u / s)
  have e : 1 + |u / s| = (s + |u|) / s := by rw [abs_div, abs_of_pos hs]; field_simp
  rw [e, div_pow] at h
  have hp : 0 < (s + |u|) ^ 4 := by positivity
  rw [le_div_iff₀ hp]
  have hs4 : 0 < s ^ 4 := by positivity
  have : ‖G (u / s)‖ * (s + |u|) ^ 4 = (‖G (u / s)‖ * ((s + |u|) ^ 4 / s ^ 4)) * s ^ 4 := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right h hs4.le

/-- The derivative of a dilation. -/
def d03dd (s : ℝ) (g : ℝ → ℂ) (u : ℝ) : ℂ := (s⁻¹ : ℂ) * ((s⁻¹ : ℝ) • deriv g (u / s))

lemma d03_dil_hasDeriv (g : SchwartzMap ℝ ℂ) (s u : ℝ) :
    HasDerivAt (dilation s g) (d03dd s g u) u := by
  have h1 : HasDerivAt (fun v : ℝ => v / s) s⁻¹ u := by
    simpa using (hasDerivAt_id u).div_const s
  have h2 := (g.differentiableAt (x := u / s)).hasDerivAt.scomp u h1
  exact h2.const_mul (s⁻¹ : ℂ)

lemma d03_dil_bound (g : SchwartzMap ℝ ℂ) (A : ℝ) (hA : ∀ u, ‖g u‖ * (1 + |u|) ^ 4 ≤ A)
    (s u : ℝ) (hs : 0 < s) : ‖dilation s g u‖ ≤ A * s ^ 3 / (s + |u|) ^ 4 := by
  have h := d03_scale_bound g A hA s u hs
  have e : ‖dilation s g u‖ = s⁻¹ * ‖g (u / s)‖ := by
    simp [dilation, abs_of_pos hs]
  rw [e]
  calc s⁻¹ * ‖g (u / s)‖ ≤ s⁻¹ * (A * s ^ 4 / (s + |u|) ^ 4) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = A * s ^ 3 / (s + |u|) ^ 4 := by field_simp

lemma d03_dd_bound (g : SchwartzMap ℝ ℂ) (A : ℝ) (hA : ∀ u, ‖deriv g u‖ * (1 + |u|) ^ 4 ≤ A)
    (s u : ℝ) (hs : 0 < s) : ‖d03dd s g u‖ ≤ A * s ^ 2 / (s + |u|) ^ 4 := by
  have h := d03_scale_bound (deriv g) A hA s u hs
  have e : ‖d03dd s g u‖ = s⁻¹ * (s⁻¹ * ‖deriv g (u / s)‖) := by
    simp [d03dd, abs_of_pos hs]
  rw [e]
  calc s⁻¹ * (s⁻¹ * ‖deriv g (u / s)‖) ≤ s⁻¹ * (s⁻¹ * (A * s ^ 4 / (s + |u|) ^ 4)) := by
        gcongr
    _ = A * s ^ 2 / (s + |u|) ^ 4 := by field_simp

/-! ### Elementary real inequalities -/

lemma d03_core (s s' a b r : ℝ) (hs : 0 < s) (h1 : s ≤ 128 * s')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hrab : r ≤ a + b) :
    s * (s + r) ≤ 128 * ((s + a) * (s' + b)) := by
  nlinarith [mul_nonneg ha hb, mul_nonneg hs.le hb, mul_nonneg hs.le ha]

lemma d03_core_pow (s s' a b r : ℝ) (hs : 0 < s) (_hs' : 0 < s') (h1 : s ≤ 128 * s')
    (_h2 : s' ≤ 128 * s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hrab : r ≤ a + b) :
    s ^ 5 * (s + r) ^ 4 ≤ 128 ^ 4 * s * ((s + a) * (s' + b)) ^ 4 := by
  have hc := d03_core s s' a b r hs h1 ha hb hrab
  have h4 : (s * (s + r)) ^ 4 ≤ (128 * ((s + a) * (s' + b))) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hc 4
  have e1 : s ^ 5 * (s + r) ^ 4 = s * (s * (s + r)) ^ 4 := by ring
  have e2 : 128 ^ 4 * s * ((s + a) * (s' + b)) ^ 4 = s * (128 * ((s + a) * (s' + b))) ^ 4 := by
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h4 hs.le

lemma d03_prod3 (A s s' a b r : ℝ) (hs : 0 < s) (hs' : 0 < s') (h1 : s ≤ 128 * s')
    (h2 : s' ≤ 128 * s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hrab : r ≤ a + b) :
    (A * s ^ 3 / (s + a) ^ 4) * (A * s' ^ 3 / (s' + b) ^ 4) ≤
      A ^ 2 * 128 ^ 7 * (s / (s + r) ^ 3) := by
  have hc := d03_core_pow s s' a b r hs hs' h1 h2 ha hb hr hrab
  have hP : 0 < (s + a) * (s' + b) := by positivity
  have hs3 : s' ^ 3 ≤ (128 * s) ^ 3 := pow_le_pow_left₀ hs'.le h2 3
  have key : s ^ 3 * s' ^ 3 * (s + r) ^ 3 ≤ 128 ^ 7 * s * ((s + a) * (s' + b)) ^ 4 := by
    calc s ^ 3 * s' ^ 3 * (s + r) ^ 3 ≤ s ^ 3 * (128 * s) ^ 3 * (s + r) ^ 3 := by gcongr
      _ = 128 ^ 3 * (s ^ 6 * (s + r) ^ 3) := by ring
      _ ≤ 128 ^ 3 * (s ^ 5 * (s + r) ^ 4) := by
          have h0 : 0 ≤ s ^ 5 * (s + r) ^ 3 := by positivity
          have : s ^ 6 * (s + r) ^ 3 ≤ s ^ 5 * (s + r) ^ 4 := by
            have := mul_le_mul_of_nonneg_left (show s ≤ s + r by linarith) h0
            nlinarith [this]
          exact mul_le_mul_of_nonneg_left this (by norm_num)
      _ ≤ 128 ^ 3 * (128 ^ 4 * s * ((s + a) * (s' + b)) ^ 4) := by gcongr
      _ = 128 ^ 7 * s * ((s + a) * (s' + b)) ^ 4 := by ring
  have e : (A * s ^ 3 / (s + a) ^ 4) * (A * s' ^ 3 / (s' + b) ^ 4) =
      A ^ 2 * (s ^ 3 * s' ^ 3) / ((s + a) * (s' + b)) ^ 4 := by
    rw [mul_pow]; field_simp
  rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (sq_nonneg A)
  nlinarith [this]

lemma d03_prod_d1 (A s s' a b r : ℝ) (hs : 0 < s) (hs' : 0 < s') (h1 : s ≤ 128 * s')
    (h2 : s' ≤ 128 * s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hrab : r ≤ a + b) :
    (A * s ^ 2 / (s + a) ^ 4) * (A * s' ^ 3 / (s' + b) ^ 4) ≤
      A ^ 2 * 128 ^ 7 * (s / (s + r) ^ 4) := by
  have hc := d03_core_pow s s' a b r hs hs' h1 h2 ha hb hr hrab
  have hs3 : s' ^ 3 ≤ (128 * s) ^ 3 := pow_le_pow_left₀ hs'.le h2 3
  have key : s ^ 2 * s' ^ 3 * (s + r) ^ 4 ≤ 128 ^ 7 * s * ((s + a) * (s' + b)) ^ 4 := by
    calc s ^ 2 * s' ^ 3 * (s + r) ^ 4 ≤ s ^ 2 * (128 * s) ^ 3 * (s + r) ^ 4 := by gcongr
      _ = 128 ^ 3 * (s ^ 5 * (s + r) ^ 4) := by ring
      _ ≤ 128 ^ 3 * (128 ^ 4 * s * ((s + a) * (s' + b)) ^ 4) := by gcongr
      _ = 128 ^ 7 * s * ((s + a) * (s' + b)) ^ 4 := by ring
  have e : (A * s ^ 2 / (s + a) ^ 4) * (A * s' ^ 3 / (s' + b) ^ 4) =
      A ^ 2 * (s ^ 2 * s' ^ 3) / ((s + a) * (s' + b)) ^ 4 := by
    rw [mul_pow]; field_simp
  rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (sq_nonneg A)
  nlinarith [this]

lemma d03_prod_d2 (A s s' a b r : ℝ) (hs : 0 < s) (hs' : 0 < s') (h1 : s ≤ 128 * s')
    (h2 : s' ≤ 128 * s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hrab : r ≤ a + b) :
    (A * s ^ 3 / (s + a) ^ 4) * (A * s' ^ 2 / (s' + b) ^ 4) ≤
      A ^ 2 * 128 ^ 7 * (s / (s + r) ^ 4) := by
  have hc := d03_core_pow s s' a b r hs hs' h1 h2 ha hb hr hrab
  have hs3 : s' ^ 2 ≤ (128 * s) ^ 2 := pow_le_pow_left₀ hs'.le h2 2
  have key : s ^ 3 * s' ^ 2 * (s + r) ^ 4 ≤ 128 ^ 7 * s * ((s + a) * (s' + b)) ^ 4 := by
    calc s ^ 3 * s' ^ 2 * (s + r) ^ 4 ≤ s ^ 3 * (128 * s) ^ 2 * (s + r) ^ 4 := by gcongr
      _ = 128 ^ 2 * (s ^ 5 * (s + r) ^ 4) := by ring
      _ ≤ 128 ^ 2 * (128 ^ 4 * s * ((s + a) * (s' + b)) ^ 4) := by gcongr
      _ ≤ 128 ^ 7 * s * ((s + a) * (s' + b)) ^ 4 := by
          have : 0 ≤ s * ((s + a) * (s' + b)) ^ 4 := by positivity
          nlinarith
  have e : (A * s ^ 3 / (s + a) ^ 4) * (A * s' ^ 2 / (s' + b) ^ 4) =
      A ^ 2 * (s ^ 3 * s' ^ 2) / ((s + a) * (s' + b)) ^ 4 := by
    rw [mul_pow]; field_simp
  rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (sq_nonneg A)
  nlinarith [this]

/-! ### The kernel terms -/

/-- The `(j,k)` term of the diagonal kernel. -/
def d03T (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (y : Plane) : ℂ :=
  if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then
    dilation ((2:ℝ)^(p.1+1)) ψ (y 0) * dilation ((2:ℝ)^(p.2+1)) ψ (y 1) else 0

lemma d03_kernel_eq (ψ : SchwartzMap ℝ ℂ) : diagonalKernel ψ = fun y => ∑' p, d03T ψ p y := rfl

/-- Coordinate projections. -/
def d03P (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

lemma d03P_apply (i : Fin 2) (y : Plane) : d03P i y = y i := rfl

lemma d03P_norm (i : Fin 2) : ‖d03P i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [d03P_apply, one_mul, Real.norm_eq_abs, EuclideanSpace.norm_eq]
  apply Real.abs_le_sqrt
  fin_cases i <;> simp [Fin.sum_univ_two] <;> positivity

lemma d03_norm_le (y : Plane) : ‖y‖ ≤ |y 0| + |y 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), sq_abs (y 0), sq_abs (y 1)]

/-- The derivative of the `(j,k)` term. -/
def d03L (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (y : Plane) : Plane →L[ℝ] ℂ :=
  if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then
    dilation ((2:ℝ)^(p.1+1)) ψ (y 0) •
        ((1 : ℝ →L[ℝ] ℝ).smulRight (d03dd ((2:ℝ)^(p.2+1)) ψ (y 1))).comp (d03P 1) +
      dilation ((2:ℝ)^(p.2+1)) ψ (y 1) •
        ((1 : ℝ →L[ℝ] ℝ).smulRight (d03dd ((2:ℝ)^(p.1+1)) ψ (y 0))).comp (d03P 0)
  else 0

lemma d03_T_hasFDeriv (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (y : Plane) :
    HasFDerivAt (d03T ψ p) (d03L ψ p y) y := by
  unfold d03T d03L
  split_ifs with h
  · have h0 : HasFDerivAt (fun y : Plane => dilation ((2:ℝ)^(p.1+1)) ψ (y 0))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (d03dd ((2:ℝ)^(p.1+1)) ψ (y 0))).comp (d03P 0)) y :=
      HasFDerivAt.comp y (d03_dil_hasDeriv ψ ((2:ℝ)^(p.1+1)) (d03P 0 y)).hasFDerivAt
        (d03P 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Plane => dilation ((2:ℝ)^(p.2+1)) ψ (y 1))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (d03dd ((2:ℝ)^(p.2+1)) ψ (y 1))).comp (d03P 1)) y :=
      HasFDerivAt.comp y (d03_dil_hasDeriv ψ ((2:ℝ)^(p.2+1)) (d03P 1 y)).hasFDerivAt
        (d03P 1).hasFDerivAt
    exact h0.mul h1
  · exact hasFDerivAt_const 0 y

lemma d03_smulRight_comp_norm (c : ℂ) (i : Fin 2) :
    ‖((1 : ℝ →L[ℝ] ℝ).smulRight c).comp (d03P i)‖ ≤ ‖c‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h1 : ‖(1 : ℝ →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 := d03P_norm i
  calc ‖(1 : ℝ →L[ℝ] ℝ)‖ * ‖c‖ * ‖d03P i‖ ≤ 1 * ‖c‖ * 1 := by gcongr
    _ = ‖c‖ := by ring

lemma d03_L_norm (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (y : Plane) :
    ‖d03L ψ p y‖ ≤ if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then
      ‖dilation ((2:ℝ)^(p.1+1)) ψ (y 0)‖ * ‖d03dd ((2:ℝ)^(p.2+1)) ψ (y 1)‖ +
      ‖dilation ((2:ℝ)^(p.2+1)) ψ (y 1)‖ * ‖d03dd ((2:ℝ)^(p.1+1)) ψ (y 0)‖ else 0 := by
  unfold d03L
  split_ifs with h
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    gcongr
    · exact d03_smulRight_comp_norm _ _
    · exact d03_smulRight_comp_norm _ _
  · simp

lemma d03_ratio {j k : ℕ} (h : |(j:ℤ)-(k:ℤ)| ≤ 7) : (2:ℝ)^(j+1) ≤ 128 * (2:ℝ)^(k+1) := by
  have hjk : j + 1 ≤ k + 1 + 7 := by
    have := (abs_le.mp h).2; omega
  calc (2:ℝ)^(j+1) ≤ 2^(k+1+7) := pow_le_pow_right₀ (by norm_num) hjk
    _ = 128 * 2^(k+1) := by rw [pow_add]; norm_num; ring

lemma d03_ratio' {j k : ℕ} (h : |(j:ℤ)-(k:ℤ)| ≤ 7) : (2:ℝ)^(k+1) ≤ 128 * (2:ℝ)^(j+1) := by
  apply d03_ratio; rw [abs_sub_comm]; exact h

section bounds
variable (ψ : SchwartzMap ℝ ℂ) (A : ℝ) (hA : 0 ≤ A) (hA0 : ∀ u, ‖ψ u‖ * (1 + |u|) ^ 4 ≤ A)
  (hA1 : ∀ u, ‖deriv ψ u‖ * (1 + |u|) ^ 4 ≤ A)
include hA hA0

lemma d03_T_bound (p : ℕ × ℕ) (y : Plane) :
    ‖d03T ψ p y‖ ≤ if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then
      A ^ 2 * 128 ^ 7 * ((2:ℝ)^(p.1+1) / ((2:ℝ)^(p.1+1) + ‖y‖) ^ 3) else 0 := by
  unfold d03T
  split_ifs with h
  · rw [norm_mul]
    refine (mul_le_mul (d03_dil_bound ψ A hA0 _ _ (by positivity))
      (d03_dil_bound ψ A hA0 _ _ (by positivity)) (norm_nonneg _) (by positivity)).trans ?_
    exact d03_prod3 A _ _ _ _ _ (by positivity) (by positivity) (d03_ratio h) (d03_ratio' h)
      (abs_nonneg _) (abs_nonneg _) (norm_nonneg _) (d03_norm_le y)
  · simp

lemma d03_dil_unif (s u : ℝ) (hs : 0 < s) : ‖dilation s ψ u‖ ≤ A / s := by
  refine (d03_dil_bound ψ A hA0 s u hs).trans ?_
  rw [div_le_div_iff₀ (by positivity) hs]
  have : s ^ 4 ≤ (s + |u|) ^ 4 := pow_le_pow_left₀ hs.le (by linarith [abs_nonneg u]) 4
  nlinarith [mul_le_mul_of_nonneg_left this hA]

lemma d03_T_unif (p : ℕ × ℕ) (y : Plane) :
    ‖d03T ψ p y‖ ≤ A ^ 2 * ((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2) := by
  unfold d03T
  split_ifs with h
  · rw [norm_mul]
    have e : ∀ j : ℕ, A / (2:ℝ)^(j+1) ≤ A * (1/2:ℝ)^j := by
      intro j
      rw [div_le_iff₀ (by positivity), one_div, inv_pow, pow_succ]
      have : (0:ℝ) < 2 ^ j := by positivity
      field_simp
      nlinarith
    calc ‖dilation ((2:ℝ)^(p.1+1)) ψ (y 0)‖ * ‖dilation ((2:ℝ)^(p.2+1)) ψ (y 1)‖
        ≤ (A * (1/2:ℝ)^p.1) * (A * (1/2:ℝ)^p.2) :=
          mul_le_mul ((d03_dil_unif ψ A hA hA0 _ _ (by positivity)).trans (e _))
            ((d03_dil_unif ψ A hA hA0 _ _ (by positivity)).trans (e _)) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  · simp; positivity

include hA1

omit hA0 in
lemma d03_dd_unif (s u : ℝ) (hs : 1 ≤ s) : ‖d03dd s ψ u‖ ≤ A / s := by
  have hs0 : 0 < s := by linarith
  refine (d03_dd_bound ψ A hA1 s u hs0).trans ?_
  rw [div_le_div_iff₀ (by positivity) hs0]
  have : s ^ 4 ≤ (s + |u|) ^ 4 := pow_le_pow_left₀ hs0.le (by linarith [abs_nonneg u]) 4
  have h3 : s ^ 3 ≤ s ^ 4 := by nlinarith [pow_pos hs0 3]
  nlinarith [mul_le_mul_of_nonneg_left this hA, mul_le_mul_of_nonneg_left h3 hA]

lemma d03_L_bound (p : ℕ × ℕ) (y : Plane) :
    ‖d03L ψ p y‖ ≤ if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then
      2 * (A ^ 2 * 128 ^ 7) * ((2:ℝ)^(p.1+1) / ((2:ℝ)^(p.1+1) + ‖y‖) ^ 4) else 0 := by
  refine (d03_L_norm ψ p y).trans ?_
  split_ifs with h
  · have b1 := mul_le_mul (d03_dil_bound ψ A hA0 ((2:ℝ)^(p.1+1)) (y 0) (by positivity))
      (d03_dd_bound ψ A hA1 ((2:ℝ)^(p.2+1)) (y 1) (by positivity)) (norm_nonneg _)
      (by positivity)
    have b2 := mul_le_mul (d03_dil_bound ψ A hA0 ((2:ℝ)^(p.2+1)) (y 1) (by positivity))
      (d03_dd_bound ψ A hA1 ((2:ℝ)^(p.1+1)) (y 0) (by positivity)) (norm_nonneg _)
      (by positivity)
    have c1 := d03_prod_d2 A _ _ _ _ _ (by positivity) (by positivity) (d03_ratio h)
      (d03_ratio' h) (abs_nonneg (y 0)) (abs_nonneg (y 1)) (norm_nonneg y) (d03_norm_le y)
    have c2 := d03_prod_d1 A _ _ _ _ _ (by positivity) (by positivity) (d03_ratio h)
      (d03_ratio' h) (abs_nonneg (y 0)) (abs_nonneg (y 1)) (norm_nonneg y) (d03_norm_le y)
    rw [mul_comm (A * _ / _) (A * _ / _)] at b2
    linarith
  · exact le_rfl

lemma d03_L_unif (p : ℕ × ℕ) (y : Plane) :
    ‖d03L ψ p y‖ ≤ 2 * A ^ 2 * ((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2) := by
  refine (d03_L_norm ψ p y).trans ?_
  have e : ∀ j : ℕ, A / (2:ℝ)^(j+1) ≤ A * (1/2:ℝ)^j := by
    intro j
    rw [div_le_iff₀ (by positivity), one_div, inv_pow, pow_succ]
    have : (0:ℝ) < 2 ^ j := by positivity
    field_simp
    nlinarith
  have hp : ∀ j : ℕ, (1:ℝ) ≤ (2:ℝ)^(j+1) := fun j => one_le_pow₀ (by norm_num)
  split_ifs with h
  · have b1 := mul_le_mul ((d03_dil_unif ψ A hA hA0 ((2:ℝ)^(p.1+1)) (y 0) (by positivity)).trans
      (e _)) ((d03_dd_unif ψ A hA hA1 ((2:ℝ)^(p.2+1)) (y 1) (hp _)).trans (e _))
      (norm_nonneg _) (by positivity)
    have b2 := mul_le_mul ((d03_dil_unif ψ A hA hA0 ((2:ℝ)^(p.2+1)) (y 1) (by positivity)).trans
      (e _)) ((d03_dd_unif ψ A hA hA1 ((2:ℝ)^(p.1+1)) (y 0) (hp _)).trans (e _))
      (norm_nonneg _) (by positivity)
    nlinarith
  · positivity

end bounds

lemma d03_exists_range (s : Finset (ℕ × ℕ)) : ∃ n, s ⊆ Finset.range n ×ˢ Finset.range n := by
  refine ⟨s.sup (fun p => p.1 + p.2) + 1, fun p hp => ?_⟩
  have := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp
  simp only [Finset.mem_product, Finset.mem_range]
  constructor <;> omega

lemma d03_card_band (n j : ℕ) :
    ((Finset.range n).filter (fun k : ℕ => |(j:ℤ)-(k:ℤ)| ≤ 7)).card ≤ 15 := by
  have hsub : (Finset.range n).filter (fun k : ℕ => |(j:ℤ)-(k:ℤ)| ≤ 7) ⊆
      Finset.Icc (j - 7) (j + 7) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have := abs_le.mp hk.2
    simp only [Finset.mem_Icc]
    omega
  have := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at this
  omega

lemma d03_pair_sum (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (M : ℝ)
    (hM : ∀ n, ∑ j ∈ Finset.range n, b j ≤ M) (c : ℕ × ℕ → ℝ) (hc : ∀ p, 0 ≤ c p)
    (hcb : ∀ p, c p ≤ if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then b p.1 else 0) (s : Finset (ℕ × ℕ)) :
    ∑ p ∈ s, c p ≤ 15 * M := by
  obtain ⟨n, hsub⟩ := d03_exists_range s
  calc ∑ p ∈ s, c p ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n, c p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hc p)
    _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n,
          (if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then b p.1 else 0) := Finset.sum_le_sum (fun p _ => hcb p)
    _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (if |(j:ℤ)-(k:ℤ)| ≤ 7 then b j else 0) := Finset.sum_product _ _ _
    _ ≤ ∑ j ∈ Finset.range n, 15 * b j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have := d03_card_band n j
        have h15 : (((Finset.range n).filter (fun k : ℕ => |(j:ℤ)-(k:ℤ)| ≤ 7)).card : ℝ) ≤ 15 := by
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h15 (hb j)
    _ = 15 * ∑ j ∈ Finset.range n, b j := (Finset.mul_sum _ _ _).symm
    _ ≤ 15 * M := by linarith [hM n]

lemma d03_tele3 (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∑ j ∈ Finset.range n, (2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 3 ≤ 1 / r ^ 2 := by
  have key : ∀ s : ℝ, 0 < s → s / (s + r) ^ 3 ≤ (1 / r ^ 2) * (2 * s / (2 * s + r) - s / (s + r)) := by
    intro s hs
    rw [show 2 * s / (2 * s + r) - s / (s + r) = s * r / ((2 * s + r) * (s + r)) by
      field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    have e : (1 / r ^ 2) * (s * r / ((2 * s + r) * (s + r))) * (s + r) ^ 3 =
        s * ((s + r) ^ 2 / (r * (2 * s + r))) := by field_simp
    rw [e]
    have : 1 ≤ (s + r) ^ 2 / (r * (2 * s + r)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg s]
    nlinarith
  set F : ℕ → ℝ := fun j => (2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r)
  calc ∑ j ∈ Finset.range n, (2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 3
      ≤ ∑ j ∈ Finset.range n, (1 / r ^ 2) * (F (j + 1) - F j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := key ((2:ℝ)^(j+1)) (by positivity)
        simp only [F]
        rw [show (2:ℝ)^(j+1+1) = 2 * (2:ℝ)^(j+1) by ring]
        exact this
    _ = (1 / r ^ 2) * (F n - F 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ 1 / r ^ 2 := by
        have h1 : F n ≤ 1 := by
          simp only [F]; rw [div_le_one (by positivity)]; linarith
        have h2 : 0 ≤ F 0 := by simp only [F]; positivity
        have : 0 < 1 / r ^ 2 := by positivity
        nlinarith

lemma d03_tele4 (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∑ j ∈ Finset.range n, (2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 4 ≤ 1 / r ^ 3 := by
  calc ∑ j ∈ Finset.range n, (2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 4
      ≤ ∑ j ∈ Finset.range n, (1 / r) * ((2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hs : (0:ℝ) < 2^(j+1) := by positivity
        have e : (2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 4 =
            (1 / ((2:ℝ)^(j+1) + r)) * ((2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 3) := by
          field_simp
        rw [e]
        gcongr
        linarith
    _ = (1 / r) * ∑ j ∈ Finset.range n, (2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 3 := by
        rw [Finset.mul_sum]
    _ ≤ (1 / r) * (1 / r ^ 2) := by gcongr; exact d03_tele3 r hr n
    _ = 1 / r ^ 3 := by field_simp

/-! ### P1: kernel size and gradient bounds -/

lemma d03_decay01 (ψ : SchwartzMap ℝ ℂ) : ∃ A, 0 ≤ A ∧ (∀ u, ‖ψ u‖ * (1 + |u|) ^ 4 ≤ A) ∧
    (∀ u, ‖deriv ψ u‖ * (1 + |u|) ^ 4 ≤ A) := by
  obtain ⟨A0, hA0, h0⟩ := d03_decay ψ 0
  obtain ⟨A1, hA1, h1⟩ := d03_decay ψ 1
  refine ⟨max A0 A1, le_max_of_le_left hA0, fun u => ?_, fun u => ?_⟩
  · have := h0 u; rw [iteratedDeriv_zero] at this; exact this.trans (le_max_left _ _)
  · have := h1 u; rw [iteratedDeriv_one] at this; exact this.trans (le_max_right _ _)

lemma d03_geom_summable : Summable (fun p : ℕ × ℕ => (1/2:ℝ)^p.1 * (1/2:ℝ)^p.2) :=
  Summable.mul_of_nonneg (summable_geometric_two) (summable_geometric_two)
    (fun _ => by positivity) (fun _ => by positivity)

lemma d03_T_summable (ψ : SchwartzMap ℝ ℂ) (y : Plane) : Summable (fun p => d03T ψ p y) := by
  obtain ⟨A, hA, hA0, _⟩ := d03_decay01 ψ
  exact (d03_geom_summable.mul_left (A ^ 2)).of_norm_bounded (fun p => d03_T_unif ψ A hA hA0 p y)

lemma d03_T_norm_summable (ψ : SchwartzMap ℝ ℂ) (y : Plane) :
    Summable (fun p => ‖d03T ψ p y‖) := by
  obtain ⟨A, hA, hA0, _⟩ := d03_decay01 ψ
  exact (d03_geom_summable.mul_left (A ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => d03_T_unif ψ A hA hA0 p y)

lemma d03_P1 (ψ : SchwartzMap ℝ ℂ) : ∃ C1 > 0, ∀ y : Plane, y ≠ 0 →
    DifferentiableAt ℝ (diagonalKernel ψ) y ∧
      ‖diagonalKernel ψ y‖ ≤ C1 * ‖y‖ ^ (-2:ℤ) ∧ ‖fderiv ℝ (diagonalKernel ψ) y‖ ≤ C1 * ‖y‖ ^ (-3:ℤ) := by
  obtain ⟨A, hA, hA0, hA1⟩ := d03_decay01 ψ
  set B := A ^ 2 * 128 ^ 7 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨15 * (2 * B) + 1, by positivity, fun y hy => ?_⟩
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set r := ‖y‖
  have hu := d03_geom_summable.mul_left (2 * A ^ 2)
  have hLu : ∀ p z, ‖d03L ψ p z‖ ≤ 2 * A ^ 2 * ((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2) := fun p z => by
    have := d03_L_unif ψ A hA hA0 hA1 p z
    linarith
  have hD := hasFDerivAt_tsum hu (fun p z => d03_T_hasFDeriv ψ p z) hLu (d03_T_summable ψ y) y
  rw [← d03_kernel_eq] at hD
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · -- size
    rw [d03_kernel_eq]
    refine (norm_tsum_le_tsum_norm (d03_T_norm_summable ψ y)).trans ?_
    have hsum : ∑' p, ‖d03T ψ p y‖ ≤ 15 * (B * (1 / r ^ 2)) := by
      refine tsum_le_of_sum_le' (by positivity) fun s => ?_
      refine d03_pair_sum (fun j => B * ((2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 3))
        (fun j => by positivity) _ (fun n => ?_) _ (fun p => norm_nonneg _)
        (fun p => d03_T_bound ψ A hA hA0 p y) s
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (d03_tele3 r hr n) hB0
    refine hsum.trans ?_
    rw [zpow_neg, zpow_ofNat, ← one_div]
    have : 0 < 1 / r ^ 2 := by positivity
    nlinarith
  · -- gradient
    rw [hD.fderiv]
    have hsL : Summable (fun p => ‖d03L ψ p y‖) :=
      hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hLu p y)
    refine (norm_tsum_le_tsum_norm hsL).trans ?_
    have hsum : ∑' p, ‖d03L ψ p y‖ ≤ 15 * (2 * B * (1 / r ^ 3)) := by
      refine tsum_le_of_sum_le' (by positivity) fun s => ?_
      refine d03_pair_sum (fun j => 2 * B * ((2:ℝ)^(j+1) / ((2:ℝ)^(j+1) + r) ^ 4))
        (fun j => by positivity) _ (fun n => ?_) _ (fun p => norm_nonneg _)
        (fun p => d03_L_bound ψ A hA hA0 hA1 p y) s
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (d03_tele4 r hr n) (by positivity)
    refine hsum.trans ?_
    rw [zpow_neg, zpow_ofNat, ← one_div]
    have : 0 < 1 / r ^ 3 := by positivity
    nlinarith

/-! ### P2: the symbol -/

lemma d03_count (a b : ℝ) (ha : 0 < a) : ∃ n0 : ℕ, ∀ (t : ℝ) (T : Finset ℕ),
    (∀ j ∈ T, a ≤ (2:ℝ)^(j+1) * |t| ∧ (2:ℝ)^(j+1) * |t| ≤ b) → T.card ≤ n0 := by
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1:ℝ) < 2)
  refine ⟨n0, fun t T hT => ?_⟩
  rcases T.eq_empty_or_nonempty with h | hne
  · simp [h]
  set j0 := T.min' hne
  have hj0 := hT j0 (T.min'_mem hne)
  have h1 : b < 2 ^ n0 * a := by rwa [div_lt_iff₀ ha] at hn0
  have hsub : T ⊆ Finset.Ico j0 (j0 + n0) := by
    intro j hj
    have hjj := T.min'_le j hj
    obtain ⟨_, hjb⟩ := hT j hj
    rw [Finset.mem_Ico]
    refine ⟨hjj, ?_⟩
    by_contra hc
    push Not at hc
    have hp : (2:ℝ)^n0 * 2^(j0+1) ≤ (2:ℝ)^(j+1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2:ℝ)^n0 * ((2:ℝ)^(j0+1) * |t|) ≤ (2:ℝ)^(j+1) * |t| := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg t)
    have h3 : (2:ℝ)^n0 * a ≤ (2:ℝ)^n0 * ((2:ℝ)^(j0+1) * |t|) :=
      mul_le_mul_of_nonneg_left hj0.1 (by positivity)
    linarith
  calc T.card ≤ (Finset.Ico j0 (j0 + n0)).card := Finset.card_le_card hsub
    _ = n0 := by simp

lemma d03_fourier_bound (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) : ‖fourier1 ψ ξ‖ ≤ ∫ y, ‖ψ y‖ := by
  unfold fourier1
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext y; rw [norm_mul, character, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma d03_band_sum (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) : ∃ Cb, 0 ≤ Cb ∧
    ∀ (t : ℝ) (n : ℕ), ∑ j ∈ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(j+1) * t)‖ ≤ Cb := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := hψ
  obtain ⟨n0, hn0⟩ := d03_count a b ha
  set M := ∫ y, ‖ψ y‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨n0 * M, by positivity, fun t n => ?_⟩
  set T := (Finset.range n).filter (fun j => fourier1 ψ ((2:ℝ)^(j+1) * t) ≠ 0)
  have hT : T.card ≤ n0 := hn0 t T (fun j hj => by
    have hne := (Finset.mem_filter.mp hj).2
    obtain ⟨h1, h2⟩ := hsupp (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [abs_mul, abs_of_pos (by positivity)] at h1 h2
    exact ⟨h1, h2⟩)
  calc ∑ j ∈ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(j+1) * t)‖
      = ∑ j ∈ T, ‖fourier1 ψ ((2:ℝ)^(j+1) * t)‖ := by
        rw [Finset.sum_filter_of_ne]
        intro j _ h; contrapose! h; simp [h]
    _ ≤ ∑ j ∈ T, M := Finset.sum_le_sum fun j _ => d03_fourier_bound ψ _
    _ = T.card * M := by simp
    _ ≤ n0 * M := by gcongr

/-- The `(j,k)` term of the diagonal symbol. -/
def d03S (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (ξ : Plane) : ℂ :=
  if |(p.1:ℤ)-(p.2:ℤ)| ≤ 7 then
    fourier1 ψ ((2:ℝ)^(p.1+1)*ξ 0)*fourier1 ψ ((2:ℝ)^(p.2+1)*ξ 1) else 0

lemma d03_symbol_eq (ψ : SchwartzMap ℝ ℂ) : diagonalSymbol ψ = fun ξ => ∑' p, d03S ψ p ξ := rfl

lemma d03_S_partial (ψ : SchwartzMap ℝ ℂ) (Cb : ℝ)
    (hCb : ∀ (t : ℝ) (n : ℕ), ∑ j ∈ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(j+1) * t)‖ ≤ Cb)
    (ξ : Plane) (s : Finset (ℕ × ℕ)) : ∑ p ∈ s, ‖d03S ψ p ξ‖ ≤ Cb ^ 2 := by
  obtain ⟨n, hsub⟩ := d03_exists_range s
  have hb : ∀ p, ‖d03S ψ p ξ‖ ≤ ‖fourier1 ψ ((2:ℝ)^(p.1+1)*ξ 0)‖ *
      ‖fourier1 ψ ((2:ℝ)^(p.2+1)*ξ 1)‖ := by
    intro p; unfold d03S; split_ifs
    · rw [norm_mul]
    · simp; positivity
  have h0 : 0 ≤ ∑ j ∈ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(j+1) * ξ 0)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : 0 ≤ ∑ j ∈ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(j+1) * ξ 1)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ∑ p ∈ s, ‖d03S ψ p ξ‖ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n, ‖d03S ψ p ξ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => norm_nonneg _)
    _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(p.1+1)*ξ 0)‖ *
          ‖fourier1 ψ ((2:ℝ)^(p.2+1)*ξ 1)‖ := Finset.sum_le_sum fun p _ => hb p
    _ = (∑ j ∈ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(j+1) * ξ 0)‖) *
          (∑ k ∈ Finset.range n, ‖fourier1 ψ ((2:ℝ)^(k+1) * ξ 1)‖) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ Cb * Cb := mul_le_mul (hCb _ n) (hCb _ n) h1 (h0.trans (hCb _ n))
    _ = Cb ^ 2 := by ring

lemma d03_P2 (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) : ∃ Cm, 0 ≤ Cm ∧
    (∀ ξ, ‖diagonalSymbol ψ ξ‖ ≤ Cm) ∧
    ∀ (ξ : Plane) (s : Finset (ℕ × ℕ)), ‖∑ p ∈ s, d03S ψ p ξ‖ ≤ Cm := by
  obtain ⟨Cb, hCb0, hCb⟩ := d03_band_sum ψ hψ
  refine ⟨Cb ^ 2, by positivity, fun ξ => ?_, fun ξ s =>
    (norm_sum_le _ _).trans (d03_S_partial ψ Cb hCb ξ s)⟩
  rw [d03_symbol_eq]
  have hs : Summable (fun p => ‖d03S ψ p ξ‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) (d03_S_partial ψ Cb hCb ξ)
  exact (norm_tsum_le_tsum_norm hs).trans
    (tsum_le_of_sum_le' (by positivity) (d03_S_partial ψ Cb hCb ξ))

/-! ### P3: the L2 bound -/

open SchwartzMap in
lemma d03_L2inv_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : V → ℂ) (h1 : Integrable h) (h2 : MemLp h 2) :
    ((Lp.fourierTransformₗᵢ V ℂ).symm (h2.toLp h) : V → ℂ) =ᵐ[volume] 𝓕⁻ h := by
  have hflip : ∀ g : 𝓢(V, ℂ), ∫ x, g x • 𝓕⁻ h x = ∫ x, 𝓕⁻ (g : V → ℂ) x • h x := by
    intro g
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (μ := volume) (ν := volume) (L := -innerₗ V) (f := h) (g := (g : V → ℂ))
      Real.continuous_fourierChar (((continuous_inner (𝕜 := ℝ) (E := V)).neg).congr (fun p => by simp)) h1 g.integrable
    have hL : (-innerₗ V).flip = -innerₗ V := by
      ext x y; simp [real_inner_comm]
    rw [hL] at this
    simp only [smul_eq_mul] at this ⊢
    calc ∫ x, g x * 𝓕⁻ h x = ∫ x, 𝓕⁻ h x * g x := by simp_rw [mul_comm]
      _ = _ := this
      _ = _ := by simp_rw [mul_comm]; rfl
  refine ae_eq_of_integral_contDiff_smul_eq ?_ ?_ ?_
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · have : Continuous (𝓕⁻ h) := by
      rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr h1)]
      exact (Real.Lp.fourierTransformInv _).continuous
    exact this.locallyIntegrable
  · intro g g_smooth g_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
    have hg₂ := Complex.ofRealCLM.contDiff.comp g_smooth
    set gs := hg₁.toSchwartzMap hg₂
    have e1 : ∀ u : V → ℂ, ∫ x, g x • u x = ∫ x, gs x • u x := by
      intro u; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      rfl
    rw [e1, e1, hflip]
    have := congrArg (fun T : 𝓢'(V, ℂ) ↦ T gs)
      (Lp.fourierInv_toTemperedDistribution_eq (h2.toLp h))
    rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply] at this
    refine this.symm.trans ?_
    rw [SchwartzMap.fourierInv_coe]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]

lemma d03_char_eq (u : ℝ) : character u = (Real.fourierChar u : ℂ) := by
  simp [character, Real.fourierChar_apply]

@[simp] lemma d03_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

@[simp] lemma d03_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

/-- `ℝ × ℝ ≃ Plane`. -/
def d03Pe : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma d03_Pe_mp : MeasurePreserving d03Pe :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

lemma d03_Pe_apply (p : ℝ × ℝ) : d03Pe p = point p.1 p.2 := rfl

lemma d03_inner (a b : ℝ) (ζ : Plane) : inner ℝ (point a b) ζ = a * ζ 0 + b * ζ 1 := by
  simp [point, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma d03_fourier_dil (ψ : SchwartzMap ℝ ℂ) (s t : ℝ) (hs : 0 < s) :
    fourier1 (dilation s ψ) t = fourier1 ψ (s * t) := by
  unfold fourier1 dilation
  set G : ℝ → ℂ := fun u => ψ u * character (-(s * u) * t)
  have h := Measure.integral_comp_div G s
  have e1 : (fun y : ℝ => (s⁻¹ : ℂ) * ψ (y / s) * character (-y * t)) =
      fun y => (s⁻¹ : ℂ) * G (y / s) := by
    ext y; simp only [G]; rw [show s * (y / s) = y by field_simp]; ring
  rw [e1, integral_const_mul, h, abs_of_pos hs, Complex.real_smul]
  rw [← mul_assoc, show (s⁻¹ : ℂ) * (s : ℂ) = 1 by
    rw [inv_mul_cancel₀ (by exact_mod_cast hs.ne')], one_mul]
  congr 1; ext u; simp only [G]; ring_nf

lemma d03_fourier_T (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (ξ : Plane) :
    𝓕 (d03T ψ p) ξ = d03S ψ p ξ := by
  unfold d03T d03S
  split_ifs with h
  · rw [Real.fourier_eq, ← d03_Pe_mp.integral_comp' (g := fun v : Plane => 𝐞 (-inner ℝ v ξ) •
      (dilation ((2:ℝ)^(p.1+1)) ψ (v 0) * dilation ((2:ℝ)^(p.2+1)) ψ (v 1)))]
    have e : ∀ q : ℝ × ℝ, (fun v : Plane => 𝐞 (-inner ℝ v ξ) •
        (dilation ((2:ℝ)^(p.1+1)) ψ (v 0) * dilation ((2:ℝ)^(p.2+1)) ψ (v 1))) (d03Pe q) =
        (dilation ((2:ℝ)^(p.1+1)) ψ q.1 * character (-q.1 * ξ 0)) *
        (dilation ((2:ℝ)^(p.2+1)) ψ q.2 * character (-q.2 * ξ 1)) := by
      intro q
      simp only [d03_Pe_apply, d03_inner, d03_point0, d03_point1, Circle.smul_def, smul_eq_mul]
      rw [← d03_char_eq, show -(q.1 * ξ 0 + q.2 * ξ 1) = -q.1 * ξ 0 + -q.2 * ξ 1 by ring,
        character_add]
      ring
    simp_rw [e]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun a => dilation ((2:ℝ)^(p.1+1)) ψ a * character (-a * ξ 0))
      (fun b => dilation ((2:ℝ)^(p.2+1)) ψ b * character (-b * ξ 1))]
    have h1 := d03_fourier_dil ψ ((2:ℝ)^(p.1+1)) (ξ 0) (by positivity)
    have h2 := d03_fourier_dil ψ ((2:ℝ)^(p.2+1)) (ξ 1) (by positivity)
    unfold fourier1 at h1 h2
    rw [h1, h2]; rfl
  · simp [Real.fourier_eq]

lemma d03_T_int (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) : Integrable (d03T ψ p) := by
  have hd : ∀ s : ℝ, 0 < s → Integrable (dilation s ψ) := fun s hs =>
    (ψ.integrable.comp_div hs.ne').const_mul _
  unfold d03T
  split_ifs with h
  · have := (hd _ (by positivity : (0:ℝ) < 2^(p.1+1))).mul_prod
      (hd _ (by positivity : (0:ℝ) < 2^(p.2+1)))
    refine (d03_Pe_mp.integrable_comp_emb d03Pe.measurableEmbedding).mp ?_
    convert this using 1
    ext q; simp [d03_Pe_apply]
  · exact integrable_zero _ _ _

lemma d03_fourier_cont (g : Plane → ℂ) (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg

lemma d03_plancherel (f : SchwartzMap Plane ℂ) :
    eLpNorm (𝓕 (f : Plane → ℂ)) 2 volume = eLpNorm f 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq f
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  have h1 : eLpNorm (⇑(𝓕 f : SchwartzMap Plane ℂ)) 2 volume ≠ ⊤ :=
    ((𝓕 f : SchwartzMap Plane ℂ).memLp 2).eLpNorm_ne_top
  have h2 : eLpNorm (⇑f) 2 volume ≠ ⊤ := (f.memLp 2).eLpNorm_ne_top
  rw [show 𝓕 (f : Plane → ℂ) = ⇑(𝓕 f : SchwartzMap Plane ℂ) from (SchwartzMap.fourier_coe f).symm]
  exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp h

lemma d03_fourier_conv (K g : Plane → ℂ) (hK : Integrable K) (hg : Integrable g) (ξ : Plane) :
    𝓕 (fun x => ∫ t, K t * g (x - t)) ξ = 𝓕 K ξ * 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hc : Continuous (fun q : Plane × Plane => ((𝐞 (-inner ℝ q.1 ξ) : Circle) : ℂ)) := by
    have := Real.continuous_fourierChar
    fun_prop
  have hint : Integrable (fun q : Plane × Plane =>
      ((𝐞 (-inner ℝ q.1 ξ) : Circle) : ℂ) * (K q.2 * g (q.1 - q.2))) (volume.prod volume) := by
    have := hK.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg
    refine (this.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun q => by simp)).congr (Eventually.of_forall fun q => ?_)
    simp
  calc ∫ x, 𝐞 (-inner ℝ x ξ) • ∫ t, K t * g (x - t)
      = ∫ x, ∫ t, ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) * (K t * g (x - t)) := by
        congr 1; ext x; rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    _ = ∫ t, ∫ x, ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) * (K t * g (x - t)) :=
        integral_integral_swap hint
    _ = ∫ t, (𝐞 (-inner ℝ t ξ) • K t) * ∫ x, 𝐞 (-inner ℝ x ξ) • g x := by
        congr 1; ext t
        rw [← integral_add_right_eq_self (μ := volume)
          (fun x => ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) * (K t * g (x - t))) t,
          ← integral_const_mul]
        congr 1; ext x
        simp only [add_sub_cancel_right, inner_add_left, neg_add, AddChar.map_add_eq_mul,
          Circle.coe_mul, Circle.smul_def, smul_eq_mul]
        ring
    _ = (∫ t, 𝐞 (-inner ℝ t ξ) • K t) * ∫ x, 𝐞 (-inner ℝ x ξ) • g x := integral_mul_const _ _

lemma d03_finite_L2 (ψ : SchwartzMap ℝ ℂ) (Cm : ℝ)
    (hCm : ∀ (ξ : Plane) (s : Finset (ℕ × ℕ)), ‖∑ p ∈ s, d03S ψ p ξ‖ ≤ Cm)
    (s : Finset (ℕ × ℕ)) (f : SchwartzMap Plane ℂ) :
    eLpNorm (fun x => ∫ y, (∑ p ∈ s, d03T ψ p y) * f (x - y)) 2 volume ≤
      ENNReal.ofReal Cm * eLpNorm f 2 volume := by
  set Ks : Plane → ℂ := fun y => ∑ p ∈ s, d03T ψ p y with hKsdef
  have hKs : Integrable Ks := integrable_finsetSum _ (fun p _ => d03_T_int ψ p)
  set G := MeasureTheory.convolution Ks (f : Plane → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume with hGdef
  have hGeq : (fun x => ∫ y, Ks y * f (x - y)) = G := by
    ext x; rw [hGdef, convolution_def]; rfl
  have hGint : Integrable G := hKs.integrable_convolution _ f.integrable
  have hfb : BddAbove (range fun x => ‖f x‖) :=
    ⟨SchwartzMap.seminorm ℝ 0 0 f, by rintro _ ⟨x, rfl⟩; exact SchwartzMap.norm_le_seminorm ℝ f x⟩
  have hGc : Continuous G := hfb.continuous_convolution_right_of_integrable _ hKs f.continuous
  have hFK : ∀ ξ, 𝓕 Ks ξ = ∑ p ∈ s, d03S ψ p ξ := by
    intro ξ
    rw [Real.fourier_eq]
    simp_rw [hKsdef, Finset.smul_sum]
    rw [integral_finsetSum _ (fun p _ => (Real.fourierIntegral_convergent_iff ξ).2
      (d03_T_int ψ p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← d03_fourier_T, Real.fourier_eq]
  have hFG : 𝓕 G = fun ξ => (∑ p ∈ s, d03S ψ p ξ) * 𝓕 (f : Plane → ℂ) ξ := by
    ext ξ; rw [← hGeq, d03_fourier_conv Ks f hKs f.integrable, hFK]
  have hFf : (𝓕 (f : Plane → ℂ)) = ((𝓕 f : SchwartzMap Plane ℂ) : Plane → ℂ) :=
    (SchwartzMap.fourier_coe f).symm
  have hHb : ∀ ξ, ‖(𝓕 G) ξ‖ ≤ Cm * ‖𝓕 (f : Plane → ℂ) ξ‖ := by
    intro ξ; rw [hFG, norm_mul]
    exact mul_le_mul_of_nonneg_right (hCm ξ s) (norm_nonneg _)
  have hHm : AEStronglyMeasurable (𝓕 G) volume := (d03_fourier_cont G hGint).aestronglyMeasurable
  have hFfi : Integrable (𝓕 (f : Plane → ℂ)) := by rw [hFf]; exact (𝓕 f).integrable
  have hHint : Integrable (𝓕 G) :=
    (hFfi.norm.const_mul Cm).mono' hHm (Eventually.of_forall hHb)
  have hFfm : MemLp (𝓕 (f : Plane → ℂ)) 2 volume := by rw [hFf]; exact (𝓕 f).memLp 2
  have hHmem : MemLp (𝓕 G) 2 volume := hFfm.of_le_mul hHm (Eventually.of_forall hHb)
  have hinv : 𝓕⁻ (𝓕 G) = G := hGc.fourierInv_fourier_eq hGint hHint
  have hae := d03_L2inv_ae (𝓕 G) hHint hHmem
  rw [hinv] at hae
  rw [hGeq, ← eLpNorm_congr_ae hae]
  set u := (Lp.fourierTransformₗᵢ Plane ℂ).symm (hHmem.toLp (𝓕 G))
  have h1 : eLpNorm u 2 volume = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  have h2 : ‖u‖ = ‖hHmem.toLp (𝓕 G)‖ := LinearIsometryEquiv.norm_map _ _
  have h3 : ENNReal.ofReal ‖hHmem.toLp (𝓕 G)‖ = eLpNorm (𝓕 G) 2 volume := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hHmem.eLpNorm_ne_top]
  rw [h1, h2, h3]
  have hP := d03_plancherel f
  calc eLpNorm (𝓕 G) 2 volume ≤ ENNReal.ofReal Cm * eLpNorm (𝓕 (f : Plane → ℂ)) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hHm (Eventually.of_forall hHb) 2
    _ = ENNReal.ofReal Cm * eLpNorm f 2 volume := by rw [hP]

lemma d03_T_cont (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) : Continuous (d03T ψ p) :=
  continuous_iff_continuousAt.mpr fun y => (d03_T_hasFDeriv ψ p y).continuousAt

lemma d03_conv_cont (K : Plane → ℂ) (hK : Integrable K) (f : SchwartzMap Plane ℂ) :
    Continuous (fun x => ∫ y, K y * f (x - y)) := by
  have hfb : BddAbove (range fun x => ‖f x‖) :=
    ⟨SchwartzMap.seminorm ℝ 0 0 f, by rintro _ ⟨x, rfl⟩; exact SchwartzMap.norm_le_seminorm ℝ f x⟩
  have := hfb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hK
    f.continuous (μ := volume)
  refine this.congr fun x => ?_
  rw [convolution_def]; rfl

lemma d03_P3 (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) : ∃ C3, 0 ≤ C3 ∧
    ∀ f : SchwartzMap Plane ℂ,
      eLpNorm (fun x ↦ ∫ y, diagonalKernel ψ y*f (x-y)) 2 volume ≤
        ENNReal.ofReal C3*eLpNorm f 2 volume := by
  obtain ⟨Cm, hCm0, _, hCm⟩ := d03_P2 ψ hψ
  refine ⟨Cm, hCm0, fun f => ?_⟩
  obtain ⟨A, hA, hA0, _⟩ := d03_decay01 ψ
  set sN : ℕ → Finset (ℕ × ℕ) := fun n => Finset.range n ×ˢ Finset.range n with hsN
  set Gn : ℕ → Plane → ℂ := fun n x => ∫ y, (∑ p ∈ sN n, d03T ψ p y) * f (x - y) with hGn
  have htend_s : Tendsto sN atTop atTop := tendsto_atTop_atTop.mpr fun t => by
    obtain ⟨n, h⟩ := d03_exists_range t
    exact ⟨n, fun m hm => h.trans (Finset.product_subset_product (Finset.range_mono hm)
      (Finset.range_mono hm))⟩
  have hKlim : ∀ y, Tendsto (fun n => ∑ p ∈ sN n, d03T ψ p y) atTop
      (𝓝 (diagonalKernel ψ y)) := by
    intro y
    have h := (d03_T_summable ψ y).hasSum
    unfold HasSum at h
    rw [SummationFilter.unconditional_filter] at h
    exact h.comp htend_s
  have hgs := d03_geom_summable.mul_left (A ^ 2)
  set Kmax := ∑' p : ℕ × ℕ, A ^ 2 * ((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2)
  have hKb : ∀ n y, ‖∑ p ∈ sN n, d03T ψ p y‖ ≤ Kmax := by
    intro n y
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => d03_T_unif ψ A hA hA0 p y).trans ?_
    exact hgs.sum_le_tsum _ (fun p _ => by positivity)
  have hKsint : ∀ n, Integrable (fun y => ∑ p ∈ sN n, d03T ψ p y) := fun n =>
    integrable_finsetSum _ (fun p _ => d03_T_int ψ p)
  have hGlim : ∀ x, Tendsto (fun n => Gn n x) atTop
      (𝓝 (∫ y, diagonalKernel ψ y * f (x - y))) := by
    intro x
    refine tendsto_integral_of_dominated_convergence (fun y => Kmax * ‖f (x - y)‖)
      (fun n => ?_) ((f.integrable.comp_sub_left x).norm.const_mul Kmax)
      (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => (hKlim y).mul tendsto_const_nhds)
    · exact ((continuous_finsetSum _ fun p _ => d03_T_cont ψ p).mul
        (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hKb n y) (norm_nonneg _)
  have hGm : ∀ n, AEStronglyMeasurable (Gn n) volume := fun n =>
    (d03_conv_cont _ (hKsint n) f).aestronglyMeasurable
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) hGm
    (fun x ↦ ∫ y, diagonalKernel ψ y * f (x - y))
    (aestronglyMeasurable_of_tendsto_ae atTop hGm (Eventually.of_forall hGlim))
    (Eventually.of_forall hGlim)
  refine hlim.trans (liminf_le_of_frequently_le' (Eventually.frequently
    (Eventually.of_forall fun n => ?_)))
  exact d03_finite_L2 ψ Cm hCm (sN n) f

/-- Size, derivative, and multiplier/L2 assertions are all included. -/
theorem diagonal_kernel_estimates (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) :
    ∃ C > 0,
      (∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ (diagonalKernel ψ) y ∧
        ‖diagonalKernel ψ y‖ ≤ C*‖y‖^(-2:ℤ) ∧ ‖fderiv ℝ (diagonalKernel ψ) y‖ ≤ C*‖y‖^(-3:ℤ)) ∧
      (∀ ξ, ‖diagonalSymbol ψ ξ‖ ≤ C) ∧
      ∀ f : SchwartzMap Plane ℂ,
        eLpNorm (fun x ↦ ∫ y, diagonalKernel ψ y*f (x-y)) 2 volume ≤
          ENNReal.ofReal C*eLpNorm f 2 volume := by
  obtain ⟨C1, hC1, h1⟩ := d03_P1 ψ
  obtain ⟨Cm, hCm0, h2, _⟩ := d03_P2 ψ hψ
  obtain ⟨C3, hC30, h3⟩ := d03_P3 ψ hψ
  refine ⟨C1 + Cm + C3, by positivity, fun y hy => ?_, fun ξ => (h2 ξ).trans (by linarith),
    fun f => (h3 f).trans ?_⟩
  · obtain ⟨hd, hs, hg⟩ := h1 y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    refine ⟨hd, hs.trans ?_, hg.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · gcongr; linarith

def diagonalMaximal (ψ : SchwartzMap ℝ ℂ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ⨆ t : ℝ, ENNReal.ofReal ‖∫ y, diagonalKernel ψ y*character (t*y 0+t^2*y 1)*f (x-y)‖
-- The multiscale diagonal square estimate is derived in Diagonal.lean (`diagonal_rubio_vector_bound`).

def finiteRationalMaximal (T : Finset ℚ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ⨆ t ∈ T, ENNReal.ofReal ‖parabolicPartial (t:ℝ) f x‖
def FiniteRationalRestricted (p C : ℝ) : Prop :=
  ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ → dominated f F →
    ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) → ∀ a > 0,
      volume {x | ENNReal.ofReal a < finiteRationalMaximal T f x} ≤
        ENNReal.ofReal ((C/a)^p)*volume F
/-- Real form of the major-subset inequality: `a g/2 ≤ C f^(1/p) g^(1-1/p)` gives
`g ≤ (2C/a)^p f`. -/
lemma d05_real (a C p f g : ℝ) (ha : 0 < a) (hC : 0 < C) (hp : 1 < p) (hf : 0 ≤ f)
    (hg : 0 < g) (h : a * g / 2 ≤ C * f ^ (1/p) * g ^ (1 - 1/p)) :
    g ≤ (2*C/a) ^ p * f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < g ^ (1 - 1/p) := Real.rpow_pos_of_pos hg _
  have hsplit : g = g ^ (1/p) * g ^ (1 - 1/p) := by
    rw [← Real.rpow_add hg]; simp
  have h1 : g ^ (1/p) ≤ (2*C/a) * f ^ (1/p) := by
    have h2 : (a/2 * g ^ (1/p)) * g ^ (1 - 1/p) ≤ (C * f ^ (1/p)) * g ^ (1 - 1/p) := by
      calc (a/2 * g ^ (1/p)) * g ^ (1 - 1/p) = a * (g ^ (1/p) * g ^ (1 - 1/p)) / 2 := by ring
        _ = a * g / 2 := by rw [← hsplit]
        _ ≤ _ := h
    have h3 := le_of_mul_le_mul_right h2 hq
    rw [div_mul_eq_mul_div, mul_assoc, le_div_iff₀ ha]
    nlinarith
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hg.le _) h1 hp0.le
  rw [one_div, Real.rpow_inv_rpow hg.le hp0.ne', Real.mul_rpow (by positivity)
    (Real.rpow_nonneg hf _), Real.rpow_inv_rpow hf hp0.ne'] at h4
  exact h4

/-- A major-subset estimate for every set of finite positive measure gives a restricted weak
    type bound. -/
theorem major_subset_to_restricted_weak (M : Plane → ℝ) (F : Set Plane) (p C : ℝ)
    (hM : Measurable M)
    (hFfin : volume F < ∞) (hp : 1 < p) (hC : 0 < C)
    (hmajor : ∀ G : Set Plane, finitePositive G →
      ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G ∧ volume G/2 ≤ volume G' ∧
        (∫⁻ x in G', ENNReal.ofReal (M x)) ≤
          ENNReal.ofReal C*(volume F)^(1/p)*(volume G)^(1-1/p)) :
    ∀ a > 0, volume {x | a < M x} ≤ ENNReal.ofReal ((2*C/a)^p)*volume F := by
  intro a ha
  have hp0 : 0 < p := by linarith
  have hlev : MeasurableSet {x | a < M x} := measurableSet_lt measurable_const hM
  -- the bound on every finite-measure measurable subset
  have key : ∀ G : Set Plane, MeasurableSet G → G ⊆ {x | a < M x} → volume G < ∞ →
      volume G ≤ ENNReal.ofReal ((2*C/a)^p) * volume F := by
    intro G hGm hGsub hGfin
    rcases eq_or_ne (volume G) 0 with h0 | h0
    · rw [h0]; exact zero_le
    obtain ⟨G', hG'm, hG'sub, hG'half, hG'int⟩ :=
      hmajor G ⟨hGm, pos_iff_ne_zero.mpr h0, hGfin⟩
    have hlow : ENNReal.ofReal a * (volume G / 2) ≤ ∫⁻ x in G', ENNReal.ofReal (M x) := by
      calc ENNReal.ofReal a * (volume G / 2) ≤ ENNReal.ofReal a * volume G' := by gcongr
        _ = ∫⁻ x in G', ENNReal.ofReal a := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in G', ENNReal.ofReal (M x) :=
            setLIntegral_mono hM.ennreal_ofReal fun x hx ↦
              ENNReal.ofReal_le_ofReal (hGsub (hG'sub hx)).le
    have hE := hlow.trans hG'int
    set g := (volume G).toReal with hg
    set f := (volume F).toReal with hf
    have hgG : volume G = ENNReal.ofReal g := (ENNReal.ofReal_toReal hGfin.ne).symm
    have hfF : volume F = ENNReal.ofReal f := (ENNReal.ofReal_toReal hFfin.ne).symm
    have hg0 : 0 < g := ENNReal.toReal_pos h0 hGfin.ne
    have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
    have hq : 0 ≤ 1 - 1/p := by
      rw [sub_nonneg, div_le_one hp0]; exact hp.le
    have hreal : a * g / 2 ≤ C * f ^ (1/p) * g ^ (1 - 1/p) := by
      rw [hgG, hfF, ENNReal.ofReal_rpow_of_nonneg hf0 (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hg0.le hq, ← ENNReal.ofReal_mul hC.le,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num),
        ← ENNReal.ofReal_mul ha.le] at hE
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hE
      linarith
    have := d05_real a C p f g ha hC hp hf0 hg0 hreal
    rw [hgG, hfF, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  -- exhaustion by balls
  set S : ℕ → Set Plane := fun n ↦ {x | a < M x} ∩ Metric.ball 0 n with hS
  have hmono : Monotone S := fun m n hmn ↦
    inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hmn))
  have hU : (⋃ n, S n) = {x | a < M x} := by
    rw [hS, ← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
  have ht := tendsto_measure_iUnion_atTop (μ := volume) hmono
  rw [hU] at ht
  refine le_of_tendsto' ht fun n ↦ ?_
  exact key (S n) (hlev.inter Metric.isOpen_ball.measurableSet) inter_subset_left
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)

/-- The explicit planar Fourier integral of a Schwartz function is mathlib's Fourier
transform, hence again a Schwartz function. -/
lemma d06_fourier2_eq (f : SchwartzMap Plane ℂ) :
    fourier2 (f : Plane → ℂ) = ((𝓕 f : SchwartzMap Plane ℂ) : Plane → ℂ) := by
  ext ξ
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold fourier2
  congr 1
  ext v
  rw [smul_eq_mul, mul_comm]
  congr 1
  unfold character
  congr 3
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

lemma d06_coord_null (i : Fin 2) (c : ℝ) : volume {ξ : Plane | ξ i = c} = 0 := by
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin 2)
  have hset : {ξ : Plane | ξ i = c} =
      (WithLp.ofLp) ⁻¹' (Set.univ.pi (fun j : Fin 2 ↦ if j = i then ({c} : Set ℝ) else univ)) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, mem_preimage, Set.mem_pi]
    constructor
    · intro h j _
      split_ifs with hj
      · subst hj; exact h
      · trivial
    · intro h
      simpa using h i (mem_univ i)
  have hmeas : MeasurableSet (Set.univ.pi
      (fun j : Fin 2 ↦ if j = i then ({c} : Set ℝ) else univ)) := by
    refine MeasurableSet.univ_pi fun j ↦ ?_
    split_ifs
    · exact measurableSet_singleton c
    · exact MeasurableSet.univ
  rw [hset, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma d06_boundary_null (t : ℝ) :
    volume {ξ : Plane | |ξ 0| = t ∨ |ξ 1| = t^2} = 0 := by
  refine measure_mono_null (t := {ξ : Plane | ξ 0 = t} ∪ {ξ : Plane | ξ 0 = -t} ∪
    ({ξ : Plane | ξ 1 = t^2} ∪ {ξ : Plane | ξ 1 = -t^2})) ?_ ?_
  · intro ξ hξ
    simp only [Set.mem_ofPred_eq, mem_union] at hξ ⊢
    rcases hξ with h | h
    · left
      rcases abs_eq_abs.mp (h.trans (abs_of_nonneg (h ▸ abs_nonneg _)).symm) with h' | h'
      · left; rw [h']
      · right; rw [h']
    · right
      rcases abs_eq_abs.mp (h.trans (abs_of_nonneg (h ▸ abs_nonneg _)).symm) with h' | h'
      · left; rw [h']
      · right; rw [h']
  · exact measure_union_null (measure_union_null (d06_coord_null 0 t) (d06_coord_null 0 (-t)))
      (measure_union_null (d06_coord_null 1 _) (d06_coord_null 1 _))

lemma d06_rect_meas (t : ℝ) : MeasurableSet (parabolicRectangle t) := by
  unfold parabolicRectangle
  have h0 : Continuous fun ξ : Plane ↦ ξ 0 := by fun_prop
  have h1 : Continuous fun ξ : Plane ↦ ξ 1 := by fun_prop
  exact (IsClosed.inter (isClosed_le h0.abs continuous_const)
    (isClosed_le h1.abs continuous_const)).measurableSet

lemma fourier2_character_integrable (f : SchwartzMap Plane ℂ) (x : Plane) :
    Integrable (fun ξ ↦ fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  rw [d06_fourier2_eq]
  have hc : Continuous fun ξ : Plane ↦ character (x 0 * ξ 0 + x 1 * ξ 1) :=
    continuous_character.comp (by fun_prop)
  refine ((𝓕 f).integrable (μ := volume)).norm.mono'
    (((𝓕 f).continuous.mul hc).aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_character, mul_one]

lemma d06_continuousOn (f : SchwartzMap Plane ℂ) (x : Plane) :
    ContinuousOn (fun t ↦ parabolicPartial t f x) (Ioi 0) := by
  set H := fun ξ : Plane ↦ fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) with hH
  have hHi : Integrable H := fourier2_character_integrable f x
  have heq : (fun t ↦ parabolicPartial t f x) =
      fun t ↦ ∫ ξ, (parabolicRectangle t).indicator H ξ := by
    ext t
    rw [integral_indicator (d06_rect_meas t)]
    rfl
  rw [heq]
  intro t0 _
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun ξ ↦ ‖H ξ‖)
  · exact Eventually.of_forall fun t ↦ (hHi.indicator (d06_rect_meas t)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun ξ ↦ norm_indicator_le_norm_self _ _
  · exact hHi.norm
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (d06_boundary_null t0)] with ξ hξ
    simp only [not_or] at hξ
    have hsq : Continuous fun t : ℝ ↦ t ^ 2 := continuous_pow 2
    by_cases hin : |ξ 0| < t0 ∧ |ξ 1| < t0 ^ 2
    · have hev : ∀ᶠ t in 𝓝 t0, (parabolicRectangle t).indicator H ξ = H ξ := by
        have h1 : ∀ᶠ t in 𝓝 t0, |ξ 0| < t := (isOpen_lt continuous_const continuous_id).mem_nhds hin.1
        have h2 : ∀ᶠ t in 𝓝 t0, |ξ 1| < t ^ 2 := (isOpen_lt continuous_const hsq).mem_nhds hin.2
        filter_upwards [h1, h2] with t ht1 ht2
        exact indicator_of_mem (show ξ ∈ parabolicRectangle t from ⟨ht1.le, ht2.le⟩) H
      exact continuousAt_const.congr (hev.mono fun t ht ↦ ht.symm)
    · have hout : t0 < |ξ 0| ∨ t0 ^ 2 < |ξ 1| := by
        rcases not_and_or.mp hin with h | h
        · left; exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hξ.1)
        · right; exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hξ.2)
      have hev : ∀ᶠ t in 𝓝 t0, (parabolicRectangle t).indicator H ξ = 0 := by
        rcases hout with h | h
        · have h1 : ∀ᶠ t in 𝓝 t0, t < |ξ 0| := (isOpen_lt continuous_id continuous_const).mem_nhds h
          filter_upwards [h1] with t ht
          exact indicator_of_notMem (fun hm ↦ absurd hm.1 (not_le.mpr ht)) H
        · have h1 : ∀ᶠ t in 𝓝 t0, t ^ 2 < |ξ 1| := (isOpen_lt hsq continuous_const).mem_nhds h
          filter_upwards [h1] with t ht
          exact indicator_of_notMem (fun hm ↦ absurd hm.2 (not_le.mpr ht)) H
      have : (parabolicRectangle t0).indicator H ξ = 0 := hev.self_of_nhds
      rw [ContinuousAt, this]
      exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)

lemma d06_continuous_x (f : SchwartzMap Plane ℂ) (t : ℝ) :
    Continuous (fun x ↦ parabolicPartial t f x) := by
  unfold parabolicPartial
  rw [d06_fourier2_eq]
  apply continuous_of_dominated (bound := fun ξ ↦ ‖(𝓕 f : SchwartzMap Plane ℂ) ξ‖)
  · intro x
    have hc : Continuous fun ξ : Plane ↦ character (x 0 * ξ 0 + x 1 * ξ 1) :=
      continuous_character.comp (by fun_prop)
    exact ((𝓕 f).continuous.mul hc).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun ξ ↦ by rw [norm_mul, norm_character, mul_one]
  · exact ((𝓕 f).integrable (μ := volume)).norm.integrableOn
  · exact Eventually.of_forall fun ξ ↦
      continuous_const.mul (continuous_character.comp (by fun_prop))

/-- The parabolic partial sums are continuous in `t`, so the parabolic maximal function is a
    supremum over positive rationals and is measurable. -/
theorem rational_sup_eq_parabolic_sup (f : SchwartzMap Plane ℂ) :
    (∀ x : Plane, ContinuousOn (fun t ↦ parabolicPartial t f x) (Ioi 0)) ∧
    (∀ x, parabolicMaximal f x =
      ⨆ (t : ℚ) (_ : 0 < t), ENNReal.ofReal ‖parabolicPartial (t:ℝ) f x‖) ∧
    Measurable (parabolicMaximal f) := by
  have hsup : ∀ x, parabolicMaximal f x =
      ⨆ (t : ℚ) (_ : 0 < t), ENNReal.ofReal ‖parabolicPartial (t:ℝ) f x‖ := by
    intro x
    unfold parabolicMaximal
    apply le_antisymm
    · refine iSup₂_le fun t ht ↦ ?_
      have hcont : ContinuousAt (fun s ↦ ENNReal.ofReal ‖parabolicPartial s f x‖) t :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (continuous_norm.continuousAt.comp ((d06_continuousOn f x).continuousAt (Ioi_mem_nhds ht)))
      have hpos : ∀ n : ℕ, t < t + 1 / ((n:ℝ) + 1) := fun n ↦
        lt_add_of_pos_right t (by positivity)
      choose q hq using fun n : ℕ ↦ exists_rat_btwn (hpos n)
      have hlim : Tendsto (fun n : ℕ ↦ t + 1 / ((n:ℝ) + 1)) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hqt : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun n ↦ (hq n).1.le) (fun n ↦ (hq n).2.le)
      refine le_of_tendsto' (hcont.tendsto.comp hqt) fun n ↦ ?_
      have hqpos : (0:ℚ) < q n := by exact_mod_cast ht.trans (hq n).1
      exact le_iSup₂_of_le (f := fun (s : ℚ) (_ : 0 < s) ↦
        ENNReal.ofReal ‖parabolicPartial (s:ℝ) f x‖) (q n) hqpos le_rfl
    · refine iSup₂_le fun t ht ↦ ?_
      exact le_iSup₂_of_le (f := fun (s : ℝ) (_ : 0 < s) ↦
        ENNReal.ofReal ‖parabolicPartial s f x‖) (t:ℝ) (by exact_mod_cast ht) le_rfl
  refine ⟨d06_continuousOn f, hsup, ?_⟩
  have : parabolicMaximal f = fun x ↦
      ⨆ (t : ℚ) (_ : 0 < t), ENNReal.ofReal ‖parabolicPartial (t:ℝ) f x‖ := funext hsup
  rw [this]
  exact Measurable.iSup fun t ↦ Measurable.iSup fun _ ↦
    (d06_continuous_x f t).measurable.norm.ennreal_ofReal

lemma d07_inner (x ξ : Plane) : x 0 * ξ 0 + x 1 * ξ 1 = inner ℝ x ξ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma d07_fourier2_eq (f : SchwartzMap Plane ℂ) : fourier2 f = ⇑(𝓕 f : SchwartzMap Plane ℂ) := by
  ext ξ
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, fourier2]
  congr 1; ext x
  rw [d07_inner, character, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]

lemma d07_integrableOn (g : SchwartzMap Plane ℂ) (x : Plane) (s : Set Plane) :
    IntegrableOn (fun ξ ↦ g ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) s := by
  refine (g.integrable (μ := volume)).integrableOn.mul_bdd (c := 1) ?_ ?_
  · exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ ↦ (norm_character _).le

lemma d07_pp_eq (f : SchwartzMap Plane ℂ) (t : ℝ) (x : Plane) :
    parabolicPartial t f x = ∫ ξ in parabolicRectangle t,
      (𝓕 f : SchwartzMap Plane ℂ) ξ * character (x 0 * ξ 0 + x 1 * ξ 1) := by
  rw [parabolicPartial, d07_fourier2_eq]

lemma d07_pp_add (f g : SchwartzMap Plane ℂ) (t : ℝ) (x : Plane) :
    parabolicPartial t ⇑(f + g) x = parabolicPartial t f x + parabolicPartial t g x := by
  rw [d07_pp_eq, d07_pp_eq, d07_pp_eq, ← integral_add (d07_integrableOn _ _ _)
    (d07_integrableOn _ _ _)]
  congr 1; ext ξ
  rw [FourierTransform.fourier_add, add_apply, add_mul]

lemma d07_pp_smul (c : ℂ) (f : SchwartzMap Plane ℂ) (t : ℝ) (x : Plane) :
    parabolicPartial t ⇑(c • f) x = c * parabolicPartial t f x := by
  rw [d07_pp_eq, d07_pp_eq, ← integral_const_mul]
  congr 1; ext ξ
  rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, mul_assoc]

lemma d07_pp_bound (f : SchwartzMap Plane ℂ) (t : ℝ) (x : Plane) :
    ‖parabolicPartial t f x‖ ≤ ∫ ξ, ‖(𝓕 f : SchwartzMap Plane ℂ) ξ‖ := by
  rw [d07_pp_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, norm_character, mul_one]
  exact setIntegral_le_integral (𝓕 f : SchwartzMap Plane ℂ).integrable.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)

lemma d07_char_sub (a b : ℝ) : ‖character a - character b‖ ≤ 2 * Real.pi * |a - b| := by
  have h : character a = character b * Complex.exp (Complex.I * ↑(2 * Real.pi * (a - b))) := by
    simp only [character, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h, show character b * Complex.exp (Complex.I * ↑(2 * Real.pi * (a - b))) - character b
    = character b * (Complex.exp (Complex.I * ↑(2 * Real.pi * (a - b))) - 1) by ring,
    norm_mul, norm_character, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

lemma d07_pp_lip (f : SchwartzMap Plane ℂ) (t : ℝ) (x y : Plane) :
    ‖parabolicPartial t f x - parabolicPartial t f y‖ ≤
      (2 * Real.pi * ∫ ξ, ‖ξ‖ ^ 1 * ‖(𝓕 f : SchwartzMap Plane ℂ) ξ‖) * ‖x - y‖ := by
  set g : SchwartzMap Plane ℂ := 𝓕 f
  rw [d07_pp_eq, d07_pp_eq, ← integral_sub (d07_integrableOn _ _ _) (d07_integrableOn _ _ _)]
  have hint : Integrable (fun ξ : Plane ↦ (2 * Real.pi * ‖x - y‖) * (‖ξ‖ ^ 1 * ‖g ξ‖)) :=
    (g.integrable_pow_mul volume 1).const_mul _
  calc _ ≤ ∫ ξ in parabolicRectangle t, ‖g ξ * character (x 0 * ξ 0 + x 1 * ξ 1) -
        g ξ * character (y 0 * ξ 0 + y 1 * ξ 1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in parabolicRectangle t, (2 * Real.pi * ‖x - y‖) * (‖ξ‖ ^ 1 * ‖g ξ‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint.integrableOn (Eventually.of_forall fun ξ ↦ ?_)
        simp only
        rw [← mul_sub, norm_mul, d07_inner, d07_inner]
        calc ‖g ξ‖ * ‖character (inner ℝ x ξ) - character (inner ℝ y ξ)‖
            ≤ ‖g ξ‖ * (2 * Real.pi * |inner ℝ x ξ - inner ℝ y ξ|) :=
              mul_le_mul_of_nonneg_left (d07_char_sub _ _) (norm_nonneg _)
          _ ≤ ‖g ξ‖ * (2 * Real.pi * (‖x - y‖ * ‖ξ‖)) := by
              rw [← inner_sub_left]
              gcongr
              exact abs_real_inner_le_norm _ _
          _ = _ := by ring
    _ ≤ ∫ ξ, (2 * Real.pi * ‖x - y‖) * (‖ξ‖ ^ 1 * ‖g ξ‖) :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)
    _ = _ := by rw [integral_const_mul]; ring

abbrev d07_E := BoundedContinuousFunction (Ioi (0:ℝ)) ℂ

/-- The trajectory `t ↦ parabolicPartial t f x` as a bounded continuous function on `(0,∞)`. -/
def d07_traj (f : SchwartzMap Plane ℂ) (x : Plane) : d07_E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ioi (0:ℝ) ↦ parabolicPartial t f x)
    ((rational_sup_eq_parabolic_sup f).1 x).domRestrict (∫ ξ, ‖(𝓕 f : SchwartzMap Plane ℂ) ξ‖)
    (fun t ↦ d07_pp_bound f t x)

lemma d07_enorm_eq (F : d07_E) : ‖F‖ₑ = ⨆ (t : ℝ) (h : 0 < t), ‖F ⟨t, h⟩‖ₑ := by
  rw [BoundedContinuousFunction.enorm_eq_iSup_enorm, iSup_subtype]; rfl

lemma d07_traj_enorm (f : SchwartzMap Plane ℂ) (x : Plane) :
    ‖d07_traj f x‖ₑ = parabolicMaximal f x := by
  rw [d07_enorm_eq, parabolicMaximal]; simp_rw [ofReal_norm]; rfl

lemma d07_traj_cont (f : SchwartzMap Plane ℂ) : Continuous (d07_traj f) := by
  set K := 2 * Real.pi * ∫ ξ, ‖ξ‖ ^ 1 * ‖(𝓕 f : SchwartzMap Plane ℂ) ξ‖
  have hK : 0 ≤ K := mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ by positivity)
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.coe_toNNReal _ hK]
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hK dist_nonneg)]
  intro t; rw [dist_eq_norm, dist_eq_norm]; exact d07_pp_lip f t x y

lemma d07_traj_add (f g : SchwartzMap Plane ℂ) : d07_traj (f + g) = d07_traj f + d07_traj g := by
  funext x; ext t
  rw [Pi.add_apply, BoundedContinuousFunction.add_apply]; exact d07_pp_add f g t x

lemma d07_traj_smul (c : ℂ) (f : SchwartzMap Plane ℂ) : d07_traj (c • f) = c • d07_traj f := by
  funext x; ext t
  rw [Pi.smul_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]; exact d07_pp_smul c f t x

lemma d07_nnLp_eq {p : ℝ} (hp : 0 < p) (G : Plane → d07_E) (hG : AEStronglyMeasurable G volume) :
    nonnegativeLpNorm volume p (fun x ↦ ‖G x‖ₑ) = eLpNorm G (ENNReal.ofReal p) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hG,
    ENNReal.toReal_ofReal hp.le]; rfl

lemma d07_traj_eLpNorm {p C : ℝ} (hp : 0 < p) (hbound : SchwartzMaximalBound p C)
    (f : SchwartzMap Plane ℂ) : eLpNorm (d07_traj f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [← d07_nnLp_eq hp _ (d07_traj_cont f).aestronglyMeasurable]; simp_rw [d07_traj_enorm]; exact hbound f

lemma d07_traj_memLp {p C : ℝ} (hp : 0 < p) (hbound : SchwartzMaximalBound p C)
    (f : SchwartzMap Plane ℂ) : MemLp (d07_traj f) (ENNReal.ofReal p) volume := by
  exact (d07_traj_eLpNorm hp hbound f).trans_lt
     (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)

section
variable {p C : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def d07_L (hp : 0 < p) (hbound : SchwartzMaximalBound p C) :
    SchwartzMap Plane ℂ →ₗ[ℂ] Lp d07_E (ENNReal.ofReal p) (volume : Measure Plane) where
  toFun f := (d07_traj_memLp hp hbound f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact EventuallyEq.of_eq (d07_traj_add f g)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact EventuallyEq.of_eq (d07_traj_smul c f)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
lemma d07_L_apply (hp : 0 < p) (hbound : SchwartzMaximalBound p C) (f : SchwartzMap Plane ℂ) :
    d07_L hp hbound f = (d07_traj_memLp hp hbound f).toLp _ := rfl

lemma d07_dense : DenseRange
    ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure Plane)).toLinearMap) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := Plane) (F := ℂ) (μ := volume)
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  exact h

lemma d07_L_bound (hp : 0 < p) (hC : 0 ≤ C) (hbound : SchwartzMaximalBound p C)
    (f : SchwartzMap Plane ℂ) : ‖d07_L hp hbound f‖ ≤
      C * ‖(SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure Plane)).toLinearMap f‖ := by
  rw [d07_L_apply, Lp.norm_toLp]
  simp only [ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp]
  calc _ ≤ (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (f.memLp _ volume).eLpNorm_ne_top) (d07_traj_eLpNorm hp hbound f)
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

def d07_Lext (hp : 0 < p) (hbound : SchwartzMaximalBound p C) :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure Plane) →L[ℂ]
      Lp d07_E (ENNReal.ofReal p) (volume : Measure Plane) :=
  (d07_L hp hbound).extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure Plane)).toLinearMap

def d07_S (hp : 0 < p) (hbound : SchwartzMaximalBound p C) (t : ℝ) (f : Plane → ℂ)
    (x : Plane) : ℂ :=
  if h : MemLp f (ENNReal.ofReal p) volume ∧ 0 < t then
    (d07_Lext hp hbound (h.1.toLp f) : Plane → d07_E) x ⟨t, h.2⟩ else 0

lemma d07_S_pos (hp : 0 < p) (hbound : SchwartzMaximalBound p C) {t : ℝ} {f : Plane → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (ht : 0 < t) (x : Plane) :
    d07_S hp hbound t f x = (d07_Lext hp hbound (hf.toLp f) : Plane → d07_E) x ⟨t, ht⟩ := by
  rw [d07_S, dite_eq_left ⟨hf, ht⟩]

end

/-- Specialization of the general dense-family extension lemma to the
    actual parabolic family. No Fourier integral is applied to an arbitrary Lp input. -/
theorem extend_maximal_family_from_dense_class (p C : ℝ) (hp : 1 < p) (hC : 0 < C)
    (hbound : SchwartzMaximalBound p C) :
    ∃ T : ParabolicLpExtension p, ∀ f : Plane → ℂ, MemLp f (ENNReal.ofReal p) volume →
      nonnegativeLpNorm volume p (T.maximal f) ≤ ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hp0 : 0 < p := by linarith
  let T : ParabolicLpExtension p :=
    { S := d07_S hp0 hbound
      measurable := by
        intro t ht f hf
        have : d07_S hp0 hbound t f = fun x ↦
            (d07_Lext hp0 hbound (hf.toLp f) : Plane → d07_E) x ⟨t, ht⟩ :=
          funext fun x ↦ d07_S_pos hp0 hbound hf ht x
        rw [this]
        exact (BoundedContinuousFunction.lipschitz_eval_const
          (⟨t, ht⟩ : Ioi (0:ℝ))).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
      congr_ae := by
        intro t ht f g hf hg hfg
        refine EventuallyEq.of_eq (funext fun x ↦ ?_)
        rw [d07_S_pos hp0 hbound hf ht, d07_S_pos hp0 hbound hg ht,
          (MemLp.toLp_eq_toLp_iff hf hg).2 hfg]
      linear_ae := by
        intro t ht a b f g hf hg
        have hs : MemLp (fun x ↦ a * f x + b * g x) (ENNReal.ofReal p) volume :=
          (hf.const_smul a).add (hg.const_smul b)
        have he : hs.toLp _ = a • hf.toLp f + b • hg.toLp g := by
          rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
          exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun x ↦ rfl)
        filter_upwards [Lp.coeFn_add (a • d07_Lext hp0 hbound (hf.toLp f))
            (b • d07_Lext hp0 hbound (hg.toLp g)),
          Lp.coeFn_smul a (d07_Lext hp0 hbound (hf.toLp f)),
          Lp.coeFn_smul b (d07_Lext hp0 hbound (hg.toLp g))] with x h1 h2 h3
        rw [d07_S_pos hp0 hbound hs ht, d07_S_pos hp0 hbound hf ht, d07_S_pos hp0 hbound hg ht,
          he, map_add, map_smul, map_smul, h1, Pi.add_apply, h2, h3]
        simp only [Pi.smul_apply, BoundedContinuousFunction.add_apply,
          BoundedContinuousFunction.smul_apply, smul_eq_mul]
      agrees_on_schwartz := by
        intro f t ht
        have hf := f.memLp (ENNReal.ofReal p) volume
        have he : hf.toLp ⇑f =
            (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure Plane)).toLinearMap f :=
          rfl
        filter_upwards [(d07_traj_memLp hp0 hbound f).coeFn_toLp] with x hx
        have hL : d07_Lext hp0 hbound
            ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure Plane)).toLinearMap f)
            = d07_L hp0 hbound f :=
          LinearMap.extendOfNorm_eq (d07_dense (p := p)) ⟨C, d07_L_bound hp0 hC.le hbound⟩ f
        rw [d07_S_pos hp0 hbound hf ht, he, hL, d07_L_apply, hx]
        rfl
      continuous_trajectory := by
        intro f hf
        refine Eventually.of_forall fun x ↦ ?_
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Ioi (0:ℝ)).domRestrict (fun t ↦ d07_S hp0 hbound t f x) =
            (d07_Lext hp0 hbound (hf.toLp f) : Plane → d07_E) x := by
          funext s; exact d07_S_pos hp0 hbound hf s.2 x
        rw [this]; exact BoundedContinuousFunction.continuous _ }
  refine ⟨T, fun f hf ↦ ?_⟩
  have hmax : T.maximal f = fun x ↦ ‖(d07_Lext hp0 hbound (hf.toLp f) : Plane → d07_E) x‖ₑ := by
    funext x
    rw [d07_enorm_eq]
    simp only [ParabolicLpExtension.maximal, ofReal_norm]
    refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
    rw [show T.S t f x = _ from d07_S_pos hp0 hbound hf ht x]
  rw [hmax, d07_nnLp_eq hp0 _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def, ← ofReal_norm]
  calc ENNReal.ofReal ‖d07_Lext hp0 hbound (hf.toLp f)‖
      ≤ ENNReal.ofReal (C * ‖hf.toLp f‖) := ENNReal.ofReal_le_ofReal
        (LinearMap.norm_extendOfNorm_apply_le (d07_dense (p := p)) C (d07_L_bound hp0 hC.le hbound) _)
    _ = _ := by
        rw [ENNReal.ofReal_mul hC.le, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae hf.coeFn_toLp]

def offLatticeRadius (n : ℕ) : ℝ := n+1/(4*(n:ℝ)+4)
def latticePoint (k : Fin 2 → ℤ) : Plane := point (k 0) (k 1)

/-- The cutoff rectangle of radius `offLatticeRadius n` contains a lattice point `k` if and
    only if `|k₀| ≤ n` and `|k₁| ≤ n²`; its boundary avoids the lattice. -/
theorem torus_cutoffs_avoid_lattice_boundary (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) < offLatticeRadius n ∧ offLatticeRadius n < n+1 ∧
    (n:ℝ)^2 < (offLatticeRadius n)^2 ∧ (offLatticeRadius n)^2 < (n:ℝ)^2+1 ∧
    ∀ k : Fin 2 → ℤ,
      (latticePoint k ∈ parabolicRectangle (offLatticeRadius n) ↔
        |k 0| ≤ (n:ℤ) ∧ |k 1| ≤ (n:ℤ)^2) ∧
      ContinuousAt ((parabolicRectangle (offLatticeRadius n)).indicator (fun _ ↦ (1:ℂ))) (latticePoint k) := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  set R := offLatticeRadius n with hR
  have hε : 0 < 1/(4*(n:ℝ)+4) := by positivity
  have hε' : 1/(4*(n:ℝ)+4) ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 : (n:ℝ) < R := by rw [hR, offLatticeRadius]; linarith
  have h2 : R < n+1 := by rw [hR, offLatticeRadius]; linarith
  have h3 : (n:ℝ)^2 < R^2 := by nlinarith
  have h4 : R^2 < (n:ℝ)^2+1 := by
    rw [hR, offLatticeRadius]
    have : 2*(n:ℝ)*(1/(4*(n:ℝ)+4)) < 1/2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    nlinarith
  refine ⟨h1, h2, h3, h4, fun k ↦ ?_⟩
  have hp0 : (latticePoint k) 0 = (k 0 : ℝ) := by simp [latticePoint, point]
  have hp1 : (latticePoint k) 1 = (k 1 : ℝ) := by simp [latticePoint, point]
  -- integer comparisons with the non-integral radii
  have c0 : (|(k 0 : ℝ)| ≤ R ↔ |k 0| ≤ (n:ℤ)) := by
    rw [← Int.cast_abs]
    constructor
    · intro h
      have : ((|k 0| : ℤ) : ℝ) < (n:ℝ) + 1 := by linarith
      exact_mod_cast (show |k 0| < (n:ℤ) + 1 by exact_mod_cast this) |> Int.lt_add_one_iff.mp
    · intro h
      have : ((|k 0| : ℤ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast h
      linarith
  have c1 : (|(k 1 : ℝ)| ≤ R^2 ↔ |k 1| ≤ (n:ℤ)^2) := by
    rw [← Int.cast_abs]
    constructor
    · intro h
      have : ((|k 1| : ℤ) : ℝ) < (n:ℝ)^2 + 1 := by linarith
      exact_mod_cast (show |k 1| < (n:ℤ)^2 + 1 by exact_mod_cast this) |> Int.lt_add_one_iff.mp
    · intro h
      have : ((|k 1| : ℤ) : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast h
      linarith
  have hmem : latticePoint k ∈ parabolicRectangle R ↔ |k 0| ≤ (n:ℤ) ∧ |k 1| ≤ (n:ℤ)^2 := by
    simp only [parabolicRectangle, Set.mem_ofPred_eq, hp0, hp1, c0, c1]
  refine ⟨hmem, ?_⟩
  have hc0 : Continuous (fun ξ : Plane ↦ ξ 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous (fun ξ : Plane ↦ ξ 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  by_cases hin : latticePoint k ∈ parabolicRectangle R
  · -- strictly inside: |k0| ≤ n < R and |k1| ≤ n² < R²
    obtain ⟨a0, a1⟩ := hmem.mp hin
    have s0 : |(k 0 : ℝ)| < R := by
      have : ((|k 0| : ℤ) : ℝ) ≤ n := by exact_mod_cast a0
      rw [← Int.cast_abs]; linarith
    have s1 : |(k 1 : ℝ)| < R^2 := by
      have : ((|k 1| : ℤ) : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast a1
      rw [← Int.cast_abs]; linarith
    set U := {ξ : Plane | |ξ 0| < R ∧ |ξ 1| < R^2}
    have hU : IsOpen U :=
      (isOpen_lt (continuous_abs.comp hc0) continuous_const).inter
        (isOpen_lt (continuous_abs.comp hc1) continuous_const)
    have hkU : latticePoint k ∈ U := by simp only [U, Set.mem_ofPred_eq, hp0, hp1]; exact ⟨s0, s1⟩
    apply (continuousAt_const (y := (1:ℂ))).congr
    filter_upwards [hU.mem_nhds hkU] with ξ hξ
    rw [indicator_of_mem]
    exact ⟨hξ.1.le, hξ.2.le⟩
  · -- strictly outside
    have hout : R < |(k 0 : ℝ)| ∨ R^2 < |(k 1 : ℝ)| := by
      rw [hmem] at hin
      by_cases a0 : |k 0| ≤ (n:ℤ)
      · right
        have a1 : (n:ℤ)^2 + 1 ≤ |k 1| := by
          by_contra h; exact hin ⟨a0, by omega⟩
        have : (n:ℝ)^2 + 1 ≤ ((|k 1| : ℤ) : ℝ) := by exact_mod_cast a1
        rw [← Int.cast_abs]; linarith
      · left
        have : (n:ℝ) + 1 ≤ ((|k 0| : ℤ) : ℝ) := by exact_mod_cast (show (n:ℤ) + 1 ≤ |k 0| by omega)
        rw [← Int.cast_abs]; linarith
    set U := {ξ : Plane | R < |ξ 0| ∨ R^2 < |ξ 1|}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (continuous_abs.comp hc0)).union
        (isOpen_lt continuous_const (continuous_abs.comp hc1))
    have hkU : latticePoint k ∈ U := by simp only [U, Set.mem_ofPred_eq, hp0, hp1]; exact hout
    apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [hU.mem_nhds hkU] with ξ hξ
    rw [indicator_of_notMem]
    simp only [parabolicRectangle, Set.mem_ofPred_eq, not_and_or, not_le]
    exact hξ

def torusRectanglePartial (t : ℝ) (f : Torus → ℂ) (x : Torus) : ℂ :=
  ∑ k₁ ∈ Finset.Icc (-⌊t⌋) ⌊t⌋,
    ∑ k₂ ∈ Finset.Icc (-⌊t^2⌋) ⌊t^2⌋,
      torusFourierCoeff f ![k₁,k₂]*UnitAddTorus.mFourier ![k₁,k₂] x
def RectangularMaximalTransference (p A : ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (C : ℝ), 0 < C →
    (∀ i, 0 < t i ∧ ∀ k : ℤ, t i ≠ k ∧ (t i)^2 ≠ k) →
    (∀ f : SchwartzMap Plane ℂ,
      nonnegativeLpNorm volume p (fun x ↦ ⨆ i, ENNReal.ofReal ‖parabolicPartial (t i) f x‖) ≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume) →
    ∀ f : Torus → ℂ, MemLp f (ENNReal.ofReal p) torusMeasure →
      nonnegativeLpNorm torusMeasure p (fun x ↦ ⨆ i, ENNReal.ofReal ‖torusRectanglePartial (t i) f x‖) ≤
        ENNReal.ofReal (A*C)*eLpNorm f (ENNReal.ofReal p) torusMeasure
def TorusMaximalBound (p C : ℝ) : Prop := ∀ f : Torus → ℂ,
  MemLp f (ENNReal.ofReal p) torusMeasure →
    nonnegativeLpNorm torusMeasure p (torusMaximal f) ≤
      ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) torusMeasure

lemma d09_floor (n : ℕ) (hn : 1 ≤ n) :
    ⌊offLatticeRadius n⌋ = (n:ℤ) ∧ ⌊(offLatticeRadius n)^2⌋ = (n:ℤ)^2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := torus_cutoffs_avoid_lattice_boundary n hn
  refine ⟨Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

lemma d09_partial_eq (n : ℕ) (hn : 1 ≤ n) (f : Torus → ℂ) :
    torusPartial n f = torusRectanglePartial (offLatticeRadius n) f := by
  obtain ⟨a, b⟩ := d09_floor n hn
  funext x
  simp only [torusPartial, torusRectanglePartial, a, b]

lemma d09_radius_ok (n : ℕ) (hn : 1 ≤ n) :
    0 < offLatticeRadius n ∧ ∀ k : ℤ, offLatticeRadius n ≠ k ∧ (offLatticeRadius n)^2 ≠ k := by
  obtain ⟨h1, h2, h3, h4, -⟩ := torus_cutoffs_avoid_lattice_boundary n hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by linarith, fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [h] at h1 h2
    have a : (n:ℤ) < k := by exact_mod_cast h1
    have b : k < (n:ℤ) + 1 := by exact_mod_cast h2
    omega
  · rw [h] at h3 h4
    have a : (n:ℤ)^2 < k := by exact_mod_cast h3
    have b : k < (n:ℤ)^2 + 1 := by exact_mod_cast h4
    omega

/-- the finite truncations -/
def d09_g (f : Torus → ℂ) (N : ℕ) (x : Torus) : ℝ≥0∞ :=
  ⨆ i : Fin N, ENNReal.ofReal ‖torusRectanglePartial (offLatticeRadius (i.1+1)) f x‖

lemma d09_g_mono (f : Torus → ℂ) : Monotone (d09_g f) := by
  intro N M hNM x
  refine iSup_le fun i ↦ ?_
  exact le_iSup (fun j : Fin M ↦ ENNReal.ofReal ‖torusRectanglePartial (offLatticeRadius (j.1+1)) f x‖)
    (Fin.castLE hNM i)

lemma d09_g_meas (f : Torus → ℂ) (N : ℕ) : Measurable (d09_g f N) := by
  unfold d09_g
  refine Measurable.iSup fun i ↦ ?_
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  unfold torusRectanglePartial
  fun_prop

lemma d09_max_eq (f : Torus → ℂ) (x : Torus) :
    torusMaximal f x = ⨆ N, d09_g f N x := by
  unfold torusMaximal d09_g
  apply le_antisymm
  · refine iSup₂_le fun n hn ↦ ?_
    refine le_trans ?_ (le_iSup _ n)
    refine le_trans ?_ (le_iSup _ (⟨n-1, by omega⟩ : Fin n))
    have : n - 1 + 1 = n := by omega
    simp only [this, d09_partial_eq n hn, le_refl]
  · refine iSup_le fun N ↦ iSup_le fun i ↦ ?_
    refine le_trans ?_ (le_iSup₂ (f := fun n (_ : 1 ≤ n) ↦ ENNReal.ofReal ‖torusPartial n f x‖)
      (i.1+1) (by omega))
    rw [d09_partial_eq _ (by omega)]

/-- Euclidean maximal bounds transfer to the torus. -/
theorem torus_maximal_from_euclidean (p C A : ℝ) (hp : 1 < p) (hC : 0 < C)
    (hEucl : SchwartzMaximalBound p C) (htrans : RectangularMaximalTransference p A) :
    TorusMaximalBound p (A*C) := by
  intro f hf
  have hp0 : 0 < p := by linarith
  set B := ENNReal.ofReal (A*C)*eLpNorm f (ENNReal.ofReal p) torusMeasure
  -- finite-family bounds
  have hN : ∀ N, ∫⁻ x, (d09_g f N x)^p ∂torusMeasure ≤ B^p := by
    intro N
    have := htrans N (fun i : Fin N ↦ offLatticeRadius (i.1+1)) C hC
      (fun i ↦ d09_radius_ok _ (by omega)) (fun g ↦ ?_) f hf
    · unfold nonnegativeLpNorm at this
      rw [one_div, ENNReal.rpow_inv_le_iff hp0] at this
      exact this
    · refine le_trans ?_ (hEucl g)
      unfold nonnegativeLpNorm
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      refine iSup_le fun i ↦ ?_
      exact le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) ↦ ENNReal.ofReal ‖parabolicPartial t g x‖)
        (offLatticeRadius (i.1+1)) (d09_radius_ok _ (by omega)).1
  have hpow : ∀ x, (torusMaximal f x)^p = ⨆ N, (d09_g f N x)^p := by
    intro x
    rw [d09_max_eq]
    exact Monotone.map_iSup_of_continuousAt (f := fun y : ℝ≥0∞ ↦ y^p)
      (ENNReal.continuous_rpow_const.continuousAt) (ENNReal.monotone_rpow_of_nonneg hp0.le)
      (ENNReal.zero_rpow_of_pos hp0)
  unfold nonnegativeLpNorm
  rw [one_div, ENNReal.rpow_inv_le_iff hp0]
  simp_rw [hpow]
  rw [lintegral_iSup (fun N ↦ (d09_g_meas f N).pow_const p)
    (fun N M h x ↦ ENNReal.rpow_le_rpow (d09_g_mono f h x) hp0.le)]
  exact iSup_le hN

def torusPolynomial (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) (x : Torus) : ℂ :=
  ∑ k ∈ S, a k*UnitAddTorus.mFourier k x
def PolynomialDensity (p : ℝ) : Prop :=
  ∀ f : Torus → ℂ, MemLp f (ENNReal.ofReal p) torusMeasure → ∀ ε > 0,
    ∃ (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ),
      eLpNorm (fun x ↦ f x-torusPolynomial S a x) (ENNReal.ofReal p) torusMeasure < ENNReal.ofReal ε

lemma d10_integral_fourier (k : ℤ) :
    ∫ t, fourier k t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h (by norm_num : (0:ℝ) < 1))

lemma d10_integral_mFourier (m : Fin 2 → ℤ) :
    ∫ x, UnitAddTorus.mFourier m x ∂torusMeasure = if m = 0 then 1 else 0 := by
  have : (fun x : Torus ↦ UnitAddTorus.mFourier m x) = fun x ↦ ∏ i, fourier (m i) (x i) := rfl
  rw [this, torusMeasure, integral_fintype_prod_eq_prod (fun i (t : UnitAddCircle) ↦ fourier (m i) t)]
  simp only [d10_integral_fourier]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hi' : m i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi'])

lemma d10_coeff_mFourier (j k : Fin 2 → ℤ) :
    torusFourierCoeff (fun x ↦ UnitAddTorus.mFourier j x) k = if j = k then 1 else 0 := by
  unfold torusFourierCoeff
  have : (fun x : Torus ↦ UnitAddTorus.mFourier j x * conj (UnitAddTorus.mFourier k x)) =
      fun x ↦ UnitAddTorus.mFourier (j + -k) x := by
    funext x; rw [UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
  rw [this, d10_integral_mFourier]
  congr 1
  apply propext; constructor
  · intro h; have := congrArg (· + k) h; simpa using this
  · intro h; subst h; simp

lemma torus_character_mul_integrable (g : Torus → ℂ) (hg : Integrable g torusMeasure) (k : Fin 2 → ℤ) :
    Integrable (fun x ↦ g x * conj (UnitAddTorus.mFourier k x)) torusMeasure := by
  refine hg.mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact hg.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp (UnitAddTorus.mFourier k).continuous).aestronglyMeasurable)
  · have h1 : ‖UnitAddTorus.mFourier k x‖ ≤ 1 := by
      have := (UnitAddTorus.mFourier k).norm_coe_le_norm x
      rwa [UnitAddTorus.mFourier_norm] at this
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma d10_coeff_poly (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) (k : Fin 2 → ℤ) :
    torusFourierCoeff (torusPolynomial S a) k = if k ∈ S then a k else 0 := by
  unfold torusFourierCoeff torusPolynomial
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ ↦ integral_const_mul (a j) _]
    have := fun j ↦ d10_coeff_mFourier j k
    unfold torusFourierCoeff at this
    simp_rw [this]
    simp
  · intro j _
    simp_rw [mul_assoc]
    apply Integrable.const_mul
    exact torus_character_mul_integrable _ ((UnitAddTorus.mFourier j).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) k

lemma d10_integrable_poly (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) :
    Integrable (torusPolynomial S a) torusMeasure := by
  have hc : Continuous (torusPolynomial S a) := by
    unfold torusPolynomial; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma d10_vec_inj : Function.Injective (fun q : ℤ × ℤ ↦ (![q.1, q.2] : Fin 2 → ℤ)) := by
  intro q r h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact Prod.ext h0 h1

lemma d10_partial_poly (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) (n : ℕ)
    (hn : ∀ k ∈ S, |k 0| ≤ n ∧ |k 1| ≤ n) (x : Torus) :
    torusPartial n (torusPolynomial S a) x = torusPolynomial S a x := by
  unfold torusPartial
  simp_rw [d10_coeff_poly]
  set F : (Fin 2 → ℤ) → ℂ := fun k ↦ (if k ∈ S then a k else 0) * UnitAddTorus.mFourier k x
  change ∑ k₁ ∈ _, ∑ k₂ ∈ _, F ![k₁, k₂] = _
  rw [← Finset.sum_product' (f := fun k₁ k₂ ↦ F ![k₁, k₂])]
  rw [← Finset.sum_image (f := F) (fun q _ r _ h ↦ d10_vec_inj h)]
  unfold torusPolynomial
  symm
  have : ∑ k ∈ S, a k * UnitAddTorus.mFourier k x = ∑ k ∈ S, F k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [F, hk]
  rw [this]
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_image]
    refine ⟨(k 0, k 1), ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := hn k hk
      have hnn : (n:ℤ) ≤ (n:ℤ)^2 := by nlinarith [(Nat.cast_nonneg n : (0:ℤ) ≤ n)]
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      rw [abs_le] at h0 h1
      refine ⟨⟨h0.1, h0.2⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
    · funext i; fin_cases i <;> rfl
  · intro k _ hk
    simp [F, hk]

lemma d10_partial_sub (f g : Torus → ℂ) (hf : Integrable f torusMeasure)
    (hg : Integrable g torusMeasure) (n : ℕ) (x : Torus) :
    torusPartial n (fun y ↦ f y - g y) x = torusPartial n f x - torusPartial n g x := by
  unfold torusPartial
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [← sub_mul]
  congr 1
  unfold torusFourierCoeff
  simp_rw [sub_mul]
  exact integral_sub (torus_character_mul_integrable f hf _) (torus_character_mul_integrable g hg _)

lemma d10_measurable_maximal (g : Torus → ℂ) : Measurable (torusMaximal g) := by
  unfold torusMaximal
  refine Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦ ?_
  have hc : Continuous (torusPartial n g) := by
    unfold torusPartial; fun_prop
  exact ENNReal.measurable_ofReal.comp hc.norm.measurable

/-- Chebyshev for the maximal function. -/
lemma d10_cheb_max (p C : ℝ) (hp : 1 < p) (hmax : TorusMaximalBound p C)
    (g : Torus → ℂ) (hg : MemLp g (ENNReal.ofReal p) torusMeasure) (d : ℝ) (hd : 0 < d) :
    torusMeasure {x | ENNReal.ofReal d ≤ torusMaximal g x} ≤
      (ENNReal.ofReal d ^ p)⁻¹ * (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) torusMeasure) ^ p := by
  have hp0 : 0 < p := by linarith
  have hδ : ENNReal.ofReal d ^ p ≠ 0 := by
    apply (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd) ENNReal.ofReal_ne_top).ne'
  have hδ' : ENNReal.ofReal d ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hmeas : Measurable fun x ↦ torusMaximal g x ^ p :=
    (d10_measurable_maximal g).pow_const p
  have h1 := mul_meas_ge_le_lintegral₀ (μ := torusMeasure) hmeas.aemeasurable (ENNReal.ofReal d ^ p)
  have hsub : {x | ENNReal.ofReal d ≤ torusMaximal g x} ⊆
      {x | ENNReal.ofReal d ^ p ≤ torusMaximal g x ^ p} := fun x hx ↦
    ENNReal.rpow_le_rpow hx hp0.le
  have h2 : ∫⁻ x, torusMaximal g x ^ p ∂torusMeasure ≤
      (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) torusMeasure) ^ p := by
    have := ENNReal.rpow_le_rpow (hmax g hg) hp0.le
    unfold nonnegativeLpNorm at this
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
  calc torusMeasure {x | ENNReal.ofReal d ≤ torusMaximal g x}
      ≤ torusMeasure {x | ENNReal.ofReal d ^ p ≤ torusMaximal g x ^ p} := measure_mono hsub
    _ = (ENNReal.ofReal d ^ p)⁻¹ * (ENNReal.ofReal d ^ p *
          torusMeasure {x | ENNReal.ofReal d ^ p ≤ torusMaximal g x ^ p}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hδ hδ', one_mul]
    _ ≤ _ := by gcongr; exact h1.trans h2

lemma d10_memLp_poly (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) (q : ℝ≥0∞) :
    MemLp (torusPolynomial S a) q torusMeasure := by
  have hc : Continuous (torusPolynomial S a) := by
    unfold torusPolynomial; fun_prop
  refine MemLp.of_bound hc.aestronglyMeasurable ‖(⟨_, hc⟩ : C(Torus, ℂ))‖ (ae_of_all _ fun x ↦ ?_)
  exact (⟨_, hc⟩ : C(Torus, ℂ)).norm_coe_le_norm x

lemma d10_bad_bound (p C : ℝ) (hp : 1 < p) (hmax : TorusMaximalBound p C)
    (hdense : PolynomialDensity p)
    (f : Torus → ℂ) (hf : MemLp f (ENNReal.ofReal p) torusMeasure) (d : ℝ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    torusMeasure {x | ¬ ∀ᶠ n in atTop, ‖torusPartial n f x - f x‖ < 2 * d} ≤
      ((ENNReal.ofReal d ^ p)⁻¹ * ENNReal.ofReal C ^ p + (ENNReal.ofReal d)⁻¹ ^ p) *
        ENNReal.ofReal ε ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  obtain ⟨S, a, he⟩ := hdense f hf ε hε
  set P := torusPolynomial S a with hPdef
  set g : Torus → ℂ := fun x ↦ f x - P x with hgdef
  have hg : MemLp g (ENNReal.ofReal p) torusMeasure := hf.sub (d10_memLp_poly S a _)
  set N : ℕ := S.sup (fun k ↦ (k 0).natAbs + (k 1).natAbs) with hN
  have hsub : {x | ¬ ∀ᶠ n in atTop, ‖torusPartial n f x - f x‖ < 2 * d} ⊆
      {x | ENNReal.ofReal d ≤ torusMaximal g x} ∪ {x | ENNReal.ofReal d ≤ ‖g x‖ₑ} := by
    intro x hx
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
    apply hx
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hbd : ∀ k ∈ S, |k 0| ≤ n ∧ |k 1| ≤ n := by
      intro k hk
      have hle : (k 0).natAbs + (k 1).natAbs ≤ N :=
        Finset.le_sup (f := fun k ↦ (k 0).natAbs + (k 1).natAbs) hk
      have e0 : |k 0| = ((k 0).natAbs : ℤ) := Int.abs_eq_natAbs _
      have e1 : |k 1| = ((k 1).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [e0, e1]; constructor <;> exact_mod_cast (by omega)
    have hP := d10_partial_poly S a n hbd x
    have hs := d10_partial_sub f P (hf.integrable hp1) (d10_integrable_poly S a) n x
    have heq : torusPartial n f x - f x = torusPartial n g x - g x := by
      change _ = torusPartial n (fun y ↦ f y - P y) x - (f x - P x)
      rw [hs, hP]; ring
    have h1 : ENNReal.ofReal ‖torusPartial n g x‖ < ENNReal.ofReal d := by
      refine lt_of_le_of_lt ?_ hc.1
      unfold torusMaximal
      exact le_iSup₂_of_le (f := fun (n : ℕ) (_ : 1 ≤ n) ↦ ENNReal.ofReal ‖torusPartial n g x‖)
        n (by omega) le_rfl
    have h1' : ‖torusPartial n g x‖ < d := (ENNReal.ofReal_lt_ofReal_iff hd).mp h1
    have h2 : ‖g x‖ < d := by
      have := hc.2
      rw [← ofReal_norm] at this
      exact (ENNReal.ofReal_lt_ofReal_iff hd).mp this
    rw [heq]
    calc ‖torusPartial n g x - g x‖ ≤ ‖torusPartial n g x‖ + ‖g x‖ := norm_sub_le _ _
      _ < 2 * d := by linarith
  have hδ0 : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
  have hc1 := d10_cheb_max p C hp hmax g hg d hd
  have hc2 := meas_ge_le_mul_pow_eLpNorm_enorm (μ := torusMeasure) (f := g)
    (p := ENNReal.ofReal p) (by positivity) ENNReal.ofReal_ne_top hδ0
    (fun h ↦ absurd h ENNReal.ofReal_ne_top)
  rw [hpr] at hc2
  set e := eLpNorm g (ENNReal.ofReal p) torusMeasure with hedef
  have hee : e ≤ ENNReal.ofReal ε := he.le
  calc torusMeasure {x | ¬ ∀ᶠ n in atTop, ‖torusPartial n f x - f x‖ < 2 * d}
      ≤ torusMeasure ({x | ENNReal.ofReal d ≤ torusMaximal g x} ∪
          {x | ENNReal.ofReal d ≤ ‖g x‖ₑ}) := measure_mono hsub
    _ ≤ torusMeasure {x | ENNReal.ofReal d ≤ torusMaximal g x} +
          torusMeasure {x | ENNReal.ofReal d ≤ ‖g x‖ₑ} := measure_union_le _ _
    _ ≤ (ENNReal.ofReal d ^ p)⁻¹ * (ENNReal.ofReal C * e) ^ p +
          (ENNReal.ofReal d)⁻¹ ^ p * e ^ p := add_le_add hc1 hc2
    _ = ((ENNReal.ofReal d ^ p)⁻¹ * ENNReal.ofReal C ^ p + (ENNReal.ofReal d)⁻¹ ^ p) * e ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ring
    _ ≤ _ := by gcongr

/-- A torus maximal bound plus density of trigonometric polynomials gives a.e. convergence of
    the parabolic partial sums. -/
theorem torus_ae_convergence_from_maximal (p C : ℝ) (hp : 1 < p)
    (hmax : TorusMaximalBound p C) (hdense : PolynomialDensity p)
    (f : Torus → ℂ) (hf : MemLp f (ENNReal.ofReal p) torusMeasure) :
    ∀ᵐ x ∂torusMeasure, Tendsto (fun n : ℕ ↦ torusPartial n f x) atTop (𝓝 (f x)) := by
  have hp0 : 0 < p := by linarith
  have key : ∀ d : ℝ, 0 < d →
      torusMeasure {x | ¬ ∀ᶠ n in atTop, ‖torusPartial n f x - f x‖ < 2 * d} = 0 := by
    intro d hd
    set K := (ENNReal.ofReal d ^ p)⁻¹ * ENNReal.ofReal C ^ p + (ENNReal.ofReal d)⁻¹ ^ p with hK
    have hδ0 : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
    have hδp : ENNReal.ofReal d ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd) ENNReal.ofReal_ne_top).ne'
    have hKt : K ≠ ∞ := by
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hδp)
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
        ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.inv_ne_top.mpr hδ0)⟩
    have hlim : Tendsto (fun m : ℕ ↦ K * ENNReal.ofReal (1 / ((m : ℝ) + 1)) ^ p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1)) ^ p) atTop (𝓝 0) := by
        have := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1
        rwa [ENNReal.zero_rpow_of_pos hp0] at this
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hKt)
    refine le_antisymm (ge_of_tendsto' hlim fun m ↦ ?_) zero_le
    exact d10_bad_bound p C hp hmax hdense f hf d hd _ (by positivity)
  have hall : ∀ᵐ x ∂torusMeasure, ∀ m : ℕ,
      x ∉ {x | ¬ ∀ᶠ n in atTop, ‖torusPartial n f x - f x‖ < 2 * (1 / ((m : ℝ) + 1))} :=
    ae_all_iff.mpr fun m ↦ measure_eq_zero_iff_ae_notMem.mp (key _ (by positivity))
  filter_upwards [hall] with x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hxm : ∀ᶠ n in atTop, ‖torusPartial n f x - f x‖ < 2 * (1 / ((m : ℝ) + 1)) := by
    simpa using hx m
  filter_upwards [hxm] with n hn
  rw [dist_eq_norm]
  linarith

def RestrictedInterpolation : Prop :=
  ∀ p q₀ q₁ C₀ C₁ : ℝ, 1 < q₀ → q₀ < p → p < q₁ → 0 < C₀ → 0 < C₁ →
    FiniteRationalRestricted q₀ C₀ → FiniteRationalRestricted q₁ C₁ →
    ∃ C > 0, SchwartzMaximalBound p C
def MainConclusions (p : ℝ) : Prop :=
  (∃ C > 0, SchwartzMaximalBound p C) ∧
  (∃ C > 0, ∃ T : ParabolicLpExtension p,
    ∀ f, MemLp f (ENNReal.ofReal p) volume →
      nonnegativeLpNorm volume p (T.maximal f) ≤ ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume) ∧
  (∃ C > 0, TorusMaximalBound p C) ∧
  (∀ f, MemLp f (ENNReal.ofReal p) torusMeasure →
    ∀ᵐ x ∂torusMeasure, Tendsto (fun n : ℕ ↦ torusPartial n f x) atTop (𝓝 (f x)))

/-- Assembly of the main conclusions from finite rational restricted bounds,
    restricted interpolation, transference and density. These four hypotheses are
    discharged in `parabolic_maximal_assembly`. -/
theorem parabolic_maximal_conditional
    (hreduce : ∀ p p₀ : ℝ, (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀) →
      ∃ C > 0, FiniteRationalRestricted p C)
    (hinterp : RestrictedInterpolation)
    (htrans : ∀ p : ℝ, 1 < p → ∃ A > 0, RectangularMaximalTransference p A)
    (hdense : ∀ p : ℝ, 1 < p → PolynomialDensity p) :
    ∀ p : ℝ, 1 < p → MainConclusions p := by
  intro p hp
  have hfr : ∀ q p₀ : ℝ, (1 < p₀ ∧ p₀ < q ∧ q < 2) ∨ (2 < q ∧ q < p₀) →
      ∃ C > 0, FiniteRationalRestricted q C := hreduce
  set m := min p 2 with hm
  have hm1 : 1 < m := lt_min hp (by norm_num)
  have hm2 : m ≤ 2 := min_le_right _ _
  have hmp : m ≤ p := min_le_left _ _
  set q₀ := (1 + m) / 2 with hq₀
  obtain ⟨C₀, hC₀, h₀⟩ := hfr q₀ ((1 + q₀) / 2) (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  obtain ⟨C₁, hC₁, h₁⟩ := hfr (p + 2) (p + 3) (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨C, hC, hS⟩ := hinterp p q₀ (p + 2) C₀ C₁ (by linarith) (by linarith) (by linarith)
    hC₀ hC₁ h₀ h₁
  obtain ⟨A, hA, hT⟩ := htrans p hp
  have htor := torus_maximal_from_euclidean p C A hp hC hS hT
  refine ⟨⟨C, hC, hS⟩, ⟨C, hC, extend_maximal_family_from_dense_class p C hp hC hS⟩,
    ⟨A * C, mul_pos hA hC, htor⟩, fun f hf ↦ ?_⟩
  exact torus_ae_convergence_from_maximal p (A * C) hp htor (hdense p hp) f hf

end RectangleFourierSum.Internal
