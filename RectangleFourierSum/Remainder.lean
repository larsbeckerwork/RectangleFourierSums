module

public import RectangleFourierSum.Packing

@[expose] public section
/-! # Remainder estimates

The remainder terms of the decomposition: freezing the frequency inside a tree,
local moment estimates and the polynomial count of remainder trees. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

def box (a b : Plane) : Set Plane := {x | ∀ i, x i ∈ Icc (a i) (b i)}
def StrongA2 (w : Plane → ℝ) (K : ℝ) : Prop :=
  (∀ᵐ x ∂volume, 0 < w x) ∧ LocallyIntegrable w volume ∧ LocallyIntegrable (fun x ↦ (w x)⁻¹) volume ∧
  ∀ a b : Plane, (∀ i, a i < b i) →
    ((∫ x in box a b, w x)/((b 0-a 0)*(b 1-a 1))) *
    ((∫ x in box a b, (w x)⁻¹)/((b 0-a 0)*(b 1-a 1))) ≤ K
def realStrong (h : Plane → ℝ) (x : Plane) : ℝ := (strongMaximal h x).toReal

lemma r04_box_eq (a b : Plane) :
    box a b = ⋂ i, (fun x : Plane ↦ x i) ⁻¹' Icc (a i) (b i) := by
  ext x; simp only [box, mem_ofPred_eq, mem_iInter, mem_preimage]

lemma r04_box_meas (a b : Plane) : MeasurableSet (box a b) := by
  rw [r04_box_eq]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (by fun_prop)

lemma r04_box_volume (a b : Plane) (hab : ∀ i, a i < b i) :
    volume (box a b) = ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
  have hset : box a b = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (a i) (b i)) := by
    ext y; simp only [box, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 (hab 0).le)]

lemma r04_M_congr (f g : Plane → ℝ) (hfg : f =ᵐ[volume] g) :
    strongMaximal f = strongMaximal g := by
  funext x
  simp only [strongMaximal]
  refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => iSup_congr fun _ => ?_
  congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun y hy => by simp only [hy]))

lemma r04_avg_le (f : Plane → ℝ) (a b : Plane) (hab : ∀ i, a i < b i) (x : Plane)
    (hx : x ∈ box a b) :
    (∫⁻ y in box a b, ENNReal.ofReal |f y|) / ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) ≤
      strongMaximal f x :=
  le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))

lemma r04_norm_eq (g : Plane → ℝ) (hgm : AEStronglyMeasurable g volume) (hg : ∀ x, 0 ≤ g x) (p : ℝ) (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (g x) ^ p) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hgm,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hg x)]

lemma r04_eLp_toReal (F : Plane → ℝ≥0∞) (hF : Measurable F) (p : ℝ) (hp : 0 < p) :
    eLpNorm (fun x => (F x).toReal) (ENNReal.ofReal p) volume ≤ (∫⁻ x, F x ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hF.ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp.le)
    (by positivity)
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le

lemma r04_mink (e : ℕ → Plane → ℝ≥0∞) (he : ∀ n, Measurable (e n)) (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ x, (∑' n, e n x) ^ p) ^ (1 / p) ≤ ∑' n, (∫⁻ x, e n x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hfin : ∀ N, (∫⁻ x, (∑ n ∈ Finset.range N, e n x) ^ p) ^ (1 / p) ≤
      ∑ n ∈ Finset.range N, (∫⁻ x, e n x ^ p) ^ (1 / p) := by
    intro N
    induction N with
    | zero =>
      simp [ENNReal.zero_rpow_of_pos hp0, hp0]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      calc (∫⁻ x, (∑ n ∈ Finset.range N, e n x + e N x) ^ p) ^ (1 / p)
          ≤ (∫⁻ x, (∑ n ∈ Finset.range N, e n x) ^ p) ^ (1 / p) + (∫⁻ x, e N x ^ p) ^ (1 / p) :=
            ENNReal.lintegral_Lp_add_le (f := fun x => ∑ n ∈ Finset.range N, e n x) (g := e N)
              (Finset.measurable_sum _ fun n _ => he n).aemeasurable (he N).aemeasurable hp
        _ ≤ _ := by gcongr
  have ht : Tendsto (fun N => (∫⁻ x, (∑ n ∈ Finset.range N, e n x) ^ p) ^ (1 / p)) atTop
      (𝓝 ((∫⁻ x, (∑' n, e n x) ^ p) ^ (1 / p))) := by
    refine ((ENNReal.continuous_rpow_const).tendsto _).comp ?_
    refine lintegral_tendsto_of_tendsto_of_monotone (fun N =>
      ((Finset.measurable_sum _ fun n _ => he n).pow_const _).aemeasurable) ?_ ?_
    · exact Eventually.of_forall fun x m n hmn => ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp0.le
    · exact Eventually.of_forall fun x =>
        ((ENNReal.continuous_rpow_const).tendsto _).comp (ENNReal.tendsto_nat_tsum _)
  exact le_of_tendsto' ht fun N => (hfin N).trans (ENNReal.sum_le_tsum _)

lemma r04_c_succ (B : ℝ) (hB : 0 < B) (n : ℕ) :
    (2 * B) ^ (-(n : ℤ)) = 2 * B * (2 * B) ^ (-((n + 1 : ℕ) : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
  have : 0 < 2 * B := by positivity
  field_simp

lemma r04_locint (f : Plane → ℝ)
    (hf : ∀ a b : Plane, (∀ i, a i < b i) → IntegrableOn f (box a b)) :
    LocallyIntegrable f volume := by
  intro x
  refine ⟨box (WithLp.toLp 2 fun i => x i - 1) (WithLp.toLp 2 fun i => x i + 1), ?_,
    hf _ _ fun i => by simp; linarith⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y hy i => ?_
  have h1 : dist (y i) (x i) ≤ dist y x := PiLp.dist_apply_le y x i
  rw [Metric.mem_ball] at hy
  rw [Real.dist_eq] at h1
  have h2 := abs_lt.1 (lt_of_le_of_lt h1 hy)
  simp only [mem_Icc]
  constructor <;> linarith [h2.1, h2.2]

lemma r04_A2 (u : Plane → ℝ) (p B : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hB : 0 < B)
    (hupos : ∀ᵐ x ∂volume, 0 < u x) (huae : AEStronglyMeasurable u volume)
    (huloc : ∀ a b : Plane, (∀ i, a i < b i) → IntegrableOn u (box a b))
    (hA1 : ∀ a b : Plane, (∀ i, a i < b i) → ∀ᵐ x ∂volume, x ∈ box a b →
      (∫ y in box a b, u y) / ((b 0 - a 0) * (b 1 - a 1)) ≤ 2 * B * u x) :
    StrongA2 (fun x ↦ (u x) ^ (p - 2)) ((2 * B) ^ (2 - p)) := by
  set θ := 2 - p with hθ
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have h2B : 0 < 2 * B := by positivity
  have hinv : ∀ x, 0 < u x → ((u x) ^ (p - 2))⁻¹ = u x ^ θ := fun x hx => by
    rw [← Real.rpow_neg hx.le]; congr 1; ring
  have hbox : ∀ a b : Plane, (∀ i, a i < b i) →
      IntegrableOn (fun x ↦ (u x) ^ (p - 2)) (box a b) ∧
      IntegrableOn (fun x ↦ ((u x) ^ (p - 2))⁻¹) (box a b) ∧
      ((∫ x in box a b, (u x) ^ (p - 2)) / ((b 0 - a 0) * (b 1 - a 1))) *
        ((∫ x in box a b, ((u x) ^ (p - 2))⁻¹) / ((b 0 - a 0) * (b 1 - a 1))) ≤
          (2 * B) ^ θ := by
    intro a b hab
    set R := box a b with hR
    set D := (b 0 - a 0) * (b 1 - a 1) with hD
    have hD0 : 0 < D := mul_pos (sub_pos.2 (hab 0)) (sub_pos.2 (hab 1))
    have hRm : MeasurableSet R := r04_box_meas a b
    have hRvol : volume R = ENNReal.ofReal D := r04_box_volume a b hab
    have hRreal : volume.real R = D := by
      rw [Measure.real, hRvol, ENNReal.toReal_ofReal hD0.le]
    have : IsFiniteMeasure (volume.restrict R) :=
      isFiniteMeasure_restrict.2 (by rw [hRvol]; exact ENNReal.ofReal_ne_top)
    have huR := huloc a b hab
    set m := (∫ y in R, u y) / D with hm
    have hint_pos : 0 < ∫ y in R, u y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_ae (hupos.mono fun x hx => hx.le)) huR]
      rw [inter_comm, measure_inter_conull, hRvol]
      · exact ENNReal.ofReal_pos.2 hD0
      · refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hupos)
        simp only [mem_compl_iff, Function.mem_support, not_not] at hx
        simp [hx]
    have hm0 : 0 < m := div_pos hint_pos hD0
    have hlow : ∀ᵐ x ∂volume.restrict R, m / (2 * B) ≤ u x := by
      refine (ae_restrict_iff' hRm).2 ((hA1 a b hab).mono fun x hx hxR => ?_)
      rw [div_le_iff₀ h2B]; have := hx hxR; linarith
    have hupR : ∀ᵐ x ∂volume.restrict R, 0 < u x := ae_restrict_of_ae hupos
    have hwle : ∀ᵐ x ∂volume.restrict R, ‖(u x) ^ (p - 2)‖ ≤ (m / (2 * B)) ^ (p - 2) := by
      filter_upwards [hlow, hupR] with x h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h2.le _)]
      exact Real.rpow_le_rpow_of_nonpos (div_pos hm0 h2B) h1 (by linarith)
    have hwm : AEStronglyMeasurable (fun x ↦ (u x) ^ (p - 2)) (volume.restrict R) :=
      (huae.aemeasurable.pow_const _).aestronglyMeasurable.restrict
    have hwint : IntegrableOn (fun x ↦ (u x) ^ (p - 2)) R :=
      Integrable.mono' (integrable_const _) hwm hwle
    set g : Plane → ℝ := fun x => m ^ θ * (θ * u x / m + (1 - θ)) with hg
    have hgeq : (fun x => g x) = fun x => m ^ θ * (θ / m) * u x + m ^ θ * (1 - θ) := by
      funext x; simp only [hg]; ring
    have hgint : IntegrableOn g R := by
      have : IntegrableOn (fun x => m ^ θ * (θ / m) * u x + m ^ θ * (1 - θ)) R :=
        (huR.const_mul _).add (integrable_const _)
      rwa [← hgeq] at this
    have hvle : ∀ᵐ x ∂volume.restrict R, ‖((u x) ^ (p - 2))⁻¹‖ ≤ g x := by
      filter_upwards [hupR] with x hx
      rw [hinv x hx, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
        (div_nonneg hx.le hm0.le) zero_le_one (by ring : θ + (1 - θ) = 1)
      rw [Real.one_rpow, mul_one, mul_one] at hamgm
      have hmθ : 0 < m ^ θ := Real.rpow_pos_of_pos hm0 θ
      calc u x ^ θ = m ^ θ * (u x / m) ^ θ := by
            rw [Real.div_rpow hx.le hm0.le]; field_simp
        _ ≤ m ^ θ * (θ * (u x / m) + (1 - θ)) := by gcongr
        _ = g x := by simp only [hg]; ring
    have hvm : AEStronglyMeasurable (fun x ↦ ((u x) ^ (p - 2))⁻¹) (volume.restrict R) :=
      ((huae.aemeasurable.pow_const _).inv).aestronglyMeasurable.restrict
    have hvint : IntegrableOn (fun x ↦ ((u x) ^ (p - 2))⁻¹) R := Integrable.mono' hgint hvm hvle
    refine ⟨hwint, hvint, ?_⟩
    have hI1 : ∫ x in R, (u x) ^ (p - 2) ≤ D * (m / (2 * B)) ^ (p - 2) := by
      calc ∫ x in R, (u x) ^ (p - 2) ≤ ∫ x in R, (m / (2 * B)) ^ (p - 2) :=
            integral_mono_ae hwint (integrable_const _)
              (hwle.mono fun x hx => (le_abs_self _).trans (by rwa [← Real.norm_eq_abs]))
        _ = D * (m / (2 * B)) ^ (p - 2) := by rw [setIntegral_const, hRreal, smul_eq_mul]
    have hI2 : ∫ x in R, ((u x) ^ (p - 2))⁻¹ ≤ D * m ^ θ := by
      calc ∫ x in R, ((u x) ^ (p - 2))⁻¹ ≤ ∫ x in R, g x :=
            integral_mono_ae hvint hgint
              (hvle.mono fun x hx => (le_abs_self _).trans (by rwa [← Real.norm_eq_abs]))
        _ = m ^ θ * (θ / m) * (∫ x in R, u x) + m ^ θ * (1 - θ) * D := by
            rw [hgeq, integral_add (huR.const_mul _) (integrable_const _), integral_const_mul,
              setIntegral_const, hRreal, smul_eq_mul]
            ring
        _ = D * m ^ θ := by
            have : ∫ x in R, u x = m * D := by rw [hm]; field_simp
            rw [this]; field_simp; ring
    have hnn2 : 0 ≤ ∫ x in R, ((u x) ^ (p - 2))⁻¹ :=
      integral_nonneg_of_ae (hupR.mono fun x hx => by
        simp only [Pi.zero_apply]; exact inv_nonneg.2 (Real.rpow_nonneg hx.le _))
    have hmθ : 0 < m ^ θ := Real.rpow_pos_of_pos hm0 θ
    have h2Bθ : 0 < (2 * B) ^ θ := Real.rpow_pos_of_pos h2B θ
    calc (∫ x in R, (u x) ^ (p - 2)) / D * ((∫ x in R, ((u x) ^ (p - 2))⁻¹) / D)
        ≤ (D * (m / (2 * B)) ^ (p - 2)) / D * ((D * m ^ θ) / D) := by
          apply mul_le_mul
          · gcongr
          · gcongr
          · exact div_nonneg hnn2 hD0.le
          · exact div_nonneg (mul_nonneg hD0.le (Real.rpow_nonneg (div_pos hm0 h2B).le _)) hD0.le
      _ = (2 * B) ^ θ := by
          rw [mul_div_cancel_left₀ _ hD0.ne', mul_div_cancel_left₀ _ hD0.ne',
            Real.div_rpow hm0.le h2B.le, show p - 2 = -θ by rw [hθ]; ring,
            Real.rpow_neg hm0.le, Real.rpow_neg h2B.le]
          field_simp
  refine ⟨hupos.mono fun x hx => Real.rpow_pos_of_pos hx _,
    r04_locint _ fun a b hab => (hbox a b hab).1,
    r04_locint _ fun a b hab => (hbox a b hab).2.1, fun a b hab => (hbox a b hab).2.2⟩

/-- The strong Rubio majorant. The series and the weight conclusion use the actual strong maximal operator. -/
theorem r04_strong_rubio_majorant (p : ℝ) (hp : 1 < p) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ h : Plane → ℝ, MemLp h (ENNReal.ofReal p) volume → (∀ᵐ x ∂volume, 0 ≤ h x) →
    let u := fun x ↦ ∑' n : ℕ, (2*B)^(-(n:ℤ))*((realStrong^[n]) h) x
    MemLp u (ENNReal.ofReal p) volume ∧ (∀ᵐ x ∂volume, h x ≤ u x) ∧
    eLpNorm u (ENNReal.ofReal p) volume ≤ 2*eLpNorm h (ENNReal.ofReal p) volume ∧
    (∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (2*B*u x)) ∧
    (p < 2 → (∀ᵐ x ∂volume, 0 < h x) → StrongA2 (fun x ↦ (u x)^(p-2)) ((2*B)^(2-p))) := by
  obtain ⟨-, -, -, hMm, hMp⟩ := Maximal.uncentered_and_strong_maximal_bounds
  obtain ⟨C, hC, hCp⟩ := hMp p hp
  have hp0 : 0 < p := by linarith
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  set B := max C 1 with hBd
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  have hCB : C ≤ B := le_max_left _ _
  intro h hh hh0 u
  -- the operator bound for `realStrong`
  have hRS : ∀ f : Plane → ℝ, Measurable f →
      eLpNorm (realStrong f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume := by
    intro f hf
    have h1 := r04_eLp_toReal (strongMaximal f) (hMm f hf) p hp0
    have h2 := hCp f hf
    calc eLpNorm (realStrong f) (ENNReal.ofReal p) volume ≤ _ := h1
      _ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := h2
      _ ≤ _ := by gcongr
  -- a measurable nonnegative representative of `h`
  have hhae : AEStronglyMeasurable h volume := hh.aestronglyMeasurable
  set h0 := hhae.mk h with hh0d
  have h0m : Measurable h0 := hhae.stronglyMeasurable_mk.measurable
  set h' : Plane → ℝ := fun x => max (h0 x) 0 with hh'd
  have h'm : Measurable h' := h0m.max measurable_const
  have hh' : h =ᵐ[volume] h' := by
    filter_upwards [hhae.ae_eq_mk, hh0] with x h1 h2
    simp only [hh'd, hh0d]; rw [← h1, max_eq_left h2]
  have h'nn : ∀ x, 0 ≤ h' x := fun x => le_max_right _ _
  set Nh := eLpNorm h (ENNReal.ofReal p) volume with hNh
  have hNh' : eLpNorm h' (ENNReal.ofReal p) volume = Nh := (eLpNorm_congr_ae hh').symm
  have hNhfin : Nh < ⊤ := hh
  -- the iterates
  set g' : ℕ → Plane → ℝ := fun n => realStrong^[n] h' with hg'
  have hgsucc : ∀ n, g' (n + 1) = realStrong (g' n) := fun n => by
    simp only [hg']; exact Function.iterate_succ_apply' _ _ _
  have hgm : ∀ n, Measurable (g' n) := by
    intro n; induction n with
    | zero => exact h'm
    | succ n ih => rw [hgsucc]; exact (hMm _ ih).ennreal_toReal
  have hgnn : ∀ n x, 0 ≤ g' n x := by
    intro n x; cases n with
    | zero => exact h'nn x
    | succ n => rw [hgsucc]; exact ENNReal.toReal_nonneg
  have hRSc : realStrong h = realStrong h' := by
    funext x; simp only [realStrong]; rw [r04_M_congr h h' hh']
  have hgeq : ∀ n, realStrong^[n + 1] h = g' (n + 1) := by
    intro n; simp only [hg', Function.iterate_succ_apply, hRSc]
  have hgN : ∀ n, eLpNorm (g' n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal B ^ n * Nh := by
    intro n; induction n with
    | zero => simp only [hg', Function.iterate_zero, id_eq, pow_zero, one_mul]; exact hNh'.le
    | succ n ih =>
      rw [hgsucc, pow_succ']
      calc eLpNorm (realStrong (g' n)) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal B * eLpNorm (g' n) (ENNReal.ofReal p) volume := hRS _ (hgm n)
        _ ≤ ENNReal.ofReal B * (ENNReal.ofReal B ^ n * Nh) := by gcongr
        _ = _ := by ring
  -- the terms of the series
  set c : ℕ → ℝ := fun n => (2 * B) ^ (-(n : ℤ)) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by simp only [hc]; positivity
  set e : ℕ → Plane → ℝ≥0∞ := fun n x => ENNReal.ofReal (c n * g' n x) with he
  have hem : ∀ n, Measurable (e n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul (hgm n))
  have hen : ∀ n, (∫⁻ x, e n x ^ p) ^ (1 / p) ≤ 2⁻¹ ^ n * Nh := by
    intro n
    rw [r04_norm_eq (fun x => c n * g' n x) (measurable_const.mul (hgm n)).aestronglyMeasurable
      (fun x => mul_nonneg (hc0 n) (hgnn n x)) p hp0]
    have : (fun x => c n * g' n x) = c n • g' n := rfl
    rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (hc0 n)]
    calc ENNReal.ofReal (c n) * eLpNorm (g' n) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal (c n) * (ENNReal.ofReal B ^ n * Nh) := by gcongr; exact hgN n
      _ = 2⁻¹ ^ n * Nh := by
        rw [← mul_assoc, ← ENNReal.ofReal_pow hB0.le, ← ENNReal.ofReal_mul (hc0 n)]
        congr 1
        have : c n * B ^ n = (2⁻¹ : ℝ) ^ n := by
          simp only [hc]
          rw [zpow_neg, zpow_natCast, mul_pow, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hB0.ne'), mul_one, ← inv_pow]
        rw [this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
  set S : Plane → ℝ≥0∞ := fun x => ∑' n, e n x with hS
  have hSm : Measurable S := Measurable.tsum hem
  have hSnorm : (∫⁻ x, S x ^ p) ^ (1 / p) ≤ 2 * Nh := by
    refine (r04_mink e hem p hp.le).trans ((ENNReal.tsum_le_tsum hen).trans_eq ?_)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hlt : ∀ F : Plane → ℝ≥0∞, Measurable F → (∫⁻ x, F x ^ p) ^ (1 / p) < ⊤ →
      ∀ᵐ x ∂volume, F x < ⊤ := by
    intro F hF hfin
    have h1 : ∫⁻ x, F x ^ p ≠ ⊤ :=
      ((ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0:ℝ) < 1 / p)).1 hfin).ne
    filter_upwards [ae_lt_top (hF.pow_const p) h1] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hx
  have hSfin : ∀ᵐ x ∂volume, S x < ⊤ :=
    hlt S hSm (lt_of_le_of_lt hSnorm (ENNReal.mul_lt_top (by norm_num) hNhfin))
  have hMfin : ∀ n, ∀ᵐ x ∂volume, strongMaximal (g' n) x < ⊤ := by
    intro n
    refine hlt _ (hMm _ (hgm n)) (lt_of_le_of_lt (hCp _ (hgm n)) ?_)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (hgN n)
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hNhfin))
  -- `u` agrees with the real version of `S`
  have hux1 : ∀ x, h x = h' x → u x = ∑' n, c n * g' n x := by
    intro x hx
    show (∑' n : ℕ, (2*B)^(-(n:ℤ))*((realStrong^[n]) h) x) = _
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [hc, hg', hx]
    | succ n => rw [hgeq n]
  have hux : ∀ x, h x = h' x → u x = (S x).toReal := by
    intro x hx
    rw [hux1 x hx]
    show _ = (∑' n, e n x).toReal
    rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun n => (ENNReal.toReal_ofReal (mul_nonneg (hc0 n) (hgnn n x))).symm
  set u' : Plane → ℝ := fun x => (S x).toReal with hu'
  have hu'm : Measurable u' := hSm.ennreal_toReal
  have huu' : u =ᵐ[volume] u' := hh'.mono fun x hx => hux x hx
  have hu'norm : eLpNorm u' (ENNReal.ofReal p) volume ≤ 2 * Nh :=
    (r04_eLp_toReal S hSm p hp0).trans hSnorm
  have hunorm : eLpNorm u (ENNReal.ofReal p) volume ≤ 2 * Nh := by
    rw [eLpNorm_congr_ae huu']; exact hu'norm
  have hmem : MemLp u (ENNReal.ofReal p) volume :=
    lt_of_le_of_lt hunorm (ENNReal.mul_lt_top (by norm_num) hNhfin)
  have hgood : ∀ᵐ x ∂volume, h x = h' x ∧ S x < ⊤ ∧ ∀ n, strongMaximal (g' n) x < ⊤ := by
    filter_upwards [hh', hSfin, ae_all_iff.2 hMfin] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  have hule : ∀ᵐ x ∂volume, h x ≤ u x := by
    filter_upwards [hgood] with x hx
    obtain ⟨h1, h2, -⟩ := hx
    rw [hux x h1, h1]
    have hle : e 0 x ≤ S x := ENNReal.le_tsum (f := fun n => e n x) 0
    have he0 : e 0 x = ENNReal.ofReal (h' x) := by simp [he, hc, hg']
    rw [he0, ← ENNReal.ofReal_toReal h2.ne] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle
  have hMu : ∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (2 * B * u x) := by
    filter_upwards [hgood] with x hx
    obtain ⟨h1, h2, h3⟩ := hx
    rw [r04_M_congr u u' huu']
    have hstep : strongMaximal u' x ≤ ∑' n, ENNReal.ofReal (c n) * strongMaximal (g' n) x := by
      refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
      set D := ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) with hD
      calc (∫⁻ y in {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)}, ENNReal.ofReal |u' y|) / D
          ≤ (∫⁻ y in box a b, ∑' n, e n y) / D := by
            refine ENNReal.div_le_div_right (lintegral_mono fun y => ?_) D
            simp only [hu']
            rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
        _ = ∑' n, ENNReal.ofReal (c n) * ((∫⁻ y in box a b, ENNReal.ofReal |g' n y|) / D) := by
            rw [lintegral_tsum (fun n => (hem n).aemeasurable), div_eq_mul_inv,
              ← ENNReal.tsum_mul_right]
            refine tsum_congr fun n => ?_
            have : ∀ y, e n y = ENNReal.ofReal (c n) * ENNReal.ofReal |g' n y| := fun y => by
              simp only [he]; rw [abs_of_nonneg (hgnn n y), ENNReal.ofReal_mul (hc0 n)]
            simp_rw [this]
            have hmn : Measurable fun y => ENNReal.ofReal |g' n y| :=
              ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hgm n))
            rw [lintegral_const_mul _ hmn, div_eq_mul_inv, mul_assoc]
        _ ≤ ∑' n, ENNReal.ofReal (c n) * strongMaximal (g' n) x :=
            ENNReal.tsum_le_tsum fun n => by gcongr; exact r04_avg_le (g' n) a b hab x hx
    have hMg : ∀ n, strongMaximal (g' n) x = ENNReal.ofReal (g' (n + 1) x) := fun n => by
      rw [hgsucc]; simp only [realStrong]; rw [ENNReal.ofReal_toReal (h3 n).ne]
    have hsum : ∑' n, ENNReal.ofReal (c n) * strongMaximal (g' n) x =
        ENNReal.ofReal (2 * B) * ∑' n, e (n + 1) x := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [hMg n, ← ENNReal.ofReal_mul (hc0 n)]
      simp only [he]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [hc]
      rw [r04_c_succ B hB0 n]; ring
    have hshift : ∑' n, e (n + 1) x ≤ S x :=
      ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun n => e n x)
    calc strongMaximal u' x ≤ _ := hstep
      _ = _ := hsum
      _ ≤ ENNReal.ofReal (2 * B) * S x := by gcongr
      _ = ENNReal.ofReal (2 * B * u x) := by
        rw [hux x h1, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * B), ENNReal.ofReal_toReal h2.ne]
  refine ⟨hmem, hule, hunorm, hMu, fun hp2 hpos => ?_⟩
  have hu0 : ∀ᵐ x ∂volume, 0 ≤ u x := by
    filter_upwards [hule, hh0] with x h1 h2 using h2.trans h1
  have huloc : ∀ a b : Plane, (∀ i, a i < b i) → IntegrableOn u (box a b) := by
    intro a b hab
    have : IsFiniteMeasure (volume.restrict (box a b)) :=
      isFiniteMeasure_restrict.2 (by rw [r04_box_volume a b hab]; exact ENNReal.ofReal_ne_top)
    exact (hmem.restrict (box a b)).integrable (ENNReal.one_le_ofReal.2 hp.le)
  refine r04_A2 u p B hp hp2 hB0 ?_ hmem.aestronglyMeasurable huloc ?_
  · filter_upwards [hule, hpos] with x h1 h2 using lt_of_lt_of_le h2 h1
  · intro a b hab
    filter_upwards [hMu, hu0] with x h1 h2 hxR
    have hD0 : 0 < (b 0 - a 0) * (b 1 - a 1) := mul_pos (sub_pos.2 (hab 0)) (sub_pos.2 (hab 1))
    have key : ENNReal.ofReal ((∫ y in box a b, u y) / ((b 0 - a 0) * (b 1 - a 1))) ≤
        ENNReal.ofReal (2 * B * u x) := by
      rw [ENNReal.ofReal_div_of_pos hD0,
        ofReal_integral_eq_lintegral_ofReal (huloc a b hab) (ae_restrict_of_ae hu0)]
      refine le_trans ?_ (le_trans (r04_avg_le u a b hab x hxR) h1)
      exact ENNReal.div_le_div_right (lintegral_mono fun y =>
        ENNReal.ofReal_le_ofReal (le_abs_self _)) _
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

def horizontalCarleson (f : Plane → ℂ) (x : Plane) : ℝ :=
  (⨆ τ : ℝ, ENNReal.ofReal ‖horizontalMultiplier (hilbertSymbol τ) f x‖).toReal
def exceptionalEnvelope {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (x : Plane) : ℝ :=
  Real.sqrt (∑ i, (realStrong (horizontalCarleson (f i)) x+realStrong (fun y ↦ ‖f i y‖) x)^2)
def exceptionalSet (H : Plane → ℝ) (lam : ℝ) : Set Plane :=
  {x | ENNReal.ofReal (lam/25) < strongMaximal H x}

@[simp] lemma v07_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

@[simp] lemma v07_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

def v07P : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma v07_P_mp : MeasurePreserving v07P :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

lemma v07_P_apply (u v : ℝ) : v07P (u, v) = point u v := rfl

lemma v07_point_meas_left (u : ℝ) : Measurable (point u) :=
  show Measurable fun v => v07P (u, v) from v07P.measurable.comp measurable_prodMk_left

lemma v07_point_cont_left (u : ℝ) : Continuous (point u) := by
  unfold point; fun_prop

lemma v07_point_cont_right (v : ℝ) : Continuous fun u => point u v := by
  unfold point; fun_prop

lemma v07_rect_int (F : Plane → ℝ≥0∞) (hF : Measurable F) (a b : Plane) :
    ∫⁻ y in box a b, F y =
      ∫⁻ u in Icc (a 0) (b 0), ∫⁻ v in Icc (a 1) (b 1), F (point u v) := by
  have hset : v07P ⁻¹' box a b = Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1) := by
    ext ⟨u, v⟩
    simp only [box, Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_two, v07_P_apply,
      v07_point0, v07_point1, Set.mem_prod]
  rw [← v07_P_mp.setLIntegral_comp_preimage_emb v07P.measurableEmbedding, hset,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod _ (hF.comp v07P.measurable).aemeasurable

lemma v07_box_meas (a b : Plane) : MeasurableSet (box a b) := by
  have : box a b = ⋂ i, (fun x : Plane ↦ x i) ⁻¹' Icc (a i) (b i) := by
    ext x; simp only [box, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (by fun_prop)

lemma v07_box_volume (a b : Plane) (hab : ∀ i, a i < b i) :
    volume (box a b) = ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
  have hset : box a b = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (a i) (b i)) := by
    ext y; simp only [box, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 (hab 0).le)]

lemma v07_avg_le (f : Plane → ℝ) (a b : Plane) (hab : ∀ i, a i < b i) (x : Plane)
    (hx : x ∈ box a b) :
    (∫⁻ y in box a b, ENNReal.ofReal |f y|) / ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) ≤
      strongMaximal f x :=
  le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))

/-! ### Openness and measurability of the strong maximal function -/

lemma v07_perturb (φ : ℝ → ℝ) (hφ : Continuous φ) (s0 : ℝ) (I τ : ℝ≥0∞)
    (h : τ < I / ENNReal.ofReal (φ s0)) :
    ∃ δ > 0, ∀ s : ℝ, dist s s0 < δ → τ < I / ENNReal.ofReal (φ s) := by
  rcases eq_or_ne I ⊤ with hI | hI
  · refine ⟨1, one_pos, fun s _ => ?_⟩
    rw [hI, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h ⊢
    exact h
  have hτ : τ ≠ ⊤ := ne_top_of_lt h
  have h1 : τ * ENNReal.ofReal (φ s0) < I :=
    (ENNReal.lt_div_iff_mul_lt (Or.inr hτ) (Or.inl ENNReal.ofReal_ne_top)).mp h
  have hc : Continuous fun s => τ * ENNReal.ofReal (φ s) :=
    (ENNReal.continuous_const_mul hτ).comp (ENNReal.continuous_ofReal.comp hφ)
  have hev : ∀ᶠ s in 𝓝 s0, τ * ENNReal.ofReal (φ s) < I :=
    (hc.tendsto s0).eventually (gt_mem_nhds h1)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun s hs =>
    (ENNReal.lt_div_iff_mul_lt (Or.inr hτ) (Or.inl ENNReal.ofReal_ne_top)).mpr (hδ' hs)⟩

lemma v07_strong_open (f : Plane → ℝ) (τ : ℝ≥0∞) : IsOpen {x | τ < strongMaximal f x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  simp only [Set.mem_ofPred_eq, strongMaximal, lt_iSup_iff] at hx
  obtain ⟨a, b, hab, hxab, hlt⟩ := hx
  obtain ⟨δ, hδ, hδ'⟩ := v07_perturb (fun s => (b 0 - a 0 + 2 * s) * (b 1 - a 1 + 2 * s))
    (by fun_prop) 0 _ τ (by simpa using hlt)
  have hs : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have h1 := hδ' _ hs
  refine ⟨δ / 2, by positivity, fun x' hx' => ?_⟩
  have hb : dist x' x < δ / 2 := hx'
  have hc : ∀ i, |x' i - x i| < δ / 2 := by
    intro i
    have hd : dist (x' i) (x i) ≤ dist x' x := PiLp.dist_apply_le x' x i
    rw [Real.dist_eq] at hd
    linarith
  set a' := point (a 0 - δ / 2) (a 1 - δ / 2) with ha'
  set b' := point (b 0 + δ / 2) (b 1 + δ / 2) with hb'
  have hab' : ∀ i, a' i < b' i := by
    rw [Fin.forall_fin_two]
    simp only [ha', hb', v07_point0, v07_point1]
    constructor <;> linarith [hab 0, hab 1]
  have hx'ab : ∀ i, x' i ∈ Icc (a' i) (b' i) := by
    rw [Fin.forall_fin_two]
    simp only [ha', hb', v07_point0, v07_point1, Set.mem_Icc]
    have h0 := abs_lt.mp (hc 0)
    have h1 := abs_lt.mp (hc 1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [(hxab 0).1, (hxab 0).2, (hxab 1).1, (hxab 1).2]
  simp only [Set.mem_ofPred_eq]
  refine lt_of_lt_of_le h1 (le_trans ?_ (le_iSup_of_le a' (le_iSup_of_le b'
    (le_iSup_of_le hab' (le_iSup_of_le hx'ab le_rfl)))))
  have hden : (b' 0 - a' 0) * (b' 1 - a' 1) =
      (b 0 - a 0 + 2 * (δ / 2)) * (b 1 - a 1 + 2 * (δ / 2)) := by
    simp only [ha', hb', v07_point0, v07_point1]; ring
  simp only
  rw [hden]
  refine ENNReal.div_le_div_right (lintegral_mono_set ?_) _
  intro y hy
  have hy' : (a 0 ≤ y 0 ∧ y 0 ≤ b 0) ∧ a 1 ≤ y 1 ∧ y 1 ≤ b 1 := hy
  show ∀ i, y i ∈ Icc (a' i) (b' i)
  rw [Fin.forall_fin_two]
  simp only [ha', hb', v07_point0, v07_point1, Set.mem_Icc]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma v07_strong_meas (f : Plane → ℝ) : Measurable (strongMaximal f) :=
  measurable_of_Ioi fun τ => (v07_strong_open f τ).measurableSet

lemma v07_strong_le_const (h : Plane → ℝ) (K : ℝ) (hK : ∀ y, |h y| ≤ K) (x : Plane) :
    strongMaximal h x ≤ ENNReal.ofReal K := by
  unfold strongMaximal
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun _ => ?_
  apply ENNReal.div_le_of_le_mul
  calc ∫⁻ y in {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)}, ENNReal.ofReal |h y|
      ≤ ∫⁻ _ in box a b, ENNReal.ofReal K :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hK y)
    _ = _ := by rw [setLIntegral_const, v07_box_volume a b hab]

lemma v07_realStrong_meas (h : Plane → ℝ) : Measurable (realStrong h) :=
  (v07_strong_meas h).ennreal_toReal

lemma v07_realStrong_nonneg (h : Plane → ℝ) (x : Plane) : 0 ≤ realStrong h x :=
  ENNReal.toReal_nonneg

lemma v07_realStrong_lsc (h : Plane → ℝ) (K : ℝ) (hK : ∀ y, |h y| ≤ K) :
    LowerSemicontinuous (realStrong h) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · have : realStrong h ⁻¹' Ioi t = univ := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact lt_of_lt_of_le ht (v07_realStrong_nonneg h x)
    rw [this]; exact isOpen_univ
  · have : realStrong h ⁻¹' Ioi t = {x | ENNReal.ofReal t < strongMaximal h x} := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, realStrong]
      rw [ENNReal.ofReal_lt_iff_lt_toReal ht
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v07_strong_le_const h K hK x))]
    rw [this]; exact v07_strong_open h _

lemma v07_dist_lt (z y : Plane) (ε : ℝ) (hε : 0 < ε) (hy : ∀ i, |y i - z i| ≤ ε / 2) :
    dist y z < ε := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
  have h0 : dist (y 0) (z 0) ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hy 0) 2
  have h1 : dist (y 1) (z 1) ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hy 1) 2
  nlinarith

/-- For a nonnegative lower semicontinuous function, `M_S h ≥ h` everywhere. -/
lemma v07_le_strong (h : Plane → ℝ) (hh : LowerSemicontinuous h) (z : Plane) :
    ENNReal.ofReal (h z) ≤ strongMaximal h z := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hct : c ≠ ⊤ := ne_top_of_lt hc
  have hc' : c.toReal < h z := by
    rw [← ENNReal.ofReal_toReal hct] at hc
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hc
  have hopen : IsOpen (h ⁻¹' Ioi c.toReal) := hh.isOpen_preimage _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hc'
  set a := point (z 0 - ε / 2) (z 1 - ε / 2) with ha
  set b := point (z 0 + ε / 2) (z 1 + ε / 2) with hb
  have hab : ∀ i, a i < b i := by
    rw [Fin.forall_fin_two]; simp only [ha, hb, v07_point0, v07_point1]
    constructor <;> linarith
  have hzab : z ∈ box a b := by
    show ∀ i, z i ∈ Icc (a i) (b i)
    rw [Fin.forall_fin_two]; simp only [ha, hb, v07_point0, v07_point1, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine le_trans ?_ (v07_avg_le h a b hab z hzab)
  have hden : (b 0 - a 0) * (b 1 - a 1) = ε * ε := by
    simp only [ha, hb, v07_point0, v07_point1]; ring
  rw [hden, ENNReal.le_div_iff_mul_le (Or.inl (by simp; positivity)) (Or.inl ENNReal.ofReal_ne_top)]
  calc c * ENNReal.ofReal (ε * ε) = ∫⁻ _ in box a b, c := by
        rw [setLIntegral_const, v07_box_volume a b hab, hden]
    _ ≤ ∫⁻ y in box a b, ENNReal.ofReal |h y| := by
        refine setLIntegral_mono' (v07_box_meas a b) fun y hy => ?_
        have hy' : ∀ i, |y i - z i| ≤ ε / 2 := by
          have hy2 : ∀ i, y i ∈ Icc (a i) (b i) := hy
          rw [Fin.forall_fin_two]
          have h0 := hy2 0; have h1 := hy2 1
          simp only [ha, hb, v07_point0, v07_point1, mem_Icc] at h0 h1
          constructor <;> rw [abs_le] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
        have hyb : y ∈ Metric.ball z ε := v07_dist_lt z y ε hε hy'
        have := hball hyb
        simp only [mem_preimage, mem_Ioi] at this
        rw [← ENNReal.ofReal_toReal hct]
        exact ENNReal.ofReal_le_ofReal (le_trans this.le (le_abs_self _))

/-- Slices of a nonnegative lower semicontinuous function: the one-dimensional maximal
function in the second variable is dominated by the strong maximal function. -/
lemma v07_slice_le_strong (h : Plane → ℝ) (hh : LowerSemicontinuous h) (h0 : ∀ y, 0 ≤ h y)
    (x y : ℝ) :
    maximal1 (fun t ↦ (h (point x t) : ℂ)) y ≤ strongMaximal h (point x y) := by
  have hm : Measurable h := hh.measurable
  unfold maximal1
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hy => ?_
  set Φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ t in Icc a b, ENNReal.ofReal (h (point s t)) with hΦ
  have hnorm : ∀ s t, ENNReal.ofReal ‖(h (point s t) : ℂ)‖ = ENNReal.ofReal (h (point s t)) := by
    intro s t; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  simp only [hnorm]
  change Φ x / ENNReal.ofReal (b - a) ≤ _
  have hL0 : ENNReal.ofReal (b - a) ≠ 0 := by simp; linarith
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hc1 : c * ENNReal.ofReal (b - a) < Φ x :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hL0) (Or.inl ENNReal.ofReal_ne_top)).mp hc
  -- lower semicontinuity of `Φ` at `x` (Fatou)
  have hlsc : LowerSemicontinuousAt Φ x := by
    rw [lowerSemicontinuousAt_iff_le_liminf]
    have hpt : ∀ t, ENNReal.ofReal (h (point x t)) ≤
        liminf (fun s => ENNReal.ofReal (h (point s t))) (𝓝 x) := by
      intro t
      have h1 : LowerSemicontinuousAt (h ∘ fun s => point s t) x :=
        LowerSemicontinuousAt.comp (g := fun s => point s t) (hh (point x t))
          (v07_point_cont_right t).continuousAt
      have h2 : LowerSemicontinuousAt (fun s => ENNReal.ofReal (h (point s t))) x :=
        ENNReal.continuous_ofReal.continuousAt.comp_lowerSemicontinuousAt h1
          (fun _ _ hle => ENNReal.ofReal_le_ofReal hle)
      exact lowerSemicontinuousAt_iff_le_liminf.mp h2
    calc Φ x ≤ ∫⁻ t in Icc a b, liminf (fun s => ENNReal.ofReal (h (point s t))) (𝓝 x) :=
          lintegral_mono fun t => hpt t
      _ ≤ liminf Φ (𝓝 x) :=
          lintegral_liminf_le' fun s =>
            (ENNReal.measurable_ofReal.comp (hm.comp (v07_point_meas_left s))).aemeasurable
  have hev : ∀ᶠ s in 𝓝 x, c * ENNReal.ofReal (b - a) < Φ s := hlsc _ hc1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  set A := point (x - δ / 2) a with hA
  set B := point (x + δ / 2) b with hB
  have hAB : ∀ i, A i < B i := by
    rw [Fin.forall_fin_two]; simp only [hA, hB, v07_point0, v07_point1]
    constructor <;> linarith
  have hxAB : point x y ∈ box A B := by
    show ∀ i, (point x y) i ∈ Icc (A i) (B i)
    rw [Fin.forall_fin_two]; simp only [hA, hB, v07_point0, v07_point1, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  refine le_trans ?_ (v07_avg_le h A B hAB _ hxAB)
  have hden : (B 0 - A 0) * (B 1 - A 1) = δ * (b - a) := by
    simp only [hA, hB, v07_point0, v07_point1]; ring
  rw [hden, ENNReal.le_div_iff_mul_le (Or.inl (by simp; exact mul_pos hδ (by linarith)))
    (Or.inl ENNReal.ofReal_ne_top)]
  have hF : Measurable fun z => ENNReal.ofReal |h z| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm)
  rw [v07_rect_int _ hF A B]
  simp only [hA, hB, v07_point0, v07_point1]
  have habs : ∀ u v, ENNReal.ofReal |h (point u v)| = ENNReal.ofReal (h (point u v)) := by
    intro u v; rw [abs_of_nonneg (h0 _)]
  simp only [habs]
  change c * ENNReal.ofReal (δ * (b - a)) ≤ ∫⁻ u in Icc (x - δ / 2) (x + δ / 2), Φ u
  calc c * ENNReal.ofReal (δ * (b - a))
      = ∫⁻ _ in Icc (x - δ / 2) (x + δ / 2), c * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hδ.le]
        ring_nf
    _ ≤ ∫⁻ u in Icc (x - δ / 2) (x + δ / 2), Φ u := by
        refine setLIntegral_mono' measurableSet_Icc fun u hu => (hδ' ?_).le
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]

/-! ### Isolated inputs -/

/-- The strong maximal function is bounded on `L^p`, `1 < p` (a restatement of
`m02_strong_int`). -/
lemma v07_strong_int (p : ℝ) (hp : 1 < p) : ∃ C > 0, ∀ f : Plane → ℝ, Measurable f →
    ∫⁻ z, strongMaximal f z ^ p ≤ ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p := by
  exact ⟨_, mul_pos (Maximal.m02_K1_pos p hp) (Maximal.m02_K1_pos p hp), fun f hf => Maximal.m02_strong_int f hf p hp⟩

/-! ### Regularity of the horizontal Carleson operator of a Schwartz function -/

lemma v07_fourier1_eq (g : ℝ → ℂ) (ξ : ℝ) : fourier1 g ξ = 𝓕 g ξ := by
  rw [Real.fourier_real_eq, fourier1]
  congr 1; ext y
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, character, mul_comm, neg_mul]

lemma v07_realSign_meas : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma v07_hilbert_meas (τ : ℝ) : Measurable (hilbertSymbol τ) := by
  unfold hilbertSymbol
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    (v07_realSign_meas.comp (measurable_id.sub measurable_const)))

lemma v07_hilbert_norm (τ ξ : ℝ) : ‖hilbertSymbol τ ξ‖ ≤ 1 := by
  unfold hilbertSymbol realSign
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  split_ifs <;> norm_num

lemma v07_norm_point (y c : ℝ) : |y| ≤ ‖point y c‖ := by
  have := PiLp.norm_apply_le (point y c) 0
  rwa [v07_point0, Real.norm_eq_abs] at this

/-- Uniform decay of a Schwartz function along horizontal lines. -/
lemma v07_decay {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : SchwartzMap Plane V) :
    ∃ K, 0 ≤ K ∧ ∀ y c, ‖h (point y c)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 h + SchwartzMap.seminorm ℝ 2 0 h,
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _), fun y c => ?_⟩
  have h0 := SchwartzMap.norm_le_seminorm ℝ h (point y c)
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ h 2 (point y c)
  have hy : y ^ 2 ≤ ‖point y c‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (v07_norm_point y c) 2
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  nlinarith [norm_nonneg (h (point y c))]

def v07e0 : Plane := point 1 0

lemma v07_point_eq (y c : ℝ) : point y c = y • v07e0 + point 0 c := by
  ext i; fin_cases i <;> simp [point, v07e0]

lemma v07_hasDeriv_point (y c : ℝ) : HasDerivAt (fun y => point y c) v07e0 y := by
  have : (fun y => point y c) = fun y => y • v07e0 + point 0 c := funext fun y => v07_point_eq y c
  rw [this]
  simpa using ((hasDerivAt_id y).smul_const v07e0).add_const (point 0 c)

lemma v07_slice_hasDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : SchwartzMap Plane V) (c y : ℝ) :
    HasDerivAt (fun y => h (point y c)) (SchwartzMap.fderivCLM ℝ Plane V h (point y c) v07e0) y := by
  rw [SchwartzMap.fderivCLM_apply]
  exact (h.hasFDerivAt (point y c)).comp_hasDerivAt y (v07_hasDeriv_point y c)

lemma v07_integrable_of_decay {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) (K : ℝ)
    (hc : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ K * (1 + y ^ 2)⁻¹) : Integrable φ :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hc.aestronglyMeasurable (ae_of_all _ hb)

lemma v07_fourier1_le (φ : ℝ → ℂ) (K : ℝ) (hb : ∀ y, ‖φ y‖ ≤ K * (1 + y ^ 2)⁻¹) (ξ : ℝ) :
    ‖fourier1 φ ξ‖ ≤ K * Real.pi := by
  unfold fourier1
  calc ‖∫ y, φ y * character (-y * ξ)‖ ≤ ∫ y, K * (1 + y ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul K)
          (ae_of_all _ fun y => by rw [norm_mul, norm_character, mul_one]; exact hb y)
    _ = K * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- Uniform decay of the horizontal Fourier transforms of the slices of a Schwartz function. -/
lemma v07_slice_fourier_decay (f : SchwartzMap Plane ℂ) :
    ∃ M, 0 ≤ M ∧ ∀ c ξ, ‖fourier1 (fun y => f (point y c)) ξ‖ ≤ M * (1 + ξ ^ 2)⁻¹ := by
  set f₁ := SchwartzMap.fderivCLM ℝ Plane ℂ f with hf₁
  set f₂ := SchwartzMap.fderivCLM ℝ Plane (Plane →L[ℝ] ℂ) f₁ with hf₂
  obtain ⟨K0, hK0, hb0⟩ := v07_decay f
  obtain ⟨K1, hK1, hb1⟩ := v07_decay f₁
  obtain ⟨K2, hK2, hb2⟩ := v07_decay f₂
  set e := ‖v07e0‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  set M := K0 * Real.pi + K2 * e * e * Real.pi / (4 * Real.pi ^ 2) with hM
  refine ⟨M, by positivity, fun c ξ => ?_⟩
  set g : ℝ → ℂ := fun y => f (point y c) with hg
  set g' : ℝ → ℂ := fun y => f₁ (point y c) v07e0 with hg'
  set g'' : ℝ → ℂ := fun y => f₂ (point y c) v07e0 v07e0 with hg''
  have hd1 : ∀ y, HasDerivAt g (g' y) y := fun y => v07_slice_hasDeriv f c y
  have hd2 : ∀ y, HasDerivAt g' (g'' y) y := fun y =>
    (ContinuousLinearMap.apply ℝ ℂ v07e0).hasFDerivAt.comp_hasDerivAt y
      (v07_slice_hasDeriv f₁ c y)
  have hderiv1 : deriv g = g' := funext fun y => (hd1 y).deriv
  have hderiv2 : deriv g' = g'' := funext fun y => (hd2 y).deriv
  have hcg : Continuous g := f.continuous.comp (v07_point_cont_right c)
  have hcg' : Continuous g' :=
    (ContinuousLinearMap.apply ℝ ℂ v07e0).continuous.comp (f₁.continuous.comp (v07_point_cont_right c))
  have hcg'' : Continuous g'' :=
    (ContinuousLinearMap.apply ℝ ℂ v07e0).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℂ) v07e0).continuous.comp
        (f₂.continuous.comp (v07_point_cont_right c)))
  have hbg : ∀ y, ‖g y‖ ≤ K0 * (1 + y ^ 2)⁻¹ := fun y => hb0 y c
  have hbg' : ∀ y, ‖g' y‖ ≤ K1 * e * (1 + y ^ 2)⁻¹ := fun y => by
    calc ‖g' y‖ ≤ ‖f₁ (point y c)‖ * e := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K1 * (1 + y ^ 2)⁻¹ * e := mul_le_mul_of_nonneg_right (hb1 y c) he0
      _ = _ := by ring
  have hbg'' : ∀ y, ‖g'' y‖ ≤ K2 * e * e * (1 + y ^ 2)⁻¹ := fun y => by
    calc ‖g'' y‖ ≤ ‖f₂ (point y c) v07e0‖ * e := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖f₂ (point y c)‖ * e * e :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) he0
      _ ≤ K2 * (1 + y ^ 2)⁻¹ * e * e := by gcongr; exact hb2 y c
      _ = _ := by ring
  have hi : Integrable g := v07_integrable_of_decay g _ hcg hbg
  have hi' : Integrable g' := v07_integrable_of_decay g' _ hcg' hbg'
  have hi'' : Integrable g'' := v07_integrable_of_decay g'' _ hcg'' hbg''
  have hF1 : 𝓕 g' = fun x : ℝ => (2 * Real.pi * Complex.I * x) • 𝓕 g x := by
    rw [← hderiv1]
    exact Real.fourier_deriv hi (fun y => (hd1 y).differentiableAt) (by rw [hderiv1]; exact hi')
  have hF2 : 𝓕 g'' = fun x : ℝ => (2 * Real.pi * Complex.I * x) • 𝓕 g' x := by
    rw [← hderiv2]
    exact Real.fourier_deriv hi' (fun y => (hd2 y).differentiableAt) (by rw [hderiv2]; exact hi'')
  have hrel : ‖fourier1 g'' ξ‖ = (2 * Real.pi * |ξ|) ^ 2 * ‖fourier1 g ξ‖ := by
    rw [v07_fourier1_eq, v07_fourier1_eq, hF2]
    simp only [hF1, smul_eq_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat, abs_of_pos Real.pi_pos]
    ring
  have ha := v07_fourier1_le g K0 hbg ξ
  have hb := v07_fourier1_le g'' _ hbg'' ξ
  rw [hrel] at hb
  set N := ‖fourier1 g ξ‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (2 * Real.pi * |ξ|) ^ 2 = 4 * Real.pi ^ 2 * ξ ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [hsq] at hb
  have hxi : ξ ^ 2 * N ≤ K2 * e * e * Real.pi / (4 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  nlinarith

lemma v07_F_cont (f : SchwartzMap Plane ℂ) :
    Continuous fun p : ℝ × ℝ => fourier1 (fun y => f (point y p.1)) p.2 := by
  obtain ⟨K0, _, hb0⟩ := v07_decay f
  unfold fourier1
  refine continuous_of_dominated (bound := fun y => K0 * (1 + y ^ 2)⁻¹) (fun p => ?_)
    (fun p => ae_of_all _ fun y => ?_) (integrable_inv_one_add_sq.const_mul K0)
    (ae_of_all _ fun y => ?_)
  · exact ((f.continuous.comp (v07_point_cont_right _)).mul
      (continuous_character.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, norm_character, mul_one]; exact hb0 y p.1
  · exact (f.continuous.comp ((v07_point_cont_left y).comp continuous_fst)).mul
      (continuous_character.comp (by fun_prop))

lemma v07_T_eq (f : SchwartzMap Plane ℂ) (τ : ℝ) (x : Plane) :
    horizontalMultiplier (hilbertSymbol τ) f x =
      ∫ ξ, hilbertSymbol τ ξ * fourier1 (fun y => f (point y (x 1))) ξ * character (x 0 * ξ) :=
  rfl

/-- The horizontal Carleson operator of a Schwartz function is bounded and lower
semicontinuous. -/
lemma v07_hc_reg (f : SchwartzMap Plane ℂ) :
    (∃ K, ∀ x, horizontalCarleson f x ≤ K) ∧ LowerSemicontinuous (horizontalCarleson f) := by
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay f
  have hFc := v07_F_cont f
  have hTb : ∀ τ x, ‖horizontalMultiplier (hilbertSymbol τ) f x‖ ≤ M * Real.pi := by
    intro τ x
    rw [v07_T_eq]
    calc _ ≤ ∫ ξ, M * (1 + ξ ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul M)
            (ae_of_all _ fun ξ => by
              rw [norm_mul, norm_mul, norm_character, mul_one]
              calc _ ≤ 1 * ‖fourier1 (fun y => f (point y (x 1))) ξ‖ :=
                    mul_le_mul_of_nonneg_right (v07_hilbert_norm τ ξ) (norm_nonneg _)
                _ ≤ _ := by rw [one_mul]; exact hdec _ ξ)
      _ = M * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hTc : ∀ τ, Continuous fun x => horizontalMultiplier (hilbertSymbol τ) f x := by
    intro τ
    simp only [v07_T_eq]
    refine continuous_of_dominated (bound := fun ξ => M * (1 + ξ ^ 2)⁻¹) (fun x => ?_)
      (fun x => ae_of_all _ fun ξ => ?_) (integrable_inv_one_add_sq.const_mul M)
      (ae_of_all _ fun ξ => ?_)
    · exact (((v07_hilbert_meas τ).aestronglyMeasurable).mul
        (hFc.comp (by fun_prop : Continuous fun ξ : ℝ => ((x 1 : ℝ), ξ))).aestronglyMeasurable).mul
        (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_character, mul_one]
      calc _ ≤ 1 * ‖fourier1 (fun y => f (point y (x 1))) ξ‖ :=
            mul_le_mul_of_nonneg_right (v07_hilbert_norm τ ξ) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hdec _ ξ
    · exact (continuous_const.mul (hFc.comp
        ((by fun_prop : Continuous fun x : Plane => x 1).prodMk continuous_const))).mul
        (continuous_character.comp ((by fun_prop : Continuous fun x : Plane => x 0).mul continuous_const))
  set G : Plane → ℝ≥0∞ := fun x => ⨆ τ : ℝ, ENNReal.ofReal ‖horizontalMultiplier (hilbertSymbol τ) f x‖
    with hG
  have hGb : ∀ x, G x ≤ ENNReal.ofReal (M * Real.pi) := fun x =>
    iSup_le fun τ => ENNReal.ofReal_le_ofReal (hTb τ x)
  have hGl : LowerSemicontinuous G :=
    lowerSemicontinuous_iSup fun τ =>
      (ENNReal.continuous_ofReal.comp (continuous_norm.comp (hTc τ))).lowerSemicontinuous
  have hHC : horizontalCarleson f = fun x => (G x).toReal := rfl
  refine ⟨⟨M * Real.pi, fun x => ?_⟩, ?_⟩
  · rw [hHC]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hGb x)
  · rw [hHC, lowerSemicontinuous_iff_isOpen_preimage]
    intro t
    rcases lt_or_ge t 0 with ht | ht
    · have : (fun x => (G x).toReal) ⁻¹' Ioi t = univ := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
        exact lt_of_lt_of_le ht ENNReal.toReal_nonneg
      rw [this]; exact isOpen_univ
    · have : (fun x => (G x).toReal) ⁻¹' Ioi t = G ⁻¹' Ioi (ENNReal.ofReal t) := by
        ext x
        simp only [mem_preimage, mem_Ioi]
        rw [ENNReal.ofReal_lt_iff_lt_toReal ht
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGb x))]
      rw [this]; exact hGl.isOpen_preimage _

/-! ### The envelope -/

lemma v07_hc_nonneg (f : Plane → ℂ) (x : Plane) : 0 ≤ horizontalCarleson f x :=
  ENNReal.toReal_nonneg

lemma v07_hc_bound (f : SchwartzMap Plane ℂ) : ∃ K, ∀ y, |horizontalCarleson f y| ≤ K := by
  obtain ⟨K, hK⟩ := (v07_hc_reg f).1
  exact ⟨K, fun y => by rw [abs_of_nonneg (v07_hc_nonneg _ _)]; exact hK y⟩

lemma v07_schwartz_bound (f : SchwartzMap Plane ℂ) : ∃ K, ∀ y, |‖f y‖| ≤ K :=
  ⟨SchwartzMap.seminorm ℝ 0 0 f, fun y => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact SchwartzMap.norm_le_seminorm ℝ f y⟩

lemma v07_hc_le_rs (f : SchwartzMap Plane ℂ) (z : Plane) :
    horizontalCarleson f z ≤ realStrong (horizontalCarleson f) z := by
  obtain ⟨K, hK⟩ := v07_hc_bound f
  have h1 := v07_le_strong _ (v07_hc_reg f).2 z
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v07_strong_le_const _ K hK z))).mp h1

lemma v07_lsc_sq (u : Plane → ℝ) (hu : LowerSemicontinuous u) (h0 : ∀ x, 0 ≤ u x) :
    LowerSemicontinuous fun x => u x ^ 2 := by
  have : (fun x => u x ^ 2) = (fun t : ℝ => (max t 0) ^ 2) ∘ u :=
    funext fun x => by simp [max_eq_left (h0 x)]
  rw [this]
  exact Continuous.comp_lowerSemicontinuous (by fun_prop) hu
    (fun a b hab => pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2)

lemma v07_term_nonneg {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (x : Plane) :
    0 ≤ realStrong (horizontalCarleson (f i)) x + realStrong (fun y ↦ ‖f i y‖) x :=
  add_nonneg (v07_realStrong_nonneg _ _) (v07_realStrong_nonneg _ _)

lemma v07_env_lsc {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) :
    LowerSemicontinuous (exceptionalEnvelope f) := by
  have hterm : ∀ i, LowerSemicontinuous fun x =>
      realStrong (horizontalCarleson (f i)) x + realStrong (fun y ↦ ‖f i y‖) x := by
    intro i
    obtain ⟨K1, hK1⟩ := v07_hc_bound (f i)
    obtain ⟨K2, hK2⟩ := v07_schwartz_bound (f i)
    exact (v07_realStrong_lsc _ K1 hK1).add (v07_realStrong_lsc _ K2 hK2)
  have hsum : LowerSemicontinuous fun x => ∑ i, (realStrong (horizontalCarleson (f i)) x +
      realStrong (fun y ↦ ‖f i y‖) x) ^ 2 :=
    lowerSemicontinuous_sum fun i _ => v07_lsc_sq _ (hterm i) (v07_term_nonneg f i)
  exact Continuous.comp_lowerSemicontinuous Real.continuous_sqrt hsum
    (fun a b hab => Real.sqrt_le_sqrt hab)

lemma v07_env_nonneg {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (x : Plane) :
    0 ≤ exceptionalEnvelope f x := Real.sqrt_nonneg _

lemma v07_term_le_env {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (x : Plane) :
    realStrong (horizontalCarleson (f i)) x + realStrong (fun y ↦ ‖f i y‖) x ≤
      exceptionalEnvelope f x := by
  unfold exceptionalEnvelope
  rw [← Real.sqrt_sq (v07_term_nonneg f i x)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j =>
    (realStrong (horizontalCarleson (f j)) x + realStrong (fun y ↦ ‖f j y‖) x) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

lemma v07_rs_le_env {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (x : Plane) :
    realStrong (horizontalCarleson (f i)) x ≤ exceptionalEnvelope f x :=
  le_trans (le_add_of_nonneg_right (v07_realStrong_nonneg _ _)) (v07_term_le_env f i x)

lemma v07_sq_le_env {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (x : Plane) :
    Real.sqrt (∑ i, (horizontalCarleson (f i) x) ^ 2) ≤ exceptionalEnvelope f x := by
  unfold exceptionalEnvelope
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (v07_hc_nonneg _ _) ?_ 2
  exact le_trans (v07_hc_le_rs (f i) x) (le_add_of_nonneg_right (v07_realStrong_nonneg _ _))

/-! ### The measure bound -/

lemma v07_measure (p₀ A : ℝ) (hp₀ : 1 < p₀) (hA : 0 < A) : ∃ C₀ > 0,
    ∀ (H : Plane → ℝ), Measurable H → ∀ F G : Set Plane, finitePositive F → finitePositive G →
    eLpNorm H (ENNReal.ofReal p₀) volume ≤ ENNReal.ofReal A * (volume F) ^ (1 / p₀) →
    volume (exceptionalSet H (C₀ * (volumeR F / volumeR G) ^ (1 / p₀))) ≤ volume G / 40 := by
  obtain ⟨C, hC, hint⟩ := v07_strong_int p₀ hp₀
  have hp0 : 0 < p₀ := by linarith
  set D := 40 * C * A ^ p₀ with hD
  have hDpos : 0 < D := by positivity
  refine ⟨25 * D ^ (1 / p₀), by positivity, fun H hH F G hF hG hn => ?_⟩
  set vF := volumeR F with hvFdef
  set vG := volumeR G with hvGdef
  have hvF : 0 < vF := ENNReal.toReal_pos hF.2.1.ne' hF.2.2.ne
  have hvG : 0 < vG := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  set t := 25 * D ^ (1 / p₀) * (vF / vG) ^ (1 / p₀) / 25 with htdef
  have ht : t = (D * (vF / vG)) ^ (1 / p₀) := by
    rw [htdef, Real.mul_rpow hDpos.le (by positivity)]; ring
  have htpos : 0 < t := by rw [ht]; positivity
  have htp : t ^ p₀ = D * (vF / vG) := by
    rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hS : volume (exceptionalSet H (25 * D ^ (1 / p₀) * (vF / vG) ^ (1 / p₀))) *
      ENNReal.ofReal (t ^ p₀) ≤ ENNReal.ofReal C * ∫⁻ z, ‖H z‖ₑ ^ p₀ := by
    calc _ ≤ ENNReal.ofReal (t ^ p₀) *
          volume {z | ENNReal.ofReal (t ^ p₀) ≤ strongMaximal H z ^ p₀} := by
          rw [mul_comm]
          gcongr
          intro z hz
          simp only [exceptionalSet, mem_ofPred_eq] at hz ⊢
          rw [← ENNReal.ofReal_rpow_of_nonneg htpos.le hp0.le]
          exact ENNReal.rpow_le_rpow hz.le hp0.le
      _ ≤ ∫⁻ z, strongMaximal H z ^ p₀ :=
          mul_meas_ge_le_lintegral₀ ((v07_strong_meas H).pow_const p₀).aemeasurable _
      _ ≤ _ := hint H hH
  have hI : ∫⁻ z, ‖H z‖ₑ ^ p₀ ≤ ENNReal.ofReal (A ^ p₀) * volume F := by
    have h1 : eLpNorm H (ENNReal.ofReal p₀) volume = (∫⁻ z, ‖H z‖ₑ ^ p₀) ^ (1 / p₀) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
        hH.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have h2 : ∫⁻ z, ‖H z‖ₑ ^ p₀ = (eLpNorm H (ENNReal.ofReal p₀) volume) ^ p₀ := by
      rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [h2]
    calc _ ≤ (ENNReal.ofReal A * volume F ^ (1 / p₀)) ^ p₀ := ENNReal.rpow_le_rpow hn hp0.le
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hA.le hp0.le]
  have hvolF : volume F = ENNReal.ofReal vF := (ENNReal.ofReal_toReal hF.2.2.ne).symm
  have hvolG : volume G = ENNReal.ofReal vG := (ENNReal.ofReal_toReal hG.2.2.ne).symm
  have hRHS : ENNReal.ofReal C * (ENNReal.ofReal (A ^ p₀) * volume F) =
      ENNReal.ofReal (C * A ^ p₀ * vF) := by
    rw [hvolF, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le, mul_assoc]
  have hpos : 0 < t ^ p₀ := by positivity
  have key := (ENNReal.le_div_iff_mul_le (Or.inl (by simp [hpos]))
    (Or.inl ENNReal.ofReal_ne_top)).mpr ((hS.trans (mul_le_mul_right hI _)).trans hRHS.le)
  rw [← ENNReal.ofReal_div_of_pos hpos, htp] at key
  calc _ ≤ _ := key
    _ = ENNReal.ofReal (vG / 40) := by
        congr 1; rw [hD]; field_simp
    _ = volume G / 40 := by
        rw [hvolG, ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma v07_env_meas {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) :
    Measurable (exceptionalEnvelope f) := (v07_env_lsc f).measurable

lemma v07_lam_pos (C₀ p₀ : ℝ) (hC₀ : 0 < C₀) (F G : Set Plane)
    (hF : finitePositive F) (hG : finitePositive G) :
    0 < C₀ * (volumeR F / volumeR G) ^ (1 / p₀) := by
  have hvF : 0 < volumeR F := ENNReal.toReal_pos hF.2.1.ne' hF.2.2.ne
  have hvG : 0 < volumeR G := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  positivity

lemma r06_max1_mono (u v : ℝ → ℝ) (h : ∀ t, |u t| ≤ |v t|) (y : ℝ) :
    maximal1 (fun t ↦ (u t : ℂ)) y ≤ maximal1 (fun t ↦ (v t : ℂ)) y := by
  unfold maximal1
  refine iSup_mono fun a => iSup_mono fun b => iSup_mono fun _ => iSup_mono fun _ => ?_
  refine ENNReal.div_le_div_right (lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_) _
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact h t

/-- A common exceptional set. Openness and the sliced square-function inclusion supplement
    the simple exceptional set and its dilates. -/
theorem common_exceptional_set (p₀ A : ℝ) (hp₀ : 1 < p₀) (hA : 0 < A) :
    ∃ C₀ > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (F G : Set Plane),
    finitePositive F → finitePositive G →
    MemLp (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume →
    eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ≤ ENNReal.ofReal A*(volume F)^(1/p₀) →
    let lam := C₀*(volumeR F/volumeR G)^(1/p₀)
    let U := exceptionalSet (exceptionalEnvelope f) lam
    volume U ≤ volume G/40 ∧ (∀ x, IsOpen {y | point x y ∈ U}) ∧
    ∀ᵐ x ∂volume, {y | ENNReal.ofReal lam <
      maximal1 (fun z ↦ (Real.sqrt (∑ i, (horizontalCarleson (f i) (point x z))^2):ℂ)) y} ⊆
        {y | point x y ∈ U} := by
  obtain ⟨C₀, hC₀, hmeas⟩ := v07_measure p₀ A hp₀ hA
  refine ⟨C₀, hC₀, fun n f F G hF hG _ hnorm => ?_⟩
  have hlam := v07_lam_pos C₀ p₀ hC₀ F G hF hG
  refine ⟨hmeas _ (v07_env_meas f) F G hF hG hnorm,
    fun x => (v07_strong_open _ _).preimage (v07_point_cont_left x),
    ae_of_all _ fun x y hy => ?_⟩
  set lam := C₀ * (volumeR F / volumeR G) ^ (1 / p₀) with hlamdef
  have hy' : ENNReal.ofReal lam <
      maximal1 (fun z ↦ (Real.sqrt (∑ i, (horizontalCarleson (f i) (point x z))^2):ℂ)) y := hy
  have h1 := r06_max1_mono (fun z => Real.sqrt (∑ i, (horizontalCarleson (f i) (point x z))^2))
    (fun z => exceptionalEnvelope f (point x z)) (fun t => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (v07_env_nonneg f _)]
      exact v07_sq_le_env f _) y
  have h2 := v07_slice_le_strong _ (v07_env_lsc f) (v07_env_nonneg f) x y
  show ENNReal.ofReal (lam / 25) < strongMaximal (exceptionalEnvelope f) (point x y)
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) (lt_of_lt_of_le hy' (h1.trans h2))

def RemainderEnvironment (f : SchwartzMap Plane ℂ) (U : Set Plane) (lam : ℝ) : Prop :=
  0 < lam ∧ MeasurableSet U ∧ volume U < ∞ ∧ (∀ x, IsOpen {y | point x y ∈ U}) ∧
  LocallyIntegrable (horizontalCarleson f) volume ∧
  {x | ENNReal.ofReal lam < cubeMaximal (horizontalCarleson f) x} ⊆ U ∧
  (∀ r, ∀ B ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal (horizontalCarleson f) x}, B.dilate 5 ⊆ U) ∧
  (∀ᵐ x ∂volume, LocallyIntegrable (fun y ↦ horizontalCarleson f (point x y)) volume ∧
    ∀ r, ∀ I ∈ badCells r (fun y ↦ horizontalCarleson f (point x y)) lam, I.dilate 5 ⊆ {y | point x y ∈ U})
def ancestorClass (P : Finset Tile) (p₁ : Tile) (σ : ℤ) : Prop :=
  σ ∈ Finset.Icc (-1:ℤ) 1 ∧ ∀ p ∈ P, p.I.set ⊆ p₁.I.set ∧
    p.omega.index = (cellAt 0 p.omega.k p₁.omega.center).index+σ

lemma r07_len_le (I J : Cell) (h : I.set ⊆ J.set) : I.length ≤ J.length := by
  have hI := pow2_pos I.k
  rw [Cell.set_eq, Cell.set_eq, Set.Ico_subset_Ico_iff (by linarith)] at h
  unfold Cell.length; linarith [h.1, h.2]

lemma r07_center (I : Cell) {y : ℝ} (hy : y ∈ I.set) : |y - I.center| ≤ I.length / 2 := by
  simp only [Cell.set, Set.mem_Ico] at hy
  unfold Cell.center; rw [abs_le]; constructor <;> linarith

lemma r07_sign_eq (τ τ₁ ξ : ℝ) (h : realSign (ξ - τ) ≠ realSign (ξ - τ₁)) :
    |ξ - τ₁| ≤ |τ - τ₁| := by
  by_contra hc
  push Not at hc
  apply h
  have h1 := le_abs_self (τ - τ₁)
  have h2 := neg_abs_le (τ - τ₁)
  rcases le_or_gt 0 (ξ - τ₁) with h3 | h3
  · rw [abs_of_nonneg h3] at hc
    have h4 : 0 < ξ - τ := by linarith
    have h5 : 0 < ξ - τ₁ := by linarith
    simp only [realSign, ite_eq_left h4, ite_eq_left h5]
  · rw [abs_of_neg h3] at hc
    have h4 : ξ - τ < 0 := by linarith
    have h5 : ¬ 0 < ξ - τ := by linarith
    have h6 : ¬ 0 < ξ - τ₁ := by linarith
    simp only [realSign, ite_eq_right h5, ite_eq_right h6, ite_eq_left h4, ite_eq_left h3]

lemma r07_symbol (Φ : ℝ → ℂ) (h1 : ∀ u ∈ Icc (-4) 4, Φ u = 1) (s s₁ τ τ₁ ξ : ℝ)
    (hs : 0 < s) (hss : s ≤ s₁) (hτ : |τ - τ₁| ≤ 3 / (4 * s₁)) :
    lowHilbertSymbol Φ s τ ξ - lowHilbertSymbol Φ s τ₁ ξ =
      (hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ) +
        hilbertSymbol τ ξ * (Φ (s * (ξ - τ)) - Φ (s * (ξ - τ₁))) := by
  unfold lowHilbertSymbol
  by_cases hsg : realSign (ξ - τ) = realSign (ξ - τ₁)
  · have : hilbertSymbol τ ξ = hilbertSymbol τ₁ ξ := by
      unfold hilbertSymbol; rw [hsg]
    rw [this]; ring
  · have hξ := r07_sign_eq τ τ₁ ξ hsg
    have hs₁ : 0 < s₁ := lt_of_lt_of_le hs hss
    have hb : |s * (ξ - τ₁)| ≤ 3 / 4 := by
      rw [abs_mul, abs_of_pos hs]
      calc s * |ξ - τ₁| ≤ s * (3 / (4 * s₁)) := by gcongr; exact hξ.trans hτ
        _ = 3 / 4 * (s / s₁) := by field_simp
        _ ≤ 3 / 4 * 1 := by gcongr; exact (div_le_one hs₁).mpr hss
        _ = 3 / 4 := by ring
    have hΦ1 : Φ (s * (ξ - τ₁)) = 1 := h1 _ (by
      rw [abs_le] at hb; constructor <;> linarith [hb.1, hb.2])
    rw [hΦ1]; ring

/-! ### Freezing the remainder frequency: horizontal multipliers of a Schwartz function -/

lemma r07_hm_eq (m : ℝ → ℂ) (f : Plane → ℂ) (x y : ℝ) :
    horizontalMultiplier m f (point x y) =
      ∫ ξ, m ξ * fourier1 (fun t => f (point t y)) ξ * character (x * ξ) := by
  simp only [horizontalMultiplier, multiplier1, inverse1, v07_point0, v07_point1]

lemma r07_hm_integrable (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) (x y : ℝ) :
    Integrable (fun ξ => m ξ * fourier1 (fun t => f (point t y)) ξ * character (x * ξ)) := by
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay f
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (B * M)) ?_
    (ae_of_all _ fun ξ => ?_)
  · exact ((hm.aestronglyMeasurable).mul ((v07_F_cont f).comp
      (by fun_prop : Continuous fun ξ : ℝ => (y, ξ))).aestronglyMeasurable).mul
      (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_character, mul_one, mul_assoc]
    exact mul_le_mul (hB ξ) (hdec y ξ) (norm_nonneg _) ((norm_nonneg _).trans (hB ξ))

lemma r07_hm_sub (f : SchwartzMap Plane ℂ) (m₁ m₂ : ℝ → ℂ) (h₁ : Measurable m₁)
    (h₂ : Measurable m₂) (B₁ B₂ : ℝ) (hB₁ : ∀ ξ, ‖m₁ ξ‖ ≤ B₁) (hB₂ : ∀ ξ, ‖m₂ ξ‖ ≤ B₂)
    (x y : ℝ) :
    horizontalMultiplier (fun ξ => m₁ ξ - m₂ ξ) f (point x y) =
      horizontalMultiplier m₁ f (point x y) - horizontalMultiplier m₂ f (point x y) := by
  simp only [r07_hm_eq]
  rw [← integral_sub (r07_hm_integrable f m₁ h₁ B₁ hB₁ x y)
    (r07_hm_integrable f m₂ h₂ B₂ hB₂ x y)]
  congr 1; ext ξ; ring

lemma r07_hm_add (f : SchwartzMap Plane ℂ) (m₁ m₂ : ℝ → ℂ) (h₁ : Measurable m₁)
    (h₂ : Measurable m₂) (B₁ B₂ : ℝ) (hB₁ : ∀ ξ, ‖m₁ ξ‖ ≤ B₁) (hB₂ : ∀ ξ, ‖m₂ ξ‖ ≤ B₂)
    (x y : ℝ) :
    horizontalMultiplier (fun ξ => m₁ ξ + m₂ ξ) f (point x y) =
      horizontalMultiplier m₁ f (point x y) + horizontalMultiplier m₂ f (point x y) := by
  simp only [r07_hm_eq]
  rw [← integral_add (r07_hm_integrable f m₁ h₁ B₁ hB₁ x y)
    (r07_hm_integrable f m₂ h₂ B₂ hB₂ x y)]
  congr 1; ext ξ; ring

lemma r07_hm_bound (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) : ∃ K, ∀ x y, ‖horizontalMultiplier m f (point x y)‖ ≤ K := by
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay f
  refine ⟨B * M * Real.pi, fun x y => ?_⟩
  rw [r07_hm_eq]
  calc _ ≤ ∫ ξ, B * M * (1 + ξ ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
          (ae_of_all _ fun ξ => by
            rw [norm_mul, norm_mul, norm_character, mul_one, mul_assoc]
            exact mul_le_mul (hB ξ) (hdec y ξ) (norm_nonneg _) hB0)
    _ = B * M * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

lemma r07_hm_cont (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) (x : ℝ) :
    Continuous (fun y => horizontalMultiplier m f (point x y)) := by
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay f
  have hFc := v07_F_cont f
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have : (fun y => horizontalMultiplier m f (point x y)) =
      fun y => ∫ ξ, m ξ * fourier1 (fun t => f (point t y)) ξ * character (x * ξ) :=
    funext fun y => r07_hm_eq m f x y
  rw [this]
  refine continuous_of_dominated (bound := fun ξ => B * M * (1 + ξ ^ 2)⁻¹)
    (fun y => (r07_hm_integrable f m hm B hB x y).aestronglyMeasurable)
    (fun y => ae_of_all _ fun ξ => ?_) (integrable_inv_one_add_sq.const_mul _)
    (ae_of_all _ fun ξ => ?_)
  · rw [norm_mul, norm_mul, norm_character, mul_one, mul_assoc]
    exact mul_le_mul (hB ξ) (hdec y ξ) (norm_nonneg _) hB0
  · exact (continuous_const.mul (hFc.comp (by fun_prop : Continuous fun y : ℝ => (y, ξ)))).mul
      continuous_const

lemma r07_hm_le_hc (f : SchwartzMap Plane ℂ) (τ : ℝ) (z : Plane) :
    ‖horizontalMultiplier (hilbertSymbol τ) f z‖ ≤ horizontalCarleson f z := by
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay f
  have hTb : ∀ τ, ‖horizontalMultiplier (hilbertSymbol τ) f z‖ ≤ M * Real.pi := by
    intro τ
    rw [v07_T_eq]
    calc _ ≤ ∫ ξ, M * (1 + ξ ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul M)
            (ae_of_all _ fun ξ => by
              rw [norm_mul, norm_mul, norm_character, mul_one]
              calc _ ≤ 1 * ‖fourier1 (fun y => f (point y (z 1))) ξ‖ :=
                    mul_le_mul_of_nonneg_right (v07_hilbert_norm τ ξ) (norm_nonneg _)
                _ ≤ _ := by rw [one_mul]; exact hdec _ ξ)
      _ = M * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hfin : (⨆ τ : ℝ, ENNReal.ofReal ‖horizontalMultiplier (hilbertSymbol τ) f z‖) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun τ => ENNReal.ofReal_le_ofReal (hTb τ))
  unfold horizontalCarleson
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (le_iSup (fun τ => ENNReal.ofReal ‖horizontalMultiplier (hilbertSymbol τ) f z‖) τ)

lemma r07_tg : Function.HasTemperateGrowth (fun z : Plane => (((1:ℝ) + (z 1) ^ 2 : ℝ) : ℂ)) := by
  have h1 : Function.HasTemperateGrowth (fun z : Plane => z 1) := by
    have := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasTemperateGrowth
    convert this using 1
    funext z; simp
  have h2 : Function.HasTemperateGrowth (fun z : Plane => (1:ℝ) + (z 1) ^ 2) := by fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp h2

lemma r07_hc_decay (f : SchwartzMap Plane ℂ) :
    ∃ K, 0 ≤ K ∧ ∀ x y, horizontalCarleson f (point x y) ≤ K * (1 + y ^ 2)⁻¹ := by
  set fw := SchwartzMap.smulLeftCLM ℂ (fun z : Plane => (((1:ℝ) + (z 1) ^ 2 : ℝ) : ℂ)) f
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay fw
  have hfw : ∀ c ξ, fourier1 (fun t => fw (point t c)) ξ =
      (((1:ℝ) + c ^ 2 : ℝ) : ℂ) * fourier1 (fun t => f (point t c)) ξ := by
    intro c ξ
    unfold fourier1
    rw [← integral_const_mul]
    congr 1; ext t
    beta_reduce
    simp only [fw, SchwartzMap.smulLeftCLM_apply_apply r07_tg, v07_point1, smul_eq_mul]; ring
  have hd : ∀ c ξ, ‖fourier1 (fun t => f (point t c)) ξ‖ ≤ M * (1 + ξ ^ 2)⁻¹ * (1 + c ^ 2)⁻¹ := by
    intro c ξ
    have h := hdec c ξ
    rw [hfw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
    rw [mul_comm] at h
    have hc : 0 < 1 + c ^ 2 := by positivity
    rw [← div_eq_mul_inv _ (1 + c ^ 2), le_div_iff₀ hc]; exact h
  refine ⟨M * Real.pi, by positivity, fun x y => ?_⟩
  have hTb : ∀ τ, ‖horizontalMultiplier (hilbertSymbol τ) f (point x y)‖ ≤
      M * Real.pi * (1 + y ^ 2)⁻¹ := by
    intro τ
    rw [r07_hm_eq]
    calc _ ≤ ∫ ξ, M * (1 + y ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (ae_of_all _ fun ξ => by
              rw [norm_mul, norm_mul, norm_character, mul_one]
              calc _ ≤ 1 * ‖fourier1 (fun t => f (point t y)) ξ‖ :=
                    mul_le_mul_of_nonneg_right (v07_hilbert_norm τ ξ) (norm_nonneg _)
                _ ≤ _ := by
                  rw [one_mul]; refine (hd y ξ).trans (le_of_eq ?_); ring)
      _ = M * Real.pi * (1 + y ^ 2)⁻¹ := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  unfold horizontalCarleson
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (iSup_le fun τ => ENNReal.ofReal_le_ofReal (hTb τ))

lemma r07_level_finite (V : ℝ → ℝ) (hV : Measurable V) (K : ℝ)
    (hb : ∀ y, |V y| ≤ K * (1 + y ^ 2)⁻¹) (lam : ℝ) (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam < maximal1 (fun y ↦ (V y:ℂ)) x} < ∞ := by
  rw [Maximal.m02_maximal1_eq]
  set g : ℝ → ℝ≥0∞ := fun y => ‖(V y : ℂ)‖ₑ with hgdef
  have hg : Measurable g := (Complex.measurable_ofReal.comp hV).enorm
  have hint := Maximal.m02_max1_int g hg 2 (by norm_num)
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hb 0); simp at this; linarith
  have hgfin : ∫⁻ x, g x ^ (2:ℝ) < ∞ := by
    calc ∫⁻ x, g x ^ (2:ℝ) ≤ ∫⁻ x, ENNReal.ofReal (K ^ 2 * (1 + x ^ 2)⁻¹) :=
          lintegral_mono fun x => by
            have h1 : g x = ENNReal.ofReal |V x| := by
              simp only [hgdef, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            rw [h1, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
            apply ENNReal.ofReal_le_ofReal
            have h2 : |V x| ^ (2:ℝ) = |V x| ^ 2 := by norm_cast
            rw [h2]
            have h3 : 0 < 1 + x ^ 2 := by positivity
            have h4 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
            have h5 : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
            calc |V x| ^ 2 ≤ (K * (1 + x ^ 2)⁻¹) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
              _ = K ^ 2 * (1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by ring
              _ ≤ K ^ 2 * (1 + x ^ 2)⁻¹ * 1 := by gcongr
              _ = _ := by ring
      _ < ∞ := (integrable_inv_one_add_sq.const_mul _).lintegral_lt_top
  have hfin : ∫⁻ x, Maximal.maximal1E g x ^ (2:ℝ) < ∞ :=
    lt_of_le_of_lt hint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgfin)
  have hε : ENNReal.ofReal lam ^ (2:ℝ) ≠ 0 := by
    have : 0 < ENNReal.ofReal lam := ENNReal.ofReal_pos.mpr hlam
    exact (ENNReal.rpow_pos this ENNReal.ofReal_ne_top).ne'
  have hε' : ENNReal.ofReal lam ^ (2:ℝ) ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hmeas : AEMeasurable (fun x => Maximal.maximal1E g x ^ (2:ℝ)) volume :=
    ((Maximal.m02_max1_measurable g).pow_const _).aemeasurable
  calc volume {x | ENNReal.ofReal lam < Maximal.maximal1E g x}
      ≤ volume {x | ENNReal.ofReal lam ^ (2:ℝ) ≤ Maximal.maximal1E g x ^ (2:ℝ)} := by
        apply measure_mono
        intro x hx
        exact ENNReal.rpow_le_rpow (le_of_lt hx) (by norm_num)
    _ ≤ (∫⁻ x, Maximal.maximal1E g x ^ (2:ℝ)) / ENNReal.ofReal lam ^ (2:ℝ) :=
        meas_ge_le_lintegral_div hmeas hε hε'
    _ < ∞ := ENNReal.div_lt_top hfin.ne hε

/-! ### Freezing the remainder frequency: a one-dimensional factorial moment bound
(`positive_dyadic_factorial_moment` for tiles) -/

def r07_sum (T : Finset Tile) (w : Tile → ℝ) (y : ℝ) : ℝ := ∑ p ∈ T, w p * ind p.I.set y

lemma r07_cell_meas (I : Cell) : MeasurableSet I.set := by
  rw [Cell.set_eq]; exact measurableSet_Ico

lemma r07_cell_vol (I : Cell) : volume I.set = ENNReal.ofReal I.length := by
  rw [Cell.set_eq, Real.volume_Ico]; unfold Cell.length; ring_nf

lemma r07_ind_eq (S : Set ℝ) : ind S = S.indicator (fun _ => (1:ℝ)) := by
  funext y; unfold ind; by_cases h : y ∈ S <;> simp [h]

lemma r07_ind_meas (I : Cell) : Measurable (ind I.set) := by
  rw [r07_ind_eq]; exact measurable_const.indicator (r07_cell_meas I)

lemma r07_sum_meas (T : Finset Tile) (w : Tile → ℝ) : Measurable (r07_sum T w) := by
  unfold r07_sum
  exact Finset.measurable_sum _ fun p _ => measurable_const.mul (r07_ind_meas _)

lemma r07_int_on (T : Finset Tile) (w : Tile → ℝ) (n : ℕ) (S : Set ℝ) (hS : volume S < ∞) :
    IntegrableOn (fun y => (r07_sum T w y) ^ n) S := by
  refine Measure.integrableOn_of_bounded (M := (∑ p ∈ T, |w p|) ^ n) hS.ne
    ((r07_sum_meas T w).pow_const n).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
  unfold r07_sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  unfold ind; split_ifs <;> simp

lemma r07_sum_filter_mem (T : Finset Tile) (w : Tile → ℝ) (y : ℝ) :
    r07_sum T w y = ∑ p ∈ T.filter (fun p => y ∈ p.I.set), w p := by
  unfold r07_sum; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
  unfold ind; split_ifs <;> simp

lemma r07_pointwise (T : Finset Tile) (w : Tile → ℝ) (hw : ∀ p ∈ T, 0 ≤ w p) (r : Fin 3)
    (hr : ∀ p ∈ T, p.I.grid = r) (n : ℕ) (y : ℝ) :
    (r07_sum T w y) ^ (n+1) ≤ (n+1) * ∑ R ∈ T, w R *
      R.I.set.indicator (fun y => (r07_sum (T.filter (fun p => p.I.set ⊆ R.I.set)) w y) ^ n) y := by
  set Ty := T.filter (fun p => y ∈ p.I.set) with hTydef
  have hR : ∑ R ∈ T, w R *
      R.I.set.indicator (fun y => (r07_sum (T.filter (fun p => p.I.set ⊆ R.I.set)) w y) ^ n) y
      = ∑ R ∈ Ty, w R * (r07_sum (T.filter (fun p => p.I.set ⊆ R.I.set)) w y) ^ n := by
    rw [hTydef, Finset.sum_filter]; refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hy : y ∈ R.I.set <;> simp [hy]
  rw [r07_sum_filter_mem, ← hTydef, hR]
  have hTy : ∀ p ∈ Ty, p ∈ T ∧ y ∈ p.I.set := fun p hp => Finset.mem_filter.mp hp
  refine (sum_pow_le_ordered_sum Ty (fun p => p.I.k) w (fun i hi => hw i (hTy i hi).1) n).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R hR => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (hw R (hTy R hR).1)
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun i hi =>
    hw i (hTy i (Finset.mem_filter.mp hi).1).1) ?_ n
  rw [r07_sum_filter_mem]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    obtain ⟨hiTy, hik⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiT, hiy⟩ := hTy i hiTy
    obtain ⟨hRT, hRy⟩ := hTy R hR
    simp only [Finset.mem_filter]
    refine ⟨⟨hiT, ?_⟩, hiy⟩
    rcases Cell.nested_aux i.I R.I (by rw [hr i hiT, hr R hRT]) hik with h | h
    · exact absurd hRy (Set.disjoint_left.mp h hiy)
    · exact h
  · intro i hi _; exact hw i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1

lemma r07_moment (T : Finset Tile) (w : Tile → ℝ) (hw : ∀ p ∈ T, 0 ≤ w p) (r : Fin 3)
    (hr : ∀ p ∈ T, p.I.grid = r) (B : ℝ) (hB : 0 ≤ B) (J₀ : Cell)
    (hpack : ∀ J : Cell, J.set ⊆ J₀.set →
      ∑ p ∈ T.filter (fun p => p.I.set ⊆ J.set), w p * p.I.length ≤ B * J.length) (n : ℕ) :
    ∀ J : Cell, J.set ⊆ J₀.set →
      ∫ y in J.set, (r07_sum (T.filter (fun p => p.I.set ⊆ J.set)) w y) ^ n ≤
        (Nat.factorial n : ℝ) * B ^ n * J.length := by
  induction n with
  | zero =>
    intro J _
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Nat.factorial_zero,
      Nat.cast_one, one_mul]
    rw [Measure.real, Measure.restrict_apply_univ, r07_cell_vol]
    exact (ENNReal.toReal_ofReal (le_of_lt (pow2_pos J.k))).le
  | succ n ih =>
    intro J hJ
    set TJ := T.filter (fun p => p.I.set ⊆ J.set) with hTJ
    have hwJ : ∀ p ∈ TJ, 0 ≤ w p := fun p hp => hw p (Finset.mem_filter.mp hp).1
    have hrJ : ∀ p ∈ TJ, p.I.grid = r := fun p hp => hr p (Finset.mem_filter.mp hp).1
    have hfil : ∀ R ∈ TJ, TJ.filter (fun p => p.I.set ⊆ R.I.set) =
        T.filter (fun p => p.I.set ⊆ R.I.set) := by
      intro R hR
      have hRJ := (Finset.mem_filter.mp hR).2
      ext p; simp only [hTJ, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hRJ⟩, h3⟩
    have hint : ∀ R ∈ TJ, IntegrableOn (fun y => w R *
        R.I.set.indicator (fun y => (r07_sum (T.filter (fun p => p.I.set ⊆ R.I.set)) w y) ^ n) y)
        J.set := by
      intro R _
      exact (((integrable_indicator_iff (r07_cell_meas R.I)).mpr
        (r07_int_on _ w n R.I.set (by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top))).integrableOn).const_mul (w R)
    have hptw : ∀ y, (r07_sum TJ w y) ^ (n+1) ≤ (n+1:ℝ) * ∑ R ∈ TJ, w R *
        R.I.set.indicator (fun y => (r07_sum (T.filter (fun p => p.I.set ⊆ R.I.set)) w y) ^ n) y := by
      intro y
      refine (r07_pointwise TJ w hwJ r hrJ n y).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [hfil R hR]
    calc (∫ y in J.set, (r07_sum TJ w y) ^ (n+1))
        ≤ ∫ y in J.set, (n+1:ℝ) * ∑ R ∈ TJ, w R *
            R.I.set.indicator (fun y => (r07_sum (T.filter (fun p => p.I.set ⊆ R.I.set)) w y) ^ n) y :=
          integral_mono (r07_int_on TJ w (n+1) J.set
              (by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top))
            ((integrable_finsetSum _ hint).const_mul _) hptw
      _ = (n+1:ℝ) * ∑ R ∈ TJ, w R *
            ∫ y in R.I.set, (r07_sum (T.filter (fun p => p.I.set ⊆ R.I.set)) w y) ^ n := by
          rw [integral_const_mul, integral_finsetSum _ hint]
          congr 1
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [integral_const_mul, integral_indicator (r07_cell_meas R.I),
            Measure.restrict_restrict (r07_cell_meas R.I),
            inter_eq_left.mpr (Finset.mem_filter.mp hR).2]
      _ ≤ (n+1:ℝ) * ∑ R ∈ TJ, w R * ((Nat.factorial n : ℝ) * B ^ n * R.I.length) := by
          gcongr with R hR
          · exact hwJ R hR
          · exact ih R.I ((Finset.mem_filter.mp hR).2.trans hJ)
      _ = (Nat.factorial (n+1) : ℝ) * B ^ n * ∑ R ∈ TJ, w R * R.I.length := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun R _ => ?_
          push_cast [Nat.factorial_succ]
          ring
      _ ≤ (Nat.factorial (n+1) : ℝ) * B ^ n * (B * J.length) := by
          gcongr
          exact hpack J hJ
      _ = (Nat.factorial (n+1) : ℝ) * B ^ (n+1) * J.length := by ring

/-! ### Freezing the remainder frequency: tile geometry -/

lemma r07_cell_eq (I J : Cell) (hk : I.k = J.k) (hg : I.grid = J.grid) (y : ℝ)
    (hI : y ∈ I.set) (hJ : y ∈ J.set) : I = J := by
  obtain ⟨k, n, r⟩ := I
  obtain ⟨k', n', r'⟩ := J
  simp only at hk hg
  subst hk; subst hg
  have := Cell.index_unique k r y n n' hI hJ
  subst this; rfl

lemma r07_cell_ext (I J : Cell) (hk : I.k = J.k) (hi : I.index = J.index)
    (hg : I.grid = J.grid) : I = J := by
  cases I; cases J; simp_all

lemma r07_tile_ext (p q : Tile) (h1 : p.I = q.I) (h2 : p.omega = q.omega)
    (h3 : p.coarse = q.coarse) (h4 : p.band = q.band) : p = q := by
  cases p; cases q; simp_all

lemma r07_k_le (I J : Cell) (h : I.length ≤ J.length) : I.k ≤ J.k := by
  unfold Cell.length pow2 at h
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h

lemma r07_center_mem_dilate (I : Cell) (a : ℝ) (ha : 0 < a) : I.center ∈ I.dilate a := by
  have hL : 0 < I.length := pow2_pos I.k
  unfold Cell.dilate; rw [mem_Ico]; constructor <;> nlinarith

lemma r07_dilate_mono (I : Cell) (a b : ℝ) (hab : a ≤ b) : I.dilate a ⊆ I.dilate b := by
  have hL : 0 < I.length := pow2_pos I.k
  unfold Cell.dilate
  apply Ico_subset_Ico <;> nlinarith

lemma r07_freq_num (ω : Cell) (c₀ : ℝ) (σ : ℤ) (hgrid : ω.grid = 0)
    (hi : ω.index = ⌊c₀ / pow2 ω.k⌋ + σ) (hs1 : (-1:ℝ) ≤ σ) (hs2 : (σ:ℝ) ≤ 1) :
    c₀ ∈ ω.dilate 3 := by
  have hL : 0 < pow2 ω.k := pow2_pos ω.k
  have hi' : (ω.index : ℝ) = (⌊c₀ / pow2 ω.k⌋ : ℝ) + (σ : ℝ) := by exact_mod_cast hi
  have hfl := Int.floor_le (c₀ / pow2 ω.k)
  have hfl2 := Int.lt_floor_add_one (c₀ / pow2 ω.k)
  rw [le_div_iff₀ hL] at hfl
  rw [div_lt_iff₀ hL] at hfl2
  simp only [Cell.dilate, Cell.center, Cell.left, Cell.length, hgrid, mem_Ico, Fin.val_zero,
    Nat.cast_zero, mul_zero, zero_div, add_zero, hi']
  set F : ℝ := (⌊c₀ / pow2 ω.k⌋ : ℝ)
  set L := pow2 ω.k
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hs2 hL.le]
  · nlinarith [mul_le_mul_of_nonneg_left hs1 hL.le]

/-! ### Freezing the remainder frequency: the smooth convolution kernel -/

lemma r07_char_sub (a b : ℝ) : ‖character a - character b‖ ≤ 2 * Real.pi * |a - b| := by
  have h : character a - character b = character b * (character (a - b) - 1) := by
    rw [mul_sub, mul_one, ← character_add, add_sub_cancel]
  rw [h, norm_mul, norm_character, one_mul]
  have h2 : character (a - b) = Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) := by
    unfold character; rw [mul_comm]
  rw [h2]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

lemma r07_kappa (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) :
    ∃ κ : SchwartzMap ℝ ℂ, ∀ ξ, fourier1 κ ξ = Φ ξ := by
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := contDiff_infty.mpr (fun n => hΦ.1 n)
  set ΦS : SchwartzMap ℝ ℂ := hΦ.2.1.toSchwartzMap hsm
  refine ⟨𝓕⁻ ΦS, fun ξ => ?_⟩
  have h := congrArg (fun g : SchwartzMap ℝ ℂ ↦ (g : ℝ → ℂ))
    (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap ℝ ℂ) ΦS)
  simp only [SchwartzMap.fourier_coe] at h
  rw [v07_fourier1_eq, congrFun h ξ]
  rfl

lemma r07_kappa_decay (κ : SchwartzMap ℝ ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ v : ℝ, |v| * ‖κ v‖ ≤ C * ((1 + v ^ 2) ^ 2)⁻¹ := by
  set S1 := SchwartzMap.seminorm ℝ 1 0 κ
  set S3 := SchwartzMap.seminorm ℝ 3 0 κ
  set S5 := SchwartzMap.seminorm ℝ 5 0 κ
  refine ⟨S1 + 2 * S3 + S5, add_nonneg (add_nonneg (apply_nonneg _ _)
    (mul_nonneg (by norm_num) (apply_nonneg _ _))) (apply_nonneg _ _), fun v => ?_⟩
  have h1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ κ 1 v
  have h3 := SchwartzMap.norm_pow_mul_le_seminorm ℝ κ 3 v
  have h5 := SchwartzMap.norm_pow_mul_le_seminorm ℝ κ 5 v
  rw [Real.norm_eq_abs] at h1 h3 h5
  have hpos : 0 < (1 + v ^ 2) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  have : |v| * ‖κ v‖ * (1 + v ^ 2) ^ 2 =
      |v| ^ 1 * ‖κ v‖ + 2 * (|v| ^ 3 * ‖κ v‖) + |v| ^ 5 * ‖κ v‖ := by rw [hv2]; ring
  rw [this]; linarith

def r07_K (κ : ℝ → ℂ) (s τ : ℝ) (u : ℝ) : ℂ :=
  ((s⁻¹ : ℝ) : ℂ) * κ (u / s) * character (τ * u)

lemma r07_K_int (κ : SchwartzMap ℝ ℂ) (s τ : ℝ) (hs : 0 < s) : Integrable (r07_K κ s τ) := by
  have h1 : Integrable (fun u => κ (u / s)) := κ.integrable.comp_div hs.ne'
  have h2 : Integrable (fun u => ((s⁻¹ : ℝ) : ℂ) * κ (u / s)) := h1.const_mul _
  exact h2.mul_bdd (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun u => (norm_character _).le)

lemma r07_K_fourier (κ : SchwartzMap ℝ ℂ) (s τ ξ : ℝ) (hs : 0 < s) :
    fourier1 (r07_K κ s τ) ξ = fourier1 κ (s * (ξ - τ)) := by
  unfold fourier1 r07_K
  have hpt : ∀ u : ℝ, ((s⁻¹ : ℝ) : ℂ) * κ (u / s) * character (τ * u) * character (-u * ξ) =
      ((s⁻¹ : ℝ) : ℂ) * (κ (u / s) * character (-(u / s) * (s * (ξ - τ)))) := by
    intro u
    have harg : τ * u + -u * ξ = -(u / s) * (s * (ξ - τ)) := by field_simp; ring
    calc ((s⁻¹ : ℝ) : ℂ) * κ (u / s) * character (τ * u) * character (-u * ξ)
        = ((s⁻¹ : ℝ) : ℂ) * (κ (u / s) * (character (τ * u) * character (-u * ξ))) := by ring
      _ = _ := by rw [← character_add, harg]
  simp_rw [hpt]
  rw [integral_const_mul]
  have := Measure.integral_comp_div (fun v => κ v * character (-v * (s * (ξ - τ)))) s
  rw [this, abs_of_pos hs, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

lemma r07_fourier_sub (K₁ K₂ : ℝ → ℂ) (h₁ : Integrable K₁) (h₂ : Integrable K₂) (ξ : ℝ) :
    fourier1 (fun u => K₁ u - K₂ u) ξ = fourier1 K₁ ξ - fourier1 K₂ ξ := by
  unfold fourier1
  have hb : ∀ K : ℝ → ℂ, Integrable K → Integrable (fun u => K u * character (-u * ξ)) :=
    fun K hK => hK.mul_bdd (continuous_character.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun u => (norm_character _).le)
  rw [← integral_sub (hb K₁ h₁) (hb K₂ h₂)]
  congr 1; ext u; ring

lemma r07_conv (K G : ℝ → ℂ) (hK : Integrable K) (hG : Integrable G) (x : ℝ) :
    ∫ ξ, G ξ * fourier1 K ξ * character (x * ξ) =
      ∫ t, K (x - t) * ∫ ξ, G ξ * character (t * ξ) := by
  have h1 : Integrable (fun p : ℝ × ℝ => K (x - p.1) * G p.2) (volume.prod volume) :=
    (hK.comp_sub_left x).mul_prod hG
  have hint : Integrable (Function.uncurry fun t ξ => K (x - t) * (G ξ * character (t * ξ)))
      (volume.prod volume) := by
    refine h1.mono ?_ (ae_of_all _ fun p => ?_)
    · have : (Function.uncurry fun t ξ => K (x - t) * (G ξ * character (t * ξ))) =
          fun p : ℝ × ℝ => (K (x - p.1) * G p.2) * character (p.1 * p.2) := by
        funext p; show K (x - p.1) * (G p.2 * character (p.1 * p.2)) = _; ring
      rw [this]
      exact h1.aestronglyMeasurable.mul (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    · show ‖K (x - p.1) * (G p.2 * character (p.1 * p.2))‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul, norm_character, mul_one]
  have hR : ∀ t, K (x - t) * ∫ ξ, G ξ * character (t * ξ) =
      ∫ ξ, K (x - t) * (G ξ * character (t * ξ)) := fun t => (integral_const_mul _ _).symm
  simp_rw [hR]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have h2 : ∀ t, K (x - t) * (G ξ * character (t * ξ)) =
      G ξ * (K (x - t) * character ((x - (x - t)) * ξ)) := by
    intro t; rw [sub_sub_cancel]; ring
  simp_rw [h2]
  rw [integral_const_mul]
  have h3 := integral_sub_left_eq_self (fun u => K u * character ((x - u) * ξ)) volume x
  rw [h3]
  unfold fourier1
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show K u * character (-u * ξ) * character (x * ξ) = K u * character ((x - u) * ξ)
  rw [mul_assoc, ← character_add]
  congr 2; ring

/-! ### Freezing the remainder frequency: weights and a two-dimensional maximal bound -/

def r07W (a : ℝ) : ℝ := ((1 + a ^ 2) ^ 2)⁻¹

lemma r07W_pos (a : ℝ) : 0 < r07W a := by unfold r07W; positivity

lemma r07W_le_one (a : ℝ) : r07W a ≤ 1 := by
  unfold r07W; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))

lemma r07W_cont : Continuous r07W := by
  unfold r07W; exact Continuous.inv₀ (by fun_prop) (fun a => by positivity)

lemma r07W_le (a b : ℝ) (hb : 0 < b) (h : b ≤ |a|) : r07W a ≤ (b ^ 4)⁻¹ := by
  unfold r07W
  apply inv_anti₀ (by positivity)
  calc b ^ 4 ≤ |a| ^ 4 := pow_le_pow_left₀ hb.le h 4
    _ = (a ^ 2) ^ 2 := by rw [← sq_abs a]; ring
    _ ≤ (1 + a ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg a) (by linarith) 2

lemma r07_max2 (F : Plane → ℝ) (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z) (s : ℝ) (hs : 0 < s)
    (x c y₀ : ℝ) (hy₀ : |y₀ - c| ≤ s / 2) :
    ∫⁻ y, ∫⁻ t, ENNReal.ofReal (r07W ((x - t) / s) * r07W ((y - c) / s) * F (point t y)) ≤
      ENNReal.ofReal (2048 * s ^ 2) * cubeMaximal F (point x y₀) := by
  set a : Plane := point x y₀ with ha
  set G : Plane → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (r07W ((x - z 0) / s) * r07W ((z 1 - c) / s) * F z) with hGdef
  have hGm : Measurable G := by
    apply ENNReal.measurable_ofReal.comp
    refine (Measurable.mul ?_ ?_).mul hF
    · exact (r07W_cont.comp (by fun_prop)).measurable
    · exact (r07W_cont.comp (by fun_prop)).measurable
  have hLHS : ∫⁻ y, ∫⁻ t, ENNReal.ofReal (r07W ((x - t) / s) * r07W ((y - c) / s) *
      F (point t y)) = ∫⁻ z, G z := by
    rw [Maximal.m02_plane_int' G hGm]
    simp only [hGdef, v07_point0, v07_point1]
  rw [hLHS]
  set B : ℕ → Set Plane := fun j => {z : Plane | ∀ i, |z i - a i| ≤ 2 ^ j * s} with hBdef
  have hBm : ∀ j, MeasurableSet (B j) := by
    intro j
    simp only [hBdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  set M := cubeMaximal F a with hM
  have hbox : ∀ j : ℕ, ∫⁻ z in B j, ENNReal.ofReal (F z) ≤
      ENNReal.ofReal ((2 * (2 ^ j * s)) ^ 2) * M := by
    intro j
    have hh : 0 < (2:ℝ) ^ j * s := by positivity
    have hle : (∫⁻ z in B j, ENNReal.ofReal |F z|) / ENNReal.ofReal ((2 * (2 ^ j * s)) ^ 2) ≤ M := by
      rw [hM]; unfold cubeMaximal
      exact le_iSup_of_le a (le_iSup_of_le (2 ^ j * s) (le_iSup_of_le hh
        (le_iSup_of_le (fun i => by rw [sub_self, abs_zero]; exact hh.le) le_rfl)))
    have hne : ENNReal.ofReal ((2 * (2 ^ j * s)) ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [ENNReal.div_le_iff hne ENNReal.ofReal_ne_top] at hle
    simp_rw [abs_of_nonneg (h0 _)] at hle
    rw [mul_comm]; exact hle
  have hpt : ∀ z, G z ≤ ∑' j : ℕ, ENNReal.ofReal (256 / 16 ^ j) *
      (B j).indicator (fun z => ENNReal.ofReal (F z)) z := by
    intro z
    have hex : ∃ j : ℕ, |z 0 - x| ≤ 2 ^ j * s ∧ |z 1 - y₀| ≤ 2 ^ j * s := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((|z 0 - x| + |z 1 - y₀|) / s)
        (by norm_num : (1:ℝ) < 2)
      rw [div_lt_iff₀ hs] at hj
      exact ⟨j, by linarith [abs_nonneg (z 0 - x), abs_nonneg (z 1 - y₀)],
        by linarith [abs_nonneg (z 0 - x), abs_nonneg (z 1 - y₀)]⟩
    set j := Nat.find hex with hjdef
    have hj := Nat.find_spec hex
    rw [← hjdef] at hj
    have hzB : z ∈ B j := by
      intro i; fin_cases i
      · simpa [ha] using hj.1
      · simpa [ha] using hj.2
    have hW1 := r07W_le_one ((x - z 0) / s)
    have hW2 := r07W_le_one ((z 1 - c) / s)
    have hW1p := r07W_pos ((x - z 0) / s)
    have hW2p := r07W_pos ((z 1 - c) / s)
    have hval : r07W ((x - z 0) / s) * r07W ((z 1 - c) / s) ≤ 256 / 16 ^ j := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · rw [hj0]; norm_num; nlinarith
      · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have hmin := Nat.find_min hex (show i < Nat.find hex by omega)
        rw [not_and_or, not_le, not_le] at hmin
        have h16 : (256:ℝ) / 16 ^ j = 16 * (16 ^ i)⁻¹ := by
          rw [hi, pow_succ]; field_simp; ring
        have h2i : (0:ℝ) < 2 ^ i := by positivity
        have h16p : (0:ℝ) < 16 ^ i := by positivity
        have h24 : ((2:ℝ) ^ i) ^ 4 = 16 ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h16]
        rcases hmin with h | h
        · have hb : (2:ℝ) ^ i ≤ |(x - z 0) / s| := by
            rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, abs_sub_comm]; linarith
          have hw := r07W_le _ _ h2i hb
          rw [h24] at hw
          calc _ ≤ ((16:ℝ) ^ i)⁻¹ * 1 := mul_le_mul hw hW2 hW2p.le (by positivity)
            _ ≤ 16 * ((16:ℝ) ^ i)⁻¹ := by
                have := inv_pos.mpr h16p; nlinarith
        · have hb : (2:ℝ) ^ i / 2 ≤ |(z 1 - c) / s| := by
            rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
            have htri : |z 1 - y₀| ≤ |z 1 - c| + |y₀ - c| := by
              calc |z 1 - y₀| = |(z 1 - c) - (y₀ - c)| := by ring_nf
                _ ≤ |z 1 - c| + |y₀ - c| := abs_sub _ _
            have h1i : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
            nlinarith
          have hw := r07W_le _ _ (by positivity) hb
          have h4 : ((2:ℝ) ^ i / 2) ^ 4 = 16 ^ i / 16 := by rw [div_pow, h24]; norm_num
          rw [h4, inv_div] at hw
          calc _ ≤ 1 * (16 / (16:ℝ) ^ i) := mul_le_mul hW1 hw hW2p.le (by norm_num)
            _ = 16 * ((16:ℝ) ^ i)⁻¹ := by ring
    calc G z = ENNReal.ofReal (r07W ((x - z 0) / s) * r07W ((z 1 - c) / s) * F z) := rfl
      _ ≤ ENNReal.ofReal (256 / 16 ^ j * F z) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hval (h0 z))
      _ = ENNReal.ofReal (256 / 16 ^ j) * (B j).indicator (fun z => ENNReal.ofReal (F z)) z := by
          rw [Set.indicator_of_mem hzB, ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.le_tsum (f := fun j => ENNReal.ofReal (256 / 16 ^ j) *
            (B j).indicator (fun z => ENNReal.ofReal (F z)) z) j
  have hgeo : ∀ j : ℕ, (256:ℝ) / 16 ^ j * (2 * (2 ^ j * s)) ^ 2 = 1024 * s ^ 2 * (1/4) ^ j := by
    intro j
    have h1 : ((2:ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : (16:ℝ) ^ j = 4 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
    rw [mul_pow, mul_pow, h1, h2, one_div_pow]
    field_simp; ring
  have hsumm : Summable (fun j : ℕ => 1024 * s ^ 2 * (1/4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∫⁻ z, G z ≤ ∫⁻ z, ∑' j : ℕ, ENNReal.ofReal (256 / 16 ^ j) *
        (B j).indicator (fun z => ENNReal.ofReal (F z)) z := lintegral_mono hpt
    _ = ∑' j : ℕ, ∫⁻ z, ENNReal.ofReal (256 / 16 ^ j) *
        (B j).indicator (fun z => ENNReal.ofReal (F z)) z :=
        lintegral_tsum (fun j => (((ENNReal.measurable_ofReal.comp hF).indicator
          (hBm j)).const_mul _).aemeasurable)
    _ = ∑' j : ℕ, ENNReal.ofReal (256 / 16 ^ j) * ∫⁻ z in B j, ENNReal.ofReal (F z) := by
        congr 1; ext j
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator (hBm j)]
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (256 / 16 ^ j) * (ENNReal.ofReal ((2 * (2 ^ j * s)) ^ 2) * M) :=
        ENNReal.tsum_le_tsum fun j => mul_le_mul_right (hbox j) _
    _ = (∑' j : ℕ, ENNReal.ofReal (1024 * s ^ 2 * (1/4) ^ j)) * M := by
        rw [← ENNReal.tsum_mul_right]; congr 1; ext j
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hgeo]
    _ = ENNReal.ofReal (1024 * s ^ 2 * (1 - 1/4)⁻¹) * M := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ ENNReal.ofReal (2048 * s ^ 2) * M := by
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        norm_num; nlinarith [sq_nonneg s]

/-! ### Freezing the remainder frequency: the smooth (frequency-shift) coefficient -/

lemma r07_psi_bound (A : ℝ) (hA : 0 < A) (I : Cell) (ξ₀ : ℝ) (ψ : SchwartzMap ℝ ℂ)
    (hψ : Adapted1 A I ξ₀ ψ) (y : ℝ) :
    ‖ψ y‖ ≤ A * I.length ^ (-(1/2:ℝ)) * r07W ((y - I.center) / I.length) := by
  have h := hψ 0 (by norm_num) y
  simp only [iteratedDeriv_zero, modulation, norm_mul, norm_character, one_mul, Nat.cast_zero,
    sub_zero] at h
  have hs : 0 < I.length := pow2_pos I.k
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set a := (y - I.center) / I.length
  have hb : |y - I.center| / I.length = |a| := by
    simp only [a, abs_div, abs_of_pos hs]
  rw [hb]
  have ha : 0 ≤ |a| := abs_nonneg a
  rw [zpow_neg, show (40:ℤ) = ((40:ℕ):ℤ) by norm_num, zpow_natCast]
  unfold r07W
  apply inv_anti₀ (by positivity)
  have h1 : 1 + a ^ 2 ≤ (1 + |a|) ^ 2 := by nlinarith [sq_abs a]
  calc (1 + a ^ 2) ^ 2 ≤ ((1 + |a|) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (1 + |a|) ^ 4 := by ring
    _ ≤ (1 + |a|) ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)

lemma r07_smooth (A : ℝ) (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) :
    ∃ Cb > 0, ∀ (ψ : SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ)
      (s c lam τ τ₁ s₁ x y₀ : ℝ),
    0 < A → 0 < s → s ≤ s₁ → |τ - τ₁| ≤ 3 / (4 * s₁) → |y₀ - c| ≤ s / 2 → 0 ≤ lam →
    (∀ y, ‖ψ y‖ ≤ A * s ^ (-(1/2:ℝ)) * r07W ((y - c) / s)) →
    cubeMaximal (horizontalCarleson f) (point x y₀) ≤ ENNReal.ofReal lam →
    ‖coeff (fun y ↦ horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ *
        (Φ (s * (ξ - τ)) - Φ (s * (ξ - τ₁)))) f (point x y)) ψ‖ ^ 2 / s ≤
      Cb * (s / s₁) ^ 2 * lam ^ 2 := by
  obtain ⟨κ, hκ⟩ := r07_kappa Φ hΦ
  obtain ⟨Cκ, hCκ0, hCκ⟩ := r07_kappa_decay κ
  set Ck := 3 * Real.pi / 2 * Cκ with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  refine ⟨(Ck * A * 2048) ^ 2 + 1, by positivity, ?_⟩
  intro ψ f s c lam τ τ₁ s₁ x y₀ hA hs hss hτ hyc hlam hψb hmax
  have hs₁ : 0 < s₁ := lt_of_lt_of_le hs hss
  set Kd : ℝ → ℂ := fun u => r07_K κ s τ u - r07_K κ s τ₁ u with hKd
  have hKdi : Integrable Kd := (r07_K_int κ s τ hs).sub (r07_K_int κ s τ₁ hs)
  have hKdf : ∀ ξ, fourier1 Kd ξ = Φ (s * (ξ - τ)) - Φ (s * (ξ - τ₁)) := by
    intro ξ
    rw [hKd, r07_fourier_sub _ _ (r07_K_int κ s τ hs) (r07_K_int κ s τ₁ hs),
      r07_K_fourier κ s τ ξ hs, r07_K_fourier κ s τ₁ ξ hs, hκ, hκ]
  have hKdb : ∀ u, ‖Kd u‖ ≤ Ck / s₁ * r07W (u / s) := by
    intro u
    have he : Kd u = ((s⁻¹ : ℝ) : ℂ) * κ (u / s) * (character (τ * u) - character (τ₁ * u)) := by
      simp only [hKd, r07_K]; ring
    rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    have hc := r07_char_sub (τ * u) (τ₁ * u)
    rw [← sub_mul, abs_mul] at hc
    have hk := hCκ (u / s)
    rw [abs_div, abs_of_pos hs] at hk
    calc s⁻¹ * ‖κ (u / s)‖ * ‖character (τ * u) - character (τ₁ * u)‖
        ≤ s⁻¹ * ‖κ (u / s)‖ * (2 * Real.pi * (|τ - τ₁| * |u|)) := by gcongr
      _ = 2 * Real.pi * |τ - τ₁| * (|u| / s * ‖κ (u / s)‖) := by ring
      _ ≤ 2 * Real.pi * (3 / (4 * s₁)) * (Cκ * ((1 + (u / s) ^ 2) ^ 2)⁻¹) := by gcongr
      _ = Ck / s₁ * r07W (u / s) := by rw [hCk]; unfold r07W; ring
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay f
  have hmain : ∀ y, horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ *
      (Φ (s * (ξ - τ)) - Φ (s * (ξ - τ₁)))) f (point x y) =
      ∫ t, Kd (x - t) * horizontalMultiplier (hilbertSymbol τ) f (point t y) := by
    intro y
    set G : ℝ → ℂ := fun ξ => hilbertSymbol τ ξ * fourier1 (fun t => f (point t y)) ξ with hG
    have hGi : Integrable G := by
      refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M)
        (((v07_hilbert_meas τ).aestronglyMeasurable).mul ((v07_F_cont f).comp
          (by fun_prop : Continuous fun ξ : ℝ => (y, ξ))).aestronglyMeasurable)
        (ae_of_all _ fun ξ => ?_)
      rw [hG, norm_mul]
      calc _ ≤ 1 * ‖fourier1 (fun t => f (point t y)) ξ‖ :=
            mul_le_mul_of_nonneg_right (v07_hilbert_norm τ ξ) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hdec y ξ
    calc horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ *
          (Φ (s * (ξ - τ)) - Φ (s * (ξ - τ₁)))) f (point x y)
        = ∫ ξ, G ξ * fourier1 Kd ξ * character (x * ξ) := by
          rw [r07_hm_eq]
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          simp only [hG]; rw [hKdf]; ring
      _ = ∫ t, Kd (x - t) * ∫ ξ, G ξ * character (t * ξ) := r07_conv Kd G hKdi hGi x
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only [hG]; rw [r07_hm_eq]
  have hHCm : Measurable (horizontalCarleson f) := (v07_hc_reg f).2.measurable
  have hHC0 : ∀ z, 0 ≤ horizontalCarleson f z := v07_hc_nonneg f
  set e := s ^ (-(1/2:ℝ)) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hs _
  set K0 := Ck / s₁ * (A * e) with hK0
  have hK0nn : 0 ≤ K0 := by positivity
  set T : ℝ → ℂ := fun y => horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ *
      (Φ (s * (ξ - τ)) - Φ (s * (ξ - τ₁)))) f (point x y) with hT
  have hpt : ∀ y, ‖T y‖ₑ * ‖ψ y‖ₑ ≤ ∫⁻ t, ENNReal.ofReal K0 *
      ENNReal.ofReal (r07W ((x - t) / s) * r07W ((y - c) / s) * horizontalCarleson f (point t y)) := by
    intro y
    rw [show T y = _ from hmain y]
    calc ‖∫ t, Kd (x - t) * horizontalMultiplier (hilbertSymbol τ) f (point t y)‖ₑ * ‖ψ y‖ₑ
        ≤ (∫⁻ t, ‖Kd (x - t) * horizontalMultiplier (hilbertSymbol τ) f (point t y)‖ₑ) * ‖ψ y‖ₑ := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t, ‖Kd (x - t) * horizontalMultiplier (hilbertSymbol τ) f (point t y)‖ₑ * ‖ψ y‖ₑ :=
          (lintegral_mul_const' _ _ enorm_ne_top).symm
      _ ≤ _ := lintegral_mono fun t => ?_
    rw [enorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK0nn]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hKdb (x - t)
    have h2 := r07_hm_le_hc f τ (point t y)
    have h3 := hψb y
    have hW1 := r07W_pos ((x - t) / s)
    have hW2 := r07W_pos ((y - c) / s)
    have hHC := hHC0 (point t y)
    calc ‖Kd (x - t)‖ * ‖horizontalMultiplier (hilbertSymbol τ) f (point t y)‖ * ‖ψ y‖
        ≤ (Ck / s₁ * r07W ((x - t) / s)) * horizontalCarleson f (point t y) *
            (A * e * r07W ((y - c) / s)) := by gcongr
      _ = K0 * (r07W ((x - t) / s) * r07W ((y - c) / s) * horizontalCarleson f (point t y)) := by
          rw [hK0]; ring
  have hcoeff : ‖coeff T ψ‖ₑ ≤ ∫⁻ y, ‖T y‖ₑ * ‖ψ y‖ₑ := by
    unfold coeff
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1; ext y; rw [enorm_mul, RCLike.enorm_conj]
  have hchain : ‖coeff T ψ‖ₑ ≤ ENNReal.ofReal (K0 * (2048 * s ^ 2) * lam) := by
    calc ‖coeff T ψ‖ₑ ≤ ∫⁻ y, ‖T y‖ₑ * ‖ψ y‖ₑ := hcoeff
      _ ≤ ∫⁻ y, ∫⁻ t, ENNReal.ofReal K0 * ENNReal.ofReal (r07W ((x - t) / s) *
            r07W ((y - c) / s) * horizontalCarleson f (point t y)) := lintegral_mono hpt
      _ = ENNReal.ofReal K0 * ∫⁻ y, ∫⁻ t, ENNReal.ofReal (r07W ((x - t) / s) *
            r07W ((y - c) / s) * horizontalCarleson f (point t y)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; ext y; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal K0 * (ENNReal.ofReal (2048 * s ^ 2) * ENNReal.ofReal lam) := by
          gcongr
          exact (r07_max2 _ hHCm hHC0 s hs x c y₀ hyc).trans (mul_le_mul_right hmax _)
      _ = ENNReal.ofReal (K0 * (2048 * s ^ 2) * lam) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0nn]
          congr 1; rw [hK0]; ring
  have hreal : ‖coeff T ψ‖ ≤ K0 * (2048 * s ^ 2) * lam := by
    rw [← ofReal_norm] at hchain
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have he2 : e ^ 2 = s⁻¹ := by
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
    exact Real.rpow_neg_one s
  calc ‖coeff T ψ‖ ^ 2 / s ≤ (K0 * (2048 * s ^ 2) * lam) ^ 2 / s := by
        gcongr
    _ = (Ck * A * 2048) ^ 2 * e ^ 2 * s ^ 4 * lam ^ 2 / s₁ ^ 2 / s := by rw [hK0]; ring
    _ = (Ck * A * 2048) ^ 2 * (s / s₁) ^ 2 * lam ^ 2 := by
        rw [he2]; field_simp
    _ ≤ ((Ck * A * 2048) ^ 2 + 1) * (s / s₁) ^ 2 * lam ^ 2 := by
        gcongr; linarith

/-! ### Freezing the remainder frequency: splitting the coefficient difference -/

lemma r07_decomp (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (h1 : ∀ u ∈ Icc (-4) 4, Φ u = 1)
    (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ) (τ τ₁ s₁ : ℝ) (p : Tile) (x : ℝ)
    (hss : p.I.length ≤ s₁) (hτ : |τ - τ₁| ≤ 3 / (4 * s₁)) :
    remainderCoeff Φ φ f τ p x - remainderCoeff Φ φ f τ₁ p x =
      coeff (fun y ↦ horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ) f
        (point x y)) (φ p) +
      coeff (fun y ↦ horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ *
        (Φ (p.I.length * (ξ - τ)) - Φ (p.I.length * (ξ - τ₁)))) f (point x y)) (φ p) := by
  have hs : 0 < p.I.length := pow2_pos _
  have hΦc : Continuous Φ := (hΦ.1 0).continuous
  obtain ⟨BΦ, hBΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
  have hmΦ : ∀ σ' : ℝ, Measurable (fun ξ => Φ (p.I.length * (ξ - σ'))) :=
    fun σ' => (hΦc.comp (by fun_prop)).measurable
  have mL : ∀ σ', Measurable (lowHilbertSymbol Φ p.I.length σ') :=
    fun σ' => (v07_hilbert_meas σ').mul (hmΦ σ')
  have bL : ∀ σ' ξ, ‖lowHilbertSymbol Φ p.I.length σ' ξ‖ ≤ BΦ := by
    intro σ' ξ; unfold lowHilbertSymbol; rw [norm_mul]
    calc _ ≤ 1 * BΦ := mul_le_mul (v07_hilbert_norm _ _) (hBΦ _) (norm_nonneg _) zero_le_one
      _ = BΦ := one_mul _
  have mH : Measurable (fun ξ => hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ) :=
    (v07_hilbert_meas τ).sub (v07_hilbert_meas τ₁)
  have bH : ∀ ξ, ‖hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ‖ ≤ 2 := fun ξ =>
    (norm_sub_le _ _).trans (by linarith [v07_hilbert_norm τ ξ, v07_hilbert_norm τ₁ ξ])
  have mS : Measurable (fun ξ => hilbertSymbol τ ξ *
      (Φ (p.I.length * (ξ - τ)) - Φ (p.I.length * (ξ - τ₁)))) :=
    (v07_hilbert_meas τ).mul ((hmΦ τ).sub (hmΦ τ₁))
  have bS : ∀ ξ, ‖hilbertSymbol τ ξ * (Φ (p.I.length * (ξ - τ)) - Φ (p.I.length * (ξ - τ₁)))‖ ≤
      2 * BΦ := by
    intro ξ; rw [norm_mul]
    calc _ ≤ 1 * (BΦ + BΦ) := mul_le_mul (v07_hilbert_norm _ _)
          ((norm_sub_le _ _).trans (add_le_add (hBΦ _) (hBΦ _))) (norm_nonneg _) zero_le_one
      _ = 2 * BΦ := by ring
  have hpt : ∀ y, horizontalMultiplier (lowHilbertSymbol Φ p.I.length τ) f (point x y) -
      horizontalMultiplier (lowHilbertSymbol Φ p.I.length τ₁) f (point x y) =
      horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ) f (point x y) +
      horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ *
        (Φ (p.I.length * (ξ - τ)) - Φ (p.I.length * (ξ - τ₁)))) f (point x y) := by
    intro y
    rw [← r07_hm_sub f _ _ (mL τ) (mL τ₁) BΦ BΦ (bL τ) (bL τ₁) x y,
      ← r07_hm_add f _ _ mH mS 2 (2 * BΦ) bH bS x y]
    congr 1; funext ξ; exact r07_symbol Φ h1 p.I.length s₁ τ τ₁ ξ hs hss hτ
  have hconj : Integrable (fun y => conj (φ p y)) :=
    (φ p).integrable.norm.mono' ((Complex.continuous_conj.comp (φ p).continuous).aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [RCLike.norm_conj])
  have hint : ∀ (m : ℝ → ℂ), Measurable m → ∀ B, (∀ ξ, ‖m ξ‖ ≤ B) →
      Integrable (fun y => horizontalMultiplier m f (point x y) * conj (φ p y)) := by
    intro m hm B hB
    obtain ⟨K, hK⟩ := r07_hm_bound f m B ((norm_nonneg _).trans (hB 0)) hB
    exact hconj.bdd_mul (r07_hm_cont f m hm B hB x).aestronglyMeasurable (ae_of_all _ fun y => hK x y)
  unfold remainderCoeff coeff
  rw [← integral_sub (hint _ (mL τ) BΦ (bL τ)) (hint _ (mL τ₁) BΦ (bL τ₁)),
    ← integral_add (hint _ mH 2 bH) (hint _ mS (2 * BΦ) bS)]
  congr 1; ext y; rw [← sub_mul, hpt y, add_mul]

lemma r07_pow_add (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    (u + v) ^ n ≤ 2 ^ n * (u ^ n + v ^ n) := by
  have h1 : u + v ≤ 2 * max u v := by
    linarith [le_max_left u v, le_max_right u v]
  calc (u + v) ^ n ≤ (2 * max u v) ^ n := pow_le_pow_left₀ (by linarith) h1 n
    _ = 2 ^ n * (max u v) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (u ^ n + v ^ n) := by
        gcongr
        rcases le_total u v with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg hu n]
        · rw [max_eq_left h]; linarith [pow_nonneg hv n]

lemma r08_length_pos (I : Cell) : 0 < I.length := pow2_pos I.k

lemma r08_center (I : Cell) {x : ℝ} (hx : x ∈ I.set) : |x - I.center| ≤ I.length / 2 := by
  simp only [Cell.set, Set.mem_Ico] at hx
  unfold Cell.center
  rw [abs_le]; constructor <;> linarith

lemma r08_weight_le {s x y c : ℝ} (hs : 0 < s) (hxc : |x - c| ≤ s / 2) :
    1 / (s * (1 + |x - y| / s)^10) ≤ 2^10 / (s * (1 + |c - y| / s)^10) := by
  have h1 : |c - y| ≤ s / 2 + |x - y| := by
    calc |c - y| = |(c - x) + (x - y)| := by ring_nf
      _ ≤ |c - x| + |x - y| := abs_add_le _ _
      _ ≤ s / 2 + |x - y| := by rw [abs_sub_comm]; linarith
  have hb : 0 ≤ |x - y| / s := by positivity
  have hb' : 0 ≤ |c - y| / s := by positivity
  have h2 : 1 + |c - y| / s ≤ 2 * (1 + |x - y| / s) := by
    have : |c - y| / s ≤ 1 / 2 + |x - y| / s := by
      rw [div_le_iff₀ hs]; nlinarith [div_mul_cancel₀ |x - y| hs.ne']
    linarith
  have h3 : (1 + |c - y| / s)^10 ≤ 2^10 * (1 + |x - y| / s)^10 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h2 10
  have ha : 0 < (1 + |x - y| / s)^10 := by positivity
  have hc : 0 < (1 + |c - y| / s)^10 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Distinct same-scale, same-grid cells: the decaying weights sum to an absolute constant. -/
lemma r08_lattice_sum {α : Type*} (T : Finset α) (g : α → Cell) (k : ℤ) (r : Fin 3) (y : ℝ)
    (hT : ∀ a ∈ T, (g a).k = k ∧ (g a).grid = r) (hinj : Set.InjOn g T) :
    (∑ a ∈ T, 1 / (1 + |(g a).center - y| / pow2 k)^10) ≤
      4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2 := by
  set s := pow2 k with hs
  have hs0 : 0 < s := pow2_pos k
  set u : ℝ := y / s - (-1 : ℝ) ^ k * ((r : ℕ) : ℝ) / 3 - 1 / 2 with hu
  have hcen : ∀ a ∈ T, |(g a).center - y| / s = |((g a).index : ℝ) - u| := by
    intro a ha
    obtain ⟨hk, hr⟩ := hT a ha
    have : (g a).center - y = s * (((g a).index : ℝ) - u) := by
      simp only [Cell.center, Cell.left, Cell.length, hk, hr, hu, ← hs]
      field_simp
      ring
    rw [this, abs_mul, abs_of_pos hs0]; field_simp
  set m : α → ℤ := fun a ↦ (g a).index - ⌊u⌋ with hm
  have hterm : ∀ a ∈ T, 1 / (1 + |(g a).center - y| / s)^10 ≤
      4 * (1 / (|((m a : ℤ) : ℝ)| + 1)^2) := by
    intro a ha
    rw [hcen a ha]
    set t := |((g a).index : ℝ) - u|
    have ht : 0 ≤ t := abs_nonneg _
    have hmt : |((m a : ℤ) : ℝ)| ≤ t + 1 := by
      simp only [hm, Int.cast_sub]
      have h1 := Int.floor_le u
      have h2 := Int.lt_floor_add_one u
      calc |((g a).index : ℝ) - ⌊u⌋| = |(((g a).index : ℝ) - u) + (u - ⌊u⌋)| := by ring_nf
        _ ≤ |((g a).index : ℝ) - u| + |u - ⌊u⌋| := abs_add_le _ _
        _ ≤ t + 1 := by
          have : |u - ⌊u⌋| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          linarith
    have hm0 : 0 ≤ |((m a : ℤ) : ℝ)| := abs_nonneg _
    have hA : 1 / (1 + t)^10 ≤ 1 / (1 + t)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have hB : 1 / (1 + t)^2 ≤ 4 * (1 / (|((m a : ℤ) : ℝ)| + 1)^2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hminj : Set.InjOn m T := by
    intro a ha b hb hab
    apply hinj ha hb
    have hi : (g a).index = (g b).index := by simpa [hm] using hab
    obtain ⟨hka, hra⟩ := hT a ha
    obtain ⟨hkb, hrb⟩ := hT b hb
    cases hga : g a; cases hgb : g b
    rw [hga] at hi hka hra; rw [hgb] at hi hkb hrb
    simp_all
  have hsum : Summable (fun n : ℤ ↦ 1 / (|(n:ℝ)| + 1)^2) := w04c_b09_summable_int
  calc (∑ a ∈ T, 1 / (1 + |(g a).center - y| / s)^10)
      ≤ ∑ a ∈ T, 4 * (1 / (|((m a : ℤ) : ℝ)| + 1)^2) := Finset.sum_le_sum hterm
    _ = 4 * ∑ n ∈ T.image m, 1 / (|(n:ℝ)| + 1)^2 := by
        rw [← Finset.mul_sum, Finset.sum_image hminj]
    _ ≤ 4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2 := by
        gcongr
        exact hsum.sum_le_tsum _ (fun _ _ ↦ by positivity)

lemma r08_bdd_int {g h : ℝ → ℝ} {M : ℝ} (hg : Integrable g) (hh : Continuous h)
    (hb : ∀ y, 0 ≤ h y ∧ h y ≤ M) : Integrable (fun y ↦ g y * h y) :=
  hg.mul_bdd hh.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]; exact (hb y).2)

lemma r08_weight_cont (s a b : ℝ) (hs : 0 < s) :
    Continuous (fun y : ℝ ↦ a / (s * (1 + |b - y| / s)^10)) := by
  apply Continuous.div continuous_const (by fun_prop)
  intro y; positivity

lemma r08_weight_bdd (s a b : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (y : ℝ) :
    0 ≤ a / (s * (1 + |b - y| / s)^10) ∧ a / (s * (1 + |b - y| / s)^10) ≤ a / s := by
  refine ⟨by positivity, ?_⟩
  apply div_le_div_of_nonneg_left ha hs
  have h0 : 0 ≤ |b - y| / s := by positivity
  have : 1 ≤ (1 + |b - y| / s)^10 := one_le_pow₀ (by linarith)
  exact le_mul_of_one_le_right hs.le this

lemma o02_char_eq (a y : ℝ) :
    character (a * y) = Complex.exp ((2 * Real.pi * a * Complex.I) * (y : ℂ)) := by
  unfold character; congr 1; push_cast; ring

lemma o02_char_contDiff (a : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => character (a * y)) := by
  simp_rw [o02_char_eq]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma o02_char_hasDeriv (a y : ℝ) :
    HasDerivAt (fun y : ℝ => character (a * y))
      ((2 * Real.pi * a * Complex.I) * character (a * y)) y := by
  simp_rw [o02_char_eq]
  have h1 : HasDerivAt (fun y : ℝ => (2 * Real.pi * a * Complex.I) * (y : ℂ))
      ((2 * Real.pi * a * Complex.I) * 1) y :=
    ((hasDerivAt_id y).ofReal_comp).const_mul _
  rw [mul_one] at h1
  exact h1.cexp.congr_deriv (mul_comm _ _)

lemma o02_iter_char (a : ℝ) (i : ℕ) :
    iteratedDeriv i (fun y : ℝ => character (a * y)) =
      fun y => (2 * Real.pi * a * Complex.I) ^ i * character (a * y) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    rw [((o02_char_hasDeriv a y).const_mul ((2 * Real.pi * a * Complex.I) ^ n)).deriv]
    ring

lemma o02_norm_iter_char (a : ℝ) (i : ℕ) (y : ℝ) :
    ‖iteratedDeriv i (fun y : ℝ => character (a * y)) y‖ = (2 * Real.pi * |a|) ^ i := by
  rw [o02_iter_char, norm_mul, norm_character, mul_one, norm_pow]
  congr 1
  rw [norm_mul, Complex.norm_I, mul_one,
    show (2 * (Real.pi : ℂ) * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

lemma o02_mod_exists (a : ℝ) (g : SchwartzMap ℝ ℂ) :
    ∃ h : SchwartzMap ℝ ℂ, ∀ y, h y = character (a * y) * g y := by
  have htg : (fun y : ℝ => character (a * y)).HasTemperateGrowth := by
    have e : (fun y : ℝ => character (a * y)) =
        (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ (fun y : ℝ => 2 * Real.pi * a * y) := by
      funext y; simp only [Function.comp_apply, character]; push_cast; ring_nf
    rw [e]
    have hl : (fun y : ℝ => 2 * Real.pi * a * y).HasTemperateGrowth := by
      have : (fun y : ℝ => 2 * Real.pi * a * y) =
          ((2 * Real.pi * a) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
        funext y; simp
      rw [this]; exact ContinuousLinearMap.hasTemperateGrowth _
    exact Complex.hasTemperateGrowth_exp_mul_I.comp hl
  exact ⟨SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => character (a * y)) g, fun y => by
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]⟩

/-- Modulated Schwartz function `y ↦ e(a y) g(y)`. -/
def o02Mod (a : ℝ) (g : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ := (o02_mod_exists a g).choose

lemma o02Mod_apply (a : ℝ) (g : SchwartzMap ℝ ℂ) (y : ℝ) :
    o02Mod a g y = character (a * y) * g y := (o02_mod_exists a g).choose_spec y

lemma o02_fourier_mod (a : ℝ) (g : ℝ → ℂ) (ψ : ℝ → ℂ) (hψ : ∀ y, ψ y = character (a * y) * g y)
    (ξ : ℝ) : fourier1 ψ ξ = fourier1 g (ξ - a) := by
  unfold fourier1
  congr 1; funext y
  rw [hψ, mul_assoc, mul_comm (character (a * y)), mul_assoc, ← character_add]
  congr 2; ring

lemma o02_adapted_mod (A D : ℝ) (I : Cell) (L ω : ℝ) (φ ψ : SchwartzMap ℝ ℂ)
    (hφ : Adapted1 A I L φ) (hψ : ∀ y, ψ y = character (-ω * y) * φ y)
    (hD : |L - ω| * I.length ≤ D) (hA : 0 ≤ A) :
    Adapted1 (A * (1 + 2 * Real.pi * D) ^ 40) I 0 ψ := by
  intro r hr x
  have hlen : 0 < I.length := pow2_pos I.k
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  set a := L - ω with ha
  set g : ℝ → ℂ := modulation (-L) φ with hg
  have hmod0 : modulation (-0) (ψ : ℝ → ℂ) = fun y => character (a * y) * g y := by
    funext y
    simp only [modulation, neg_zero, zero_mul]
    rw [show character 0 = 1 by simp [character], one_mul, hψ, hg]
    simp only [modulation]
    rw [← mul_assoc, ← character_add]
    congr 2; ring
  rw [hmod0]
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    simp only [hg]
    exact (o02_char_contDiff (-L)).mul (φ.smooth ⊤)
  have hes := o02_char_contDiff a
  set W := (1 + |x - I.center| / I.length) ^ (-(40 : ℤ)) with hW
  have hW0 : 0 ≤ W := by positivity
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le hes hgs x (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => character (a * y)) x‖ *
        ‖iteratedFDeriv ℝ (r - i) g x‖ ≤
      (r.choose i : ℝ) * D ^ i * (2 * Real.pi) ^ i * (A * I.length ^ (-(1/2:ℝ) - r) * W) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      o02_norm_iter_char]
    have h2 := hφ (r - i) (by omega) x
    have hgdef : iteratedDeriv (r - i) g x = iteratedDeriv (r - i) (modulation (-L) φ) x := rfl
    rw [hgdef]
    have hpow : I.length ^ (-(1/2:ℝ) - ((r - i : ℕ) : ℝ)) =
        I.length ^ (-(1/2:ℝ) - r) * I.length ^ i := by
      rw [← Real.rpow_natCast I.length i, ← Real.rpow_add hlen]
      congr 1; push_cast [hir]; ring
    rw [hpow] at h2
    have hai : (|a| * I.length) ^ i ≤ D ^ i :=
      pow_le_pow_left₀ (by positivity) hD i
    have hc0 : (0:ℝ) ≤ r.choose i := by positivity
    calc (r.choose i : ℝ) * (2 * Real.pi * |a|) ^ i *
          ‖iteratedDeriv (r - i) (modulation (-L) (φ : ℝ → ℂ)) x‖
        ≤ (r.choose i : ℝ) * (2 * Real.pi * |a|) ^ i *
          (A * (I.length ^ (-(1/2:ℝ) - r) * I.length ^ i) * W) := by
          gcongr
      _ = (r.choose i : ℝ) * (|a| * I.length) ^ i * (2 * Real.pi) ^ i *
          (A * I.length ^ (-(1/2:ℝ) - r) * W) := by ring
      _ ≤ (r.choose i : ℝ) * D ^ i * (2 * Real.pi) ^ i *
          (A * I.length ^ (-(1/2:ℝ) - r) * W) := by
          gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * D ^ i * (2 * Real.pi) ^ i =
      (1 + 2 * Real.pi * D) ^ r := by
    rw [add_comm (1:ℝ), add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, mul_pow]; ring
  rw [hsum]
  have h1 : (1 + 2 * Real.pi * D) ^ r ≤ (1 + 2 * Real.pi * D) ^ 40 :=
    pow_le_pow_right₀ (by nlinarith [Real.pi_pos]) hr
  have h3 : 0 ≤ A * I.length ^ (-(1/2:ℝ) - r) * W := by positivity
  calc (1 + 2 * Real.pi * D) ^ r * (A * I.length ^ (-(1/2:ℝ) - r) * W)
      ≤ (1 + 2 * Real.pi * D) ^ 40 * (A * I.length ^ (-(1/2:ℝ) - r) * W) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ = A * (1 + 2 * Real.pi * D) ^ 40 * I.length ^ (-(1/2:ℝ) - r) * W := by ring

/-! ### Coefficient identities -/

lemma o02_H_int (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hmb : ∀ t, ‖m t‖ ≤ B) :
    Integrable (fun p : ℝ × ℝ ↦ m p.1 * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) :=
  w08_bdd_int _ (w08_F2_int f) _ (hm.comp measurable_fst).aestronglyMeasurable B
    (fun p ↦ hmb p.1)

lemma o02_hm_eq (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hmb : ∀ t, ‖m t‖ ≤ B) (x y : ℝ) :
    horizontalMultiplier m f (point x y) =
      w08G (fun p ↦ m p.1 * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) x y := by
  rw [w08_iter _ (o02_H_int f m hm B hmb)]
  unfold horizontalMultiplier multiplier1 inverse1
  simp only [w08_point0, w08_point1]
  congr 1; ext ξ
  rw [w08_slice, ← integral_const_mul]
  congr 2; ext b; ring

lemma o02_coeff_hm (f : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ) (m : ℝ → ℂ)
    (hm : Measurable m) (B : ℝ) (hmb : ∀ t, ‖m t‖ ≤ B) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier m f (point x y)) φ0 =
      w08T φ0 (fun p ↦ m p.1 * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) x := by
  unfold coeff
  simp_rw [o02_hm_eq f m hm B hmb x]
  exact w08_pair φ0 φ0.integrable _ (o02_H_int f m hm B hmb) x

lemma o02_fourier_PhiV {Φ : ℝ → ℂ} {S : Set ℝ} (hΦ : smoothCompact Φ S) (t : ℝ) :
    fourier1 ((𝓕⁻ (hΦ.2.1.toSchwartzMap (contDiff_infty.mpr hΦ.1)) : SchwartzMap ℝ ℂ) :
      ℝ → ℂ) t = Φ t := by
  rw [w08_fourier1_eq, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rfl

lemma o02_rc_eq (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) (ΦV : SchwartzMap ℝ ℂ)
    (hΦV : ∀ t, fourier1 ΦV t = Φ t) (f : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ)
    (s τ : ℝ) (hs : 0 < s) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier (lowHilbertSymbol Φ s τ) f (point x y)) φ0 =
      coeff (fun y ↦ horizontalConvolution (modulation τ (dilation s ΦV))
        (multiplierL2 (fun ξ : Plane ↦ hilbertSymbol τ (ξ 0)) (asL2 (f : Plane → ℂ)) :
          Plane → ℂ) (point x y)) φ0 := by
  have hΦc : Continuous Φ := by simpa using (hΦ.1 0).continuous
  obtain ⟨BΦ, hBΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
  have hmm : Measurable (lowHilbertSymbol Φ s τ) := (w08_hilb_meas τ).mul
    (hΦc.measurable.comp (measurable_const.mul (measurable_id.sub_const τ)))
  have hmb : ∀ ξ, ‖lowHilbertSymbol Φ s τ ξ‖ ≤ BΦ := fun ξ => by
    show ‖hilbertSymbol τ ξ * Φ (s * (ξ - τ))‖ ≤ BΦ
    rw [norm_mul]
    calc ‖hilbertSymbol τ ξ‖ * ‖Φ (s * (ξ - τ))‖ ≤ 1 * BΦ :=
          mul_le_mul (w08_hilb_bound τ ξ) (hBΦ _) (norm_nonneg _) zero_le_one
      _ = BΦ := one_mul _
  have hM : Measurable (fun ξ : Plane ↦ hilbertSymbol τ (ξ 0)) :=
    (w08_hilb_meas τ).comp (by fun_prop)
  have hMb : ∀ v : Plane, ‖hilbertSymbol τ (v 0)‖ ≤ 1 := fun v => w08_hilb_bound τ _
  rw [o02_coeff_hm f φ0 _ hmm BΦ hmb x, w08_T3 f φ0 _ hM hMb _ (w08_K_int ΦV s hs τ) x]
  unfold w08T
  congr 1; funext q
  dsimp only
  rw [w08_fourier_K _ s hs, hΦV]
  simp only [w08_point0, lowHilbertSymbol]
  ring

lemma o02_kernel (u : Plane → ℂ) (hu : MemLp u 2 volume)
    (τ ω s : ℝ) (hs : 0 < s) (Ψ φ0 ψ : SchwartzMap ℝ ℂ)
    (hψ : ∀ y, ψ y = character (-ω * y) * φ0 y) (z : Plane) :
    ∫ y, (((s ^ (-(1/2:ℝ)) : ℝ) : ℂ) * dilation s Ψ (z 0 - y 0) * conj (ψ (y 1))) *
        (character (-(τ * y 0 + ω * y 1)) * u y) =
      ((s ^ (-(1/2:ℝ)) : ℝ) : ℂ) * character (-(τ * z 0)) *
        coeff (fun y ↦ horizontalConvolution (modulation τ (dilation s Ψ)) u (point (z 0) y))
          φ0 := by
  set c : ℂ := ((s ^ (-(1/2:ℝ)) : ℝ) : ℂ) with hc
  set G : Plane → ℂ := fun y => (c * dilation s Ψ (z 0 - y 0) * conj (ψ (y 1))) *
    (character (-(τ * y 0 + ω * y 1)) * u y) with hG
  have hu' : MemLp (u ∘ w08P) 2 volume := hu.comp_measurePreserving w08_P_mp
  have h1 : Continuous (fun q : ℝ × ℝ => dilation s Ψ (z 0 - q.1)) := by
    unfold dilation; exact continuous_const.mul (Ψ.continuous.comp (by fun_prop))
  have h2 : Continuous (fun q : ℝ × ℝ => conj (ψ q.2)) :=
    Complex.continuous_conj.comp (ψ.continuous.comp continuous_snd)
  have h3 : Continuous (fun q : ℝ × ℝ => character (-(τ * q.1 + ω * q.2))) :=
    continuous_character.comp (by fun_prop)
  have hΨ2 : Integrable (fun t => ‖Ψ t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm Ψ.continuous.aestronglyMeasurable).mp (Ψ.memLp 2)
  have hψ2 : Integrable (fun t => ‖ψ t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm ψ.continuous.aestronglyMeasurable).mp (ψ.memLp 2)
  have hd2 : Integrable (fun a => ‖dilation s Ψ (z 0 - a)‖ ^ 2) := by
    have e : (fun a => ‖dilation s Ψ (z 0 - a)‖ ^ 2) =
        fun a => ‖(s⁻¹ : ℂ)‖ ^ 2 * ‖Ψ ((z 0 - a) / s)‖ ^ 2 := by
      funext a; unfold dilation; rw [norm_mul, mul_pow]
    rw [e]
    exact ((hΨ2.comp_div hs.ne').comp_sub_left (z 0)).const_mul _
  have hu2 : Integrable (fun q : ℝ × ℝ => ‖u (w08P q)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu'.aestronglyMeasurable).mp hu'
  have hk2 : Integrable (fun q : ℝ × ℝ => ‖dilation s Ψ (z 0 - q.1)‖ ^ 2 * ‖ψ q.2‖ ^ 2)
      volume := by
    rw [Measure.volume_eq_prod]; exact hd2.mul_prod hψ2
  have hc0 : 0 ≤ s ^ (-(1/2:ℝ)) := Real.rpow_nonneg hs.le _
  have hGi : Integrable (fun q : ℝ × ℝ => G (point q.1 q.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Integrable.mono' ((hk2.add hu2).const_mul (s ^ (-(1/2:ℝ)))) ?_
      (ae_of_all _ fun q => ?_)
    · exact (((continuous_const.mul h1).mul h2).aestronglyMeasurable).mul
        (h3.aestronglyMeasurable.mul hu'.aestronglyMeasurable)
    · simp only [G, w08_point0, w08_point1]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_character, one_mul, hc, Complex.norm_real,
        Real.norm_of_nonneg hc0, RCLike.norm_conj]
      have hx := norm_nonneg (dilation s Ψ (z 0 - q.1))
      have hy := norm_nonneg (ψ q.2)
      have hw := norm_nonneg (u (point q.1 q.2))
      have hpq : u (point q.1 q.2) = u (w08P q) := rfl
      rw [hpq] at hw ⊢
      have key : ‖dilation s Ψ (z 0 - q.1)‖ * ‖ψ q.2‖ * ‖u (w08P q)‖ ≤
          ‖dilation s Ψ (z 0 - q.1)‖ ^ 2 * ‖ψ q.2‖ ^ 2 + ‖u (w08P q)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖dilation s Ψ (z 0 - q.1)‖ * ‖ψ q.2‖ - ‖u (w08P q)‖),
          mul_nonneg hx hy]
      calc s ^ (-(1/2:ℝ)) * ‖dilation s Ψ (z 0 - q.1)‖ * ‖ψ q.2‖ * ‖u (w08P q)‖
          = s ^ (-(1/2:ℝ)) * (‖dilation s Ψ (z 0 - q.1)‖ * ‖ψ q.2‖ * ‖u (w08P q)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key hc0
  have hpt : ∀ a b : ℝ, G (point a b) =
      (c * character (-(τ * z 0)) * conj (φ0 b)) *
        (modulation τ (dilation s Ψ) (z 0 - a) * u (point a b)) := by
    intro a b
    simp only [G, w08_point0, w08_point1, hψ, map_mul, modulation]
    have e1 : conj (character (-ω * b)) = character (ω * b) := by
      rw [show -ω * b = -(ω * b) by ring, w08_char_neg, Complex.conj_conj]
    have e2 : character (ω * b) * character (-(τ * a + ω * b)) =
        character (-(τ * z 0)) * character (τ * (z 0 - a)) := by
      rw [← character_add, ← character_add]; congr 1; ring
    rw [e1]
    linear_combination (c * dilation s Ψ (z 0 - a) * conj (φ0 b) * u (point a b)) * e2
  calc ∫ y, G y = ∫ q : ℝ × ℝ, G (w08P q) := (w08_P_mp.integral_comp' G).symm
    _ = ∫ q : ℝ × ℝ, G (point q.1 q.2) := rfl
    _ = ∫ b, ∫ a, G (point a b) := by
        rw [Measure.volume_eq_prod]; exact integral_prod_symm _ hGi
    _ = ∫ b, (c * character (-(τ * z 0))) *
          (horizontalConvolution (modulation τ (dilation s Ψ)) u (point (z 0) b) *
            conj (φ0 b)) := by
        congr 1; funext b
        simp_rw [hpt]
        rw [integral_const_mul]
        unfold horizontalConvolution convolution
        simp only [w08_point0, w08_point1]
        ring
    _ = _ := by rw [integral_const_mul]; rfl

/-! ### Definitions -/

lemma o02_hm_bound (f : SchwartzMap Plane ℂ) :
    ∃ B, ∀ τ z, ‖horizontalMultiplier (hilbertSymbol τ) f z‖ ≤ B := by
  refine ⟨∫ p : ℝ × ℝ, ‖𝓕 (f : Plane → ℂ) (point p.1 p.2)‖, fun τ z => ?_⟩
  have hz : z = point (w08P.symm z).1 (w08P.symm z).2 := by
    rw [← w08_P_apply]; simp
  rw [hz, o02_hm_eq f _ (w08_hilb_meas τ) 1 (w08_hilb_bound τ)]
  unfold w08G
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (w08_F2_int f).norm (ae_of_all _ fun p => ?_))
  simp only [norm_mul, norm_character, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (w08_hilb_bound τ _)

lemma o02_hc_ge (f : SchwartzMap Plane ℂ) (τ : ℝ) (z : Plane) :
    ‖horizontalMultiplier (hilbertSymbol τ) f z‖ ≤ horizontalCarleson f z := by
  obtain ⟨B, hB⟩ := o02_hm_bound f
  have hle : (⨆ τ' : ℝ, ENNReal.ofReal ‖horizontalMultiplier (hilbertSymbol τ') f z‖) ≤
      ENNReal.ofReal B :=
    iSup_le fun τ' => ENNReal.ofReal_le_ofReal (hB τ' z)
  unfold horizontalCarleson
  rw [← ENNReal.toReal_ofReal (norm_nonneg (horizontalMultiplier (hilbertSymbol τ) f z))]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
    (le_iSup (fun τ' => ENNReal.ofReal ‖horizontalMultiplier (hilbertSymbol τ') (⇑f) z‖) τ)

lemma o02_u_ae (f : SchwartzMap Plane ℂ) (τ : ℝ) :
    ∀ᵐ z, (multiplierL2 (fun ξ : Plane ↦ hilbertSymbol τ (ξ 0)) (asL2 (f : Plane → ℂ)) :
      Plane → ℂ) z = horizontalMultiplier (hilbertSymbol τ) f z := by
  have hM : Measurable (fun ξ : Plane ↦ hilbertSymbol τ (ξ 0)) :=
    (w08_hilb_meas τ).comp (by fun_prop)
  have h := w08_L2_mult f _ hM (fun v => w08_hilb_bound τ _)
  have h2 := (MeasurePreserving.symm w08P w08_P_mp).quasiMeasurePreserving.ae h
  filter_upwards [h2] with z hz
  have hz' : z = point (w08P.symm z).1 (w08P.symm z).2 := by
    rw [← w08_P_apply]; simp
  rw [hz', hz, o02_hm_eq f _ (w08_hilb_meas τ) 1 (w08_hilb_bound τ)]
  simp only [w08_point0]

lemma o02_realCoeff_ge {d : ℕ} (K : KernelFamily d) (Q : Cube d) (v : X d → ℂ) (B : ℝ)
    (hB : ∀ z ∈ K.eligible Q, ‖∫ y, K.kernel Q z y * v y‖ ≤ B) (z : X d)
    (hz : z ∈ K.eligible Q) :
    ‖∫ y, K.kernel Q z y * v y‖ ≤ K.realCoeff Q v := by
  unfold KernelFamily.realCoeff KernelFamily.coefficient
  have hle : (⨆ z ∈ K.eligible Q, ENNReal.ofReal ‖∫ y, K.kernel Q z y * v y‖) ≤
      ENNReal.ofReal B :=
    iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (hB z hz)
  rw [← ENNReal.toReal_ofReal (norm_nonneg (∫ y, K.kernel Q z y * v y))]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
    (le_iSup₂ (f := fun z (_ : z ∈ K.eligible Q) =>
      ENNReal.ofReal ‖∫ y, K.kernel Q z y * v y‖) z hz)

/-! ### Tile and cell geometry -/

lemma o02_cell_eq_of_mem {J J' : Cell} (hk : J.k = J'.k) (hg : J.grid = J'.grid) {x : ℝ}
    (hx : x ∈ J.set) (hx' : x ∈ J'.set) : J = J' := by
  obtain ⟨k, n, r⟩ := J
  obtain ⟨k', n', r'⟩ := J'
  simp only at hk hg
  subst hk; subst hg
  rw [Cell.index_unique k r x n n' hx hx']

lemma o02_cell_ext {J J' : Cell} (hk : J.k = J'.k) (hi : J.index = J'.index)
    (hg : J.grid = J'.grid) : J = J' := by
  cases J; cases J'; simp_all

lemma o02_center_mem_dilate (ω : Cell) (a : ℝ) (ha : 0 < a) : ω.center ∈ ω.dilate a := by
  have h := pow2_pos ω.k
  have : 0 < a * ω.length / 2 := by unfold Cell.length; positivity
  simp only [Cell.dilate, mem_Ico]
  constructor <;> linarith

lemma o02_k_le {J J' : Cell} (h : J.set ⊆ J'.set) : J.k ≤ J'.k := by
  have hl := pow2_pos J.k
  rw [Cell.set_eq, Cell.set_eq, Set.Ico_subset_Ico_iff (by linarith)] at h
  have : pow2 J.k ≤ pow2 J'.k := by linarith [h.1, h.2]
  unfold pow2 at this
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this

lemma o02_cellAt_sub (I : Cell) (k : ℤ) (hk : k ≤ I.k) (x : ℝ) (hx : x ∈ I.set) :
    (cellAt I.grid k x).set ⊆ I.set := by
  rcases Cell.nested_aux (cellAt I.grid k x) I rfl hk with h | h
  · exact absurd hx (Set.disjoint_left.mp h (f01_mem_cellAt _ _ _))
  · exact h

lemma o02_index_bound (r : Fin 3) (k : ℤ) (hk : 0 ≤ k) (x : ℝ) :
    |((cellAt r k x).index : ℝ)| ≤ |x| + 2 := by
  have hp : 1 ≤ pow2 k := by unfold pow2; exact one_le_zpow₀ (by norm_num) hk
  have hp0 : 0 < pow2 k := by linarith
  set t := x / pow2 k - (-1 : ℝ) ^ k * ((r : ℕ) : ℝ) / 3 with ht
  have hidx : (cellAt r k x).index = ⌊t⌋ := rfl
  have h1 : |x / pow2 k| ≤ |x| := by
    rw [abs_div, abs_of_pos hp0]; exact div_le_self (abs_nonneg _) hp
  have hr : ((r : ℕ) : ℝ) ≤ 2 := by
    have := r.isLt; exact_mod_cast (by omega : (r : ℕ) ≤ 2)
  have hr0 : (0:ℝ) ≤ ((r : ℕ) : ℝ) := by positivity
  have h2 : |(-1 : ℝ) ^ k * ((r : ℕ) : ℝ) / 3| ≤ 1 := by
    rw [neg_one_zpow_eq_gridSign]; unfold gridSign
    split_ifs <;> · rw [abs_le]; constructor <;> push_cast <;> linarith
  have h3 : |t| ≤ |x| + 1 := by
    rw [ht]; exact (abs_sub _ _).trans (by linarith)
  rw [hidx, abs_le] at *
  have f1 := Int.floor_le t
  have f2 := Int.lt_floor_add_one t
  constructor <;> linarith [h3.1, h3.2]

/-! ### Frequency localization of the demodulated packets -/

lemma o02_left_grid0 (J : Cell) (h : J.grid = 0) : J.left = J.length * J.index := by
  simp [Cell.left, h]

/-! ### Coefficient bounds -/

lemma o02_low_props (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) :
    ∃ B, ∀ s τ, Measurable (lowHilbertSymbol Φ s τ) ∧ ∀ ξ, ‖lowHilbertSymbol Φ s τ ξ‖ ≤ B := by
  have hΦc : Continuous Φ := by simpa using (hΦ.1 0).continuous
  obtain ⟨BΦ, hBΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
  refine ⟨BΦ, fun s τ => ⟨(w08_hilb_meas τ).mul
    (hΦc.measurable.comp (measurable_const.mul (measurable_id.sub_const τ))), fun ξ => ?_⟩⟩
  show ‖hilbertSymbol τ ξ * Φ (s * (ξ - τ))‖ ≤ BΦ
  rw [norm_mul]
  calc ‖hilbertSymbol τ ξ‖ * ‖Φ (s * (ξ - τ))‖ ≤ 1 * BΦ :=
        mul_le_mul (w08_hilb_bound τ ξ) (hBΦ _) (norm_nonneg _) zero_le_one
    _ = BΦ := one_mul _

lemma o02_w08T_bound (φ0 : SchwartzMap ℝ ℂ) (H : ℝ × ℝ → ℂ) (hH : Integrable H) (x : ℝ) :
    ‖w08T φ0 H x‖ ≤ (∫ q, ‖H q‖) * ∫ t, ‖φ0 t‖ := by
  unfold w08T
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hH.norm.mul_const _)
    (ae_of_all _ fun q => ?_)
  simp only [norm_mul, RCLike.norm_conj, norm_character, mul_one]
  exact mul_le_mul_of_nonneg_left ((w08_khat φ0 φ0.integrable).2 q.2) (norm_nonneg _)

lemma o02_rc_bound (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) (f : SchwartzMap Plane ℂ)
    (φ0 : SchwartzMap ℝ ℂ) (s τ : ℝ) :
    ∃ B, ∀ x, ‖coeff (fun y ↦ horizontalMultiplier (lowHilbertSymbol Φ s τ) f (point x y)) φ0‖
      ≤ B := by
  obtain ⟨BΦ, hB⟩ := o02_low_props Φ hΦ
  obtain ⟨hm, hmb⟩ := hB s τ
  exact ⟨_, fun x => by
    rw [o02_coeff_hm f φ0 _ hm BΦ hmb x]
    exact o02_w08T_bound φ0 _ (o02_H_int f _ hm BΦ hmb) x⟩

/-! ### From the plane integral to iterated integrals -/

lemma o02_compare (I J : Cell) (R : Cube 2)
    (hR : ∀ x y, point x y ∈ R.set ↔ x ∈ I.set ∧ y ∈ J.set)
    (S : ℝ → ℝ → ℝ) (T : Plane → ℝ) (hS0 : ∀ x y, 0 ≤ S x y)
    (hT : ∀ x ∈ I.set, ∀ y ∈ J.set, S x y ≤ T (point x y)) (hTm : Measurable T)
    (M : ℝ) (hTb : ∀ z, |T z| ≤ M) (n : ℕ) :
    ∫ x in I.set, ∫ y in J.set, S x y ^ n ≤ ∫ z in R.set, T z ^ n := by
  have hpre : w08P ⁻¹' R.set = I.set ×ˢ J.set := by
    ext q; simp only [mem_preimage, w08_P_apply, hR, mem_prod]
  have hRHS : ∫ z in R.set, T z ^ n = ∫ q in I.set ×ˢ J.set, T (point q.1 q.2) ^ n := by
    have := w08_P_mp.setIntegral_preimage_emb w08P.measurableEmbedding (fun z => T z ^ n) R.set
    rw [hpre] at this
    exact this.symm
  have : IsFiniteMeasure (volume.restrict I.set) := by rw [Cell.set_eq]; infer_instance
  have : IsFiniteMeasure (volume.restrict J.set) := by rw [Cell.set_eq]; infer_instance
  have hIm : MeasurableSet I.set := by rw [Cell.set_eq]; exact measurableSet_Ico
  have hJm : MeasurableSet J.set := by rw [Cell.set_eq]; exact measurableSet_Ico
  rw [hRHS, Measure.volume_eq_prod, ← Measure.prod_restrict]
  set g : ℝ × ℝ → ℝ := fun q => T (point q.1 q.2) ^ n with hg
  have hgm : Measurable g := (hTm.comp w08P.measurable).pow_const n
  have hgb : ∀ q, ‖g q‖ ≤ M ^ n := fun q => by
    simp only [g, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hTb _) n
  have hgi : Integrable g ((volume.restrict I.set).prod (volume.restrict J.set)) :=
    Integrable.of_bound hgm.aestronglyMeasurable (M ^ n) (ae_of_all _ hgb)
  rw [integral_prod g hgi]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun y =>
    pow_nonneg (hS0 x y) n) hgi.integral_prod_left ?_
  refine (ae_restrict_iff' hIm).mpr (ae_of_all _ fun x hx => ?_)
  refine integral_mono_of_nonneg (ae_of_all _ fun y => pow_nonneg (hS0 x y) n) ?_ ?_
  · exact Integrable.of_bound ((hgm.comp measurable_prodMk_left).aestronglyMeasurable) (M ^ n)
      (ae_of_all _ fun y => hgb (x, y))
  · refine (ae_restrict_iff' hJm).mpr (ae_of_all _ fun y hy => ?_)
    exact pow_le_pow_left₀ (hS0 x y) (hT x hx y hy) n

lemma o02_final_arith (C₁ lam V : ℝ) (m : ℕ) (hC₁ : 0 < C₁) (hm : 2 ≤ m) (hV : 0 ≤ V) :
    ((m-1).factorial : ℝ) * (C₁ * lam ^ 2) ^ (m-1) * V ≤ ((C₁ + 1) * m * lam) ^ (2 * (m-1)) * V := by
  have hfac : ((m-1).factorial : ℝ) ≤ (m:ℝ) ^ (m-1) := by
    have hn : (m-1).factorial ≤ m ^ (m-1) :=
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le m 1) _)
    rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hn
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hbase : (m:ℝ) * (C₁ * lam ^ 2) ≤ ((C₁ + 1) * m * lam) ^ 2 := by
    have a : (m:ℝ) ≤ (m:ℝ) ^ 2 := by nlinarith
    have b : C₁ ≤ (C₁ + 1) ^ 2 := by nlinarith
    have h1 : (m:ℝ) * C₁ ≤ (m:ℝ) ^ 2 * (C₁ + 1) ^ 2 :=
      mul_le_mul a b hC₁.le (sq_nonneg _)
    calc (m:ℝ) * (C₁ * lam ^ 2) = (m * C₁) * lam ^ 2 := by ring
      _ ≤ ((m:ℝ) ^ 2 * (C₁ + 1) ^ 2) * lam ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  calc ((m-1).factorial : ℝ) * (C₁ * lam ^ 2) ^ (m-1) * V
      ≤ (m:ℝ) ^ (m-1) * (C₁ * lam ^ 2) ^ (m-1) * V := by gcongr
    _ = ((m:ℝ) * (C₁ * lam ^ 2)) ^ (m-1) * V := by ring
    _ ≤ (((C₁ + 1) * m * lam) ^ 2) ^ (m-1) * V := by
        gcongr
    _ = _ := by rw [← pow_mul]

/-- `(A+a)^(n+1) ≤ A^(n+1) + (n+1) a (A+a)^n` for `A, a ≥ 0`. -/
lemma r09_pow_step (A a : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a) (n : ℕ) :
    (A + a) ^ (n + 1) ≤ A ^ (n + 1) + (n + 1) * a * (A + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : A ^ (n + 1) ≤ (A + a) ^ (n + 1) := pow_le_pow_left₀ hA (by linarith) _
    have h2 : 0 ≤ A + a := by linarith
    have h3 : (A + a) ^ (n + 1 + 1) = (A + a) * (A + a) ^ (n + 1) := by ring
    have h4 : (A + a) * (A + a) ^ (n + 1) ≤ (A + a) * (A ^ (n + 1) + (n + 1) * a * (A + a) ^ n) :=
      mul_le_mul_of_nonneg_left ih h2
    have h5 : a * A ^ (n + 1) ≤ a * (A + a) ^ (n + 1) := mul_le_mul_of_nonneg_left h1 ha
    have h6 : (A + a) ^ (n + 1) = (A + a) * (A + a) ^ n := by ring
    push_cast
    rw [h3]
    calc (A + a) * (A + a) ^ (n + 1) ≤ (A + a) * (A ^ (n + 1) + (n + 1) * a * (A + a) ^ n) := h4
      _ = A ^ (n + 1 + 1) + a * A ^ (n + 1) + (n + 1) * a * ((A + a) * (A + a) ^ n) := by ring
      _ ≤ A ^ (n + 1 + 1) + a * (A + a) ^ (n + 1) + (n + 1) * a * ((A + a) * (A + a) ^ n) := by
          linarith
      _ = A ^ (n + 1 + 1) + (n + 1 + 1) * a * (A + a) ^ (n + 1) := by rw [h6]; ring

/-- Abstract pointwise largest-element expansion. -/
lemma r09_alg {ι : Type*} [DecidableEq ι] (k : ι → ℤ) (R : ι → ι → Prop) (a : ι → ℝ)
    (m : ℕ) (hm : 1 ≤ m) (s : Finset ι) (ha : ∀ p ∈ s, 0 ≤ a p)
    (hR : ∀ p ∈ s, ∀ q ∈ s, a p ≠ 0 → a q ≠ 0 → k p ≤ k q → R p q) :
    (∑ p ∈ s, a p) ^ m ≤
      m * ∑ q ∈ s, a q * (∑ p ∈ s.filter (fun p ↦ R p q), a p) ^ (m - 1) := by
  induction s using Finset.induction_on_max_value k with
  | empty =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp
  | insert q s hq hmax ih =>
    have ha' : ∀ p ∈ s, 0 ≤ a p := fun p hp ↦ ha p (Finset.mem_insert_of_mem hp)
    have hR' : ∀ p ∈ s, ∀ q ∈ s, a p ≠ 0 → a q ≠ 0 → k p ≤ k q → R p q :=
      fun p hp q' hq' ↦ hR p (Finset.mem_insert_of_mem hp) q' (Finset.mem_insert_of_mem hq')
    have ih := ih ha' hR'
    have haq : 0 ≤ a q := ha q (Finset.mem_insert_self _ _)
    set A := ∑ p ∈ s, a p with hAdef
    have hA : 0 ≤ A := Finset.sum_nonneg ha'
    -- monotonicity of the old terms
    have hmono : ∑ q' ∈ s, a q' * (∑ p ∈ s.filter (fun p ↦ R p q'), a p) ^ (m - 1) ≤
        ∑ q' ∈ s, a q' * (∑ p ∈ (insert q s).filter (fun p ↦ R p q'), a p) ^ (m - 1) := by
      apply Finset.sum_le_sum
      intro q' hq'
      apply mul_le_mul_of_nonneg_left _ (ha' q' hq')
      apply pow_le_pow_left₀ (Finset.sum_nonneg (fun p hp ↦ ha' p (Finset.mem_filter.1 hp).1))
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset_filter _ (Finset.subset_insert _ _)
      · intro p hp _
        exact ha p (Finset.mem_filter.1 hp).1
    -- the top term
    have htop : a q * (A + a q) ^ (m - 1) ≤
        a q * (∑ p ∈ (insert q s).filter (fun p ↦ R p q), a p) ^ (m - 1) := by
      rcases eq_or_ne (a q) 0 with h0 | h0
      · simp [h0]
      apply mul_le_mul_of_nonneg_left _ haq
      apply pow_le_pow_left₀ (by linarith)
      have hsplit := Finset.sum_filter_add_sum_filter_not (insert q s) (fun p ↦ R p q) a
      have hnot : ∑ p ∈ (insert q s).filter (fun p ↦ ¬ R p q), a p = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.mem_filter] at hp
        by_contra hne
        apply hp.2
        apply hR p hp.1 q (Finset.mem_insert_self _ _) hne h0
        rcases Finset.mem_insert.1 hp.1 with h | h
        · rw [h]
        · exact hmax p h
      rw [Finset.sum_insert hq] at hsplit
      linarith
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hstep := r09_pow_step A (a q) hA haq n
    simp only [Nat.add_sub_cancel] at *
    push_cast at *
    have : A ^ (n + 1) ≤ (n + 1) * ∑ q' ∈ s, a q' *
        (∑ p ∈ (insert q s).filter (fun p ↦ R p q'), a p) ^ n := by
      calc A ^ (n + 1) ≤ _ := ih
        _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have := mul_le_mul_of_nonneg_left htop hn
    rw [add_comm (a q) A]
    nlinarith

lemma r09_ind_eq (S : Set ℝ) : ind S = S.indicator (fun _ ↦ (1 : ℝ)) := by
  funext x; simp [ind, Set.indicator]

lemma r09_ind_meas (S : Set ℝ) (hS : MeasurableSet S) : Measurable (ind S) := by
  rw [r09_ind_eq]; exact measurable_const.indicator hS

lemma r09_ind_nonneg (S : Set ℝ) (y : ℝ) : 0 ≤ ind S y := by
  unfold ind; split_ifs <;> norm_num

lemma r09_ind_le_one (S : Set ℝ) (y : ℝ) : ind S y ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma r09_cell_meas (I : Cell) : MeasurableSet I.set := measurableSet_Ico

lemma r09_cell_vol (I : Cell) : volume I.set ≠ ∞ := by
  rw [Cell.set, Real.volume_Ico]; exact ENNReal.ofReal_ne_top

/-- Largest-interval moment expansion of `∫ (∑_p b_p²/|I_p| 1_{I_p})^m` for one grid. -/
theorem largest_interval_moment_expansion (P : Finset Tile) (b : Tile → ℝ) (m : ℕ)
    (hm : 2 ≤ m) (hg : ∃ r, ∀ p ∈ P, p.I.grid = r) :
    (∫ y, (∑ p ∈ P, (b p)^2/p.I.length*ind p.I.set y)^m) ≤
      m*∑ p₁ ∈ P, (b p₁)^2/p₁.I.length * ∫ y in p₁.I.set,
        (∑ p ∈ P.filter (fun p ↦ p.I.set ⊆ p₁.I.set), (b p)^2/p.I.length*ind p.I.set y)^(m-1) := by
  obtain ⟨r, hr⟩ := hg
  set c : Tile → ℝ := fun p ↦ (b p)^2/p.I.length with hc
  have hc0 : ∀ p, 0 ≤ c p := fun p ↦ div_nonneg (sq_nonneg _) (pow2_pos _).le
  set T : Tile → ℝ → ℝ := fun q y ↦
    ∑ p ∈ P.filter (fun p ↦ p.I.set ⊆ q.I.set), c p * ind p.I.set y with hT
  have hTmeas : ∀ q, Measurable (T q) := fun q ↦
    Finset.measurable_sum _ (fun p _ ↦ (r09_ind_meas _ (r09_cell_meas _)).const_mul _)
  set M : ℝ := ∑ p ∈ P, c p with hM
  have hTle : ∀ q y, T q y ≤ M := by
    intro q y
    calc T q y ≤ ∑ p ∈ P.filter (fun p ↦ p.I.set ⊆ q.I.set), c p := by
          apply Finset.sum_le_sum; intro p _
          calc c p * ind p.I.set y ≤ c p * 1 :=
                mul_le_mul_of_nonneg_left (r09_ind_le_one _ _) (hc0 p)
            _ = c p := mul_one _
      _ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ ↦ hc0 p)
  have hT0 : ∀ q y, 0 ≤ T q y := fun q y ↦
    Finset.sum_nonneg (fun p _ ↦ mul_nonneg (hc0 p) (r09_ind_nonneg _ _))
  -- integrability of each term
  have hint : ∀ q, Integrable (fun y ↦ ind q.I.set y * T q y ^ (m - 1)) := by
    intro q
    have hg : Integrable (fun y ↦ M ^ (m - 1) * q.I.set.indicator (fun _ ↦ (1 : ℝ)) y) := by
      apply Integrable.const_mul
      exact (integrable_indicator_iff (r09_cell_meas q.I)).2 (integrableOn_const (r09_cell_vol q.I))
    refine hg.mono' ?_ ?_
    · exact ((r09_ind_meas _ (r09_cell_meas _)).mul ((hTmeas q).pow_const _)).aestronglyMeasurable
    · refine Eventually.of_forall (fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (r09_ind_nonneg _ _) (pow_nonneg (hT0 q y) _)),
        ← r09_ind_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hT0 q y) (hTle q y) _)
        (r09_ind_nonneg _ _)
  -- pointwise inequality
  have hpt : ∀ y, (∑ p ∈ P, c p * ind p.I.set y) ^ m ≤
      m * ∑ q ∈ P, c q * (ind q.I.set y * T q y ^ (m - 1)) := by
    intro y
    have := r09_alg (fun p : Tile ↦ p.I.k) (fun p q ↦ p.I.set ⊆ q.I.set)
      (fun p ↦ c p * ind p.I.set y) m (by omega) P
      (fun p _ ↦ mul_nonneg (hc0 p) (r09_ind_nonneg _ _)) ?_
    · refine this.trans (le_of_eq ?_)
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      ring
    · intro p hp q hq hpne hqne hk
      have hyp : y ∈ p.I.set := by
        by_contra h; apply hpne; simp [ind, h]
      have hyq : y ∈ q.I.set := by
        by_contra h; apply hqne; simp [ind, h]
      rcases Cell.nested_aux p.I q.I ((hr p hp).trans (hr q hq).symm) hk with h | h
      · exact absurd (Set.disjoint_left.1 h hyp) (fun h' ↦ h' hyq)
      · exact h
  -- integrate
  have hRint : Integrable (fun y ↦ (m : ℝ) * ∑ q ∈ P, c q * (ind q.I.set y * T q y ^ (m - 1))) :=
    (integrable_finsetSum _ (fun q _ ↦ (hint q).const_mul _)).const_mul _
  calc (∫ y, (∑ p ∈ P, (b p)^2/p.I.length*ind p.I.set y)^m)
      = ∫ y, (∑ p ∈ P, c p * ind p.I.set y)^m := rfl
    _ ≤ ∫ y, (m : ℝ) * ∑ q ∈ P, c q * (ind q.I.set y * T q y ^ (m - 1)) := by
        apply integral_mono_of_nonneg _ hRint (Eventually.of_forall hpt)
        exact Eventually.of_forall (fun y ↦ pow_nonneg
          (Finset.sum_nonneg (fun p _ ↦ mul_nonneg (hc0 p) (r09_ind_nonneg _ _))) _)
    _ = (m : ℝ) * ∑ q ∈ P, c q * ∫ y, ind q.I.set y * T q y ^ (m - 1) := by
        rw [integral_const_mul, integral_finsetSum _ (fun q _ ↦ (hint q).const_mul _)]
        congr 1
        apply Finset.sum_congr rfl
        intro q _
        rw [integral_const_mul]
    _ = m*∑ p₁ ∈ P, (b p₁)^2/p₁.I.length * ∫ y in p₁.I.set,
        (∑ p ∈ P.filter (fun p ↦ p.I.set ⊆ p₁.I.set), (b p)^2/p.I.length*ind p.I.set y)^(m-1) := by
        congr 1
        apply Finset.sum_congr rfl
        intro q _
        congr 1
        rw [← integral_indicator (r09_cell_meas q.I)]
        congr 1
        funext y
        simp only [ind, Set.indicator, hT, hc]
        split_ifs <;> simp

/-! ### Remainder moments imply high-energy counts: elementary helpers -/

lemma r10_list_sum (l : List (Top × Finset Tile)) (P : Finset Tile) (g : Tile → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hd : l.Pairwise (fun a b ↦ Disjoint a.2 b.2))
    (hsub : ∀ t ∈ l, t.2 ⊆ P) (h : Top × Finset Tile → ℝ)
    (hh : ∀ t ∈ l, h t ≤ ∑ p ∈ t.2, g p) :
    (l.map h).sum ≤ ∑ p ∈ P, g p := by
  induction l generalizing P with
  | nil => simp only [List.map_nil, List.sum_nil]; exact Finset.sum_nonneg fun p _ => hg p
  | cons t l ih =>
    rw [List.pairwise_cons] at hd
    simp only [List.map_cons, List.sum_cons]
    have ht := hsub t List.mem_cons_self
    have h2 : (l.map h).sum ≤ ∑ p ∈ P \ t.2, g p := by
      refine ih (P \ t.2) hd.2 (fun t' ht' => ?_) (fun t' ht' => hh t' (List.mem_cons_of_mem _ ht'))
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨hsub t' (List.mem_cons_of_mem _ ht') hp,
        fun hp' => Finset.disjoint_left.mp (hd.1 t' ht') hp' hp⟩
    have h3 := Finset.sum_sdiff ht (f := g)
    linarith [hh t List.mem_cons_self]

lemma r10_cellAt_eq (k n : ℤ) (x : ℝ) (hx : x ∈ (⟨k, n, 0⟩ : Cell).set) :
    cellAt 0 k x = ⟨k, n, 0⟩ :=
  r07_cell_eq _ _ rfl rfl x (f01_mem_cellAt 0 k x) hx

lemma r10_cellAt_mk (k : ℤ) (x : ℝ) : (⟨k, (cellAt 0 k x).index, 0⟩ : Cell) = cellAt 0 k x := rfl

lemma r10_cells (k : ℤ) (h : ℤ → ℝ → ℝ≥0∞) :
    ∫⁻ x, h (cellAt 0 k x).index x = ∑' n : ℤ, ∫⁻ x in (⟨k, n, 0⟩ : Cell).set, h n x := by
  have hU : (⋃ n : ℤ, (⟨k, n, 0⟩ : Cell).set) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨(cellAt 0 k x).index, ?_⟩
    rw [r10_cellAt_mk]; exact f01_mem_cellAt 0 k x
  have hm : ∀ n : ℤ, MeasurableSet (⟨k, n, 0⟩ : Cell).set := fun n => r09_cell_meas _
  have hd : Pairwise (Function.onFun Disjoint fun n : ℤ => (⟨k, n, 0⟩ : Cell).set) := by
    intro a b hab
    simp only [Function.onFun]
    refine Set.disjoint_left.mpr fun x ha hb => hab ?_
    have := r07_cell_eq ⟨k, a, 0⟩ ⟨k, b, 0⟩ rfl rfl x ha hb
    exact congrArg Cell.index this
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun n => setLIntegral_congr_fun (hm n) fun x hx => ?_
  simp only [r10_cellAt_eq k n x hx]

lemma r10_meas_idx (k : ℤ) (h : ℤ → ℝ → ℝ≥0∞) (hm : ∀ n, Measurable (h n)) :
    Measurable (fun x => h (cellAt 0 k x).index x) := by
  have h1 : Measurable (fun q : ℝ × ℤ => h q.2 q.1) :=
    measurable_from_prod_countable_left (fun n => hm n)
  have h2 : Measurable (fun x : ℝ => (cellAt 0 k x).index) := by
    show Measurable (fun x : ℝ => ⌊x / pow2 k - (-1 : ℝ) ^ k * ((0 : Fin 3) : ℕ) / 3⌋)
    refine measurable_to_countable' fun n => ?_
    have e : (fun x : ℝ => ⌊x / pow2 k - (-1 : ℝ) ^ k * ((0 : Fin 3) : ℕ) / 3⌋) ⁻¹' {n} =
        (fun x : ℝ => x / pow2 k - (-1 : ℝ) ^ k * ((0 : Fin 3) : ℕ) / 3) ⁻¹' Ico (n:ℝ) (n+1) := by
      ext x; simp [Int.floor_eq_iff]
    rw [e]; exact (by fun_prop : Measurable (fun x : ℝ => x / pow2 k - (-1 : ℝ) ^ k * ((0 : Fin 3) : ℕ) / 3)) measurableSet_Ico
  exact h1.comp (measurable_id.prodMk h2)

lemma r10_sum_bound (P : Finset Tile) (B : Cell → Tile → ℝ) (hB0 : ∀ I p, 0 ≤ B I p) (C0 : ℝ)
    (hS : ∀ S : Finset (Cell × Tile), (∀ z ∈ S, z.2 ∈ P ∧ z.1.k = z.2.I.k ∧ z.1.grid = 0) →
      (∑ z ∈ S, z.1.length * B z.1 z.2) ≤ C0) :
    ∑ p ∈ P, ∑' n : ℤ, ENNReal.ofReal ((⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p) ≤
      ENNReal.ofReal C0 := by
  have hnn : ∀ (p : Tile) (n : ℤ), 0 ≤ (⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p :=
    fun p n => mul_nonneg (pow2_pos _).le (hB0 _ _)
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [Finset.sum_comm]
  have e1 : ∑ p ∈ P, ∑ n ∈ s, ENNReal.ofReal ((⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p)
      = ENNReal.ofReal (∑ p ∈ P, ∑ n ∈ s, (⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg fun n _ => hnn p n)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn p n)]
  rw [e1]
  refine ENNReal.ofReal_le_ofReal ?_
  set S : Finset (Cell × Tile) := (P ×ˢ s).image (fun q => ((⟨q.1.I.k, q.2, 0⟩ : Cell), q.1))
    with hSdef
  have hinj : ∀ q ∈ P ×ˢ s, ∀ q' ∈ P ×ˢ s,
      ((⟨q.1.I.k, q.2, 0⟩ : Cell), q.1) = ((⟨q'.1.I.k, q'.2, 0⟩ : Cell), q'.1) → q = q' := by
    intro q _ q' _ h
    simp only [Prod.mk.injEq, Cell.mk.injEq] at h
    exact Prod.ext h.2 h.1.2.1
  have e2 : ∑ z ∈ S, z.1.length * B z.1 z.2 =
      ∑ p ∈ P, ∑ n ∈ s, (⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p := by
    rw [hSdef, Finset.sum_image hinj, Finset.sum_product]
  rw [← e2]
  refine hS S fun z hz => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨(Finset.mem_product.mp hq).1, rfl, rfl⟩

lemma r10_cell_center0 (J : Cell) (h : J.grid = 0) : J.center = J.length * (J.index + 1/2) := by
  simp only [Cell.center, o02_left_grid0 J h]; ring

lemma r10_cellAt0_index (k : ℤ) (x : ℝ) : (cellAt 0 k x).index = ⌊x / pow2 k⌋ := by
  simp [cellAt]

lemma r10_dilate3 (J : Cell) (h : J.grid = 0) (ξ : ℝ) (hξ : ξ ∈ J.dilate 3) :
    J.length * (J.index - 1) ≤ ξ ∧ ξ < J.length * (J.index + 2) := by
  rw [Cell.dilate, mem_Ico, r10_cell_center0 J h] at hξ
  constructor <;> nlinarith [hξ.1, hξ.2]

lemma r10_delta (J : Cell) (h : J.grid = 0) (ξ : ℝ) (hξ : ξ ∈ J.dilate 3) :
    J.index - ⌊ξ / J.length⌋ ∈ Finset.Icc (-1:ℤ) 1 := by
  have hL : 0 < J.length := pow2_pos _
  obtain ⟨h1, h2⟩ := r10_dilate3 J h ξ hξ
  have a1 : J.index - 1 ≤ ⌊ξ / J.length⌋ := by
    rw [Int.le_floor, le_div_iff₀ hL]; push_cast; linarith
  have a2 : ⌊ξ / J.length⌋ < J.index + 2 := by
    rw [Int.floor_lt, div_lt_iff₀ hL]; push_cast; linarith
  rw [Finset.mem_Icc]; constructor <;> omega

lemma r10_sigma (J J1 : Cell) (hg : J.grid = 0) (hg1 : J1.grid = 0) (hk : J1.k ≤ J.k) (ξ : ℝ)
    (hξ : ξ ∈ J.dilate 3)
    (hδ : J.index - ⌊ξ / J.length⌋ = J1.index - ⌊ξ / J1.length⌋) :
    J.index - (cellAt 0 J.k J1.center).index ∈ Finset.Icc (-1:ℤ) 1 := by
  have hL : 0 < J.length := pow2_pos _
  have hL1 : 0 < J1.length := pow2_pos _
  have hLL : J1.length ≤ J.length := by
    unfold Cell.length pow2; exact zpow_le_zpow_right₀ (by norm_num) hk
  have hd := r10_delta J hg ξ hξ
  rw [r10_cellAt0_index, r10_cell_center0 J1 hg1]
  show J.index - ⌊J1.length * ((J1.index:ℝ) + 1/2) / J.length⌋ ∈ _
  have h1 : (⌊ξ / J.length⌋ : ℝ) ≤ ξ / J.length := Int.floor_le _
  have h2 : ξ / J.length < ⌊ξ / J.length⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊ξ / J1.length⌋ : ℝ) ≤ ξ / J1.length := Int.floor_le _
  have h4 : ξ / J1.length < ⌊ξ / J1.length⌋ + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hL] at h1; rw [div_lt_iff₀ hL] at h2
  rw [le_div_iff₀ hL1] at h3; rw [div_lt_iff₀ hL1] at h4
  set a := ⌊ξ / J.length⌋ with ha
  set a1 := ⌊ξ / J1.length⌋ with ha1
  have hidx : J1.index = a1 + (J.index - a) := by omega
  set δ := J.index - a with hδdef
  have hJ : J.index = a + δ := by omega
  have hc : ((J1.index : ℤ) : ℝ) = (a1 : ℝ) + (δ : ℝ) := by rw [hidx]; push_cast; ring
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    rw [Finset.mem_Icc] at hd; omega
  have hlo : a + δ - 1 ≤ ⌊J1.length * ((J1.index : ℝ) + 1/2) / J.length⌋ := by
    rw [Int.le_floor, le_div_iff₀ hL, hc]; push_cast
    rcases hcases with h | h | h <;> rw [h] <;> push_cast <;> nlinarith
  have hhi : ⌊J1.length * ((J1.index : ℝ) + 1/2) / J.length⌋ < a + δ + 2 := by
    rw [Int.floor_lt, div_lt_iff₀ hL, hc]; push_cast
    rcases hcases with h | h | h <;> rw [h] <;> push_cast <;> nlinarith
  rw [Finset.mem_Icc]; constructor <;> omega

lemma r10_jensen (g : ℝ → ℝ) (S : Set ℝ) (L : ℝ) (hL : 0 < L) (hfin : volume S < ∞)
    (hS : (volume S).toReal = L)
    (hg0 : ∀ y, 0 ≤ g y) (hi1 : IntegrableOn g S) (m : ℕ) (hm : 1 ≤ m)
    (hi2 : IntegrableOn (fun y => g y ^ m) S) :
    (∫ y in S, g y) ^ m ≤ L ^ (m-1) * ∫ y in S, g y ^ m := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfin.ne
  set a := (∫ y in S, g y) / L with ha
  have hI : ∫ y in S, g y = a * L := by rw [ha]; field_simp
  have ha0 : 0 ≤ a := div_nonneg (integral_nonneg hg0) hL.le
  have hJ0 : 0 ≤ ∫ y in S, g y ^ m := integral_nonneg fun y => pow_nonneg (hg0 y) m
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [hI, ← h0, zero_mul, zero_pow (by omega)]; positivity
  have hpt : ∀ y, a ^ m + m * a ^ (m-1) * (g y - a) ≤ g y ^ m := by
    intro y
    have hb := one_add_le_pow_of_two_add_nonneg (a := g y / a - 1)
      (by have := div_nonneg (hg0 y) hpos.le; linarith) m
    have e1 : (1 + (g y / a - 1)) = g y / a := by ring
    rw [e1, div_pow] at hb
    have ham : 0 < a ^ m := pow_pos hpos m
    rw [le_div_iff₀ ham] at hb
    have e2 : a ^ m = a ^ (m-1) * a := by rw [← pow_succ]; congr 1; omega
    calc a ^ m + m * a ^ (m-1) * (g y - a) = (1 + m * (g y / a - 1)) * a ^ m := by
          rw [e2]; field_simp
      _ ≤ _ := hb
  have hvol : (volume.restrict S).real univ = L := by
    rw [Measure.real, Measure.restrict_apply_univ, hS]
  have hA : Integrable (fun y => (m:ℝ) * a ^ (m-1) * (g y - a)) (volume.restrict S) :=
    (hi1.sub (integrable_const a)).const_mul _
  have hint : ∫ y in S, (a ^ m + m * a ^ (m-1) * (g y - a)) = a ^ m * L := by
    rw [integral_add (integrable_const _) hA,
      integral_const, integral_const_mul, integral_sub hi1 (integrable_const _), integral_const,
      hI, hvol, smul_eq_mul, smul_eq_mul]
    ring
  have hle : a ^ m * L ≤ ∫ y in S, g y ^ m := by
    rw [← hint]
    exact integral_mono ((integrable_const _).add hA)
      hi2 hpt
  calc (∫ y in S, g y) ^ m = L ^ (m-1) * (a ^ m * L) := by
        rw [hI, mul_pow]
        have : L ^ m = L ^ (m-1) * L := by rw [← pow_succ]; congr 1; omega
        rw [this]; ring
    _ ≤ L ^ (m-1) * ∫ y in S, g y ^ m := by gcongr

lemma r10_pow_sum (s : Finset ℤ) (hs : s.Nonempty) (f : ℤ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) :
    (∑ i ∈ s, f i)^n ≤ (s.card : ℝ)^n * ∑ i ∈ s, f i ^ n := by
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s f hs
  have h1 : ∑ i ∈ s, f i ≤ s.card * f i0 := by
    have := Finset.sum_le_card_nsmul s f (f i0) hmax
    rwa [nsmul_eq_mul] at this
  have h2 : f i0 ^ n ≤ ∑ i ∈ s, f i ^ n :=
    Finset.single_le_sum (f := fun i => f i ^ n) (fun i hi => pow_nonneg (hf i hi) n) hi0
  calc (∑ i ∈ s, f i)^n ≤ (s.card * f i0)^n :=
        pow_le_pow_left₀ (Finset.sum_nonneg hf) h1 n
    _ = (s.card : ℝ)^n * f i0 ^ n := mul_pow _ _ _
    _ ≤ _ := by gcongr

/-- Ancestor class of `p₁` with shift `σ` inside `P`. -/
def r10_acl (P : Finset Tile) (p₁ : Tile) (σ : ℤ) : Finset Tile :=
  P.filter (fun p ↦ p.I.set ⊆ p₁.I.set ∧
    p.omega.index - (cellAt 0 p.omega.k p₁.omega.center).index = σ)

lemma r10_acl_anc (P : Finset Tile) (p₁ : Tile) (σ : ℤ) (hσ : σ ∈ Finset.Icc (-1:ℤ) 1) :
    ancestorClass (r10_acl P p₁ σ) p₁ σ := by
  refine ⟨hσ, fun p hp => ?_⟩
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
  exact ⟨h1, by omega⟩

lemma r10_ind_nonneg (S : Set ℝ) (y : ℝ) : 0 ≤ ind S y := by unfold ind; split_ifs <;> norm_num

lemma r10_card3 : (Finset.Icc (-1:ℤ) 1).card = 3 := by decide

lemma r10_ite_sum (T : Finset Tile) (a : Tile → Prop) (u : Tile → ℝ) (y : ℝ) :
    (∑ p ∈ T, if a p then u p * ind p.I.set y else 0) =
      r07_sum T (fun p => if a p then u p else 0) y := by
  unfold r07_sum
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : a p <;> simp [h]

lemma r10_int_ind (I q : Cell) (h : I.set ⊆ q.set) : ∫ y in q.set, ind I.set y = I.length := by
  rw [r07_ind_eq, integral_indicator (r09_cell_meas I), Measure.restrict_restrict (r09_cell_meas I),
    Set.inter_eq_left.mpr h, setIntegral_const, smul_eq_mul, mul_one, Measure.real, r07_cell_vol,
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ I.length from (pow2_pos _).le)]

lemma r10_int_sum (T : Finset Tile) (w : Tile → ℝ) (q : Cell) (h : ∀ p ∈ T, p.I.set ⊆ q.set) :
    ∫ y in q.set, r07_sum T w y = ∑ p ∈ T, w p * p.I.length := by
  unfold r07_sum
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_const_mul, r10_int_ind p.I q (h p hp)]
  · intro p _
    refine Integrable.integrableOn ?_
    rw [r07_ind_eq]
    exact ((integrable_indicator_iff (r09_cell_meas _)).2
      (integrableOn_const (r09_cell_vol _))).const_mul _

/-- Energy selection plus Jensen: a tree of large energy has large `m`-th moments in one of
    its three frequency classes. -/
lemma r10_energy (Pt : Finset Tile) (q : Cell) (w : Tile → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hsub : ∀ p ∈ Pt, p.I.set ⊆ q.set) (dl : Tile → ℤ)
    (hdl : ∀ p ∈ Pt, dl p ∈ Finset.Icc (-1:ℤ) 1) (m : ℕ) (hm : 2 ≤ m) (e : ℝ) (he : 0 < e)
    (hE : (e/2)^2 * q.length < ∑ p ∈ Pt, w p) :
    q.length ≤ (4/e^2)^m * 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1,
      ∫ y, (r07_sum (Pt.filter (fun p => dl p = δ)) (fun p => w p / p.I.length) y)^m := by
  set L := q.length with hLdef
  have hL : 0 < L := pow2_pos _
  have hfin : volume q.set < ∞ := by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top
  have hvol : (volume q.set).toReal = L := by rw [r07_cell_vol]; exact ENNReal.toReal_ofReal hL.le
  set E : ℤ → ℝ := fun δ => ∑ p ∈ Pt.filter (fun p => dl p = δ), w p with hEdef
  set g : ℤ → ℝ → ℝ := fun δ y =>
    r07_sum (Pt.filter (fun p => dl p = δ)) (fun p => w p / p.I.length) y with hg
  have hg0 : ∀ δ y, 0 ≤ g δ y := fun δ y => Finset.sum_nonneg fun p _ =>
    mul_nonneg (div_nonneg (hw p) (pow2_pos _).le) (r10_ind_nonneg _ _)
  have hint1 : ∀ δ, ∫ y in q.set, g δ y = E δ := by
    intro δ
    simp only [hg]
    rw [r10_int_sum _ _ q (fun p hp => hsub p (Finset.mem_filter.mp hp).1)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [div_mul_cancel₀ _ (show p.I.length ≠ 0 from (pow2_pos _).ne')]
  have hsupp : ∀ δ, ∫ y in q.set, (g δ y)^m = ∫ y, (g δ y)^m := by
    intro δ
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have : g δ y = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have : y ∉ p.I.set := fun h => hy (hsub p (Finset.mem_filter.mp hp).1 h)
      simp [ind, this]
    rw [this, zero_pow (by omega)]
  have hJ : ∀ δ, (E δ)^m ≤ L^(m-1) * ∫ y, (g δ y)^m := by
    intro δ
    rw [← hint1, ← hsupp]
    refine r10_jensen (g δ) q.set L hL hfin hvol (hg0 δ) ?_ m (by omega) (r07_int_on _ _ m _ hfin)
    have := r07_int_on (Pt.filter (fun p => dl p = δ)) (fun p => w p / p.I.length) 1 _ hfin
    simpa using this
  have hsumE : ∑ δ ∈ Finset.Icc (-1:ℤ) 1, E δ = ∑ p ∈ Pt, w p :=
    Finset.sum_fiberwise_of_maps_to hdl w
  have hE0 : ∀ δ, 0 ≤ E δ := fun δ => Finset.sum_nonneg fun p _ => hw p
  have hpm : (∑ δ ∈ Finset.Icc (-1:ℤ) 1, E δ)^m ≤ 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1, (E δ)^m := by
    have := r10_pow_sum (Finset.Icc (-1:ℤ) 1) ⟨0, by decide⟩ E (fun δ _ => hE0 δ) m
    rwa [r10_card3, Nat.cast_ofNat] at this
  set X := ∑ δ ∈ Finset.Icc (-1:ℤ) 1, ∫ y, (g δ y)^m with hX
  have hlt : ((e/2)^2 * L)^m < 3^m * (L^(m-1) * X) := by
    calc ((e/2)^2 * L)^m < (∑ p ∈ Pt, w p)^m :=
          pow_lt_pow_left₀ hE (by positivity) (by omega)
      _ = (∑ δ ∈ Finset.Icc (-1:ℤ) 1, E δ)^m := by rw [hsumE]
      _ ≤ 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1, (E δ)^m := hpm
      _ ≤ 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1, L^(m-1) * ∫ y, (g δ y)^m := by
          gcongr with δ _; exact hJ δ
      _ = 3^m * (L^(m-1) * X) := by rw [← Finset.mul_sum]
  have hLm : L^m = L^(m-1) * L := by rw [← pow_succ]; congr 1; omega
  have hLm1 : 0 < L^(m-1) := pow_pos hL _
  have h2 : ((e/2)^2)^m * L < 3^m * X := by
    have h3 : L^(m-1) * (((e/2)^2)^m * L) < L^(m-1) * (3^m * X) := by
      calc L^(m-1) * (((e/2)^2)^m * L) = ((e/2)^2 * L)^m := by rw [mul_pow, hLm]; ring
        _ < 3^m * (L^(m-1) * X) := hlt
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left h3 hLm1.le
  have hinv : (4/e^2)^m * ((e/2)^2)^m = 1 := by
    rw [← mul_pow, show 4/e^2*(e/2)^2 = (1:ℝ) by field_simp; ring, one_pow]
  calc L = (4/e^2)^m * (((e/2)^2)^m * L) := by rw [← mul_assoc, hinv, one_mul]
    _ ≤ (4/e^2)^m * (3^m * X) := by gcongr
    _ = _ := by ring

lemma r11_summable : Summable (fun n : ℤ => (1+|n|:ℝ)^(-2:ℤ)) := by
  have hN : Summable (fun n : ℕ => (1+(n:ℝ))^(-2:ℤ)) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    have h2 := (summable_nat_add_iff 1).2 h
    refine h2.congr (fun n => ?_)
    simp only [zpow_neg, one_div, Nat.cast_add, Nat.cast_one]
    rw [add_comm (n:ℝ) 1]; norm_cast
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hN.congr (fun n => ?_)
    simp
  · refine hN.congr (fun n => ?_)
    simp

end RectangleFourierSum.Internal
