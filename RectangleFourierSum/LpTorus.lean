module

public import RectangleFourierSum.Maximal
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-! # Littlewood--Paley, transference and density

Littlewood--Paley theory for the parabolic band decomposition, rectangular
transference from the plane to the torus, and density of trigonometric polynomials.

Fourier convention `exp(-2πi x·ξ)`;
the torus `(ℝ/ℤ)²` carries the probability Haar measure `torusMeasure`.

* The band multiplier bounds use the parabolic band symbols
  `p_ℓ(ξ) = a(2^{-ℓ} ξ₁) b(2^{-2ℓ} ξ₂)` for every admissible pair of cutoffs
  `a, b` (smooth, `tsupport a ⊆ (3/8,3)`, `tsupport b ⊆ (3/8,6)`, `a = 1` on
  `[1/2,5/2]`, `b = 1` on `[1/2,5]`), i.e. the smooth projections `P_{𝒜_ℓ}` of
  the band decomposition of the note. Constants may depend on `a, b` (and `p`),
  never on the finite set of bands, the signs, or the input.
* Multipliers on `L²` are `multiplierL2` (mathlib's unitary Fourier transform).
* `rectangular_maximal_transference_proof` gives the transference hypothesis of
  `parabolic_maximal_conditional` (with `A = 1`), and `torus_polynomial_density_proof` gives
  its density hypothesis; see `rectangular_transference_holds` and
  `polynomial_density_holds`, which are derived from them. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate FourierTransform RealInnerProductSpace InnerProduct SchwartzMap
namespace RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum.Internal.Maximal
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ## Parabolic band multipliers -/

/-- Admissible band cutoffs: smooth, `tsupport a ⊆ (3/8,3)`,
    `tsupport b ⊆ (3/8,6)`, `a = 1` on `[1/2,5/2]`, `b = 1` on `[1/2,5]`. -/
def AdmissibleBandCutoffs (a b : ℝ → ℂ) : Prop :=
  smoothCompact a (Ioo (3/8) 3) ∧ smoothCompact b (Ioo (3/8) 6) ∧
  (∀ u ∈ Icc (1/2 : ℝ) (5/2), a u = 1) ∧ (∀ u ∈ Icc (1/2 : ℝ) 5, b u = 1)

/-- The band symbol `p_ℓ(ξ) = a(2^{-ℓ} ξ₁) b(2^{-2ℓ} ξ₂)`. -/
def bandSymbol (a b : ℝ → ℂ) (ℓ : ℤ) (ξ : Plane) : ℂ :=
  a ((2:ℝ) ^ (-ℓ) * ξ 0) * b ((2:ℝ) ^ (-(2 * ℓ)) * ξ 1)

/-- Randomized finite band sum `m = ∑_{ℓ ∈ L} ε_ℓ p_ℓ`. -/
def bandSum (a b : ℝ → ℂ) (L : Finset ℤ) (ε : ℤ → ℂ) (ξ : Plane) : ℂ :=
  ∑ ℓ ∈ L, ε ℓ * bandSymbol a b ℓ ξ

/-- Its convolution kernel: the inverse Fourier integral of the (smooth,
    compactly supported) symbol `bandSum`. -/
def bandKernel (a b : ℝ → ℂ) (L : Finset ℤ) (ε : ℤ → ℂ) (x : Plane) : ℂ :=
  ∫ ξ, bandSum a b L ε ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

/-- Signs `ε_ℓ ∈ {-1, 1}`. -/
def IsSigns (ε : ℤ → ℂ) : Prop := ∀ ℓ, ε ℓ = 1 ∨ ε ℓ = -1

/-- The parabolic gauge `ρ(x) = max(|x₁|, |x₂|^{1/2})`. -/
def parabolicGauge (x : Plane) : ℝ := max |x 0| (Real.sqrt |x 1|)

/-- `e₁`, `e₂` in the plane, for coordinate derivatives. -/
def unitVec (i : Fin 2) : Plane := EuclideanSpace.single i 1

lemma b01_cont {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) : Continuous a ∧ Continuous b :=
  ⟨(hab.1.1 0).continuous, (hab.2.1.1 0).continuous⟩

lemma b01_symbol_cont {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) :
    Continuous (bandSymbol a b ℓ) := by
  obtain ⟨ha, hb⟩ := b01_cont hab
  unfold bandSymbol
  have h0 : Continuous fun ξ : Plane => ξ 0 := by fun_prop
  have h1 : Continuous fun ξ : Plane => ξ 1 := by fun_prop
  exact (ha.comp (continuous_const.mul h0)).mul (hb.comp (continuous_const.mul h1))

/-- Two dyadic scales at which `a(2^{-ℓ} ξ₁) ≠ 0` differ by at most `2`. -/
lemma b01_scale_gap {a : ℝ → ℂ} (hsupp : tsupport a ⊆ Ioo (3/8) 3) (t : ℝ) {ℓ ℓ' : ℤ}
    (h : a ((2:ℝ) ^ (-ℓ) * t) ≠ 0) (h' : a ((2:ℝ) ^ (-ℓ') * t) ≠ 0) : ℓ' - ℓ < 3 := by
  have hu := hsupp (subset_tsupport _ h)
  have hv := hsupp (subset_tsupport _ h')
  have e : (2:ℝ) ^ (ℓ' - ℓ) * ((2:ℝ) ^ (-ℓ') * t) = (2:ℝ) ^ (-ℓ) * t := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have hpos : (0:ℝ) < 2 ^ (ℓ' - ℓ) := by positivity
  have hlt : (2:ℝ) ^ (ℓ' - ℓ) < 2 ^ (3:ℤ) := by
    have h1 : (2:ℝ) ^ (ℓ' - ℓ) * (3/8) < (2:ℝ) ^ (ℓ' - ℓ) * ((2:ℝ) ^ (-ℓ') * t) :=
      mul_lt_mul_of_pos_left hv.1 hpos
    rw [e] at h1
    have h2 := h1.trans hu.2
    norm_num
    nlinarith
  exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 hlt

/-- `random_parabolic_band_kernel_bounds`, part 1: the randomized symbols are uniformly bounded (at most five bands
    overlap at any frequency). -/
lemma b01_symbol_bdd {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) :
    ∃ C > 0, ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε → ∀ ξ, ‖bandSum a b L ε ξ‖ ≤ C := by
  obtain ⟨ha, hb⟩ := b01_cont hab
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hab.1.2.1
  obtain ⟨Cb, hCb⟩ := hb.bounded_above_of_compact_support hab.2.1.2.1
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  refine ⟨5 * (Ca * Cb) + 1, by positivity, fun L ε hε ξ => ?_⟩
  set A := L.filter (fun ℓ => a ((2:ℝ) ^ (-ℓ) * ξ 0) ≠ 0) with hA
  have hsum : bandSum a b L ε ξ = ∑ ℓ ∈ A, ε ℓ * bandSymbol a b ℓ ξ := by
    unfold bandSum
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; simp only [bandSymbol, h, zero_mul, mul_zero]
  have hterm : ∀ ℓ, ‖ε ℓ * bandSymbol a b ℓ ξ‖ ≤ Ca * Cb := fun ℓ => by
    rw [norm_mul]
    have he : ‖ε ℓ‖ = 1 := by rcases hε ℓ with h | h <;> simp [h]
    rw [he, one_mul]
    unfold bandSymbol
    rw [norm_mul]
    exact mul_le_mul (hCa _) (hCb _) (norm_nonneg _) hCa0
  have hcard : (A.card : ℝ) ≤ 5 := by
    rcases A.eq_empty_or_nonempty with hAe | ⟨ℓ1, hℓ1⟩
    · simp [hAe]
    · have hsub : A ⊆ Finset.Icc (ℓ1 - 2) (ℓ1 + 2) := by
        intro ℓ hℓ
        have h1 := (Finset.mem_filter.1 hℓ).2
        have h2 := (Finset.mem_filter.1 hℓ1).2
        have g1 := b01_scale_gap hab.1.2.2 (ξ 0) h1 h2
        have g2 := b01_scale_gap hab.1.2.2 (ξ 0) h2 h1
        rw [Finset.mem_Icc]; constructor <;> omega
      have := Finset.card_le_card hsub
      simp only [Int.card_Icc] at this
      have h5 : (ℓ1 + 2 + 1 - (ℓ1 - 2)).toNat = 5 := by omega
      rw [h5] at this
      exact_mod_cast this
  rw [hsum]
  calc ‖∑ ℓ ∈ A, ε ℓ * bandSymbol a b ℓ ξ‖ ≤ ∑ ℓ ∈ A, ‖ε ℓ * bandSymbol a b ℓ ξ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ℓ ∈ A, Ca * Cb := Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ = A.card * (Ca * Cb) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * (Ca * Cb) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 5 * (Ca * Cb) + 1 := by linarith

lemma b01_bandSum_cont {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) : Continuous (bandSum a b L ε) := by
  unfold bandSum
  exact continuous_finsetSum _ fun ℓ _ => continuous_const.mul (b01_symbol_cont hab ℓ)

/-- `random_parabolic_band_kernel_bounds`, part 2: an `L²` multiplier with a continuous symbol bounded by `C` has norm `≤ C`. -/
lemma b01_l2 {m : Plane → ℂ} (hm : Continuous m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : Lp ℂ 2 (volume : Measure Plane)) :
    ‖multiplierL2 m f‖ ≤ C * ‖f‖ := by
  unfold multiplierL2
  rw [LinearIsometryEquiv.norm_map]
  set G := Lp.fourierTransformₗᵢ (X 2) ℂ f
  have hG : MemLp (G : Plane → ℂ) 2 volume := Lp.memLp G
  have hmG : MemLp (fun ξ => m ξ * G ξ) 2 volume :=
    MemLp.of_le_mul hG (hm.aestronglyMeasurable.mul hG.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))
  have e : asL2 (fun ξ => m ξ * G ξ) = hmG.toLp _ := by unfold asL2; rw [dite_eq_left hmG]
  rw [e, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmG)]
  have hle : eLpNorm (fun ξ => m ξ * G ξ) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (G : Plane → ℂ) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmG.aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)) 2
  have hfG : ‖f‖ = ‖G‖ := (LinearIsometryEquiv.norm_map _ f).symm
  rw [hfG, Lp.norm_def]
  calc (eLpNorm (fun ξ => m ξ * G ξ) 2 volume).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (G : Plane → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top) hle
    _ = C * (eLpNorm (G : Plane → ℂ) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

/-! ### Analytic helpers -/

lemma b01h_char_eq (u : ℝ) : character u = (Real.fourierChar u : ℂ) := by
  simp [character, Real.fourierChar_apply]

lemma b01h_char_neg (u : ℝ) : character (-u) = conj (character u) := by
  simp only [b01h_char_eq, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma b01h_inv_real (q : ℝ → ℂ) (z : ℝ) : 𝓕⁻ q z = ∫ a, q a * character (z * a) := by
  rw [Real.fourierInv_eq]
  congr 1; ext a
  rw [Circle.smul_def, ← b01h_char_eq, smul_eq_mul, mul_comm]
  congr 2

/-! ### One-dimensional Schwartz pieces -/

lemma b01h_smooth {a : ℝ → ℂ} {S : Set ℝ} (h : smoothCompact a S) : ContDiff ℝ (⊤ : ℕ∞) a :=
  contDiff_infty.2 fun n => h.1 n

def b01h_S {a : ℝ → ℂ} {S : Set ℝ} (h : smoothCompact a S) : 𝓢(ℝ, ℂ) :=
  h.2.1.toSchwartzMap (b01h_smooth h)

def b01h_chk {a : ℝ → ℂ} {S : Set ℝ} (h : smoothCompact a S) : 𝓢(ℝ, ℂ) := 𝓕⁻ (b01h_S h)

lemma b01h_chk_apply {a : ℝ → ℂ} {S : Set ℝ} (h : smoothCompact a S) (t : ℝ) :
    b01h_chk h t = ∫ u, a u * character (t * u) := by
  rw [b01h_chk, SchwartzMap.fourierInv_coe, b01h_inv_real]; rfl

lemma b01h_int1 {a : ℝ → ℂ} {S : Set ℝ} (h : smoothCompact a S) (c t : ℝ) (hc : c ≠ 0) :
    Integrable (fun u => a (c * u) * character (t * u)) := by
  have ha : Integrable a := (h.1 0).continuous.integrable_of_hasCompactSupport h.2.1
  have hac : Integrable (fun u => a (c * u)) := (integrable_comp_mul_left_iff a hc).2 ha
  exact hac.mul_bdd (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (norm_character _).le)

lemma b01h_scale {a : ℝ → ℂ} {S : Set ℝ} (h : smoothCompact a S) (c t : ℝ) (hc : 0 < c) :
    ∫ u, a (c * u) * character (t * u) = (c⁻¹ : ℂ) * b01h_chk h (c⁻¹ * t) := by
  rw [b01h_chk_apply]
  have := Measure.integral_comp_mul_left (fun w => a w * character (c⁻¹ * t * w)) c
  have e : ∀ u, c⁻¹ * t * (c * u) = t * u := fun u => by field_simp
  simp only [e] at this
  rw [this, abs_inv, abs_of_pos hc, Complex.real_smul]
  push_cast; ring_nf

/-! ### Fubini on the plane -/

def b01hP : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma b01hP_mp : MeasurePreserving b01hP :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

@[simp] lemma b01hP_0 (p : ℝ × ℝ) : (b01hP p) 0 = p.1 := rfl

@[simp] lemma b01hP_1 (p : ℝ × ℝ) : (b01hP p) 1 = p.2 := rfl

lemma b01h_fubini (f g : ℝ → ℂ) :
    ∫ ξ : Plane, f (ξ 0) * g (ξ 1) = (∫ u, f u) * ∫ v, g v := by
  rw [← b01hP_mp.integral_comp' (g := fun ξ : Plane => f (ξ 0) * g (ξ 1))]
  simp only [b01hP_0, b01hP_1]
  exact integral_prod_mul f g

lemma b01h_int_prod (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun ξ : Plane => f (ξ 0) * g (ξ 1)) := by
  rw [← b01hP_mp.integrable_comp_emb b01hP.measurableEmbedding]
  exact hf.mul_prod hg

/-! ### The kernel as a sum of rescaled products -/

lemma b01h_pow_inv1 (ℓ : ℤ) : ((2:ℝ) ^ (-ℓ))⁻¹ = (2:ℝ) ^ ℓ := by
  rw [zpow_neg, inv_inv]

lemma b01h_pow_inv2 (ℓ : ℤ) : ((2:ℝ) ^ (-(2 * ℓ)))⁻¹ = ((2:ℝ) ^ ℓ) ^ 2 := by
  rw [zpow_neg, inv_inv, mul_comm, zpow_mul, zpow_two, sq]

/-- The rescaled product kernel of one band. -/
def b01h_K {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) (x : Plane) : ℂ :=
  (((2:ℝ) ^ ℓ : ℝ) : ℂ) * b01h_chk hab.1 ((2:ℝ) ^ ℓ * x 0) *
    ((((2:ℝ) ^ ℓ) ^ 2 : ℝ) : ℂ) * b01h_chk hab.2.1 (((2:ℝ) ^ ℓ) ^ 2 * x 1)

lemma b01h_term_split (a b : ℝ → ℂ) (ℓ : ℤ) (x ξ : Plane) :
    bandSymbol a b ℓ ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      (a ((2:ℝ) ^ (-ℓ) * ξ 0) * character (x 0 * ξ 0)) *
        (b ((2:ℝ) ^ (-(2 * ℓ)) * ξ 1) * character (x 1 * ξ 1)) := by
  rw [bandSymbol, character_add]; ring

lemma b01h_term_int {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) (x : Plane) :
    Integrable (fun ξ : Plane => bandSymbol a b ℓ ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  simp_rw [b01h_term_split]
  exact b01h_int_prod _ _ (b01h_int1 hab.1 _ _ (by positivity))
    (b01h_int1 hab.2.1 _ _ (by positivity))

lemma b01h_term_eq {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) (x : Plane) :
    ∫ ξ : Plane, bandSymbol a b ℓ ξ * character (x 0 * ξ 0 + x 1 * ξ 1) = b01h_K hab ℓ x := by
  simp_rw [b01h_term_split]
  rw [b01h_fubini (fun u => a ((2:ℝ) ^ (-ℓ) * u) * character (x 0 * u))
    (fun v => b ((2:ℝ) ^ (-(2 * ℓ)) * v) * character (x 1 * v))]
  rw [b01h_scale hab.1 _ _ (by positivity), b01h_scale hab.2.1 _ _ (by positivity)]
  have e1 := b01h_pow_inv1 ℓ
  have e2 := b01h_pow_inv2 ℓ
  rw [b01h_K]
  have e1' : ((((2:ℝ) ^ (-ℓ) : ℝ) : ℂ))⁻¹ = (((2:ℝ) ^ ℓ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, e1]
  have e2' : ((((2:ℝ) ^ (-(2 * ℓ)) : ℝ) : ℂ))⁻¹ = ((((2:ℝ) ^ ℓ) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, e2]
  rw [e1', e2', e1, e2]; ring

lemma b01h_kernel_eq {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) (x : Plane) :
    bandKernel a b L ε x = ∑ ℓ ∈ L, ε ℓ * b01h_K hab ℓ x := by
  unfold bandKernel bandSum
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun ℓ _ => (b01h_term_int hab ℓ x).const_mul (ε ℓ))]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_const_mul, b01h_term_eq]

/-! ### Derivatives -/

lemma b01h_fderiv_prod (f g : ℝ → ℂ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x v : Plane) :
    fderiv ℝ (fun x : Plane => f (x 0) * g (x 1)) x v =
      (v 0 • deriv f (x 0)) * g (x 1) + f (x 0) * (v 1 • deriv g (x 1)) := by
  have h0 : HasFDerivAt (fun x : Plane => f (x 0))
      ((fderiv ℝ f (x 0)).comp (EuclideanSpace.proj (0 : Fin 2))) x :=
    (hf (x 0)).hasFDerivAt.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2))
  have h1 : HasFDerivAt (fun x : Plane => g (x 1))
      ((fderiv ℝ g (x 1)).comp (EuclideanSpace.proj (1 : Fin 2))) x :=
    (hg (x 1)).hasFDerivAt.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2))
  change fderiv ℝ ((fun x : Plane => f (x 0)) * (fun x : Plane => g (x 1))) x v = _
  rw [(h0.mul h1).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul]
  have key : ∀ (φ : ℝ → ℂ) (t r : ℝ), fderiv ℝ φ t r = r • deriv φ t := fun φ t r => by
    rw [← fderiv_apply_one_eq_deriv, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  rw [key f, key g]
  ring

lemma b01h_hasDeriv_scale (A : 𝓢(ℝ, ℂ)) (s : ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (s : ℂ) * A (s * t)) ((s : ℂ) * ((s : ℂ) * deriv A (s * t))) t := by
  have h := (A.differentiableAt (x := s * t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_mul s)
  have h2 := h.const_mul (s : ℂ)
  convert h2 using 1
  · rfl
  · rw [mul_one, Complex.real_smul]

lemma b01h_K_eq {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) :
    b01h_K hab ℓ = fun x : Plane =>
      ((((2:ℝ) ^ ℓ : ℝ) : ℂ) * b01h_chk hab.1 ((2:ℝ) ^ ℓ * x 0)) *
      (((((2:ℝ) ^ ℓ) ^ 2 : ℝ) : ℂ) * b01h_chk hab.2.1 (((2:ℝ) ^ ℓ) ^ 2 * x 1)) := by
  funext x; rw [b01h_K]; ring

lemma b01h_diff_scale (A : 𝓢(ℝ, ℂ)) (s : ℝ) :
    Differentiable ℝ (fun t : ℝ => (s : ℂ) * A (s * t)) :=
  fun t => (b01h_hasDeriv_scale A s t).differentiableAt

lemma b01h_K_diff {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) :
    Differentiable ℝ (b01h_K hab ℓ) := by
  rw [b01h_K_eq]
  have h0 : Differentiable ℝ (fun x : Plane => x 0) := fun x => (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2)).differentiableAt
  have h1 : Differentiable ℝ (fun x : Plane => x 1) := fun x => (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2)).differentiableAt
  exact ((b01h_diff_scale _ _).comp h0).mul ((b01h_diff_scale _ _).comp h1)

lemma b01h_K_fderiv {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) (x v : Plane) :
    fderiv ℝ (b01h_K hab ℓ) x v =
      (v 0 • ((((2:ℝ) ^ ℓ : ℝ) : ℂ) * ((((2:ℝ) ^ ℓ : ℝ) : ℂ) *
          deriv (b01h_chk hab.1) ((2:ℝ) ^ ℓ * x 0)))) *
        (((((2:ℝ) ^ ℓ) ^ 2 : ℝ) : ℂ) * b01h_chk hab.2.1 (((2:ℝ) ^ ℓ) ^ 2 * x 1)) +
      ((((2:ℝ) ^ ℓ : ℝ) : ℂ) * b01h_chk hab.1 ((2:ℝ) ^ ℓ * x 0)) *
        (v 1 • (((((2:ℝ) ^ ℓ) ^ 2 : ℝ) : ℂ) * (((((2:ℝ) ^ ℓ) ^ 2 : ℝ) : ℂ) *
          deriv (b01h_chk hab.2.1) (((2:ℝ) ^ ℓ) ^ 2 * x 1)))) := by
  rw [b01h_K_eq]
  rw [b01h_fderiv_prod (fun t : ℝ => ((((2:ℝ) ^ ℓ : ℝ) : ℂ)) * b01h_chk hab.1 ((2:ℝ) ^ ℓ * t))
    (fun t : ℝ => (((((2:ℝ) ^ ℓ) ^ 2 : ℝ) : ℂ)) * b01h_chk hab.2.1 (((2:ℝ) ^ ℓ) ^ 2 * t))
    (b01h_diff_scale _ _) (b01h_diff_scale _ _)]
  rw [(b01h_hasDeriv_scale _ _ _).deriv, (b01h_hasDeriv_scale _ _ _).deriv]

lemma b01h_kernel_fun {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) : bandKernel a b L ε = fun x => ∑ ℓ ∈ L, ε ℓ * b01h_K hab ℓ x :=
  funext (b01h_kernel_eq hab L ε)

lemma b01h_kernel_fderiv {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) (x v : Plane) :
    fderiv ℝ (bandKernel a b L ε) x v = ∑ ℓ ∈ L, ε ℓ * fderiv ℝ (b01h_K hab ℓ) x v := by
  rw [b01h_kernel_fun hab]
  have h : HasFDerivAt (fun x => ∑ ℓ ∈ L, ε ℓ * b01h_K hab ℓ x)
      (∑ ℓ ∈ L, ε ℓ • fderiv ℝ (b01h_K hab ℓ) x) x :=
    HasFDerivAt.fun_sum fun ℓ _ => ((b01h_K_diff hab ℓ) x).hasFDerivAt.const_mul (ε ℓ)
  rw [h.fderiv]
  simp

/-! ### Decay estimates -/

lemma b01h_decay1 (f : 𝓢(ℝ, ℂ)) (N : ℕ) : ∃ C ≥ 0, ∀ t : ℝ, ‖f t‖ * (1 + |t|) ^ N ≤ C := by
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
    mul_nonneg (by positivity) (apply_nonneg _ _), fun t => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
    le_rfl le_rfl f t
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  linarith [mul_comm (‖f t‖) ((1 + |t|) ^ N)]

lemma b01h_dec_inv {f : ℝ → ℂ} {N : ℕ} {C : ℝ} (h : ∀ t, ‖f t‖ * (1 + |t|) ^ N ≤ C)
    (s t : ℝ) (hs : 0 < s) : ‖f (s * t)‖ ≤ C * ((1 + s * |t|) ^ N)⁻¹ := by
  have := h (s * t)
  rw [abs_mul, abs_of_pos hs] at this
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact this

@[simp] lemma b01h_uv00 : (unitVec 0) 0 = 1 := by simp [unitVec]

@[simp] lemma b01h_uv01 : (unitVec 0) 1 = 0 := by simp [unitVec]

@[simp] lemma b01h_uv10 : (unitVec 1) 0 = 0 := by simp [unitVec]

@[simp] lemma b01h_uv11 : (unitVec 1) 1 = 1 := by simp [unitVec]

/-- The weight `s^k (1 + s|x₀|)^{-6} (1 + s²|x₁|)^{-3}`. -/
def b01h_w (k : ℕ) (s : ℝ) (x : Plane) : ℝ :=
  s ^ k * ((1 + s * |x 0|) ^ 6)⁻¹ * ((1 + s ^ 2 * |x 1|) ^ 3)⁻¹

lemma b01h_term_bounds {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) :
    ∃ C ≥ 0, ∀ (ℓ : ℤ) (x : Plane),
      ‖b01h_K hab ℓ x‖ ≤ C * b01h_w 3 ((2:ℝ) ^ ℓ) x ∧
      ‖fderiv ℝ (b01h_K hab ℓ) x (unitVec 0)‖ ≤ C * b01h_w 4 ((2:ℝ) ^ ℓ) x ∧
      ‖fderiv ℝ (b01h_K hab ℓ) x (unitVec 1)‖ ≤ C * b01h_w 5 ((2:ℝ) ^ ℓ) x := by
  set A := b01h_chk hab.1
  set B := b01h_chk hab.2.1
  obtain ⟨CA, hCA0, hCA⟩ := b01h_decay1 A 6
  obtain ⟨CA', hCA'0, hCA'⟩ := b01h_decay1 (SchwartzMap.derivCLM ℝ ℂ A) 6
  obtain ⟨CB, hCB0, hCB⟩ := b01h_decay1 B 3
  obtain ⟨CB', hCB'0, hCB'⟩ := b01h_decay1 (SchwartzMap.derivCLM ℝ ℂ B) 3
  simp only [SchwartzMap.derivCLM_apply] at hCA' hCB'
  refine ⟨CA * CB + CA' * CB + CA * CB', by positivity, fun ℓ x => ?_⟩
  set s : ℝ := (2:ℝ) ^ ℓ with hs_def
  have hs : 0 < s := by positivity
  have hs2 : 0 < s ^ 2 := by positivity
  have nA := b01h_dec_inv hCA s (x 0) hs
  have nA' := b01h_dec_inv hCA' s (x 0) hs
  have nB := b01h_dec_inv hCB (s ^ 2) (x 1) hs2
  have nB' := b01h_dec_inv hCB' (s ^ 2) (x 1) hs2
  set P := ((1 + s * |x 0|) ^ 6)⁻¹ with hP
  set Q := ((1 + s ^ 2 * |x 1|) ^ 3)⁻¹ with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have ns : ‖((s : ℝ) : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have ns2 : ‖((s ^ 2 : ℝ) : ℂ)‖ = s ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs2.le]
  have e3 : ∀ C : ℝ, C * b01h_w 3 s x = C * (s * P) * (s ^ 2 * Q) := fun C => by
    rw [b01h_w]; ring
  have e4 : ∀ C : ℝ, C * b01h_w 4 s x = C * (s * (s * P)) * (s ^ 2 * Q) := fun C => by
    rw [b01h_w]; ring
  have e5 : ∀ C : ℝ, C * b01h_w 5 s x = C * (s * P) * (s ^ 2 * (s ^ 2 * Q)) := fun C => by
    rw [b01h_w]; ring
  have hw3 : 0 ≤ b01h_w 3 s x := by rw [b01h_w]; positivity
  have hw4 : 0 ≤ b01h_w 4 s x := by rw [b01h_w]; positivity
  have hw5 : 0 ≤ b01h_w 5 s x := by rw [b01h_w]; positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ‖b01h_K hab ℓ x‖ ≤ CA * CB * b01h_w 3 s x := by
      rw [b01h_K, norm_mul, norm_mul, norm_mul, ns, ns2]
      rw [show CA * CB * b01h_w 3 s x = s * (CA * P) * s ^ 2 * (CB * Q) by
        rw [b01h_w]; ring]
      gcongr
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hw3)
    nlinarith [mul_nonneg hCA'0 hCB0, mul_nonneg hCA0 hCB'0]
  · have h1 : ‖fderiv ℝ (b01h_K hab ℓ) x (unitVec 0)‖ ≤ CA' * CB * b01h_w 4 s x := by
      rw [b01h_K_fderiv]
      simp only [b01h_uv00, b01h_uv01, one_smul, zero_smul, mul_zero, add_zero]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, ns, ns2]
      rw [show CA' * CB * b01h_w 4 s x = s * (s * (CA' * P)) * (s ^ 2 * (CB * Q)) by
        rw [b01h_w]; ring]
      gcongr
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hw4)
    nlinarith [mul_nonneg hCA0 hCB0, mul_nonneg hCA0 hCB'0]
  · have h1 : ‖fderiv ℝ (b01h_K hab ℓ) x (unitVec 1)‖ ≤ CA * CB' * b01h_w 5 s x := by
      rw [b01h_K_fderiv]
      simp only [b01h_uv10, b01h_uv11, one_smul, zero_smul, zero_mul, zero_add]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, ns, ns2]
      rw [show CA * CB' * b01h_w 5 s x = s * (CA * P) * (s ^ 2 * (s ^ 2 * (CB' * Q))) by
        rw [b01h_w]; ring]
      gcongr
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hw5)
    nlinarith [mul_nonneg hCA0 hCB0, mul_nonneg hCA'0 hCB0]

/-! ### Dyadic summation -/

lemma b01h_core (t P : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (ht : 0 < t) (hP1 : 1 ≤ P)
    (hP6 : t ^ 6 ≤ P) : t ^ k / P ≤ min t t⁻¹ := by
  have hP : 0 < P := by linarith
  rw [div_le_iff₀ hP]
  rcases le_total t 1 with h | h
  · have h1 : t ^ k ≤ t := pow_le_of_le_one ht.le h (by omega)
    have h2 : t ≤ t⁻¹ := h.trans ((one_le_inv₀ ht).2 h)
    rw [min_eq_left h2]
    nlinarith
  · have h1 : t ^ k ≤ t ^ 5 := pow_le_pow_right₀ h hk5
    have h2 : t⁻¹ ≤ t := by
      calc t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
        _ ≤ t := h
    rw [min_eq_right h2]
    have h3 : t ^ 5 * t = t ^ 6 := by ring
    have h4 : t ^ k ≤ t⁻¹ * t ^ 6 := by
      rw [show t⁻¹ * t ^ 6 = t ^ 5 by field_simp]; exact h1
    nlinarith [inv_pos.2 ht]

lemma b01h_gauge_pos (x : Plane) (hx : x ≠ 0) : 0 < parabolicGauge x := by
  unfold parabolicGauge
  by_contra h
  push Not at h
  have h0 : x 0 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _))
  have h1' : Real.sqrt |x 1| = 0 :=
    le_antisymm ((le_max_right _ _).trans h) (Real.sqrt_nonneg _)
  have h1 : x 1 = 0 := by
    rw [Real.sqrt_eq_zero (abs_nonneg _)] at h1'; exact abs_eq_zero.1 h1'
  apply hx
  ext i; fin_cases i <;> simp [h0, h1]

lemma b01h_w_le (x : Plane) (hx : x ≠ 0) (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (s : ℝ)
    (hs : 0 < s) :
    b01h_w k s x ≤ parabolicGauge x ^ (-(k : ℤ)) *
      min (s * parabolicGauge x) (s * parabolicGauge x)⁻¹ := by
  set ρ := parabolicGauge x with hρ
  have hρ0 : 0 < ρ := b01h_gauge_pos x hx
  set t := s * ρ with ht
  have ht0 : 0 < t := by positivity
  set P := (1 + s * |x 0|) ^ 6 * (1 + s ^ 2 * |x 1|) ^ 3 with hP
  have hA1 : 1 ≤ (1 + s * |x 0|) ^ 6 := one_le_pow₀ (by have := abs_nonneg (x 0); nlinarith)
  have hB1 : 1 ≤ (1 + s ^ 2 * |x 1|) ^ 3 :=
    one_le_pow₀ (by have := abs_nonneg (x 1); nlinarith [sq_nonneg s])
  have hP1 : 1 ≤ P := by nlinarith
  have hP6 : t ^ 6 ≤ P := by
    rcases le_total (Real.sqrt |x 1|) |x 0| with h | h
    · have hρe : ρ = |x 0| := by rw [hρ, parabolicGauge, max_eq_left h]
      have : t ^ 6 ≤ (1 + s * |x 0|) ^ 6 := by
        apply pow_le_pow_left₀ ht0.le; rw [ht, hρe]; linarith
      nlinarith
    · have hρe : ρ = Real.sqrt |x 1| := by rw [hρ, parabolicGauge, max_eq_right h]
      have hsq : ρ ^ 2 = |x 1| := by rw [hρe, Real.sq_sqrt (abs_nonneg _)]
      have ht2 : t ^ 2 = s ^ 2 * |x 1| := by rw [ht, mul_pow, hsq]
      have : t ^ 6 ≤ (1 + s ^ 2 * |x 1|) ^ 3 := by
        rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, ht2]
        apply pow_le_pow_left₀ (by positivity); linarith
      nlinarith
  have hcore := b01h_core t P k hk1 hk5 ht0 hP1 hP6
  have hw : b01h_w k s x = ρ ^ (-(k : ℤ)) * (t ^ k / P) := by
    rw [b01h_w, ht, hP, zpow_neg, zpow_natCast, mul_pow]
    field_simp
  rw [hw]
  exact mul_le_mul_of_nonneg_left hcore (by positivity)

lemma b01h_geom_summable :
    Summable (fun j : ℤ => ((1:ℝ) / 2) ^ j.natAbs) := by
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩
  · simpa using summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  · simpa using summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)

lemma b01h_min_le (ρ : ℝ) (n ℓ : ℤ) (h1 : (2:ℝ) ^ n ≤ ρ) (h2 : ρ < (2:ℝ) ^ (n + 1)) :
    min ((2:ℝ) ^ ℓ * ρ) ((2:ℝ) ^ ℓ * ρ)⁻¹ ≤ 2 * ((1:ℝ) / 2) ^ (ℓ + n).natAbs := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h1
  have hlo : (2:ℝ) ^ (ℓ + n) ≤ (2:ℝ) ^ ℓ * ρ := by
    rw [zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hhi : (2:ℝ) ^ ℓ * ρ < 2 * (2:ℝ) ^ (ℓ + n) := by
    rw [zpow_add₀ (by norm_num)]
    have := mul_lt_mul_of_pos_left h2 (by positivity : (0:ℝ) < 2 ^ ℓ)
    rw [zpow_add₀ (by norm_num), zpow_one] at this
    linarith
  rcases le_total 0 (ℓ + n) with hj | hj
  · have e : (2:ℝ) ^ (ℓ + n) = 2 ^ (ℓ + n).natAbs := by
      rw [← zpow_natCast, Int.natAbs_of_nonneg hj]
    have hpos : (0:ℝ) < 2 ^ (ℓ + n) := by positivity
    calc min ((2:ℝ) ^ ℓ * ρ) ((2:ℝ) ^ ℓ * ρ)⁻¹ ≤ ((2:ℝ) ^ ℓ * ρ)⁻¹ := min_le_right _ _
      _ ≤ ((2:ℝ) ^ (ℓ + n))⁻¹ := inv_anti₀ hpos hlo
      _ = ((1:ℝ) / 2) ^ (ℓ + n).natAbs := by rw [e, one_div, inv_pow]
      _ ≤ 2 * ((1:ℝ) / 2) ^ (ℓ + n).natAbs := by
        have : (0:ℝ) ≤ ((1:ℝ) / 2) ^ (ℓ + n).natAbs := by positivity
        linarith
  · have e : (2:ℝ) ^ (ℓ + n) = ((1:ℝ) / 2) ^ (ℓ + n).natAbs := by
      rw [one_div, inv_pow, ← zpow_natCast, Int.ofNat_natAbs_of_nonpos hj, zpow_neg, inv_inv]
    calc min ((2:ℝ) ^ ℓ * ρ) ((2:ℝ) ^ ℓ * ρ)⁻¹ ≤ (2:ℝ) ^ ℓ * ρ := min_le_left _ _
      _ ≤ 2 * (2:ℝ) ^ (ℓ + n) := hhi.le
      _ = _ := by rw [e]

lemma b01h_dyadic : ∃ C0 ≥ (0:ℝ), ∀ ρ : ℝ, 0 < ρ → ∀ L : Finset ℤ,
    ∑ ℓ ∈ L, min ((2:ℝ) ^ ℓ * ρ) ((2:ℝ) ^ ℓ * ρ)⁻¹ ≤ C0 := by
  set g : ℤ → ℝ := fun j => ((1:ℝ) / 2) ^ j.natAbs
  have hg : Summable g := b01h_geom_summable
  refine ⟨2 * ∑' j, g j, mul_nonneg (by norm_num) (tsum_nonneg fun j => by positivity),
    fun ρ hρ L => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hρ (by norm_num : (1:ℝ) < 2)
  have hgs : Summable (fun ℓ : ℤ => g (ℓ + n)) := hg.comp_injective (add_left_injective n)
  calc ∑ ℓ ∈ L, min ((2:ℝ) ^ ℓ * ρ) ((2:ℝ) ^ ℓ * ρ)⁻¹ ≤ ∑ ℓ ∈ L, 2 * g (ℓ + n) :=
        Finset.sum_le_sum fun ℓ _ => b01h_min_le ρ n ℓ hn1 hn2
    _ = 2 * ∑ ℓ ∈ L, g (ℓ + n) := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' ℓ, g (ℓ + n) := by
        gcongr
        exact hgs.sum_le_tsum L (fun _ _ => by positivity)
    _ = 2 * ∑' j, g j := by congr 1; exact (Equiv.addRight n).tsum_eq g

/-! ### `random_parabolic_band_kernel_bounds`, parts 4 and 5 -/

lemma b01h_sum_bound (C1 C0 : ℝ)
    (hC1 : 0 ≤ C1) (hC0 : ∀ ρ : ℝ, 0 < ρ → ∀ L : Finset ℤ,
      ∑ ℓ ∈ L, min ((2:ℝ) ^ ℓ * ρ) ((2:ℝ) ^ ℓ * ρ)⁻¹ ≤ C0)
    (L : Finset ℤ) (ε : ℤ → ℂ) (hε : IsSigns ε) (x : Plane) (hx : x ≠ 0) (k : ℕ)
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (F : ℤ → ℂ)
    (hF : ∀ ℓ, ‖F ℓ‖ ≤ C1 * b01h_w k ((2:ℝ) ^ ℓ) x) :
    ‖∑ ℓ ∈ L, ε ℓ * F ℓ‖ ≤ C1 * C0 * parabolicGauge x ^ (-(k : ℤ)) := by
  have hρ := b01h_gauge_pos x hx
  have hpk : 0 ≤ parabolicGauge x ^ (-(k : ℤ)) := by positivity
  calc ‖∑ ℓ ∈ L, ε ℓ * F ℓ‖ ≤ ∑ ℓ ∈ L, ‖ε ℓ * F ℓ‖ := norm_sum_le _ _
    _ ≤ ∑ ℓ ∈ L, C1 * (parabolicGauge x ^ (-(k : ℤ)) *
          min ((2:ℝ) ^ ℓ * parabolicGauge x) ((2:ℝ) ^ ℓ * parabolicGauge x)⁻¹) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have he : ‖ε ℓ‖ = 1 := by rcases hε ℓ with h | h <;> simp [h]
        rw [norm_mul, he, one_mul]
        exact (hF ℓ).trans (mul_le_mul_of_nonneg_left
          (b01h_w_le x hx k hk1 hk5 _ (by positivity)) hC1)
    _ = C1 * parabolicGauge x ^ (-(k : ℤ)) *
          ∑ ℓ ∈ L, min ((2:ℝ) ^ ℓ * parabolicGauge x) ((2:ℝ) ^ ℓ * parabolicGauge x)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
    _ ≤ C1 * parabolicGauge x ^ (-(k : ℤ)) * C0 :=
        mul_le_mul_of_nonneg_left (hC0 _ hρ L) (by positivity)
    _ = C1 * C0 * parabolicGauge x ^ (-(k : ℤ)) := by ring

/-! ### `random_parabolic_band_kernel_bounds`, part 3: the kernel representation -/

lemma b01h_bandSum_cont {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) : Continuous (bandSum a b L ε) := by
  have ha : Continuous a := (hab.1.1 0).continuous
  have hb : Continuous b := (hab.2.1.1 0).continuous
  unfold bandSum bandSymbol
  fun_prop

lemma b01h_norm_le (ξ : Plane) : ‖ξ‖ ≤ |ξ 0| + |ξ 1| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1)]

lemma b01h_symb_zero {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) (ξ : Plane)
    (hξ : 3 * (2:ℝ) ^ ℓ + 6 * ((2:ℝ) ^ ℓ) ^ 2 < ‖ξ‖) : bandSymbol a b ℓ ξ = 0 := by
  by_contra hne
  unfold bandSymbol at hne
  have h1 : a ((2:ℝ) ^ (-ℓ) * ξ 0) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : b ((2:ℝ) ^ (-(2 * ℓ)) * ξ 1) ≠ 0 := right_ne_zero_of_mul hne
  have m1 := hab.1.2.2 (subset_tsupport _ h1)
  have m2 := hab.2.1.2.2 (subset_tsupport _ h2)
  have c1 : 0 < (2:ℝ) ^ (-ℓ) := by positivity
  have c2 : 0 < (2:ℝ) ^ (-(2 * ℓ)) := by positivity
  have e1 : (2:ℝ) ^ (-ℓ) * (2:ℝ) ^ ℓ = 1 := by
    rw [← b01h_pow_inv1 ℓ, mul_inv_cancel₀ c1.ne']
  have e2 : (2:ℝ) ^ (-(2 * ℓ)) * ((2:ℝ) ^ ℓ) ^ 2 = 1 := by
    rw [← b01h_pow_inv2 ℓ, mul_inv_cancel₀ c2.ne']
  have hs : 0 < (2:ℝ) ^ ℓ := by positivity
  have x0 : |ξ 0| < 3 * (2:ℝ) ^ ℓ := by
    have p0 : 0 < ξ 0 := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos c1.le h
      linarith [m1.1]
    rw [abs_of_pos p0]
    have : (2:ℝ) ^ ℓ * ((2:ℝ) ^ (-ℓ) * ξ 0) < (2:ℝ) ^ ℓ * 3 := mul_lt_mul_of_pos_left m1.2 hs
    have e : (2:ℝ) ^ ℓ * ((2:ℝ) ^ (-ℓ) * ξ 0) = ξ 0 := by
      rw [← mul_assoc, mul_comm ((2:ℝ) ^ ℓ), e1, one_mul]
    linarith
  have x1 : |ξ 1| < 6 * ((2:ℝ) ^ ℓ) ^ 2 := by
    have p1 : 0 < ξ 1 := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos c2.le h
      linarith [m2.1]
    rw [abs_of_pos p1]
    have hs2 : 0 < ((2:ℝ) ^ ℓ) ^ 2 := by positivity
    have : ((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ (-(2 * ℓ)) * ξ 1) < ((2:ℝ) ^ ℓ) ^ 2 * 6 :=
      mul_lt_mul_of_pos_left m2.2 hs2
    have e : ((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ (-(2 * ℓ)) * ξ 1) = ξ 1 := by
      rw [← mul_assoc, mul_comm (((2:ℝ) ^ ℓ) ^ 2), e2, one_mul]
    linarith
  linarith [b01h_norm_le ξ]

lemma b01h_hcs {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ) (ε : ℤ → ℂ) :
    HasCompactSupport (bandSum a b L ε) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane)
    (∑ ℓ ∈ L, (3 * (2:ℝ) ^ ℓ + 6 * ((2:ℝ) ^ ℓ) ^ 2))) fun ξ hξ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  unfold bandSum
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  rw [b01h_symb_zero hab ℓ ξ, mul_zero]
  refine lt_of_le_of_lt ?_ hξ
  exact Finset.single_le_sum (f := fun ℓ => 3 * (2:ℝ) ^ ℓ + 6 * ((2:ℝ) ^ ℓ) ^ 2)
    (fun i _ => by positivity) hℓ

open SchwartzMap in
lemma b01h_L2inv_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : V → ℂ) (h1 : Integrable h) (h2 : MemLp h 2) :
    ((Lp.fourierTransformₗᵢ V ℂ).symm (h2.toLp h) : V → ℂ) =ᵐ[volume] 𝓕⁻ h := by
  have hflip : ∀ g : 𝓢(V, ℂ), ∫ x, g x • 𝓕⁻ h x = ∫ x, 𝓕⁻ (g : V → ℂ) x • h x := by
    intro g
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (μ := volume) (ν := volume) (L := -innerₗ V) (f := h) (g := (g : V → ℂ))
      Real.continuous_fourierChar (((continuous_inner (𝕜 := ℝ) (E := V)).neg).congr
        (fun p => by simp)) h1 g.integrable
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

lemma b01h_asL2_of {d : ℕ} (g : X d → ℂ) (hg : MemLp g 2) : asL2 g = hg.toLp g := by
  unfold asL2; split_ifs with h
  · rfl
  · exact absurd hg h

lemma b01h_inner_plane (ξ x : Plane) : inner ℝ ξ x = x 0 * ξ 0 + x 1 * ξ 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma b01h_inv_plane (h : Plane → ℂ) (x : Plane) :
    𝓕⁻ h x = ∫ ξ, h ξ * character (x 0 * ξ 0 + x 1 * ξ 1) := by
  rw [Real.fourierInv_eq]
  congr 1; ext ξ
  rw [Circle.smul_def, ← b01h_char_eq, smul_eq_mul, mul_comm, b01h_inner_plane]

/-- `random_parabolic_band_kernel_bounds`, part 3: the `L²` multiplier
    `multiplierL2 (bandSum a b L ε)` is convolution with `bandKernel a b L ε`. -/
lemma b01_kernel_rep {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) (f : Plane → ℂ) (hf : MemLp f 2 volume) :
    (multiplierL2 (bandSum a b L ε) (asL2 f) : Plane → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, bandKernel a b L ε (x - y) * f y := by
  set m := bandSum a b L ε with hm_def
  have hmc : Continuous m := b01h_bandSum_cont hab L ε
  have hms : HasCompactSupport m := b01h_hcs hab L ε
  obtain ⟨Cm, hCm⟩ := hmc.bounded_above_of_compact_support hms
  have hm1 : Integrable m := hmc.integrable_of_hasCompactSupport hms
  have hm2 : MemLp m 2 volume := hmc.memLp_of_hasCompactSupport hms
  set F : Plane → ℂ := (Lp.fourierTransformₗᵢ (X 2) ℂ (asL2 f) : Plane → ℂ) with hF_def
  have hF2 : MemLp F 2 volume := Lp.memLp _
  have hmF1 : Integrable (fun ξ => m ξ * F ξ) := hm2.integrable_mul hF2
  have hmF2 : MemLp (fun ξ => m ξ * F ξ) 2 volume :=
    MemLp.of_le_mul hF2 (hmc.aestronglyMeasurable.mul hF2.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCm ξ) (norm_nonneg _))
  have hrep : multiplierL2 m (asL2 f) =
      (Lp.fourierTransformₗᵢ (X 2) ℂ).symm (hmF2.toLp _) := by
    unfold multiplierL2; rw [b01h_asL2_of _ hmF2]
  rw [hrep]
  filter_upwards [b01h_L2inv_ae _ hmF1 hmF2] with x hx
  rw [hx, b01h_inv_plane]
  -- the test function in frequency
  set G : Plane → ℂ := fun ξ => conj (m ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) with hG_def
  have hGc : Continuous G := by
    rw [hG_def]
    exact Complex.continuous_conj.comp (hmc.mul (continuous_character.comp (by fun_prop)))
  have hGn : ∀ ξ, ‖G ξ‖ = ‖m ξ‖ := fun ξ => by
    simp only [G, Complex.norm_conj, norm_mul, norm_character, mul_one]
  have hG1 : Integrable G :=
    hm1.norm.mono' hGc.aestronglyMeasurable (ae_of_all _ fun ξ => (hGn ξ).le)
  have hG2 : MemLp G 2 volume :=
    hm2.of_le hGc.aestronglyMeasurable (ae_of_all _ fun ξ => (hGn ξ).le)
  set g := (Lp.fourierTransformₗᵢ (X 2) ℂ).symm (hG2.toLp G) with hg_def
  have hpt : ∀ y : Plane, conj (𝓕⁻ G y) = bandKernel a b L ε (x - y) := by
    intro y
    rw [b01h_inv_plane, ← integral_conj, bandKernel]
    congr 1; ext ξ
    simp only [G, map_mul, Complex.conj_conj, PiLp.sub_apply]
    rw [← b01h_char_neg]
    have : x 0 * ξ 0 + x 1 * ξ 1 = (x 0 - y 0) * ξ 0 + (x 1 - y 1) * ξ 1 +
        (y 0 * ξ 0 + y 1 * ξ 1) := by ring
    rw [this, character_add (( x 0 - y 0) * ξ 0 + (x 1 - y 1) * ξ 1), ← hm_def]
    have h2 : character (-(y 0 * ξ 0 + y 1 * ξ 1)) * character (y 0 * ξ 0 + y 1 * ξ 1) = 1 := by
      rw [← character_add, neg_add_cancel]; simp [character]
    linear_combination (m ξ * character ((x 0 - y 0) * ξ 0 + (x 1 - y 1) * ξ 1)) * h2
  have hL : inner ℂ g (asL2 f) = ∫ y, bandKernel a b L ε (x - y) * f y := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [b01h_L2inv_ae G hG1 hG2, hf.coeFn_toLp] with y hy1 hy2
    rw [← hg_def] at hy1
    rw [RCLike.inner_apply, hy1, b01h_asL2_of f hf, hy2, hpt, mul_comm]
  have hR : inner ℂ g (asL2 f) = ∫ ξ, m ξ * F ξ * character (x 0 * ξ 0 + x 1 * ξ 1) := by
    rw [← (Lp.fourierTransformₗᵢ (X 2) ℂ).inner_map_map g (asL2 f), hg_def,
      LinearIsometryEquiv.apply_symm_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG2.coeFn_toLp] with ξ hξ
    rw [RCLike.inner_apply, hξ]
    simp only [G, Complex.conj_conj, ← hF_def]
    ring
  rw [← hR, hL]

/-- `random_parabolic_band_kernel_bounds`, part 4: `bandKernel` is the inverse Fourier transform of a `C_c^∞`
    function, hence smooth (differentiate under the integral; the integrand's
    spatial derivative is bounded by `2π |ξ| |m(ξ)|`, integrable since `m` has compact support). -/
lemma b01_differentiable {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) : Differentiable ℝ (bandKernel a b L ε) := by
  rw [b01h_kernel_fun hab]
  have hK := b01h_K_diff hab
  fun_prop

/-- `random_parabolic_band_kernel_bounds`, part 5: the anisotropic size/derivative bounds,
    uniform in `L` and the signs. Write `bandKernel a b L ε = ∑_{ℓ ∈ L} ε_ℓ K_ℓ` with
    `K_ℓ(x) = 2^{3ℓ} ǎ(2^ℓ x₁) b̌(2^{2ℓ} x₂)` (`ǎ, b̌` Schwartz), so
    `|∂^α K_ℓ(x)| ≤ C_N 2^{(3 + α₁ + 2α₂)ℓ} (1 + 2^ℓ ρ(x))^{-N}` (use decay of order `2N`
    in the second variable); then sum the dyadic series with `N = 6`:
    `∑_ℓ 2^{kℓ} (1 + 2^ℓ r)^{-6} ≤ C_k r^{-k}` for `k = 3, 4, 5`. -/
lemma b01_decay {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) :
    ∃ C > 0, ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε → ∀ x : Plane, x ≠ 0 →
      ‖bandKernel a b L ε x‖ ≤ C * parabolicGauge x ^ (-3 : ℤ) ∧
      ‖fderiv ℝ (bandKernel a b L ε) x (unitVec 0)‖ ≤ C * parabolicGauge x ^ (-4 : ℤ) ∧
      ‖fderiv ℝ (bandKernel a b L ε) x (unitVec 1)‖ ≤ C * parabolicGauge x ^ (-5 : ℤ) := by
  obtain ⟨C1, hC1, hT⟩ := b01h_term_bounds hab
  obtain ⟨C0, hC0, hD⟩ := b01h_dyadic
  refine ⟨C1 * C0 + 1, by positivity, fun L ε hε x hx => ?_⟩
  have hρ := b01h_gauge_pos x hx
  have up : ∀ k : ℤ, C1 * C0 * parabolicGauge x ^ k ≤ (C1 * C0 + 1) * parabolicGauge x ^ k :=
    fun k => mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [b01h_kernel_eq hab]
    exact (b01h_sum_bound C1 C0 hC1 hD L ε hε x hx 3 (by norm_num) (by norm_num) _
      fun ℓ => (hT ℓ x).1).trans (up _)
  · rw [b01h_kernel_fderiv hab]
    exact (b01h_sum_bound C1 C0 hC1 hD L ε hε x hx 4 (by norm_num) (by norm_num) _
      fun ℓ => (hT ℓ x).2.1).trans (up _)
  · rw [b01h_kernel_fderiv hab]
    exact (b01h_sum_bound C1 C0 hC1 hD L ε hε x hx 5 (by norm_num) (by norm_num) _
      fun ℓ => (hT ℓ x).2.2).trans (up _)

/-- Uniform symbol/L² bound, the convolution-kernel identity, and the
    anisotropic size and coordinate-derivative bounds of the kernel, with one
    constant uniform over all finite band sets `L` and all signs. -/
theorem random_parabolic_band_kernel_bounds (a b : ℝ → ℂ)
    (hab : AdmissibleBandCutoffs a b) :
    ∃ C > 0, ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε →
      (∀ ξ, ‖bandSum a b L ε ξ‖ ≤ C) ∧
      (∀ f : Lp ℂ 2 (volume : Measure Plane),
        ‖multiplierL2 (bandSum a b L ε) f‖ ≤ C * ‖f‖) ∧
      (∀ f : Plane → ℂ, MemLp f 2 volume →
        (multiplierL2 (bandSum a b L ε) (asL2 f) : Plane → ℂ) =ᵐ[volume]
          fun x ↦ ∫ y, bandKernel a b L ε (x - y) * f y) ∧
      Differentiable ℝ (bandKernel a b L ε) ∧
      ∀ x : Plane, x ≠ 0 →
        ‖bandKernel a b L ε x‖ ≤ C * parabolicGauge x ^ (-3 : ℤ) ∧
        ‖fderiv ℝ (bandKernel a b L ε) x (unitVec 0)‖ ≤ C * parabolicGauge x ^ (-4 : ℤ) ∧
        ‖fderiv ℝ (bandKernel a b L ε) x (unitVec 1)‖ ≤ C * parabolicGauge x ^ (-5 : ℤ) := by
  obtain ⟨C1, hC1, hsym⟩ := b01_symbol_bdd hab
  obtain ⟨C2, hC2, hdec⟩ := b01_decay hab
  have hg : ∀ x : Plane, x ≠ 0 → 0 < parabolicGauge x := by
    intro x hx
    unfold parabolicGauge
    by_contra h
    push Not at h
    have h0 : x 0 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _))
    have h1' : Real.sqrt |x 1| = 0 :=
      le_antisymm ((le_max_right _ _).trans h) (Real.sqrt_nonneg _)
    have h1 : x 1 = 0 := by
      rw [Real.sqrt_eq_zero (abs_nonneg _)] at h1'; exact abs_eq_zero.1 h1'
    apply hx
    ext i; fin_cases i <;> simp [h0, h1]
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun L ε hε => ⟨fun ξ => ?_, fun f => ?_,
    fun f hf => b01_kernel_rep hab L ε f hf, b01_differentiable hab L ε, fun x hx => ?_⟩⟩
  · exact (hsym L ε hε ξ).trans (le_max_left _ _)
  · exact b01_l2 (b01_bandSum_cont hab L ε) (hC1.le.trans (le_max_left _ _))
      (fun ξ => (hsym L ε hε ξ).trans (le_max_left _ _)) f
  · obtain ⟨d1, d2, d3⟩ := hdec L ε hε x hx
    have hρ := hg x hx
    refine ⟨d1.trans ?_, d2.trans ?_, d3.trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The closed parabolic box with center `c` and scale `s`: sides `s` and `s²`. -/
def b02_parBox (c : Plane) (s : ℝ) : Set Plane :=
  {y | |y 0 - c 0| ≤ s / 2 ∧ |y 1 - c 1| ≤ s ^ 2 / 2}

/-- Parabolic input-variable Hörmander condition: for every parabolic box (center `c`,
    scale `s`) and `y` in it, `∫_{ρ(x - c) > Cdil s} ‖K(x,y) - K(x,c)‖ dx ≤ A`. -/
def b02_HormanderPar (Cdil A : ℝ) (K : Plane → Plane → ℂ) : Prop :=
  ∀ (c : Plane) (s : ℝ), 0 < s → ∀ y ∈ b02_parBox c s,
    ∫⁻ x in {x | Cdil * s < parabolicGauge (x - c)}, ‖K x y - K x c‖ₑ ≤ ENNReal.ofReal A

lemma b02cz_cont0 : Continuous fun x : Plane => x 0 := by fun_prop

lemma b02cz_cont1 : Continuous fun x : Plane => x 1 := by fun_prop

lemma b02cz_gauge_cont : Continuous parabolicGauge := by
  unfold parabolicGauge
  exact (continuous_abs.comp b02cz_cont0).max
    (Real.continuous_sqrt.comp (continuous_abs.comp b02cz_cont1))

lemma b02cz_vol_prod (S0 S1 : Set ℝ) :
    volume {x : Plane | x 0 ∈ S0 ∧ x 1 ∈ S1} = volume S0 * volume S1 := by
  rw [← m02_P_mp.measure_preimage_equiv]
  have : m02P ⁻¹' {x : Plane | x 0 ∈ S0 ∧ x 1 ∈ S1} = S0 ×ˢ S1 := by
    ext ⟨u, v⟩; simp [m02_P_apply]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]

lemma b02cz_pow2_two (k : ℤ) : pow2 (2 * k) = pow2 k ^ 2 := by
  rw [pow2, pow2, mul_comm, zpow_mul]; norm_cast

/-- Parabolic dyadic boxes `(k, i, j)`: `[i 2^k, (i+1) 2^k) × [j 4^k, (j+1) 4^k)`. -/
abbrev b02czBox := ℤ × ℤ × ℤ

def b02czSet (Q : b02czBox) : Set Plane :=
  {x | x 0 ∈ (Cell.mk Q.1 Q.2.1 0).set ∧ x 1 ∈ (Cell.mk (2 * Q.1) Q.2.2 0).set}

def b02czSide (Q : b02czBox) : ℝ := pow2 Q.1

def b02czCenter (Q : b02czBox) : Plane :=
  point (Cell.mk Q.1 Q.2.1 0).center (Cell.mk (2 * Q.1) Q.2.2 0).center

lemma b02cz_side_pos (Q : b02czBox) : 0 < b02czSide Q := pow2_pos _

lemma b02cz_meas_set (Q : b02czBox) : MeasurableSet (b02czSet Q) := by
  have : b02czSet Q = (fun x : Plane => x 0) ⁻¹' (Cell.mk Q.1 Q.2.1 0).set ∩
      (fun x : Plane => x 1) ⁻¹' (Cell.mk (2 * Q.1) Q.2.2 0).set := rfl
  rw [this]
  exact (measurableSet_Ico.preimage b02cz_cont0.measurable).inter
    (measurableSet_Ico.preimage b02cz_cont1.measurable)

lemma b02cz_vol (Q : b02czBox) : volume (b02czSet Q) = ENNReal.ofReal (b02czSide Q ^ 3) := by
  rw [b02czSet, b02cz_vol_prod, Cell.set_eq, Cell.set_eq, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by simp [(pow2_pos _).le])]
  congr 1
  simp only [add_sub_cancel_left]
  rw [b02cz_pow2_two, b02czSide]; ring

lemma b02cz_vol_pos (Q : b02czBox) : 0 < volume (b02czSet Q) := by
  rw [b02cz_vol]; exact ENNReal.ofReal_pos.mpr (pow_pos (b02cz_side_pos Q) _)

lemma b02cz_vol_ne_top (Q : b02czBox) : volume (b02czSet Q) ≠ ∞ := by
  rw [b02cz_vol]; exact ENNReal.ofReal_ne_top

lemma b02cz_nested (Q Q' : b02czBox) (hk : Q.1 ≤ Q'.1) (x : Plane)
    (hx : x ∈ b02czSet Q) (hx' : x ∈ b02czSet Q') : b02czSet Q ⊆ b02czSet Q' := by
  intro y hy
  refine ⟨?_, ?_⟩
  · rcases Cell.nested_aux (Cell.mk Q.1 Q.2.1 0) (Cell.mk Q'.1 Q'.2.1 0) rfl hk with h | h
    · exact absurd hx'.1 (Set.disjoint_left.mp h hx.1)
    · exact h hy.1
  · rcases Cell.nested_aux (Cell.mk (2 * Q.1) Q.2.2 0) (Cell.mk (2 * Q'.1) Q'.2.2 0) rfl
      (by simp only; omega) with h | h
    · exact absurd hx'.2 (Set.disjoint_left.mp h hx.2)
    · exact h hy.2

lemma b02cz_eq_of_k (Q Q' : b02czBox) (hk : Q.1 = Q'.1) (x : Plane)
    (hx : x ∈ b02czSet Q) (hx' : x ∈ b02czSet Q') : Q = Q' := by
  obtain ⟨k, i, j⟩ := Q
  obtain ⟨k', i', j'⟩ := Q'
  simp only at hk
  subst hk
  have h1 := Cell.index_unique k 0 (x 0) i i' hx.1 hx'.1
  have h2 := Cell.index_unique (2 * k) 0 (x 1) j j' hx.2 hx'.2
  subst h1; subst h2; rfl

lemma b02cz_cell_floor (k : ℤ) (u : ℝ) : u ∈ (Cell.mk k ⌊u / pow2 k⌋ 0).set := by
  rw [Cell.mem_set_iff]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma b02cz_at (k : ℤ) (x : Plane) : ∃ Q : b02czBox, Q.1 = k ∧ x ∈ b02czSet Q :=
  ⟨(k, ⌊x 0 / pow2 k⌋, ⌊x 1 / pow2 (2 * k)⌋), rfl, b02cz_cell_floor _ _, b02cz_cell_floor _ _⟩

lemma b02cz_parent (Q : b02czBox) :
    ∃ P : b02czBox, P.1 = Q.1 + 1 ∧ b02czSet Q ⊆ b02czSet P := by
  obtain ⟨m, hm⟩ := Cell.exists_parent Q.1 Q.2.1 0
  obtain ⟨m1, hm1⟩ := Cell.exists_parent (2 * Q.1) Q.2.2 0
  obtain ⟨m2, hm2⟩ := Cell.exists_parent (2 * Q.1 + 1) m1 0
  refine ⟨(Q.1 + 1, m, m2), rfl, fun x hx => ⟨hm hx.1, ?_⟩⟩
  have e : 2 * (Q.1 + 1) = 2 * Q.1 + 1 + 1 := by ring
  show x 1 ∈ (Cell.mk (2 * (Q.1 + 1)) m2 0).set
  rw [e]; exact hm2 (hm1 hx.2)

lemma b02cz_cell_center (k n : ℤ) (u : ℝ) (hu : u ∈ (Cell.mk k n 0).set) :
    |u - (Cell.mk k n 0).center| ≤ pow2 k / 2 := by
  rw [Cell.set_eq] at hu
  obtain ⟨h1, h2⟩ := hu
  rw [abs_le]
  simp only [Cell.center, Cell.length] at *
  constructor <;> linarith

lemma b02cz_sub_parBox (Q : b02czBox) : b02czSet Q ⊆ b02_parBox (b02czCenter Q) (b02czSide Q) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · simpa [b02czCenter, b02czSide] using b02cz_cell_center _ _ _ hx.1
  · have := b02cz_cell_center _ _ _ hx.2
    rw [b02cz_pow2_two] at this
    simpa [b02czCenter, b02czSide] using this

lemma b02cz_parBox_closed (c : Plane) (s : ℝ) : IsClosed (b02_parBox c s) := by
  have : b02_parBox c s = {y : Plane | |y 0 - c 0| ≤ s / 2} ∩ {y : Plane | |y 1 - c 1| ≤ s ^ 2 / 2} :=
    rfl
  rw [this]
  exact (isClosed_le (continuous_abs.comp (b02cz_cont0.sub continuous_const)) continuous_const).inter
    (isClosed_le (continuous_abs.comp (b02cz_cont1.sub continuous_const)) continuous_const)

lemma b02cz_parBox_compact (c : Plane) (s : ℝ) : IsCompact (b02_parBox c s) := by
  refine (m03_isCompact_cubeAround c (le_max_left 0 (max s (s ^ 2)) |>.trans le_rfl)).of_isClosed_subset
    (b02cz_parBox_closed c s) ?_
  · intro y hy i
    fin_cases i
    · simp only [Fin.zero_eta]
      have := hy.1
      have h : s ≤ max s (s ^ 2) := le_max_left _ _
      have h' : max s (s ^ 2) ≤ max 0 (max s (s ^ 2)) := le_max_right _ _
      linarith
    · simp only [Fin.mk_one]
      have := hy.2
      have h : s ^ 2 ≤ max s (s ^ 2) := le_max_right _ _
      have h' : max s (s ^ 2) ≤ max 0 (max s (s ^ 2)) := le_max_right _ _
      linarith

lemma b02cz_gauge_parBox {c y : Plane} {s : ℝ} (hs : 0 ≤ s) (hy : y ∈ b02_parBox c s) :
    parabolicGauge (y - c) ≤ s := by
  unfold parabolicGauge
  simp only [PiLp.sub_apply]
  refine max_le (by linarith [hy.1]) ?_
  rw [Real.sqrt_le_left hs]
  nlinarith [hy.2]

lemma b02cz_gauge_ball_vol (c : Plane) {t : ℝ} (ht : 0 ≤ t) :
    volume {x | parabolicGauge (x - c) ≤ t} ≤ ENNReal.ofReal (4 * t ^ 3) := by
  have hsub : {x | parabolicGauge (x - c) ≤ t} ⊆
      {x : Plane | x 0 ∈ Icc (c 0 - t) (c 0 + t) ∧ x 1 ∈ Icc (c 1 - t ^ 2) (c 1 + t ^ 2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, parabolicGauge, PiLp.sub_apply, max_le_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    rw [Real.sqrt_le_left ht] at h2
    rw [abs_le] at h1 h2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [b02cz_vol_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma b02cz_dist_small (Q : b02czBox) (hk : Q.1 ≤ 0) {x y : Plane} (hx : x ∈ b02czSet Q)
    (hy : y ∈ b02czSet Q) : dist x y ≤ 4 * b02czSide Q := by
  have hs := b02cz_side_pos Q
  have hs1 : b02czSide Q ≤ 1 := by
    unfold b02czSide pow2; exact zpow_le_one_of_nonpos₀ (by norm_num) hk
  have hsub : b02czSet Q ⊆ cubeAround (b02czCenter Q) (b02czSide Q) := by
    intro z hz i
    have h := b02cz_sub_parBox Q hz
    fin_cases i
    · exact h.1
    · have := h.2
      have : b02czSide Q ^ 2 ≤ b02czSide Q := by nlinarith
      show |z 1 - b02czCenter Q 1| ≤ _
      linarith
  have h1 := m03_dist_le hs.le (hsub hx)
  have h2 := m03_dist_le hs.le (hsub hy)
  push_cast at h1 h2
  linarith [dist_triangle_right x y (b02czCenter Q)]

lemma b02cz_finite_meets (Ks : Finset ℤ) (R : ℝ) :
    {Q : b02czBox | Q.1 ∈ Ks ∧ (b02czSet Q ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
  have hbd : ∀ (k : ℤ) (n : ℤ) (u : ℝ), u ∈ (Cell.mk k n 0).set → |u| ≤ R →
      n ∈ Finset.Icc (-((⌈R / pow2 k⌉₊ : ℤ) + 1)) ((⌈R / pow2 k⌉₊ : ℤ) + 1) := by
    intro k n u hu huR
    rw [Finset.mem_Icc]
    have hp := pow2_pos k
    rw [Cell.mem_set_iff] at hu
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero] at hu
    have h1 : u / pow2 k ≤ R / pow2 k := div_le_div_of_nonneg_right (le_of_abs_le huR) hp.le
    have h2 : -(R / pow2 k) ≤ u / pow2 k := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le huR) hp.le
    have h3 : R / pow2 k ≤ (⌈R / pow2 k⌉₊ : ℝ) := Nat.le_ceil _
    constructor
    · have : (-(((⌈R / pow2 k⌉₊ : ℤ) : ℝ) + 1)) < (n : ℝ) + 1 := by push_cast; linarith
      have : -((⌈R / pow2 k⌉₊ : ℤ) + 1) < n + 1 := by exact_mod_cast this
      omega
    · have : (n : ℝ) ≤ ((⌈R / pow2 k⌉₊ : ℤ) : ℝ) := by push_cast; linarith
      have : n ≤ (⌈R / pow2 k⌉₊ : ℤ) := by exact_mod_cast this
      omega
  have hsub : {Q : b02czBox | Q.1 ∈ Ks ∧ (b02czSet Q ∩ Metric.closedBall 0 R).Nonempty} ⊆
      ⋃ k ∈ Ks, (fun ij : ℤ × ℤ => ((k, ij) : b02czBox)) ''
        ((Finset.Icc (-((⌈R / pow2 k⌉₊ : ℤ) + 1)) ((⌈R / pow2 k⌉₊ : ℤ) + 1) ×ˢ
          Finset.Icc (-((⌈R / pow2 (2 * k)⌉₊ : ℤ) + 1)) ((⌈R / pow2 (2 * k)⌉₊ : ℤ) + 1) :
            Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨k, i, j⟩ ⟨hk, x, hxQ, hxB⟩
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    have hxR : ∀ m : Fin 2, |x m| ≤ R := by
      intro m
      have := PiLp.norm_apply_le x m
      rw [Real.norm_eq_abs] at this
      exact this.trans (by simpa using hxB)
    exact ⟨k, hk, (i, j), ⟨hbd k i (x 0) hxQ.1 (hxR 0), hbd (2 * k) j (x 1) hxQ.2 (hxR 1)⟩, rfl⟩
  refine Set.Finite.subset ?_ hsub
  exact Set.Finite.biUnion Ks.finite_toSet fun k _ => Set.Finite.image _ (Finset.finite_toSet _)

lemma b02cz_nonempty (Q : b02czBox) : (b02czSet Q).Nonempty :=
  nonempty_of_measure_ne_zero (b02cz_vol_pos Q).ne'

/-! ## Stopping boxes -/

def b02czAvg (g : Plane → ℝ≥0∞) (Q : b02czBox) : ℝ≥0∞ :=
  (∫⁻ y in b02czSet Q, g y) / volume (b02czSet Q)

def b02czGood (Ks : Finset ℤ) (g : Plane → ℝ≥0∞) (a : ℝ≥0∞) : Set b02czBox :=
  {Q | Q.1 ∈ Ks ∧ a < b02czAvg g Q}

def b02czTop (Ks : Finset ℤ) (g : Plane → ℝ≥0∞) (a : ℝ≥0∞) : Set b02czBox :=
  {Q | Q ∈ b02czGood Ks g a ∧ ∀ Q' ∈ b02czGood Ks g a,
    (∃ x, x ∈ b02czSet Q ∧ x ∈ b02czSet Q') → Q'.1 ≤ Q.1}

lemma b02cz_top_cover (Ks : Finset ℤ) (g : Plane → ℝ≥0∞) (a : ℝ≥0∞) (x : Plane) (Q : b02czBox)
    (hQ : Q ∈ b02czGood Ks g a) (hx : x ∈ b02czSet Q) :
    ∃ Q' ∈ b02czTop Ks g a, x ∈ b02czSet Q' := by
  set T := Ks.filter (fun k => ∃ Q' ∈ b02czGood Ks g a, Q'.1 = k ∧ x ∈ b02czSet Q') with hT
  have hQT : Q.1 ∈ T := Finset.mem_filter.mpr ⟨hQ.1, Q, hQ, rfl, hx⟩
  have hne : T.Nonempty := ⟨_, hQT⟩
  obtain ⟨_, Q0, hQ0, hk0, hx0⟩ := Finset.mem_filter.mp (T.max'_mem hne)
  refine ⟨Q0, ⟨hQ0, fun Q' hQ' ⟨y, hy0, hy'⟩ => ?_⟩, hx0⟩
  by_contra hlt
  push Not at hlt
  have hsub := b02cz_nested Q0 Q' hlt.le y hy0 hy'
  have hmem : Q'.1 ∈ T := Finset.mem_filter.mpr ⟨hQ'.1, Q', hQ', rfl, hsub hx0⟩
  have := T.le_max' _ hmem
  omega

lemma b02cz_top_disjoint (Ks : Finset ℤ) (g : Plane → ℝ≥0∞) (a : ℝ≥0∞) :
    (b02czTop Ks g a).PairwiseDisjoint b02czSet := by
  intro Q1 h1 Q2 h2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  have k1 := h1.2 Q2 h2.1 ⟨x, hx1, hx2⟩
  have k2 := h2.2 Q1 h1.1 ⟨x, hx2, hx1⟩
  exact hne (b02cz_eq_of_k Q1 Q2 (le_antisymm k2 k1) x hx1 hx2)

lemma b02cz_box_le (g : Plane → ℝ≥0∞) (Q : b02czBox) (a : ℝ≥0∞) (ha : a ≠ 0)
    (h : a < b02czAvg g Q) :
    volume (b02czSet Q) ≤ a⁻¹ * ∫⁻ y in b02czSet Q, g y := by
  have hm0 := (b02cz_vol_pos Q).ne'
  have hmt := b02cz_vol_ne_top Q
  have hat : a ≠ ∞ := ne_top_of_lt h
  have hle : a * volume (b02czSet Q) ≤ ∫⁻ y in b02czSet Q, g y :=
    (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt)).mp h.le
  calc volume (b02czSet Q) = a⁻¹ * (a * volume (b02czSet Q)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul]
    _ ≤ a⁻¹ * ∫⁻ y in b02czSet Q, g y := by gcongr

/-! ## Averages and bad atoms on parabolic boxes -/

def b02czMean (φ : Plane → ℂ) (Q : b02czBox) : ℂ :=
  (volume (b02czSet Q)).toReal⁻¹ • ∫ y in b02czSet Q, φ y

def b02czBad (φ : Plane → ℂ) (Q : b02czBox) : Plane → ℂ :=
  (b02czSet Q).indicator fun y => φ y - b02czMean φ Q

lemma b02cz_mean_le (φ : Plane → ℂ) (Q : b02czBox) :
    ‖b02czMean φ Q‖ₑ * volume (b02czSet Q) ≤ ∫⁻ y in b02czSet Q, ‖φ y‖ₑ := by
  have h0 := (b02cz_vol_pos Q).ne'
  have ht := b02cz_vol_ne_top Q
  have hpos : 0 < (volume (b02czSet Q)).toReal := ENNReal.toReal_pos h0 ht
  unfold b02czMean
  rw [enorm_smul]
  have : ‖(volume (b02czSet Q)).toReal⁻¹‖ₑ = (volume (b02czSet Q))⁻¹ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal ht]
  rw [this, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
  exact enorm_integral_le_lintegral_enorm _

lemma b02cz_bad_integral {φ : Plane → ℂ} (hφ : Integrable φ) (Q : b02czBox) :
    ∫ y, b02czBad φ Q y = 0 := by
  have h0 := (b02cz_vol_pos Q).ne'
  have ht := b02cz_vol_ne_top Q
  have hpos : 0 < (volume (b02czSet Q)).toReal := ENNReal.toReal_pos h0 ht
  unfold b02czBad
  rw [integral_indicator (b02cz_meas_set Q),
    integral_sub hφ.integrableOn (integrableOn_const ht), setIntegral_const]
  unfold b02czMean
  rw [Measure.real, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, sub_self]

lemma b02cz_bad_lintegral (φ : Plane → ℂ) (Q : b02czBox) :
    ∫⁻ y, ‖b02czBad φ Q y‖ₑ ≤ 2 * ∫⁻ y in b02czSet Q, ‖φ y‖ₑ := by
  unfold b02czBad
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator (b02cz_meas_set Q)]
  calc ∫⁻ y in b02czSet Q, ‖φ y - b02czMean φ Q‖ₑ
      ≤ ∫⁻ y in b02czSet Q, (‖φ y‖ₑ + ‖b02czMean φ Q‖ₑ) :=
        lintegral_mono fun y => enorm_sub_le
    _ = (∫⁻ y in b02czSet Q, ‖φ y‖ₑ) + ∫⁻ _y in b02czSet Q, ‖b02czMean φ Q‖ₑ :=
        lintegral_add_right _ measurable_const
    _ = (∫⁻ y in b02czSet Q, ‖φ y‖ₑ) + ‖b02czMean φ Q‖ₑ * volume (b02czSet Q) := by
        rw [setLIntegral_const]
    _ ≤ (∫⁻ y in b02czSet Q, ‖φ y‖ₑ) + ∫⁻ y in b02czSet Q, ‖φ y‖ₑ := by
        gcongr; exact b02cz_mean_le φ Q
    _ = 2 * ∫⁻ y in b02czSet Q, ‖φ y‖ₑ := by rw [two_mul]

lemma b02cz_bad_measurable {φ : Plane → ℂ} (hφ : Measurable φ) (Q : b02czBox) :
    Measurable (b02czBad φ Q) :=
  (hφ.sub measurable_const).indicator (b02cz_meas_set Q)

lemma b02cz_bad_bdd {φ : Plane → ℂ} {M : ℝ} (hM : ∀ y, ‖φ y‖ ≤ M) (Q : b02czBox) :
    ∀ y, ‖b02czBad φ Q y‖ ≤ M + ‖b02czMean φ Q‖ := by
  intro y
  unfold b02czBad
  by_cases hy : y ∈ b02czSet Q
  · rw [indicator_of_mem hy]; exact (norm_sub_le _ _).trans (by gcongr; exact hM y)
  · rw [indicator_of_notMem hy, norm_zero]
    exact add_nonneg ((norm_nonneg _).trans (hM y)) (norm_nonneg _)

lemma b02cz_bad_supp (φ : Plane → ℂ) (Q : b02czBox) :
    ∀ y, y ∉ b02_parBox (b02czCenter Q) (b02czSide Q) → b02czBad φ Q y = 0 := by
  intro y hy
  unfold b02czBad
  exact indicator_of_notMem (fun h => hy (b02cz_sub_parBox Q h)) _

/-! ## The bad atoms off the dilated parabolic box -/

lemma b02cz_atom (V : Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (K : Plane → Plane → ℂ) (Cdil A : ℝ) (hCdil : 1 ≤ Cdil)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : b02_HormanderPar Cdil A K)
    (c : Plane) (s : ℝ) (hs : 0 < s) (b : Plane → ℂ) (hbm : Measurable b)
    (hbb : ∃ M : ℝ, ∀ y, ‖b y‖ ≤ M)
    (hbs : ∀ y, y ∉ b02_parBox c s → b y = 0) (hb0 : ∫ y, b y = 0) :
    ∫⁻ x in {x | Cdil * s < parabolicGauge (x - c)}, ‖(V (asL2 b) : Plane → ℂ) x‖ₑ ≤
      ENNReal.ofReal A * ∫⁻ y, ‖b y‖ₑ := by
  set S := {x : Plane | Cdil * s < parabolicGauge (x - c)} with hS
  have hSm : MeasurableSet S :=
    (isOpen_lt continuous_const (b02cz_gauge_cont.comp (continuous_id.sub continuous_const))).measurableSet
  have hsupp : Function.support b ⊆ b02_parBox c s := by
    intro y hy; by_contra h; exact hy (hbs y h)
  have htsupp : tsupport b ⊆ b02_parBox c s :=
    closure_minimal hsupp (b02cz_parBox_closed c s)
  have hcpt : HasCompactSupport b :=
    (b02cz_parBox_compact c s).of_isClosed_subset (isClosed_tsupport b) htsupp
  have hae := hrep b hbm hbb hcpt
  have hout : ∀ x ∈ S, x ∉ tsupport b := by
    intro x hx hxt
    have h1 := b02cz_gauge_parBox hs.le (htsupp hxt)
    have h2 : Cdil * s < parabolicGauge (x - c) := hx
    nlinarith
  have hbi : Integrable b volume := by
    obtain ⟨M, hM⟩ := hbb
    exact m03_integrable_of_bdd hbm hM (b02cz_parBox_compact c s) hbs
  have hpt : ∀ᵐ x ∂(volume.restrict S), ‖(V (asL2 b) : Plane → ℂ) x‖ₑ ≤
      ∫⁻ y, ‖b y‖ₑ * ‖K x y - K x c‖ₑ := by
    rw [ae_restrict_iff' hSm]
    filter_upwards [hae] with x hx hxS
    obtain ⟨hint, heq⟩ := hx (hout x hxS)
    have h1 : ∫ y, b y • K x y = ∫ y, b y • (K x y - K x c) := by
      have : (fun y => b y • (K x y - K x c)) = fun y => b y • K x y - b y • K x c := by
        funext y; rw [smul_sub]
      rw [this, integral_sub hint (hbi.smul_const _), integral_smul_const, hb0, zero_smul,
        sub_zero]
    rw [heq, h1]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1; funext y; rw [enorm_smul]
  have hmeas : Measurable (fun p : Plane × Plane => ‖b p.2‖ₑ * ‖K p.1 p.2 - K p.1 c‖ₑ) := by
    have h1 : StronglyMeasurable (fun p : Plane × Plane => K p.1 p.2) := hK
    have h2 : StronglyMeasurable (fun p : Plane × Plane => K p.1 c) :=
      hK.comp_measurable (measurable_fst.prodMk measurable_const)
    exact (hbm.comp measurable_snd).enorm.mul (h1.sub h2).enorm
  calc ∫⁻ x in S, ‖(V (asL2 b) : Plane → ℂ) x‖ₑ
      ≤ ∫⁻ x in S, ∫⁻ y, ‖b y‖ₑ * ‖K x y - K x c‖ₑ := lintegral_mono_ae hpt
    _ = ∫⁻ y, ∫⁻ x in S, ‖b y‖ₑ * ‖K x y - K x c‖ₑ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ y, ‖b y‖ₑ * ∫⁻ x in S, ‖K x y - K x c‖ₑ := by
        congr 1; funext y; exact lintegral_const_mul' _ _ enorm_ne_top
    _ ≤ ∫⁻ y, ‖b y‖ₑ * ENNReal.ofReal A := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ b02_parBox c s
        · gcongr; exact hH c s hs y hy
        · rw [hbs y hy]; simp
    _ = ENNReal.ofReal A * ∫⁻ y, ‖b y‖ₑ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-! ## Mass of the stopping boxes and the off-bound -/

lemma b02cz_top_mass (g0 : Plane → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a) (k0 k1 : ℤ)
    (htop : ∀ Q : b02czBox, Q.1 = k1 → b02czAvg g0 Q ≤ ENNReal.ofReal a)
    (Q : b02czBox) (hQ : Q ∈ b02czTop (Finset.Icc k0 k1) g0 (ENNReal.ofReal a)) :
    ∫⁻ y in b02czSet Q, g0 y ≤ ENNReal.ofReal (8 * a) * volume (b02czSet Q) := by
  have h0 := (b02cz_vol_pos Q).ne'
  have ht := b02cz_vol_ne_top Q
  obtain ⟨⟨hk, _⟩, hmax⟩ := hQ
  have hk' := Finset.mem_Icc.mp hk
  have h8 : ENNReal.ofReal a ≤ ENNReal.ofReal (8 * a) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  rcases eq_or_lt_of_le hk'.2 with hk1 | hk1
  · have := htop Q hk1
    unfold b02czAvg at this
    rw [ENNReal.div_le_iff h0 ht] at this
    exact this.trans (by gcongr)
  · obtain ⟨P, hPk, hQP⟩ := b02cz_parent Q
    obtain ⟨z, hz⟩ := b02cz_nonempty Q
    have hPnot : ¬ (ENNReal.ofReal a < b02czAvg g0 P) := by
      intro hlt
      have := hmax P ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩ ⟨z, hz, hQP hz⟩
      omega
    push Not at hPnot
    unfold b02czAvg at hPnot
    rw [ENNReal.div_le_iff (b02cz_vol_pos P).ne' (b02cz_vol_ne_top P)] at hPnot
    have hvol : volume (b02czSet P) = ENNReal.ofReal 8 * volume (b02czSet Q) := by
      rw [b02cz_vol, b02cz_vol, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [b02czSide, b02czSide, hPk, pow2, pow2, zpow_add_one₀ (by norm_num)]
      ring
    calc ∫⁻ y in b02czSet Q, g0 y ≤ ∫⁻ y in b02czSet P, g0 y := lintegral_mono_set hQP
      _ ≤ ENNReal.ofReal a * volume (b02czSet P) := hPnot
      _ = ENNReal.ofReal (8 * a) * volume (b02czSet Q) := by
        rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul ha, mul_comm a]

lemma b02cz_off_bound {φ : Plane → ℂ} (hφm : Measurable φ) (a : ℝ) (ha : 0 ≤ a)
    (k0 k1 : ℤ) (hk : k0 ≤ k1)
    (hosc : ∀ Q : b02czBox, Q.1 = k0 → ∀ x ∈ b02czSet Q, ∀ y ∈ b02czSet Q,
      ‖φ x‖ₑ ≤ ‖φ y‖ₑ + ENNReal.ofReal a)
    (x : Plane) (hx : x ∉ ⋃ Q ∈ b02czTop (Finset.Icc k0 k1) (fun y => ‖φ y‖ₑ)
      (ENNReal.ofReal a), b02czSet Q) :
    ‖φ x‖ₑ ≤ ENNReal.ofReal (2 * a) := by
  obtain ⟨Q0, hk0, hxQ0⟩ := b02cz_at k0 x
  have havg : b02czAvg (fun y => ‖φ y‖ₑ) Q0 ≤ ENNReal.ofReal a := by
    by_contra h; push Not at h
    obtain ⟨Q', hQ', hxQ'⟩ := b02cz_top_cover _ _ _ x Q0
      ⟨Finset.mem_Icc.mpr ⟨hk0.ge, hk0 ▸ hk⟩, h⟩ hxQ0
    exact hx (Set.mem_biUnion hQ' hxQ')
  unfold b02czAvg at havg
  have h0 := (b02cz_vol_pos Q0).ne'
  have ht := b02cz_vol_ne_top Q0
  rw [ENNReal.div_le_iff h0 ht] at havg
  have h1 : ‖φ x‖ₑ * volume (b02czSet Q0) ≤
      ∫⁻ y in b02czSet Q0, (‖φ y‖ₑ + ENNReal.ofReal a) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono (hφm.enorm.add measurable_const) fun y hy => hosc Q0 hk0 x hxQ0 y hy
  rw [lintegral_add_right _ measurable_const, setLIntegral_const] at h1
  have h2 : ‖φ x‖ₑ * volume (b02czSet Q0) ≤ ENNReal.ofReal (2 * a) * volume (b02czSet Q0) := by
    rw [two_mul, ENNReal.ofReal_add ha ha, add_mul]
    exact h1.trans (by gcongr)
  exact (ENNReal.mul_le_mul_iff_left h0 ht).mp h2

/-! ## The Calderón–Zygmund decomposition at one height (parabolic) -/

/-- The parabolic weak-(1,1) constant. -/
def b02czC (Cdil : ℝ) : ℝ := 4 * Cdil ^ 3 + 64 + 4

lemma b02czC_pos {Cdil : ℝ} (h : 0 ≤ Cdil) : 0 < b02czC Cdil := by unfold b02czC; positivity

lemma b02cz_core (V : Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (K : Plane → Plane → ℂ) (Cdil A B : ℝ) (hCdil : 1 ≤ Cdil) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : b02_HormanderPar Cdil A K)
    (φ : Plane → ℂ) (hφm : Measurable φ) (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (R : ℝ)
    (hR : ∀ y, y ∉ Metric.closedBall (0 : Plane) R → φ y = 0)
    (a : ℝ) (ha : 0 < a) (k0 k1 : ℤ) (hk : k0 ≤ k1)
    (hosc : ∀ Q : b02czBox, Q.1 = k0 → ∀ x ∈ b02czSet Q, ∀ y ∈ b02czSet Q,
      ‖φ x‖ₑ ≤ ‖φ y‖ₑ + ENNReal.ofReal a)
    (htop : ∀ Q : b02czBox, Q.1 = k1 → b02czAvg (fun y => ‖φ y‖ₑ) Q ≤ ENNReal.ofReal a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 φ) : Plane → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (b02czC Cdil * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖φ y‖ₑ := by
  have hB0 : 0 ≤ B := (norm_nonneg V).trans hB
  have hC0 : 0 ≤ Cdil := by linarith
  set α := ENNReal.ofReal a with hα
  set I := ∫⁻ y, ‖φ y‖ₑ with hI
  set Top := b02czTop (Finset.Icc k0 k1) (fun y => ‖φ y‖ₑ) α with hTop
  have hφi : Integrable φ volume := m03_integrable_of_bdd hφm hM (isCompact_closedBall 0 R) hR
  have hφ2 : MemLp φ 2 volume := m03_memLp_of_bdd hφm hM (isCompact_closedBall 0 R) hR 2
  -- the selected boxes form a finite family
  have hfin : Top.Finite := by
    refine (b02cz_finite_meets (Finset.Icc k0 k1) R).subset ?_
    rintro Q ⟨⟨hk, hgood⟩, -⟩
    refine ⟨hk, ?_⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hz : ∫⁻ y in b02czSet Q, ‖φ y‖ₑ = 0 := by
      rw [setLIntegral_congr_fun (b02cz_meas_set Q) (g := fun _ => (0 : ℝ≥0∞))
        (fun y hy => ?_)]
      · simp
      · have : y ∉ Metric.closedBall (0 : Plane) R := fun hyB =>
          (Set.eq_empty_iff_forall_notMem.mp hne) y ⟨hy, hyB⟩
        simp [hR y this]
    unfold b02czAvg at hgood
    rw [hz, ENNReal.zero_div] at hgood
    exact not_lt_of_ge zero_le hgood
  set S := hfin.toFinset with hS
  have hmemS : ∀ Q, Q ∈ S ↔ Q ∈ Top := fun Q => Set.Finite.mem_toFinset hfin
  have hdisj : (S : Set b02czBox).PairwiseDisjoint b02czSet := by
    rw [hS, Set.Finite.coe_toFinset]; exact b02cz_top_disjoint _ _ _
  set bsum : Plane → ℂ := ∑ Q ∈ S, b02czBad φ Q with hbsum
  set g : Plane → ℂ := φ - bsum with hg
  set Ω : Set Plane := ⋃ Q ∈ S, b02czSet Q with hΩ
  have hΩm : MeasurableSet Ω := Finset.measurableSet_biUnion S fun Q _ => b02cz_meas_set Q
  -- facts about the selected boxes
  have hmass : ∀ Q ∈ S, ∫⁻ y in b02czSet Q, ‖φ y‖ₑ ≤ ENNReal.ofReal (8 * a) * volume (b02czSet Q) :=
    fun Q hQ => b02cz_top_mass _ a ha.le k0 k1 htop Q ((hmemS Q).mp hQ)
  have hsmall : ∀ Q ∈ S, volume (b02czSet Q) ≤ α⁻¹ * ∫⁻ y in b02czSet Q, ‖φ y‖ₑ := fun Q hQ =>
    b02cz_box_le _ Q α (by simpa [hα] using ha) ((hmemS Q).mp hQ).1.2
  have havg : ∀ Q ∈ S, ‖b02czMean φ Q‖ₑ ≤ ENNReal.ofReal (8 * a) := by
    intro Q hQ
    exact (ENNReal.mul_le_mul_iff_left (b02cz_vol_pos Q).ne' (b02cz_vol_ne_top Q)).mp
      ((b02cz_mean_le φ Q).trans (hmass Q hQ))
  have hsumI : ∑ Q ∈ S, ∫⁻ y in b02czSet Q, ‖φ y‖ₑ ≤ I := by
    rw [← lintegral_biUnion_finset hdisj (fun Q _ => b02cz_meas_set Q)]
    exact setLIntegral_le_lintegral _ _
  -- values of the bad sum
  have hbsum_in : ∀ Q ∈ S, ∀ x ∈ b02czSet Q, bsum x = φ x - b02czMean φ Q := by
    intro Q hQ x hx
    rw [hbsum, Finset.sum_apply, Finset.sum_eq_single Q]
    · simp [b02czBad, indicator_of_mem hx]
    · intro Q' hQ' hne
      have hx' : x ∉ b02czSet Q' := fun h =>
        Set.disjoint_left.mp (hdisj hQ' hQ hne) h hx
      simp [b02czBad, indicator_of_notMem hx']
    · intro h; exact absurd hQ h
  have hbsum_out : ∀ x, x ∉ Ω → bsum x = 0 := by
    intro x hx
    rw [hbsum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    have : x ∉ b02czSet Q := fun h => hx (Set.mem_biUnion hQ h)
    simp [b02czBad, indicator_of_notMem this]
  -- the good part
  have hg_in : ∀ Q ∈ S, ∀ x ∈ b02czSet Q, g x = b02czMean φ Q := by
    intro Q hQ x hx; simp [hg, hbsum_in Q hQ x hx]
  have hg_out : ∀ x, x ∉ Ω → g x = φ x := by
    intro x hx; simp [hg, hbsum_out x hx]
  have hg_bd : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal (16 * a) := by
    intro x
    by_cases hx : x ∈ Ω
    · obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hx
      rw [hg_in Q hQ x hxQ]
      exact (havg Q hQ).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · rw [hg_out x hx]
      refine (b02cz_off_bound hφm a ha.le k0 k1 hk hosc x ?_).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
      intro h
      obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp h
      exact hx (Set.mem_biUnion ((hmemS Q).mpr hQ) hxQ)
  have hbad2 : ∀ Q ∈ S, MemLp (b02czBad φ Q) 2 volume := fun Q _ =>
    m03_memLp_of_bdd (b02cz_bad_measurable hφm Q) (b02cz_bad_bdd hM Q)
      (b02cz_parBox_compact _ _) (b02cz_bad_supp φ Q) 2
  have hbsum2 : MemLp bsum 2 volume := by
    rw [hbsum]; exact memLp_finsetSum' S hbad2
  have hg2 : MemLp g 2 volume := hφ2.sub hbsum2
  have hgm : Measurable g := by
    rw [hg, hbsum]
    have hm : Measurable fun x => ∑ Q ∈ S, b02czBad φ Q x :=
      Finset.measurable_sum S fun Q _ => b02cz_bad_measurable hφm Q
    have e : (∑ Q ∈ S, b02czBad φ Q) = fun x => ∑ Q ∈ S, b02czBad φ Q x := by
      funext x; simp [Finset.sum_apply]
    rw [e]; exact hφm.sub hm
  have hgI : ∫⁻ x, ‖g x‖ₑ ≤ I := by
    rw [hI, ← lintegral_add_compl _ hΩm, ← lintegral_add_compl (fun y => ‖φ y‖ₑ) hΩm]
    gcongr ?_ + ?_
    · rw [lintegral_biUnion_finset hdisj (fun Q _ => b02cz_meas_set Q),
        lintegral_biUnion_finset hdisj (fun Q _ => b02cz_meas_set Q)]
      refine Finset.sum_le_sum fun Q hQ => ?_
      rw [setLIntegral_congr_fun (b02cz_meas_set Q) (g := fun _ => ‖b02czMean φ Q‖ₑ)
        (fun x hx => by rw [hg_in Q hQ x hx]), setLIntegral_const]
      exact b02cz_mean_le φ Q
    · exact le_of_eq (setLIntegral_congr_fun hΩm.compl (fun x hx => by rw [hg_out x hx]))
  -- splitting the output
  set Ωs : Set Plane := ⋃ Q ∈ S,
    {x | parabolicGauge (x - b02czCenter Q) ≤ Cdil * b02czSide Q} with hΩs
  have hΩsm : MeasurableSet Ωs :=
    Finset.measurableSet_biUnion S fun Q _ =>
      (isClosed_le (b02cz_gauge_cont.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  set Gs := {x | α / 2 < ‖(V (asL2 g) : Plane → ℂ) x‖ₑ} with hGs_def
  set Bs := {x | α / 2 < ‖(V (asL2 bsum) : Plane → ℂ) x‖ₑ} with hBs_def
  have hsplit : asL2 φ = asL2 g + asL2 bsum := by
    rw [← m03_asL2_add hg2 hbsum2]; congr 1; simp [hg]
  have hincl : {x | α < ‖(V (asL2 φ) : Plane → ℂ) x‖ₑ} ≤ᵐ[volume]
      (Ωs ∪ Gs ∪ (Bs ∩ Ωsᶜ) : Set Plane) := by
    filter_upwards [Lp.coeFn_add (V (asL2 g)) (V (asL2 bsum))] with x hx
    intro hxa
    change α < ‖(V (asL2 φ) : Plane → ℂ) x‖ₑ at hxa
    show x ∈ Ωs ∪ Gs ∪ (Bs ∩ Ωsᶜ)
    rw [hsplit, map_add, hx, Pi.add_apply] at hxa
    by_cases h1 : x ∈ Ωs
    · exact Or.inl (Or.inl h1)
    by_cases h2 : x ∈ Gs
    · exact Or.inl (Or.inr h2)
    by_cases h3 : x ∈ Bs
    · exact Or.inr ⟨h3, h1⟩
    exfalso
    have hg' : ‖(V (asL2 g) : Plane → ℂ) x‖ₑ ≤ α / 2 := not_lt.mp h2
    have hb' : ‖(V (asL2 bsum) : Plane → ℂ) x‖ₑ ≤ α / 2 := not_lt.mp h3
    have := (enorm_add_le _ _).trans (add_le_add hg' hb')
    rw [ENNReal.add_halves] at this
    exact absurd hxa (not_lt.mpr this)
  -- the dilated boxes
  have hΩs_vol : volume Ωs ≤ ENNReal.ofReal (4 * Cdil ^ 3 / a) * I := by
    calc volume Ωs ≤ ∑ Q ∈ S,
          volume {x | parabolicGauge (x - b02czCenter Q) ≤ Cdil * b02czSide Q} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ Q ∈ S, ENNReal.ofReal (4 * Cdil ^ 3) * volume (b02czSet Q) := by
          refine Finset.sum_le_sum fun Q _ => ?_
          have hs : 0 ≤ b02czSide Q := (b02cz_side_pos Q).le
          refine (b02cz_gauge_ball_vol _ (by positivity)).trans (le_of_eq ?_)
          rw [b02cz_vol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (4 * Cdil ^ 3) * ∑ Q ∈ S, volume (b02czSet Q) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (4 * Cdil ^ 3) * (α⁻¹ * I) := by
          gcongr
          calc ∑ Q ∈ S, volume (b02czSet Q) ≤ ∑ Q ∈ S, α⁻¹ * ∫⁻ y in b02czSet Q, ‖φ y‖ₑ :=
                Finset.sum_le_sum hsmall
            _ = α⁻¹ * ∑ Q ∈ S, ∫⁻ y in b02czSet Q, ‖φ y‖ₑ := by rw [Finset.mul_sum]
            _ ≤ α⁻¹ * I := by gcongr
      _ = _ := by
          rw [hα, ← ENNReal.ofReal_inv_of_pos ha, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  -- the good part
  have hGs : volume Gs ≤ ENNReal.ofReal (64 * B ^ 2 / a) * I := by
    have hc := m03_cheb2 (V (asL2 g)) (α / 2)
    have h1 : ‖V (asL2 g)‖ₑ ≤ ENNReal.ofReal B * eLpNorm g 2 volume := by
      rw [← m03_enorm_asL2 hg2]; exact m03_op_enorm V hB _
    have h2 : eLpNorm g 2 volume ^ 2 ≤ ENNReal.ofReal (16 * a) * I := by
      have := m03_sq_eLpNorm (μ := volume) hgm.aestronglyMeasurable
      simp only [ENNReal.rpow_two] at this
      rw [this]
      calc ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ ∫⁻ x, ENNReal.ofReal (16 * a) * ‖g x‖ₑ :=
            lintegral_mono fun x => by rw [pow_two]; gcongr; exact hg_bd x
        _ = ENNReal.ofReal (16 * a) * ∫⁻ x, ‖g x‖ₑ := lintegral_const_mul _ hgm.enorm
        _ ≤ _ := by gcongr
    have h3 : volume Gs * ENNReal.ofReal (a ^ 2 / 4) ≤
        ENNReal.ofReal (B ^ 2 * 16 * a) * I := by
      have e1 : (α / 2) ^ 2 = ENNReal.ofReal (a ^ 2 / 4) := by
        rw [hα, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_pow (by positivity)]
        congr 1; ring
      calc volume Gs * ENNReal.ofReal (a ^ 2 / 4) = (α / 2) ^ 2 * volume Gs := by
            rw [e1, mul_comm]
        _ ≤ ‖V (asL2 g)‖ₑ ^ 2 := hc
        _ ≤ (ENNReal.ofReal B * eLpNorm g 2 volume) ^ 2 := by gcongr
        _ = ENNReal.ofReal (B ^ 2) * eLpNorm g 2 volume ^ 2 := by
            rw [mul_pow, ENNReal.ofReal_pow hB0]
        _ ≤ ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (16 * a) * I) := by gcongr
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    have e2 : 64 * B ^ 2 / a = B ^ 2 * 16 * a / (a ^ 2 / 4) := by
      field_simp; ring
    rw [e2]; exact m03_div (by positivity) h3
  -- the bad part
  have hbsplit : (V (asL2 bsum) : Plane → ℂ) =ᵐ[volume]
      ∑ Q ∈ S, (V (asL2 (b02czBad φ Q)) : Plane → ℂ) := by
    rw [hbsum, m03_asL2_sum S _ hbad2, map_sum]
    exact m03_coeFn_sum S _
  have hBs : volume (Bs ∩ Ωsᶜ) ≤ ENNReal.ofReal (4 * A / a) * I := by
    have hint : ∫⁻ x in Ωsᶜ, ‖(V (asL2 bsum) : Plane → ℂ) x‖ₑ ≤ ENNReal.ofReal (2 * A) * I := by
      calc ∫⁻ x in Ωsᶜ, ‖(V (asL2 bsum) : Plane → ℂ) x‖ₑ
          ≤ ∫⁻ x in Ωsᶜ, ∑ Q ∈ S, ‖(V (asL2 (b02czBad φ Q)) : Plane → ℂ) x‖ₑ := by
            refine lintegral_mono_ae (ae_restrict_of_ae ?_)
            filter_upwards [hbsplit] with x hx
            rw [hx, Finset.sum_apply]; exact enorm_sum_le _ _
        _ = ∑ Q ∈ S, ∫⁻ x in Ωsᶜ, ‖(V (asL2 (b02czBad φ Q)) : Plane → ℂ) x‖ₑ :=
            lintegral_finsetSum' S fun Q _ => (Lp.aestronglyMeasurable _).enorm.restrict
        _ ≤ ∑ Q ∈ S, ∫⁻ x in {x | Cdil * b02czSide Q < parabolicGauge (x - b02czCenter Q)},
              ‖(V (asL2 (b02czBad φ Q)) : Plane → ℂ) x‖ₑ := by
            refine Finset.sum_le_sum fun Q hQ => lintegral_mono_set ?_
            intro x hx
            show Cdil * b02czSide Q < parabolicGauge (x - b02czCenter Q)
            by_contra hle; push Not at hle
            exact hx (Set.mem_biUnion hQ hle)
        _ ≤ ∑ Q ∈ S, ENNReal.ofReal A * (2 * ∫⁻ y in b02czSet Q, ‖φ y‖ₑ) := by
            refine Finset.sum_le_sum fun Q _ => ?_
            refine (b02cz_atom V K Cdil A hCdil hK hrep hH (b02czCenter Q) (b02czSide Q)
              (b02cz_side_pos Q) (b02czBad φ Q)
              (b02cz_bad_measurable hφm Q) ⟨_, b02cz_bad_bdd hM Q⟩ (b02cz_bad_supp φ Q)
              (b02cz_bad_integral hφi Q)).trans ?_
            gcongr; exact b02cz_bad_lintegral φ Q
        _ = ENNReal.ofReal (2 * A) * ∑ Q ∈ S, ∫⁻ y in b02czSet Q, ‖φ y‖ₑ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ => ?_
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
        _ ≤ _ := by gcongr
    have hmk := mul_meas_ge_le_lintegral₀
      ((Lp.aestronglyMeasurable (V (asL2 bsum))).enorm.restrict (s := Ωsᶜ)) (α / 2)
    have h3 : volume (Bs ∩ Ωsᶜ) * ENNReal.ofReal (a / 2) ≤ ENNReal.ofReal (2 * A) * I := by
      have e : α / 2 = ENNReal.ofReal (a / 2) := by
        rw [hα, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      calc volume (Bs ∩ Ωsᶜ) * ENNReal.ofReal (a / 2) = (α / 2) * volume (Bs ∩ Ωsᶜ) := by
            rw [e, mul_comm]
        _ ≤ (α / 2) * (volume.restrict Ωsᶜ)
              {x | α / 2 ≤ ‖(V (asL2 bsum) : Plane → ℂ) x‖ₑ} := by
            refine mul_le_mul' le_rfl ?_
            exact (Measure.le_restrict_apply _ _).trans
              (measure_mono fun x (hx : α / 2 < _) => le_of_lt hx)
        _ ≤ _ := hmk.trans hint
    have e2 : 4 * A / a = 2 * A / (a / 2) := by field_simp; ring
    rw [e2]; exact m03_div (by positivity) h3
  have hP : 0 ≤ 4 * Cdil ^ 3 := by positivity
  calc volume {x | α < ‖(V (asL2 φ) : Plane → ℂ) x‖ₑ}
      ≤ volume (Ωs ∪ Gs ∪ (Bs ∩ Ωsᶜ)) := measure_mono_ae hincl
    _ ≤ volume Ωs + volume Gs + volume (Bs ∩ Ωsᶜ) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (4 * Cdil ^ 3 / a) * I +
          ENNReal.ofReal (64 * B ^ 2 / a) * I + ENNReal.ofReal (4 * A / a) * I := by
        gcongr
    _ = ENNReal.ofReal (4 * Cdil ^ 3 / a + 64 * B ^ 2 / a + 4 * A / a) * I := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), add_mul, add_mul]
    _ ≤ ENNReal.ofReal (b02czC Cdil * (1 + A + B ^ 2) / a) * I := by
        gcongr ENNReal.ofReal ?_ * _
        rw [← add_div, ← add_div]
        apply div_le_div_of_nonneg_right _ ha.le
        unfold b02czC
        have hAB : 0 ≤ A + B ^ 2 := add_nonneg hA (sq_nonneg B)
        nlinarith [mul_nonneg hP hAB, mul_nonneg (show (0:ℝ) ≤ 64 by norm_num) hA,
          mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sq_nonneg B)]

/-- Parabolic weak (1,1) for continuous compactly supported inputs. -/
lemma b02cz_cont (V : Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (K : Plane → Plane → ℂ) (Cdil A B : ℝ) (hCdil : 1 ≤ Cdil) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : b02_HormanderPar Cdil A K)
    (φ : Plane → ℂ) (hφc : Continuous φ) (hφs : HasCompactSupport φ) (a : ℝ) (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 φ) : Plane → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (b02czC Cdil * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖φ y‖ₑ := by
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hφs
  obtain ⟨R, hRs⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : Plane)
  have hR : ∀ y, y ∉ Metric.closedBall (0 : Plane) R → φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hRs h))
  have hφi : Integrable φ volume := hφc.integrable_of_hasCompactSupport hφs
  have hIfin : ∫⁻ y, ‖φ y‖ₑ ≠ ∞ := hφi.2.ne
  obtain ⟨δ, hδ, hδφ⟩ :=
    Metric.uniformContinuous_iff.mp (hφs.uniformContinuous_of_continuous hφc) a ha
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set k0 : ℤ := -(n : ℤ) with hk0def
  have hk0 : pow2 k0 = (1 / 2 : ℝ) ^ n := by
    rw [hk0def, pow2, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hosc : ∀ Q : b02czBox, Q.1 = k0 → ∀ x ∈ b02czSet Q, ∀ y ∈ b02czSet Q,
      ‖φ x‖ₑ ≤ ‖φ y‖ₑ + ENNReal.ofReal a := by
    intro Q hQk x hx y hy
    have hxy : dist x y < δ := by
      have hd := b02cz_dist_small Q (by rw [hQk, hk0def]; omega) hx hy
      have hside : b02czSide Q = (1 / 2 : ℝ) ^ n := by rw [b02czSide, hQk, hk0]
      rw [hside] at hd
      linarith
    have h1 := hδφ hxy
    calc ‖φ x‖ₑ = ‖φ y + (φ x - φ y)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖φ y‖ₑ + ‖φ x - φ y‖ₑ := enorm_add_le _ _
      _ ≤ ‖φ y‖ₑ + ENNReal.ofReal a := by
        gcongr
        rw [← ofReal_norm, ← dist_eq_norm]; exact ENNReal.ofReal_le_ofReal h1.le
  set I := ∫⁻ y, ‖φ y‖ₑ with hI
  set N : ℕ := ⌈I.toReal / a⌉₊ + 1 with hN
  set k1 : ℤ := max k0 (N : ℤ) with hk1
  refine b02cz_core V K Cdil A B hCdil hB hA hK hrep hH φ hφc.measurable M hM R hR a ha k0 k1
    (le_max_left _ _) hosc ?_
  intro Q hQk
  unfold b02czAvg
  rw [ENNReal.div_le_iff (b02cz_vol_pos Q).ne' (b02cz_vol_ne_top Q)]
  have hside : (N : ℝ) ≤ b02czSide Q := by
    have h1 : pow2 (N : ℤ) ≤ pow2 k1 := zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
    have h2 : (N : ℝ) ≤ pow2 (N : ℤ) := by
      rw [pow2, zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self).le
    rw [b02czSide, hQk]; exact h2.trans h1
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈I.toReal / a⌉₊]
  have hvol : ENNReal.ofReal (b02czSide Q) ≤ volume (b02czSet Q) := by
    rw [b02cz_vol]
    exact ENNReal.ofReal_le_ofReal (le_self_pow₀ (hN1.trans hside) (by norm_num))
  have hIN : I.toReal ≤ a * b02czSide Q := by
    have : I.toReal / a ≤ N := by
      rw [hN]; push_cast; linarith [Nat.le_ceil (I.toReal / a)]
    rw [div_le_iff₀ ha] at this
    nlinarith
  calc ∫⁻ y in b02czSet Q, ‖φ y‖ₑ ≤ I := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIfin).symm
    _ ≤ ENNReal.ofReal (a * b02czSide Q) := ENNReal.ofReal_le_ofReal hIN
    _ = ENNReal.ofReal a * ENNReal.ofReal (b02czSide Q) := ENNReal.ofReal_mul ha.le
    _ ≤ ENNReal.ofReal a * volume (b02czSet Q) := by gcongr

lemma b02cz_ball
    (V : Lp ℂ 2 (volume : Measure (Plane)) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (K : Plane → Plane → ℂ) (Cdil A B : ℝ) (hCdil : 1 ≤ Cdil) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : b02_HormanderPar Cdil A K)
    (f : Plane → ℂ) (hf2 : MemLp f 2 volume) (R : ℝ)
    (hR : ∀ y, y ∉ Metric.closedBall (0 : Plane) R → f y = 0) (a : ℝ) (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 f) : Plane → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (b02czC Cdil * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖f y‖ₑ := by
  set χ : Plane → ℝ := fun x => max 0 (min 1 (R + 1 - ‖x‖)) with hχ
  have hχc : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ1 : ∀ x : Plane, ‖x‖ ≤ R → χ x = 1 := by
    intro x hx
    simp only [hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ0 : ∀ x : Plane, R + 1 ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    simp only [hχ]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hχb : ∀ x, ‖(χ x : ℂ)‖ ≤ 1 := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    simp only [hχ]
    constructor
    · linarith [le_max_left 0 (min 1 (R + 1 - ‖x‖))]
    · exact max_le zero_le_one (min_le_left _ _)
  have hψ : ∀ n : ℕ, ∃ ψ : Plane → ℂ, HasCompactSupport ψ ∧
      eLpNorm (f - ψ) 2 volume ≤ (n : ℝ≥0∞)⁻¹ ∧ Continuous ψ ∧ MemLp ψ 2 volume :=
    fun n => hf2.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  choose ψ hψs hψe hψc hψ2 using hψ
  set φ : ℕ → Plane → ℂ := fun n x => (χ x : ℂ) * ψ n x with hφ
  have hφc : ∀ n, Continuous (φ n) := fun n =>
    (Complex.continuous_ofReal.comp hχc).mul (hψc n)
  have hφs : ∀ n, HasCompactSupport (φ n) := fun n => (hψs n).mul_left
  have hφ2 : ∀ n, MemLp (φ n) 2 volume := fun n => (hφc n).memLp_of_hasCompactSupport (hφs n)
  have hptw : ∀ n x, ‖(φ n - f) x‖ ≤ ‖(ψ n - f) x‖ := by
    intro n x
    simp only [Pi.sub_apply, hφ]
    by_cases hx : ‖x‖ ≤ R
    · rw [hχ1 x hx]; simp
    · have : f x = 0 := hR x (by simpa using hx)
      rw [this, sub_zero, sub_zero, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb x)
  have hsupp : ∀ n, Function.support (φ n - f) ⊆ Metric.closedBall 0 (R + 1) := by
    intro n x hx
    by_contra hxb
    apply hx
    have h1 : R + 1 < ‖x‖ := by simpa using hxb
    have : f x = 0 := hR x (by simp; linarith)
    simp only [Pi.sub_apply, hφ, hχ0 x h1.le, this]; simp
  have he2 : ∀ n, eLpNorm (φ n - f) 2 volume ≤ (n : ℝ≥0∞)⁻¹ := fun n =>
    (eLpNorm_mono ((hφ2 n).sub hf2).aestronglyMeasurable (hptw n)).trans
      (by rw [eLpNorm_sub_comm]; exact hψe n)
  set Kb := volume (Metric.closedBall (0 : Plane) (R + 1)) ^
    (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hKb
  have hKb_ne : Kb ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  have he1 : ∀ n, ∫⁻ y, ‖φ n y - f y‖ₑ ≤ (n : ℝ≥0∞)⁻¹ * Kb := by
    intro n
    have hm : AEStronglyMeasurable (φ n - f) (volume.restrict (Metric.closedBall 0 (R + 1))) :=
      ((hφ2 n).sub hf2).aestronglyMeasurable.restrict
    calc ∫⁻ y, ‖φ n y - f y‖ₑ = eLpNorm (φ n - f) 1 volume :=
          (eLpNorm_one_eq_lintegral_enorm ((hφ2 n).sub hf2).aestronglyMeasurable).symm
      _ = eLpNorm (φ n - f) 1 (volume.restrict (Metric.closedBall 0 (R + 1))) :=
          (eLpNorm_restrict_eq_of_support_subset ((hφ2 n).sub hf2).aestronglyMeasurable (hsupp n)).symm
      _ ≤ eLpNorm (φ n - f) 2 (volume.restrict (Metric.closedBall 0 (R + 1))) *
            (volume.restrict (Metric.closedBall (0 : Plane) (R + 1)) univ) ^
              (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hm
      _ ≤ (n : ℝ≥0∞)⁻¹ * Kb := by
          rw [Measure.restrict_apply_univ]
          gcongr
          exact (eLpNorm_restrict_le _ _ _ _).trans (he2 n)
  have ht2 : Tendsto (fun n => eLpNorm (φ n - f) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) he2
  have ht1 : Tendsto (fun n => ∫⁻ y, ‖φ n y - f y‖ₑ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hKb_ne)
    rw [zero_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun _ => zero_le) he1
  exact m03_limit V f hf2 φ hφ2 ht2 ht1 _ _ ENNReal.ofReal_ne_top
    (fun n => b02cz_cont V K Cdil A B hCdil hB hA hK hrep hH (φ n) (hφc n) (hφs n) a ha)

lemma b02cz_weak
    (V : Lp ℂ 2 (volume : Measure (Plane)) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (K : Plane → Plane → ℂ) (Cdil A B : ℝ) (hCdil : 1 ≤ Cdil) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : b02_HormanderPar Cdil A K)
    (f : Plane → ℂ) (hf2 : MemLp f 2 volume) (hf1 : Integrable f) (a : ℝ) (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 f) : Plane → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (b02czC Cdil * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖f y‖ₑ := by
  set fn : ℕ → Plane → ℂ := fun n => (Metric.closedBall (0 : Plane) n).indicator f with hfn
  have hfn2 : ∀ n, MemLp (fn n) 2 volume := fun n =>
    hf2.indicator (Metric.isClosed_closedBall (x := (0 : Plane)) (ε := (n : ℝ))).measurableSet.nullMeasurableSet
  have hm := hf2.aestronglyMeasurable
  have ht2 : Tendsto (fun n => eLpNorm (fn n - f) 2 volume) atTop (𝓝 0) := by
    have hfin : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≠ ∞ := by
      rw [← m03_sq_eLpNorm hm]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf2.eLpNorm_ne_top
    have h1 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp
      (m03_tail f hm 2 (by norm_num) hfin)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((hfn2 n).sub hf2).aestronglyMeasurable]
    simp [hfn]
  have ht1 : Tendsto (fun n => ∫⁻ y, ‖fn n y - f y‖ₑ) atTop (𝓝 0) := by
    have hfin : ∫⁻ x, ‖f x‖ₑ ^ (1 : ℝ) ≠ ∞ := by
      simpa using hf1.2.ne
    have h1 := m03_tail f hm 1 (by norm_num) hfin
    simpa [hfn] using h1
  exact m03_limit V f hf2 fn hfn2 ht2 ht1 _ _ ENNReal.ofReal_ne_top
    (fun n => b02cz_ball V K Cdil A B hCdil hB hA hK hrep hH (fn n) (hfn2 n) n
      (fun y hy => indicator_of_notMem hy f) a ha)

lemma b02cz_low_meas (Cdil : ℝ) (hCdil : 1 ≤ Cdil) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (T : Lp ℂ 2 (volume : Measure (Plane)) →L[ℂ] Lp ℂ 2 (volume : Measure (Plane)))
    (K : Plane → Plane → ℂ) (A B : ℝ) (hB : ‖T‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents T K) (hH : b02_HormanderPar Cdil A K)
    (f : Plane → ℂ) (hfm : StronglyMeasurable f) (hf2 : MemLp f 2 volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ x, ‖(T (asL2 f) : Plane → ℂ) x‖ₑ ^ p ≤
      (ENNReal.ofReal (2 * (b02czC Cdil * (1 + A + B ^ 2))) * ENNReal.ofReal (p / (p - 1)) +
        ENNReal.ofReal (4 * B ^ 2) * ENNReal.ofReal (p / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hB0 : 0 ≤ B := (norm_nonneg T).trans hB
  set G : Plane → ℝ≥0∞ := fun x => ‖f x‖ₑ with hG
  have hGm : Measurable G := hfm.measurable.enorm
  have hFm : Measurable fun x => ‖(T (asL2 f) : Plane → ℂ) x‖ₑ :=
    (Lp.stronglyMeasurable _).measurable.enorm
  refine j03_marc _ G hFm hGm _ _ p hp hp2 fun t ht => ?_
  set s : Set (Plane) := {x | ENNReal.ofReal t < G x} with hs
  have hsm : MeasurableSet s := measurableSet_lt measurable_const hGm
  set f1 := s.indicator f with hf1
  set f2 := sᶜ.indicator f with hf2def
  have h12 : f1 + f2 = f := Set.indicator_self_add_compl s f
  have hf1_2 : MemLp f1 2 volume := hf2.indicator hsm.nullMeasurableSet
  have hf2_2 : MemLp f2 2 volume := hf2.indicator hsm.compl.nullMeasurableSet
  have hpos : (ENNReal.ofReal p) ≠ 0 := by simp; linarith
  have hsfin : volume s ≠ ∞ := by
    refine ne_top_of_le_ne_top (hfp.meas_ge_lt_top'_enorm hpos ENNReal.ofReal_ne_top
      (ε := ENNReal.ofReal t) (by simpa using ht) (fun h => absurd h ENNReal.ofReal_ne_top)).ne
      (measure_mono fun x (hx : ENNReal.ofReal t < G x) => le_of_lt hx)
  have hf1_1 : Integrable f1 volume := by
    rw [← memLp_one_iff_integrable]
    refine (hfp.indicator hsm.nullMeasurableSet).mono_exponent_of_measure_support_ne_top
      (s := s) (fun x hx => indicator_of_notMem hx f) hsfin ?_
    simp; linarith
  have hsplit : asL2 f = asL2 f1 + asL2 f2 := by
    rw [← m03_asL2_add hf1_2 hf2_2, h12]
  -- the two pieces
  have hw := b02cz_weak T K Cdil A B hCdil hB hA hK hrep hH f1 hf1_2 hf1_1 (t / 2) (by positivity)
  have hst : ENNReal.ofReal (t / 2) ^ 2 *
      volume {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : Plane → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (B ^ 2) * ∫⁻ x, ‖f2 x‖ₑ ^ 2 := by
    refine (m03_cheb2 (T (asL2 f2)) _).trans ?_
    have h1 : ‖T (asL2 f2)‖ₑ ≤ ENNReal.ofReal B * eLpNorm f2 2 volume := by
      rw [← m03_enorm_asL2 hf2_2]; exact m03_op_enorm T hB _
    have h2 := m03_sq_eLpNorm (μ := volume) hf2_2.aestronglyMeasurable
    simp only [ENNReal.rpow_two] at h2
    calc ‖T (asL2 f2)‖ₑ ^ 2 ≤ (ENNReal.ofReal B * eLpNorm f2 2 volume) ^ 2 := by gcongr
      _ = ENNReal.ofReal (B ^ 2) * ∫⁻ x, ‖f2 x‖ₑ ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_pow hB0, h2]
  have hst' : volume {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : Plane → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (4 * B ^ 2) * ((ENNReal.ofReal t)⁻¹) ^ 2 *
        ∫⁻ x, {x | G x ≤ ENNReal.ofReal t}.indicator (fun x => G x ^ 2) x := by
    have hne : ENNReal.ofReal (t / 2) ^ 2 ≠ 0 := by simp; positivity
    rw [← j03_alg2 _ t (sq_nonneg B) ht, ENNReal.le_div_iff_mul_le (Or.inl hne)
      (Or.inl (by simp)), mul_comm]
    refine hst.trans (le_of_eq ?_)
    congr 2; funext x
    simp only [hf2def, hG, Set.indicator, Set.mem_compl_iff, hs, Set.mem_ofPred_eq, not_lt]
    split_ifs <;> simp
  have hw' : volume {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f1) : Plane → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (2 * (b02czC Cdil * (1 + A + B ^ 2))) * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x, {x | ENNReal.ofReal t < G x}.indicator G x := by
    refine hw.trans (le_of_eq ?_)
    rw [j03_alg1 _ t ht]
    congr 1; congr 1; funext x
    simp only [hf1, hG, enorm_indicator_eq_indicator_enorm, hs]
  have hincl : {x | ENNReal.ofReal t < ‖(T (asL2 f) : Plane → ℂ) x‖ₑ} ≤ᵐ[volume]
      ({x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f1) : Plane → ℂ) x‖ₑ} ∪
        {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : Plane → ℂ) x‖ₑ} : Set (Plane)) := by
    filter_upwards [Lp.coeFn_add (T (asL2 f1)) (T (asL2 f2))] with x hx
    intro hxa
    change ENNReal.ofReal t < ‖(T (asL2 f) : Plane → ℂ) x‖ₑ at hxa
    rw [hsplit, map_add, hx, Pi.add_apply] at hxa
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    have a1 : ‖(T (asL2 f1) : Plane → ℂ) x‖ₑ ≤ ENNReal.ofReal (t / 2) := not_lt.mp hn.1
    have a2 : ‖(T (asL2 f2) : Plane → ℂ) x‖ₑ ≤ ENNReal.ofReal (t / 2) := not_lt.mp hn.2
    have := (enorm_add_le _ _).trans (add_le_add a1 a2)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
    exact absurd hxa (not_lt.mpr this)
  calc volume {x | ENNReal.ofReal t < ‖(T (asL2 f) : Plane → ℂ) x‖ₑ}
      ≤ volume ({x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f1) : Plane → ℂ) x‖ₑ} ∪
        {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : Plane → ℂ) x‖ₑ}) := measure_mono_ae hincl
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hw' hst')

lemma b02cz_low (Cdil : ℝ) (hCdil : 1 ≤ Cdil) (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    ∃ C > (0 : ℝ), ∀ (T : Lp ℂ 2 (volume : Measure (Plane)) →L[ℂ] Lp ℂ 2 (volume : Measure (Plane)))
      (K : Plane → Plane → ℂ) (A B : ℝ), ‖T‖ ≤ B → 0 ≤ A →
      StronglyMeasurable (Function.uncurry K) → KernelRepresents T K →
      b02_HormanderPar Cdil A K →
      ∀ f : Plane → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (T (asL2 f) : Plane → ℂ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * (1 + A + B ^ 2)) * eLpNorm f (ENNReal.ofReal p) volume := by
  set Kp : ℝ := 2 * b02czC Cdil * (p / (p - 1)) + 4 * (p / (2 - p)) with hKp
  have hp1 : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  have hKp0 : 0 ≤ Kp := by have := b02czC_pos (by linarith : (0:ℝ) ≤ Cdil); positivity
  refine ⟨Kp + 1, by linarith, ?_⟩
  intro T K A B hB hA hK hrep hH f hf2 hfp
  have hB0 : 0 ≤ B := (norm_nonneg T).trans hB
  set f' := hf2.aestronglyMeasurable.mk f with hf'
  have hff' : f =ᵐ[volume] f' := hf2.aestronglyMeasurable.ae_eq_mk
  have hf'm : StronglyMeasurable f' := hf2.aestronglyMeasurable.stronglyMeasurable_mk
  have hf'2 : MemLp f' 2 volume := hf2.ae_eq hff'
  have hf'p : MemLp f' (ENNReal.ofReal p) volume := hfp.ae_eq hff'
  have hasL : asL2 f = asL2 f' := by
    rw [m03_asL2_eq hf2, m03_asL2_eq hf'2]; exact MemLp.toLp_congr _ _ hff'
  rw [hasL, eLpNorm_congr_ae hff']
  have hmain := b02cz_low_meas Cdil hCdil p hp hp2 T K A B hB hA hK hrep hH f' hf'm hf'2 hf'p
  set X1 := 1 + A + B ^ 2 with hX1
  have hX1 : 1 ≤ X1 := by nlinarith [sq_nonneg B]
  have hc : ENNReal.ofReal (2 * (b02czC Cdil * X1)) * ENNReal.ofReal (p / (p - 1)) +
      ENNReal.ofReal (4 * B ^ 2) * ENNReal.ofReal (p / (2 - p)) ≤ ENNReal.ofReal (Kp * X1) := by
    have := b02czC_pos (by linarith : (0:ℝ) ≤ Cdil)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hKp]
    have h1 : 4 * B ^ 2 * (p / (2 - p)) ≤ 4 * X1 * (p / (2 - p)) := by
      gcongr; nlinarith
    nlinarith
  rw [j03_eLpNorm_eq (Lp.aestronglyMeasurable _) (by linarith),
    j03_eLpNorm_eq hf'm.aestronglyMeasurable (by linarith)]
  calc (∫⁻ x, ‖(T (asL2 f') : Plane → ℂ) x‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (Kp * X1) * ∫⁻ x, ‖f' x‖ₑ ^ p) ^ (1 / p) := by
        gcongr; exact hmain.trans (by gcongr)
    _ = ENNReal.ofReal (Kp * X1) ^ (1 / p) * (∫⁻ x, ‖f' x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ ENNReal.ofReal ((Kp + 1) * X1) * (∫⁻ x, ‖f' x‖ₑ ^ p) ^ (1 / p) := by
        gcongr
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hw : 1 ≤ (Kp + 1) * X1 := by nlinarith
        calc (Kp * X1) ^ (1 / p) ≤ ((Kp + 1) * X1) ^ (1 / p) :=
              Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
          _ ≤ ((Kp + 1) * X1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hw (by rw [div_le_one (by linarith)]; linarith)
          _ = (Kp + 1) * X1 := Real.rpow_one _

lemma b02cz_high (Cdil : ℝ) (p : ℝ) (hp : 2 < p) (Cq : ℝ)
    (hlow : ∀ (T : Lp ℂ 2 (volume : Measure (Plane)) →L[ℂ] Lp ℂ 2 (volume : Measure (Plane)))
      (K : Plane → Plane → ℂ) (A B : ℝ), ‖T‖ ≤ B → 0 ≤ A →
      StronglyMeasurable (Function.uncurry K) → KernelRepresents T K →
      b02_HormanderPar Cdil A K →
      ∀ f : Plane → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal (p / (p - 1))) volume →
        eLpNorm (T (asL2 f) : Plane → ℂ) (ENNReal.ofReal (p / (p - 1))) volume ≤
          ENNReal.ofReal (Cq * (1 + A + B ^ 2)) *
            eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume)
    (T : Lp ℂ 2 (volume : Measure (Plane)) →L[ℂ] Lp ℂ 2 (volume : Measure (Plane)))
    (K' : Plane → Plane → ℂ) (A B : ℝ) (hB : ‖T‖ ≤ B) (hA : 0 ≤ A)
    (hK' : StronglyMeasurable (Function.uncurry K')) (hrep' : KernelRepresents (T†) K')
    (hH' : b02_HormanderPar Cdil A K')
    (f : Plane → ℂ) (hf2 : MemLp f 2 volume) :
    eLpNorm (T (asL2 f) : Plane → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Cq * (1 + A + B ^ 2)) * eLpNorm f (ENNReal.ofReal p) volume := by
  set q := p / (p - 1) with hq
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hqp : q.HolderConjugate p := hpq.symm
  have hq0 : 0 < q := hqp.pos
  have hpq_mul : (p - 1) * q = p := by rw [hq]; field_simp
  generalize hu : T (asL2 f) = u
  have hUm : StronglyMeasurable (u : Plane → ℂ) := Lp.stronglyMeasurable u
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (Cq * (1 + A + B ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Ff, hFf⟩ : ∃ F, F = eLpNorm f (ENNReal.ofReal p) volume := ⟨_, rfl⟩
  rw [← hc, ← hFf]
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set (Plane), E = fun N : ℕ =>
    {x | ‖(u : Plane → ℂ) x‖ ≤ (N : ℝ)} ∩ Metric.closedBall (0 : Plane) (N : ℝ) := ⟨_, rfl⟩
  have hEm : ∀ N, MeasurableSet (E N) := fun N => hE ▸
    (measurableSet_le hUm.measurable.norm measurable_const).inter
      Metric.isClosed_closedBall.measurableSet
  have hclaim : ∀ N : ℕ, ∫⁻ x in E N, ‖(u : Plane → ℂ) x‖ₑ ^ p ≤ (c * Ff) ^ p := by
    intro N
    have hEN := hEm N
    have hmemE : ∀ x, x ∈ E N ↔ ‖(u : Plane → ℂ) x‖ ≤ N ∧ x ∈ Metric.closedBall (0 : Plane) N := by
      intro x; rw [hE]; rfl
    obtain ⟨G, hG⟩ : ∃ G : Plane → ℂ, G = (E N).indicator
        (fun x => ((‖(u : Plane → ℂ) x‖ ^ (p - 2) : ℝ) : ℂ) * (u : Plane → ℂ) x) := ⟨_, rfl⟩
    have hGin : ∀ x ∈ E N, G x = ((‖(u : Plane → ℂ) x‖ ^ (p - 2) : ℝ) : ℂ) * (u : Plane → ℂ) x :=
      fun x hx => by rw [hG, indicator_of_mem hx]
    have hGout : ∀ x, x ∉ E N → G x = 0 := fun x hx => by rw [hG, indicator_of_notMem hx]
    have hGm : Measurable G := by
      rw [hG]
      exact ((Complex.measurable_ofReal.comp (hUm.measurable.norm.pow_const _)).mul
        hUm.measurable).indicator hEN
    have hGnorm : ∀ x ∈ E N, ‖G x‖ = ‖(u : Plane → ℂ) x‖ ^ (p - 1) := by
      intro x hx
      rw [hGin x hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        show p - 2 = (p - 1) - 1 by ring, j03_rpow_real _ _ (norm_nonneg _) (by linarith)]
    have hGbd : ∀ x, ‖G x‖ ≤ (N : ℝ) ^ (p - 1) := by
      intro x
      by_cases hx : x ∈ E N
      · rw [hGnorm x hx]
        exact Real.rpow_le_rpow (norm_nonneg _) ((hmemE x).mp hx).1 (by linarith)
      · rw [hGout x hx, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hGsupp : ∀ y, y ∉ Metric.closedBall (0 : Plane) N → G y = 0 :=
      fun y hy => hGout y (fun h => hy ((hmemE y).mp h).2)
    have hG2 : MemLp G 2 volume :=
      m03_memLp_of_bdd hGm hGbd (isCompact_closedBall 0 _) hGsupp 2
    have hGq : MemLp G (ENNReal.ofReal q) volume :=
      m03_memLp_of_bdd hGm hGbd (isCompact_closedBall 0 _) hGsupp _
    -- the pairing
    obtain ⟨s, hs⟩ : ∃ s : Plane → ℝ, s = (E N).indicator (fun x => ‖(u : Plane → ℂ) x‖ ^ p) :=
      ⟨_, rfl⟩
    have hs0 : ∀ x, 0 ≤ s x := fun x => by
      rw [hs]; exact indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) x
    have hheq : ∀ x, conj (G x) * (u : Plane → ℂ) x = (s x : ℂ) := by
      intro x
      by_cases hx : x ∈ E N
      · rw [hGin x hx, hs, indicator_of_mem hx, map_mul, Complex.conj_ofReal, mul_assoc,
          Complex.conj_mul', ← j03_rpow_real2 _ p (norm_nonneg _) hp]
        push_cast; ring
      · rw [hGout x hx, hs, indicator_of_notMem hx]; simp
    have hhm : Measurable fun x => conj (G x) * (u : Plane → ℂ) x :=
      (Complex.continuous_conj.measurable.comp hGm).mul hUm.measurable
    have hhint : Integrable (fun x => conj (G x) * (u : Plane → ℂ) x) volume := by
      refine m03_integrable_of_bdd hhm (M := (N : ℝ) ^ (p - 1) * N) (fun x => ?_)
        (isCompact_closedBall 0 (N : ℝ)) (fun y hy => by rw [hGsupp y hy]; simp)
      by_cases hx : x ∈ E N
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hGbd x) ((hmemE x).mp hx).1 (norm_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · rw [hGout x hx]; simp; positivity
    have hsint : Integrable s volume := by
      have := hhint.re
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp [hheq x]
    have hJeq : ∫⁻ x in E N, ‖(u : Plane → ℂ) x‖ₑ ^ p =
        ‖∫ x, conj (G x) * (u : Plane → ℂ) x‖ₑ := by
      rw [integral_congr_ae (Eventually.of_forall hheq), integral_complex_ofReal,
        ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hs0),
        ofReal_integral_eq_lintegral_ofReal hsint (Eventually.of_forall hs0),
        ← lintegral_indicator hEN]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ E N
      · rw [hs, indicator_of_mem hx, indicator_of_mem hx,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
      · rw [hs, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
    have hinner : ∫ x, conj (G x) * (u : Plane → ℂ) x =
        ∫ x, conj (((T†) (asL2 G) : Plane → ℂ) x) * f x := by
      rw [← hu]; exact j03_pair T f G hf2 hG2
    -- Hölder and the adjoint bound
    have hV := hlow (T†) K' A B (by rw [LinearIsometryEquiv.norm_map]; exact hB) hA hK' hrep'
      hH' G hG2 hGq
    have hGnormq : eLpNorm G (ENNReal.ofReal q) volume =
        (∫⁻ x in E N, ‖(u : Plane → ℂ) x‖ₑ ^ p) ^ (1 / q) := by
      rw [j03_eLpNorm_eq hGm.aestronglyMeasurable hq0, ← lintegral_indicator hEN]
      congr 1
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ E N
      · rw [indicator_of_mem hx, ← ofReal_norm, hGnorm x hx,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
          ← Real.rpow_mul (norm_nonneg _), hpq_mul,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
      · rw [indicator_of_notMem hx, hGout x hx, enorm_zero, ENNReal.zero_rpow_of_pos hq0]
    generalize hVdef : (T†) (asL2 G) = V at hinner hV
    rw [hGnormq] at hV
    clear hGnormq
    generalize hJ : ∫⁻ x in E N, ‖(u : Plane → ℂ) x‖ₑ ^ p = J at hJeq hV
    have hJle : J ≤ c * J ^ (1 / q) * Ff := by
      have hJ2 : J = ‖∫ x, conj ((V : Plane → ℂ) x) * f x‖ₑ := by rw [hJeq, hinner]
      refine (le_of_eq hJ2).trans ((enorm_integral_le_lintegral_enorm _).trans ?_)
      have e : ∀ x, ‖conj ((V : Plane → ℂ) x) * f x‖ₑ =
          ((fun x => ‖(V : Plane → ℂ) x‖ₑ) * fun x => ‖f x‖ₑ) x := fun x =>
        j03_enorm_conj_mul _ _
      simp_rw [e]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp
        (Lp.aestronglyMeasurable _).enorm hf2.aestronglyMeasurable.enorm).trans ?_
      rw [← j03_eLpNorm_eq (Lp.aestronglyMeasurable _) hq0,
        ← j03_eLpNorm_eq hf2.aestronglyMeasurable (by linarith), ← hFf]
      rw [hc]
      exact mul_le_mul' hV le_rfl
    have hJtop : J ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal N ^ p * volume (Metric.closedBall (0 : Plane) N))
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
          measure_closedBall_lt_top.ne) ?_
      rw [← hJ]
      calc ∫⁻ x in E N, ‖(u : Plane → ℂ) x‖ₑ ^ p ≤ ∫⁻ _x in E N, ENNReal.ofReal N ^ p := by
            refine setLIntegral_mono measurable_const fun x hx => ?_
            rw [← ofReal_norm]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((hmemE x).mp hx).1) (by linarith)
        _ = ENNReal.ofReal N ^ p * volume (E N) := setLIntegral_const _ _
        _ ≤ _ := by gcongr; exact fun x hx => ((hmemE x).mp hx).2
    rcases eq_or_ne J 0 with hJ0 | hJ0
    · rw [hJ0]; exact zero_le
    have hsum : 1 / q + 1 / p = 1 := by rw [one_div, one_div]; exact hqp.inv_add_inv_eq_one
    have hsplit : J = J ^ (1 / q) * J ^ (1 / p) := by
      rw [← ENNReal.rpow_add _ _ hJ0 hJtop, hsum, ENNReal.rpow_one]
    have hq1 : J ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJtop).ne'
    have hq2 : J ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJtop
    have hroot : J ^ (1 / p) ≤ c * Ff := by
      have : J ^ (1 / q) * J ^ (1 / p) ≤ J ^ (1 / q) * (c * Ff) := by
        rw [← hsplit]; calc J ≤ c * J ^ (1 / q) * Ff := hJle
          _ = J ^ (1 / q) * (c * Ff) := by ring
      exact (ENNReal.mul_le_mul_iff_right hq1 hq2).mp this
    calc J = (J ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
      _ ≤ (c * Ff) ^ p := ENNReal.rpow_le_rpow hroot (by linarith)
  -- monotone convergence
  have hEmono : Monotone E := by
    intro N M hNM x hx
    rw [hE] at hx ⊢
    have h' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    exact ⟨le_trans hx.1 h', Metric.closedBall_subset_closedBall h' hx.2⟩
  have hEuniv : (⋃ N, E N) = univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    rw [hE]
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖(u : Plane → ℂ) x‖ ‖x‖)
    exact Set.mem_iUnion.mpr ⟨N, (le_max_left _ _).trans hN,
      mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hN)⟩
  have hdens : Measurable fun x => ‖(u : Plane → ℂ) x‖ₑ ^ p := hUm.measurable.enorm.pow_const p
  have htot : ∫⁻ x, ‖(u : Plane → ℂ) x‖ₑ ^ p ≤ (c * Ff) ^ p := by
    have h1 : ∫⁻ x, ‖(u : Plane → ℂ) x‖ₑ ^ p =
        volume.withDensity (fun x => ‖(u : Plane → ℂ) x‖ₑ ^ p) (⋃ N, E N) := by
      rw [hEuniv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, hEmono.measure_iUnion]
    refine iSup_le fun N => ?_
    rw [withDensity_apply _ (hEm N)]
    exact hclaim N
  rw [j03_eLpNorm_eq hUm.aestronglyMeasurable (by linarith)]
  calc (∫⁻ x, ‖(u : Plane → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤ ((c * Ff) ^ p) ^ (1 / p) := by gcongr
    _ = c * Ff := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]

/-! ## The theorem -/

/-- Anisotropic scalar Calderón–Zygmund theorem (weak (1,1) and strong (2,2) give all `L^p`
    bounds), with isotropic cubes replaced by the parabolic boxes
    `b02_parBox` (dyadic version: sides `2^k × 4^k`, eight children per parent) and the
    Euclidean distance replaced by `parabolicGauge` (which satisfies the triangle
    inequality, and `|{ρ ≤ t}| = 4 t³`). Proof: repeat the isotropic weak (1,1) and
    interpolation arguments verbatim for this dyadic structure — Calderón–Zygmund selection, good part in `L²`,
    union of dilated boxes has measure `≤ C(Cdil) · ‖f‖₁ / a`, Hörmander off them —
    then Marcinkiewicz interpolation and duality as in the isotropic case. -/
lemma b02_parabolic_cz (Cdil : ℝ) (hCdil : 2 ≤ Cdil) (p : ℝ) (hp : 1 < p) :
    ∃ C > (0 : ℝ),
      ∀ (T : Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
        (K K' : Plane → Plane → ℂ) (A B : ℝ),
        ‖T‖ ≤ B → 0 ≤ A →
        StronglyMeasurable (Function.uncurry K) → KernelRepresents T K →
        b02_HormanderPar Cdil A K →
        StronglyMeasurable (Function.uncurry K') → KernelRepresents (T†) K' →
        b02_HormanderPar Cdil A K' →
        ∀ f : Plane → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
          eLpNorm (T (asL2 f) : Plane → ℂ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * (1 + A + B ^ 2)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hC1 : 1 ≤ Cdil := by linarith
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · obtain ⟨C, hC, hlow⟩ := b02cz_low Cdil hC1 p hp hp2
    exact ⟨C, hC, fun T K K' A B hB hA hK hrep hH _ _ _ f hf2 hfp =>
      hlow T K A B hB hA hK hrep hH f hf2 hfp⟩
  · refine ⟨1, one_pos, fun T K K' A B hB hA hK hrep hH _ _ _ f hf2 hfp => ?_⟩
    have h2 : ENNReal.ofReal 2 = 2 := by simp
    rw [h2]
    have h := m03_op_enorm T hB (asL2 f)
    rw [m03_enorm_asL2 hf2, Lp.enorm_def] at h
    refine h.trans ?_
    gcongr
    nlinarith [sq_nonneg (B - 1)]
  · have hp1 : 0 < p - 1 := by linarith
    have hq1 : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ hp1]; linarith
    have hlow0 := b02cz_low Cdil hC1 (p / (p - 1)) hq1 hq2
    obtain ⟨Cq, hCq, hlow⟩ := hlow0
    refine ⟨Cq, hCq, ?_⟩
    intro T K K' A B hB hA hK hrep hH hK' hrep' hH' f hf2 hfp
    have hh := b02cz_high Cdil p hp2 Cq hlow T K' A B hB hA hK' hrep' hH' f hf2
    exact hh

lemma b02h_sqrt_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

lemma b02h_gauge_sub (u v : Plane) :
    parabolicGauge (u - v) ≤ parabolicGauge u + parabolicGauge v := by
  unfold parabolicGauge
  simp only [PiLp.sub_apply]
  refine max_le ?_ ?_
  · have := abs_sub (u 0) (v 0)
    have := le_max_left |u 0| (Real.sqrt |u 1|)
    have := le_max_left |v 0| (Real.sqrt |v 1|)
    linarith
  · have h1 : Real.sqrt |u 1 - v 1| ≤ Real.sqrt (|u 1| + |v 1|) :=
      Real.sqrt_le_sqrt (abs_sub _ _)
    have h2 := b02h_sqrt_add (|u 1|) (|v 1|) (abs_nonneg _) (abs_nonneg _)
    have := le_max_right |u 0| (Real.sqrt |u 1|)
    have := le_max_right |v 0| (Real.sqrt |v 1|)
    linarith

lemma b02h_gauge_zero : parabolicGauge 0 = 0 := by simp [parabolicGauge]

lemma b02h_unit_decomp (h : Plane) : h = h 0 • unitVec 0 + h 1 • unitVec 1 := by
  ext i; fin_cases i <;> simp [unitVec]

lemma b02h_zpow4 (r : ℝ) : r ^ (-4 : ℤ) = (r ^ 4)⁻¹ := by
  rw [zpow_neg]; norm_cast

lemma b02h_zpow5 (r : ℝ) : r ^ (-5 : ℤ) = (r ^ 5)⁻¹ := by
  rw [zpow_neg]; norm_cast

/-! ### Mean value estimate -/

lemma b02h_mvt (C : ℝ) (hC : 0 ≤ C) (K₀ : Plane → ℂ) (hd : Differentiable ℝ K₀)
    (hb : ∀ x : Plane, x ≠ 0 →
        ‖K₀ x‖ ≤ C * parabolicGauge x ^ (-3 : ℤ) ∧
        ‖fderiv ℝ K₀ x (unitVec 0)‖ ≤ C * parabolicGauge x ^ (-4 : ℤ) ∧
        ‖fderiv ℝ K₀ x (unitVec 1)‖ ≤ C * parabolicGauge x ^ (-5 : ℤ))
    (z h : Plane) (s : ℝ) (hs : 0 < s) (hh0 : |h 0| ≤ s / 2) (hh1 : |h 1| ≤ s ^ 2 / 2)
    (hz : 2 * s ≤ parabolicGauge z) :
    ‖K₀ (z + h) - K₀ z‖ ≤
      8 * C * s / parabolicGauge z ^ 4 + 16 * C * s ^ 2 / parabolicGauge z ^ 5 := by
  set ρ := parabolicGauge z with hρ
  have hρ0 : 0 < ρ := by linarith
  -- the gauge along the segment
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, ρ / 2 ≤ parabolicGauge (z + t • h) := by
    intro t ht
    have hth : parabolicGauge (t • h) ≤ s := by
      unfold parabolicGauge
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      refine max_le ?_ ?_
      · nlinarith [abs_nonneg (h 0), ht.2]
      · calc Real.sqrt (t * |h 1|) ≤ Real.sqrt (s ^ 2) := by
              apply Real.sqrt_le_sqrt; nlinarith [abs_nonneg (h 1), ht.2, sq_nonneg s]
          _ = s := Real.sqrt_sq hs.le
    have := b02h_gauge_sub (z + t • h) (t • h)
    rw [add_sub_cancel_right] at this
    linarith
  -- derivative along the segment
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => K₀ (z + t • h)) (fderiv ℝ K₀ (z + t • h) h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => z + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add z
    exact (hd (z + t • h)).hasFDerivAt.comp_hasDerivAt t h1
  have hbound : ∀ t ∈ Ico (0:ℝ) 1, ‖fderiv ℝ K₀ (z + t • h) h‖ ≤
      8 * C * s / ρ ^ 4 + 16 * C * s ^ 2 / ρ ^ 5 := by
    intro t ht
    set q := z + t • h with hq
    have hq2 := hseg t (Ico_subset_Icc_self ht)
    have hqpos : 0 < parabolicGauge q := by linarith
    have hq0 : q ≠ 0 := by
      intro e; rw [e, b02h_gauge_zero] at hqpos; exact lt_irrefl _ hqpos
    obtain ⟨-, d0, d1⟩ := hb q hq0
    rw [b02h_zpow4] at d0
    rw [b02h_zpow5] at d1
    have e : fderiv ℝ K₀ q h = h 0 • fderiv ℝ K₀ q (unitVec 0) + h 1 • fderiv ℝ K₀ q (unitVec 1) := by
      conv_lhs => rw [b02h_unit_decomp h]
      rw [map_add, map_smul, map_smul]
    have i4 : (parabolicGauge q ^ 4)⁻¹ ≤ 16 / ρ ^ 4 := by
      rw [show (16:ℝ) / ρ ^ 4 = ((ρ / 2) ^ 4)⁻¹ by field_simp; norm_num]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hq2 4)
    have i5 : (parabolicGauge q ^ 5)⁻¹ ≤ 32 / ρ ^ 5 := by
      rw [show (32:ℝ) / ρ ^ 5 = ((ρ / 2) ^ 5)⁻¹ by field_simp; norm_num]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hq2 5)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have a0 : |h 0| * ‖fderiv ℝ K₀ q (unitVec 0)‖ ≤ (s / 2) * (C * (16 / ρ ^ 4)) :=
      mul_le_mul hh0 (d0.trans (mul_le_mul_of_nonneg_left i4 hC)) (norm_nonneg _) (by positivity)
    have a1 : |h 1| * ‖fderiv ℝ K₀ q (unitVec 1)‖ ≤ (s ^ 2 / 2) * (C * (32 / ρ ^ 5)) :=
      mul_le_mul hh1 (d1.trans (mul_le_mul_of_nonneg_left i5 hC)) (norm_nonneg _) (by positivity)
    have e1 : (s / 2) * (C * (16 / ρ ^ 4)) = 8 * C * s / ρ ^ 4 := by ring
    have e2 : (s ^ 2 / 2) * (C * (32 / ρ ^ 5)) = 16 * C * s ^ 2 / ρ ^ 5 := by ring
    linarith
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => K₀ (z + t • h)) (fun t _ => (hder t).hasDerivWithinAt) hbound
  simpa using this

/-! ### Shell summation -/

lemma b02h_shell_real (C s R P : ℝ) (hC : 0 ≤ C) (hs : 0 < s) (hR : 2 * s ≤ R) (hP : 1 ≤ P) :
    (8 * C * s / (P * R) ^ 4 + 16 * C * s ^ 2 / (P * R) ^ 5) * (4 * (2 * (P * R)) ^ 3) ≤
      256 * C * P⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hP0 : 0 < P := by linarith
  set q := s / (P * R) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqle : q ≤ 1 / (2 * P) := by
    rw [hq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hq2 : q ≤ 1 / 2 := hqle.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have heq : (8 * C * s / (P * R) ^ 4 + 16 * C * s ^ 2 / (P * R) ^ 5) * (4 * (2 * (P * R)) ^ 3) =
      256 * C * q + 512 * C * q ^ 2 := by
    rw [hq]; field_simp; ring
  rw [heq]
  have h1 : 512 * C * q ^ 2 ≤ 256 * C * q := by
    have : q ^ 2 ≤ q / 2 := by nlinarith
    nlinarith
  have h2 : 512 * C * q ≤ 256 * C * P⁻¹ := by
    have : q ≤ P⁻¹ / 2 := by
      calc q ≤ 1 / (2 * P) := hqle
        _ = P⁻¹ / 2 := by ring
    nlinarith
  linarith

lemma b02h_cover (c : Plane) (R : ℝ) (hR : 0 < R) :
    {x | R < parabolicGauge (x - c)} ⊆
      ⋃ j : ℕ, {x | (2:ℝ) ^ j * R ≤ parabolicGauge (x - c) ∧
        parabolicGauge (x - c) < (2:ℝ) ^ (j + 1) * R} := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  have h1 : 1 ≤ parabolicGauge (x - c) / R := by rw [le_div_iff₀ hR]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ) < 2)
  refine Set.mem_iUnion.2 ⟨n, ?_, ?_⟩
  · exact (le_div_iff₀ hR).1 hn1
  · exact (div_lt_iff₀ hR).1 hn2

/-- The kernel bounds of `random_parabolic_band_kernel_bounds` give the parabolic Hörmander condition, uniformly.
    Proof: for `y ∈ b02_parBox c s`, `ρ(y - c) < s`; for `ρ(x - c) > Cdil s ≥ 2s` every `z`
    on the segment `[c, y]` has `ρ(x - z) ≥ ρ(x - c)/2` (triangle inequality for `ρ`).
    Mean value theorem: `‖K₀(x-y) - K₀(x-c)‖ ≤ 2⁴ C s ρ(x-c)^{-4} + 2⁵ C s² ρ(x-c)^{-5}`.
    Since `|{ρ ≤ t}| = 4t³`, `∫_{ρ > R} ρ^{-4} = 12/R`, `∫_{ρ > R} ρ^{-5} = 6/R²`; with
    `R = Cdil s` this is bounded independently of `s`. -/
lemma b02_hormander (C : ℝ) (hC : 0 < C) (Cdil : ℝ) (hCdil : 2 ≤ Cdil) :
    ∃ A ≥ (0 : ℝ), ∀ K₀ : Plane → ℂ, Differentiable ℝ K₀ →
      (∀ x : Plane, x ≠ 0 →
        ‖K₀ x‖ ≤ C * parabolicGauge x ^ (-3 : ℤ) ∧
        ‖fderiv ℝ K₀ x (unitVec 0)‖ ≤ C * parabolicGauge x ^ (-4 : ℤ) ∧
        ‖fderiv ℝ K₀ x (unitVec 1)‖ ≤ C * parabolicGauge x ^ (-5 : ℤ)) →
      b02_HormanderPar Cdil A (fun x y ↦ K₀ (x - y)) := by
  refine ⟨512 * C, by positivity, fun K₀ hd hb c s hs y hy => ?_⟩
  set R := Cdil * s with hR_def
  have hR2 : 2 * s ≤ R := by rw [hR_def]; nlinarith
  have hR0 : 0 < R := by linarith
  have hh0 : |(c - y) 0| ≤ s / 2 := by
    rw [PiLp.sub_apply, abs_sub_comm]; exact hy.1
  have hh1 : |(c - y) 1| ≤ s ^ 2 / 2 := by
    rw [PiLp.sub_apply, abs_sub_comm]; exact hy.2
  set S : ℕ → Set Plane := fun j => {x | (2:ℝ) ^ j * R ≤ parabolicGauge (x - c) ∧
    parabolicGauge (x - c) < (2:ℝ) ^ (j + 1) * R} with hS
  set f : Plane → ℝ≥0∞ := fun x => ‖K₀ (x - y) - K₀ (x - c)‖ₑ with hf
  have hshell : ∀ j : ℕ, ∫⁻ x in S j, f x ≤ ENNReal.ofReal (256 * C * ((1:ℝ) / 2) ^ j) := by
    intro j
    set P : ℝ := (2:ℝ) ^ j with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hPR : 0 < P * R := by positivity
    set B : ℝ := 8 * C * s / (P * R) ^ 4 + 16 * C * s ^ 2 / (P * R) ^ 5 with hB
    have hpt : ∀ x ∈ S j, f x ≤ ENNReal.ofReal B := by
      intro x hx
      obtain ⟨hx1, -⟩ := hx
      have hz : 2 * s ≤ parabolicGauge (x - c) := by nlinarith
      have hm := b02h_mvt C hC.le K₀ hd hb (x - c) (c - y) s hs hh0 hh1 hz
      rw [show x - c + (c - y) = x - y by abel] at hm
      show ‖K₀ (x - y) - K₀ (x - c)‖ₑ ≤ _
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (hm.trans ?_)
      have hρ0 : 0 < P * R := hPR
      have i4 : 8 * C * s / parabolicGauge (x - c) ^ 4 ≤ 8 * C * s / (P * R) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hρ0.le hx1 4)
      have i5 : 16 * C * s ^ 2 / parabolicGauge (x - c) ^ 5 ≤ 16 * C * s ^ 2 / (P * R) ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hρ0.le hx1 5)
      rw [hB]; linarith
    have hvol : volume (S j) ≤ ENNReal.ofReal (4 * (2 * (P * R)) ^ 3) := by
      refine (measure_mono ?_).trans (b02cz_gauge_ball_vol c (by positivity))
      intro x hx
      obtain ⟨-, hx2⟩ := hx
      simp only [Set.mem_ofPred_eq]
      have : (2:ℝ) ^ (j + 1) * R = 2 * (P * R) := by rw [hP, pow_succ]; ring
      linarith
    calc ∫⁻ x in S j, f x ≤ ∫⁻ _ in S j, ENNReal.ofReal B :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal B * volume (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (4 * (2 * (P * R)) ^ 3) := by gcongr
      _ = ENNReal.ofReal (B * (4 * (2 * (P * R)) ^ 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (256 * C * P⁻¹) :=
          ENNReal.ofReal_le_ofReal (b02h_shell_real C s R P hC.le hs hR2 hP1)
      _ = ENNReal.ofReal (256 * C * ((1:ℝ) / 2) ^ j) := by
          rw [hP, one_div, inv_pow]
  have hsum : Summable (fun j : ℕ => 256 * C * ((1:ℝ) / 2) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∫⁻ x in {x | Cdil * s < parabolicGauge (x - c)}, ‖K₀ (x - y) - K₀ (x - c)‖ₑ
      ≤ ∫⁻ x in ⋃ j, S j, f x := lintegral_mono_set (b02h_cover c R hR0)
    _ ≤ ∑' j, ∫⁻ x in S j, f x := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (256 * C * ((1:ℝ) / 2) ^ j) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' j, 256 * C * ((1:ℝ) / 2) ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
    _ = ENNReal.ofReal (512 * C) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        rw [show ((1:ℝ) - 1 / 2)⁻¹ = 2 by norm_num]; ring_nf

/-! ### `L²` multipliers as bounded operators -/

lemma b02_asL2_congr {u v : Plane → ℂ} (hu : MemLp u 2 volume) (h : u =ᵐ[volume] v) :
    asL2 u = asL2 v := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left (hu.ae_eq h)]
  exact MemLp.toLp_congr hu _ h

lemma b02_asL2_add {u v : Plane → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    asL2 (u + v) = asL2 u + asL2 v := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left (hu.add hv)]
  exact MemLp.toLp_add hu hv

lemma b02_asL2_smul (c : ℂ) {u : Plane → ℂ} (hu : MemLp u 2 volume) :
    asL2 (c • u) = c • asL2 u := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left (hu.const_smul c)]
  exact MemLp.toLp_const_smul c hu

lemma b02_memLp_mul {m : Plane → ℂ} (hm : Continuous m) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    (G : Lp ℂ 2 (volume : Measure Plane)) : MemLp (fun ξ => m ξ * G ξ) 2 volume :=
  MemLp.of_le_mul (Lp.memLp G) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G))
    (ae_of_all _ fun ξ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))

lemma b02_l2 {m : Plane → ℂ} (hm : Continuous m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : Lp ℂ 2 (volume : Measure Plane)) :
    ‖multiplierL2 m f‖ ≤ C * ‖f‖ := by
  unfold multiplierL2
  rw [LinearIsometryEquiv.norm_map]
  set G := Lp.fourierTransformₗᵢ (X 2) ℂ f
  have hG : MemLp (G : Plane → ℂ) 2 volume := Lp.memLp G
  have hmG := b02_memLp_mul hm hC G
  have e : asL2 (fun ξ => m ξ * G ξ) = hmG.toLp _ := by unfold asL2; rw [dite_eq_left hmG]
  rw [e, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmG)]
  have hle : eLpNorm (fun ξ => m ξ * G ξ) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (G : Plane → ℂ) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmG.aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)) 2
  have hfG : ‖f‖ = ‖G‖ := (LinearIsometryEquiv.norm_map _ f).symm
  rw [hfG, Lp.norm_def]
  calc (eLpNorm (fun ξ => m ξ * G ξ) 2 volume).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (G : Plane → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top) hle
    _ = C * (eLpNorm (G : Plane → ℂ) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

/-- A continuous bounded symbol gives a bounded operator on `L²` agreeing with `multiplierL2`. -/
lemma b02_clm {m : Plane → ℂ} (hm : Continuous m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) :
    ∃ T : Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane),
      (∀ g, T g = multiplierL2 m g) ∧ ‖T‖ ≤ C := by
  set F := Lp.fourierTransformₗᵢ (X 2) ℂ
  have hadd : ∀ g h, multiplierL2 m (g + h) = multiplierL2 m g + multiplierL2 m h := by
    intro g h
    unfold multiplierL2
    rw [← map_add]
    congr 1
    rw [← b02_asL2_add (b02_memLp_mul hm hC _) (b02_memLp_mul hm hC _)]
    refine b02_asL2_congr (b02_memLp_mul hm hC _) ?_
    rw [map_add]
    filter_upwards [Lp.coeFn_add (F g) (F h)] with ξ hξ
    simp only [Pi.add_apply]
    rw [hξ, Pi.add_apply, mul_add]
  have hsmul : ∀ (c : ℂ) g, multiplierL2 m (c • g) = c • multiplierL2 m g := by
    intro c g
    unfold multiplierL2
    rw [← map_smul]
    congr 1
    rw [← b02_asL2_smul c (b02_memLp_mul hm hC _)]
    refine b02_asL2_congr (b02_memLp_mul hm hC _) ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (F g)] with ξ hξ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hξ, Pi.smul_apply, smul_eq_mul]
    ring
  let T0 : Lp ℂ 2 (volume : Measure Plane) →ₗ[ℂ] Lp ℂ 2 (volume : Measure Plane) :=
    { toFun := multiplierL2 m, map_add' := hadd, map_smul' := hsmul }
  refine ⟨T0.mkContinuous C (fun g => b02_l2 hm hC0 hC g), fun g => rfl, ?_⟩
  exact LinearMap.mkContinuous_norm_le _ hC0 _

/-- The adjoint of the multiplier with symbol `m` is the multiplier with symbol `conj m`. -/
lemma b02_adjoint {m : Plane → ℂ} (hm : Continuous m) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    (T T' : Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (hT : ∀ g, T g = multiplierL2 m g)
    (hT' : ∀ g, T' g = multiplierL2 (fun ξ => conj (m ξ)) g) : T† = T' := by
  have hm' : Continuous fun ξ => conj (m ξ) := Complex.continuous_conj.comp hm
  have hC' : ∀ ξ, ‖conj (m ξ)‖ ≤ C := fun ξ => by rw [Complex.norm_conj]; exact hC ξ
  set F := Lp.fourierTransformₗᵢ (X 2) ℂ
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g h
  rw [hT', hT]
  unfold multiplierL2
  have e1 : ∀ (u : Lp ℂ 2 (volume : Measure Plane)) v,
      inner ℂ (F.symm u) v = inner ℂ u (F v) := fun u v => by
    rw [← LinearIsometryEquiv.inner_map_map F, LinearIsometryEquiv.apply_symm_apply]
  have e2 : ∀ (u : Lp ℂ 2 (volume : Measure Plane)) v,
      inner ℂ u (F.symm v) = inner ℂ (F u) v := fun u v => by
    rw [← LinearIsometryEquiv.inner_map_map F, LinearIsometryEquiv.apply_symm_apply]
  rw [e1, e2, j03_inner, j03_inner]
  refine integral_congr_ae ?_
  filter_upwards [m03_coe_asL2 (b02_memLp_mul hm' hC' (F g)),
    m03_coe_asL2 (b02_memLp_mul hm hC (F h))] with ξ h1 h2
  rw [h1, h2, map_mul, Complex.conj_conj]
  ring

/-- `L²` multiplier `T` with symbol `m`, given by convolution with a continuous `K₀` on
    `L²`, is represented by the kernel `K₀(x - y)` in the sense of `KernelRepresents`. -/
lemma b02_represents {m K₀ : Plane → ℂ} (hK₀ : Continuous K₀)
    (T : Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane))
    (hT : ∀ g, T g = multiplierL2 m g)
    (hid : ∀ f : Plane → ℂ, MemLp f 2 volume →
      (multiplierL2 m (asL2 f) : Plane → ℂ) =ᵐ[volume] fun x ↦ ∫ y, K₀ (x - y) * f y) :
    KernelRepresents T (fun x y ↦ K₀ (x - y)) := by
  intro f hfm ⟨M, hM⟩ hfc
  have hf2 : MemLp f 2 volume :=
    hfc.memLp_of_bound hfm.aestronglyMeasurable M (ae_of_all _ hM)
  have hf1 : Integrable f :=
    (HasCompactSupport.memLp_of_bound (p := 1) hfc hfm.aestronglyMeasurable M (ae_of_all _ hM)) |> memLp_one_iff_integrable.1
  filter_upwards [hid f hf2] with x hx _
  refine ⟨?_, ?_⟩
  · obtain ⟨M', hM'⟩ := (hfc.isCompact.image_of_continuousOn
      ((hK₀.comp (continuous_const.sub continuous_id)).continuousOn)).isBounded.exists_norm_le
    refine Integrable.mono' (hf1.norm.mul_const M') ?_ (ae_of_all _ fun y => ?_)
    · exact hfm.aestronglyMeasurable.smul
        (hK₀.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul]
      by_cases hy : y ∈ tsupport f
      · exact mul_le_mul_of_nonneg_left (hM' _ ⟨y, hy, rfl⟩) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul, zero_mul]
  · rw [hT, hx]
    simp only [smul_eq_mul, mul_comm]

/-! ### Conjugate cutoffs -/

lemma b02_conj_adm {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) :
    AdmissibleBandCutoffs (fun u => conj (a u)) (fun u => conj (b u)) := by
  have hsc : ∀ {g : ℝ → ℂ} {S : Set ℝ}, smoothCompact g S →
      smoothCompact (fun u => conj (g u)) S := by
    intro g S hg
    refine ⟨fun r => Complex.conjCLE.contDiff.comp (hg.1 r), ?_, ?_⟩
    · exact hg.2.1.comp_left (g := fun z : ℂ => conj z) (by simp)
    · exact (tsupport_comp_subset (g := fun z : ℂ => conj z) (by simp) g).trans hg.2.2
  refine ⟨hsc hab.1, hsc hab.2.1, fun u hu => ?_, fun u hu => ?_⟩
  · simp [hab.2.2.1 u hu]
  · simp [hab.2.2.2 u hu]

lemma b02_conj_sum {a b : ℝ → ℂ} (L : Finset ℤ) {ε : ℤ → ℂ} (hε : IsSigns ε) (ξ : Plane) :
    bandSum (fun u => conj (a u)) (fun u => conj (b u)) L ε ξ = conj (bandSum a b L ε ξ) := by
  unfold bandSum bandSymbol
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have he : conj (ε ℓ) = ε ℓ := by rcases hε ℓ with h | h <;> simp [h]
  rw [map_mul, map_mul, he]

/-- `L^p` bounds, `1 < p < ∞`, for the randomized band multipliers,
    uniform in the finite band set and the signs. Inputs are `L² ∩ L^p`
    functions (this contains the Schwartz class); the operator is the `L²`
    multiplier `multiplierL2 (bandSum …)`. -/
theorem random_parabolic_band_lp_bounds (a b : ℝ → ℂ)
    (hab : AdmissibleBandCutoffs a b) (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε →
      ∀ f : Plane → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (multiplierL2 (bandSum a b L ε) (asL2 f) : Plane → ℂ)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hab' := b02_conj_adm hab
  obtain ⟨C1, hC1, hB⟩ := random_parabolic_band_kernel_bounds a b hab
  obtain ⟨C2, hC2, hB'⟩ := random_parabolic_band_kernel_bounds _ _ hab'
  have hC0pos : 0 < max C1 C2 := lt_max_of_lt_left hC1
  obtain ⟨Cp, hCp, hcz⟩ := b02_parabolic_cz 2 le_rfl p hp
  obtain ⟨A, hA, hH⟩ := b02_hormander (max C1 C2) hC0pos 2 le_rfl
  refine ⟨Cp * (1 + A + (max C1 C2) ^ 2), by positivity, fun L ε hε f hf2 hfp => ?_⟩
  obtain ⟨hs1, -, hid1, hd1, hk1⟩ := hB L ε hε
  obtain ⟨-, -, hid2, hd2, hk2⟩ := hB' L ε hε
  have hmc : Continuous (bandSum a b L ε) := by
    have hca : Continuous a := (hab.1.1 0).continuous
    have hcb : Continuous b := (hab.2.1.1 0).continuous
    have h0 : Continuous fun ξ : Plane => ξ 0 := by fun_prop
    have h1 : Continuous fun ξ : Plane => ξ 1 := by fun_prop
    unfold bandSum bandSymbol
    exact continuous_finsetSum _ fun ℓ _ => continuous_const.mul
      ((hca.comp (continuous_const.mul h0)).mul (hcb.comp (continuous_const.mul h1)))
  have hmb : ∀ ξ, ‖bandSum a b L ε ξ‖ ≤ max C1 C2 := fun ξ => (hs1 ξ).trans (le_max_left _ _)
  obtain ⟨T, hT, hTn⟩ := b02_clm hmc hC0pos.le hmb
  have hmc' : Continuous fun ξ => conj (bandSum a b L ε ξ) := Complex.continuous_conj.comp hmc
  have hmb' : ∀ ξ, ‖conj (bandSum a b L ε ξ)‖ ≤ max C1 C2 := fun ξ => by
    rw [Complex.norm_conj]; exact hmb ξ
  obtain ⟨T', hT', -⟩ := b02_clm hmc' hC0pos.le hmb'
  have hadj : T† = T' := b02_adjoint hmc hmb T T' hT hT'
  have hconj : (fun ξ => conj (bandSum a b L ε ξ)) =
      bandSum (fun u => conj (a u)) (fun u => conj (b u)) L ε := by
    funext ξ; exact (b02_conj_sum L hε ξ).symm
  have hbd : ∀ (K : Plane → ℂ) (C' : ℝ), C' ≤ max C1 C2 →
      (∀ x : Plane, x ≠ 0 →
        ‖K x‖ ≤ C' * parabolicGauge x ^ (-3 : ℤ) ∧
        ‖fderiv ℝ K x (unitVec 0)‖ ≤ C' * parabolicGauge x ^ (-4 : ℤ) ∧
        ‖fderiv ℝ K x (unitVec 1)‖ ≤ C' * parabolicGauge x ^ (-5 : ℤ)) →
      ∀ x : Plane, x ≠ 0 →
        ‖K x‖ ≤ max C1 C2 * parabolicGauge x ^ (-3 : ℤ) ∧
        ‖fderiv ℝ K x (unitVec 0)‖ ≤ max C1 C2 * parabolicGauge x ^ (-4 : ℤ) ∧
        ‖fderiv ℝ K x (unitVec 1)‖ ≤ max C1 C2 * parabolicGauge x ^ (-5 : ℤ) := by
    intro K C' hC' hk x hx
    have hρ : 0 ≤ parabolicGauge x := (abs_nonneg _).trans (le_max_left _ _)
    obtain ⟨d1, d2, d3⟩ := hk x hx
    exact ⟨d1.trans (mul_le_mul_of_nonneg_right hC' (by positivity)),
      d2.trans (mul_le_mul_of_nonneg_right hC' (by positivity)),
      d3.trans (mul_le_mul_of_nonneg_right hC' (by positivity))⟩
  have hH1 := hH _ hd1 (hbd _ C1 (le_max_left _ _) hk1)
  have hH2 := hH _ hd2 (hbd _ C2 (le_max_right _ _) hk2)
  have hrep1 := b02_represents hd1.continuous T hT hid1
  have hT'' : ∀ g, T' g =
      multiplierL2 (bandSum (fun u => conj (a u)) (fun u => conj (b u)) L ε) g := fun g => by
    rw [hT', hconj]
  have hrep2 := b02_represents hd2.continuous T' hT'' hid2
  rw [← hadj] at hrep2
  have hsm : ∀ K : Plane → ℂ, Continuous K →
      StronglyMeasurable (Function.uncurry fun x y : Plane ↦ K (x - y)) := fun K hK =>
    (hK.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  have key := hcz T _ _ A (max C1 C2) hTn hA
    (hsm _ hd1.continuous) hrep1 hH1 (hsm _ hd2.continuous) hrep2 hH2 f hf2 hfp
  rw [hT (asL2 f)] at key
  exact key

/-- The band projection `P_ℓ f = f_ℓ` (the note's `P_{𝒜_ℓ}`), as an `L²` multiplier. -/
def bandProjection (a b : ℝ → ℂ) (ℓ : ℤ) (f : Plane → ℂ) : Plane → ℂ :=
  (multiplierL2 (bandSymbol a b ℓ) (asL2 f) : Plane → ℂ)

/-- The parabolic square function `(∑_{ℓ ∈ ℤ} |P_ℓ f|²)^{1/2}`, valued in `ℝ≥0∞`. -/
def parabolicSquareFunction (a b : ℝ → ℂ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  (∑' ℓ : ℤ, ‖bandProjection a b ℓ f x‖ₑ ^ 2) ^ (1/2 : ℝ)

/-- The sign pattern attached to `S`: `-1` on `S`, `1` off `S`. -/
def b03_eps (S : Finset ℤ) (ℓ : ℤ) : ℂ := if ℓ ∈ S then -1 else 1

lemma b03_isSigns (S : Finset ℤ) : IsSigns (b03_eps S) := fun ℓ => by
  unfold b03_eps; split_ifs <;> simp

lemma b03_split (g : ℂ → ℝ) (z : ℤ → ℂ) {j : ℤ} {L : Finset ℤ} (hj : j ∉ L) (w : ℂ) :
    ∑ S ∈ (insert j L).powerset, g (w + ∑ ℓ ∈ insert j L, b03_eps S ℓ * z ℓ) =
      ∑ S ∈ L.powerset, g ((w + z j) + ∑ ℓ ∈ L, b03_eps S ℓ * z ℓ) +
      ∑ S ∈ L.powerset, g ((w - z j) + ∑ ℓ ∈ L, b03_eps S ℓ * z ℓ) := by
  rw [Finset.sum_powerset_insert hj]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hjS : j ∉ S := fun h => hj (Finset.mem_powerset.1 hS h)
    rw [Finset.sum_insert hj]
    congr 1
    simp only [b03_eps, hjS, ite_false, one_mul]
    ring
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_insert hj]
    have : ∑ ℓ ∈ L, b03_eps (insert j S) ℓ * z ℓ = ∑ ℓ ∈ L, b03_eps S ℓ * z ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hne : ℓ ≠ j := fun h => hj (h ▸ hℓ)
      simp [b03_eps, Finset.mem_insert, hne]
    rw [this]
    congr 1
    simp only [b03_eps, Finset.mem_insert_self, ite_true]
    ring

lemma b03_m2 (z : ℤ → ℂ) (L : Finset ℤ) : ∀ w : ℂ,
    ∑ S ∈ L.powerset, ‖w + ∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ 2 =
      (2:ℝ) ^ L.card * (‖w‖ ^ 2 + ∑ ℓ ∈ L, ‖z ℓ‖ ^ 2) := by
  refine Finset.induction_on L ?_ ?_
  · intro w; simp
  · intro j L hj ih w
    rw [b03_split (fun u => ‖u‖ ^ 2) z hj w, ih, ih, Finset.card_insert_of_notMem hj,
      Finset.sum_insert hj]
    have h := parallelogram_law_with_norm ℝ w (z j)
    rw [pow_succ]
    linear_combination (2:ℝ) ^ L.card * h

lemma b03_quart (w z : ℂ) :
    ‖w + z‖ ^ 4 + ‖w - z‖ ^ 4 ≤ 2 * (‖w‖ ^ 4 + 6 * ‖w‖ ^ 2 * ‖z‖ ^ 2 + ‖z‖ ^ 4) := by
  have h1 := norm_add_sq_real w z
  have h2 := norm_sub_sq_real w z
  have h3 := abs_real_inner_le_norm w z
  have h4 : (inner ℝ w z) ^ 2 ≤ ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h3
    rw [abs_mul_abs_self] at this
    nlinarith
  have e1 : ‖w + z‖ ^ 4 = (‖w + z‖ ^ 2) ^ 2 := by ring
  have e2 : ‖w - z‖ ^ 4 = (‖w - z‖ ^ 2) ^ 2 := by ring
  rw [e1, e2, h1, h2]
  nlinarith [h4]

lemma b03_m4 (z : ℤ → ℂ) (L : Finset ℤ) : ∀ w : ℂ,
    ∑ S ∈ L.powerset, ‖w + ∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ 4 ≤
      (2:ℝ) ^ L.card * (‖w‖ ^ 4 + 6 * ‖w‖ ^ 2 * (∑ ℓ ∈ L, ‖z ℓ‖ ^ 2) +
        3 * (∑ ℓ ∈ L, ‖z ℓ‖ ^ 2) ^ 2) := by
  refine Finset.induction_on L ?_ ?_
  · intro w; simp
  · intro j L hj ih w
    rw [b03_split (fun u => ‖u‖ ^ 4) z hj w, Finset.card_insert_of_notMem hj,
      Finset.sum_insert hj]
    have i1 := ih (w + z j)
    have i2 := ih (w - z j)
    have hq := b03_quart w (z j)
    have hpar := parallelogram_law_with_norm ℝ w (z j)
    set T := ∑ ℓ ∈ L, ‖z ℓ‖ ^ 2
    set P := (2:ℝ) ^ L.card
    have hP : 0 ≤ P := by positivity
    have hpar' : P * T * (‖w + z j‖ ^ 2 + ‖w - z j‖ ^ 2) =
        P * T * (2 * (‖w‖ ^ 2 + ‖z j‖ ^ 2)) := by
      rw [← hpar]
    have hq' := mul_le_mul_of_nonneg_left hq hP
    have hv : 0 ≤ P * ‖z j‖ ^ 4 := by positivity
    calc _ ≤ P * (‖w + z j‖ ^ 4 + 6 * ‖w + z j‖ ^ 2 * T + 3 * T ^ 2) +
          P * (‖w - z j‖ ^ 4 + 6 * ‖w - z j‖ ^ 2 * T + 3 * T ^ 2) := add_le_add i1 i2
      _ ≤ _ := by rw [pow_succ (2:ℝ) L.card]; nlinarith [hpar', hq', hv]

/-- Lower Khintchine bound over all sign patterns of a finite set. -/
lemma b03_khin (z : ℤ → ℂ) (L : Finset ℤ) {p : ℝ} (hp : 0 < p) :
    (2:ℝ) ^ L.card / 12 * ((∑ ℓ ∈ L, ‖z ℓ‖ ^ 2) / 2) ^ (p / 2) ≤
      ∑ S ∈ L.powerset, ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ p := by
  set T := ∑ ℓ ∈ L, ‖z ℓ‖ ^ 2 with hT
  set N := (2:ℝ) ^ L.card with hN
  set X : Finset ℤ → ℝ := fun S => ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ 2 with hX
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hN0 : 0 < N := by positivity
  have hRHS : 0 ≤ ∑ S ∈ L.powerset, ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ p :=
    Finset.sum_nonneg fun _ _ => by positivity
  rcases hT0.eq_or_lt with hT0' | hTpos
  · rw [← hT0', zero_div, Real.zero_rpow (by positivity), mul_zero]; exact hRHS
  have m2 : ∑ S ∈ L.powerset, X S = N * T := by
    simpa using b03_m2 z L 0
  have m4 : ∑ S ∈ L.powerset, X S ^ 2 ≤ N * (3 * T ^ 2) := by
    have := b03_m4 z L 0
    simp only [zero_add, norm_zero] at this
    have e : ∀ S, X S ^ 2 = ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ 4 := fun S => by
      simp only [hX]; ring
    simp_rw [e]
    calc _ ≤ _ := this
      _ = N * (3 * T ^ 2) := by simp [hN, hT]
  set P := L.powerset.filter (fun S => T / 2 < X S) with hPdef
  have hsplit := Finset.sum_filter_add_sum_filter_not L.powerset (fun S => T / 2 < X S) X
  have hcardle : ((L.powerset.filter (fun S => ¬ T / 2 < X S)).card : ℝ) ≤ N := by
    have := Finset.card_le_card (Finset.filter_subset (fun S => ¬ T / 2 < X S) L.powerset)
    rw [Finset.card_powerset] at this
    rw [hN]; exact_mod_cast this
  have hnot : ∑ S ∈ L.powerset.filter (fun S => ¬ T / 2 < X S), X S ≤ N * (T / 2) := by
    calc _ ≤ ∑ S ∈ L.powerset.filter (fun S => ¬ T / 2 < X S), T / 2 :=
          Finset.sum_le_sum fun S hS => le_of_not_gt (Finset.mem_filter.1 hS).2
      _ = (L.powerset.filter (fun S => ¬ T / 2 < X S)).card * (T / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (T / 2) := mul_le_mul_of_nonneg_right hcardle (by positivity)
  have hPsum : N * T / 2 ≤ ∑ S ∈ P, X S := by
    have := hsplit; rw [m2] at this; linarith
  have hCS : (∑ S ∈ P, X S) ^ 2 ≤ (P.card : ℝ) * ∑ S ∈ P, X S ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) X
    simpa using this
  have hsub : ∑ S ∈ P, X S ^ 2 ≤ ∑ S ∈ L.powerset, X S ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hcard : N / 12 ≤ (P.card : ℝ) := by
    have hc0 : (0:ℝ) ≤ P.card := by positivity
    have h1 : (N * T / 2) ^ 2 ≤ (P.card : ℝ) * (N * (3 * T ^ 2)) := by
      calc (N * T / 2) ^ 2 ≤ (∑ S ∈ P, X S) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hPsum 2
        _ ≤ _ := hCS
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsub.trans m4) hc0
    have hNT : 0 < N * T ^ 2 := by positivity
    have h2 : (N / 12) * (N * T ^ 2) ≤ (P.card : ℝ) * (N * T ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right h2 hNT
  have hpt : ∀ S ∈ P, (T / 2) ^ (p / 2) ≤ ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ p := by
    intro S hS
    have hlt := (Finset.mem_filter.1 hS).2
    have e : ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ p = (X S) ^ (p / 2) := by
      simp only [hX]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hlt.le (by positivity)
  calc N / 12 * (T / 2) ^ (p / 2) ≤ (P.card : ℝ) * (T / 2) ^ (p / 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ S ∈ P, (T / 2) ^ (p / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ P, ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ p := Finset.sum_le_sum hpt
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity

/-- `ℝ≥0∞` form of the lower Khintchine bound. -/
lemma b03_khin_enn (z : ℤ → ℂ) (L : Finset ℤ) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal ((2:ℝ) ^ L.card) * (∑ ℓ ∈ L, ‖z ℓ‖ₑ ^ 2) ^ (p / 2) ≤
      ENNReal.ofReal (12 * 2 ^ (p / 2)) *
        ∑ S ∈ L.powerset, ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ₑ ^ p := by
  have hk := b03_khin z L hp
  set T := ∑ ℓ ∈ L, ‖z ℓ‖ ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have e1 : (∑ ℓ ∈ L, ‖z ℓ‖ₑ ^ 2) = ENNReal.ofReal T := by
    rw [hT, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have e2 : ∀ S, ‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ₑ ^ p =
      ENNReal.ofReal (‖∑ ℓ ∈ L, b03_eps S ℓ * z ℓ‖ ^ p) := fun S => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp_rw [e2]
  rw [e1, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.ofReal_rpow_of_nonneg hT0 (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hdiv : (T / 2) ^ (p / 2) = T ^ (p / 2) / 2 ^ (p / 2) :=
    Real.div_rpow hT0 (by norm_num) _
  rw [hdiv] at hk
  have h2 : (0:ℝ) < 2 ^ (p / 2) := by positivity
  have : (2:ℝ) ^ L.card * T ^ (p / 2) =
      12 * 2 ^ (p / 2) * ((2:ℝ) ^ L.card / 12 * (T ^ (p / 2) / 2 ^ (p / 2))) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-! ### Linearity of the band multipliers in the symbol -/

lemma b03_cont {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) : Continuous a ∧ Continuous b :=
  ⟨(hab.1.1 0).continuous, (hab.2.1.1 0).continuous⟩

lemma b03_symbol_cont {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ℓ : ℤ) :
    Continuous (bandSymbol a b ℓ) := by
  obtain ⟨ha, hb⟩ := b03_cont hab
  unfold bandSymbol
  have h0 : Continuous fun ξ : Plane => ξ 0 := by fun_prop
  have h1 : Continuous fun ξ : Plane => ξ 1 := by fun_prop
  exact (ha.comp (continuous_const.mul h0)).mul (hb.comp (continuous_const.mul h1))

lemma b03_symbol_bdd {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) :
    ∃ C, ∀ ℓ ξ, ‖bandSymbol a b ℓ ξ‖ ≤ C := by
  obtain ⟨ha, hb⟩ := b03_cont hab
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hab.1.2.1
  obtain ⟨Cb, hCb⟩ := hb.bounded_above_of_compact_support hab.2.1.2.1
  refine ⟨Ca * Cb, fun ℓ ξ => ?_⟩
  unfold bandSymbol
  rw [norm_mul]
  exact mul_le_mul (hCa _) (hCb _) (norm_nonneg _) ((norm_nonneg _).trans (hCa 0))

lemma b03_memLp_mul {m : Plane → ℂ} (hm : Continuous m) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    {G : Plane → ℂ} (hG : MemLp G 2 volume) : MemLp (fun ξ => m ξ * G ξ) 2 volume :=
  MemLp.of_le_mul hG (hm.aestronglyMeasurable.mul hG.aestronglyMeasurable)
    (ae_of_all _ fun ξ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))

lemma b03_asL2_add {u v : Plane → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    asL2 (u + v) = asL2 u + asL2 v := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left (hu.add hv)]
  exact MemLp.toLp_add hu hv

lemma b03_asL2_smul (c : ℂ) {u : Plane → ℂ} (hu : MemLp u 2 volume) :
    asL2 (c • u) = c • asL2 u := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left (hu.const_smul c)]
  exact MemLp.toLp_const_smul c hu

lemma b03_asL2_sum {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (ε : ℤ → ℂ)
    {G : Plane → ℂ} (hG : MemLp G 2 volume) (L : Finset ℤ) :
    asL2 (fun ξ => bandSum a b L ε ξ * G ξ) =
      ∑ ℓ ∈ L, ε ℓ • asL2 (fun ξ => bandSymbol a b ℓ ξ * G ξ) := by
  obtain ⟨C, hC⟩ := b03_symbol_bdd hab
  have hpiece : ∀ ℓ, MemLp (fun ξ => bandSymbol a b ℓ ξ * G ξ) 2 volume := fun ℓ =>
    b03_memLp_mul (b03_symbol_cont hab ℓ) (hC ℓ) hG
  have hsumL : ∀ L : Finset ℤ, MemLp (fun ξ => bandSum a b L ε ξ * G ξ) 2 volume := by
    intro L
    have e : (fun ξ => bandSum a b L ε ξ * G ξ) =
        ∑ ℓ ∈ L, ε ℓ • (fun ξ => bandSymbol a b ℓ ξ * G ξ) := by
      funext ξ
      simp [bandSum, Finset.sum_mul, Finset.sum_apply, mul_assoc]
    rw [e]
    exact memLp_finsetSum' L fun ℓ _ => (hpiece ℓ).const_smul (ε ℓ)
  refine Finset.induction_on L ?_ ?_
  · have : (fun ξ => bandSum a b ∅ ε ξ * G ξ) = 0 := by funext ξ; simp [bandSum]
    rw [this, Finset.sum_empty]
    unfold asL2
    rw [dite_eq_left MemLp.zero]
    exact MemLp.toLp_zero _
  · intro j L hj ih
    have e : (fun ξ => bandSum a b (insert j L) ε ξ * G ξ) =
        ε j • (fun ξ => bandSymbol a b j ξ * G ξ) + (fun ξ => bandSum a b L ε ξ * G ξ) := by
      funext ξ
      simp only [bandSum, Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, b03_asL2_add ((hpiece j).const_smul _) (hsumL L), b03_asL2_smul _ (hpiece j), ih,
      Finset.sum_insert hj]

lemma b03_mult_sum {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) (f : Lp ℂ 2 (volume : Measure Plane)) :
    multiplierL2 (bandSum a b L ε) f =
      ∑ ℓ ∈ L, ε ℓ • multiplierL2 (bandSymbol a b ℓ) f := by
  unfold multiplierL2
  rw [b03_asL2_sum hab ε (Lp.memLp _) L, map_sum]
  simp only [map_smul]

lemma b03_coe_sum (L : Finset ℤ) (c : ℤ → ℂ) (u : ℤ → Lp ℂ 2 (volume : Measure Plane)) :
    (⇑(∑ ℓ ∈ L, c ℓ • u ℓ) : Plane → ℂ) =ᵐ[volume] fun x => ∑ ℓ ∈ L, c ℓ * u ℓ x := by
  refine Finset.induction_on L ?_ ?_
  · simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
    simp
  · intro j L hj ih
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • u j) (∑ ℓ ∈ L, c ℓ • u ℓ), Lp.coeFn_smul (c j) (u j), ih]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]

lemma b03_ae_sum {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) (L : Finset ℤ)
    (ε : ℤ → ℂ) (f : Plane → ℂ) :
    (multiplierL2 (bandSum a b L ε) (asL2 f) : Plane → ℂ) =ᵐ[volume]
      fun x => ∑ ℓ ∈ L, ε ℓ * bandProjection a b ℓ f x := by
  rw [b03_mult_sum hab L ε (asL2 f)]
  exact b03_coe_sum L ε _

/-! ### The finite square-function bound -/

lemma b03_lint_pow {g : Plane → ℂ} (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖g x‖ₑ ^ p = eLpNorm g (ENNReal.ofReal p) volume ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

lemma b03_finite {a b : ℝ → ℂ} (hab : AdmissibleBandCutoffs a b) {p : ℝ} (hp : 1 < p)
    {C2 : ℝ} (hB2 : ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε →
      ∀ f : Plane → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (multiplierL2 (bandSum a b L ε) (asL2 f) : Plane → ℂ)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C2 * eLpNorm f (ENNReal.ofReal p) volume)
    (f : Plane → ℂ) (hf2 : MemLp f 2 volume) (hfp : MemLp f (ENNReal.ofReal p) volume)
    (L : Finset ℤ) :
    ∫⁻ x, (∑ ℓ ∈ L, ‖bandProjection a b ℓ f x‖ₑ ^ 2) ^ (p / 2) ≤
      ENNReal.ofReal (12 * 2 ^ (p / 2)) *
        (ENNReal.ofReal C2 * eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  have hp0 : 0 < p := by linarith
  set g : Finset ℤ → Plane → ℂ := fun S x =>
    (multiplierL2 (bandSum a b L (b03_eps S)) (asL2 f) : Plane → ℂ) x with hg
  have hae : ∀ᵐ x ∂volume, ∀ S ∈ L.powerset,
      g S x = ∑ ℓ ∈ L, b03_eps S ℓ * bandProjection a b ℓ f x :=
    (eventually_all_finset _).2 fun S _ => b03_ae_sum hab L (b03_eps S) f
  have hgm : ∀ S, AEStronglyMeasurable (g S) volume := fun S => Lp.aestronglyMeasurable _
  set Y := ENNReal.ofReal C2 * eLpNorm f (ENNReal.ofReal p) volume
  have hN : ENNReal.ofReal ((2:ℝ) ^ L.card) = ((L.powerset.card : ℕ) : ℝ≥0∞) := by
    rw [Finset.card_powerset]; push_cast
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  have hN0 : ENNReal.ofReal ((2:ℝ) ^ L.card) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hmain : ENNReal.ofReal ((2:ℝ) ^ L.card) *
      ∫⁻ x, (∑ ℓ ∈ L, ‖bandProjection a b ℓ f x‖ₑ ^ 2) ^ (p / 2) ≤
      ENNReal.ofReal ((2:ℝ) ^ L.card) * (ENNReal.ofReal (12 * 2 ^ (p / 2)) * Y ^ p) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ x, ENNReal.ofReal ((2:ℝ) ^ L.card) *
          (∑ ℓ ∈ L, ‖bandProjection a b ℓ f x‖ₑ ^ 2) ^ (p / 2)
        ≤ ∫⁻ x, ENNReal.ofReal (12 * 2 ^ (p / 2)) * ∑ S ∈ L.powerset, ‖g S x‖ₑ ^ p := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with x hx
          have := b03_khin_enn (fun ℓ => bandProjection a b ℓ f x) L hp0
          refine this.trans_eq ?_
          congr 1
          exact Finset.sum_congr rfl fun S hS => by rw [hx S hS]
      _ = ENNReal.ofReal (12 * 2 ^ (p / 2)) * ∑ S ∈ L.powerset, ∫⁻ x, ‖g S x‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun S _ => ((hgm S).enorm.pow_const p)]
      _ ≤ ENNReal.ofReal (12 * 2 ^ (p / 2)) * ∑ S ∈ L.powerset, Y ^ p := by
          gcongr with S hS
          rw [b03_lint_pow (hgm S) hp0]
          exact ENNReal.rpow_le_rpow (hB2 L (b03_eps S) (b03_isSigns S) f hf2 hfp) hp0.le
      _ = ENNReal.ofReal ((2:ℝ) ^ L.card) * (ENNReal.ofReal (12 * 2 ^ (p / 2)) * Y ^ p) := by
          rw [Finset.sum_const, nsmul_eq_mul, hN]; ring
  exact (ENNReal.mul_le_mul_iff_right hN0 ENNReal.ofReal_ne_top).1 hmain

/-- Parabolic Littlewood–Paley: the full (countable) square function of
    the concrete band projections is bounded on `L^p`, `1 < p < ∞`. -/
theorem parabolic_littlewood_paley_proof (a b : ℝ → ℂ)
    (hab : AdmissibleBandCutoffs a b) (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ f : Plane → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
      nonnegativeLpNorm volume p (parabolicSquareFunction a b f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C2, hC2, hB2⟩ := random_parabolic_band_lp_bounds a b hab p hp
  have hp0 : 0 < p := by linarith
  set c : ℝ := 12 * 2 ^ (p / 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c ^ (1 / p) * C2, by positivity, fun f hf2 hfp => ?_⟩
  set Y := ENNReal.ofReal C2 * eLpNorm f (ENNReal.ofReal p) volume with hY
  set s : ℕ → Plane → ℝ≥0∞ := fun n x =>
    ∑ ℓ ∈ Finset.Icc (-(n:ℤ)) n, ‖bandProjection a b ℓ f x‖ₑ ^ 2 with hs
  have hcover : ∀ t : Finset ℤ, ∃ n : ℕ, t ⊆ Finset.Icc (-(n:ℤ)) n := fun t => by
    refine ⟨t.sup Int.natAbs, fun ℓ hℓ => ?_⟩
    have h1 : ℓ.natAbs ≤ t.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hℓ
    rw [Finset.mem_Icc]; omega
  have hpt : ∀ x, parabolicSquareFunction a b f x ^ p = ⨆ n, s n x ^ (p / 2) := by
    intro x
    unfold parabolicSquareFunction
    rw [← ENNReal.rpow_mul, ENNReal.tsum_eq_iSup_sum' _ hcover]
    have hq : (1 / 2 : ℝ) * p = p / 2 := by ring
    rw [hq]
    exact Monotone.map_iSup_of_continuousAt (f := fun t : ℝ≥0∞ => t ^ (p / 2))
      (ENNReal.continuous_rpow_const.continuousAt) (ENNReal.monotone_rpow_of_nonneg (by positivity))
      (by simp [ENNReal.zero_rpow_of_pos (by positivity : (0:ℝ) < p / 2)])
  have hmeas : ∀ n, AEMeasurable (fun x => s n x ^ (p / 2)) volume := fun n => by
    refine AEMeasurable.pow_const ?_ _
    refine Finset.aemeasurable_fun_sum _ fun ℓ _ => ?_
    exact ((Lp.aestronglyMeasurable _).enorm).pow_const 2
  have hmono : ∀ x, Monotone fun n => s n x ^ (p / 2) := fun x n m hnm => by
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine Finset.sum_le_sum_of_subset fun ℓ hℓ => ?_
    rw [Finset.mem_Icc] at hℓ ⊢
    constructor <;> omega
  have hint : ∫⁻ x, parabolicSquareFunction a b f x ^ p ≤ ENNReal.ofReal c * Y ^ p := by
    simp_rw [hpt]
    rw [lintegral_iSup' hmeas (ae_of_all _ hmono)]
    exact iSup_le fun n => b03_finite hab hp hB2 f hf2 hfp _
  unfold nonnegativeLpNorm
  calc (∫⁻ x, parabolicSquareFunction a b f x ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal c * Y ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (c ^ (1 / p)) * Y := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hc0.le (by positivity)]
    _ = ENNReal.ofReal (c ^ (1 / p) * C2) * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [ENNReal.ofReal_mul (by positivity), hY, mul_assoc]

/-! ## Periodic averaging and windowed polynomials -/

/-- The closed unit cube `[0,1]^d`. -/
def unitCube (d : ℕ) : Set (X d) := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}

/-- A `ℤ^d`-periodic function is invariant under every integer translation. -/
lemma b04_inv_int {d : ℕ} {g : X d → ℝ}
    (hper : ∀ (x : X d) (i : Fin d), g (x + EuclideanSpace.single i 1) = g x)
    (v : X d) (hv : ∀ i, ∃ n : ℤ, v i = n) (x : X d) : g (v + x) = g x := by
  let S : AddSubgroup (X d) :=
    { carrier := {v | ∀ x, g (v + x) = g x}
      add_mem' := fun {a b} ha hb x ↦ by
        rw [add_assoc]; exact (ha (b + x)).trans (hb x)
      zero_mem' := fun x ↦ by simp
      neg_mem' := fun {a} ha x ↦ by
        have := ha (-a + x); rw [add_neg_cancel_left] at this; exact this.symm }
  have hsingle : ∀ i, EuclideanSpace.single i (1:ℝ) ∈ S := fun i x ↦ by
    rw [add_comm]; exact hper x i
  choose n hn using hv
  have hv' : v = ∑ i, (n i) • EuclideanSpace.single i (1:ℝ) := by
    ext j
    simp [hn, Pi.single_apply]
  have : v ∈ S := by
    rw [hv']
    exact AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ (hsingle i) _
  exact this x

lemma b04_cube_eq (d : ℕ) :
    unitCube d = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹' Icc 0 1 := by
  ext x; simp [unitCube, Pi.le_def, forall_and]

lemma b04_vol (d : ℕ) : volume (unitCube d) = 1 := by
  rw [b04_cube_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

lemma b04_compact (d : ℕ) : IsCompact (unitCube d) := by
  have : unitCube d = (WithLp.toLp 2 : (Fin d → ℝ) → X d) '' Icc 0 1 := by
    rw [b04_cube_eq]
    ext x
    constructor
    · intro hx; exact ⟨WithLp.ofLp x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [this]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

lemma b04_bdd {d : ℕ} {g : X d → ℝ} (hg : Continuous g)
    (hper : ∀ (x : X d) (i : Fin d), g (x + EuclideanSpace.single i 1) = g x) :
    ∃ M, ∀ x, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := (b04_compact d).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun x ↦ ?_⟩
  set v : X d := WithLp.toLp 2 (fun i ↦ -(⌊x i⌋ : ℝ)) with hv
  have hx : g x = g (v + x) :=
    (b04_inv_int hper v (fun i ↦ ⟨-⌊x i⌋, by simp [v]⟩) x).symm
  have hmem : v + x ∈ unitCube d := by
    intro i
    simp only [v, PiLp.add_apply, Set.mem_Icc]
    have h1 := Int.floor_le (x i)
    have h2 := Int.lt_floor_add_one (x i)
    constructor <;> simp <;> linarith
  rw [hx, ← Real.norm_eq_abs]
  exact hM _ hmem

open scoped Pointwise in
lemma b04_shift {d : ℕ} {g : X d → ℝ}
    (hper : ∀ (x : X d) (i : Fin d), g (x + EuclideanSpace.single i 1) = g x) (a : X d) :
    ∫ t in unitCube d, g (a + t) = ∫ t in unitCube d, g t := by
  let Λ : AddSubgroup (X d) :=
    { carrier := {v | ∀ i, ∃ n : ℤ, v i = n}
      add_mem' := fun {v w} hv hw i ↦ by
        obtain ⟨n, hn⟩ := hv i; obtain ⟨m, hm⟩ := hw i
        exact ⟨n + m, by simp [hn, hm]⟩
      zero_mem' := fun i ↦ ⟨0, by simp⟩
      neg_mem' := fun {v} hv i ↦ by obtain ⟨n, hn⟩ := hv i; exact ⟨-n, by simp [hn]⟩ }
  set Q' : Set (X d) := {x | ∀ i, x i ∈ Ico (0:ℝ) 1} with hQ'
  have hQ'eq : Q' = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹' (Set.pi univ fun _ ↦ Ico 0 1) := by
    ext x; simp [Q']
  have hae : Q' =ᵐ[volume] unitCube d := by
    rw [hQ'eq, b04_cube_eq]
    exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq
      (Measure.univ_pi_Ico_ae_eq_Icc)
  have hs : IsAddFundamentalDomain Λ Q' volume := by
    refine IsAddFundamentalDomain.mk' ?_ fun x ↦ ?_
    · rw [hQ'eq]
      exact ((PiLp.volume_preserving_ofLp (Fin d)).measurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)).nullMeasurableSet
    · refine ⟨⟨WithLp.toLp 2 (fun i ↦ -(⌊x i⌋ : ℝ)), fun i ↦ ⟨-⌊x i⌋, by simp⟩⟩, ?_, ?_⟩
      · intro i
        show (WithLp.toLp 2 (fun i ↦ -(⌊x i⌋ : ℝ)) + x) i ∈ Ico 0 1
        simp only [PiLp.add_apply, Set.mem_Ico]
        have h1 := Int.floor_le (x i)
        have h2 := Int.lt_floor_add_one (x i)
        (constructor <;> simp); linarith
      · rintro ⟨w, hw⟩ hwx
        apply Subtype.ext
        ext i
        obtain ⟨n, hn⟩ := hw i
        have h3 := hwx i
        change (w + x) i ∈ Ico 0 1 at h3
        simp only [PiLp.add_apply, Set.mem_Ico, hn] at h3
        have h4 : ⌊x i⌋ = -n := by
          rw [Int.floor_eq_iff]; push_cast; constructor
          · linarith
          · linarith
        simp [hn, h4]
  have : Countable Λ := by
    refine Function.Injective.countable (f := fun v : Λ ↦ fun i ↦ ⌊(v : X d) i⌋) ?_
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    apply Subtype.ext; ext i
    have := congrFun hvw i
    obtain ⟨n, hn⟩ := hv i; obtain ⟨m, hm⟩ := hw i
    simp only [hn, hm, Int.floor_intCast] at this
    simp [hn, hm, this]
  have ht := hs.vadd_of_comm a
  have hinv : ∀ (v : Λ) (x : X d), g (v +ᵥ x) = g x :=
    fun v x ↦ b04_inv_int hper v v.2 x
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae, hs.setIntegral_eq ht hinv]
  have hpre : (fun t ↦ a + t) ⁻¹' (a +ᵥ Q') = Q' := by
    ext t; simp [Set.mem_vadd_set]
  rw [← (measurePreserving_add_left volume a).setIntegral_preimage_emb
    (measurableEmbedding_addLeft a) g, hpre]

/-- `L¹` continuity of translation for continuous compactly supported functions. -/
lemma b04_translate_cc {d : ℕ} {h : X d → ℝ} (hc : Continuous h) (hcs : HasCompactSupport h) :
    Tendsto (fun s : X d ↦ ∫ z, ‖h (z + s) - h z‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  set K := Metric.cthickening 1 (tsupport h) with hKdef
  have hK : IsCompact K := hcs.isCompact.cthickening
  have hbi : Integrable (K.indicator fun _ ↦ 2 * C) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝 (0 : X d))
    (F := fun s z ↦ ‖h (z + s) - h z‖) (f := fun _ ↦ (0:ℝ)) (K.indicator fun _ ↦ 2 * C)
    (Eventually.of_forall fun s ↦
      ((hc.comp (continuous_id.add continuous_const)).sub hc).norm.aestronglyMeasurable)
    ?_ hbi ?_
  · simpa using this
  · filter_upwards [Metric.ball_mem_nhds (0 : X d) one_pos] with s hs
    refine ae_of_all _ fun z ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hs
    simp only [norm_norm]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      calc ‖h (z + s) - h z‖ ≤ ‖h (z + s)‖ + ‖h z‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    · rw [indicator_of_notMem hz]
      have h1 : h z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hz' ↦ hz (Metric.self_subset_cthickening _ hz')
      have h2 : h (z + s) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hz' ↦ hz ?_
        refine Metric.mem_cthickening_of_dist_le z (z + s) 1 _ hz' ?_
        rw [dist_eq_norm]; simpa using hs.le
      simp [h1, h2]
  · refine ae_of_all _ fun z ↦ ?_
    have hcont : Continuous fun s : X d ↦ ‖h (z + s) - h z‖ :=
      ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).norm
    simpa using hcont.tendsto (0 : X d)

/-- `L¹` continuity of translation for integrable functions. -/
lemma b04_translate {d : ℕ} {h : X d → ℝ} (hh : Integrable h) :
    Tendsto (fun s : X d ↦ ∫ z, ‖h (z + s) - h z‖) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨h', hcs, hint, hc, hi'⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (show 0 < η / 3 by positivity)
  have hcc := Metric.tendsto_nhds.mp (b04_translate_cc hc hcs) (η / 3) (by positivity)
  filter_upwards [hcc] with s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hs ⊢
  have i1 : Integrable (fun z ↦ ‖h (z + s) - h' (z + s)‖) :=
    ((hh.sub hi').comp_add_right s).norm
  have i2 : Integrable (fun z ↦ ‖h' (z + s) - h' z‖) := ((hi'.comp_add_right s).sub hi').norm
  have i3 : Integrable (fun z ↦ ‖h' z - h z‖) := (hi'.sub hh).norm
  have e1 : ∫ z, ‖h (z + s) - h' (z + s)‖ = ∫ z, ‖h z - h' z‖ :=
    integral_add_right_eq_self (fun z ↦ ‖h z - h' z‖) s
  have e3 : ∫ z, ‖h' z - h z‖ = ∫ z, ‖h z - h' z‖ := by
    congr 1; ext z; rw [norm_sub_rev]
  calc ∫ z, ‖h (z + s) - h z‖
      ≤ ∫ z, (‖h (z + s) - h' (z + s)‖ + ‖h' (z + s) - h' z‖ + ‖h' z - h z‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ((i1.add i2).add i3)
          (ae_of_all _ fun z ↦ ?_)
        calc ‖h (z + s) - h z‖
            = ‖(h (z + s) - h' (z + s)) + (h' (z + s) - h' z) + (h' z - h z)‖ := by
              congr 1; ring
          _ ≤ _ := norm_add₃_le
    _ = (∫ z, ‖h (z + s) - h' (z + s)‖) + (∫ z, ‖h' (z + s) - h' z‖) + ∫ z, ‖h' z - h z‖ := by
        rw [integral_add (f := fun z ↦ ‖h (z + s) - h' (z + s)‖ + ‖h' (z + s) - h' z‖) (i1.add i2) i3,
          integral_add i1 i2]
    _ < η / 3 + η / 3 + η / 3 := by rw [e1, e3]; linarith
    _ = η := by ring

/-- The general averaging lemma: `∫ g(y/ε) h(y) dy → (∫_{[0,1]^d} g) ∫ h` for integrable `h`. -/
lemma b04_main {d : ℕ} {g : X d → ℝ} (hg : Continuous g)
    (hper : ∀ (x : X d) (i : Fin d), g (x + EuclideanSpace.single i 1) = g x)
    {h : X d → ℝ} (hh : Integrable h) :
    Tendsto (fun ε : ℝ ↦ ∫ y, g (ε⁻¹ • y) * h y) (𝓝[>] 0)
      (𝓝 ((∫ x in unitCube d, g x) * ∫ y, h y)) := by
  obtain ⟨M, hM⟩ := b04_bdd hg hper
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hMn : ∀ x, ‖g x‖ ≤ M := fun x ↦ by rw [Real.norm_eq_abs]; exact hM x
  set Q := unitCube d with hQ
  set G := ∫ x in Q, g x with hG
  have hQfin : volume Q < ∞ := by rw [hQ, b04_vol]; simp
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQfin.ne
  have hQreal : volume.real Q = 1 := by simp [measureReal_def, hQ, b04_vol]
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ Q, ‖t‖ ≤ R := (b04_compact d).isBounded.exists_norm_le
  have key : ∀ ε : ℝ, 0 < ε → (∫ y, g (ε⁻¹ • y) * h y) - G * ∫ y, h y =
      ∫ t in Q, ∫ z, g (ε⁻¹ • z + t) * (h (z + ε • t) - h z) := by
    intro ε hε
    have hA : ∀ t, ∫ z, g (ε⁻¹ • z + t) * h (z + ε • t) = ∫ y, g (ε⁻¹ • y) * h y := by
      intro t
      rw [← integral_add_right_eq_self (μ := (volume : Measure (X d)))
        (fun y ↦ g (ε⁻¹ • y) * h y) (ε • t)]
      congr 1; ext z
      rw [smul_add, inv_smul_smul₀ hε.ne']
    have hmeasF : AEStronglyMeasurable (Function.uncurry fun t z ↦ g (ε⁻¹ • z + t) * h z)
        ((volume.restrict Q).prod volume) := by
      apply AEStronglyMeasurable.mul
      · exact (hg.comp (by fun_prop)).aestronglyMeasurable
      · exact hh.aestronglyMeasurable.comp_snd
    have hintF : Integrable (Function.uncurry fun t z ↦ g (ε⁻¹ • z + t) * h z)
        ((volume.restrict Q).prod volume) := by
      refine Integrable.mono' ((hh.norm.const_mul M).comp_snd (volume.restrict Q)) hmeasF
        (ae_of_all _ fun p ↦ ?_)
      simp only [Function.uncurry, norm_mul]
      exact mul_le_mul_of_nonneg_right (hMn _) (norm_nonneg _)
    have hB : ∫ t in Q, ∫ z, g (ε⁻¹ • z + t) * h z = G * ∫ y, h y := by
      rw [integral_integral_swap hintF, ← integral_const_mul]
      congr 1; ext z
      rw [integral_mul_const, b04_shift hper]
    have hBint : IntegrableOn (fun t ↦ ∫ z, g (ε⁻¹ • z + t) * h z) Q := hintF.integral_prod_left
    have hsub : ∀ t, ∫ z, g (ε⁻¹ • z + t) * (h (z + ε • t) - h z) =
        (∫ z, g (ε⁻¹ • z + t) * h (z + ε • t)) - ∫ z, g (ε⁻¹ • z + t) * h z := by
      intro t
      simp_rw [mul_sub]
      apply integral_sub
      · exact (hh.comp_add_right (ε • t)).bdd_mul (hg.comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ hMn _)
      · exact hh.bdd_mul (hg.comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ hMn _)
    simp_rw [hsub, hA]
    rw [integral_sub (integrableOn_const hQfin.ne) hBint, hB, setIntegral_const, hQreal, one_smul]
  rw [Metric.tendsto_nhds]
  intro η hη
  set η' := η / (2 * (M + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (b04_translate hh) η' hη')
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε * (|R| + 1) < δ := by
    have h1 : ∀ᶠ ε in 𝓝 (0:ℝ), ε * (|R| + 1) < δ := by
      have hc : Tendsto (fun ε : ℝ ↦ ε * (|R| + 1)) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ ↦ ε * (|R| + 1)) := by fun_prop
        simpa using hcont.tendsto 0
      exact hc (Iio_mem_nhds hδ)
    exact (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds h1)
  filter_upwards [hev] with ε ⟨hε, hεδ⟩
  rw [Real.dist_eq, key ε hε]
  have hbound : ∀ t ∈ Q, ‖∫ z, g (ε⁻¹ • z + t) * (h (z + ε • t) - h z)‖ ≤ M * η' := by
    intro t ht
    have hs : dist (ε • t) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
      have : ‖t‖ ≤ |R| + 1 := by linarith [hR t ht, le_abs_self R]
      calc ε * ‖t‖ ≤ ε * (|R| + 1) := mul_le_mul_of_nonneg_left this hε.le
        _ < δ := hεδ
    have h2 := hδball hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
    calc ‖∫ z, g (ε⁻¹ • z + t) * (h (z + ε • t) - h z)‖
        ≤ ∫ z, M * ‖h (z + ε • t) - h z‖ := by
          refine norm_integral_le_of_norm_le
            (((hh.comp_add_right _).sub hh).norm.const_mul M) (ae_of_all _ fun z ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hMn _) (norm_nonneg _)
      _ = M * ∫ z, ‖h (z + ε • t) - h z‖ := integral_const_mul _ _
      _ ≤ M * η' := mul_le_mul_of_nonneg_left h2.le hM0
  have hfin := norm_setIntegral_le_of_norm_le_const hQfin hbound
  rw [hQreal, mul_one] at hfin
  rw [← Real.norm_eq_abs]
  calc _ ≤ M * η' := hfin
    _ < η := by
      have e : M * η' = η * (M / (2 * (M + 1))) := by rw [hη'def]; ring
      rw [e]
      apply mul_lt_of_lt_one_right hη
      rw [div_lt_one (by positivity)]
      linarith

/-- Averaging a continuous `ℤ^d`-periodic function against a dilated
    Schwartz window, for every real `p > 0`. -/
theorem periodic_schwartz_window_average (d : ℕ) (g : X d → ℝ) (hg : Continuous g)
    (hper : ∀ (x : X d) (i : Fin d), g (x + EuclideanSpace.single i 1) = g x)
    (φ : SchwartzMap (X d) ℂ) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ d * ∫ x, g x * ‖φ (ε • x)‖ ^ p)
      (𝓝[>] 0) (𝓝 ((∫ x in unitCube d, g x) * ∫ x, ‖φ x‖ ^ p)) := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hint : Integrable (fun x ↦ ‖φ x‖ ^ p) := by
    have := (φ.memLp (ENNReal.ofReal p)).integrable_norm_rpow hp' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp.le] using this
  refine (b04_main hg hper hint).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have := Measure.integral_comp_smul_of_nonneg volume (fun y ↦ g (ε⁻¹ • y) * ‖φ y‖ ^ p) ε
    (hR := hε.le)
  simp only [inv_smul_smul₀ hε.ne', finrank_euclideanSpace_fin, smul_eq_mul] at this
  rw [this, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]

/-- Euclidean Fourier integral on `ℝ^d`, convention `exp(-2πi x·ξ)`. -/
def fourierD {d : ℕ} (f : X d → ℂ) (ξ : X d) : ℂ :=
  ∫ x, f x * character (-(∑ i, x i * ξ i))

/-- The Fourier multiplier `T_m g = ℱ⁻¹(m ℱg)` as an explicit integral
    (used only on integrable inputs with integrable transforms). -/
def multiplierD {d : ℕ} (m : X d → ℂ) (g : X d → ℂ) (x : X d) : ℂ :=
  ∫ ξ, m ξ * fourierD g ξ * character (∑ i, x i * ξ i)

/-- The closed axis-parallel box `∏ [lo i, hi i]`. -/
def closedBox {d : ℕ} (lo hi : Fin d → ℝ) : Set (X d) :=
  {ξ | ∀ i, lo i ≤ ξ i ∧ ξ i ≤ hi i}

/-- The lattice point `k ∈ ℤ^d` in `ℝ^d`. -/
def latticeD {d : ℕ} (k : Fin d → ℤ) : X d := WithLp.toLp 2 (fun i ↦ (k i : ℝ))

/-- The trigonometric polynomial `∑_{k∈E} a_k e^{2πi k·x}` on `ℝ^d`. -/
def trigPolyD {d : ℕ} (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : X d) : ℂ :=
  ∑ k ∈ E, c k * character (∑ i, (k i : ℝ) * x i)

lemma b05_char_eq (u : ℝ) : character u = (Real.fourierChar u : ℂ) := by
  simp [character, Real.fourierChar_apply]

lemma b05_inner {d : ℕ} (x ξ : X d) : ∑ i, x i * ξ i = ⟪x, ξ⟫ := by
  simp [PiLp.inner_apply, mul_comm]

lemma b05_inner_lat {d : ℕ} (k : Fin d → ℤ) (y : X d) :
    ∑ i, (k i : ℝ) * y i = ⟪y, latticeD k⟫ := by
  rw [← b05_inner]; simp [latticeD, mul_comm]

lemma b05_int_mul_char {d : ℕ} {f : X d → ℂ} (hf : Integrable f) {a : X d → ℝ}
    (ha : Continuous a) : Integrable (fun y ↦ f y * character (a y)) :=
  hf.mul_bdd (continuous_character.comp ha).aestronglyMeasurable
    (ae_of_all _ fun y ↦ (norm_character (a y)).le)

lemma b05_fourier_term {d : ℕ} (φ ψ : SchwartzMap (X d) ℂ) (hφψ : 𝓕 (φ : X d → ℂ) = ψ)
    (k : Fin d → ℤ) {ε : ℝ} (hε : 0 < ε) (ξ : X d) :
    ∫ y, character ⟪y, latticeD k⟫ * φ (ε • y) * character (-⟪y, ξ⟫) =
      ((ε:ℂ) ^ d)⁻¹ * ψ (ε⁻¹ • (ξ - latticeD k)) := by
  have hpt : ∀ y : X d, character ⟪y, latticeD k⟫ * φ (ε • y) * character (-⟪y, ξ⟫) =
      (fun z ↦ φ z * character (-⟪z, ε⁻¹ • (ξ - latticeD k)⟫)) (ε • y) := by
    intro y
    simp only [inner_smul_left, inner_smul_right, inner_sub_right, RCLike.conj_to_real]
    have : ε⁻¹ * (ε * ⟪y, ξ⟫ - ε * ⟪y, latticeD k⟫) = ⟪y, ξ⟫ - ⟪y, latticeD k⟫ := by
      field_simp
    rw [this, show -(⟪y, ξ⟫ - ⟪y, latticeD k⟫) = ⟪y, latticeD k⟫ + -⟪y, ξ⟫ by ring,
      character_add]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt), Measure.integral_comp_smul_of_nonneg volume
    (fun z ↦ φ z * character (-⟪z, ε⁻¹ • (ξ - latticeD k)⟫)) ε (hR := hε.le),
    finrank_euclideanSpace_fin]
  rw [← hφψ, Real.fourier_eq]
  simp only [Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [b05_char_eq, Circle.smul_def, smul_eq_mul]
  ring

lemma b05_inv_term {d : ℕ} (φ ψ : SchwartzMap (X d) ℂ) (hφ : (φ : X d → ℂ) = 𝓕⁻ (ψ : X d → ℂ))
    (k : Fin d → ℤ) {ε : ℝ} (hε : 0 < ε) (x : X d) :
    ∫ ξ, ψ (ε⁻¹ • (ξ - latticeD k)) * character ⟪x, ξ⟫ =
      (ε:ℂ) ^ d * (character ⟪x, latticeD k⟫ * φ (ε • x)) := by
  have h1 := integral_sub_right_eq_self
    (μ := (volume : Measure (X d))) (fun ζ : X d ↦ ψ (ε⁻¹ • ζ) * character ⟪x, ζ + latticeD k⟫) (latticeD k)
  simp only [sub_add_cancel] at h1
  rw [h1]
  have h2 := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun η : X d ↦ ψ η * character ⟪x, ε • η + latticeD k⟫) hε.le
  simp only [smul_inv_smul₀ hε.ne'] at h2
  rw [h2, finrank_euclideanSpace_fin, hφ, Real.fourierInv_eq]
  rw [Complex.real_smul, Complex.ofReal_pow, ← integral_const_mul (character ⟪x, latticeD k⟫)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  simp only [inner_add_right, inner_smul_right,
    character_add, Circle.smul_def, smul_eq_mul, ← b05_char_eq]
  rw [real_inner_comm x η]
  ring

lemma b05_isClosed_box {d : ℕ} (lo hi : Fin d → ℝ) : IsClosed (closedBox lo hi : Set (X d)) := by
  have : (closedBox lo hi : Set (X d)) =
      ⋂ i, ({ξ : X d | lo i ≤ ξ i} ∩ {ξ : X d | ξ i ≤ hi i}) := by
    ext ξ; simp [closedBox]
  rw [this]
  refine isClosed_iInter fun i ↦
    (isClosed_le continuous_const ?_).inter (isClosed_le ?_ continuous_const) <;> fun_prop

lemma b05_locally_const {d : ℕ} (lo hi : Fin d → ℝ) (k : Fin d → ℤ)
    (hk : latticeD k ∉ frontier (closedBox lo hi)) :
    ∃ r > 0, ∀ ξ ∈ Metric.ball (latticeD k) r,
      (closedBox lo hi).indicator (fun _ ↦ (1:ℂ)) ξ =
        (closedBox lo hi).indicator (fun _ ↦ (1:ℂ)) (latticeD k) := by
  have hcl := b05_isClosed_box (d := d) lo hi
  by_cases hin : latticeD k ∈ closedBox lo hi
  · have hint : latticeD k ∈ interior (closedBox lo hi) := by
      by_contra h; exact hk ⟨subset_closure hin, h⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    exact ⟨r, hr, fun ξ hξ ↦ by
      rw [indicator_of_mem (interior_subset (hball hξ)), indicator_of_mem hin]⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl _ hin
    exact ⟨r, hr, fun ξ hξ ↦ by rw [indicator_of_notMem (hball hξ), indicator_of_notMem hin]⟩

/-- The windowed polynomial `y ↦ P(y) φ(ε y)` is a Schwartz function (helper for the transference). -/
lemma b05_windowed_schwartz {d : ℕ} (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (φ : SchwartzMap (X d) ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ F : SchwartzMap (X d) ℂ, ∀ y, F y = trigPolyD E c y * φ (ε • y) := by
  have hT : (trigPolyD E c : X d → ℂ).HasTemperateGrowth := by
    have hlin : ∀ k : Fin d → ℤ,
        (fun y : X d ↦ 2 * Real.pi * ⟪y, latticeD k⟫).HasTemperateGrowth := fun k ↦
      Function.HasTemperateGrowth.fun_mul (Function.HasTemperateGrowth.const _) (Function.hasTemperateGrowth_inner_left _)
    have hk : ∀ k ∈ E, (fun y : X d ↦ c k * character (∑ i, (k i : ℝ) * y i)).HasTemperateGrowth := by
      intro k _
      have h1 := Complex.hasTemperateGrowth_exp_mul_I.comp (hlin k)
      have h2 := Function.HasTemperateGrowth.fun_mul (Function.HasTemperateGrowth.const (E := X d) (c k)) h1
      convert h2 using 2 with y
      simp only [Function.comp_apply, character, b05_inner_lat]
    exact Function.HasTemperateGrowth.sum hk
  let e : X d ≃L[ℝ] X d := (LinearEquiv.smulOfNeZero ℝ (X d) ε hε).toContinuousLinearEquiv
  refine ⟨SchwartzMap.smulLeftCLM ℂ (trigPolyD E c)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ), fun y ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hT]
  simp [e, smul_eq_mul]

/-- For finitely many closed boxes whose boundaries contain no lattice
    point, the rectangle multipliers act on a windowed polynomial by multiplying
    each frequency by the indicator value. `φ` and `ε₀` may depend on `P` and the boxes. -/
theorem rectangle_transfer_on_windowed_polynomials (d N : ℕ)
    (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (lo hi : Fin N → Fin d → ℝ)
    (havoid : ∀ (j : Fin N) (k : Fin d → ℤ), latticeD k ∉ frontier (closedBox (lo j) (hi j))) :
    ∃ φ : SchwartzMap (X d) ℂ, φ ≠ 0 ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (j : Fin N) (x : X d),
        multiplierD ((closedBox (lo j) (hi j)).indicator (fun _ ↦ (1:ℂ)))
            (fun y ↦ trigPolyD E c y * φ (ε • y)) x =
          φ (ε • x) * ∑ k ∈ E, c k *
            (closedBox (lo j) (hi j)).indicator (fun _ ↦ (1:ℂ)) (latticeD k) *
            character (∑ i, (k i : ℝ) * x i) := by
  obtain ⟨u, hu_supp, hu_cs, hu_smooth, -, hu0⟩ :=
    exists_contDiff_tsupport_subset (E := X d) (s := Metric.ball 0 1) (x := 0) (n := ⊤)
      (Metric.ball_mem_nhds 0 one_pos)
  have h₂' : HasCompactSupport (Complex.ofRealCLM ∘ u) := hu_cs.comp_left rfl
  set ψ : SchwartzMap (X d) ℂ :=
    h₂'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_smooth) with hψdef
  have hψapp : ∀ η, ψ η = (u η : ℂ) := fun η ↦ rfl
  have hψsupp : ∀ η, ψ η ≠ 0 → ‖η‖ < 1 := by
    intro η h
    have hη : η ∈ Function.support u := by
      intro h'; apply h; rw [hψapp, h']; simp
    simpa using hu_supp (subset_tsupport _ hη)
  set φ : SchwartzMap (X d) ℂ := 𝓕⁻ ψ with hφdef
  have hφcoe : (φ : X d → ℂ) = 𝓕⁻ (ψ : X d → ℂ) := SchwartzMap.fourierInv_coe ψ
  have hFφ : 𝓕 (φ : X d → ℂ) = ψ := by
    rw [← SchwartzMap.fourier_coe, hφdef, FourierTransform.fourier_fourierInv_eq]
  have hφne : φ ≠ 0 := by
    intro h
    have h0 := congrFun hFφ 0
    rw [h, Real.fourier_eq] at h0
    simp [hψapp, hu0] at h0
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j : Fin N, ∀ k ∈ E, ∀ ξ ∈ Metric.ball (latticeD k) ε,
      (closedBox (lo j) (hi j)).indicator (fun _ ↦ (1:ℂ)) ξ =
        (closedBox (lo j) (hi j)).indicator (fun _ ↦ (1:ℂ)) (latticeD k) := by
    rw [eventually_all]; intro j
    rw [eventually_all_finset]; intro k _
    obtain ⟨r, hr, hloc⟩ := b05_locally_const (lo j) (hi j) k (havoid j k)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with ε hε ξ hξ
    exact hloc ξ (Metric.ball_subset_ball hε.le hξ)
  obtain ⟨ε₀, hε₀, hε₀P⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hev
  refine ⟨φ, hφne, ε₀, hε₀, fun ε hε hεε₀ j x ↦ ?_⟩
  have hP := hε₀P ⟨hε, hεε₀⟩
  set m := (closedBox (lo j) (hi j)).indicator (fun _ ↦ (1:ℂ)) with hm
  have hFD : ∀ ξ, fourierD (fun y ↦ trigPolyD E c y * φ (ε • y)) ξ =
      ∑ k ∈ E, c k * (((ε:ℂ) ^ d)⁻¹ * ψ (ε⁻¹ • (ξ - latticeD k))) := by
    intro ξ
    unfold fourierD trigPolyD
    have hpt : ∀ y : X d, (∑ k ∈ E, c k * character (∑ i, (k i : ℝ) * y i)) * φ (ε • y) *
        character (-(∑ i, y i * ξ i)) =
        ∑ k ∈ E, c k * (character ⟪y, latticeD k⟫ * φ (ε • y) * character (-⟪y, ξ⟫)) := by
      intro y
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [b05_inner_lat, b05_inner]; ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, b05_fourier_term φ ψ hFφ k hε ξ]
    · intro k _
      refine Integrable.const_mul ?_ _
      refine b05_int_mul_char ?_ (by fun_prop)
      have := b05_int_mul_char (f := fun y ↦ φ (ε • y)) (φ.integrable.comp_smul hε.ne')
        (a := fun y ↦ ⟪y, latticeD k⟫) (by fun_prop)
      simpa [mul_comm] using this
  have hloc : ∀ k ∈ E, ∀ ξ, m ξ * ψ (ε⁻¹ • (ξ - latticeD k)) =
      m (latticeD k) * ψ (ε⁻¹ • (ξ - latticeD k)) := by
    intro k hk ξ
    by_cases h0 : ψ (ε⁻¹ • (ξ - latticeD k)) = 0
    · simp [h0]
    · have h1 := hψsupp _ h0
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε] at h1
      have h2 : ‖ξ - latticeD k‖ < ε := by
        rwa [inv_mul_lt_iff₀ hε, mul_one] at h1
      rw [hm, hP j k hk ξ (by rwa [Metric.mem_ball, dist_eq_norm])]
  have hpt2 : ∀ ξ, m ξ * fourierD (fun y ↦ trigPolyD E c y * φ (ε • y)) ξ *
      character (∑ i, x i * ξ i) =
      ∑ k ∈ E, (c k * m (latticeD k) * ((ε:ℂ) ^ d)⁻¹) *
        (ψ (ε⁻¹ • (ξ - latticeD k)) * character ⟪x, ξ⟫) := by
    intro ξ
    rw [hFD, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [b05_inner]
    have := hloc k hk ξ
    linear_combination (c k * ((ε:ℂ) ^ d)⁻¹ * character ⟪x, ξ⟫) * this
  unfold multiplierD
  rw [integral_congr_ae (ae_of_all _ hpt2), integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, b05_inv_term φ ψ hφcoe k hε x, b05_inner_lat]
    have : (ε:ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hε.ne')
    field_simp
  · intro k _
    exact (b05_int_mul_char ((ψ.integrable.comp_smul (inv_ne_zero hε.ne')).comp_sub_right
      (latticeD k)) (by fun_prop)).const_mul _

/-! ## Fejér kernels and density -/

/-- The one-dimensional Fejér kernel `F_n(x) = (n+1)⁻¹ |∑_{j=0}^n e^{2πijx}|²` on `ℝ/ℤ`. -/
def fejer1 (n : ℕ) (x : UnitAddCircle) : ℝ :=
  ((n:ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (n+1), fourier (j:ℤ) x‖ ^ 2

/-- The product Fejér kernel `K_n(x) = F_n(x₁) F_n(x₂)` on `𝕋²`. -/
def fejerProduct (n : ℕ) (x : Torus) : ℝ := fejer1 n (x 0) * fejer1 n (x 1)

/-- The frequency box `[-n,n]² ∩ ℤ²`. -/
def freqBox (n : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n).image (fun q ↦ ![q.1, q.2])

/-- The triangular (Fejér) weight `(1 - |k₁|/(n+1)) (1 - |k₂|/(n+1))`. -/
def fejerWeight (n : ℕ) (k : Fin 2 → ℤ) : ℂ :=
  ((1 - |(k 0 : ℝ)| / ((n:ℝ) + 1)) * (1 - |(k 1 : ℝ)| / ((n:ℝ) + 1)) : ℝ)

lemma b07_card_fiber (n : ℕ) (a : ℤ) (ha : a ∈ Finset.Icc (-(n:ℤ)) n) :
    ((Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
      (fun p : ℕ × ℕ ↦ (p.1:ℤ) - p.2 = a)).card = n + 1 - a.natAbs := by
  rw [Finset.mem_Icc] at ha
  symm
  rw [← Finset.card_range (n + 1 - a.natAbs)]
  apply Finset.card_nbij' (fun l ↦ (l + a.toNat, l + (-a).toNat)) (fun p ↦ p.2 - (-a).toNat)
  · intro l hl
    simp only [Finset.coe_range, Set.mem_Iio, Finset.coe_filter, Finset.mem_product,
      Finset.mem_range, Set.mem_ofPred_eq] at hl ⊢
    omega
  · intro p hp
    simp only [Finset.coe_range, Set.mem_Iio, Finset.coe_filter, Finset.mem_product,
      Finset.mem_range, Set.mem_ofPred_eq] at hp ⊢
    omega
  · intro l hl
    simp
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp
    ext <;> simp <;> omega

lemma b07_double_sum (n : ℕ) (g : ℤ → ℂ) :
    ∑ j ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1), g ((j:ℤ) - l) =
      ∑ a ∈ Finset.Icc (-(n:ℤ)) n, ((n + 1 - a.natAbs : ℕ) : ℂ) * g a := by
  have e : (∑ j ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1), g ((j:ℤ) - l)) =
      ∑ p ∈ Finset.range (n+1) ×ˢ Finset.range (n+1), g ((p.1:ℤ) - p.2) :=
    by rw [Finset.sum_product]
  rw [e]
  have hmaps : ∀ p ∈ Finset.range (n+1) ×ˢ Finset.range (n+1),
      (fun p : ℕ × ℕ ↦ (p.1:ℤ) - p.2) p ∈ Finset.Icc (-(n:ℤ)) n := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2])]
  rw [Finset.sum_const, b07_card_fiber n a ha, nsmul_eq_mul]

lemma b07_fejer1_expand (n : ℕ) (t : UnitAddCircle) :
    ((fejer1 n t : ℝ) : ℂ) = ∑ a ∈ Finset.Icc (-(n:ℤ)) n,
      (((1 - |(a:ℝ)| / ((n:ℝ)+1)) : ℝ) : ℂ) * fourier a t := by
  set D := ∑ j ∈ Finset.range (n+1), fourier (j:ℤ) t with hDdef
  have h1 : ((‖D‖^2 : ℝ) : ℂ) = D * conj D := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : D * conj D = ∑ j ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
      fourier ((j:ℤ) - l) t := by
    simp only [hDdef, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
  unfold fejer1
  rw [← hDdef, Complex.ofReal_mul, h1, h2, b07_double_sum n (fun a ↦ fourier a t), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Icc] at ha
  have hle : a.natAbs ≤ n + 1 := by omega
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hreal : (((n + 1 - a.natAbs : ℕ) : ℝ)) = ((n:ℝ)+1) * (1 - |(a:ℝ)| / ((n:ℝ)+1)) := by
    rw [Nat.cast_sub hle, Nat.cast_natAbs, Int.cast_abs]
    field_simp
    push_cast; ring
  have hc : (((n + 1 - a.natAbs : ℕ) : ℂ)) =
      (((n:ℝ)+1 : ℝ) : ℂ) * (((1 - |(a:ℝ)| / ((n:ℝ)+1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← hreal]; push_cast; rfl
  rw [hc, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne',
    Complex.ofReal_one, one_mul]

lemma b07_vec_inj : Function.Injective (fun q : ℤ × ℤ ↦ (![q.1, q.2] : Fin 2 → ℤ)) := by
  intro q r h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact Prod.ext h0 h1

lemma b07_mFourier_apply (k : Fin 2 → ℤ) (x : Torus) :
    UnitAddTorus.mFourier k x = fourier (k 0) (x 0) * fourier (k 1) (x 1) := by
  have : UnitAddTorus.mFourier k x = ∏ i, fourier (k i) (x i) := rfl
  rw [this, Fin.prod_univ_two]

lemma b07_prod_expand (n : ℕ) (x : Torus) :
    (fejerProduct n x : ℂ) = torusPolynomial (freqBox n) (fejerWeight n) x := by
  unfold fejerProduct torusPolynomial freqBox
  rw [Finset.sum_image (fun q _ r _ h ↦ b07_vec_inj h), Finset.sum_product]
  push_cast
  rw [b07_fejer1_expand, b07_fejer1_expand, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [b07_mFourier_apply]
  simp only [fejerWeight, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

lemma b07_fejer1_cont (n : ℕ) : Continuous (fejer1 n) := by
  unfold fejer1
  have : ∀ j : ℕ, Continuous (fun x : UnitAddCircle ↦ fourier (j:ℤ) x) :=
    fun j ↦ (fourier (j:ℤ)).continuous
  fun_prop

lemma b07_fejer1_nonneg (n : ℕ) (t : UnitAddCircle) : 0 ≤ fejer1 n t := by
  unfold fejer1; positivity

lemma b07_fejerProduct_cont (n : ℕ) : Continuous (fejerProduct n) := by
  unfold fejerProduct
  exact ((b07_fejer1_cont n).comp (continuous_apply 0)).mul
    ((b07_fejer1_cont n).comp (continuous_apply 1))

lemma b07_fejerProduct_nonneg (n : ℕ) (x : Torus) : 0 ≤ fejerProduct n x :=
  mul_nonneg (b07_fejer1_nonneg n _) (b07_fejer1_nonneg n _)

lemma b07_integral_fourier (k : ℤ) :
    ∫ t, fourier k t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h (by norm_num : (0:ℝ) < 1))

lemma b07_integral_fejer1 (n : ℕ) :
    ∫ t, fejer1 n t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = 1 := by
  have h : ((∫ t, fejer1 n t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [b07_fejer1_expand]
    rw [integral_finsetSum _ (fun a _ ↦ ((fourier a).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _)]
    simp_rw [integral_const_mul, b07_integral_fourier]
    simp
  exact_mod_cast h

lemma b07_integral_prod (g0 g1 : UnitAddCircle → ℝ) :
    ∫ x, g0 (x 0) * g1 (x 1) ∂torusMeasure =
      (∫ t, g0 t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)) *
        ∫ t, g1 t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have : (fun x : Torus ↦ g0 (x 0) * g1 (x 1)) = fun x ↦ ∏ i, (![g0, g1] i) (x i) := by
    funext x; simp [Fin.prod_univ_two]
  rw [this, torusMeasure, integral_fintype_prod_eq_prod (fun i t ↦ ![g0, g1] i t),
    Fin.prod_univ_two]
  simp

lemma b07_integral_fejerProduct (n : ℕ) : ∫ x, fejerProduct n x ∂torusMeasure = 1 := by
  have := b07_integral_prod (fejer1 n) (fejer1 n)
  simp only [b07_integral_fejer1, mul_one] at this
  exact this

lemma b07_fourier_pow (j : ℕ) (t : UnitAddCircle) : fourier (j:ℤ) t = (fourier 1 t) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

lemma b07_fourier_norm (k : ℤ) (t : UnitAddCircle) : ‖fourier k t‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

lemma b07_fejer1_bound (n : ℕ) (t : UnitAddCircle) :
    fejer1 n t * ‖fourier 1 t - 1‖ ^ 2 ≤ 4 / ((n:ℝ) + 1) := by
  set z := fourier 1 t
  have hD : ∑ j ∈ Finset.range (n+1), fourier (j:ℤ) t = ∑ j ∈ Finset.range (n+1), z ^ j :=
    Finset.sum_congr rfl fun j _ ↦ b07_fourier_pow j t
  have hg : (∑ j ∈ Finset.range (n+1), z ^ j) * (z - 1) = z ^ (n+1) - 1 := geom_sum_mul z (n+1)
  have hz : ‖z ^ (n+1)‖ = 1 := by rw [norm_pow, b07_fourier_norm, one_pow]
  have hb : ‖∑ j ∈ Finset.range (n+1), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hg]
    calc ‖z ^ (n+1) - 1‖ ≤ ‖z ^ (n+1)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hz, norm_one]; norm_num
  unfold fejer1
  rw [hD]
  have hn : 0 < (n:ℝ) + 1 := by positivity
  set A := ‖∑ j ∈ Finset.range (n+1), z ^ j‖
  set B := ‖z - 1‖
  have hAB : 0 ≤ A * B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h4 : (A * B) ^ 2 ≤ 4 := by nlinarith
  calc ((n:ℝ) + 1)⁻¹ * A ^ 2 * B ^ 2 = (A * B) ^ 2 / ((n:ℝ) + 1) := by
        field_simp
    _ ≤ 4 / ((n:ℝ) + 1) := by gcongr

lemma b07_circle_sep (r : ℝ) (hr : 0 < r) :
    ∃ c > 0, ∀ t : UnitAddCircle, r ≤ dist t 0 → c ≤ ‖fourier 1 t - 1‖ := by
  set S := {t : UnitAddCircle | r ≤ dist t 0}
  have hS : IsCompact S :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
    have : t ∈ S := ht
    rw [h] at this; exact this.elim
  · have hcont : Continuous fun t : UnitAddCircle ↦ ‖fourier 1 t - 1‖ :=
      ((fourier 1).continuous.sub continuous_const).norm
    obtain ⟨t0, ht0, hmin⟩ := hS.exists_isMinOn h hcont.continuousOn
    refine ⟨‖fourier 1 t0 - 1‖, ?_, fun t ht ↦ isMinOn_iff.mp hmin t ht⟩
    apply norm_pos_iff.mpr
    intro h0
    have h1 : fourier 1 t0 = 1 := sub_eq_zero.mp h0
    rw [fourier_apply, one_zsmul] at h1
    have h2 : (AddCircle.toCircle t0 : ℂ) = (AddCircle.toCircle (0 : UnitAddCircle) : ℂ) := by
      rw [h1, AddCircle.toCircle_zero]; rfl
    have h3 : t0 = 0 := AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h2)
    have : r ≤ dist t0 0 := ht0
    rw [h3, dist_self] at this
    linarith

lemma b07_bdd {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : Y → ℝ} (hf : Continuous f) :
    ∃ C, ∀ x, ‖f x‖ ≤ C :=
  ⟨‖BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩‖,
    fun x ↦ (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).norm_coe_le_norm x⟩

lemma b07_tail (U : Set Torus) (hU : U ∈ 𝓝 (0 : Torus)) :
    Tendsto (fun n ↦ ∫ x in Uᶜ, fejerProduct n x ∂torusMeasure) atTop (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨c, hc, hsep⟩ := b07_circle_sep r hr
  set B := {t : UnitAddCircle | r ≤ dist t 0} with hBdef
  have hBm : MeasurableSet B :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hbound : ∀ n : ℕ, ∫ x in Uᶜ, fejerProduct n x ∂torusMeasure ≤
      2 * (4 / (((n:ℝ) + 1) * c ^ 2)) := by
    intro n
    have hKi : Integrable (fejerProduct n) torusMeasure :=
      (b07_fejerProduct_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hFm : Measurable (fejer1 n) := (b07_fejer1_cont n).measurable
    have hIm : Measurable (B.indicator (fejer1 n)) := hFm.indicator hBm
    obtain ⟨C, hC⟩ := b07_bdd (b07_fejer1_cont n)
    have hIC : ∀ t, ‖B.indicator (fejer1 n) t‖ ≤ C := fun t ↦
      (norm_indicator_le_norm_self _ _).trans (hC t)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    set G : Torus → ℝ := fun x ↦ B.indicator (fejer1 n) (x 0) * fejer1 n (x 1) +
      fejer1 n (x 0) * B.indicator (fejer1 n) (x 1) with hGdef
    have hm0 : Measurable (fun x : Torus ↦ x 0) := measurable_pi_apply 0
    have hm1 : Measurable (fun x : Torus ↦ x 1) := measurable_pi_apply 1
    have hG1m : Measurable (fun x : Torus ↦ B.indicator (fejer1 n) (x 0) * fejer1 n (x 1)) :=
      (hIm.comp hm0).mul (hFm.comp hm1)
    have hG2m : Measurable (fun x : Torus ↦ fejer1 n (x 0) * B.indicator (fejer1 n) (x 1)) :=
      (hFm.comp hm0).mul (hIm.comp hm1)
    have hG1 : Integrable (fun x : Torus ↦ B.indicator (fejer1 n) (x 0) * fejer1 n (x 1))
        torusMeasure := by
      refine Integrable.of_bound hG1m.aestronglyMeasurable (C * C) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]; exact mul_le_mul (hIC _) (hC _) (norm_nonneg _) hC0
    have hG2 : Integrable (fun x : Torus ↦ fejer1 n (x 0) * B.indicator (fejer1 n) (x 1))
        torusMeasure := by
      refine Integrable.of_bound hG2m.aestronglyMeasurable (C * C) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]; exact mul_le_mul (hC _) (hIC _) (norm_nonneg _) hC0
    have hn : 0 < (n:ℝ) + 1 := by positivity
    have h1D : ∫ t, B.indicator (fejer1 n) t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)
        ≤ 4 / (((n:ℝ) + 1) * c ^ 2) := by
      have hpt : ∀ t, B.indicator (fejer1 n) t ≤ 4 / (((n:ℝ) + 1) * c ^ 2) := by
        intro t
        by_cases ht : t ∈ B
        · rw [indicator_of_mem ht]
          have hct : c ≤ ‖fourier 1 t - 1‖ := hsep t ht
          have hc2 : c ^ 2 ≤ ‖fourier 1 t - 1‖ ^ 2 := by gcongr
          have := b07_fejer1_bound n t
          have hF0 := b07_fejer1_nonneg n t
          rw [le_div_iff₀ (by positivity)]
          calc fejer1 n t * (((n:ℝ) + 1) * c ^ 2) = (fejer1 n t * c ^ 2) * ((n:ℝ) + 1) := by ring
            _ ≤ (fejer1 n t * ‖fourier 1 t - 1‖ ^ 2) * ((n:ℝ) + 1) := by gcongr
            _ ≤ 4 / ((n:ℝ) + 1) * ((n:ℝ) + 1) := by gcongr
            _ = 4 := by field_simp
        · rw [indicator_of_notMem ht]; positivity
      calc ∫ t, B.indicator (fejer1 n) t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)
          ≤ ∫ t, 4 / (((n:ℝ) + 1) * c ^ 2) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
            integral_mono (Integrable.of_bound hIm.aestronglyMeasurable C (ae_of_all _ hIC))
              (integrable_const _) hpt
        _ = 4 / (((n:ℝ) + 1) * c ^ 2) := by simp
    have hball' : (Metric.ball (0:Torus) r)ᶜ ⊇ Uᶜ := compl_subset_compl.mpr hball
    calc ∫ x in Uᶜ, fejerProduct n x ∂torusMeasure
        ≤ ∫ x in (Metric.ball (0:Torus) r)ᶜ, fejerProduct n x ∂torusMeasure :=
          setIntegral_mono_set hKi.integrableOn
            (ae_of_all _ fun x ↦ b07_fejerProduct_nonneg n x)
            (ae_of_all _ fun x hx ↦ hball' hx)
      _ = ∫ x, (Metric.ball (0:Torus) r)ᶜ.indicator (fejerProduct n) x ∂torusMeasure :=
          (integral_indicator Metric.isOpen_ball.measurableSet.compl).symm
      _ ≤ ∫ x, G x ∂torusMeasure := by
          refine integral_mono (hKi.indicator Metric.isOpen_ball.measurableSet.compl)
            (hG1.add hG2) fun x ↦ ?_
          have hG0 : 0 ≤ G x := by
            simp only [hGdef]
            have := b07_fejer1_nonneg n (x 0)
            have := b07_fejer1_nonneg n (x 1)
            have : 0 ≤ B.indicator (fejer1 n) (x 0) :=
              indicator_nonneg (fun t _ ↦ b07_fejer1_nonneg n t) _
            have : 0 ≤ B.indicator (fejer1 n) (x 1) :=
              indicator_nonneg (fun t _ ↦ b07_fejer1_nonneg n t) _
            positivity
          by_cases hx : x ∈ Metric.ball (0:Torus) r
          · rw [indicator_of_notMem (by simpa using hx)]; exact hG0
          · rw [indicator_of_mem (by simpa using hx)]
            have hx' : r ≤ dist x 0 := by simpa using hx
            have : ∃ i, r ≤ dist (x i) 0 := by
              by_contra hne
              push Not at hne
              have : dist x 0 < r := (dist_pi_lt_iff hr).2 fun i ↦ by simpa using hne i
              linarith
            obtain ⟨i, hi⟩ := this
            have hi' : x i ∈ B := hi
            have h0 := b07_fejer1_nonneg n (x 0)
            have h1 := b07_fejer1_nonneg n (x 1)
            fin_cases i
            · have : x 0 ∈ B := hi'
              simp only [hGdef, fejerProduct, indicator_of_mem this]
              have : 0 ≤ B.indicator (fejer1 n) (x 1) :=
                indicator_nonneg (fun t _ ↦ b07_fejer1_nonneg n t) _
              nlinarith
            · have : x 1 ∈ B := hi'
              simp only [hGdef, fejerProduct, indicator_of_mem this]
              have : 0 ≤ B.indicator (fejer1 n) (x 0) :=
                indicator_nonneg (fun t _ ↦ b07_fejer1_nonneg n t) _
              nlinarith
      _ = 2 * ∫ t, B.indicator (fejer1 n) t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
          rw [integral_add hG1 hG2]
          rw [b07_integral_prod (B.indicator (fejer1 n)) (fejer1 n),
            b07_integral_prod (fejer1 n) (B.indicator (fejer1 n)), b07_integral_fejer1]
          ring
      _ ≤ 2 * (4 / (((n:ℝ) + 1) * c ^ 2)) := by gcongr
  refine squeeze_zero (fun n ↦ integral_nonneg fun x ↦ b07_fejerProduct_nonneg n x) hbound ?_
  have : Tendsto (fun n : ℕ ↦ ((n:ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ ((n:ℝ) + 1) * c ^ 2) atTop atTop :=
    this.atTop_mul_const (by positivity)
  have h3 := (h2.inv_tendsto_atTop).const_mul 4
  have h4 := h3.const_mul 2
  simp only [mul_zero] at h4
  refine h4.congr fun n ↦ ?_
  simp [div_eq_mul_inv]

/-- Convolution on the probability torus. -/
def torusConv (K f : Torus → ℂ) (x : Torus) : ℂ :=
  ∫ y, K y * f (x - y) ∂torusMeasure

lemma b08_mp_sub_left (x : Torus) :
    MeasurePreserving (fun y ↦ x - y) torusMeasure torusMeasure := by
  unfold torusMeasure
  exact measurePreserving_pi _ _ (fun i ↦ Measure.measurePreserving_sub_left _ (x i))

lemma b08_mp_sub_right (y : Torus) :
    MeasurePreserving (fun x ↦ x - y) torusMeasure torusMeasure := by
  unfold torusMeasure
  exact measurePreserving_pi _ _ (fun i ↦ measurePreserving_sub_right _ (y i))

lemma b08_emb_sub_left (x : Torus) : MeasurableEmbedding (fun y : Torus ↦ x - y) :=
  measurableEmbedding_subLeft x

lemma b08_integrable_of_memLp (p : ℝ) (hp : 1 ≤ p) (f : Torus → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) torusMeasure) : Integrable f torusMeasure :=
  memLp_one_iff_integrable.1 (hf.mono_exponent (ENNReal.one_le_ofReal.2 hp))

lemma b08_integrable_comp (h : Torus → ℂ) (hh : Integrable h torusMeasure) (x : Torus) :
    Integrable (fun y ↦ h (x - y)) torusMeasure :=
  ((b08_mp_sub_left x).integrable_comp_emb (b08_emb_sub_left x)).2 hh

lemma b08_integrable_mul (c : Torus → ℂ) (hc : Continuous c) (hc1 : ∀ y, ‖c y‖ ≤ 1)
    (h : Torus → ℂ) (hh : Integrable h torusMeasure) (x : Torus) :
    Integrable (fun y ↦ c y * h (x - y)) torusMeasure := by
  have hi := b08_integrable_comp h hh x
  refine hi.mono (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc1 y)

lemma b08_fourier_sub (k : ℤ) (a b : UnitAddCircle) :
    fourier k (a - b) = fourier k a * conj (fourier k b) := by
  rw [fourier_apply, fourier_apply, ← fourier_neg', zsmul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, Circle.coe_mul]

lemma b08_mFourier_sub (k : Fin 2 → ℤ) (x z : Torus) :
    UnitAddTorus.mFourier k (x - z) =
      UnitAddTorus.mFourier k x * conj (UnitAddTorus.mFourier k z) := by
  rw [b07_mFourier_apply, b07_mFourier_apply, b07_mFourier_apply]
  simp only [Pi.sub_apply, b08_fourier_sub, map_mul]
  ring

lemma b08_mFourier_norm (k : Fin 2 → ℤ) (y : Torus) : ‖UnitAddTorus.mFourier k y‖ ≤ 1 := by
  rw [b07_mFourier_apply, norm_mul, b07_fourier_norm, b07_fourier_norm, one_mul]

lemma b08_conv_exp (k : Fin 2 → ℤ) (h : Torus → ℂ) (x : Torus) :
    ∫ y, UnitAddTorus.mFourier k y * h (x - y) ∂torusMeasure =
      UnitAddTorus.mFourier k x * torusFourierCoeff h k := by
  have e := (b08_mp_sub_left x).integral_comp (b08_emb_sub_left x)
    (fun z ↦ UnitAddTorus.mFourier k (x - z) * h z)
  simp only [sub_sub_cancel] at e
  rw [e]
  unfold torusFourierCoeff
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [b08_mFourier_sub]
  ring

lemma b08_conv_poly (n : ℕ) (h : Torus → ℂ) (hh : Integrable h torusMeasure) (x : Torus) :
    torusConv (fun y ↦ (fejerProduct n y : ℂ)) h x =
      torusPolynomial (freqBox n) (fun k ↦ fejerWeight n k * torusFourierCoeff h k) x := by
  unfold torusConv
  simp_rw [b07_prod_expand]
  unfold torusPolynomial
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, b08_conv_exp k h x]
    ring
  · intro k _
    simp_rw [mul_assoc]
    exact (b08_integrable_mul _ (UnitAddTorus.mFourier k).continuous (b08_mFourier_norm k)
      h hh x).const_mul _

lemma b08_poly_cont (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) :
    Continuous (torusPolynomial S a) := by
  unfold torusPolynomial; fun_prop

lemma b08_conv_cont (n : ℕ) (h : Torus → ℂ) (hh : Integrable h torusMeasure) :
    Continuous (torusConv (fun y ↦ (fejerProduct n y : ℂ)) h) := by
  have : torusConv (fun y ↦ (fejerProduct n y : ℂ)) h =
      torusPolynomial (freqBox n) (fun k ↦ fejerWeight n k * torusFourierCoeff h k) :=
    funext (b08_conv_poly n h hh)
  rw [this]; exact b08_poly_cont _ _

lemma b08_fejerProduct_le (n : ℕ) : ∃ C, ∀ y, ‖(fejerProduct n y : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := b07_bdd (b07_fejerProduct_cont n)
  exact ⟨C, fun y ↦ by rw [Complex.norm_real]; exact hC y⟩

lemma b08_integrable_K (n : ℕ) (h : Torus → ℂ) (hh : Integrable h torusMeasure) (x : Torus) :
    Integrable (fun y ↦ (fejerProduct n y : ℂ) * h (x - y)) torusMeasure := by
  obtain ⟨C, hC⟩ := b08_fejerProduct_le n
  have hi := b08_integrable_comp h hh x
  have hKc : Continuous fun y ↦ (fejerProduct n y : ℂ) :=
    Complex.continuous_ofReal.comp (b07_fejerProduct_cont n)
  refine (hi.const_mul C).mono (hKc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_mul]
  have : ‖C‖ = C := Real.norm_of_nonneg ((norm_nonneg _).trans (hC y))
  rw [Complex.norm_real, Complex.norm_real, this]
  exact mul_le_mul_of_nonneg_right (by simpa using hC y) (norm_nonneg _)

lemma b08_conv_sub (n : ℕ) (f g : Torus → ℂ) (hf : Integrable f torusMeasure)
    (hg : Integrable g torusMeasure) (x : Torus) :
    torusConv (fun y ↦ (fejerProduct n y : ℂ)) (fun z ↦ f z - g z) x =
      torusConv (fun y ↦ (fejerProduct n y : ℂ)) f x -
        torusConv (fun y ↦ (fejerProduct n y : ℂ)) g x := by
  unfold torusConv
  simp_rw [mul_sub]
  exact integral_sub (b08_integrable_K n f hf x) (b08_integrable_K n g hg x)

lemma b08_contr_lintegral (p : ℝ) (hp : 1 ≤ p) (n : ℕ) (h : Torus → ℂ)
    (hh : MemLp h (ENNReal.ofReal p) torusMeasure) :
    ∫⁻ x, ‖torusConv (fun y ↦ (fejerProduct n y : ℂ)) h x‖ₑ ^ p ∂torusMeasure ≤
      ∫⁻ x, ‖h x‖ₑ ^ p ∂torusMeasure := by
  have hp0 : 0 < p := by linarith
  set h' := hh.aestronglyMeasurable.mk h
  have hh'm : StronglyMeasurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : h =ᵐ[torusMeasure] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hconv : ∀ x, torusConv (fun y ↦ (fejerProduct n y : ℂ)) h x =
      torusConv (fun y ↦ (fejerProduct n y : ℂ)) h' x := by
    intro x; unfold torusConv; apply integral_congr_ae
    have := (b08_mp_sub_left x).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [this] with y hy
    simp only [Function.comp] at hy
    rw [hy]
  have hl : ∫⁻ x, ‖h x‖ₑ ^ p ∂torusMeasure = ∫⁻ x, ‖h' x‖ₑ ^ p ∂torusMeasure :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
  simp_rw [hconv]
  rw [hl]
  set Kr : Torus → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (fejerProduct n y)
  have hKm : Measurable Kr := ENNReal.measurable_ofReal.comp (b07_fejerProduct_cont n).measurable
  have hKi : Integrable (fejerProduct n) torusMeasure :=
    (b07_fejerProduct_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK1 : ∫⁻ y, Kr y ∂torusMeasure = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKi
      (ae_of_all _ fun y ↦ b07_fejerProduct_nonneg n y), b07_integral_fejerProduct,
      ENNReal.ofReal_one]
  set ν := torusMeasure.withDensity Kr
  have hν : IsProbabilityMeasure ν :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hK1]⟩
  have hsubm : Measurable fun q : Torus × Torus ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
  have hpt : ∀ x, ‖torusConv (fun y ↦ (fejerProduct n y : ℂ)) h' x‖ₑ ^ p ≤
      ∫⁻ y, Kr y * ‖h' (x - y)‖ₑ ^ p ∂torusMeasure := by
    intro x
    have hGm : Measurable fun y ↦ ‖h' (x - y)‖ₑ :=
      (hh'm.measurable.comp (measurable_const.sub measurable_id)).enorm
    have hGpm : Measurable fun y ↦ ‖h' (x - y)‖ₑ ^ p := hGm.pow_const p
    have s1 : ‖torusConv (fun y ↦ (fejerProduct n y : ℂ)) h' x‖ₑ ≤
        ∫⁻ y, Kr y * ‖h' (x - y)‖ₑ ∂torusMeasure := by
      unfold torusConv
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun y ↦ ?_
      rw [enorm_mul, ← ofReal_norm (fejerProduct n y : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (b07_fejerProduct_nonneg n y)]
    have s2 : ∫⁻ y, Kr y * ‖h' (x - y)‖ₑ ∂torusMeasure = ∫⁻ y, ‖h' (x - y)‖ₑ ∂ν :=
      (lintegral_withDensity_eq_lintegral_mul _ hKm hGm).symm
    have s4 : ∫⁻ y, Kr y * ‖h' (x - y)‖ₑ ^ p ∂torusMeasure = ∫⁻ y, ‖h' (x - y)‖ₑ ^ p ∂ν :=
      (lintegral_withDensity_eq_lintegral_mul _ hKm hGpm).symm
    have s3 : (∫⁻ y, ‖h' (x - y)‖ₑ ∂ν) ^ p ≤ ∫⁻ y, ‖h' (x - y)‖ₑ ^ p ∂ν := by
      have hm : AEStronglyMeasurable (fun y ↦ h' (x - y)) ν :=
        (hh'm.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      have := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hp ν hm
      unfold eLpNorm' at this
      simp only [ENNReal.rpow_one, div_one] at this
      have := ENNReal.rpow_le_rpow this hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
    rw [s4]
    calc ‖torusConv (fun y ↦ (fejerProduct n y : ℂ)) h' x‖ₑ ^ p
        ≤ (∫⁻ y, Kr y * ‖h' (x - y)‖ₑ ∂torusMeasure) ^ p := ENNReal.rpow_le_rpow s1 hp0.le
      _ = (∫⁻ y, ‖h' (x - y)‖ₑ ∂ν) ^ p := by rw [s2]
      _ ≤ _ := s3
  calc ∫⁻ x, ‖torusConv (fun y ↦ (fejerProduct n y : ℂ)) h' x‖ₑ ^ p ∂torusMeasure
      ≤ ∫⁻ x, ∫⁻ y, Kr y * ‖h' (x - y)‖ₑ ^ p ∂torusMeasure ∂torusMeasure := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, Kr y * ‖h' (x - y)‖ₑ ^ p ∂torusMeasure ∂torusMeasure := by
        apply lintegral_lintegral_swap
        exact ((hKm.comp measurable_snd).mul
          ((hh'm.measurable.comp hsubm).enorm.pow_const p)).aemeasurable
    _ = ∫⁻ y, Kr y * ∫⁻ x, ‖h' x‖ₑ ^ p ∂torusMeasure ∂torusMeasure := by
        refine lintegral_congr fun y ↦ ?_
        have hmc : Measurable fun x ↦ ‖h' (x - y)‖ₑ ^ p :=
          (hh'm.measurable.comp (measurable_id.sub measurable_const)).enorm.pow_const p
        rw [lintegral_const_mul _ hmc]
        congr 1
        exact (b08_mp_sub_right y).lintegral_comp (hh'm.measurable.enorm.pow_const p)
    _ = ∫⁻ x, ‖h' x‖ₑ ^ p ∂torusMeasure := by
        rw [lintegral_mul_const _ hKm, hK1, one_mul]

lemma b08_eLpNorm_le (p : ℝ) (hp : 1 ≤ p) {F G : Torus → ℂ}
    (hF : AEStronglyMeasurable F torusMeasure) (hG : AEStronglyMeasurable G torusMeasure)
    (h : ∫⁻ x, ‖F x‖ₑ ^ p ∂torusMeasure ≤ ∫⁻ x, ‖G x‖ₑ ^ p ∂torusMeasure) :
    eLpNorm F (ENNReal.ofReal p) torusMeasure ≤ eLpNorm G (ENNReal.ofReal p) torusMeasure := by
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [eLpNorm_eq_eLpNorm' h0 ENNReal.ofReal_ne_top hF,
    eLpNorm_eq_eLpNorm' h0 ENNReal.ofReal_ne_top hG, ENNReal.toReal_ofReal (by linarith)]
  unfold eLpNorm'
  exact ENNReal.rpow_le_rpow h (by have : 0 < p := by linarith
                                   positivity)

lemma b08_bddC {f : Torus → ℂ} (hf : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C :=
  ⟨‖BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩‖,
    fun x ↦ (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).norm_coe_le_norm x⟩

lemma b08_unif (g : Torus → ℂ) (hg : Continuous g) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ x, ‖torusConv (fun y ↦ (fejerProduct n y : ℂ)) g x - g x‖ ≤ η := by
  obtain ⟨M, hM⟩ := b08_bddC hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) (η / 2) (by positivity)
  set W := Metric.ball (0 : Torus) δ
  have hWm : MeasurableSet Wᶜ := Metric.isOpen_ball.measurableSet.compl
  have htail := b07_tail W (Metric.ball_mem_nhds _ hδ)
  have hev := (tendsto_order.1 htail).2 (η / (2 * (2 * M + 1))) (by positivity)
  filter_upwards [hev] with n hn x
  have hgi : Integrable g torusMeasure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKi : Integrable (fejerProduct n) torusMeasure :=
    (b07_fejerProduct_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKCi : Integrable (fun y ↦ (fejerProduct n y : ℂ)) torusMeasure := hKi.ofReal
  have hgx : ∫ y, (fejerProduct n y : ℂ) * g x ∂torusMeasure = g x := by
    rw [integral_mul_const, integral_complex_ofReal, b07_integral_fejerProduct]
    simp
  have heq : torusConv (fun y ↦ (fejerProduct n y : ℂ)) g x - g x =
      ∫ y, (fejerProduct n y : ℂ) * (g (x - y) - g x) ∂torusMeasure := by
    unfold torusConv
    calc (∫ y, (fejerProduct n y : ℂ) * g (x - y) ∂torusMeasure) - g x
        = (∫ y, (fejerProduct n y : ℂ) * g (x - y) ∂torusMeasure) -
            ∫ y, (fejerProduct n y : ℂ) * g x ∂torusMeasure := by rw [hgx]
      _ = ∫ y, ((fejerProduct n y : ℂ) * g (x - y) - (fejerProduct n y : ℂ) * g x) ∂torusMeasure :=
          (integral_sub (b08_integrable_K n g hgi x) (hKCi.mul_const _)).symm
      _ = _ := by simp_rw [mul_sub]
  rw [heq]
  set R : Torus → ℝ := fun y ↦ fejerProduct n y * (η / 2) + 2 * M * Wᶜ.indicator (fejerProduct n) y
  have hRi : Integrable R torusMeasure :=
    (hKi.mul_const _).add ((hKi.indicator hWm).const_mul _)
  have hb : ∀ y, ‖(fejerProduct n y : ℂ) * (g (x - y) - g x)‖ ≤ R y := by
    intro y
    have hK0 := b07_fejerProduct_nonneg n y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK0]
    have hind0 : 0 ≤ Wᶜ.indicator (fejerProduct n) y :=
      indicator_nonneg (fun z _ ↦ b07_fejerProduct_nonneg n z) _
    by_cases hy : y ∈ W
    · have hd : dist (x - y) x < δ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_zero_right]
        exact hy
      have := hδg hd
      rw [dist_eq_norm] at this
      have : fejerProduct n y * ‖g (x - y) - g x‖ ≤ fejerProduct n y * (η / 2) :=
        mul_le_mul_of_nonneg_left this.le hK0
      simp only [R]; nlinarith
    · have h2 : ‖g (x - y) - g x‖ ≤ 2 * M := by
        calc ‖g (x - y) - g x‖ ≤ ‖g (x - y)‖ + ‖g x‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      simp only [R, indicator_of_mem (show y ∈ Wᶜ from hy)]
      have : fejerProduct n y * ‖g (x - y) - g x‖ ≤ fejerProduct n y * (2 * M) :=
        mul_le_mul_of_nonneg_left h2 hK0
      have : 0 ≤ fejerProduct n y * (η / 2) := by positivity
      nlinarith
  calc ‖∫ y, (fejerProduct n y : ℂ) * (g (x - y) - g x) ∂torusMeasure‖
      ≤ ∫ y, R y ∂torusMeasure := norm_integral_le_of_norm_le hRi (ae_of_all _ hb)
    _ = η / 2 + 2 * M * ∫ y in Wᶜ, fejerProduct n y ∂torusMeasure := by
        simp only [R]
        rw [integral_add (hKi.mul_const _) ((hKi.indicator hWm).const_mul _), integral_mul_const,
          integral_const_mul, integral_indicator hWm, b07_integral_fejerProduct, one_mul]
    _ ≤ η / 2 + 2 * M * (η / (2 * (2 * M + 1))) := by gcongr
    _ ≤ η := by
        have : 2 * M * (η / (2 * (2 * M + 1))) ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

lemma b08_tendsto (p : ℝ) (hp : 1 ≤ p) (f : Torus → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) torusMeasure) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ torusConv (fun y ↦ (fejerProduct n y : ℂ)) f x - f x)
      (ENNReal.ofReal p) torusMeasure) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ ↦ le_top
  set e := ε / 3
  have he0 : e ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  have het : e ≠ ⊤ := ENNReal.div_ne_top hεt (by norm_num)
  obtain ⟨g, hfg, hgm⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top he0
  have hgc : Continuous g := g.continuous
  have hgi : Integrable g torusMeasure :=
    hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi : Integrable f torusMeasure := b08_integrable_of_memLp p hp f hf
  have hdm : MemLp (fun x ↦ f x - g x) (ENNReal.ofReal p) torusMeasure := hf.sub hgm
  have hdi : Integrable (fun x ↦ f x - g x) torusMeasure := hfi.sub hgi
  have h1P : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  filter_upwards [b08_unif g hgc e.toReal (ENNReal.toReal_pos he0 het)] with n hn
  set T := fun h : Torus → ℂ ↦ torusConv (fun y ↦ (fejerProduct n y : ℂ)) h
  have hsplit : (fun x ↦ T f x - f x) =
      (fun x ↦ T (fun z ↦ f z - g z) x) + (fun x ↦ T g x - g x) + (fun x ↦ g x - f x) := by
    funext x
    simp only [Pi.add_apply, T]
    rw [b08_conv_sub n f g hfi hgi x]
    ring
  have hA : AEStronglyMeasurable (fun x ↦ T (fun z ↦ f z - g z) x) torusMeasure :=
    (b08_conv_cont n _ hdi).aestronglyMeasurable
  have hfg' : eLpNorm (fun x ↦ f x - g x) (ENNReal.ofReal p) torusMeasure ≤ e := hfg
  have eA : eLpNorm (fun x ↦ T (fun z ↦ f z - g z) x) (ENNReal.ofReal p) torusMeasure ≤ e :=
    (b08_eLpNorm_le p hp hA hdm.aestronglyMeasurable (b08_contr_lintegral p hp n _ hdm)).trans hfg'
  have eB : eLpNorm (fun x ↦ T g x - g x) (ENNReal.ofReal p) torusMeasure ≤ e := by
    refine (eLpNorm_le_of_ae_bound ((b08_conv_cont n _ hgi).sub hgc).aestronglyMeasurable
      (ae_of_all _ hn)).trans (le_of_eq ?_)
    rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_toReal het]
  have eC : eLpNorm (fun x ↦ g x - f x) (ENNReal.ofReal p) torusMeasure ≤ e := by
    have : (fun x ↦ g x - f x) = -(fun x ↦ f x - g x) := by funext x; simp
    rw [this, eLpNorm_neg]; exact hfg'
  change eLpNorm (fun x ↦ T f x - f x) (ENNReal.ofReal p) torusMeasure ≤ ε
  rw [hsplit]
  calc _ ≤ eLpNorm ((fun x ↦ T (fun z ↦ f z - g z) x) + (fun x ↦ T g x - g x))
          (ENNReal.ofReal p) torusMeasure +
        eLpNorm (fun x ↦ g x - f x) (ENNReal.ofReal p) torusMeasure := eLpNorm_add_le h1P
    _ ≤ (e + e) + e := by
        gcongr
        exact (eLpNorm_add_le h1P).trans (add_le_add eA eB)
    _ = ε := ENNReal.add_thirds ε

/-- For `1 ≤ p < ∞` and `f ∈ L^p(𝕋²)`: `K_n * f` is the trigonometric
    polynomial with coefficients `fejerWeight n k * f̂(k)` on `[-n,n]²`
    (pointwise, at every `x`), and `K_n * f → f` in `L^p`. -/
theorem torus_polynomial_density_proof (p : ℝ) (hp : 1 ≤ p)
    (f : Torus → ℂ) (hf : MemLp f (ENNReal.ofReal p) torusMeasure) :
    (∀ n x, torusConv (fun y ↦ (fejerProduct n y : ℂ)) f x =
      torusPolynomial (freqBox n) (fun k ↦ fejerWeight n k * torusFourierCoeff f k) x) ∧
    Tendsto (fun n ↦ eLpNorm (fun x ↦ torusConv (fun y ↦ (fejerProduct n y : ℂ)) f x - f x)
      (ENNReal.ofReal p) torusMeasure) atTop (𝓝 0) :=
  ⟨fun n x ↦ b08_conv_poly n f (b08_integrable_of_memLp p hp f hf) x, b08_tendsto p hp f hf⟩

/-- `torus_polynomial_density_proof`, in the form of hypothesis `hdense` of
    `parabolic_maximal_conditional`. -/
theorem polynomial_density_holds : ∀ p : ℝ, 1 < p → PolynomialDensity p := by
  intro p hp f hf ε hε
  obtain ⟨hpoly, hlim⟩ := torus_polynomial_density_proof p hp.le f hf
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε')).exists
  refine ⟨freqBox n, fun k ↦ fejerWeight n k * torusFourierCoeff f k, ?_⟩
  have heq : (fun x ↦ f x - torusPolynomial (freqBox n)
      (fun k ↦ fejerWeight n k * torusFourierCoeff f k) x) =
      -(fun x ↦ torusConv (fun y ↦ (fejerProduct n y : ℂ)) f x - f x) := by
    funext x; simp only [Pi.neg_apply, hpoly n x, neg_sub]
  rw [heq, eLpNorm_neg]
  exact hn

/-! ## Transference -/

/-- The projection `ℝ² → 𝕋²`. -/
def b06_proj (y : Plane) : Torus := fun i ↦ ((y i : ℝ) : UnitAddCircle)

lemma b06_proj_cont : Continuous b06_proj := by
  unfold b06_proj
  exact continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp ((PiLp.continuous_apply 2 _ i))

lemma b06_haar_eq : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

lemma b06_cube_integral (G : Torus → ℝ) (hG : Continuous G) :
    ∫ x in unitCube 2, G (b06_proj x) = ∫ x, G x ∂torusMeasure := by
  have hmp : MeasurePreserving (fun (y : Fin 2 → ℝ) (i : Fin 2) ↦ ((y i : ℝ) : UnitAddCircle))
      (Measure.pi fun _ ↦ (volume : Measure ℝ).restrict (Ioc 0 (0 + 1))) torusMeasure := by
    unfold torusMeasure
    rw [b06_haar_eq]
    exact measurePreserving_pi _ _ (fun _ ↦ UnitAddCircle.measurePreserving_mk 0)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable,
    ← Measure.restrict_pi_pi, zero_add,
    setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc, ← volume_pi]
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  rw [← he.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  have hset : unitCube 2 = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Icc (fun _ ↦ (0:ℝ)) (fun _ ↦ 1)) := by
    ext x; simp [unitCube, Pi.le_def]; tauto
  rw [hset]; rfl

lemma b06_mFourier_proj (k : Fin 2 → ℤ) (y : Plane) :
    UnitAddTorus.mFourier k (b06_proj y) = character (∑ i, (k i : ℝ) * y i) := by
  rw [b07_mFourier_apply]
  simp only [b06_proj, fourier_coe_apply, character, Fin.sum_univ_two, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma b06_poly_proj (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) (y : Plane) :
    torusPolynomial S a (b06_proj y) = trigPolyD S a y := by
  simp only [torusPolynomial, trigPolyD, b06_mFourier_proj]

lemma b06_box_eq (t : ℝ) :
    parabolicRectangle t = closedBox (d := 2) ![-t, -t ^ 2] ![t, t ^ 2] := by
  ext ξ; simp [parabolicRectangle, closedBox, Fin.forall_fin_two, abs_le]

lemma b06_partial_eq (t : ℝ) (F : Plane → ℂ) (x : Plane) :
    parabolicPartial t F x =
      multiplierD ((closedBox (d := 2) ![-t, -t ^ 2] ![t, t ^ 2]).indicator (fun _ ↦ (1:ℂ))) F x := by
  unfold parabolicPartial multiplierD
  rw [b06_box_eq, ← integral_indicator (b05_isClosed_box _ _).measurableSet]
  congr 1; funext ξ
  by_cases h : ξ ∈ closedBox (d := 2) ![-t, -t ^ 2] ![t, t ^ 2]
  · simp [indicator_of_mem h, fourierD, fourier2, Fin.sum_univ_two]
  · simp [indicator_of_notMem h]

lemma b06_avoid (t : ℝ) (ht : 0 < t ∧ ∀ k : ℤ, t ≠ k ∧ t ^ 2 ≠ k) (k : Fin 2 → ℤ) :
    latticeD k ∉ frontier (closedBox (d := 2) ![-t, -t ^ 2] ![t, t ^ 2]) := by
  intro hk
  rw [frontier, (b05_isClosed_box _ _).closure_eq] at hk
  obtain ⟨hin, hnot⟩ := hk
  apply hnot
  set lo : Fin 2 → ℝ := ![-t, -t ^ 2]
  set hi : Fin 2 → ℝ := ![t, t ^ 2]
  set U : Set (X 2) := ⋂ i, ({ξ : X 2 | lo i < ξ i} ∩ {ξ : X 2 | ξ i < hi i}) with hU
  have hUo : IsOpen U := isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  have hUs : U ⊆ closedBox lo hi := by
    intro ξ hξ i
    simp only [hU, mem_iInter, mem_inter_iff, Set.mem_ofPred_eq] at hξ
    exact ⟨(hξ i).1.le, (hξ i).2.le⟩
  refine interior_maximal hUs hUo ?_
  simp only [hU, mem_iInter, mem_inter_iff, Set.mem_ofPred_eq]
  intro i
  have h1 := hin i
  have hne1 : ∀ m : ℤ, (m : ℝ) ≠ t := fun m h ↦ (ht.2 m).1 h.symm
  have hne2 : ∀ m : ℤ, (m : ℝ) ≠ t ^ 2 := fun m h ↦ (ht.2 m).2 h.symm
  fin_cases i
  · simp only [lo, hi, latticeD] at h1 ⊢
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h1 ⊢
    refine ⟨lt_of_le_of_ne h1.1 fun h ↦ hne1 (-k 0) (by push_cast; linarith),
      lt_of_le_of_ne h1.2 fun h ↦ hne1 (k 0) h⟩
  · simp only [lo, hi, latticeD] at h1 ⊢
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 ⊢
    refine ⟨lt_of_le_of_ne h1.1 fun h ↦ hne2 (-k 1) (by push_cast; linarith),
      lt_of_le_of_ne h1.2 fun h ↦ hne2 (k 1) h⟩

lemma b06_mem_image (t : ℝ) (k : Fin 2 → ℤ) :
    k ∈ (Finset.Icc (-⌊t⌋) ⌊t⌋ ×ˢ Finset.Icc (-⌊t ^ 2⌋) ⌊t ^ 2⌋).image
        (fun q : ℤ × ℤ ↦ (![q.1, q.2] : Fin 2 → ℤ)) ↔
      latticeD k ∈ closedBox (d := 2) ![-t, -t ^ 2] ![t, t ^ 2] := by
  have hk : (![k 0, k 1] : Fin 2 → ℤ) = k := by
    funext i; fin_cases i <;> rfl
  have e : ∀ (m : ℤ) (r : ℝ), (-⌊r⌋ ≤ m ∧ m ≤ ⌊r⌋) ↔ (-r ≤ m ∧ (m:ℝ) ≤ r) := by
    intro m r
    rw [neg_le, Int.le_floor, Int.le_floor]; push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [closedBox, latticeD, Fin.forall_fin_two, Set.mem_ofPred_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    obtain ⟨⟨q1, q2⟩, hq, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨(e q1 t).1 hq.1, (e q2 (t ^ 2)).1 hq.2⟩
  · rintro ⟨h0, h1⟩
    refine Finset.mem_image.mpr ⟨(k 0, k 1), ?_, hk⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨(e (k 0) t).2 h0, (e (k 1) (t ^ 2)).2 h1⟩

lemma b06_rect_poly (t : ℝ) (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) (x : Torus) :
    torusRectanglePartial t (torusPolynomial S a) x =
      ∑ k ∈ S, a k * (closedBox (d := 2) ![-t, -t ^ 2] ![t, t ^ 2]).indicator (fun _ ↦ (1:ℂ))
        (latticeD k) * UnitAddTorus.mFourier k x := by
  unfold torusRectanglePartial
  simp_rw [d10_coeff_poly]
  set F : (Fin 2 → ℤ) → ℂ := fun k ↦ (if k ∈ S then a k else 0) * UnitAddTorus.mFourier k x
  change ∑ k₁ ∈ _, ∑ k₂ ∈ _, F ![k₁, k₂] = _
  rw [← Finset.sum_product' (f := fun k₁ k₂ ↦ F ![k₁, k₂])]
  rw [← Finset.sum_image (f := F) (fun q _ r _ h ↦ d10_vec_inj h)]
  set I := (Finset.Icc (-⌊t⌋) ⌊t⌋ ×ˢ Finset.Icc (-⌊t ^ 2⌋) ⌊t ^ 2⌋).image
        (fun q : ℤ × ℤ ↦ (![q.1, q.2] : Fin 2 → ℤ))
  have h1 : ∑ k ∈ I, F k = ∑ k ∈ I ∩ S, a k * UnitAddTorus.mFourier k x := by
    rw [← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F]; split_ifs <;> simp
  have h2 : ∑ k ∈ S, a k * (closedBox (d := 2) ![-t, -t ^ 2] ![t, t ^ 2]).indicator
      (fun _ ↦ (1:ℂ)) (latticeD k) * UnitAddTorus.mFourier k x =
      ∑ k ∈ S ∩ I, a k * UnitAddTorus.mFourier k x := by
    rw [← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ I
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), indicator_of_mem ((b06_mem_image t k).1 hk)]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), indicator_of_notMem (fun h ↦ hk ((b06_mem_image t k).2 h))]; ring
  rw [h1, h2, Finset.inter_comm]

lemma b06_lp_to_int {α : Type*} [MeasurableSpace α] {μ : Measure α} (p C : ℝ) (hp : 0 < p)
    (hC : 0 ≤ C) (u v : α → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hui : Integrable (fun x ↦ u x ^ p) μ) (hvi : Integrable (fun x ↦ v x ^ p) μ)
    (h : (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (v x) ^ p ∂μ) ^ (1 / p)) :
    ∫ x, u x ^ p ∂μ ≤ C ^ p * ∫ x, v x ^ p ∂μ := by
  have e : ∀ w : α → ℝ, (∀ x, 0 ≤ w x) → Integrable (fun x ↦ w x ^ p) μ →
      ∫⁻ x, ENNReal.ofReal (w x) ^ p ∂μ = ENNReal.ofReal (∫ x, w x ^ p ∂μ) := by
    intro w hw hwi
    rw [ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ fun x ↦ Real.rpow_nonneg (hw x) p)]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hw x) hp.le
  rw [e u hu hui, e v hv hvi] at h
  have h2 := ENNReal.rpow_le_rpow h hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne',
    ENNReal.rpow_inv_rpow hp.ne', ENNReal.ofReal_rpow_of_nonneg hC hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC p)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hC p)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (hv x) p))).1 h2

lemma b06_int_norm_rpow (φ : SchwartzMap Plane ℂ) (p : ℝ) (hp : 0 < p) :
    Integrable (fun x : Plane ↦ ‖φ x‖ ^ p) := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have := (φ.memLp (ENNReal.ofReal p)).integrable_norm_rpow hp' ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le] using this

lemma b06_phi_pos (φ : SchwartzMap Plane ℂ) (hφ : φ ≠ 0) (p : ℝ) (hp : 0 < p) :
    0 < ∫ x, ‖φ x‖ ^ p := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (b06_int_norm_rpow φ p hp)]
  have hopen : IsOpen (Function.support fun x ↦ ‖φ x‖ ^ p) :=
    (φ.continuous.norm.rpow_const fun _ ↦ Or.inr hp.le).isOpen_support
  obtain ⟨x0, hx0⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h; push Not at h; exact hφ (SchwartzMap.ext h)
  exact hopen.measure_pos volume
    ⟨x0, (Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) p).ne'⟩

/-- The finite maximal function `max_i |S_{t_i} f|` on the torus. -/
def b06_M {n : ℕ} (t : Fin n → ℝ) (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (f : Torus → ℂ) (x : Torus) : ℝ :=
  Finset.univ.sup' hn (fun i ↦ ‖torusRectanglePartial (t i) f x‖)

lemma b06_rect_cont (t : ℝ) (f : Torus → ℂ) : Continuous (torusRectanglePartial t f) := by
  unfold torusRectanglePartial; fun_prop

lemma b06_M_cont {n : ℕ} (t : Fin n → ℝ) (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (f : Torus → ℂ) : Continuous (b06_M t hn f) :=
  Continuous.finset_sup'_apply hn fun _ _ ↦ (b06_rect_cont _ _).norm

lemma b06_M_nonneg {n : ℕ} (t : Fin n → ℝ) (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (f : Torus → ℂ) (x : Torus) : 0 ≤ b06_M t hn f x := by
  obtain ⟨_, hi⟩ := hn
  exact (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖torusRectanglePartial (t i) f x‖) hi)

lemma b06_iSup_ofReal {n : ℕ} (hn : (Finset.univ : Finset (Fin n)).Nonempty) (v : Fin n → ℝ) :
    ⨆ i, ENNReal.ofReal (v i) = ENNReal.ofReal (Finset.univ.sup' hn v) := by
  apply le_antisymm
  · exact iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (Finset.le_sup' v (Finset.mem_univ i))
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hn v
    rw [hi]; exact le_iSup (fun i ↦ ENNReal.ofReal (v i)) i

lemma b06_eLp_cont {E : Type*} [NormedAddCommGroup E] (g : Torus → E) (hg : Continuous g)
    (p : ℝ) (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) torusMeasure =
      ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂torusMeasure) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  have hi : Integrable (fun x ↦ ‖g x‖ ^ p) torusMeasure :=
    (hg.norm.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

lemma b06_proj_periodic (W : Torus → ℝ) (x : X 2) (i : Fin 2) :
    W (b06_proj (x + EuclideanSpace.single i 1)) = W (b06_proj x) := by
  congr 1; funext j
  simp only [b06_proj, PiLp.add_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

lemma b06_int_window (W : Torus → ℝ) (hW : Continuous W) (φ : SchwartzMap Plane ℂ) (p : ℝ)
    (hp : 0 < p) {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (fun x : Plane ↦ W (b06_proj x) * ‖φ (ε • x)‖ ^ p) := by
  obtain ⟨B, hB⟩ := b07_bdd hW
  exact ((b06_int_norm_rpow φ p hp).comp_smul hε).bdd_mul
    (hW.comp b06_proj_cont).aestronglyMeasurable (ae_of_all _ fun x ↦ hB _)

lemma b06_poly_int (p : ℝ) (hp : 1 < p) {n : ℕ} (t : Fin n → ℝ)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (C : ℝ) (hC : 0 < C)
    (ht : ∀ i, 0 < t i ∧ ∀ k : ℤ, t i ≠ k ∧ (t i)^2 ≠ k)
    (hS : ∀ f : SchwartzMap Plane ℂ,
      nonnegativeLpNorm volume p (fun x ↦ ⨆ i, ENNReal.ofReal ‖parabolicPartial (t i) f x‖) ≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume)
    (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) :
    ∫ x, (b06_M t hn (torusPolynomial S a) x) ^ p ∂torusMeasure ≤
      C ^ p * ∫ x, ‖torusPolynomial S a x‖ ^ p ∂torusMeasure := by
  have hp0 : 0 < p := by linarith
  set P := torusPolynomial S a with hPdef
  set lo : Fin n → Fin 2 → ℝ := fun j ↦ ![-t j, -(t j) ^ 2]
  set hi : Fin n → Fin 2 → ℝ := fun j ↦ ![t j, (t j) ^ 2]
  obtain ⟨φ, hφ, ε₀, hε₀, hB⟩ := rectangle_transfer_on_windowed_polynomials 2 n S a lo hi
    (fun j k ↦ b06_avoid (t j) (ht j) k)
  set G : Torus → ℝ := fun x ↦ b06_M t hn P x ^ p with hGdef
  set H : Torus → ℝ := fun x ↦ ‖P x‖ ^ p with hHdef
  have hPc : Continuous P := by rw [hPdef]; unfold torusPolynomial; fun_prop
  have hGc : Continuous G := (b06_M_cont t hn P).rpow_const fun _ ↦ Or.inr hp0.le
  have hHc : Continuous H := hPc.norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hlimG := periodic_schwartz_window_average 2 (G ∘ b06_proj) (hGc.comp b06_proj_cont)
    (b06_proj_periodic G) φ p hp0
  have hlimH := periodic_schwartz_window_average 2 (H ∘ b06_proj) (hHc.comp b06_proj_cont)
    (b06_proj_periodic H) φ p hp0
  have hev : ∀ ε, 0 < ε → ε < ε₀ → ∫ x, (G ∘ b06_proj) x * ‖φ (ε • x)‖ ^ p ≤
      C ^ p * ∫ x, (H ∘ b06_proj) x * ‖φ (ε • x)‖ ^ p := by
    intro ε hε hεε₀
    obtain ⟨F, hF⟩ := b05_windowed_schwartz S a φ hε.ne'
    have hFfun : (F : Plane → ℂ) = fun y ↦ trigPolyD S a y * φ (ε • y) := funext hF
    have hpp : ∀ j x, parabolicPartial (t j) F x =
        φ (ε • x) * torusRectanglePartial (t j) P (b06_proj x) := by
      intro j x
      rw [b06_partial_eq, hFfun, hB ε hε hεε₀ j x, hPdef, b06_rect_poly]
      simp only [b06_mFourier_proj, lo, hi]
    have hlhs : (fun x ↦ ⨆ j, ENNReal.ofReal ‖parabolicPartial (t j) F x‖) =
        fun x ↦ ENNReal.ofReal (b06_M t hn P (b06_proj x) * ‖φ (ε • x)‖) := by
      funext x
      simp_rw [hpp, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.mul_iSup]
      rw [b06_iSup_ofReal hn, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
      rfl
    have h := hS F
    rw [hlhs] at h
    unfold nonnegativeLpNorm at h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      F.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h
    simp_rw [← ofReal_norm] at h
    have hFn : ∀ x, ‖F x‖ = ‖P (b06_proj x)‖ * ‖φ (ε • x)‖ := by
      intro x; rw [hF, norm_mul, hPdef, b06_poly_proj]
    simp_rw [hFn] at h
    have hMn := b06_M_nonneg t hn P
    have e1 : ∀ x, (b06_M t hn P (b06_proj x) * ‖φ (ε • x)‖) ^ p =
        (G ∘ b06_proj) x * ‖φ (ε • x)‖ ^ p := fun x ↦
      Real.mul_rpow (hMn _) (norm_nonneg _)
    have e2 : ∀ x, (‖P (b06_proj x)‖ * ‖φ (ε • x)‖) ^ p =
        (H ∘ b06_proj) x * ‖φ (ε • x)‖ ^ p := fun x ↦
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    have := b06_lp_to_int p C hp0 hC.le (fun x ↦ b06_M t hn P (b06_proj x) * ‖φ (ε • x)‖)
      (fun x ↦ ‖P (b06_proj x)‖ * ‖φ (ε • x)‖)
      (fun x ↦ mul_nonneg (hMn _) (norm_nonneg _)) (fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by simp_rw [e1]; exact b06_int_window G hGc φ p hp0 hε.ne')
      (by simp_rw [e2]; exact b06_int_window H hHc φ p hp0 hε.ne') h
    simp_rw [e1, e2] at this
    exact this
  have hle := le_of_tendsto_of_tendsto hlimG (hlimH.const_mul (C ^ p)) (by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hev ε hε.1 hε.2) (by have := hε.1; positivity))
  rw [← mul_assoc] at hle
  have h2 := le_of_mul_le_mul_right hle (b06_phi_pos φ hφ p hp0)
  simp only [Function.comp_apply] at h2
  rw [b06_cube_integral G hGc, b06_cube_integral H hHc] at h2
  exact h2

lemma b06_poly_eLp (p : ℝ) (hp : 1 < p) {n : ℕ} (t : Fin n → ℝ)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (C : ℝ) (hC : 0 < C)
    (ht : ∀ i, 0 < t i ∧ ∀ k : ℤ, t i ≠ k ∧ (t i)^2 ≠ k)
    (hS : ∀ f : SchwartzMap Plane ℂ,
      nonnegativeLpNorm volume p (fun x ↦ ⨆ i, ENNReal.ofReal ‖parabolicPartial (t i) f x‖) ≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume)
    (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → ℂ) :
    eLpNorm (b06_M t hn (torusPolynomial S a)) (ENNReal.ofReal p) torusMeasure ≤
      ENNReal.ofReal C * eLpNorm (torusPolynomial S a) (ENNReal.ofReal p) torusMeasure := by
  have hp0 : 0 < p := by linarith
  have hPc : Continuous (torusPolynomial S a) := by unfold torusPolynomial; fun_prop
  have hpoly := b06_poly_int p hp t hn C hC ht hS S a
  rw [b06_eLp_cont _ (b06_M_cont t hn _) p hp0, b06_eLp_cont _ hPc p hp0]
  simp_rw [Real.norm_of_nonneg (b06_M_nonneg t hn _ _)]
  have hB : 0 ≤ ∫ x, ‖torusPolynomial S a x‖ ^ p ∂torusMeasure :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p
  calc ENNReal.ofReal (∫ x, b06_M t hn (torusPolynomial S a) x ^ p ∂torusMeasure) ^ (1 / p)
      ≤ ENNReal.ofReal (C ^ p * ∫ x, ‖torusPolynomial S a x‖ ^ p ∂torusMeasure) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hpoly) (by positivity)
    _ = _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _), ENNReal.mul_rpow_of_nonneg _ _
          (by positivity), ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC.le _)
          (by positivity), ← Real.rpow_mul hC.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

lemma b06_coeff_sub (f g : Torus → ℂ) (hf : Integrable f torusMeasure)
    (hg : Integrable g torusMeasure) (k : Fin 2 → ℤ) :
    torusFourierCoeff f k - torusFourierCoeff g k = torusFourierCoeff (fun x ↦ f x - g x) k := by
  unfold torusFourierCoeff
  rw [← integral_sub (torus_character_mul_integrable f hf k) (torus_character_mul_integrable g hg k)]
  congr 1; funext x; ring

lemma b06_rect_sub (t : ℝ) (f g : Torus → ℂ) (hf : Integrable f torusMeasure)
    (hg : Integrable g torusMeasure) (x : Torus) :
    torusRectanglePartial t f x - torusRectanglePartial t g x =
      torusRectanglePartial t (fun y ↦ f y - g y) x := by
  unfold torusRectanglePartial
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [← sub_mul, b06_coeff_sub f g hf hg]

lemma b06_coeff_le (p : ℝ) (hp : 1 ≤ p) (h : Torus → ℂ)
    (hh : MemLp h (ENNReal.ofReal p) torusMeasure) (k : Fin 2 → ℤ) :
    ‖torusFourierCoeff h k‖ ≤ (eLpNorm h (ENNReal.ofReal p) torusMeasure).toReal := by
  have hi : Integrable h torusMeasure := b08_integrable_of_memLp p hp h hh
  unfold torusFourierCoeff
  calc ‖∫ x, h x * conj (UnitAddTorus.mFourier k x) ∂torusMeasure‖
      ≤ ∫ x, ‖h x * conj (UnitAddTorus.mFourier k x)‖ ∂torusMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖h x‖ ∂torusMeasure := by
        refine integral_mono (torus_character_mul_integrable h hi k).norm hi.norm fun x ↦ ?_
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg _) (b08_mFourier_norm k x)
    _ = (eLpNorm h 1 torusMeasure).toReal := by
        rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    _ ≤ _ := ENNReal.toReal_mono hh.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.2 hp))

/-- Number of frequencies of `S_t`. -/
def b06_K (t : ℝ) : ℝ :=
  ((Finset.Icc (-⌊t⌋) ⌊t⌋).card * (Finset.Icc (-⌊t ^ 2⌋) ⌊t ^ 2⌋).card : ℝ)

lemma b06_K_nonneg (t : ℝ) : 0 ≤ b06_K t := by unfold b06_K; positivity

lemma b06_rect_le (p : ℝ) (hp : 1 ≤ p) (t : ℝ) (h : Torus → ℂ)
    (hh : MemLp h (ENNReal.ofReal p) torusMeasure) (x : Torus) :
    ‖torusRectanglePartial t h x‖ ≤
      b06_K t * (eLpNorm h (ENNReal.ofReal p) torusMeasure).toReal := by
  set δ := (eLpNorm h (ENNReal.ofReal p) torusMeasure).toReal
  unfold torusRectanglePartial b06_K
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k₁ ∈ Finset.Icc (-⌊t⌋) ⌊t⌋, ‖∑ k₂ ∈ Finset.Icc (-⌊t ^ 2⌋) ⌊t ^ 2⌋,
        torusFourierCoeff h ![k₁, k₂] * UnitAddTorus.mFourier ![k₁, k₂] x‖
      ≤ ∑ k₁ ∈ Finset.Icc (-⌊t⌋) ⌊t⌋, ∑ k₂ ∈ Finset.Icc (-⌊t ^ 2⌋) ⌊t ^ 2⌋, δ := by
        refine Finset.sum_le_sum fun k₁ _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k₂ _ ↦ ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (b08_mFourier_norm _ x)).trans
          (b06_coeff_le p hp h hh _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

lemma b06_eLp_const (p : ℝ) (hp : 0 < p) (c : ℝ) (hc : 0 ≤ c) :
    eLpNorm (fun _ : Torus ↦ c) (ENNReal.ofReal p) torusMeasure = ENNReal.ofReal c := by
  rw [eLpNorm_const c (by simpa using hp) (IsProbabilityMeasure.ne_zero torusMeasure)]
  simp [Real.enorm_eq_ofReal hc]

lemma b06_main_bound (p : ℝ) (hp : 1 < p) {n : ℕ} (t : Fin n → ℝ)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) (C : ℝ) (hC : 0 < C)
    (ht : ∀ i, 0 < t i ∧ ∀ k : ℤ, t i ≠ k ∧ (t i)^2 ≠ k)
    (hS : ∀ f : SchwartzMap Plane ℂ,
      nonnegativeLpNorm volume p (fun x ↦ ⨆ i, ENNReal.ofReal ‖parabolicPartial (t i) f x‖) ≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume)
    (f : Torus → ℂ) (hf : MemLp f (ENNReal.ofReal p) torusMeasure) :
    eLpNorm (b06_M t hn f) (ENNReal.ofReal p) torusMeasure ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) torusMeasure := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  set Kt := ∑ i, b06_K (t i) with hKt
  have hKt0 : 0 ≤ Kt := Finset.sum_nonneg fun i _ ↦ b06_K_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη' : (0:ℝ) < η := hη
  set δ : ℝ := η / (C + Kt + 1) with hδdef
  have hδ : 0 < δ := div_pos hη' (by linarith)
  have hδη : (C + Kt) * δ ≤ η := by
    rw [hδdef, ← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨S, a, hSa⟩ := polynomial_density_holds p hp f hf δ hδ
  set P := torusPolynomial S a with hPdef
  have hPc : Continuous P := by rw [hPdef]; unfold torusPolynomial; fun_prop
  have hPm : MemLp P (ENNReal.ofReal p) torusMeasure := by
    obtain ⟨B, hB⟩ := b08_bddC hPc
    exact (memLp_top_of_bound hPc.aestronglyMeasurable B (ae_of_all _ hB)).mono_exponent le_top
  set e := eLpNorm (fun x ↦ f x - P x) (ENNReal.ofReal p) torusMeasure with he
  have hdiff : MemLp (fun x ↦ f x - P x) (ENNReal.ofReal p) torusMeasure := hf.sub hPm
  have hfi := b08_integrable_of_memLp p hp.le f hf
  have hPi := b08_integrable_of_memLp p hp.le P hPm
  have hpt : ∀ x, ‖b06_M t hn f x‖ ≤ b06_M t hn P x + Kt * e.toReal := by
    intro x
    rw [Real.norm_of_nonneg (b06_M_nonneg t hn f x)]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h1 : ‖torusRectanglePartial (t i) P x‖ ≤ b06_M t hn P x :=
      Finset.le_sup' (fun i ↦ ‖torusRectanglePartial (t i) P x‖) (Finset.mem_univ i)
    have h2 := norm_sub_norm_le (torusRectanglePartial (t i) f x) (torusRectanglePartial (t i) P x)
    rw [b06_rect_sub (t i) f P hfi hPi x] at h2
    have h3 := b06_rect_le p hp.le (t i) _ hdiff x
    have h4 : b06_K (t i) ≤ Kt :=
      Finset.single_le_sum (fun j _ ↦ b06_K_nonneg (t j)) (Finset.mem_univ i)
    have h5 : b06_K (t i) * e.toReal ≤ Kt * e.toReal :=
      mul_le_mul_of_nonneg_right h4 ENNReal.toReal_nonneg
    linarith
  have hPle : eLpNorm P (ENNReal.ofReal p) torusMeasure ≤
      eLpNorm f (ENNReal.ofReal p) torusMeasure + e := by
    have : P = f - fun x ↦ f x - P x := by funext x; simp
    rw [this]; exact eLpNorm_sub_le hp1
  have he_lt : e < ENNReal.ofReal δ := hSa
  have he_ne : e ≠ ⊤ := ne_top_of_lt he_lt
  have he_re : e.toReal < δ := ENNReal.toReal_lt_of_lt_ofReal he_lt
  calc eLpNorm (b06_M t hn f) (ENNReal.ofReal p) torusMeasure
      ≤ eLpNorm (fun x ↦ b06_M t hn P x + Kt * e.toReal) (ENNReal.ofReal p) torusMeasure :=
        eLpNorm_mono_real (b06_M_cont t hn f).aestronglyMeasurable hpt
    _ ≤ eLpNorm (b06_M t hn P) (ENNReal.ofReal p) torusMeasure +
          eLpNorm (fun _ : Torus ↦ Kt * e.toReal) (ENNReal.ofReal p) torusMeasure :=
        eLpNorm_add_le (f := b06_M t hn P) (g := fun _ : Torus ↦ Kt * e.toReal) hp1
    _ ≤ ENNReal.ofReal C * (eLpNorm f (ENNReal.ofReal p) torusMeasure + e) +
          ENNReal.ofReal (Kt * e.toReal) := by
        rw [b06_eLp_const p hp0 _ (mul_nonneg hKt0 ENNReal.toReal_nonneg)]
        gcongr
        exact (b06_poly_eLp p hp t hn C hC ht hS S a).trans (by gcongr)
    _ = ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) torusMeasure +
          ENNReal.ofReal (C * e.toReal + Kt * e.toReal) := by
        rw [mul_add, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal he_ne]
    _ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) torusMeasure + η := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [ENNReal.toReal_nonneg (a := e)]

/-- Finite rectangular maxima transfer from `ℝ²` to the probability torus
    with the SAME constant (`A = 1`), for every `1 < p < ∞`, every finite family
    of parabolic radii `t_i > 0` with `t_i, t_i² ∉ ℤ` (so the rectangle
    boundaries avoid the lattice), and every `L^p(𝕋²)` input. -/
theorem rectangular_maximal_transference_proof (p : ℝ) (hp : 1 < p) :
    RectangularMaximalTransference p 1 := by
  intro n t C hC ht hS f hf
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · unfold nonnegativeLpNorm
    simp [ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)]
  · have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    have heq : nonnegativeLpNorm torusMeasure p
        (fun x ↦ ⨆ i, ENNReal.ofReal ‖torusRectanglePartial (t i) f x‖) =
        eLpNorm (b06_M t hn f) (ENNReal.ofReal p) torusMeasure := by
      unfold nonnegativeLpNorm
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
        (b06_M_cont t hn f).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      show (⨆ i, ENNReal.ofReal ‖torusRectanglePartial (t i) f x‖) ^ p = _
      rw [b06_iSup_ofReal hn, Real.enorm_eq_ofReal (b06_M_nonneg t hn f x)]
      rfl
    rw [heq, one_mul]
    exact b06_main_bound p hp t hn C hC ht hS f hf

/-- `rectangular_maximal_transference_proof`, in the form of hypothesis `htrans` of
    `parabolic_maximal_conditional`. -/
theorem rectangular_transference_holds :
    ∀ p : ℝ, 1 < p → ∃ A > 0, RectangularMaximalTransference p A :=
  fun p hp ↦ ⟨1, one_pos, rectangular_maximal_transference_proof p hp⟩

/-- Fourier coefficient of a period-`L` function:
    `â(n) = L⁻¹ ∫_0^L a(x) e^{-2πinx/L} dx`. -/
def periodicCoeff (L : ℝ) (a : ℝ → ℂ) (n : ℤ) : ℂ :=
  (L⁻¹ : ℂ) * ∫ x in (0:ℝ)..L, a x * character (-((n:ℝ) * x / L))

/-- Symmetric partial sum `∑_{|n| ≤ N} â(n) e^{2πinx/L}`. -/
def periodicPartialSum (L : ℝ) (a : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N:ℤ)) N, periodicCoeff L a n * character ((n:ℝ) * x / L)

/-- `‖a‖_{C^k} = max_{j ≤ k} sup_x |a^{(j)}(x)|`, valued in `ℝ≥0∞`. -/
def ckNorm (k : ℕ) (a : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (j : ℕ) (_ : j ≤ k) (x : ℝ), ‖iteratedDeriv j a x‖ₑ

/-! ### Basic facts -/

lemma b09_char_eq (L : ℝ) (n : ℤ) (x : ℝ) :
    character ((n:ℝ) * x / L) = _root_.fourier n (x : AddCircle L) := by
  rw [fourier_coe_apply, character]; congr 1; push_cast; ring

/-- The continuous function on `AddCircle L` induced by a continuous periodic function. -/
def b09_lift (L : ℝ) (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x) (hc : Continuous a) :
    C(AddCircle L, ℂ) :=
  ⟨Function.Periodic.lift (f := a) (c := L) hper, hc.quotient_liftOn' _⟩

lemma b09_lift_coe (L : ℝ) (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x) (hc : Continuous a)
    (x : ℝ) : b09_lift L a hper hc (x : AddCircle L) = a x := rfl

lemma b09_coeff_eq (L : ℝ) [Fact (0 < L)] (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x)
    (hc : Continuous a) (n : ℤ) :
    periodicCoeff L a n = fourierCoeff (b09_lift L a hper hc) n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, periodicCoeff, Complex.real_smul]
  congr 1
  · push_cast; simp [one_div]
  · apply intervalIntegral.integral_congr
    intro x _
    simp only [smul_eq_mul, b09_lift_coe]
    rw [mul_comm, ← b09_char_eq]
    congr 2; push_cast; ring

lemma b09_bdd (L : ℝ) (b : ℝ → ℂ) (hper : ∀ x, b (x + L) = b x) (hc : Continuous b)
    (hL : 0 < L) : ∃ M, ∀ x, ‖b x‖ ≤ M := by
  have := Fact.mk hL
  refine ⟨‖b09_lift L b hper hc‖, fun x ↦ ?_⟩
  rw [← b09_lift_coe L b hper hc x]
  exact (b09_lift L b hper hc).norm_coe_le_norm _

lemma b09_coeff_le (L : ℝ) (hL : 0 < L) (b : ℝ → ℂ) (M : ℝ) (hM : ∀ x, ‖b x‖ ≤ M) (n : ℤ) :
    ‖periodicCoeff L b n‖ ≤ M := by
  rw [periodicCoeff, norm_mul]
  have h1 : ‖∫ x in (0:ℝ)..L, b x * character (-((n:ℝ) * x / L))‖ ≤ M * |L - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    rw [norm_mul, norm_character, mul_one]; exact hM x
  rw [sub_zero, abs_of_pos hL] at h1
  have h2 : ‖(L⁻¹ : ℂ)‖ = L⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [h2]
  calc L⁻¹ * ‖∫ x in (0:ℝ)..L, b x * character (-((n:ℝ) * x / L))‖ ≤ L⁻¹ * (M * L) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hL.le)
    _ = M := by field_simp

lemma b09_coeff_le_enorm (L : ℝ) (hL : 0 < L) (b : ℝ → ℂ) (n : ℤ) :
    ‖periodicCoeff L b n‖ₑ ≤ ⨆ x, ‖b x‖ₑ := by
  by_cases h : (⨆ x, ‖b x‖ₑ) = ∞
  · rw [h]; exact le_top
  have hM : ∀ x, ‖b x‖ ≤ (⨆ x, ‖b x‖ₑ).toReal := by
    intro x
    rw [← ENNReal.ofReal_le_iff_le_toReal h, ofReal_norm]
    exact le_iSup (fun x ↦ ‖b x‖ₑ) x
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal (b09_coeff_le L hL b _ hM n)

/-! ### Integration by parts -/

lemma b09_char_exp (L : ℝ) (n : ℤ) (x : ℝ) :
    character (-((n:ℝ) * x / L)) =
      Complex.exp ((-(2 * Real.pi * Complex.I * n / L)) * (x : ℂ)) := by
  rw [character]; congr 1; push_cast; ring

lemma b09_coeff_deriv (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ 1 a)
    (hper : ∀ x, a (x + L) = a x) (n : ℤ) :
    periodicCoeff L (deriv a) n = (2 * Real.pi * Complex.I * n / L) * periodicCoeff L a n := by
  set c : ℂ := -(2 * Real.pi * Complex.I * n / L) with hc
  have he : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul c
    have := h1.cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have ha' : ∀ x : ℝ, HasDerivAt a (deriv a x) x := fun x ↦
    (ha.differentiable one_ne_zero x).hasDerivAt
  have hcd : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hce : Continuous (fun y : ℝ ↦ c * Complex.exp (c * (y : ℂ))) := by fun_prop
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ ↦ he x) (fun x _ ↦ ha' x) (hce.intervalIntegrable _ _) (hcd.intervalIntegrable _ _)
  have hL1 : Complex.exp (c * (L : ℂ)) = 1 := by
    rw [hc]
    have : -(2 * (Real.pi : ℂ) * Complex.I * n / L) * (L : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast; field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hper0 : a L = a 0 := by simpa using hper 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hL1, hper0, sub_self,
    zero_sub] at ibp
  unfold periodicCoeff
  simp_rw [b09_char_exp L n]
  rw [← hc]
  have e1 : ∫ x in (0:ℝ)..L, deriv a x * Complex.exp (c * (x : ℂ)) =
      ∫ x in (0:ℝ)..L, Complex.exp (c * (x : ℂ)) * deriv a x := by
    congr 1; funext x; ring
  have e2 : ∫ x in (0:ℝ)..L, c * Complex.exp (c * (x : ℂ)) * a x =
      c * ∫ x in (0:ℝ)..L, a x * Complex.exp (c * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  rw [e1, ibp, e2, hc]
  ring

lemma b09_iter_periodic (L : ℝ) (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x) (k : ℕ) :
    ∀ x, iteratedDeriv k a (x + L) = iteratedDeriv k a x := by
  induction k with
  | zero => simpa using hper
  | succ k ih =>
    intro x
    have hf : (fun y ↦ iteratedDeriv k a (y + L)) = iteratedDeriv k a := funext ih
    rw [iteratedDeriv_succ, ← deriv_comp_add_const, hf]

lemma b09_iter_smooth (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k a) := by
  rw [iteratedDeriv_eq_iterate]; exact ha.iterate_deriv k

lemma b09_coeff_iter (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hper : ∀ x, a (x + L) = a x) (n : ℤ) (k : ℕ) :
    periodicCoeff L (iteratedDeriv k a) n =
      (2 * Real.pi * Complex.I * n / L) ^ k * periodicCoeff L a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, b09_coeff_deriv L hL _ ((b09_iter_smooth a ha k).of_le (by simp))
      (b09_iter_periodic L a hper k) n, ih, pow_succ]
    ring

lemma b09_norm_factor (L : ℝ) (hL : 0 < L) (n : ℤ) :
    ‖(2 * Real.pi * Complex.I * n / L : ℂ)‖ = 2 * Real.pi * |(n:ℝ)| / L := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hL, abs_of_pos Real.pi_pos]
  norm_num

lemma b09_decay_eq (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hper : ∀ x, a (x + L) = a x) (n : ℤ) (hn : n ≠ 0) (k : ℕ) :
    ‖periodicCoeff L a n‖ = (L / (2 * Real.pi * |(n:ℝ)|)) ^ k *
      ‖periodicCoeff L (iteratedDeriv k a) n‖ := by
  rw [b09_coeff_iter L hL a ha hper n k, norm_mul, norm_pow, b09_norm_factor L hL n,
    ← mul_assoc, ← mul_pow]
  have hn' : (0:ℝ) < |(n:ℝ)| := by positivity
  have : L / (2 * Real.pi * |(n:ℝ)|) * (2 * Real.pi * |(n:ℝ)| / L) = 1 := by
    field_simp
  rw [this, one_pow, one_mul]

lemma b09_const (L : ℝ) (hL : 0 < L) (k : ℕ) (n : ℤ) (hn : n ≠ 0) :
    (L / (2 * Real.pi * |(n:ℝ)|)) ^ k ≤ max 1 ((L / Real.pi) ^ k) * (1 + |(n:ℝ)|) ^ (-(k:ℤ)) := by
  have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  rw [zpow_neg, zpow_natCast]
  have h2 : (L / (2 * Real.pi * |(n:ℝ)|)) ^ k = (L / Real.pi) ^ k / (2 * |(n:ℝ)|) ^ k := by
    rw [← div_pow]; congr 1; field_simp
  rw [h2, ← div_eq_mul_inv]
  have hpos : 0 < (1 + |(n:ℝ)|) ^ k := by positivity
  calc (L / Real.pi) ^ k / (2 * |(n:ℝ)|) ^ k ≤ (L / Real.pi) ^ k / (1 + |(n:ℝ)|) ^ k := by
        apply div_le_div_of_nonneg_left (by positivity) hpos
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
    _ ≤ max 1 ((L / Real.pi) ^ k) / (1 + |(n:ℝ)|) ^ k :=
        div_le_div_of_nonneg_right (le_max_right _ _) hpos.le

lemma b09_le_ckNorm (k j : ℕ) (hj : j ≤ k) (a : ℝ → ℂ) :
    (⨆ x, ‖iteratedDeriv j a x‖ₑ) ≤ ckNorm k a :=
  le_iSup₂ (f := fun (j : ℕ) (_ : j ≤ k) ↦ ⨆ x, ‖iteratedDeriv j a x‖ₑ) j hj

lemma b09_smooth_of (a : ℝ → ℂ) (ha : ∀ r : ℕ, ContDiff ℝ r a) : ContDiff ℝ (⊤ : ℕ∞) a :=
  contDiff_infty.2 ha

/-- Part (ii) of `smooth_periodic_fourier_inversion`. -/
lemma b09_part2 (L : ℝ) (hL : 0 < L) (k : ℕ) :
    ∃ C > 0, ∀ a : ℝ → ℂ, (∀ r : ℕ, ContDiff ℝ r a) → (∀ x, a (x + L) = a x) →
      ∀ n : ℤ, ‖periodicCoeff L a n‖ₑ ≤
        ENNReal.ofReal (C * (1 + |(n:ℝ)|) ^ (-(k:ℤ))) * ckNorm k a := by
  refine ⟨max 1 ((L / Real.pi) ^ k), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro a ha hper n
  have ha' := b09_smooth_of a ha
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one]
    calc ‖periodicCoeff L a 0‖ₑ ≤ ⨆ x, ‖iteratedDeriv 0 a x‖ₑ := by
          simpa using b09_coeff_le_enorm L hL a 0
      _ ≤ ckNorm k a := b09_le_ckNorm k 0 (Nat.zero_le _) a
      _ = 1 * ckNorm k a := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · rw [← ofReal_norm, b09_decay_eq L hL a ha' hper n hn k,
      ENNReal.ofReal_mul (by positivity), ofReal_norm]
    gcongr
    · exact b09_const L hL k n hn
    · exact (b09_coeff_le_enorm L hL _ n).trans (b09_le_ckNorm k k le_rfl a)

lemma b09_partial_le (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1) ^ 2 ≤ 2 - 2 / ((N:ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : 1 / ((N:ℝ) + 1) ^ 2 + 2 / (((N + 1 : ℕ) : ℝ) + 1) ≤ 2 / ((N:ℝ) + 1) + 0 := by
      push_cast
      have h0 : (0:ℝ) ≤ N := N.cast_nonneg
      rw [div_add_div _ _ (by positivity) (by positivity), add_zero,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at h ⊢
    linarith

lemma b09_summable_nat : Summable (fun n : ℕ ↦ 1 / ((n:ℝ) + 1) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    (fun N ↦ (b09_partial_le N).trans (sub_le_self _ (by positivity)))

lemma b09_summable_int : Summable (fun n : ℤ ↦ 1 / (|(n:ℝ)| + 1) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · convert b09_summable_nat using 2 with n
    push_cast; rw [abs_of_nonneg (by positivity)]
  · convert b09_summable_nat using 2 with n
    push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]

lemma b09_summable (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hper : ∀ x, a (x + L) = a x) : Summable (fun n : ℤ ↦ ‖periodicCoeff L a n‖) := by
  obtain ⟨M, hM⟩ := b09_bdd L (iteratedDeriv 2 a) (b09_iter_periodic L a hper 2)
    ((b09_iter_smooth a ha 2).continuous) hL
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hs : Summable (fun n : ℤ ↦ (4 * (L / (2 * Real.pi)) ^ 2 * M) * (1 / (|(n:ℝ)| + 1) ^ 2)) :=
    b09_summable_int.mul_left _
  refine Summable.of_norm_bounded_eventually hs ?_
  have : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0:ℤ)).eventually_cofinite_notMem
  filter_upwards [this] with n hn
  rw [norm_norm, b09_decay_eq L hL a ha hper n hn 2]
  have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have h1 : (L / (2 * Real.pi * |(n:ℝ)|)) ^ 2 ≤ 4 * (L / (2 * Real.pi)) ^ 2 * (1 / (|(n:ℝ)| + 1) ^ 2) := by
    have e : (L / (2 * Real.pi * |(n:ℝ)|)) ^ 2 = (L / (2 * Real.pi)) ^ 2 * (1 / |(n:ℝ)| ^ 2) := by
      field_simp
    rw [e, mul_comm 4, mul_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    have : 4 / (|(n:ℝ)| + 1) ^ 2 * |(n:ℝ)| ^ 2 = 4 * (|(n:ℝ)| / (|(n:ℝ)| + 1)) ^ 2 := by
      field_simp
    rw [mul_one_div, this]
    have h2 : 1 / 2 ≤ |(n:ℝ)| / (|(n:ℝ)| + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    nlinarith
  calc (L / (2 * Real.pi * |(n:ℝ)|)) ^ 2 * ‖periodicCoeff L (iteratedDeriv 2 a) n‖
      ≤ (4 * (L / (2 * Real.pi)) ^ 2 * (1 / (|(n:ℝ)| + 1) ^ 2)) * M :=
        mul_le_mul h1 (b09_coeff_le L hL _ M hM n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma b09_tendsto_Icc : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N:ℤ)) N) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro M N h
    apply Finset.Icc_subset_Icc <;> omega
  · intro x
    refine ⟨x.natAbs, ?_⟩
    rw [Finset.mem_Icc]; omega

/-- Part (i) of `smooth_periodic_fourier_inversion`. -/
lemma b09_part1 (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha0 : ∀ r : ℕ, ContDiff ℝ r a)
    (hper : ∀ x, a (x + L) = a x) :
    Summable (fun n : ℤ ↦ ‖periodicCoeff L a n‖) ∧
      (∀ x, HasSum (fun n : ℤ ↦ periodicCoeff L a n * character ((n:ℝ) * x / L)) (a x)) ∧
      TendstoUniformly (fun N x ↦ periodicPartialSum L a N x) a atTop := by
  have ha := b09_smooth_of a ha0
  have hfact : Fact (0 < L) := ⟨hL⟩
  have hs := b09_summable L hL a ha hper
  have hsum : ∀ x, HasSum (fun n : ℤ ↦ periodicCoeff L a n * character ((n:ℝ) * x / L)) (a x) := by
    intro x
    have hc : Continuous a := ha.continuous
    have hs' : Summable (fourierCoeff (b09_lift L a hper hc)) := by
      have : fourierCoeff (b09_lift L a hper hc) = periodicCoeff L a := by
        funext n; rw [b09_coeff_eq L a hper hc n]
      rw [this]; exact hs.of_norm
    have := has_pointwise_sum_fourier_series_of_summable hs' (x : AddCircle L)
    rw [b09_lift_coe] at this
    convert this using 2 with n
    rw [smul_eq_mul, b09_coeff_eq L a hper hc n, b09_char_eq]
  refine ⟨hs, hsum, ?_⟩
  have hu := tendstoUniformly_tsum (f := fun n x ↦ periodicCoeff L a n * character ((n:ℝ) * x / L))
    hs (fun n x ↦ by rw [norm_mul, norm_character, mul_one])
  have hlim : (fun x ↦ ∑' n : ℤ, periodicCoeff L a n * character ((n:ℝ) * x / L)) = a := by
    funext x; exact (hsum x).tsum_eq
  rw [hlim] at hu
  exact fun u hu' ↦ b09_tendsto_Icc.eventually (hu u hu')

/-! ### Parameter-dependent coefficients (part (iii)) -/

/-- Joint smoothness of all orders. -/
lemma b09_slice {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : X m → ℝ → E) (r : ℕ) (hΦ : ContDiff ℝ r (fun q : X m × ℝ ↦ Φ q.1 q.2)) (x : ℝ) :
    ContDiff ℝ r (fun ν ↦ Φ ν x) :=
  hΦ.comp (contDiff_id.prodMk contDiff_const)

lemma b09_slice' {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : X m → ℝ → E) (r : ℕ) (hΦ : ContDiff ℝ r (fun q : X m × ℝ ↦ Φ q.1 q.2)) (μ : X m) :
    ContDiff ℝ r (fun x ↦ Φ μ x) :=
  hΦ.comp (contDiff_const.prodMk contDiff_id)

lemma b09_fderiv_smooth {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : X m → ℝ → E) (r : ℕ) (hΦ : ContDiff ℝ (r + 1 : ℕ) (fun q : X m × ℝ ↦ Φ q.1 q.2)) :
    ContDiff ℝ r (fun q : X m × ℝ ↦ fderiv ℝ (fun ν ↦ Φ ν q.2) q.1) := by
  have h : ContDiff ℝ ((r : WithTop ℕ∞) + 1)
      (Function.uncurry (fun (q : X m × ℝ) (ν : X m) ↦ Φ ν q.2)) := by
    have : Function.uncurry (fun (q : X m × ℝ) (ν : X m) ↦ Φ ν q.2) =
        (fun q : X m × ℝ ↦ Φ q.1 q.2) ∘ (fun p : (X m × ℝ) × X m ↦ (p.2, p.1.2)) := by
      funext p; rfl
    rw [this]
    have h2 : ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [← h2]
    exact hΦ.comp (by fun_prop)
  exact h.fderiv_succ (g := fun q : X m × ℝ ↦ q.1) (by fun_prop)

lemma b09_hasFDerivAt {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Φ : X m → ℝ → E) (hΦ : ContDiff ℝ (1 : ℕ) (fun q : X m × ℝ ↦ Φ q.1 q.2))
    (L : ℝ) (μ : X m) :
    HasFDerivAt (fun ν ↦ ∫ x in (0:ℝ)..L, Φ ν x)
      (∫ x in (0:ℝ)..L, fderiv ℝ (fun ν ↦ Φ ν x) μ) μ := by
  have hcont' : Continuous (fun q : X m × ℝ ↦ fderiv ℝ (fun ν ↦ Φ ν q.2) q.1) :=
    (b09_fderiv_smooth Φ 0 hΦ).continuous
  have hcont : Continuous (fun q : X m × ℝ ↦ Φ q.1 q.2) := hΦ.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall μ 1 |>.prod (isCompact_uIcc (a := (0:ℝ)) (b := L))
    ).exists_bound_of_continuousOn hcont'.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (bound := fun _ ↦ B)
    (F := fun ν x ↦ Φ ν x) (F' := fun ν x ↦ fderiv ℝ (fun ν ↦ Φ ν x) ν)
    (Metric.ball_mem_nhds μ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun ν ↦
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hcont'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht ν hν ↦ hB (ν, t) ⟨?_, ?_⟩
    · exact Metric.ball_subset_closedBall hν
    · exact uIoc_subset_uIcc ht
  · refine Filter.Eventually.of_forall fun t _ ν _ ↦ ?_
    exact ((b09_slice Φ 1 hΦ t).differentiable one_ne_zero ν).hasFDerivAt

lemma b09_fderiv_eq {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Φ : X m → ℝ → E) (hΦ : ContDiff ℝ (1 : ℕ) (fun q : X m × ℝ ↦ Φ q.1 q.2))
    (L : ℝ) :
    fderiv ℝ (fun ν ↦ ∫ x in (0:ℝ)..L, Φ ν x) =
      fun μ ↦ ∫ x in (0:ℝ)..L, fderiv ℝ (fun ν ↦ Φ ν x) μ := by
  funext μ; exact (b09_hasFDerivAt Φ hΦ L μ).fderiv

lemma b09_cle_comm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : F ≃L[ℝ] G) (f : ℝ → F) (a b : ℝ) :
    ∫ x in a..b, e (f x) = e (∫ x in a..b, f x) := by
  simp only [intervalIntegral, ContinuousLinearEquiv.integral_comp_comm, map_sub]

lemma b09_iter_param {m : ℕ} (L : ℝ) (j : ℕ) : ∀ {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (Φ : X m → ℝ → E),
    (∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ Φ q.1 q.2)) →
    iteratedFDeriv ℝ j (fun ν ↦ ∫ x in (0:ℝ)..L, Φ ν x) =
      fun μ ↦ ∫ x in (0:ℝ)..L, iteratedFDeriv ℝ j (fun ν ↦ Φ ν x) μ := by
  induction j with
  | zero =>
    intro E _ _ _ Φ _
    funext μ
    rw [iteratedFDeriv_zero_eq_comp]
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (b09_cle_comm (continuousMultilinearCurryFin0 ℝ (X m) E).symm.toContinuousLinearEquiv _ _ _).symm
  | succ j ih =>
    intro E _ _ _ Φ hΦ
    funext μ
    have h1 := b09_fderiv_eq Φ (hΦ 1) L
    have hΦ' : ∀ r : ℕ, ContDiff ℝ r
        (fun q : X m × ℝ ↦ (fun ν x ↦ fderiv ℝ (fun ν ↦ Φ ν x) ν) q.1 q.2) :=
      fun r ↦ b09_fderiv_smooth Φ r (hΦ (r + 1))
    have h2 := ih (fun ν x ↦ fderiv ℝ (fun ν ↦ Φ ν x) ν) hΦ'
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, h1, h2]
    simp_rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (b09_cle_comm (F := X m [×j]→L[ℝ] X m →L[ℝ] E) (G := X m [×j+1]→L[ℝ] E) (continuousMultilinearCurryRightEquiv' ℝ j (X m) E).symm.toContinuousLinearEquiv _ _ _).symm

lemma b09_contDiff_param {m : ℕ} (L : ℝ) (r : ℕ) : ∀ {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (Φ : X m → ℝ → E),
    (∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ Φ q.1 q.2)) →
    ContDiff ℝ r (fun ν ↦ ∫ x in (0:ℝ)..L, Φ ν x) := by
  induction r with
  | zero =>
    intro E _ _ _ Φ hΦ
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hΦ 0).continuous _ _
  | succ r ih =>
    intro E _ _ _ Φ hΦ
    have h2 : ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [h2, contDiff_succ_iff_fderiv]
    refine ⟨fun μ ↦ (b09_hasFDerivAt Φ (hΦ 1) L μ).differentiableAt, ?_, ?_⟩
    · intro h; exact absurd h (by simp)
    · rw [b09_fderiv_eq Φ (hΦ 1) L]
      exact ih (fun ν x ↦ fderiv ℝ (fun ν ↦ Φ ν x) ν)
        (fun r ↦ b09_fderiv_smooth Φ r (hΦ (r + 1)))

lemma b09_char_smooth (L : ℝ) (n : ℤ) (r : ℕ) :
    ContDiff ℝ r (fun x : ℝ ↦ character (-((n:ℝ) * x / L))) := by
  unfold character
  have h1 : ContDiff ℝ r (fun x : ℝ ↦ 2 * Real.pi * -((n:ℝ) * x / L)) := by fun_prop
  have h2 : ContDiff ℝ r (fun x : ℝ ↦ ((2 * Real.pi * -((n:ℝ) * x / L) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h1
  exact (h2.mul contDiff_const).cexp

lemma b09_coeff_integral {m : ℕ} (L : ℝ) (F : X m → ℝ → ℂ) (n : ℤ) :
    (fun ν ↦ periodicCoeff L (F ν) n) =
      fun ν ↦ ∫ x in (0:ℝ)..L, ((L⁻¹ : ℂ) * character (-((n:ℝ) * x / L))) * F ν x := by
  funext ν
  rw [periodicCoeff, ← intervalIntegral.integral_const_mul]
  congr 1; funext x; ring

lemma b09_param_smooth {m : ℕ} (L : ℝ) (F : X m → ℝ → ℂ)
    (hF : ∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ F q.1 q.2)) (n : ℤ) :
    ∀ r : ℕ, ContDiff ℝ r
      (fun q : X m × ℝ ↦ ((L⁻¹ : ℂ) * character (-((n:ℝ) * q.2 / L))) * F q.1 q.2) := by
  intro r
  refine ContDiff.mul (contDiff_const.mul ?_) (hF r)
  exact (b09_char_smooth L n r).comp contDiff_snd

lemma b09_param_contDiff {m : ℕ} (L : ℝ) (F : X m → ℝ → ℂ)
    (hF : ∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ F q.1 q.2)) (n : ℤ) (r : ℕ) :
    ContDiff ℝ r (fun ν ↦ periodicCoeff L (F ν) n) := by
  rw [b09_coeff_integral]
  exact b09_contDiff_param L r
    (fun ν x ↦ ((L⁻¹ : ℂ) * character (-((n:ℝ) * x / L))) * F ν x) (b09_param_smooth L F hF n)

lemma b09_param_bound {m : ℕ} (L : ℝ) (hL : 0 < L) (F : X m → ℝ → ℂ)
    (hF : ∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ F q.1 q.2)) (n : ℤ) (j : ℕ) (μ : X m) :
    ‖iteratedFDeriv ℝ j (fun ν ↦ periodicCoeff L (F ν) n) μ‖ₑ ≤
      ⨆ x : ℝ, ‖iteratedFDeriv ℝ j (fun ν ↦ F ν x) μ‖ₑ := by
  rw [b09_coeff_integral, b09_iter_param L j _ (b09_param_smooth L F hF n)]
  dsimp only
  have hsmul : ∀ x : ℝ, iteratedFDeriv ℝ j
      (fun ν ↦ ((L⁻¹ : ℂ) * character (-((n:ℝ) * x / L))) * F ν x) μ =
      ((L⁻¹ : ℂ) * character (-((n:ℝ) * x / L))) • iteratedFDeriv ℝ j (fun ν ↦ F ν x) μ := by
    intro x
    simp_rw [← smul_eq_mul]
    exact iteratedFDeriv_const_smul_apply' ((b09_slice F j (hF j) x).contDiffAt)
  simp_rw [hsmul]
  set S := ⨆ x : ℝ, ‖iteratedFDeriv ℝ j (fun ν ↦ F ν x) μ‖ₑ
  by_cases h : S = ∞
  · rw [h]; exact le_top
  have hM : ∀ x, ‖iteratedFDeriv ℝ j (fun ν ↦ F ν x) μ‖ ≤ S.toReal := by
    intro x
    rw [← ENNReal.ofReal_le_iff_le_toReal h, ofReal_norm]
    exact le_iSup (fun x ↦ ‖iteratedFDeriv ℝ j (fun ν ↦ F ν x) μ‖ₑ) x
  have hcn : ∀ x : ℝ, ‖((L⁻¹ : ℂ) * character (-((n:ℝ) * x / L)))‖ = L⁻¹ := by
    intro x
    rw [norm_mul, norm_character, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hL]
  have h1 : ‖∫ x in (0:ℝ)..L, ((L⁻¹ : ℂ) * character (-((n:ℝ) * x / L))) •
      iteratedFDeriv ℝ j (fun ν ↦ F ν x) μ‖ ≤ (L⁻¹ * S.toReal) * |L - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    rw [norm_smul, hcn]
    exact mul_le_mul_of_nonneg_left (hM x) (inv_nonneg.2 hL.le)
  have h2 : (L⁻¹ * S.toReal) * |L - 0| = S.toReal := by
    rw [sub_zero, abs_of_pos hL]; field_simp
  rw [h2] at h1
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal h1

lemma b09_iter_joint {m : ℕ} (k : ℕ) : ∀ (a : X m → ℝ → ℂ),
    (∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ a q.1 q.2)) →
    ∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ iteratedDeriv k (a q.1) q.2) := by
  induction k with
  | zero => intro a ha; simpa using ha
  | succ k ih =>
    intro a ha
    have hd : ∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ deriv (a q.1) q.2) := by
      intro r
      have h1 : ContDiff ℝ ((r : WithTop ℕ∞) + 1)
          (Function.uncurry (fun (q : X m × ℝ) (y : ℝ) ↦ a q.1 y)) := by
        have : Function.uncurry (fun (q : X m × ℝ) (y : ℝ) ↦ a q.1 y) =
            (fun q : X m × ℝ ↦ a q.1 q.2) ∘ (fun p : (X m × ℝ) × ℝ ↦ (p.1.1, p.2)) := by
          funext p; rfl
        rw [this]
        have h2 : ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 := by push_cast; rfl
        rw [← h2]
        exact (ha (r + 1)).comp (by fun_prop)
      have h3 := (h1.fderiv_succ (g := fun q : X m × ℝ ↦ q.2) (by fun_prop)).clm_apply
        (contDiff_const (c := (1 : ℝ)))
      exact h3
    have := ih (fun μ x ↦ deriv (a μ) x) hd
    simpa only [iteratedDeriv_succ'] using this

lemma b09_coeff_iter_inv (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hper : ∀ x, a (x + L) = a x) (n : ℤ) (hn : n ≠ 0) (k : ℕ) :
    periodicCoeff L a n =
      ((2 * Real.pi * Complex.I * n / L) ^ k)⁻¹ * periodicCoeff L (iteratedDeriv k a) n := by
  rw [b09_coeff_iter L hL a ha hper n k, ← mul_assoc, inv_mul_cancel₀, one_mul]
  apply pow_ne_zero
  have : (0:ℝ) < 2 * Real.pi * |(n:ℝ)| / L := by
    have : (0:ℝ) < |(n:ℝ)| := by positivity
    positivity
  rw [← norm_ne_zero_iff, b09_norm_factor L hL n]; exact this.ne'

/-- Part (iii) of `smooth_periodic_fourier_inversion`. -/
lemma b09_part3 (L : ℝ) (hL : 0 < L) (m k : ℕ) :
    ∃ C > 0, ∀ a : X m → ℝ → ℂ,
      (∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ a q.1 q.2)) →
      (∀ μ x, a μ (x + L) = a μ x) → ∀ n : ℤ,
        (∀ r : ℕ, ContDiff ℝ r (fun μ ↦ periodicCoeff L (a μ) n)) ∧
        ∀ (j : ℕ) (μ : X m),
          ‖iteratedFDeriv ℝ j (fun ν ↦ periodicCoeff L (a ν) n) μ‖ₑ ≤
            ENNReal.ofReal (C * (1 + |(n:ℝ)|) ^ (-(k:ℤ))) *
              ⨆ (i : ℕ) (_ : i ≤ k) (x : ℝ),
                ‖iteratedFDeriv ℝ j (fun ν ↦ iteratedDeriv i (a ν) x) μ‖ₑ := by
  refine ⟨max 1 ((L / Real.pi) ^ k), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro a ha hper n
  refine ⟨b09_param_contDiff L a ha n, fun j μ ↦ ?_⟩
  set T := ⨆ (i : ℕ) (_ : i ≤ k) (x : ℝ),
    ‖iteratedFDeriv ℝ j (fun ν ↦ iteratedDeriv i (a ν) x) μ‖ₑ
  have hT : ∀ i ≤ k, (⨆ x : ℝ, ‖iteratedFDeriv ℝ j (fun ν ↦ iteratedDeriv i (a ν) x) μ‖ₑ) ≤ T :=
    fun i hi ↦ le_iSup₂ (f := fun (i : ℕ) (_ : i ≤ k) ↦
      ⨆ x : ℝ, ‖iteratedFDeriv ℝ j (fun ν ↦ iteratedDeriv i (a ν) x) μ‖ₑ) i hi
  have hb := b09_iter_joint k a ha
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one]
    calc ‖iteratedFDeriv ℝ j (fun ν ↦ periodicCoeff L (a ν) 0) μ‖ₑ
        ≤ ⨆ x : ℝ, ‖iteratedFDeriv ℝ j (fun ν ↦ a ν x) μ‖ₑ := b09_param_bound L hL a ha 0 j μ
      _ ≤ T := by simpa using hT 0 (Nat.zero_le _)
      _ = 1 * T := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · set K : ℂ := ((2 * Real.pi * Complex.I * n / L) ^ k)⁻¹
    have hfun : (fun ν ↦ periodicCoeff L (a ν) n) =
        fun ν ↦ K • periodicCoeff L (iteratedDeriv k (a ν)) n := by
      funext ν
      rw [smul_eq_mul]
      exact b09_coeff_iter_inv L hL (a ν) (contDiff_infty.2 fun r ↦ b09_slice' a r (ha r) ν)
        (hper ν) n hn k
    rw [hfun, iteratedFDeriv_const_smul_apply'
      ((b09_param_contDiff L (fun ν x ↦ iteratedDeriv k (a ν) x) hb n j).contDiffAt), enorm_smul]
    have hK : ‖K‖ = (L / (2 * Real.pi * |(n:ℝ)|)) ^ k := by
      rw [norm_inv, norm_pow, b09_norm_factor L hL n, ← inv_pow, inv_div]
    gcongr
    · rw [← ofReal_norm, hK]
      exact ENNReal.ofReal_le_ofReal (b09_const L hL k n hn)
    · exact (b09_param_bound L hL (fun ν x ↦ iteratedDeriv k (a ν) x) hb n j μ).trans (hT k le_rfl)

/-- Smooth periodic Fourier inversion with coefficient decay, including
    the version with smooth parameters `μ ∈ ℝ^m` (bounds pointwise in `μ`,
    hence on every compact set where the right side is uniformly bounded).
    `C` depends only on `L`, `k` (and `m`); not on `a`, `n`, `μ`, or the
    parameter derivative order `j`. -/
theorem smooth_periodic_fourier_inversion (L : ℝ) (hL : 0 < L) :
    (∀ a : ℝ → ℂ, (∀ r : ℕ, ContDiff ℝ r a) → (∀ x, a (x + L) = a x) →
      Summable (fun n : ℤ ↦ ‖periodicCoeff L a n‖) ∧
      (∀ x, HasSum (fun n : ℤ ↦ periodicCoeff L a n * character ((n:ℝ) * x / L)) (a x)) ∧
      TendstoUniformly (fun N x ↦ periodicPartialSum L a N x) a atTop) ∧
    (∀ k : ℕ, ∃ C > 0, ∀ a : ℝ → ℂ, (∀ r : ℕ, ContDiff ℝ r a) → (∀ x, a (x + L) = a x) →
      ∀ n : ℤ, ‖periodicCoeff L a n‖ₑ ≤
        ENNReal.ofReal (C * (1 + |(n:ℝ)|) ^ (-(k:ℤ))) * ckNorm k a) ∧
    (∀ m k : ℕ, ∃ C > 0, ∀ a : X m → ℝ → ℂ,
      (∀ r : ℕ, ContDiff ℝ r (fun q : X m × ℝ ↦ a q.1 q.2)) →
      (∀ μ x, a μ (x + L) = a μ x) → ∀ n : ℤ,
        (∀ r : ℕ, ContDiff ℝ r (fun μ ↦ periodicCoeff L (a μ) n)) ∧
        ∀ (j : ℕ) (μ : X m),
          ‖iteratedFDeriv ℝ j (fun ν ↦ periodicCoeff L (a ν) n) μ‖ₑ ≤
            ENNReal.ofReal (C * (1 + |(n:ℝ)|) ^ (-(k:ℤ))) *
              ⨆ (i : ℕ) (_ : i ≤ k) (x : ℝ),
                ‖iteratedFDeriv ℝ j (fun ν ↦ iteratedDeriv i (a ν) x) μ‖ₑ) :=
  ⟨fun a ha hper ↦ b09_part1 L hL a ha hper, fun k ↦ b09_part2 L hL k,
    fun m k ↦ b09_part3 L hL m k⟩

end RectangleFourierSum.Internal.LpTorus
