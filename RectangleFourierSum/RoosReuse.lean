module

public import RectangleFourierSum.Packets

@[expose] public section
/-! # Estimates reused from Roos

Packet estimates transferred from Roos's anisotropic Lacey--Thiele argument
(the `CarlesonLT` library in `Upstream/`): Parseval identities for packet families
and adaptation of smooth multipliers to packets. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

def fourierD {d : ℕ} (f : X d → ℂ) (ξ : X d) : ℂ :=
  ∫ x, f x*character (-(∑ i, x i*ξ i))

lemma l03_fourier1_eq (f : ℝ → ℂ) (ξ : ℝ) : fourier1 f ξ = 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold fourier1 character
  congr 1; ext y; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

lemma l03_inv (F : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∫ ζ, fourier1 F ζ * character (x*ζ) = F x := by
  have h := congrFun (F.continuous.fourierInv_fourier_eq F.integrable (𝓕 F).integrable) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h]
  congr 1; ext ζ
  rw [l03_fourier1_eq, smul_eq_mul, mul_comm]
  unfold character; congr 2; push_cast; ring

lemma l03_int (F : SchwartzMap ℝ ℂ) (x : ℝ) :
    Integrable (fun ζ ↦ fourier1 F ζ * character (x*ζ)) := by
  have hF : Integrable (fun ζ ↦ fourier1 F ζ) := by
    have : (fun ζ ↦ fourier1 F ζ) = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
      ext ζ; rw [l03_fourier1_eq]; rfl
    rw [this]; exact (𝓕 F).integrable
  refine hF.norm.mono' ?_ (Eventually.of_forall fun ζ ↦ ?_)
  · refine hF.aestronglyMeasurable.mul ?_
    exact (continuous_character.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · rw [norm_mul, norm_character, mul_one]

lemma l03_theta (θ : ℝ → ℂ)
    (hθ : smoothCompact θ (Ioo (-8192) 8192)) (hθ1 : ∀ u ∈ Icc (-4096) 4096, θ u = 1)
    (k c : ℤ) (hkc : k % 5 = c % 5) (ζ : ℝ)
    (hζ : ζ ∈ Icc (-2050*pow2 (-k)) (-510*pow2 (-k))) :
    θ (pow2 c * ζ) = if c ≤ k then 1 else 0 := by
  have hpc := pow2_pos c
  have hpk := pow2_pos (-k)
  have hmul : pow2 c * pow2 (-k) = pow2 (c-k) := by
    unfold pow2; rw [← zpow_add₀ (by norm_num)]; ring_nf
  obtain ⟨h1, h2⟩ := hζ
  split_ifs with hck
  · apply hθ1
    have hle : pow2 (c-k) ≤ 1 := by
      unfold pow2; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hpck := pow2_pos (c-k)
    constructor
    · have : pow2 c * (-2050*pow2 (-k)) ≤ pow2 c * ζ := mul_le_mul_of_nonneg_left h1 hpc.le
      nlinarith
    · have : pow2 c * ζ ≤ pow2 c * (-510*pow2 (-k)) := mul_le_mul_of_nonneg_left h2 hpc.le
      nlinarith
  · have h5 : 5 ≤ c - k := by omega
    have hge : 32 ≤ pow2 (c-k) := by
      unfold pow2
      calc (32:ℝ) = 2^(5:ℤ) := by norm_num
        _ ≤ 2^(c-k) := zpow_le_zpow_right₀ (by norm_num) h5
    have : pow2 c * ζ ≤ pow2 c * (-510*pow2 (-k)) := mul_le_mul_of_nonneg_left h2 hpc.le
    have hlt : pow2 c * ζ ≤ -8192 := by nlinarith
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hθ.2.2 hm
    simp only [mem_Ioo] at this
    linarith

lemma l03_dil (θ : ℝ → ℂ) (h z : ℝ) (hh : 0 < h) :
    dilation h (inverse1 θ) z = ∫ ζ, θ (h*ζ) * character (z*ζ) := by
  unfold dilation inverse1
  have := Measure.integral_comp_mul_left (fun ξ ↦ θ ξ * character ((z/h)*ξ)) h
  have e : ∀ ζ, (z/h)*(h*ζ) = z*ζ := fun ζ ↦ by field_simp
  simp only [e] at this
  rw [this, abs_inv, abs_of_pos hh, Complex.real_smul]
  push_cast; ring

lemma l03_scaled_int (θ : ℝ → ℂ) (hθ : smoothCompact θ (Ioo (-8192) 8192)) (h z : ℝ)
    (hh : 0 < h) : Integrable (fun ζ ↦ θ (h*ζ) * character (z*ζ)) := by
  have hc : Continuous θ := (hθ.1 0).continuous
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hc.comp (continuous_const.mul continuous_id)).mul
      (continuous_character.comp (continuous_const.mul continuous_id))
  · apply HasCompactSupport.mul_right
    exact hθ.2.1.comp_smul (c := h) hh.ne'

/-- A smooth window selects any interval of separated scales. -/
theorem separated_scale_window_identity (q a b : ℤ) (K : Finset ℤ)
    (F : ℤ → SchwartzMap ℝ ℂ) (θ : ℝ → ℂ)
    (hθ : smoothCompact θ (Ioo (-8192) 8192)) (hθ1 : ∀ u ∈ Icc (-4096) 4096, θ u = 1)
    (hK : ∀ k ∈ K, k % 5 = q % 5)
    (ha : a % 5 = q % 5) (hb : b % 5 = q % 5) (hab : a ≤ b)
    (hF : ∀ k ∈ K, tsupport (fourier1 (F k)) ⊆ Icc (-2050*pow2 (-k)) (-510*pow2 (-k))) :
    ∀ x, (∑ k ∈ K.filter (fun k ↦ a ≤ k ∧ k ≤ b), F k x) =
      convolution (fun z ↦ dilation (pow2 a) (inverse1 θ) z-dilation (pow2 (b+5)) (inverse1 θ) z)
        (fun y ↦ ∑ k ∈ K, F k y) x := by
  intro x
  have hA := pow2_pos a
  have hB := pow2_pos (b+5)
  have hc : Continuous θ := (hθ.1 0).continuous
  set Θ : ℝ → ℂ := fun ζ ↦ θ (pow2 a * ζ) - θ (pow2 (b+5) * ζ) with hΘ
  set G : ℝ → ℂ := fun y ↦ ∑ k ∈ K, F k y with hG
  have hGc : Continuous G := continuous_finsetSum _ (fun k _ ↦ (F k).continuous)
  have hGi : Integrable G := integrable_finsetSum _ (fun k _ ↦ (F k).integrable)
  have hΘc : Continuous Θ :=
    (hc.comp (continuous_const.mul continuous_id)).sub (hc.comp (continuous_const.mul continuous_id))
  have hΘi : Integrable Θ := by
    apply Continuous.integrable_of_hasCompactSupport hΘc
    exact (hθ.2.1.comp_smul (c := pow2 a) hA.ne').sub (hθ.2.1.comp_smul (c := pow2 (b+5)) hB.ne')
  -- the kernel
  have hker : ∀ z, dilation (pow2 a) (inverse1 θ) z - dilation (pow2 (b+5)) (inverse1 θ) z =
      ∫ ζ, Θ ζ * character (z*ζ) := by
    intro z
    rw [l03_dil θ _ z hA, l03_dil θ _ z hB, ← integral_sub (l03_scaled_int θ hθ _ z hA)
      (l03_scaled_int θ hθ _ z hB)]
    congr 1; ext ζ; simp only [Θ]; ring
  -- Fubini
  have hprod : Integrable (Function.uncurry fun (y ζ : ℝ) ↦ Θ ζ * character ((x-y)*ζ) * G y)
      (volume.prod volume) := by
    refine (hGi.mul_prod hΘi).norm.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · apply Continuous.aestronglyMeasurable
      exact ((hΘc.comp continuous_snd).mul (continuous_character.comp
        ((continuous_const.sub continuous_fst).mul continuous_snd))).mul (hGc.comp continuous_fst)
    · simp only [Function.uncurry, norm_mul, norm_character, mul_one]
      rw [mul_comm]
  have hconv : convolution (fun z ↦ dilation (pow2 a) (inverse1 θ) z -
      dilation (pow2 (b+5)) (inverse1 θ) z) G x =
      ∫ ζ, Θ ζ * character (x*ζ) * fourier1 G ζ := by
    unfold convolution
    simp only [hker]
    have e1 : (fun y ↦ (∫ ζ, Θ ζ * character ((x-y)*ζ)) * G y) =
        fun y ↦ ∫ ζ, Θ ζ * character ((x-y)*ζ) * G y := by
      ext y; rw [integral_mul_const]
    rw [e1, integral_integral_swap hprod]
    congr 1; ext ζ
    unfold fourier1
    rw [← integral_const_mul]
    congr 1; ext y
    have : character ((x-y)*ζ) = character (x*ζ) * character (-y*ζ) := by
      rw [← character_add]; congr 1; ring
    rw [this]; ring
  -- frequency side
  have hfG : ∀ ζ, fourier1 G ζ = ∑ k ∈ K, fourier1 (F k) ζ := by
    intro ζ
    unfold fourier1
    simp only [G, Finset.sum_mul]
    rw [integral_finsetSum]
    intro k _
    refine (F k).integrable.norm.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((F k).continuous.mul (continuous_character.comp
        ((continuous_neg).mul continuous_const))).aestronglyMeasurable
    · rw [norm_mul, norm_character, mul_one]
  have hsel : ∀ k ∈ K, ∀ ζ, Θ ζ * fourier1 (F k) ζ =
      if a ≤ k ∧ k ≤ b then fourier1 (F k) ζ else 0 := by
    intro k hk ζ
    by_cases hζ : ζ ∈ tsupport (fourier1 (F k))
    · have hζ' := hF k hk hζ
      simp only [Θ]
      rw [l03_theta θ hθ hθ1 k a (by rw [hK k hk, ha]) ζ hζ',
        l03_theta θ hθ hθ1 k (b+5) (by rw [hK k hk]; omega) ζ hζ']
      have hkb := hK k hk
      by_cases h1 : a ≤ k
      · by_cases h2 : k ≤ b
        · have : ¬ b + 5 ≤ k := by omega
          simp [h1, h2, this]
        · have : b + 5 ≤ k := by omega
          simp [h1, h2, this]
      · have : ¬ b + 5 ≤ k := by omega
        simp [h1, this]
    · rw [image_eq_zero_of_notMem_tsupport hζ]; simp
  have hint : ∀ ζ, Θ ζ * character (x*ζ) * fourier1 G ζ =
      ∑ k ∈ K.filter (fun k ↦ a ≤ k ∧ k ≤ b), fourier1 (F k) ζ * character (x*ζ) := by
    intro ζ
    rw [hfG, Finset.sum_filter, Finset.mul_sum, Finset.sum_congr rfl]
    intro k hk
    have := hsel k hk ζ
    split_ifs at this ⊢
    · calc Θ ζ * character (x*ζ) * fourier1 (F k) ζ = (Θ ζ * fourier1 (F k) ζ) * character (x*ζ) := by ring
        _ = _ := by rw [this]
    · calc Θ ζ * character (x*ζ) * fourier1 (F k) ζ = (Θ ζ * fourier1 (F k) ζ) * character (x*ζ) := by ring
        _ = 0 := by rw [this, zero_mul]
  rw [hconv]
  simp only [hint]
  rw [integral_finsetSum _ (fun k _ ↦ l03_int (F k) x)]
  exact Finset.sum_congr rfl (fun k _ ↦ (l03_inv (F k) x).symm)

lemma l04_tail (t : ℝ) (ht : 0 ≤ t) : ∃ r : ℕ, t ≤ 2^r ∧ (1+t)^(-2:ℤ) ≤ 4 * (1/4:ℝ)^r := by
  have hex : ∃ r : ℕ, t ≤ 2^r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    have : (1+t)^(-2:ℤ) ≤ 1 := by
      apply zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    rw [pow_zero, mul_one]; linarith
  · obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ t ≤ 2^s := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hs]
    have h2s : (0:ℝ) < 2^s := by positivity
    have hsq : ((2:ℝ)^s)^2 < (1+t)^2 := by nlinarith
    have : (1+t)^(-2:ℤ) = ((1+t)^2)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [this]
    have e : 4 * (1/4:ℝ)^(s+1) = (((2:ℝ)^s)^2)⁻¹ := by
      have h4 : ((2:ℝ)^s)^2 = 4^s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4, one_div, inv_pow, pow_succ, mul_inv]; field_simp
    rw [e]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).2 hsq |>.le

lemma l04_max (F : ℝ → ℂ) (y R : ℝ) (hR : 0 < R) :
    ∫⁻ z in Icc (y-R) (y+R), ENNReal.ofReal ‖F z‖ ≤ ENNReal.ofReal (2*R) * maximal1 F y := by
  have hab : y - R < y + R := by linarith
  have hy : y ∈ Icc (y-R) (y+R) := ⟨by linarith, by linarith⟩
  have hle : (∫⁻ z in Icc (y-R) (y+R), ENNReal.ofReal ‖F z‖) / ENNReal.ofReal (y+R-(y-R)) ≤
      maximal1 F y := by
    unfold maximal1
    exact le_iSup₂_of_le (y-R) (y+R) (le_iSup₂_of_le hab hy le_rfl)
  have e : y + R - (y - R) = 2*R := by ring
  rw [e] at hle
  have h0 : ENNReal.ofReal (2*R) ≠ 0 := by rw [ENNReal.ofReal_ne_zero_iff]; linarith
  calc _ = (∫⁻ z in Icc (y-R) (y+R), ENNReal.ofReal ‖F z‖) / ENNReal.ofReal (2*R) *
        ENNReal.ofReal (2*R) := (ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top).symm
    _ ≤ maximal1 F y * ENNReal.ofReal (2*R) := by gcongr
    _ = _ := mul_comm _ _

/-- A coarse convolution is controlled by the maximal function throughout an interval. -/
theorem coarse_kernel_local_maximal : ∃ C > 0, ∀ (J : Cell) (h A : ℝ) (K : ℝ → ℂ)
    (F : SchwartzMap ℝ ℂ), J.length ≤ h → 0 ≤ A → AEStronglyMeasurable K volume →
    (∀ z, ‖K z‖ ≤ A*h⁻¹*(1+|z|/h)^(-2:ℤ)) →
    ∀ x ∈ J.set, ∀ y ∈ J.set,
      ENNReal.ofReal ‖convolution K F x‖ ≤ ENNReal.ofReal (C*A)*maximal1 F y := by
  refine ⟨32, by norm_num, ?_⟩
  intro J h A K F hJh hA _ hK x hx y hy
  have hL : 0 < J.length := pow2_pos _
  have hh : 0 < h := lt_of_lt_of_le hL hJh
  have hxy : |x - y| ≤ h := by
    simp only [Cell.set, mem_Ico] at hx hy
    rw [abs_le]; constructor <;> linarith
  set c : ℕ → ℝ := fun r ↦ 4*A*h⁻¹*(1/4:ℝ)^r
  set S : ℕ → Set ℝ := fun r ↦ {z | |x - z| ≤ 2^r*h}
  set f : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ‖F z‖
  have hfm : Measurable f := F.continuous.measurable.norm.ennreal_ofReal
  have hSm : ∀ r, MeasurableSet (S r) := fun r ↦
    (isClosed_le (continuous_const.sub continuous_id).abs continuous_const).measurableSet
  -- pointwise kernel domination
  have hKpt : ∀ z, ENNReal.ofReal ‖K (x - z)‖ ≤
      ∑' r, (S r).indicator (fun _ ↦ ENNReal.ofReal (c r)) z := by
    intro z
    obtain ⟨r, hr1, hr2⟩ := l04_tail (|x - z|/h) (by positivity)
    have hzS : z ∈ S r := by
      simp only [S, Set.mem_ofPred_eq]
      rwa [div_le_iff₀ hh] at hr1
    refine le_trans ?_ (ENNReal.le_tsum r)
    rw [Set.indicator_of_mem hzS]
    apply ENNReal.ofReal_le_ofReal
    refine (hK _).trans ?_
    simp only [c]
    have : 0 ≤ A*h⁻¹ := by positivity
    calc A*h⁻¹*(1+|x-z|/h)^(-2:ℤ) ≤ A*h⁻¹*(4*(1/4:ℝ)^r) := by gcongr
      _ = _ := by ring
  -- each annulus term
  have hterm : ∀ r, ∫⁻ z, (S r).indicator (fun _ ↦ ENNReal.ofReal (c r)) z * f z ≤
      ENNReal.ofReal (16*A*(1/2:ℝ)^r) * maximal1 F y := by
    intro r
    set R : ℝ := 2^r*h
    have hR : 0 < R := by positivity
    have h1R : h ≤ R := by
      simp only [R]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)]
    calc ∫⁻ z, (S r).indicator (fun _ ↦ ENNReal.ofReal (c r)) z * f z
        ≤ ∫⁻ z, ENNReal.ofReal (c r) * (Icc (y-2*R) (y+2*R)).indicator f z := by
          apply lintegral_mono
          intro z
          dsimp only
          by_cases hz : z ∈ S r
          · rw [Set.indicator_of_mem hz]
            have hz' : z ∈ Icc (y-2*R) (y+2*R) := by
              simp only [S, Set.mem_ofPred_eq] at hz
              rw [abs_le] at hz hxy
              constructor <;> linarith
            rw [Set.indicator_of_mem hz']
          · rw [Set.indicator_of_notMem hz]; simp
      _ = ENNReal.ofReal (c r) * ∫⁻ z in Icc (y-2*R) (y+2*R), f z := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Icc]
      _ ≤ ENNReal.ofReal (c r) * (ENNReal.ofReal (2*(2*R)) * maximal1 F y) := by
          gcongr; exact l04_max F y (2*R) (by positivity)
      _ = ENNReal.ofReal (16*A*(1/2:ℝ)^r) * maximal1 F y := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by simp only [c]; positivity)]
          congr 2
          simp only [c, R]
          field_simp
          have h14 : (1/4:ℝ)^r = (1/2)^r * (1/2)^r := by rw [← mul_pow]; norm_num
          have h2 : (2:ℝ)^r*(1/2)^r = 1 := by rw [← mul_pow]; norm_num
          rw [h14]
          linear_combination (16*A*(1/2:ℝ)^r) * h2
  calc ENNReal.ofReal ‖convolution K F x‖
      ≤ ∫⁻ z, ENNReal.ofReal ‖K (x - z)‖ * f z := by
        unfold convolution
        rw [ofReal_norm]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        congr 1; ext z
        rw [enorm_mul, ← ofReal_norm, ← ofReal_norm]
    _ ≤ ∫⁻ z, ∑' r, (S r).indicator (fun _ ↦ ENNReal.ofReal (c r)) z * f z := by
        apply lintegral_mono
        intro z
        dsimp only
        rw [ENNReal.tsum_mul_right]
        gcongr
        exact hKpt z
    _ = ∑' r, ∫⁻ z, (S r).indicator (fun _ ↦ ENNReal.ofReal (c r)) z * f z := by
        apply lintegral_tsum
        intro r
        exact ((measurable_const.indicator (hSm r)).mul hfm).aemeasurable
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (16*A*(1/2:ℝ)^r) * maximal1 F y := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (32*A) * maximal1 F y := by
        rw [ENNReal.tsum_mul_right]
        congr 1
        have hs : Summable (fun r : ℕ ↦ 16*A*(1/2:ℝ)^r) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) hs]
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num; ring

lemma l05_fourier1_eq (f : ℝ → ℂ) (ξ : ℝ) : fourier1 f ξ = 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold fourier1 character
  congr 1; ext y; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

lemma l05_u_summable : Summable (fun n : ℕ ↦ 1/(((n:ℝ)+1)*((n:ℝ)+2))) := by
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((N:ℝ)+1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  refine summable_of_sum_range_le (c := 1) (fun n ↦ by positivity) (fun N ↦ ?_)
  rw [hsum]; have : (0:ℝ) ≤ 1/((N:ℝ)+1) := by positivity
  linarith

/-- Lattice sum of the decay `(1+|t-n|)^{-40}` over distinct integers is uniformly bounded. -/
lemma l05_lattice : ∃ M > 0, ∀ (t : ℝ) (T : Finset ℤ),
    ∑ n ∈ T, (1+|t-n|)^(-40:ℤ) ≤ M := by
  set g : ℤ → ℝ := fun j ↦ 1/((|(j:ℝ)|+1)*(|(j:ℝ)|+2))
  have hg : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine l05_u_summable.congr (fun n ↦ ?_)
      simp only [g, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine l05_u_summable.congr (fun n ↦ ?_)
      simp only [g, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ by simp only [g]; positivity
  refine ⟨8 * ∑' j, g j + 1, by positivity, ?_⟩
  intro t T
  set m := ⌊t⌋
  have hθ0 : 0 ≤ t - m := by linarith [Int.floor_le t]
  have hθ1 : t - m < 1 := by linarith [Int.lt_floor_add_one t]
  have hpt : ∀ n : ℤ, (1+|t-n|)^(-40:ℤ) ≤ 8 * g (n - m) := by
    intro n
    set j : ℤ := n - m
    have htn : t - n = (t - m) - j := by simp only [j]; push_cast; ring
    have hkey : (|(j:ℝ)|+1)/2 ≤ 1 + |t - n| := by
      rw [htn]
      rcases lt_trichotomy j 0 with hj | hj | hj
      · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
      · rw [hj]; simp only [Int.cast_zero, abs_zero, sub_zero]
        linarith [abs_nonneg (t - m)]
      · have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
        rw [abs_of_pos (by linarith)]
        have : |t - m - j| ≥ j - 1 := by
          rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        linarith
    have h1 : 1 ≤ 1 + |t - n| := by linarith [abs_nonneg (t-n)]
    have ha := abs_nonneg (j:ℝ)
    calc (1+|t-n|)^(-40:ℤ) ≤ (1+|t-n|)^(-2:ℤ) :=
          zpow_le_zpow_right₀ h1 (by norm_num)
      _ = 1 / (1+|t-n|)^2 := by rw [zpow_neg]; norm_num
      _ ≤ 1 / ((|(j:ℝ)|+1)*(|(j:ℝ)|+2)/8) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
      _ = 8 * g j := by simp only [g]; field_simp
  calc ∑ n ∈ T, (1+|t-n|)^(-40:ℤ) ≤ ∑ n ∈ T, 8 * g (n - m) := Finset.sum_le_sum (fun n _ ↦ hpt n)
    _ = 8 * ∑ n ∈ T, g (n - m) := by rw [Finset.mul_sum]
    _ ≤ 8 * ∑' n, g (n - m) := by
        gcongr
        exact ((Equiv.subRight m).summable_iff.2 hg).sum_le_tsum T (fun n _ ↦ hg0 _)
    _ = 8 * ∑' j, g j := by
        congr 1; exact (Equiv.subRight m).tsum_eq g
    _ ≤ _ := by linarith

lemma l05_decay_int (c h : ℝ) (hh : 0 < h) :
    Integrable (fun x : ℝ ↦ (1+|x-c|/h)^(-40:ℤ)) ∧
    ∫ x, (1+|x-c|/h)^(-40:ℤ) = h * ∫ u : ℝ, (1+|u|)^(-40:ℤ) := by
  have hw : Integrable (fun u : ℝ ↦ (1+|u|)^(-40:ℤ)) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 40) (by simp)
    refine this.congr (Eventually.of_forall fun u ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [show (-(40:ℝ)) = ((-40:ℤ):ℝ) by norm_num, Real.rpow_intCast]
  have e : (fun x : ℝ ↦ (1+|x-c|/h)^(-40:ℤ)) =
      fun x ↦ (fun u : ℝ ↦ (1+|u|)^(-40:ℤ)) (h⁻¹ * (x - c)) := by
    ext x; congr 2; rw [abs_mul, abs_inv, abs_of_pos hh, div_eq_inv_mul]
  rw [e]
  refine ⟨(hw.comp_mul_left' (inv_ne_zero hh.ne')).comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun x ↦ (fun u : ℝ ↦ (1+|u|)^(-40:ℤ)) (h⁻¹ * x)) c,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ (1+|u|)^(-40:ℤ)) h⁻¹, inv_inv, abs_of_pos hh,
    smul_eq_mul]

lemma l05_disj (c h h' u : ℝ) (hc : 512 ≤ c) (hh : 0 < h) (hh' : 32*h ≤ h')
    (h1 : |u + c/h| < 2/h) (h2 : |u + c/h'| < 2/h') : False := by
  have hh'0 : 0 < h' := by linarith
  rw [abs_lt] at h1 h2
  have a1 : (c-2)/h < -u := by
    have : (c-2)/h = c/h - 2/h := by ring
    linarith [h1.2]
  have a2 : -u < (c+2)/h' := by
    have : (c+2)/h' = c/h' + 2/h' := by ring
    linarith [h2.1]
  have a3 : (c+2)/h' ≤ (c+2)/(32*h) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity) hh'
  have a4 : (c+2)/(32*h) < (c-2)/h := by
    rw [div_lt_div_iff₀ (by positivity) hh]; nlinarith
  linarith

lemma l05_pow2_sep (k k' : ℤ) (hmod : k % 5 = k' % 5) (hlt : k < k') :
    32 * pow2 k ≤ pow2 k' := by
  have h5 : 5 ≤ k' - k := by omega
  have : pow2 k' = pow2 k * pow2 (k' - k) := by
    unfold pow2; rw [← zpow_add₀ (by norm_num)]; ring_nf
  rw [this]
  have hge : 32 ≤ pow2 (k'-k) := by
    unfold pow2
    calc (32:ℝ) = 2^(5:ℤ) := by norm_num
      _ ≤ 2^(k'-k) := zpow_le_zpow_right₀ (by norm_num) h5
  nlinarith [pow2_pos k]

lemma l05_cell_ext (I J : Cell) (h1 : I.k = J.k) (h2 : I.index = J.index) (h3 : I.grid = J.grid) :
    I = J := by
  cases I; cases J; simp_all

lemma l05_cell_eq_of_mem (I J : Cell) (hk : I.k = J.k) (hg : I.grid = J.grid) (x : ℝ)
    (hI : x ∈ I.set) (hJ : x ∈ J.set) : I = J := by
  obtain ⟨k, n, r⟩ := I
  obtain ⟨k', n', r'⟩ := J
  simp only at hk hg
  subst hk hg
  have := Cell.index_unique k r x n n' hI hJ
  subst this; rfl

lemma l05_tile_ext (p p' : Tile) (h1 : p.I = p'.I) (h2 : p.omega = p'.omega)
    (h3 : p.coarse = p'.coarse) (h4 : p.band = p'.band) : p = p' := by
  cases p; cases p'; simp_all

lemma l05_expand {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x ↦ conj (f i x) * f j x)) :
    ∫ x, ‖∑ i ∈ s, f i x‖^2 = ∑ i ∈ s, ∑ j ∈ s, (∫ x, conj (f i x) * f j x).re := by
  have pt : ∀ x, ‖∑ i ∈ s, f i x‖^2 = ∑ i ∈ s, ∑ j ∈ s, (conj (f i x) * f j x).re := by
    intro x
    have h := Complex.conj_mul' (∑ i ∈ s, f i x)
    rw [map_sum, Finset.sum_mul_sum] at h
    have h' := congrArg Complex.re h
    rw [Complex.re_sum] at h'
    simp only [Complex.re_sum] at h'
    rw [h']
    norm_cast
  have hre : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x ↦ (conj (f i x) * f j x).re) :=
    fun i hi j hj ↦ (hint i hi j hj).re
  rw [integral_congr_ae (Eventually.of_forall pt)]
  rw [integral_finsetSum _ (fun i hi ↦ integrable_finsetSum _ (fun j hj ↦ hre i hi j hj))]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [integral_finsetSum _ (fun j hj ↦ hre i hi j hj)]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  exact integral_re (hint i hi j hj)

lemma l05_regroup {ι : Type*} (s : Finset ι) (κ : ι → ℤ) (F : ι → ι → ℝ)
    (hF : ∀ i ∈ s, ∀ j ∈ s, κ i ≠ κ j → F i j = 0) :
    ∑ i ∈ s, ∑ j ∈ s, F i j =
      ∑ k ∈ s.image κ, ∑ i ∈ s.filter (fun i ↦ κ i = k), ∑ j ∈ s.filter (fun j ↦ κ j = k), F i j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun i hi ↦ Finset.mem_image_of_mem κ hi)]
  refine Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun i hi ↦ ?_))
  rw [Finset.mem_filter] at hi
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  split_ifs with hjk
  · rfl
  · exact hF i hi.1 j hj (by rw [hi.2]; exact fun h ↦ hjk h.symm)

lemma l05_pair_int (φ : Tile → SchwartzMap ℝ ℂ) (b : Tile → ℂ) (p p' : Tile) :
    Integrable (fun x ↦ conj (b p * φ p x) * (b p' * φ p' x)) := by
  refine ((φ p').integrable.const_mul (b p')).bdd_mul (c := ‖b p‖ * ‖(φ p).toBoundedContinuousFunction‖)
    ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.continuous_conj.comp (continuous_const.mul (φ p).continuous)).aestronglyMeasurable
  · rw [Complex.norm_conj, norm_mul]
    gcongr
    exact (φ p).toBoundedContinuousFunction.norm_coe_le_norm x

lemma l06_char_tg (ξ : ℝ) : (fun x : ℝ ↦ character (ξ*x)).HasTemperateGrowth := by
  unfold character
  have h1 : (fun x : ℝ ↦ 2*Real.pi*(ξ*x)).HasTemperateGrowth := by fun_prop
  have := Complex.hasTemperateGrowth_exp_mul_I.comp h1
  convert this using 2 with x
  simp [Function.comp_apply]

/-- Modulation of a Schwartz function. -/
def l06_mod (ξ : ℝ) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ character (ξ*x)) f

lemma l06_mod_apply (ξ : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    l06_mod ξ f x = character (ξ*x) * f x := by
  rw [l06_mod, SchwartzMap.smulLeftCLM_apply_apply (l06_char_tg ξ), smul_eq_mul]

lemma l06_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SchwartzMap ℝ ℂ) (x : ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simp

lemma l06_floor_two (u : ℝ) : 2*⌊u⌋ ≤ ⌊2*u⌋ ∧ ⌊2*u⌋ ≤ 2*⌊u⌋ + 1 := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  constructor
  · apply Int.le_floor.2; push_cast; linarith
  · have : ⌊2*u⌋ < 2*⌊u⌋ + 2 := by
      apply Int.floor_lt.2; push_cast; linarith
    omega

lemma l06_interval (D : ℤ → ℤ) (h1 : ∀ k, 2 * D k - 1 ≤ D (k+1)) (h2 : ∀ k, D (k+1) ≤ 2 * D k + 1)
    (o : ℤ) (ho1 : -1 ≤ o) (ho2 : o ≤ 1) (a b k : ℤ) (hak : a ≤ k) (hkb : k ≤ b)
    (ha : D a = o) (hb : D b = o) : D k = o := by
  have up : ∀ Q : ℤ → Prop, (∀ m, Q (D m) → Q (D (m+1))) → ∀ j, Q (D j) → ∀ m, j ≤ m → Q (D m) := by
    intro Q hstep j hj m hm
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = j + n := ⟨(m-j).toNat, by omega⟩
    clear hm
    induction n with
    | zero => simpa using hj
    | succ n ih =>
      have := hstep (j+n) ih
      rwa [show j + ((n+1 : ℕ) : ℤ) = j + n + 1 by push_cast; ring]
  have pos : ∀ j, 1 ≤ D j → ∀ m, j ≤ m → 1 ≤ D m :=
    up (fun d ↦ 1 ≤ d) (fun m h ↦ by have := h1 m; omega)
  have neg : ∀ j, D j ≤ -1 → ∀ m, j ≤ m → D m ≤ -1 :=
    up (fun d ↦ d ≤ -1) (fun m h ↦ by have := h2 m; omega)
  have big : ∀ j, 2 ≤ D j → ∀ m, j ≤ m → 2 ≤ D m :=
    up (fun d ↦ 2 ≤ d) (fun m h ↦ by have := h1 m; omega)
  have small : ∀ j, D j ≤ -2 → ∀ m, j ≤ m → D m ≤ -2 :=
    up (fun d ↦ d ≤ -2) (fun m h ↦ by have := h2 m; omega)
  by_contra hne
  rcases (show D k ≤ -2 ∨ D k = -1 ∨ D k = 0 ∨ D k = 1 ∨ 2 ≤ D k by omega) with h|h|h|h|h
  · have := small k h b hkb; omega
  · have := neg k (by omega) b hkb; omega
  · rcases (show o = 1 ∨ o = -1 by omega) with ho|ho
    · have := pos a (by omega) k hak; omega
    · have := neg a (by omega) k hak; omega
  · have := pos k (by omega) b hkb; omega
  · have := big k h b hkb; omega

lemma l06_cellAt0_index (j : ℤ) (y : ℝ) : (cellAt 0 j y).index = ⌊y / pow2 j⌋ := by
  simp [cellAt]

lemma l06_pow2_neg_succ (k : ℤ) : pow2 (-(k+1)) = pow2 (-k) / 2 := by
  unfold pow2
  rw [show -(k+1) = -k + (-1) by ring, zpow_add₀ two_ne_zero]
  norm_num; ring

/-- The index difference used for the neighbour-scale interval property. -/
def l06_D (η ξ : ℝ) (k : ℤ) : ℤ := ⌊η / pow2 (-k)⌋ - ⌊ξ / pow2 (-k)⌋

lemma l06_D_step (η ξ : ℝ) (k : ℤ) :
    2 * l06_D η ξ k - 1 ≤ l06_D η ξ (k+1) ∧ l06_D η ξ (k+1) ≤ 2 * l06_D η ξ k + 1 := by
  have e : ∀ y : ℝ, y / pow2 (-(k+1)) = 2 * (y / pow2 (-k)) := by
    intro y; rw [l06_pow2_neg_succ]; have := pow2_pos (-k); field_simp
  unfold l06_D
  rw [e, e]
  have a := l06_floor_two (η / pow2 (-k))
  have b := l06_floor_two (ξ / pow2 (-k))
  constructor <;> omega

lemma l06_tt_sub {P S : Finset Tile} {q : Top} (hT : IsTwoTree P q) (hS : S ⊆ P) :
    IsTwoTree S q :=
  ⟨fun p hp ↦ hT.1 p (hS hp), fun p hp ↦ hT.2 p (hS hp)⟩

/-- Frequency offset of a tile relative to the top frequency. -/
def l06_off (q : Top) (p : Tile) : ℤ := p.omega.index - (cellAt 0 p.omega.k q.freq).index

lemma l06_theta : ∃ θ : ℝ → ℂ, smoothCompact θ (Ioo (-8192) 8192) ∧
    (∀ u ∈ Icc (-4096:ℝ) 4096, θ u = 1) ∧ Continuous (inverse1 θ) ∧
    ∃ B > 0, ∀ u, ‖inverse1 θ u‖ ≤ B*(1+|u|)^(-2:ℤ) := by
  let f : ContDiffBump (0:ℝ) := ⟨4096, 8000, by norm_num, by norm_num⟩
  set θ : ℝ → ℂ := fun u ↦ ((f u : ℝ) : ℂ) with hθdef
  have hcs : HasCompactSupport θ := f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hts : tsupport θ ⊆ Ioo (-8192) 8192 := by
    refine (tsupport_comp_subset Complex.ofReal_zero f).trans ?_
    rw [f.tsupport_eq]
    intro u hu
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu
    have : f.rOut = 8000 := rfl
    rw [this] at hu
    rw [abs_le] at hu
    constructor <;> linarith [hu.1, hu.2]
  set θs : SchwartzMap ℝ ℂ := hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff)
  have hθs : (θs : ℝ → ℂ) = θ := rfl
  set g : SchwartzMap ℝ ℂ := 𝓕⁻ θs
  have hinv : inverse1 θ = (g : ℝ → ℂ) := by
    ext z
    rw [SchwartzMap.fourierInv_coe, hθs, w08_inv_real]
    rfl
  refine ⟨θ, ⟨fun r ↦ Complex.ofRealCLM.contDiff.comp f.contDiff, hcs, hts⟩, ?_, ?_, ?_⟩
  · intro u hu
    have : f u = 1 := by
      apply f.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by have := hu.1; show -(4096:ℝ) ≤ u; linarith, hu.2⟩
    simp [θ, this]
  · rw [hinv]; exact g.continuous
  · set B0 := 2 ^ (2,0).1 * (Finset.Iic ((2:ℕ),(0:ℕ))).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
    have hB0 : 0 ≤ B0 := by positivity
    refine ⟨B0 + 1, by linarith, fun u ↦ ?_⟩
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2,0)) (k := 2) (n := 0)
      le_rfl le_rfl g u
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [hinv]
    have hpos : 0 < (1+|u|)^2 := by positivity
    have e : (1+|u|)^(-2:ℤ) = 1/(1+|u|)^2 := by rw [zpow_neg]; norm_num
    rw [e, ← div_eq_mul_one_div, le_div_iff₀ hpos]
    have : 0 ≤ ‖g u‖ * (1+|u|)^2 := by positivity
    nlinarith

lemma l06_fourier_mod (f : SchwartzMap ℝ ℂ) (ξ ζ : ℝ) :
    fourier1 (l06_mod (-ξ) f) ζ = fourier1 f (ζ + ξ) := by
  unfold fourier1
  congr 1; ext y
  rw [l06_mod_apply, show -y*(ζ+ξ) = -ξ*y + -y*ζ by ring, character_add]
  ring

lemma l06_fourier_sum {ι : Type*} (s : Finset ι) (cf : ι → ℂ) (g : ι → SchwartzMap ℝ ℂ) (ζ : ℝ) :
    fourier1 (⇑(∑ i ∈ s, cf i • g i)) ζ = ∑ i ∈ s, cf i * fourier1 (g i) ζ := by
  unfold fourier1
  have hint : ∀ i ∈ s, Integrable (fun y ↦ cf i * (g i y * character (-y*ζ))) := by
    intro i _
    refine Integrable.const_mul ?_ _
    refine (g i).integrable.mul_bdd (c := 1) ?_ (Eventually.of_forall fun y ↦ by rw [norm_character])
    exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  calc ∫ y, (∑ i ∈ s, cf i • g i) y * character (-y*ζ)
      = ∫ y, ∑ i ∈ s, cf i * (g i y * character (-y*ζ)) := by
        congr 1; ext y
        rw [l06_sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        simp only [smul_apply, smul_eq_mul]; ring
    _ = ∑ i ∈ s, ∫ y, cf i * (g i y * character (-y*ζ)) := integral_finsetSum _ hint
    _ = _ := Finset.sum_congr rfl (fun i _ ↦ integral_const_mul _ _)

lemma l06_kernel {θ : ℝ → ℂ} (hθc : Continuous (inverse1 θ)) {B : ℝ}
    (hθB : ∀ u, ‖inverse1 θ u‖ ≤ B*(1+|u|)^(-2:ℤ)) (h : ℝ) (hh : 0 < h) :
    Continuous (dilation h (inverse1 θ)) ∧
    ∀ z, ‖dilation h (inverse1 θ) z‖ ≤ B*h⁻¹*(1+|z|/h)^(-2:ℤ) := by
  refine ⟨continuous_const.mul (hθc.comp (continuous_id.div_const h)), fun z ↦ ?_⟩
  unfold dilation
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have := hθB (z/h)
  rw [abs_div, abs_of_pos hh] at this
  have hi := inv_pos.2 hh
  calc h⁻¹ * ‖inverse1 θ (z/h)‖ ≤ h⁻¹ * (B*(1+|z|/h)^(-2:ℤ)) := by gcongr
    _ = _ := by ring

lemma l06_kernel_bdd {θ : ℝ → ℂ} {B : ℝ} (hB : 0 < B) (h : ℝ) (hh : 0 < h) (z : ℝ)
    (hk : ‖dilation h (inverse1 θ) z‖ ≤ B*h⁻¹*(1+|z|/h)^(-2:ℤ)) :
    ‖dilation h (inverse1 θ) z‖ ≤ B*h⁻¹ := by
  refine hk.trans ?_
  have h1 : (1+|z|/h)^(-2:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by
    have : 0 ≤ |z|/h := by positivity
    linarith) (by norm_num)
  have : 0 ≤ B*h⁻¹ := by positivity
  nlinarith

lemma l06_conv_sub (K1 K2 : ℝ → ℂ) (hK1 : Continuous K1) (hK2 : Continuous K2) (M1 M2 : ℝ)
    (hb1 : ∀ z, ‖K1 z‖ ≤ M1) (hb2 : ∀ z, ‖K2 z‖ ≤ M2) (G : SchwartzMap ℝ ℂ) (x : ℝ) :
    convolution (fun z ↦ K1 z - K2 z) G x = convolution K1 G x - convolution K2 G x := by
  unfold convolution
  rw [← integral_sub]
  · congr 1; ext y; ring
  · exact G.integrable.bdd_mul (hK1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hb1 _)
  · exact G.integrable.bdd_mul (hK2.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hb2 _)

lemma l06_max_mod (ξ : ℝ) (f : SchwartzMap ℝ ℂ) : maximal1 (l06_mod ξ f) = maximal1 f := by
  funext y
  unfold maximal1
  simp only [l06_mod_apply, norm_mul, norm_character, one_mul]

lemma l06_char_zero : character 0 = 1 := by simp [character]

/-- Class index (residue of the scale mod 5, frequency offset) of a tile. -/
def l06_v0 (q : Top) (p : Tile) : Fin 15 :=
  ⟨(p.I.k % 5 + 5 * (l06_off q p + 1)).toNat % 15, Nat.mod_lt _ (by norm_num)⟩

def l06_cls (P : Finset Tile) (q : Top) (v : Fin 15) : Finset Tile :=
  P.filter (fun p ↦ l06_v0 q p = v)

def whitneyCells (P : Finset Tile) (r : Fin 3) : Set Cell :=
  {J | J.grid = r ∧ (∀ p ∈ P, ¬ p.I.set ⊆ J.dilate 3) ∧
    ∀ K : Cell, J.childOf K → ∃ p ∈ P, p.I.set ⊆ K.dilate 3}

lemma l07_cell_ext (I J : Cell) (h1 : I.k = J.k) (h2 : I.index = J.index) (h3 : I.grid = J.grid) :
    I = J := by
  cases I; cases J; simp_all

lemma l07_cell_eq_of_mem (I J : Cell) (hk : I.k = J.k) (hg : I.grid = J.grid) (x : ℝ)
    (hI : x ∈ I.set) (hJ : x ∈ J.set) : I = J := by
  obtain ⟨k, n, r⟩ := I
  obtain ⟨k', n', r'⟩ := J
  simp only at hk hg
  subst hk hg
  have := Cell.index_unique k r x n n' hI hJ
  subst this; rfl

lemma l07_tile_ext (p p' : Tile) (h1 : p.I = p'.I) (h2 : p.omega = p'.omega)
    (h3 : p.coarse = p'.coarse) (h4 : p.band = p'.band) : p = p' := by
  cases p; cases p'; simp_all

lemma l07_len_pos (I : Cell) : 0 < I.length := pow2_pos _

lemma l07_mem_cellAt (r : Fin 3) (k : ℤ) (x : ℝ) : x ∈ (cellAt r k x).set := by
  have h : cellAt r k x = Cell.mk k ⌊x / pow2 k - (-1 : ℝ) ^ k * (r : ℕ) / 3⌋ r := rfl
  rw [h, Cell.mem_set_iff, ← neg_one_zpow_eq_gridSign]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma l07_center_mem (I : Cell) : I.center ∈ I.set := by
  have := l07_len_pos I
  simp only [Cell.center, Cell.set, mem_Ico]; constructor <;> linarith

lemma l07_len_le {I J : Cell} (h : I.set ⊆ J.set) : I.length ≤ J.length := by
  have hI := l07_len_pos I
  have := (Ico_subset_Ico_iff (by linarith : I.left < I.left + I.length)).1 h
  linarith [this.1, this.2]

lemma l07_dilate3 (J : Cell) : J.dilate 3 = Ico (J.left - J.length) (J.left + 2*J.length) := by
  simp only [Cell.dilate, Cell.center]; congr 1 <;> ring

/-- Nested cells (same grid) have nested threefold dilates. -/
lemma l07_dilate3_mono {I J : Cell} (h : I.set ⊆ J.set) : I.dilate 3 ⊆ J.dilate 3 := by
  have hI := l07_len_pos I
  have := (Ico_subset_Ico_iff (by linarith : I.left < I.left + I.length)).1 h
  have hl := l07_len_le h
  rw [l07_dilate3, l07_dilate3]
  exact Ico_subset_Ico (by linarith [this.1]) (by linarith [this.2])

lemma l07_subset_nested {I J : Cell} (hg : I.grid = J.grid) (hk : I.k ≤ J.k) (x : ℝ)
    (hxI : x ∈ I.set) (hxJ : x ∈ J.set) : I.set ⊆ J.set := by
  rcases Cell.nested_aux I J hg hk with h | h
  · exact absurd (h.le_bot ⟨hxI, hxJ⟩) (by simp)
  · exact h

lemma l07_k_le_of_len_le {I J : Cell} (h : I.length ≤ J.length) : I.k ≤ J.k := by
  by_contra hc
  push Not at hc
  have : J.length < I.length := by
    unfold Cell.length pow2; exact zpow_lt_zpow_right₀ (by norm_num) hc
  linarith

/-- distance from a point to the cell `J`. -/
def l07_rho (J : Cell) (c : ℝ) : ℝ := max (max (J.left - c) (c - (J.left + J.length))) 0

lemma l07_rho_nonneg (J : Cell) (c : ℝ) : 0 ≤ l07_rho J c := le_max_right _ _

lemma l07_rho_le (J : Cell) (c x : ℝ) (hx : x ∈ J.set) : l07_rho J c ≤ |x - c| := by
  simp only [Cell.set, mem_Ico] at hx
  unfold l07_rho
  refine max_le (max_le ?_ ?_) (abs_nonneg _)
  · exact le_trans (by linarith : J.left - c ≤ x - c) (le_abs_self _)
  · exact le_trans (by linarith : c - (J.left + J.length) ≤ -(x - c)) (neg_le_abs _)

lemma l07_le_rho (J : Cell) (c x : ℝ) (hx : x ∈ J.set) : |x - c| ≤ l07_rho J c + J.length := by
  simp only [Cell.set, mem_Ico] at hx
  unfold l07_rho
  rw [abs_le]
  constructor
  · linarith [le_max_left (max (J.left - c) (c - (J.left + J.length))) 0,
      le_max_right (J.left - c) (c - (J.left + J.length))]
  · linarith [le_max_left (max (J.left - c) (c - (J.left + J.length))) 0,
      le_max_left (J.left - c) (c - (J.left + J.length))]

lemma l07_rho_lip (J : Cell) (c c' : ℝ) : l07_rho J c' - |c - c'| ≤ l07_rho J c := by
  unfold l07_rho
  have h1 := le_abs_self (c - c')
  have h2 := neg_abs_le (c - c')
  rcases le_total (max (J.left - c') (c' - (J.left + J.length))) 0 with h | h
  · rw [max_eq_right h]; linarith [le_max_right (max (J.left - c) (c - (J.left + J.length))) 0,
      abs_nonneg (c - c')]
  · rw [max_eq_left h]
    rcases le_total (J.left - c') (c' - (J.left + J.length)) with h' | h'
    · rw [max_eq_right h']
      linarith [le_max_left (max (J.left - c) (c - (J.left + J.length))) 0,
        le_max_right (J.left - c) (c - (J.left + J.length))]
    · rw [max_eq_left h']
      linarith [le_max_left (max (J.left - c) (c - (J.left + J.length))) 0,
        le_max_left (J.left - c) (c - (J.left + J.length))]

lemma l07_Ico_len {a b c d : ℝ} (hab : a < b) (h : Ico a b ⊆ Ico c d) : b - a ≤ d - c := by
  have := (Ico_subset_Ico_iff hab).1 h; linarith [this.1, this.2]

lemma l07_parent (J : Cell) : ∃ K : Cell, J.childOf K := by
  obtain ⟨m, hm⟩ := Cell.exists_parent J.k J.index J.grid
  exact ⟨⟨J.k+1, m, J.grid⟩, rfl, rfl, hm⟩

lemma l07_disj_aux {P : Finset Tile} {r : Fin 3} {J1 J2 : Cell}
    (h1 : J1 ∈ whitneyCells P r) (h2 : J2 ∈ whitneyCells P r) (hk : J1.k ≤ J2.k)
    (hne : J1 ≠ J2) : Disjoint J1.set J2.set := by
  have hg : J1.grid = J2.grid := by rw [h1.1, h2.1]
  rcases Cell.nested_aux J1 J2 hg hk with h | hsub
  · exact h
  · exfalso
    have hx : J1.left ∈ J1.set := by
      have := l07_len_pos J1; simp only [Cell.set, mem_Ico]; constructor <;> linarith
    rcases eq_or_lt_of_le hk with heq | hlt
    · exact hne (l07_cell_eq_of_mem _ _ heq hg _ hx (hsub hx))
    · obtain ⟨K, hK⟩ := l07_parent J1
      obtain ⟨p, hp, hpK⟩ := h1.2.2 K hK
      have hKJ : K.set ⊆ J2.set :=
        l07_subset_nested (by rw [← hK.1, hg]) (by rw [← hK.2.1]; omega) _ (hK.2.2 hx) (hsub hx)
      exact h2.2.1 p hp (hpK.trans (l07_dilate3_mono hKJ))

lemma l07_disjoint (P : Finset Tile) (r : Fin 3) :
    (whitneyCells P r).PairwiseDisjoint Cell.set := by
  intro J1 h1 J2 h2 hne
  rcases le_total J1.k J2.k with hk | hk
  · exact l07_disj_aux h1 h2 hk hne
  · exact (l07_disj_aux h2 h1 hk (Ne.symm hne)).symm

lemma l07_cover (P : Finset Tile) (r : Fin 3) (hP : P.Nonempty) :
    (⋃ J ∈ whitneyCells P r, J.set) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, exists_prop]
  set good : ℤ → Prop := fun k ↦ ∀ p ∈ P, ¬ p.I.set ⊆ (cellAt r k x).dilate 3
  have hbig : ∀ (C : Cell), x ∈ C.set → Ico (x - C.length) (x + C.length) ⊆ C.dilate 3 := by
    intro C hC
    simp only [Cell.set, mem_Ico] at hC
    rw [l07_dilate3]; exact Ico_subset_Ico (by linarith) (by linarith)
  obtain ⟨p0, hp0⟩ := hP
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, good z → z ≤ b := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|x - p0.I.left| + p0.I.length) (by norm_num : (1:ℝ) < 2)
    refine ⟨n, fun z hz ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    apply hz p0 hp0
    refine Subset.trans ?_ (hbig _ (l07_mem_cellAt r z x))
    have hz' : (2:ℝ)^n ≤ (cellAt r z x).length := by
      show (2:ℝ)^n ≤ pow2 z
      unfold pow2; rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    simp only [Cell.set]
    have := l07_len_pos p0.I
    apply Ico_subset_Ico
    · linarith [neg_abs_le (x - p0.I.left), le_abs_self (x - p0.I.left)]
    · linarith [neg_abs_le (x - p0.I.left), le_abs_self (x - p0.I.left)]
  have hinh : ∃ z : ℤ, good z := by
    set k0 := (P.image (fun p ↦ p.I.k)).min' (by exact ⟨_, Finset.mem_image_of_mem _ hp0⟩)
    refine ⟨k0 - 2, fun p hp hsub ↦ ?_⟩
    have hk0 : k0 ≤ p.I.k := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have hlen := l07_Ico_len (by have := l07_len_pos p.I; linarith) (hsub.trans (by rw [l07_dilate3]))
    have e : (cellAt r (k0-2) x).length = pow2 (k0-2) := rfl
    rw [e] at hlen
    have h4 : 4 * pow2 (k0-2) ≤ p.I.length := by
      show 4 * pow2 (k0-2) ≤ pow2 p.I.k
      have : pow2 p.I.k = pow2 (k0-2) * pow2 (p.I.k - (k0-2)) := by
        unfold pow2; rw [← zpow_add₀ (by norm_num)]; ring_nf
      rw [this]
      have : (4:ℝ) ≤ pow2 (p.I.k - (k0-2)) := by
        unfold pow2
        calc (4:ℝ) = 2^(2:ℤ) := by norm_num
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith [pow2_pos (k0-2)]
    have := pow2_pos (k0-2)
    linarith
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
  refine ⟨cellAt r k x, ⟨rfl, hk, fun K hK ↦ ?_⟩, l07_mem_cellAt r k x⟩
  have hKeq : K = cellAt r (k+1) x :=
    l07_cell_eq_of_mem _ _ (by rw [← hK.2.1]; rfl) (by rw [← hK.1]; rfl) x
      (hK.2.2 (l07_mem_cellAt r k x)) (l07_mem_cellAt r (k+1) x)
  have hng : ¬ good (k+1) := fun h ↦ by have := hmax _ h; omega
  simp only [good, not_forall, not_not] at hng
  obtain ⟨p, hp, hsub⟩ := hng
  exact ⟨p, hp, by rw [hKeq]; exact hsub⟩

/-- The mass bound evaluated at an admissible tile `Q` and dilation `2^s`. -/
lemma l07_mass {p Q : Tile} {N : ℝ → ℝ} {G : Set ℝ} {μ : ℝ}
    (hm : mass p N G ≤ ENNReal.ofReal μ) (hle : p.le Q) (hg1 : Q.I.grid = p.I.grid)
    (hg2 : Q.coarse.grid = p.coarse.grid) (hk : Q.coarse.k = 14 - Q.I.k) (s : ℕ) :
    volume ({x | N x ∈ Q.coarse.set} ∩ G ∩ Q.I.dilate ((2:ℝ)^s)) ≤
      ENNReal.ofReal (μ * 2^(6*s) * Q.I.length) := by
  set V := volume ({x | N x ∈ Q.coarse.set} ∩ G ∩ Q.I.dilate ((2:ℝ)^s))
  have hL := l07_len_pos Q.I
  have hterm : ENNReal.ofReal ((2 : ℝ) ^ (-(5*(s : ℤ)))) * V /
      ENNReal.ofReal (((2:ℝ)^s) * Q.I.length) ≤ ENNReal.ofReal μ := by
    refine le_trans ?_ hm
    unfold mass
    exact le_iSup₂_of_le Q ⟨hle, hg1, hg2, hk⟩ (le_iSup_of_le s le_rfl)
  have hpos : ENNReal.ofReal (((2:ℝ)^s) * Q.I.length) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  rw [ENNReal.div_le_iff hpos ENNReal.ofReal_ne_top] at hterm
  have h1 : ENNReal.ofReal ((2:ℝ)^(5*s)) * ENNReal.ofReal ((2 : ℝ) ^ (-(5*(s : ℤ)))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show (2:ℝ)^(5*s) = (2:ℝ)^((5*s : ℕ) : ℤ) by rw [zpow_natCast], ← zpow_add₀ (by norm_num)]
    push_cast; simp
  calc V = ENNReal.ofReal ((2:ℝ)^(5*s)) * (ENNReal.ofReal ((2 : ℝ) ^ (-(5*(s : ℤ)))) * V) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal ((2:ℝ)^(5*s)) * (ENNReal.ofReal μ * ENNReal.ofReal (((2:ℝ)^s) * Q.I.length)) := by
        gcongr
    _ = ENNReal.ofReal (μ * 2^(6*s) * Q.I.length) := by
        rcases le_total 0 μ with hμ | hμ
        · rw [← ENNReal.ofReal_mul hμ, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [show 6*s = 5*s + s by ring, pow_add]; ring
        · rw [ENNReal.ofReal_of_nonpos hμ, zero_mul, mul_zero, ENNReal.ofReal_of_nonpos]
          have : 0 ≤ (2:ℝ)^(6*s) * Q.I.length := by positivity
          nlinarith

lemma l07_near_center (I : Cell) (y : ℝ) (hy : y ∈ I.set) : |y - I.center| ≤ I.length / 2 := by
  simp only [Cell.set, mem_Ico] at hy
  simp only [Cell.center]; rw [abs_le]; constructor <;> linarith

lemma l07_omega_dilate7 (I : Cell) : I.set ⊆ I.dilate 7 := by
  have := l07_len_pos I
  intro x hx
  simp only [Cell.set, mem_Ico] at hx
  simp only [Cell.dilate, Cell.center, mem_Ico]; constructor <;> linarith

lemma l07_pow2_succ (k : ℤ) : pow2 (k+1) = 2 * pow2 k := by
  have := pow2_sub_one (k+1); simp only [add_sub_cancel_right] at this; rw [this]; ring

lemma l07_pow2_add (k : ℤ) (n : ℕ) : pow2 (k+n) = 2^n * pow2 k := by
  unfold pow2; rw [zpow_add₀ (by norm_num), zpow_natCast]; ring

lemma l07_near {P : Finset Tile} {r : Fin 3} {J : Cell} (hJ : J ∈ whitneyCells P r) :
    ∃ p0 ∈ P, l07_rho J p0.I.center ≤ 3 * J.length ∧ p0.I.k ≤ J.k + 2 ∧
      ∀ x ∈ J.set, |x - p0.I.center| ≤ 4 * J.length := by
  obtain ⟨K, hK⟩ := l07_parent J
  obtain ⟨p0, hp0, hsub⟩ := hJ.2.2 K hK
  have hKl : K.length = 2 * J.length := by
    show pow2 K.k = 2 * pow2 J.k; rw [← hK.2.1]; exact l07_pow2_succ _
  have hL := l07_len_pos J
  have hJK := (Ico_subset_Ico_iff (by linarith : J.left < J.left + J.length)).1 hK.2.2
  rw [hKl] at hJK
  have hc0 := hsub (l07_center_mem p0.I)
  rw [l07_dilate3, hKl, mem_Ico] at hc0
  have hρ : l07_rho J p0.I.center ≤ 3 * J.length := by
    unfold l07_rho
    refine max_le (max_le ?_ ?_) (by linarith)
    · linarith [hJK.1, hJK.2, hc0.1]
    · linarith [hJK.1, hJK.2, hc0.2]
  refine ⟨p0, hp0, hρ, ?_, fun x hx ↦ ?_⟩
  · have hlen := l07_Ico_len (by have := l07_len_pos p0.I; linarith) (hsub.trans (by rw [l07_dilate3]))
    rw [hKl] at hlen
    by_contra hc
    push Not at hc
    have : 8 * J.length ≤ p0.I.length := by
      show 8 * pow2 J.k ≤ pow2 p0.I.k
      have h3 : pow2 (J.k + ((3:ℕ):ℤ)) ≤ pow2 p0.I.k := by
        unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      rw [l07_pow2_add] at h3; norm_num at h3; linarith
    linarith
  · have := l07_le_rho J p0.I.center x hx
    linarith

lemma l07_u_summable : Summable (fun n : ℕ ↦ 1/(((n:ℝ)+1)*((n:ℝ)+2))) := by
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1/(((i:ℝ)+1)*((i:ℝ)+2)) = 1 - 1/((N:ℝ)+1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  refine summable_of_sum_range_le (c := 1) (fun n ↦ by positivity) (fun N ↦ ?_)
  rw [hsum]; have : (0:ℝ) ≤ 1/((N:ℝ)+1) := by positivity
  linarith

/-- Lattice sum of `(1+|t-n|)^{-2}` over distinct integers is uniformly bounded. -/
lemma l07_lattice : ∃ M > 0, ∀ (t : ℝ) (T : Finset ℤ),
    ∑ n ∈ T, (1+|t-n|)^(-2:ℤ) ≤ M := by
  set g : ℤ → ℝ := fun j ↦ 1/((|(j:ℝ)|+1)*(|(j:ℝ)|+2))
  have hg : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine l07_u_summable.congr (fun n ↦ ?_)
      simp only [g, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine l07_u_summable.congr (fun n ↦ ?_)
      simp only [g, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ by simp only [g]; positivity
  refine ⟨8 * ∑' j, g j + 1, by positivity, ?_⟩
  intro t T
  set m := ⌊t⌋
  have hθ0 : 0 ≤ t - m := by linarith [Int.floor_le t]
  have hθ1 : t - m < 1 := by linarith [Int.lt_floor_add_one t]
  have hpt : ∀ n : ℤ, (1+|t-n|)^(-2:ℤ) ≤ 8 * g (n - m) := by
    intro n
    set j : ℤ := n - m
    have htn : t - n = (t - m) - j := by simp only [j]; push_cast; ring
    have hkey : (|(j:ℝ)|+1)/2 ≤ 1 + |t - n| := by
      rw [htn]
      rcases lt_trichotomy j 0 with hj | hj | hj
      · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
      · rw [hj]; simp only [Int.cast_zero, abs_zero, sub_zero]
        linarith [abs_nonneg (t - m)]
      · have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
        rw [abs_of_pos (by linarith)]
        have : |t - m - j| ≥ j - 1 := by
          rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        linarith
    have ha := abs_nonneg (j:ℝ)
    calc (1+|t-n|)^(-2:ℤ) = 1 / (1+|t-n|)^2 := by rw [zpow_neg]; norm_num
      _ ≤ 1 / ((|(j:ℝ)|+1)*(|(j:ℝ)|+2)/8) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
      _ = 8 * g j := by simp only [g]; field_simp
  calc ∑ n ∈ T, (1+|t-n|)^(-2:ℤ) ≤ ∑ n ∈ T, 8 * g (n - m) := Finset.sum_le_sum (fun n _ ↦ hpt n)
    _ = 8 * ∑ n ∈ T, g (n - m) := by rw [Finset.mul_sum]
    _ ≤ 8 * ∑' n, g (n - m) := by
        gcongr
        exact ((Equiv.subRight m).summable_iff.2 hg).sum_le_tsum T (fun n _ ↦ hg0 _)
    _ = 8 * ∑' j, g j := by
        congr 1; exact (Equiv.subRight m).tsum_eq g
    _ ≤ _ := by linarith

lemma l07_decay_int (c h : ℝ) (hh : 0 < h) :
    Integrable (fun x : ℝ ↦ (1+|x-c|/h)^(-2:ℤ)) ∧
    ∫ x, (1+|x-c|/h)^(-2:ℤ) = h * ∫ u : ℝ, (1+|u|)^(-2:ℤ) := by
  have hw : Integrable (fun u : ℝ ↦ (1+|u|)^(-2:ℤ)) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine this.congr (Eventually.of_forall fun u ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [show (-(2:ℝ)) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]
  have e : (fun x : ℝ ↦ (1+|x-c|/h)^(-2:ℤ)) =
      fun x ↦ (fun u : ℝ ↦ (1+|u|)^(-2:ℤ)) (h⁻¹ * (x - c)) := by
    ext x; congr 2; rw [abs_mul, abs_inv, abs_of_pos hh, div_eq_inv_mul]
  rw [e]
  refine ⟨(hw.comp_mul_left' (inv_ne_zero hh.ne')).comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun x ↦ (fun u : ℝ ↦ (1+|u|)^(-2:ℤ)) (h⁻¹ * x)) c,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ (1+|u|)^(-2:ℤ)) h⁻¹, inv_inv, abs_of_pos hh,
    smul_eq_mul]

lemma l07_choose_s (y : ℝ) (hy : 0 ≤ y) : ∃ s : ℕ, y < 2^s ∧ (2:ℝ)^s ≤ 1 + 2*y := by
  have hex : ∃ s : ℕ, y < 2^s := pow_unbounded_of_one_lt y (by norm_num)
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; norm_num; linarith
  · obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ y < 2^s := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hs, pow_succ]; linarith

/-- Small tiles near a good cell `J` would lie in `3J`. -/
lemma l07_sep_small {J : Cell} {p : Tile} (hgood : ¬ p.I.set ⊆ J.dilate 3)
    (hg : p.I.grid = J.grid) (hk : p.I.k ≤ J.k) : J.length ≤ l07_rho J p.I.center := by
  by_contra hlt
  push Not at hlt
  apply hgood
  set c := p.I.center
  have hL := l07_len_pos J
  have h1 : J.left - c < J.length :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt
  have h2 : c - (J.left + J.length) < J.length :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt
  set J' := cellAt J.grid J.k c
  have hcJ' : c ∈ J'.set := l07_mem_cellAt _ _ _
  have hsub : p.I.set ⊆ J'.set := l07_subset_nested hg hk c (l07_center_mem _) hcJ'
  refine hsub.trans ?_
  have e : J'.left - J.left = pow2 J.k * ((J'.index:ℝ) - J.index) :=
    Cell.left_sub_left J.k J'.index J.index J.grid
  have hJ'len : J'.length = J.length := rfl
  simp only [Cell.set, mem_Ico] at hcJ'
  rw [hJ'len] at hcJ'
  have hJl : J.length = pow2 J.k := rfl
  rw [← hJl] at e
  set m : ℤ := J'.index - J.index
  have em : ((J'.index:ℝ) - J.index) = (m:ℝ) := by simp only [m]; push_cast; ring
  rw [em] at e
  have hm1 : (m:ℝ) < 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hm2 : (-2:ℝ) < m := by
    by_contra hc; push Not at hc; nlinarith
  have hm1' : m ≤ 1 := by
    have : m < 2 := by exact_mod_cast hm1
    omega
  have hm2' : -1 ≤ m := by
    have : -2 < m := by exact_mod_cast hm2
    omega
  have hm1r : (m:ℝ) ≤ 1 := by exact_mod_cast hm1'
  have hm2r : (-1:ℝ) ≤ m := by exact_mod_cast hm2'
  rw [l07_dilate3]
  intro x hx
  simp only [Cell.set, mem_Ico, hJ'len] at hx
  constructor <;> nlinarith

lemma l07_zpow_neg_le (D h : ℝ) (n : ℕ) (hD : 0 < D) (hh : 0 < h) :
    (1 + D/h)^(-(n:ℤ)) ≤ (h/D)^n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
  linarith [div_pos hD hh]

lemma l07_scale_sum (K : Finset ℤ) (kJ kq : ℤ) (ρ : ℝ) (D : ℤ → ℝ) (hρ : 0 ≤ ρ)
    (hρ4 : ρ ≤ pow2 kq/2 + 4*pow2 kJ) (hK8 : ∀ k ∈ K, k ≤ kJ + 3) (hKq : ∀ k ∈ K, k ≤ kq)
    (hD0 : ∀ k ∈ K, 0 ≤ D k) (hDL : ∀ k ∈ K, k ≤ kJ → pow2 kJ ≤ D k)
    (hDρ : ∀ k ∈ K, ρ - pow2 kq/2 ≤ D k) :
    ∑ k ∈ K, pow2 k * (1 + D k/pow2 k)^(-32:ℤ) ≤
      1000 * pow2 kJ * ((1 + (ρ + pow2 kJ)/pow2 kq)^2)⁻¹ := by
  set L := pow2 kJ
  set Lq := pow2 kq
  have hL : 0 < L := pow2_pos _
  have hLq : 0 < Lq := pow2_pos _
  set Y := ((1 + (ρ + L)/Lq)^2)⁻¹
  have hY : 0 < Y := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ k ≤ kJ)]
  have hterm_le : ∀ k, 0 ≤ D k → pow2 k * (1 + D k/pow2 k)^(-32:ℤ) ≤ pow2 k := by
    intro k hk
    have := pow2_pos k
    have : (1 + D k/pow2 k)^(-32:ℤ) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by have := div_nonneg hk this.le; linarith) (by norm_num)
    nlinarith
  -- small scales
  have hsmall : ∑ k ∈ K.filter (fun k ↦ k ≤ kJ), pow2 k * (1 + D k/pow2 k)^(-32:ℤ) ≤ 25 * L * Y := by
    set R := max L (ρ - Lq/2)
    have hR : 0 < R := lt_of_lt_of_le hL (le_max_left _ _)
    set m := min kJ kq
    have hm : pow2 m ≤ L ∧ pow2 m ≤ Lq := by
      constructor <;> (unfold pow2; apply zpow_le_zpow_right₀ (by norm_num)) <;> omega
    set X := pow2 m / R
    have hX0 : 0 ≤ X := by have := pow2_pos m; positivity
    have hX1 : X ≤ 1 := by
      rw [div_le_one hR]; exact hm.1.trans (le_max_left _ _)
    have hbound : ∀ k ∈ K.filter (fun k ↦ k ≤ kJ),
        pow2 k * (1 + D k/pow2 k)^(-32:ℤ) ≤ pow2 k * X^2 := by
      intro k hk
      rw [Finset.mem_filter] at hk
      have hDR : R ≤ D k := max_le (hDL k hk.1 hk.2) (by linarith [hDρ k hk.1])
      have hp := pow2_pos k
      have hkm : k ≤ m := le_min hk.2 (hKq k hk.1)
      have hpm : pow2 k ≤ pow2 m := by unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) hkm
      have h1 := l07_zpow_neg_le (D k) (pow2 k) 32 (lt_of_lt_of_le hR hDR) hp
      push_cast at h1
      have h2 : pow2 k / D k ≤ X := by
        apply div_le_div₀ (pow2_pos m).le hpm hR hDR
      have h3 : (pow2 k / D k)^32 ≤ X^2 := by
        calc (pow2 k / D k)^32 ≤ X^32 := pow_le_pow_left₀ (div_nonneg hp.le (hR.trans_le hDR).le) h2 32
          _ ≤ X^2 := pow_le_pow_of_le_one hX0 hX1 (by norm_num)
      have := mul_le_mul_of_nonneg_left (h1.trans h3) hp.le
      exact this
    have hsum : ∑ k ∈ K.filter (fun k ↦ k ≤ kJ), pow2 k ≤ 2 * pow2 m :=
      sum_pow2_le_of_le _ m (fun k hk ↦ by
        rw [Finset.mem_filter] at hk; exact le_min hk.2 (hKq k hk.1))
    have hkey : X^2 * ((1 + (ρ + L)/Lq)^2) ≤ 12.25 := by
      have hρR : ρ ≤ R + Lq/2 := by linarith [le_max_right L (ρ - Lq/2)]
      have hLR : L ≤ R := le_max_left _ _
      have hA : X * (1 + (ρ + L)/Lq) ≤ 3.5 := by
        have e1 : X * (1 + (ρ + L)/Lq) ≤ X * (3/2 + 2*R/Lq) := by
          apply mul_le_mul_of_nonneg_left _ hX0
          have : (ρ + L)/Lq ≤ (2*R + Lq/2)/Lq := div_le_div_of_nonneg_right (by linarith) hLq.le
          have e : (2*R + Lq/2)/Lq = 1/2 + 2*R/Lq := by field_simp; ring
          linarith
        have e2 : X * (3/2 + 2*R/Lq) = 3/2 * X + 2 * (pow2 m / Lq) := by
          simp only [X]; field_simp
        have e3 : pow2 m / Lq ≤ 1 := by rw [div_le_one hLq]; exact hm.2
        linarith
      have hA0 : 0 ≤ X * (1 + (ρ + L)/Lq) := by positivity
      calc X^2 * ((1 + (ρ + L)/Lq)^2) = (X * (1 + (ρ + L)/Lq))^2 := by ring
        _ ≤ 3.5^2 := pow_le_pow_left₀ hA0 hA 2
        _ = 12.25 := by norm_num
    calc _ ≤ ∑ k ∈ K.filter (fun k ↦ k ≤ kJ), pow2 k * X^2 := Finset.sum_le_sum hbound
      _ = X^2 * ∑ k ∈ K.filter (fun k ↦ k ≤ kJ), pow2 k := by rw [Finset.mul_sum]; congr 1; ext; ring
      _ ≤ X^2 * (2 * pow2 m) := by gcongr
      _ ≤ 2 * L * (X^2) := by nlinarith [hm.1, sq_nonneg X]
      _ ≤ 25 * L * Y := by
          have hpos : 0 < (1 + (ρ + L)/Lq)^2 := by positivity
          simp only [Y]
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          nlinarith
  -- intermediate scales
  have hinter : ∑ k ∈ K.filter (fun k ↦ ¬ k ≤ kJ), pow2 k * (1 + D k/pow2 k)^(-32:ℤ) ≤ 676 * L * Y := by
    rcases (K.filter (fun k ↦ ¬ k ≤ kJ)).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty]; positivity
    obtain ⟨k0, hk0⟩ := hne
    rw [Finset.mem_filter] at hk0
    have hLLq : L ≤ Lq := by
      unfold L Lq pow2; apply zpow_le_zpow_right₀ (by norm_num); have := hKq k0 hk0.1; omega
    have hsum : ∑ k ∈ K.filter (fun k ↦ ¬ k ≤ kJ), pow2 k ≤ 2 * pow2 (kJ + 3) :=
      sum_pow2_le_of_le _ _ (fun k hk ↦ hK8 k (Finset.mem_filter.1 hk).1)
    have h8 : pow2 (kJ + 3) = 8 * L := by
      rw [show kJ + 3 = kJ + ((3:ℕ):ℤ) by norm_num, l07_pow2_add]; simp only [L]; norm_num
    have hYb : (1:ℝ)/42.25 ≤ Y := by
      have hb : 1 + (ρ + L)/Lq ≤ 6.5 := by
        have : (ρ + L)/Lq ≤ (Lq/2 + 5*L)/Lq := div_le_div_of_nonneg_right (by linarith) hLq.le
        have e : (Lq/2 + 5*L)/Lq = 1/2 + 5*(L/Lq) := by field_simp
        have : L/Lq ≤ 1 := by rw [div_le_one hLq]; exact hLLq
        linarith
      have h0 : 0 < 1 + (ρ + L)/Lq := by positivity
      simp only [Y]
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      nlinarith
    calc _ ≤ ∑ k ∈ K.filter (fun k ↦ ¬ k ≤ kJ), pow2 k :=
          Finset.sum_le_sum (fun k hk ↦ hterm_le k (hD0 k (Finset.mem_filter.1 hk).1))
      _ ≤ 16 * L := by linarith
      _ ≤ 676 * L * Y := by nlinarith
  have := mul_pos hL hY
  linarith

lemma l07_split_decay (u v : ℝ) (hv : 0 ≤ v) (huv : v ≤ u) :
    (1+u)^(-40:ℤ) ≤ (1+v)^(-38:ℤ) * (1+u)^(-2:ℤ) := by
  have hu : 0 < 1 + u := by linarith
  rw [show (-40:ℤ) = -38 + -2 by norm_num, zpow_add₀ hu.ne']
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [zpow_neg, zpow_neg, inv_le_inv₀ (by positivity) (by positivity)]
  exact zpow_le_zpow_left₀ (by norm_num) (by linarith : (0:ℝ) ≤ 1+v) (by linarith : 1+v ≤ 1+u)

lemma l07_sqrt_rpow (h : ℝ) (hh : 0 < h) : Real.sqrt h * h^(-(1/2:ℝ)) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]; norm_num

lemma l07_f_meas {φ : Tile → SchwartzMap ℝ ℂ} {a : Tile → ℝ → ℂ} {N : ℝ → ℝ} {g : ℝ → ℂ}
    (hN : Measurable N) (hg : Measurable g) (p : Tile) (hap : Measurable (a p)) :
    Measurable (fun x ↦ if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0) := by
  refine Measurable.ite (hN measurableSet_Ico) ?_ measurable_const
  exact ((hap.mul (φ p).continuous.measurable).mul hg).norm.ennreal_ofReal

/-- The dyadic maximal function of an `ℝ≥0∞`-valued function. -/
def l08m_m01Max {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ (Q : Cube d) (_ : Q.grid = r ∧ Q.k ∈ K ∧ x ∈ Q.set),
    (∫⁻ y in Q.set, g y ∂μ) / μ Q.set

/-- Grid cubes of generation in `K` whose average exceeds `a`. -/
def l08m_m01Good {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) : Set (Cube d) :=
  {Q | Q.grid = r ∧ Q.k ∈ K ∧ a < (∫⁻ y in Q.set, g y ∂μ) / μ Q.set}

/-- The maximal elements of `l08m_m01Good`. -/
def l08m_m01Top {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) : Set (Cube d) :=
  {Q | Q ∈ l08m_m01Good μ r K g a ∧ ∀ Q' ∈ l08m_m01Good μ r K g a,
    (∃ x, x ∈ Q.set ∧ x ∈ Q'.set) → Q'.k ≤ Q.k}

lemma l08m_m01_measurableSet_cube {d : ℕ} (Q : Cube d) : MeasurableSet Q.set := by
  have : Q.set = ⋂ i, (fun x : X d => x i) ⁻¹' (Q.axis i).set := by
    ext x; simp [Cube.set]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_Ico.preimage (by fun_prop)

lemma l08m_m01_nested {d : ℕ} (Q Q' : Cube d) (hg : Q.grid = Q'.grid) (hk : Q.k ≤ Q'.k) (x : X d)
    (hx : x ∈ Q.set) (hx' : x ∈ Q'.set) : Q.set ⊆ Q'.set := by
  intro y hy i
  rcases Cell.nested_aux (Q.axis i) (Q'.axis i) (by simp [Cube.axis, hg])
      (by simpa [Cube.axis] using hk) with h | h
  · exact absurd (hx' i) (Set.disjoint_left.mp h (hx i))
  · exact h (hy i)

lemma l08m_m01_lt_iff {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) (x : X d) :
    a < l08m_m01Max μ r K g x ↔ ∃ Q ∈ l08m_m01Good μ r K g a, x ∈ Q.set := by
  unfold l08m_m01Max l08m_m01Good
  simp only [lt_iSup_iff]
  constructor
  · rintro ⟨Q, ⟨hg, hk, hx⟩, h⟩; exact ⟨Q, ⟨hg, hk, h⟩, hx⟩
  · rintro ⟨Q, ⟨hg, hk, h⟩, hx⟩; exact ⟨Q, ⟨hg, hk, hx⟩, h⟩

lemma l08m_m01_level {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) :
    {x | a < l08m_m01Max μ r K g x} = ⋃ Q ∈ l08m_m01Good μ r K g a, Q.set := by
  ext x; simp only [Set.mem_iUnion, exists_prop]; exact l08m_m01_lt_iff μ r K g a x

lemma l08m_m01_top_cover {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) :
    ⋃ Q ∈ l08m_m01Good μ r K g a, Q.set = ⋃ Q ∈ l08m_m01Top μ r K g a, Q.set := by
  apply subset_antisymm
  · intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨Q, hQ, hxQ⟩ := hx
    set T := K.filter (fun k => ∃ Q' ∈ l08m_m01Good μ r K g a, Q'.k = k ∧ x ∈ Q'.set) with hT
    have hQT : Q.k ∈ T := Finset.mem_filter.mpr ⟨hQ.2.1, Q, hQ, rfl, hxQ⟩
    have hne : T.Nonempty := ⟨_, hQT⟩
    obtain ⟨_, Q0, hQ0, hk0, hx0⟩ := Finset.mem_filter.mp (T.max'_mem hne)
    refine ⟨Q0, ⟨hQ0, fun Q' hQ' ⟨y, hy0, hy'⟩ => ?_⟩, hx0⟩
    by_contra hlt
    push Not at hlt
    have hsub := l08m_m01_nested Q0 Q' (hQ0.1.trans hQ'.1.symm) hlt.le y hy0 hy'
    have hmem : Q'.k ∈ T := Finset.mem_filter.mpr ⟨hQ'.2.1, Q', hQ', rfl, hsub hx0⟩
    have := T.le_max' _ hmem
    omega
  · exact Set.biUnion_mono (fun Q hQ => hQ.1) (fun _ _ => le_rfl)

lemma l08m_m01_top_disjoint {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) :
    (l08m_m01Top μ r K g a).PairwiseDisjoint Cube.set := by
  intro Q1 h1 Q2 h2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  have k1 := h1.2 Q2 h2.1 ⟨x, hx1, hx2⟩
  have k2 := h2.2 Q1 h1.1 ⟨x, hx2, hx1⟩
  exact hne (Cube.eq_of_k_eq Q1 Q2 x (h1.1.1.trans h2.1.1.symm) (le_antisymm k2 k1) hx1 hx2)

lemma l08m_m01_cube_le {d : ℕ} (μ : Measure (X d)) (g : X d → ℝ≥0∞) (Q : Cube d) (a : ℝ≥0∞)
    (ha : a ≠ 0) (h : a < (∫⁻ y in Q.set, g y ∂μ) / μ Q.set) :
    μ Q.set ≤ a⁻¹ * ∫⁻ y in Q.set, g y ∂μ := by
  have hm0 : μ Q.set ≠ 0 := by
    intro h0
    have : ∫⁻ y in Q.set, g y ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    simp [this, h0] at h
  have hmt : μ Q.set ≠ ∞ := by
    intro ht; simp [ht] at h
  have hat : a ≠ ∞ := ne_top_of_lt h
  have hle : a * μ Q.set ≤ ∫⁻ y in Q.set, g y ∂μ :=
    (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt)).mp h.le
  calc μ Q.set = a⁻¹ * (a * μ Q.set) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul]
    _ ≤ a⁻¹ * ∫⁻ y in Q.set, g y ∂μ := by gcongr

/-- Refined weak (1,1) bound with constant 1 (stopping-time / maximal cubes). -/
lemma l08m_m01_weak {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ 0) :
    μ {x | a < l08m_m01Max μ r K g x} ≤ a⁻¹ * ∫⁻ y in {x | a < l08m_m01Max μ r K g x}, g y ∂μ := by
  rw [l08m_m01_level, l08m_m01_top_cover]
  have hc : (l08m_m01Top μ r K g a).Countable := Set.to_countable _
  have hd := l08m_m01_top_disjoint μ r K g a
  rw [measure_biUnion hc hd (fun Q _ => l08m_m01_measurableSet_cube Q),
    lintegral_biUnion hc (fun Q _ => l08m_m01_measurableSet_cube Q) hd, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun Q => l08m_m01_cube_le μ g Q.1 a ha Q.2.1.2.2

lemma l08m_m01_lintegral_Ioo (s : ℝ) (hs : 0 < s) (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ t in Ioo 0 c, ENNReal.ofReal (s * t ^ (s - 1)) = ENNReal.ofReal (c ^ s) := by
  have hint : IntegrableOn (fun t : ℝ => s * t ^ (s - 1)) (Ioc 0 c) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).const_mul s)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht =>
      mul_nonneg hs.le (Real.rpow_nonneg ht.1.le _)))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have e : s - 1 + 1 = s := by ring
  rw [e, Real.zero_rpow hs.ne']
  field_simp
  ring

lemma l08m_m01_layer_point (s : ℝ) (hs : 0 < s) (m : ℝ≥0∞) :
    ∫⁻ t in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < m}.indicator
      (fun t => ENNReal.ofReal (s * t ^ (s - 1))) t = m ^ s := by
  have hS : MeasurableSet {t : ℝ | ENNReal.ofReal t < m} :=
    ENNReal.measurable_ofReal measurableSet_Iio
  rw [lintegral_indicator hS, Measure.restrict_restrict hS]
  rcases eq_or_ne m ⊤ with rfl | hm
  · have e : {t : ℝ | ENNReal.ofReal t < ⊤} ∩ Ioi 0 = Ioi 0 := by
      ext t; simp
    rw [e, ENNReal.top_rpow_of_pos hs]
    refine ENNReal.eq_top_of_forall_nnreal_le fun q => ?_
    have hq : (0:ℝ) ≤ (q:ℝ) ^ (1 / s) := Real.rpow_nonneg q.2 _
    calc (q : ℝ≥0∞) = ENNReal.ofReal (((q:ℝ) ^ (1 / s)) ^ s) := by
          rw [← Real.rpow_mul (NNReal.coe_nonneg q), one_div_mul_cancel hs.ne', Real.rpow_one,
            ENNReal.ofReal_coe_nnreal]
      _ = ∫⁻ t in Ioo 0 ((q:ℝ) ^ (1 / s)), ENNReal.ofReal (s * t ^ (s - 1)) :=
          (l08m_m01_lintegral_Ioo s hs _ hq).symm
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  · have hc : (0:ℝ) ≤ m.toReal := ENNReal.toReal_nonneg
    have e : {t : ℝ | ENNReal.ofReal t < m} ∩ Ioi 0 = Ioo 0 m.toReal := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      conv_lhs => rw [← ENNReal.ofReal_toReal hm]
      change ENNReal.ofReal t < ENNReal.ofReal m.toReal ∧ 0 < t ↔ _
      rw [ENNReal.ofReal_lt_ofReal_iff']
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1.trans h2⟩, h1⟩
    rw [e, l08m_m01_lintegral_Ioo s hs _ hc, ← ENNReal.ofReal_rpow_of_nonneg hc hs.le,
      ENNReal.ofReal_toReal hm]

lemma l08m_m01_key_identity (p t : ℝ) (hp : 1 < p) (ht : 0 < t) :
    ENNReal.ofReal (p * t ^ (p - 1)) * (ENNReal.ofReal t)⁻¹ =
      ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal ((p - 1) * t ^ (p - 1 - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : t ^ (p - 1) = t ^ (p - 1 - 1) * t := by
    rw [← Real.rpow_add_one ht.ne']; congr 1; ring
  rw [this]
  field_simp

lemma l08m_m01_avg_split {d : ℕ} (μ : Measure (X d)) (g : X d → ℝ≥0∞) (b : ℝ≥0∞) (Q : Cube d) :
    (∫⁻ y in Q.set, g y ∂μ) / μ Q.set ≤
      (∫⁻ y in Q.set, {y | b < g y}.indicator g y ∂μ) / μ Q.set + b := by
  have hpt : ∀ y, g y ≤ {y | b < g y}.indicator g y + b := by
    intro y
    by_cases hy : b < g y
    · rw [Set.indicator_of_mem (show y ∈ {y | b < g y} from hy)]; exact le_self_add
    · rw [Set.indicator_of_notMem (show y ∉ {y | b < g y} from hy), zero_add]
      exact not_lt.mp hy
  calc (∫⁻ y in Q.set, g y ∂μ) / μ Q.set
      ≤ (∫⁻ y in Q.set, ({y | b < g y}.indicator g y + b) ∂μ) / μ Q.set :=
        ENNReal.div_le_div_right (lintegral_mono hpt) _
    _ = (∫⁻ y in Q.set, {y | b < g y}.indicator g y ∂μ) / μ Q.set + b * μ Q.set / μ Q.set := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div]
    _ ≤ _ := by
        gcongr
        rw [mul_div_assoc]
        simpa using mul_le_mul_right ENNReal.div_self_le_one b

lemma l08m_m01_max_split {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (b : ℝ≥0∞) (x : X d) :
    l08m_m01Max μ r K g x ≤ l08m_m01Max μ r K ({y | b < g y}.indicator g) x + b := by
  unfold l08m_m01Max
  exact iSup₂_le fun Q hQ => (l08m_m01_avg_split μ g b Q).trans (add_le_add
    (le_iSup₂ (f := fun (Q : Cube d) (_ : Q.grid = r ∧ Q.k ∈ K ∧ x ∈ Q.set) =>
      (∫⁻ y in Q.set, {y | b < g y}.indicator g y ∂μ) / μ Q.set) Q hQ) le_rfl)

lemma l08m_m01_marc {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    μ {x | ENNReal.ofReal t < l08m_m01Max μ r K g x} ≤
      2 * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < 2 * g x}, g x ∂μ := by
  set τ := ENNReal.ofReal t with hτ
  set b := τ / 2 with hb
  have hb0 : b ≠ 0 := by simp [b, τ, ht]
  have hbt : b ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top two_ne_zero
  set gb := {y | b < g y}.indicator g with hgb
  have hsub : {x | τ < l08m_m01Max μ r K g x} ⊆ {x | b < l08m_m01Max μ r K gb x} := by
    intro x hx
    have h1 := l08m_m01_max_split μ r K g b x
    have : b + b < l08m_m01Max μ r K gb x + b := by
      rw [hb, ENNReal.add_halves]; exact lt_of_lt_of_le hx h1
    exact (ENNReal.add_lt_add_iff_right hbt).mp this
  have hset : {y | b < g y} = {x | τ < 2 * g x} := by
    ext y
    show b < g y ↔ τ < 2 * g y
    rw [hb, ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  calc μ {x | τ < l08m_m01Max μ r K g x} ≤ μ {x | b < l08m_m01Max μ r K gb x} := measure_mono hsub
    _ ≤ b⁻¹ * ∫⁻ y in {x | b < l08m_m01Max μ r K gb x}, gb y ∂μ := l08m_m01_weak μ r K gb b hb0
    _ ≤ b⁻¹ * ∫⁻ y, gb y ∂μ := by gcongr; exact Measure.restrict_le_self
    _ = b⁻¹ * ∫⁻ y in {y | b < g y}, g y ∂μ := by
        rw [hgb, lintegral_indicator (measurableSet_lt measurable_const hg)]
    _ = _ := by
        rw [hset, hb, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
          div_eq_mul_inv]

/-- One-dimensional uncentered maximal function of an `ℝ≥0∞`-valued function
    (same closed intervals as `maximal1`). -/
def l08m_maximal1E (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b) (_ : x ∈ Icc a b),
    (∫⁻ y in Icc a b, g y) / ENNReal.ofReal (b - a)

lemma l08m_m02_layer {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] (F : Y → ℝ≥0∞)
    (hF : Measurable F) (s : ℝ) (hs : 0 < s) :
    ∫⁻ x, F x ^ s ∂μ = ∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal (s * t ^ (s - 1)) * μ {x | ENNReal.ofReal t < F x} := by
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (s * t ^ (s - 1)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc ∫⁻ x, F x ^ s ∂μ
      = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < F x}.indicator
          (fun t => ENNReal.ofReal (s * t ^ (s - 1))) t) ∂μ := by
        congr 1; funext x; rw [l08m_m01_layer_point s hs]
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, {t : ℝ | ENNReal.ofReal t < F x}.indicator
          (fun t => ENNReal.ofReal (s * t ^ (s - 1))) t ∂μ := by
        apply lintegral_lintegral_swap
        have hm : MeasurableSet {p : Y × ℝ | ENNReal.ofReal p.2 < F p.1} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst)
        exact ((hf.comp measurable_snd).indicator hm).aemeasurable
    _ = _ := by
        congr 1; funext t
        have hm : MeasurableSet {x | ENNReal.ofReal t < F x} :=
          measurableSet_lt measurable_const hF
        rw [← lintegral_indicator_const hm]
        rfl

lemma l08m_m02_strong_aux {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (F g G : Y → ℝ≥0∞)
    (hF : Measurable F) (hg : Measurable g) (hG : Measurable G) (c : ℝ≥0∞) (p : ℝ) (hp : 1 < p)
    (h : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < F x} ≤
      c * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < G x}, g x ∂μ) :
    ∫⁻ x, F x ^ p ∂μ ≤ c * ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, g x * G x ^ (p - 1) ∂μ := by
  have hp1 : 0 < p - 1 := by linarith
  set φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((p - 1) * t ^ (p - 1 - 1)) with hφ
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hSx : ∀ t : ℝ, MeasurableSet {x | ENNReal.ofReal t < G x} :=
    fun t => measurableSet_lt measurable_const hG
  rw [l08m_m02_layer μ F hF p (by linarith)]
  calc ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | ENNReal.ofReal t < F x}
      ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
          (c * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < G x}, g x ∂μ) :=
        setLIntegral_mono' measurableSet_Ioi (fun t ht => by gcongr; exact h t ht)
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, (c * ENNReal.ofReal (p / (p - 1)) * g x) *
          {t : ℝ | ENNReal.ofReal t < G x}.indicator φ t ∂μ := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        rw [← lintegral_indicator (hSx t), ← lintegral_const_mul _ ((hg.indicator (hSx t))),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext x
        have E := l08m_m01_key_identity p t hp ht
        by_cases hx : ENNReal.ofReal t < G x
        · have h1 : {x | ENNReal.ofReal t < G x}.indicator g x = g x :=
            Set.indicator_of_mem (show x ∈ {x | ENNReal.ofReal t < G x} from hx) _
          have h2 : {t : ℝ | ENNReal.ofReal t < G x}.indicator φ t = φ t :=
            Set.indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t < G x} from hx) _
          rw [h1, h2]
          calc ENNReal.ofReal (p * t ^ (p - 1)) * (c * (ENNReal.ofReal t)⁻¹ * g x)
              = c * g x * (ENNReal.ofReal (p * t ^ (p - 1)) * (ENNReal.ofReal t)⁻¹) := by ring
            _ = _ := by rw [E]; ring
        · have h1 : {x | ENNReal.ofReal t < G x}.indicator g x = 0 :=
            Set.indicator_of_notMem (show x ∉ {x | ENNReal.ofReal t < G x} from hx) _
          have h2 : {t : ℝ | ENNReal.ofReal t < G x}.indicator φ t = 0 :=
            Set.indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal t < G x} from hx) _
          rw [h1, h2]; simp
    _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), (c * ENNReal.ofReal (p / (p - 1)) * g x) *
          {t : ℝ | ENNReal.ofReal t < G x}.indicator φ t) ∂μ := by
        apply lintegral_lintegral_swap
        have hm : MeasurableSet {q : ℝ × Y | ENNReal.ofReal q.1 < G q.2} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hG.comp measurable_snd)
        exact ((measurable_const.mul (hg.comp measurable_snd)).mul
          ((hφm.comp measurable_fst).indicator hm)).aemeasurable
    _ = ∫⁻ x, c * ENNReal.ofReal (p / (p - 1)) * (g x * G x ^ (p - 1)) ∂μ := by
        congr 1; funext x
        have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < G x} :=
          ENNReal.measurable_ofReal measurableSet_Iio
        rw [lintegral_const_mul _ (hφm.indicator hm), l08m_m01_layer_point (p - 1) hp1]
        ring
    _ = _ := lintegral_const_mul _ (hg.mul (hG.pow_const _))

/-- Refined weak type `μ{F > t} ≤ c t⁻¹ ∫_{c' g > t} g` gives the `L^p` integral bound. -/
lemma l08m_m02_int_of_refined {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (F g : Y → ℝ≥0∞) (hF : Measurable F) (hg : Measurable g) (c c' : ℝ) (hc : 0 ≤ c)
    (hc' : 0 ≤ c') (p : ℝ) (hp : 1 < p)
    (h : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < F x} ≤
      ENNReal.ofReal c * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal t < ENNReal.ofReal c' * g x}, g x ∂μ) :
    ∫⁻ x, F x ^ p ∂μ ≤
      ENNReal.ofReal (c * c' ^ (p - 1) * (p / (p - 1))) * ∫⁻ x, g x ^ p ∂μ := by
  have key := l08m_m02_strong_aux μ F g (fun x => ENNReal.ofReal c' * g x) hF hg
    (measurable_const.mul hg) (ENNReal.ofReal c) p hp h
  have hp1 : 0 ≤ p - 1 := by linarith
  have e : ∫⁻ x, g x * (ENNReal.ofReal c' * g x) ^ (p - 1) ∂μ =
      ENNReal.ofReal c' ^ (p - 1) * ∫⁻ x, g x ^ p ∂μ := by
    rw [← lintegral_const_mul _ (hg.pow_const _)]
    congr 1; funext x
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp1]
    have : g x ^ p = g x ^ (1:ℝ) * g x ^ (p - 1) := by
      rw [← ENNReal.rpow_add_of_nonneg (x := g x) _ _ zero_le_one hp1]
      congr 1; ring
    rw [this, ENNReal.rpow_one]; ring
  rw [e] at key
  refine key.trans (le_of_eq ?_)
  have hpp : 0 ≤ p / (p - 1) := div_nonneg (by linarith) hp1
  rw [ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg hc' _)), ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_rpow_of_nonneg hc' hp1]
  ring

/-! ### Perturbation of the normalising length -/

lemma l08m_m02_perturb (φ : ℝ → ℝ) (hφ : Continuous φ) (s0 : ℝ) (I τ : ℝ≥0∞)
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

/-! ### The closed-cube maximal operator on `X d` -/

lemma l08m_m02_set_eq {d : ℕ} (Q : Cube d) :
    Q.set = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico (Q.axis i).left ((Q.axis i).left + Q.side)) := by
  ext x
  simp only [Cube.set, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma l08m_m02_volume {d : ℕ} (Q : Cube d) : volume Q.set = ENNReal.ofReal Q.vol := by
  rw [l08m_m02_set_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Cube.vol, ENNReal.ofReal_pow (show 0 ≤ Q.side from (pow2_pos _).le)]

def l08m_m02CubeSet {d : ℕ} (a : X d) (h : ℝ) : Set (X d) := {y | ∀ i, |y i - a i| ≤ h}

def l08m_m02CubeMax {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ (a : X d) (h : ℝ) (_ : 0 < h) (_ : ∀ i, |x i - a i| ≤ h),
    (∫⁻ y in l08m_m02CubeSet a h, g y) / ENNReal.ofReal ((2 * h) ^ d)

lemma l08m_m02_avg_le_cubeMax {d : ℕ} (g : X d → ℝ≥0∞) (x a : X d) (h : ℝ) (hh : 0 < h)
    (hx : ∀ i, |x i - a i| ≤ h) :
    (∫⁻ y in l08m_m02CubeSet a h, g y) / ENNReal.ofReal ((2 * h) ^ d) ≤ l08m_m02CubeMax g x := by
  unfold l08m_m02CubeMax
  exact le_iSup_of_le a (le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le hx le_rfl)))

lemma l08m_m02_exists_cube {d : ℕ} (a : X d) (h : ℝ) (hh : 0 < h) :
    ∃ Q : Cube d, l08m_m02CubeSet a h ⊆ Q.set ∧ volume Q.set ≤ ENNReal.ofReal ((12 * h) ^ d) := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (show (0:ℝ) < 6 * h by positivity)
    (show (1:ℝ) < 2 by norm_num)
  set k : ℤ := n + 1 with hk
  have hpk : pow2 k = 2 ^ (n + 1) := rfl
  have hpk2 : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by
    rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]; ring
  have hspan : ∀ i : Fin d, (a i + h) - (a i - h) ≤ pow2 k / 3 := by
    intro i; rw [hpk]; linarith
  choose J hJk hJs using fun i => exists_cell_of_le_third (a i - h) (a i + h) k (hspan i)
  refine ⟨⟨k, fun i => (J i).index, fun i => (J i).grid⟩, ?_, ?_⟩
  · intro y hy i
    have hax : (Cube.axis ⟨k, fun i => (J i).index, fun i => (J i).grid⟩ i).set = (J i).set := by
      simp only [Cube.axis, Cell.set, Cell.left, Cell.length, hJk]
    rw [hax]
    apply hJs i
    have := abs_le.mp (hy i)
    constructor <;> linarith [this.1, this.2]
  · rw [l08m_m02_volume, Cube.vol, Cube.side]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (pow2_pos k).le
    show pow2 k ≤ 12 * h
    rw [hpk, hpk2]; linarith

/-- The dyadic maximal function over all grids and all generations. -/
def l08m_m02D {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ (Q : Cube d) (_ : x ∈ Q.set), (∫⁻ y in Q.set, g y) / volume Q.set

lemma l08m_m02_cubeMax_le {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) :
    l08m_m02CubeMax g x ≤ ENNReal.ofReal (6 ^ d) * l08m_m02D g x := by
  unfold l08m_m02CubeMax
  refine iSup_le fun a => iSup_le fun h => iSup_le fun hh => iSup_le fun hx => ?_
  obtain ⟨Q, hsub, hvol⟩ := l08m_m02_exists_cube a h hh
  have hxQ : x ∈ Q.set := hsub hx
  have h6 : ENNReal.ofReal (6 ^ d) ≠ 0 := by simp
  have e : ENNReal.ofReal ((12 * h) ^ d) = ENNReal.ofReal (6 ^ d) * ENNReal.ofReal ((2 * h) ^ d) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]; ring_nf
  calc (∫⁻ y in l08m_m02CubeSet a h, g y) / ENNReal.ofReal ((2 * h) ^ d)
      = ENNReal.ofReal (6 ^ d) * ((∫⁻ y in l08m_m02CubeSet a h, g y) / ENNReal.ofReal ((12 * h) ^ d)) := by
        rw [e, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h6 ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (6 ^ d) * ((∫⁻ y in Q.set, g y) / volume Q.set) := by
        gcongr
    _ ≤ _ := by
        gcongr
        unfold l08m_m02D
        exact le_iSup₂_of_le (f := fun (Q : Cube d) (_ : x ∈ Q.set) =>
          (∫⁻ y in Q.set, g y) / volume Q.set) Q hxQ le_rfl

lemma l08m_m02_D_weak {d : ℕ} (g : X d → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < l08m_m02D g x} ≤
      3 ^ d * (2 * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < 2 * g x}, g x) := by
  set S : (Fin d → Fin 3) → ℕ → Set (X d) := fun r N =>
    {x | ENNReal.ofReal t < l08m_m01Max volume r (Finset.Icc (-(N:ℤ)) N) g x} with hS
  have hsub : {x | ENNReal.ofReal t < l08m_m02D g x} ⊆ ⋃ r, ⋃ N, S r N := by
    intro x hx
    simp only [Set.mem_ofPred_eq, l08m_m02D, lt_iSup_iff] at hx
    obtain ⟨Q, hxQ, hlt⟩ := hx
    simp only [Set.mem_iUnion]
    refine ⟨Q.grid, Q.k.natAbs, ?_⟩
    show ENNReal.ofReal t < l08m_m01Max volume Q.grid (Finset.Icc (-(Q.k.natAbs:ℤ)) Q.k.natAbs) g x
    unfold l08m_m01Max
    refine lt_of_lt_of_le hlt ?_
    refine le_iSup₂_of_le (f := fun (Q' : Cube d)
      (_ : Q'.grid = Q.grid ∧ Q'.k ∈ Finset.Icc (-(Q.k.natAbs:ℤ)) Q.k.natAbs ∧ x ∈ Q'.set) =>
        (∫⁻ y in Q'.set, g y) / volume Q'.set) Q ⟨rfl, ?_, hxQ⟩ le_rfl
    simp only [Finset.mem_Icc]; omega
  have hmono : ∀ r, Monotone (S r) := by
    intro r N M hNM x hx
    simp only [hS, Set.mem_ofPred_eq] at hx ⊢
    refine lt_of_lt_of_le hx ?_
    unfold l08m_m01Max
    refine iSup₂_mono' fun Q hQ => ⟨Q, ⟨hQ.1, ?_, hQ.2.2⟩, le_rfl⟩
    have := Finset.mem_Icc.mp hQ.2.1
    simp only [Finset.mem_Icc]; omega
  calc volume {x | ENNReal.ofReal t < l08m_m02D g x} ≤ volume (⋃ r, ⋃ N, S r N) := measure_mono hsub
    _ ≤ ∑ r, volume (⋃ N, S r N) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _r : Fin d → Fin 3,
          2 * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < 2 * g x}, g x := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [(hmono r).measure_iUnion]
        exact iSup_le fun N => l08m_m01_marc volume r _ g hg t ht
    _ = _ := by simp

lemma l08m_m02_cube_refined {d : ℕ} (g : X d → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < l08m_m02CubeMax g x} ≤
      ENNReal.ofReal (2 * 18 ^ d) * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ d) * g x}, g x := by
  set s : ℝ≥0∞ := ENNReal.ofReal (6 ^ d) with hs
  have hs0 : s ≠ 0 := by simp [hs]
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht' : 0 < t / 6 ^ d := by positivity
  have hdiv : ENNReal.ofReal (t / 6 ^ d) = ENNReal.ofReal t / s := by
    rw [hs, ENNReal.ofReal_div_of_pos (by positivity)]
  have hsub : {x | ENNReal.ofReal t < l08m_m02CubeMax g x} ⊆
      {x | ENNReal.ofReal (t / 6 ^ d) < l08m_m02D g x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hdiv]
    exact ENNReal.div_lt_of_lt_mul' (lt_of_lt_of_le hx (l08m_m02_cubeMax_le g x))
  have hset : {x | ENNReal.ofReal (t / 6 ^ d) < 2 * g x} =
      {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ d) * g x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [hdiv, ENNReal.div_lt_iff (Or.inl hs0) (Or.inl hst),
      ENNReal.ofReal_mul (by norm_num), ← hs]
    simp only [ENNReal.ofReal_ofNat]
    constructor <;> intro h <;> [skip; skip] <;> (convert h using 1; ring)
  calc volume {x | ENNReal.ofReal t < l08m_m02CubeMax g x}
      ≤ volume {x | ENNReal.ofReal (t / 6 ^ d) < l08m_m02D g x} := measure_mono hsub
    _ ≤ 3 ^ d * (2 * (ENNReal.ofReal (t / 6 ^ d))⁻¹ *
          ∫⁻ x in {x | ENNReal.ofReal (t / 6 ^ d) < 2 * g x}, g x) := l08m_m02_D_weak g hg _ ht'
    _ = _ := by
        rw [hset, hdiv, ENNReal.inv_div (Or.inl hst) (Or.inl hs0), div_eq_mul_inv]
        have e : ENNReal.ofReal (2 * 18 ^ d) = 3 ^ d * 2 * s := by
          rw [hs, show (18:ℝ) ^ d = 3 ^ d * 6 ^ d by rw [← mul_pow]; norm_num,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
          simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
          ring
        rw [e]; ring

lemma l08m_m02_cubeMax_open {d : ℕ} (g : X d → ℝ≥0∞) (τ : ℝ≥0∞) :
    IsOpen {x | τ < l08m_m02CubeMax g x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  simp only [Set.mem_ofPred_eq, l08m_m02CubeMax, lt_iSup_iff] at hx
  obtain ⟨a, h, hh, hxa, hlt⟩ := hx
  obtain ⟨δ, hδ, hδ'⟩ := l08m_m02_perturb (fun s => (2 * s) ^ d) (by fun_prop) h _ τ hlt
  refine ⟨δ / 2, by positivity, fun x' hx' => ?_⟩
  have hδ2 : dist (h + δ / 2) h < δ := by
    rw [Real.dist_eq, show h + δ / 2 - h = δ / 2 by ring, abs_of_pos (by positivity)]; linarith
  have h1 := hδ' (h + δ / 2) hδ2
  simp only [Set.mem_ofPred_eq]
  have hx'a : ∀ i, |x' i - a i| ≤ h + δ / 2 := by
    intro i
    have hd : dist (x' i) (x i) ≤ dist x' x := PiLp.dist_apply_le x' x i
    rw [Real.dist_eq] at hd
    have hb : dist x' x < δ / 2 := hx'
    calc |x' i - a i| ≤ |x' i - x i| + |x i - a i| := abs_sub_le _ _ _
      _ ≤ h + δ / 2 := by linarith [hxa i]
  refine lt_of_lt_of_le h1 (le_trans ?_ (l08m_m02_avg_le_cubeMax g x' a (h + δ / 2) (by positivity) hx'a))
  gcongr
  intro y hy i
  linarith [hy i]

lemma l08m_m02_cubeMax_measurable {d : ℕ} (g : X d → ℝ≥0∞) : Measurable (l08m_m02CubeMax g) :=
  measurable_of_Ioi fun τ => (l08m_m02_cubeMax_open g τ).measurableSet

/-! ### The one-dimensional operator `l08m_maximal1E` -/

lemma l08m_m02_avg_le_max1E (g : ℝ → ℝ≥0∞) (x a b : ℝ) (hab : a < b) (hx : x ∈ Icc a b) :
    (∫⁻ y in Icc a b, g y) / ENNReal.ofReal (b - a) ≤ l08m_maximal1E g x := by
  unfold l08m_maximal1E
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))

lemma l08m_m02_max1_rat (g : ℝ → ℝ≥0∞) (x : ℝ) :
    l08m_maximal1E g x = ⨆ q : ℚ × ℚ,
      if ((q.1 : ℚ) : ℝ) < ((q.2 : ℚ) : ℝ) ∧ x ∈ Icc ((q.1 : ℚ) : ℝ) ((q.2 : ℚ) : ℝ) then
        (∫⁻ y in Icc ((q.1 : ℚ) : ℝ) ((q.2 : ℚ) : ℝ), g y) /
          ENNReal.ofReal (((q.2 : ℚ) : ℝ) - ((q.1 : ℚ) : ℝ)) else 0 := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro τ hτ
    simp only [l08m_maximal1E, lt_iSup_iff] at hτ
    obtain ⟨a, b, hab, hx, hlt⟩ := hτ
    obtain ⟨δ, hδ, hδ'⟩ := l08m_m02_perturb (fun s => b - a + 2 * s) (by fun_prop) 0 _ τ
      (by simpa using hlt)
    obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (show a - δ / 2 < a by linarith)
    obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show b < b + δ / 2 by linarith)
    have hs : dist (((b' : ℝ) - b + (a - a')) / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have h1 := hδ' _ hs
    have e : b - a + 2 * (((b' : ℝ) - b + (a - a')) / 2) = (b' : ℝ) - a' := by ring
    simp only [e] at h1
    rw [lt_iSup_iff]
    refine ⟨(a', b'), ?_⟩
    simp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by linarith, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩)]
    refine lt_of_lt_of_le h1 ?_
    gcongr
  · refine iSup_le fun q => ?_
    split_ifs with h
    · exact l08m_m02_avg_le_max1E g x _ _ h.1 h.2
    · exact bot_le

lemma l08m_m02_max1_measurable (g : ℝ → ℝ≥0∞) : Measurable (l08m_maximal1E g) := by
  have e : l08m_maximal1E g = fun x => _ := funext (l08m_m02_max1_rat g)
  rw [e]
  refine Measurable.iSup fun q => ?_
  by_cases hq : ((q.1 : ℚ) : ℝ) < ((q.2 : ℚ) : ℝ)
  · simp only [hq, true_and]
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  · simp only [hq, false_and, ite_false]
    exact measurable_const

/-! ### Transfer between `ℝ` and `X 1` -/

def l08m_m02E1 : X 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma l08m_m02_E1_mp : MeasurePreserving l08m_m02E1 :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

lemma l08m_m02_max1E_le_cube (g : ℝ → ℝ≥0∞) (x : ℝ) :
    l08m_maximal1E g x ≤ l08m_m02CubeMax (fun z => g (l08m_m02E1 z)) (l08m_m02E1.symm x) := by
  unfold l08m_maximal1E
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
  set c : X 1 := l08m_m02E1.symm ((a + b) / 2) with hc
  have hci : ∀ i : Fin 1, c i = (a + b) / 2 := fun i => rfl
  have hxi : ∀ i : Fin 1, l08m_m02E1.symm x i = x := fun i => rfl
  have hset : l08m_m02E1 ⁻¹' Icc a b = l08m_m02CubeSet c ((b - a) / 2) := by
    ext z
    simp only [Set.mem_preimage, l08m_m02CubeSet, Set.mem_ofPred_eq, Fin.forall_fin_one, hci,
      Set.mem_Icc]
    change a ≤ z 0 ∧ z 0 ≤ b ↔ _
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hint : ∫⁻ y in Icc a b, g y = ∫⁻ z in l08m_m02CubeSet c ((b - a) / 2), g (l08m_m02E1 z) := by
    rw [← hset, l08m_m02_E1_mp.setLIntegral_comp_preimage_emb l08m_m02E1.measurableEmbedding]
  have hden : ENNReal.ofReal (b - a) = ENNReal.ofReal ((2 * ((b - a) / 2)) ^ 1) := by
    congr 1; ring
  rw [hint, hden]
  refine l08m_m02_avg_le_cubeMax _ _ c _ (by linarith) fun i => ?_
  rw [hxi, hci, abs_le]
  constructor <;> linarith [hx.1, hx.2]

lemma l08m_m02_max1_refined (g : ℝ → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < l08m_maximal1E g x} ≤
      ENNReal.ofReal (2 * 18 ^ 1) * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ 1) * g x}, g x := by
  set G : X 1 → ℝ≥0∞ := fun z => g (l08m_m02E1 z) with hG
  have hGm : Measurable G := hg.comp l08m_m02E1.measurable
  have hsub : {x | ENNReal.ofReal t < l08m_maximal1E g x} ⊆
      l08m_m02E1.symm ⁻¹' {z | ENNReal.ofReal t < l08m_m02CubeMax G z} := by
    intro x hx
    exact lt_of_lt_of_le hx (l08m_m02_max1E_le_cube g x)
  have hpre : volume (l08m_m02E1.symm ⁻¹' {z | ENNReal.ofReal t < l08m_m02CubeMax G z}) =
      volume {z | ENNReal.ofReal t < l08m_m02CubeMax G z} :=
    l08m_m02_E1_mp.symm.measure_preimage
      (measurableSet_lt measurable_const (l08m_m02_cubeMax_measurable G)).nullMeasurableSet
  have hset : {z : X 1 | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ 1) * G z} =
      l08m_m02E1 ⁻¹' {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ 1) * g x} := rfl
  calc volume {x | ENNReal.ofReal t < l08m_maximal1E g x}
      ≤ volume {z | ENNReal.ofReal t < l08m_m02CubeMax G z} := (measure_mono hsub).trans hpre.le
    _ ≤ _ := l08m_m02_cube_refined G hGm t ht
    _ = _ := by
        rw [hset, l08m_m02_E1_mp.setLIntegral_comp_preimage_emb l08m_m02E1.measurableEmbedding]

lemma l08m_m02_maximal1_eq (f : ℝ → ℂ) : maximal1 f = l08m_maximal1E (fun y => ‖f y‖ₑ) := by
  funext x
  unfold maximal1 l08m_maximal1E
  simp only [ofReal_norm]

/-- One-dimensional `L^p` integral bound for `l08m_maximal1E`. -/
lemma l08m_m02_max1_int (g : ℝ → ℝ≥0∞) (hg : Measurable g) (p : ℝ) (hp : 1 < p) :
    ∫⁻ x, l08m_maximal1E g x ^ p ≤
      ENNReal.ofReal ((2 * 18 ^ 1) * (2 * 6 ^ 1) ^ (p - 1) * (p / (p - 1))) * ∫⁻ x, g x ^ p :=
  l08m_m02_int_of_refined volume (l08m_maximal1E g) g (l08m_m02_max1_measurable g) hg _ _ (by norm_num)
    (by norm_num) p hp (l08m_m02_max1_refined g hg)

/-! ## Helpers for the coefficient tree estimate for arbitrary subsets -/

lemma l08_l2_lintegral (F : SchwartzMap ℝ ℂ) :
    ∫⁻ x, ‖F x‖ₑ ^ (2:ℝ) = ENNReal.ofReal (l2Sq F) := by
  have hi : Integrable (fun x ↦ ‖F x‖^2) := by
    have := (F.memLp 2 volume).integrable_norm_pow (p := 2) (by norm_num)
    simpa using this
  unfold l2Sq
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ by positivity)]
  congr 1; ext x
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  norm_cast

lemma l08_maximal1_meas (F : ℝ → ℂ) : Measurable (maximal1 F) := by
  rw [l08m_m02_maximal1_eq]; exact l08m_m02_max1_measurable _

lemma l08_max_int (F : SchwartzMap ℝ ℂ) (u L : ℝ) (hL : 0 ≤ L) :
    ∫⁻ z in Ico u (u + L), maximal1 F z ≤
      ENNReal.ofReal (Real.sqrt L * Real.sqrt (864 * l2Sq F)) := by
  have hl2 : 0 ≤ l2Sq F := integral_nonneg (fun x ↦ by positivity)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ico u (u + L)))
    Real.HolderConjugate.two_two (f := fun _ ↦ (1:ℝ≥0∞)) (g := maximal1 F)
    aemeasurable_const (l08_maximal1_meas _).aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, Real.volume_Ico, one_mul] at hH
  have hM : ∫⁻ z in Ico u (u + L), maximal1 F z ^ (2:ℝ) ≤ ENNReal.ofReal (864 * l2Sq F) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have h := l08m_m02_max1_int (fun y ↦ ‖F y‖ₑ) (by fun_prop) 2 (by norm_num)
    rw [l08m_m02_maximal1_eq]
    refine h.trans (le_of_eq ?_)
    rw [l08_l2_lintegral, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine hH.trans ?_
  rw [show u + L - u = L by ring, ENNReal.ofReal_rpow_of_nonneg hL (by norm_num),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  gcongr
  refine (ENNReal.rpow_le_rpow hM (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

lemma l08_dyadic (m n : ℤ) : pow2 m ≤ 8 * pow2 n ∨ 16 * pow2 n ≤ pow2 m := by
  rcases le_or_gt m (n+3) with h|h
  · left
    calc pow2 m ≤ pow2 (n+3) := zpow_le_zpow_right₀ (by norm_num) h
      _ = 8 * pow2 n := by unfold pow2; rw [zpow_add₀ two_ne_zero]; norm_num; ring
  · right
    calc 16 * pow2 n = pow2 (n+4) := by unfold pow2; rw [zpow_add₀ two_ne_zero]; norm_num; ring
      _ ≤ pow2 m := zpow_le_zpow_right₀ (by norm_num) (by omega)

lemma l08_small_iff (p : Tile) (J : Cell) :
    ¬ p.I.length ≤ 8*J.length ↔ 16*J.length ≤ p.I.length := by
  have hJ := pow2_pos J.k
  have hJl : J.length = pow2 J.k := rfl
  constructor
  · intro h
    rcases l08_dyadic p.I.k J.k with h'|h'
    · exact absurd h' h
    · exact h'
  · intro h h'
    rw [hJl] at h h'
    linarith

/-- The region `3 I_q` used for the large-tile Whitney intervals. -/
lemma l08_near {P : Finset Tile} {q : Top} (hT : IsTree P q) {J : Cell}
    (hJ : J ∈ whitneyCells P q.I.grid) {p : Tile} (hp : p ∈ P) (hl : 16*J.length ≤ p.I.length) :
    J.set ⊆ Ico (q.I.left - q.I.length) (q.I.left - q.I.length + 3*q.I.length) := by
  obtain ⟨K, hK⟩ := l07_parent J
  obtain ⟨p0, hp0, hsub⟩ := hJ.2.2 K hK
  have hKl : K.length = 2*J.length := by
    rw [Cell.length, Cell.length, ← hK.2.1, l07_pow2_succ]
  have hc0 : p0.I.center ∈ K.dilate 3 := hsub (l07_center_mem _)
  have hc0q : p0.I.center ∈ q.I.set := (hT p0 hp0).1 (l07_center_mem _)
  have hpl : p.I.length ≤ q.I.length := l07_len_le (hT p hp).1
  have hJpos := l07_len_pos J
  rw [l07_dilate3] at hc0
  intro z hz
  have hzK := hK.2.2 hz
  simp only [Cell.set, mem_Ico] at hc0 hc0q hzK ⊢
  constructor <;> linarith [hc0.1, hc0.2, hc0q.1, hc0q.2, hzK.1, hzK.2]

/-- From a lintegral bound to the coefficient bound. -/
lemma l08_coeff_le (f g : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∫⁻ x, ENNReal.ofReal ‖f x * conj (g x)‖ ≤ ENNReal.ofReal B) : ‖coeff f g‖ ≤ B := by
  unfold coeff
  exact (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hB h)

lemma l09_char_sub_one (u : ℝ) : ‖character u - 1‖ ≤ 2*Real.pi*|u| := by
  unfold character
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*u)
  rw [mul_comm Complex.I] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]; norm_num

lemma l09_char_sub_one_le_two (u : ℝ) : ‖character u - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_character, norm_one]; norm_num

/-- Geometric sum over scales with `2^k d ≤ D`. -/
lemma l09_geom (K : Finset ℤ) (d D : ℝ) (hK : ∀ k ∈ K, pow2 k * |d| ≤ D) (hD : 0 ≤ D) :
    ∑ k ∈ K, pow2 k * |d| ≤ 2 * D := by
  rcases K.eq_empty_or_nonempty with h0 | hne
  · simp [h0]; linarith
  set J := K.max' hne
  rw [← Finset.sum_mul]
  calc (∑ k ∈ K, pow2 k) * |d| ≤ (2 * pow2 J) * |d| := by
        gcongr
        exact sum_pow2_le_of_le K J (fun k hk ↦ K.le_max' k hk)
    _ = 2 * (pow2 J * |d|) := by ring
    _ ≤ 2 * D := by gcongr; exact hK J (K.max'_mem hne)

lemma l09_tsum_bound (f : ℤ → ℂ) (w : ℤ → ℝ) (hw : Summable w) (hf : ∀ n, ‖f n‖ ≤ w n) :
    ‖∑' n, f n‖ ≤ ∑' n, w n :=
  tsum_of_norm_bounded hw.hasSum hf

def frameAnalysis (h ξ : ℝ) (β : ℝ → ℂ) (j : ℤ) (y : ℝ) : ℂ :=
  ((h^(-(1/2:ℝ)):ℝ):ℂ)*character (ξ*y)*inverse1 β (y/h-j)
def frameSynthesis (h ξ : ℝ) (β m : ℝ → ℂ) (j : ℤ) : ℝ → ℂ :=
  multiplier1 m (frameAnalysis h ξ β j)
def frameOutput (h ξ : ℝ) (β m f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ζ, fourier1 f ζ*m ζ*(β (h*(ζ-ξ)))^2*character (x*ζ)

/-- Fourier coefficient on the unit interval `(a, a+1]`. -/
def l10Fc (a : ℝ) (F : ℝ → ℂ) (j : ℤ) : ℂ :=
  ∫ u in Ioc a (a+1), character (-(j*u)) * F u

lemma l10_char_eq (u : ℝ) : character u = Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I) := rfl

lemma l10_char_conj (u : ℝ) : conj (character u) = character (-u) := by
  rw [l10_char_eq, l10_char_eq, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma l10_fourier1_eq (f : ℝ → ℂ) : fourier1 f = 𝓕 f := by
  funext w
  rw [Real.fourier_real_eq, fourier1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, l10_char_eq]
  rw [mul_comm]; ring_nf

lemma l10_inverse1_eq (f : ℝ → ℂ) : inverse1 f = 𝓕⁻ f := by
  funext w
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq, inverse1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, l10_char_eq]
  rw [mul_comm]; ring_nf

lemma l10_inversion {β : ℝ → ℂ} {S : Set ℝ} (hβ : smoothCompact β S) :
    fourier1 (inverse1 β) = β := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) β := contDiff_infty.mpr hβ.1
  set βS := hβ.2.1.toSchwartzMap hs
  have hc : (βS : ℝ → ℂ) = β := rfl
  rw [l10_fourier1_eq, l10_inverse1_eq, ← hc]
  exact βS.continuous.fourier_fourierInv_eq βS.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 βS).integrable)

lemma l10_fc_eq (a : ℝ) (F : ℝ → ℂ) (j : ℤ) :
    haveI : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
    fourierCoeff (AddCircle.liftIoc 1 a F) j = l10Fc a F j := by
  have : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le (by linarith)]
  simp only [add_sub_cancel_left, div_one, one_smul, l10Fc, smul_eq_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [fourier_coe_apply, l10_char_eq]
  congr 2
  push_cast; ring

lemma l10_parseval (a : ℝ) {F G : ℝ → ℂ} (hF : MemLp F 2 (volume.restrict (Ioc a (a+1))))
    (hG : MemLp G 2 (volume.restrict (Ioc a (a+1)))) :
    HasSum (fun j : ℤ => conj (l10Fc a F j) * l10Fc a G j)
      (∫ u in Ioc a (a+1), conj (F u) * G u) := by
  have : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
  have hF' := hF.memLp_liftIoc.haarAddCircle
  have hG' := hG.memLp_liftIoc.haarAddCircle
  have h := (fourierBasis (T := 1)).hasSum_inner_mul_inner hF'.toLp hG'.toLp
  have hc : ∀ (H : ℝ → ℂ) (hH : MemLp (AddCircle.liftIoc 1 a H) 2 AddCircle.haarAddCircle) (i : ℤ),
      inner ℂ (fourierBasis (T := 1) i) hH.toLp = l10Fc a H i := by
    intro H hH i
    rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_congr_ae hH.coeFn_toLp,
      l10_fc_eq]
  have hs : inner ℂ hF'.toLp hG'.toLp = ∫ u in Ioc a (a+1), conj (F u) * G u := by
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply]
    rw [← intervalIntegral.integral_of_le (by linarith),
      ← AddCircle.integral_liftIoc_eq_intervalIntegral, AddCircle.integral_haarAddCircle]
    · rw [inv_one, one_smul]
      apply integral_congr_ae
      have hv : (volume : Measure (AddCircle (1:ℝ))) = AddCircle.haarAddCircle := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      rw [hv]
      filter_upwards [hF'.coeFn_toLp, hG'.coeFn_toLp] with t h1 h2
      rw [h1, h2]
      exact mul_comm _ _
  rw [hs] at h
  refine h.congr_fun fun i => ?_
  rw [← inner_conj_symm, hc F hF' i, hc G hG' i]

lemma l10_sq (a : ℝ) {F : ℝ → ℂ} (hF : MemLp F 2 (volume.restrict (Ioc a (a+1)))) (C : ℝ)
    (hC : ∀ u, ‖F u‖ ≤ C) :
    Summable (fun j : ℤ => ‖l10Fc a F j‖^2) ∧ ∑' j : ℤ, ‖l10Fc a F j‖^2 ≤ C^2 := by
  have h := l10_parseval a hF hF
  have h' : HasSum (fun j : ℤ => ((‖l10Fc a F j‖^2 : ℝ) : ℂ)) (∫ u in Ioc a (a+1), conj (F u) * F u) := by
    refine h.congr_fun fun j => ?_
    rw [Complex.conj_mul']; push_cast; rfl
  have hs : Summable (fun j : ℤ => ‖l10Fc a F j‖^2) := Complex.summable_ofReal.mp h'.summable
  refine ⟨hs, ?_⟩
  have he : ((∑' j : ℤ, ‖l10Fc a F j‖^2 : ℝ) : ℂ) = ∫ u in Ioc a (a+1), conj (F u) * F u := by
    rw [Complex.ofReal_tsum]; exact h'.tsum_eq
  have hb : ‖∫ u in Ioc a (a+1), conj (F u) * F u‖ ≤ C^2 * (volume (Ioc a (a+1))).toReal := by
    apply norm_setIntegral_le_of_norm_le_const (by simp)
    intro u _
    rw [norm_mul, RCLike.norm_conj, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC u) 2
  have hvol : (volume (Ioc a (a+1))).toReal = 1 := by simp
  rw [hvol, mul_one, ← he, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

lemma l10_tail (a : ℤ → ℂ) (ha : Summable fun j => ‖a j‖^2) (M : ℝ) (hM : 0 ≤ M) (ε : ℝ)
    (hε : 0 < ε) : ∃ R : ℕ, ∀ (b : ℤ → ℂ) (s : ℂ), Summable (fun j => ‖b j‖^2) →
      ∑' j, ‖b j‖^2 ≤ M → HasSum (fun j => a j * b j) s → ∀ S : Finset ℤ,
      Finset.Icc (-(R:ℤ)) R ⊆ S → ‖∑ j ∈ S, a j * b j - s‖ < ε := by
  set M' := M + 1 with hM'
  have hM'p : 0 < M' := by linarith
  set δ := ε^2 / (4*M') with hδ
  have hδp : 0 < δ := by positivity
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, ∑' j, ‖a j‖^2 - ∑ j ∈ T, ‖a j‖^2 < δ := by
    have h2 := ha.hasSum
    rw [HasSum] at h2
    change Tendsto _ atTop _ at h2
    rw [Metric.tendsto_atTop] at h2
    obtain ⟨T, hT⟩ := h2 δ hδp
    refine ⟨T, ?_⟩
    have := hT T le_rfl
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  refine ⟨T.sup Int.natAbs, ?_⟩
  intro b s hb hbM hab S hS
  have hTS : T ⊆ S := by
    intro j hj
    apply hS
    have h1 : j.natAbs ≤ T.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hj
    rw [Finset.mem_Icc]
    constructor <;> omega
  set t := 2*M'/ε with ht
  have htp : 0 < t := by positivity
  -- decomposition
  set c₁ : ℤ → ℂ := fun j => if j ∈ S then 0 else a j * b j
  have hc₂ : HasSum (fun j => if j ∈ S then a j * b j else 0) (∑ j ∈ S, a j * b j) := by
    have : HasSum (fun j => if j ∈ S then a j * b j else 0)
        (∑ j ∈ S, (if j ∈ S then a j * b j else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by simp [hj])
    convert this using 1
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  have hc₁ : HasSum c₁ (s - ∑ j ∈ S, a j * b j) := by
    convert hab.sub hc₂ using 1
    funext j; simp only [c₁]; split_ifs <;> simp
  set g : ℤ → ℝ := fun j => t/2 * (if j ∈ S then 0 else ‖a j‖^2) + 1/(2*t) * ‖b j‖^2
  have hga : Summable (fun j => if j ∈ S then (0:ℝ) else ‖a j‖^2) :=
    ha.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => by split_ifs <;> simp)
  have hg : Summable g := (hga.mul_left _).add (hb.mul_left _)
  have hle : ∀ j, ‖c₁ j‖ ≤ g j := by
    intro j
    simp only [c₁, g]
    split_ifs
    · simp only [norm_zero, mul_zero, zero_add]; positivity
    · rw [norm_mul]
      have hx := norm_nonneg (a j); have hy := norm_nonneg (b j)
      have key : 2 * t * (‖a j‖ * ‖b j‖) ≤ t^2 * ‖a j‖^2 + ‖b j‖^2 := by
        nlinarith [sq_nonneg (t * ‖a j‖ - ‖b j‖)]
      rw [show t / 2 * ‖a j‖ ^ 2 + 1 / (2 * t) * ‖b j‖ ^ 2 =
        (t^2 * ‖a j‖^2 + ‖b j‖^2) / (2*t) by field_simp]
      rw [le_div_iff₀ (by positivity)]; linarith
  have hn : ‖s - ∑ j ∈ S, a j * b j‖ ≤ ∑' j, g j := by
    rw [← hc₁.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans
      ((hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle).tsum_le_tsum hle hg)
  have htail : ∑' j, (if j ∈ S then (0:ℝ) else ‖a j‖^2) < δ := by
    have e1 : ∑' j, (if j ∈ S then (0:ℝ) else ‖a j‖^2) = ∑' j, ‖a j‖^2 - ∑ j ∈ S, ‖a j‖^2 := by
      have h3 : HasSum (fun j => if j ∈ S then ‖a j‖^2 else (0:ℝ)) (∑ j ∈ S, ‖a j‖^2) := by
        have : HasSum (fun j => if j ∈ S then ‖a j‖^2 else (0:ℝ))
          (∑ j ∈ S, (if j ∈ S then ‖a j‖^2 else (0:ℝ))) :=
          hasSum_sum_of_ne_finset_zero (fun j hj => by simp [hj])
        convert this using 1
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
      refine HasSum.tsum_eq ?_
      convert ha.hasSum.sub h3 using 1
      funext j; split_ifs <;> simp
    rw [e1]
    have : ∑ j ∈ T, ‖a j‖^2 ≤ ∑ j ∈ S, ‖a j‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ => by positivity)
    linarith
  have hgsum : ∑' j, g j = t/2 * ∑' j, (if j ∈ S then (0:ℝ) else ‖a j‖^2) +
      1/(2*t) * ∑' j, ‖b j‖^2 := by
    rw [(hga.mul_left _).tsum_add (hb.mul_left _), hga.tsum_mul_left, hb.tsum_mul_left]
  have h1 : t/2 * ∑' j, (if j ∈ S then (0:ℝ) else ‖a j‖^2) ≤ t/2 * δ := by
    have := htail.le; gcongr
  have h2 : 1/(2*t) * ∑' j, ‖b j‖^2 ≤ 1/(2*t) * M' := by
    gcongr; linarith
  have h3 : t/2 * δ = ε/4 := by
    rw [ht, hδ]; field_simp
  have h4 : 1/(2*t) * M' = ε/4 := by
    rw [ht]; field_simp; ring
  rw [norm_sub_rev]
  linarith

lemma l10_subst {a : ℝ} (ha : 0 < a) (c : ℝ) (F : ℝ → ℂ) :
    ∫ y, F y = a • ∫ w, F (a*w + c) := by
  have h1 := Measure.integral_comp_mul_left (fun y => F (y + c)) a
  have h2 := integral_add_right_eq_self (μ := (volume : Measure ℝ)) F c
  rw [h1, h2, smul_smul, abs_inv, abs_of_pos ha, mul_inv_cancel₀ ha.ne', one_smul]

lemma l10_fourier_fA (h ξ : ℝ) (hh : 0 < h) (β : ℝ → ℂ) {S : Set ℝ} (hβ : smoothCompact β S)
    (j : ℤ) (ζ : ℝ) :
    fourier1 (frameAnalysis h ξ β j) ζ =
      ((h * h^(-(1/2:ℝ)) : ℝ) : ℂ) * character (-(j*(h*(ζ-ξ)))) * β (h*(ζ-ξ)) := by
  rw [fourier1, l10_subst hh (h*j)]
  have hpt : ∀ w : ℝ, frameAnalysis h ξ β j (h*w + h*j) * character (-(h*w + h*j) * ζ) =
      ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * character (-(j*(h*(ζ-ξ)))) *
        (inverse1 β w * character (-w * (h*(ζ-ξ)))) := by
    intro w
    simp only [frameAnalysis]
    have e1 : (h*w + h*j)/h - j = w := by field_simp; ring
    rw [e1]
    have e2 : ξ * (h*w + h*j) = -(j*(h*(ζ-ξ))) + (-w * (h*(ζ-ξ)) + (h*w+h*j)*ζ) := by ring
    rw [e2, character_add, character_add, show -(h*w + h*j) * ζ = -((h*w+h*j)*ζ) by ring]
    have e3 : character ((h*w+h*j)*ζ) * character (-((h*w+h*j)*ζ)) = 1 := by
      rw [← character_add, add_neg_cancel, l10_char_eq]; simp
    calc _ = ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * character (-(j*(h*(ζ-ξ)))) *
        (inverse1 β w * character (-w * (h*(ζ-ξ)))) *
          (character ((h*w+h*j)*ζ) * character (-((h*w+h*j)*ζ))) := by ring
      _ = _ := by rw [e3, mul_one]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hf : ∫ w, inverse1 β w * character (-w * (h*(ζ-ξ))) = β (h*(ζ-ξ)) := by
    have := congrFun (l10_inversion hβ) (h*(ζ-ξ))
    rw [fourier1] at this; exact this
  rw [hf, Complex.real_smul]; push_cast; ring

/-- The synthesis profile. -/
def l10G (h ξ : ℝ) (β m : ℝ → ℂ) (x u : ℝ) : ℂ :=
  m (h⁻¹*u+ξ) * β u * character (x*(h⁻¹*u+ξ))

lemma l10_supp {β : ℝ → ℂ} (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2))) {u : ℝ}
    (hu : u ∉ Ioc (-1/2:ℝ) (-1/2+1)) : β u = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h; apply hu
  have := hβ.2.2 h
  exact ⟨this.1, by linarith [this.2]⟩

lemma l10_synth (h ξ : ℝ) (hh : 0 < h) (β : ℝ → ℂ) (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (m : ℝ → ℂ) (j : ℤ) (x : ℝ) :
    frameSynthesis h ξ β m j x = ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * l10Fc (-1/2) (l10G h ξ β m x) j := by
  simp only [frameSynthesis, multiplier1, inverse1]
  rw [l10_subst (inv_pos.mpr hh) ξ]
  simp_rw [l10_fourier_fA h ξ hh β hβ]
  rw [l10Fc, setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
    simp [l10G, l10_supp hβ hu]), Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : h * (h⁻¹ * u + ξ - ξ) = u := by field_simp; ring
  simp only [e, l10G]
  have hp : (h⁻¹ : ℝ) * (h * h^(-(1/2:ℝ))) = h^(-(1/2:ℝ)) := by field_simp
  calc _ = (((h⁻¹ : ℝ) * (h * h^(-(1/2:ℝ))) : ℝ) : ℂ) * (character (-(j*u)) *
      (m (h⁻¹ * u + ξ) * β u * character (x * (h⁻¹ * u + ξ)))) := by push_cast; ring
    _ = _ := by rw [hp]

/-- The analysis profile (conjugated). -/
def l10F (h ξ : ℝ) (β : ℝ → ℂ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  conj (fourier1 f (h⁻¹*u+ξ)) * β u

lemma l10_output (h ξ : ℝ) (hh : 0 < h) (β : ℝ → ℂ) (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (hreal : ∀ u, (β u).im = 0) (m f : ℝ → ℂ) (x : ℝ) :
    frameOutput h ξ β m f x = ((h⁻¹ : ℝ) : ℂ) * ∫ u in Ioc (-1/2:ℝ) (-1/2+1),
      conj (l10F h ξ β f u) * l10G h ξ β m x u := by
  rw [frameOutput, l10_subst (inv_pos.mpr hh) ξ, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by simp [l10G, l10_supp hβ hu]), Complex.real_smul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : h * (h⁻¹ * u + ξ - ξ) = u := by field_simp; ring
  have hβc : conj (β u) = β u := Complex.conj_eq_iff_im.mpr (hreal u)
  simp only [e, l10G, l10F, map_mul, RCLike.conj_conj, hβc]
  ring

lemma l10_coeff (h ξ : ℝ) (hh : 0 < h) (β : ℝ → ℂ) (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (hreal : ∀ u, (β u).im = 0) (f : SchwartzMap ℝ ℂ) (j : ℤ) :
    coeff f (frameAnalysis h ξ β j) =
      ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * conj (l10Fc (-1/2) (l10F h ξ β f) j) := by
  have hβc : ∀ u, conj (β u) = β u := fun u => Complex.conj_eq_iff_im.mpr (hreal u)
  have hβcont : Continuous β := (hβ.1 0).continuous
  have hβi : Integrable β := hβcont.integrable_of_hasCompactSupport hβ.2.1
  set K : ℝ → ℝ → ℂ := fun y ζ => f y * β ζ * character (-(ξ*y) - (y/h - j)*ζ)
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hp : Integrable (fun z : ℝ × ℝ => f z.1 * β z.2) (volume.prod volume) :=
      f.integrable.mul_prod hβi
    refine hp.mono ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [K, Function.uncurry_def]
      have := continuous_character
      fun_prop
    · show ‖f z.1 * β z.2 * character _‖ ≤ _
      rw [norm_mul, norm_character, mul_one, norm_mul]
  have h1 : coeff f (frameAnalysis h ξ β j) =
      ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * ∫ y, ∫ ζ, K y ζ := by
    rw [coeff, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [frameAnalysis, inverse1, map_mul, Complex.conj_ofReal, ← integral_conj,
      l10_char_conj]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [K, hβc]
    rw [show -(ξ*y) - (y/h - j)*ζ = -(ξ*y) + -((y/h-j)*ζ) by ring, character_add]
    ring
  rw [h1, integral_integral_swap hK]
  congr 1
  rw [l10Fc, ← integral_conj, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by simp [l10F, l10_supp hβ hu])]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have hpt : ∀ y, K y ζ = (β ζ * character (j*ζ)) * (f y * character (-y * (h⁻¹*ζ+ξ))) := by
    intro y
    simp only [K]
    rw [show -(ξ*y) - (y/h - j)*ζ = j*ζ + -y * (h⁻¹*ζ+ξ) by field_simp; ring, character_add]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  simp only [l10F, map_mul, l10_char_conj, RCLike.conj_conj, hβc, fourier1, neg_neg]
  ring

lemma l10_memLp {F : ℝ → ℂ} (hF : Measurable F) (C : ℝ) (hC : ∀ u, ‖F u‖ ≤ C) (a : ℝ) :
    MemLp F 2 (volume.restrict (Ioc a (a+1))) :=
  MemLp.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

lemma l10_pointwise (h ξ : ℝ) (hh : 0 < h)
    (β : ℝ → ℂ) (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (hreal : ∀ u, (β u).im = 0) (f : SchwartzMap ℝ ℂ) (B Cβ : ℝ) (hCβ : ∀ u, ‖β u‖ ≤ Cβ)
    (m : ℝ → ℂ) (hm : Measurable m) (hmB : ∀ ζ, ‖m ζ‖ ≤ B) (x : ℝ) :
    Summable (fun j : ℤ => ‖frameSynthesis h ξ β m j x‖^2) ∧
    ∑' j : ℤ, ‖frameSynthesis h ξ β m j x‖^2 ≤ (h^(-(1/2:ℝ)))^2 * (B*Cβ)^2 ∧
    HasSum (fun j : ℤ ↦ coeff f (frameAnalysis h ξ β j)*frameSynthesis h ξ β m j x)
        (frameOutput h ξ β m f x) := by
  set p : ℝ := h^(-(1/2:ℝ)) with hp
  have hβcont : Continuous β := (hβ.1 0).continuous
  have hG : Measurable (l10G h ξ β m x) := by
    unfold l10G
    have h1 : Measurable fun u : ℝ => m (h⁻¹*u+ξ) := hm.comp (by fun_prop)
    have h2 : Continuous fun u : ℝ => character (x*(h⁻¹*u+ξ)) := continuous_character.comp (by fun_prop)
    exact (h1.mul hβcont.measurable).mul h2.measurable
  have hGb : ∀ u, ‖l10G h ξ β m x u‖ ≤ B*Cβ := by
    intro u
    simp only [l10G, norm_mul, norm_character, mul_one]
    exact mul_le_mul (hmB _) (hCβ u) (norm_nonneg _) ((norm_nonneg _).trans (hmB 0))
  have hGL := l10_memLp hG _ hGb (-1/2)
  have hf1 : Continuous (fourier1 f) := by
    rw [l10_fourier1_eq, ← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
  have hFm : Measurable (l10F h ξ β f) := by
    unfold l10F
    exact ((Complex.continuous_conj.comp (hf1.comp (by fun_prop))).mul hβcont).measurable
  have hFb : ∀ u, ‖l10F h ξ β f u‖ ≤ (∫ y, ‖f y‖) * Cβ := by
    intro u
    simp only [l10F, norm_mul, RCLike.norm_conj]
    refine mul_le_mul ?_ (hCβ u) (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    rw [l10_fourier1_eq]; exact Real.norm_fourier_le_integral_norm _ _
  have hFL := l10_memLp hFm _ hFb (-1/2)
  obtain ⟨hs, hsle⟩ := l10_sq (-1/2) hGL _ hGb
  have hnorm : ∀ j : ℤ, ‖frameSynthesis h ξ β m j x‖^2 = p^2 * ‖l10Fc (-1/2) (l10G h ξ β m x) j‖^2 := by
    intro j
    rw [l10_synth h ξ hh β hβ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hnorm]; exact hs.mul_left _
  · simp_rw [hnorm]; rw [hs.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hsle (by positivity)
  · have hpar := (l10_parseval (-1/2) hFL hGL).mul_left ((h⁻¹ : ℝ) : ℂ)
    rw [← l10_output h ξ hh β hβ hreal] at hpar
    refine hpar.congr_fun fun j => ?_
    rw [l10_coeff h ξ hh β hβ hreal, l10_synth h ξ hh β hβ]
    have hpp : p * p = h⁻¹ := by
      rw [hp, ← Real.rpow_add hh]; norm_num; exact Real.rpow_neg_one h
    calc _ = ((p * p : ℝ) : ℂ) * (conj (l10Fc (-1/2) (l10F h ξ β f) j) *
        l10Fc (-1/2) (l10G h ξ β m x) j) := by push_cast; ring
      _ = _ := by rw [hpp]

/-- A fixed-frequency packet expansion. Absolute convergence and a uniform spatial tail for fixed f,h,xi. -/
theorem fixed_frequency_packet_parseval_identity (h ξ : ℝ) (hh : 0 < h)
    (β : ℝ → ℂ) (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (hreal : ∀ u, (β u).im = 0) (f : SchwartzMap ℝ ℂ) (B : ℝ) :
    (∀ m : ℝ → ℂ, Measurable m → (∀ ζ, ‖m ζ‖ ≤ B) → ∀ x,
      Summable (fun j : ℤ ↦ ‖coeff f (frameAnalysis h ξ β j)*frameSynthesis h ξ β m j x‖) ∧
      HasSum (fun j : ℤ ↦ coeff f (frameAnalysis h ξ β j)*frameSynthesis h ξ β m j x)
        (frameOutput h ξ β m f x)) ∧
    ∀ ε > 0, ∃ R : ℕ, ∀ m : ℝ → ℂ, Measurable m → (∀ ζ, ‖m ζ‖ ≤ B) →
      ∀ (S : Finset ℤ), Finset.Icc (-(R:ℤ)) (R:ℤ) ⊆ S → ∀ x,
        ‖(∑ j ∈ S, coeff f (frameAnalysis h ξ β j)*frameSynthesis h ξ β m j x)-
          frameOutput h ξ β m f x‖ < ε := by
  have hβcont : Continuous β := (hβ.1 0).continuous
  obtain ⟨Cβ, hCβ⟩ := hβcont.bounded_above_of_compact_support hβ.2.1
  have hCβ0 : 0 ≤ Cβ := (norm_nonneg _).trans (hCβ 0)
  -- the analysis coefficients are square summable
  set a : ℤ → ℂ := fun j => coeff f (frameAnalysis h ξ β j)
  have hf1 : Continuous (fourier1 f) := by
    rw [l10_fourier1_eq, ← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
  have hFm : Measurable (l10F h ξ β f) := by
    unfold l10F
    exact ((Complex.continuous_conj.comp (hf1.comp (by fun_prop))).mul hβcont).measurable
  have hFb : ∀ u, ‖l10F h ξ β f u‖ ≤ (∫ y, ‖f y‖) * Cβ := by
    intro u
    simp only [l10F, norm_mul, RCLike.norm_conj]
    refine mul_le_mul ?_ (hCβ u) (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    rw [l10_fourier1_eq]; exact Real.norm_fourier_le_integral_norm _ _
  obtain ⟨hsF, -⟩ := l10_sq (-1/2) (l10_memLp hFm _ hFb (-1/2)) _ hFb
  have ha : Summable fun j => ‖a j‖^2 := by
    have : ∀ j, ‖a j‖^2 = (h^(-(1/2:ℝ)))^2 * ‖l10Fc (-1/2) (l10F h ξ β f) j‖^2 := by
      intro j
      simp only [a]
      rw [l10_coeff h ξ hh β hβ hreal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_pow, RCLike.norm_conj]
    simp_rw [this]; exact hsF.mul_left _
  refine ⟨fun m hm hmB x => ?_, fun ε hε => ?_⟩
  · obtain ⟨hb, -, hsum⟩ := l10_pointwise h ξ hh β hβ hreal f B Cβ hCβ m hm hmB x
    refine ⟨?_, hsum⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((ha.add hb).div_const 2)
    rw [norm_mul]
    have := norm_nonneg (a j); have := norm_nonneg (frameSynthesis h ξ β m j x)
    nlinarith [sq_nonneg (‖a j‖ - ‖frameSynthesis h ξ β m j x‖)]
  · obtain ⟨R, hR⟩ := l10_tail a ha ((h^(-(1/2:ℝ)))^2 * (B*Cβ)^2) (by positivity) ε hε
    refine ⟨R, fun m hm hmB S hS x => ?_⟩
    obtain ⟨hb, hble, hsum⟩ := l10_pointwise h ξ hh β hβ hreal f B Cβ hCβ m hm hmB x
    exact hR _ _ hb hble hsum S hS

lemma l11_char_eq (u : ℝ) : character u = Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I) := rfl

lemma l11_fourier1_eq (f : ℝ → ℂ) : fourier1 f = 𝓕 f := by
  funext w
  rw [Real.fourier_real_eq, fourier1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, l11_char_eq]
  rw [mul_comm]; ring_nf

lemma l11_inverse1_eq (f : ℝ → ℂ) : inverse1 f = 𝓕⁻ f := by
  funext w
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq, inverse1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, l11_char_eq]
  rw [mul_comm]; ring_nf

lemma l11_inversion {β : ℝ → ℂ} {S : Set ℝ} (hβ : smoothCompact β S) :
    fourier1 (inverse1 β) = β := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) β := contDiff_infty.mpr hβ.1
  set βS := hβ.2.1.toSchwartzMap hs
  have hc : (βS : ℝ → ℂ) = β := rfl
  rw [l11_fourier1_eq, l11_inverse1_eq, ← hc]
  exact βS.continuous.fourier_fourierInv_eq βS.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 βS).integrable)

lemma l11_subst {a : ℝ} (ha : 0 < a) (c : ℝ) (F : ℝ → ℂ) :
    ∫ y, F y = a • ∫ w, F (a*w + c) := by
  have h1 := Measure.integral_comp_mul_left (fun y => F (y + c)) a
  have h2 := integral_add_right_eq_self (μ := (volume : Measure ℝ)) F c
  rw [h1, h2, smul_smul, abs_inv, abs_of_pos ha, mul_inv_cancel₀ ha.ne', one_smul]

lemma l11_fourier_fA (h ξ : ℝ) (hh : 0 < h) (β : ℝ → ℂ) {S : Set ℝ} (hβ : smoothCompact β S)
    (j : ℤ) (ζ : ℝ) :
    fourier1 (frameAnalysis h ξ β j) ζ =
      ((h * h^(-(1/2:ℝ)) : ℝ) : ℂ) * character (-(j*(h*(ζ-ξ)))) * β (h*(ζ-ξ)) := by
  rw [fourier1, l11_subst hh (h*j)]
  have hpt : ∀ w : ℝ, frameAnalysis h ξ β j (h*w + h*j) * character (-(h*w + h*j) * ζ) =
      ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * character (-(j*(h*(ζ-ξ)))) *
        (inverse1 β w * character (-w * (h*(ζ-ξ)))) := by
    intro w
    simp only [frameAnalysis]
    have e1 : (h*w + h*j)/h - j = w := by field_simp; ring
    rw [e1]
    have e2 : ξ * (h*w + h*j) = -(j*(h*(ζ-ξ))) + (-w * (h*(ζ-ξ)) + (h*w+h*j)*ζ) := by ring
    rw [e2, character_add, character_add, show -(h*w + h*j) * ζ = -((h*w+h*j)*ζ) by ring]
    have e3 : character ((h*w+h*j)*ζ) * character (-((h*w+h*j)*ζ)) = 1 := by
      rw [← character_add, add_neg_cancel, l11_char_eq]; simp
    calc _ = ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * character (-(j*(h*(ζ-ξ)))) *
        (inverse1 β w * character (-w * (h*(ζ-ξ)))) *
          (character ((h*w+h*j)*ζ) * character (-((h*w+h*j)*ζ))) := by ring
      _ = _ := by rw [e3, mul_one]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hf : ∫ w, inverse1 β w * character (-w * (h*(ζ-ξ))) = β (h*(ζ-ξ)) := by
    have := congrFun (l11_inversion hβ) (h*(ζ-ξ))
    rw [fourier1] at this; exact this
  rw [hf, Complex.real_smul]; push_cast; ring

lemma l11_ab {a β : ℝ → ℂ} (hβ1 : ∀ u ∈ tsupport a, β u = 1) (v : ℝ) : a v * β v = a v := by
  by_cases hv : v ∈ tsupport a
  · rw [hβ1 v hv, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hv, zero_mul]

lemma l11_schwartz {g : ℝ → ℂ} {S : Set ℝ} (hg : smoothCompact g S) :
    ∃ G : SchwartzMap ℝ ℂ, inverse1 g = G := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_infty.mpr hg.1
  set gS := hg.2.1.toSchwartzMap hs
  have hc : (gS : ℝ → ℂ) = g := rfl
  refine ⟨𝓕⁻ gS, ?_⟩
  rw [l11_inverse1_eq, SchwartzMap.fourierInv_coe, hc]

lemma l11_decay (g : SchwartzMap ℝ ℂ) (r N : ℕ) :
    ∃ C > 0, ∀ v : ℝ, ‖iteratedDeriv r g v‖ ≤ C * (1+|v|)^(-(N:ℤ)) := by
  set K := 2^N * (Finset.Iic (N,r)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  have hK : 0 ≤ K := by positivity
  refine ⟨K + 1, by linarith, fun v => ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, r)) le_rfl le_rfl g v
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
  have hpos : 0 < (1 + |v|)^N := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
  nlinarith [norm_nonneg (iteratedDeriv r (⇑g) v)]

lemma l11_scaled (g : SchwartzMap ℝ ℂ) (r N : ℕ) :
    ∃ C > 0, ∀ (h : ℝ) (j : ℤ) (y : ℝ), 0 < h →
      ‖iteratedDeriv r (fun y => ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * g (y/h - j)) y‖ ≤
        C*h^(-(1/2:ℝ)-r)*(1+|y/h-j|)^(-(N:ℤ)) := by
  obtain ⟨C, hC, hd⟩ := l11_decay g r N
  refine ⟨C, hC, fun h j y hh => ?_⟩
  set G : ℝ → ℂ := fun z => g (z - j)
  have hG : ContDiff ℝ r G := (g.smooth r).comp (by fun_prop)
  have hfun : (fun y => ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * g (y/h - j)) =
      fun y => (h^(-(1/2:ℝ)) : ℝ) • G (h⁻¹ * y) := by
    funext y; simp only [G, Complex.real_smul]; congr 2; ring
  rw [hfun, iteratedDeriv_fun_const_smul_field, iteratedDeriv_comp_const_smul hG,
    iteratedDeriv_comp_sub_const]
  simp only
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  have e1 : h⁻¹ * y - j = y/h - j := by ring
  rw [e1]
  have e2 : h^(-(1/2:ℝ)-r) = h^(-(1/2:ℝ)) * h⁻¹^r := by
    rw [Real.rpow_sub hh, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  rw [e2]
  have := hd (y/h - j)
  calc h^(-(1/2:ℝ)) * (h⁻¹^r * ‖iteratedDeriv r g (y/h - j)‖)
      ≤ h^(-(1/2:ℝ)) * (h⁻¹^r * (C * (1+|y/h-j|)^(-(N:ℤ)))) := by gcongr
    _ = _ := by ring

lemma l11_analysis (h ξ : ℝ) (β : ℝ → ℂ) (j : ℤ) :
    modulation (-ξ) (frameAnalysis h ξ β j) =
      fun y => ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * inverse1 β (y/h - j) := by
  funext y
  simp only [modulation, frameAnalysis]
  have : character (-ξ*y) * character (ξ*y) = 1 := by
    rw [← character_add, show -ξ*y + ξ*y = 0 by ring, l11_char_eq]; simp
  calc _ = (character (-ξ*y) * character (ξ*y)) * (((h^(-(1/2:ℝ)) : ℝ) : ℂ) * inverse1 β (y/h - j)) := by ring
    _ = _ := by rw [this, one_mul]

lemma l11_synthesis (h ξ : ℝ) (hh : 0 < h) (a β : ℝ → ℂ) {S : Set ℝ} (hβ : smoothCompact β S)
    (hβ1 : ∀ u ∈ tsupport a, β u = 1) (j : ℤ) :
    modulation (-ξ) (frameSynthesis h ξ β (fun ζ ↦ a (h*(ζ-ξ))) j) =
      fun y => ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * inverse1 a (y/h - j) := by
  funext y
  simp only [modulation, frameSynthesis, multiplier1]
  rw [inverse1, l11_subst (inv_pos.mpr hh) ξ]
  simp_rw [l11_fourier_fA h ξ hh β hβ]
  rw [inverse1, Complex.real_smul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : h * (h⁻¹ * u + ξ - ξ) = u := by field_simp; ring
  simp only [e]
  have hab := l11_ab hβ1 u
  have hp : (h⁻¹ : ℝ) * (h * h^(-(1/2:ℝ))) = h^(-(1/2:ℝ)) := by field_simp
  have hc : character (-ξ*y) * character (-(j*u)) * character (y * (h⁻¹ * u + ξ)) =
      character ((y/h - j) * u) := by
    rw [← character_add, ← character_add]; congr 1; field_simp; ring
  calc _ = (((h⁻¹ : ℝ) * (h * h^(-(1/2:ℝ))) : ℝ) : ℂ) * (a u * β u) *
      (character (-ξ*y) * character (-(j*u)) * character (y * (h⁻¹ * u + ξ))) := by
        push_cast; ring
    _ = _ := by rw [hp, hab, hc]; ring

/-- A compactly supported smooth multiplier has adapted synthesis packets. -/
theorem smooth_local_multiplier_packet_adaptation (a β : ℝ → ℂ)
    (ha : smoothCompact a (Ioo (-1/2:ℝ) (1/2)))
    (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (hβ1 : ∀ u ∈ tsupport a, β u = 1) :
    (∀ h ξ, 0 < h → ∀ (f : SchwartzMap ℝ ℂ) x,
      frameOutput h ξ β (fun ζ ↦ a (h*(ζ-ξ))) f x = multiplier1 (fun ζ ↦ a (h*(ζ-ξ))) f x) ∧
    ∀ r N : ℕ, ∃ C > 0, ∀ (h ξ : ℝ) (j : ℤ) (y : ℝ), 0 < h →
      ‖iteratedDeriv r (modulation (-ξ) (frameAnalysis h ξ β j)) y‖ ≤
        C*h^(-(1/2:ℝ)-r)*(1+|y/h-j|)^(-(N:ℤ)) ∧
      ‖iteratedDeriv r (modulation (-ξ) (frameSynthesis h ξ β (fun ζ ↦ a (h*(ζ-ξ))) j)) y‖ ≤
        C*h^(-(1/2:ℝ)-r)*(1+|y/h-j|)^(-(N:ℤ)) := by
  refine ⟨fun h ξ hh f x => ?_, fun r N => ?_⟩
  · simp only [frameOutput, multiplier1, inverse1]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    have hab := l11_ab hβ1 (h*(ζ-ξ))
    calc _ = (a (h*(ζ-ξ)) * β (h*(ζ-ξ))) * β (h*(ζ-ξ)) * fourier1 f ζ * character (x*ζ) := by ring
      _ = _ := by rw [hab, hab]
  · obtain ⟨Gβ, hGβ⟩ := l11_schwartz hβ
    obtain ⟨Ga, hGa⟩ := l11_schwartz ha
    obtain ⟨C1, hC1, h1⟩ := l11_scaled Gβ r N
    obtain ⟨C2, hC2, h2⟩ := l11_scaled Ga r N
    refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun h ξ j y hh => ⟨?_, ?_⟩⟩
    · rw [l11_analysis, hGβ]
      refine (h1 h j y hh).trans ?_
      gcongr; exact le_max_left _ _
    · rw [l11_synthesis h ξ hh a β hβ hβ1, hGa]
      refine (h2 h j y hh).trans ?_
      gcongr; exact le_max_right _ _

end RectangleFourierSum.Internal
