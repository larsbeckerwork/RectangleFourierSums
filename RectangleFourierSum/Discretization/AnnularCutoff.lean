module

public import RectangleFourierSum.Diagonal

@[expose] public section

/-! # Annular cutoffs and the rectangle multiplier

The annular cutoff, smooth and band replacement terms, reflected band pieces, and
the rectangle-symbol decomposition with bounds for the non-corner terms. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform

namespace RectangleFourierSum.Internal.Discretization
open RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ### The annular cutoff -/

/-- The properties of the fixed even cutoff `β = ψ̂₀` chosen in
    `annular_cutoff_with_grid_margin`. -/
def IsK01Cutoff (β : ℝ → ℂ) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r β) ∧ (∀ u, β (-u) = β u) ∧ (∀ u, (β u).im = 0) ∧
  (∀ u ∈ Icc (-5/32 : ℝ) (5/32), β u = 1) ∧ tsupport β ⊆ Ioo (-7/32 : ℝ) (7/32)

/-- `A(z) = -π i sgn(z) (β(z/8192) - β(z/4096))`. -/
def cutoffA (β : ℝ → ℂ) (z : ℝ) : ℂ :=
  -(Real.pi : ℂ) * Complex.I * (realSign z : ℂ) * (β (z / 8192) - β (z / 4096))

/-- `q_k(v) = -π i sgn(v) (β(2^{k-1} v) - β(2^k v))`. -/
def qk (β : ℝ → ℂ) (k : ℤ) (v : ℝ) : ℂ :=
  -(Real.pi : ℂ) * Complex.I * (realSign v : ℂ) * (β (pow2 (k-1) * v) - β (pow2 k * v))

lemma k01_realSign_pos {v : ℝ} (hv : 0 < v) : realSign v = 1 := by simp [realSign, hv]

lemma k01_realSign_neg {v : ℝ} (hv : v < 0) : realSign v = -1 := by
  simp [realSign, hv, not_lt.2 hv.le]

lemma k01_realSign_mul {c : ℝ} (hc : 0 < c) (v : ℝ) : realSign (c * v) = realSign v := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · rw [k01_realSign_neg h, k01_realSign_neg (mul_neg_of_pos_of_neg hc h)]
  · simp
  · rw [k01_realSign_pos h, k01_realSign_pos (mul_pos hc h)]

/-- `sgn(v) f(v)` is smooth when `f` is smooth and vanishes near `0`. -/
lemma k01_sign_mul_contDiff {f : ℝ → ℂ} {r : ℕ} (hf : ContDiff ℝ r f) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ v, |v| < δ → f v = 0) : ContDiff ℝ r (fun v ↦ (realSign v : ℂ) * f v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : (fun v ↦ (realSign v : ℂ) * f v) =ᶠ[𝓝 x] fun v ↦ -f v := by
      filter_upwards [Iio_mem_nhds hx] with v hv
      rw [k01_realSign_neg hv]; simp
    exact hf.neg.contDiffAt.congr_of_eventuallyEq this
  · have : (fun v ↦ (realSign v : ℂ) * f v) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with v hv
      rw [h0 v (abs_lt.2 hv)]; simp
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have : (fun v ↦ (realSign v : ℂ) * f v) =ᶠ[𝓝 x] fun v ↦ f v := by
      filter_upwards [Ioi_mem_nhds hx] with v hv
      rw [k01_realSign_pos hv]; simp
    exact hf.contDiffAt.congr_of_eventuallyEq this

/-- A function vanishing for `|v| > R` has topological support in `[-R, R]`. -/
lemma k01_tsupport_subset {f : ℝ → ℂ} {R : ℝ} (h : ∀ v, R < |v| → f v = 0) :
    tsupport f ⊆ Icc (-R) R := by
  refine closure_minimal (fun v hv ↦ ?_) isClosed_Icc
  by_contra hc
  apply hv
  apply h
  rw [mem_Icc, not_and_or, not_le, not_le] at hc
  rcases hc with hc | hc
  · have := neg_abs_le v; linarith
  · linarith [le_abs_self v]

lemma k01_hasCompactSupport {f : ℝ → ℂ} {R : ℝ} (h : ∀ v, R < |v| → f v = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun v hv ↦ by
    apply h
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv | hv
    · have := neg_abs_le v; linarith
    · linarith [le_abs_self v]

/-- The explicit even cutoff `smoothTransition ((36 - 1024 u²)/11)`. -/
def k01Beta (u : ℝ) : ℂ := (Real.smoothTransition ((36 - 1024 * u ^ 2) / 11) : ℂ)

lemma k01_exists : IsK01Cutoff k01Beta := by
  refine ⟨fun r ↦ ?_, fun u ↦ by simp [k01Beta], fun u ↦ by simp [k01Beta], fun u hu ↦ ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff (n := r)).comp (by fun_prop))
  · rw [mem_Icc] at hu
    have : u ^ 2 ≤ 25 / 1024 := by nlinarith [hu.1, hu.2]
    simp only [k01Beta]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
    simp
  · refine (k01_tsupport_subset (R := 6/32) fun v hv ↦ ?_).trans
      (Icc_subset_Ioo (by norm_num) (by norm_num))
    have : 36 / 1024 < v ^ 2 := by
      have h0 : (0:ℝ) ≤ 6/32 := by norm_num
      have := mul_self_lt_mul_self h0 hv
      rw [abs_mul_abs_self] at this
      nlinarith
    simp only [k01Beta]
    rw [Real.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ (by norm_num)]; linarith)]
    simp

/-- A cutoff with the stated plateau and support exists; for every such cutoff the
    hypotheses of `interval_multiplier_smooth_remainder` hold, `Φ̂(v) = β(v/32)` is an admissible smooth truncation, the
    annular pieces rescale as `q_k(v) = A(2^{k+12} v)`, `A` is smooth, and
    `supp A ⊆ {640 ≤ |z| ≤ 1792}`. -/
theorem annular_cutoff_with_grid_margin :
    (∃ β : ℝ → ℂ, IsK01Cutoff β) ∧
    ∀ β : ℝ → ℂ, IsK01Cutoff β →
      smoothCompact β (Ioo (-1/4 : ℝ) (1/4)) ∧ (∀ u, |u| ≤ 1/8 → β u = 1) ∧
      smoothCompact (fun v ↦ β (v / 32)) (Ioo (-8) 8) ∧
      (∀ u ∈ Icc (-4 : ℝ) 4, β (u / 32) = 1) ∧
      (∀ (k : ℤ) (v : ℝ), qk β k v = cutoffA β (pow2 (k+12) * v)) ∧
      (∀ r : ℕ, ContDiff ℝ r (cutoffA β)) ∧
      (∀ z, cutoffA β z ≠ 0 → 640 ≤ |z| ∧ |z| ≤ 1792) := by
  refine ⟨⟨k01Beta, k01_exists⟩, fun β hβ ↦ ?_⟩
  obtain ⟨hs, -, -, hp, ht⟩ := hβ
  have hz : ∀ v, 7/32 ≤ |v| → β v = 0 := by
    intro v hv
    by_contra h
    have := ht (subset_tsupport _ h)
    rw [mem_Ioo] at this
    have : |v| < 7/32 := abs_lt.2 ⟨by linarith [this.1], this.2⟩
    linarith
  have hp' : ∀ v, |v| ≤ 5/32 → β v = 1 := fun v hv ↦ by rw [abs_le] at hv; exact hp v (mem_Icc.2 ⟨by linarith [hv.1], hv.2⟩)
  have habs : ∀ (z c : ℝ), 0 < c → |z / c| = |z| / c := fun z c hc ↦ by
    rw [abs_div, abs_of_pos hc]
  refine ⟨⟨hs, k01_hasCompactSupport (R := 7/32) fun v hv ↦ hz v hv.le,
      ht.trans (Ioo_subset_Ioo (by norm_num) (by norm_num))⟩,
    fun u hu ↦ hp' u (by linarith), ⟨fun r ↦ (hs r).comp (contDiff_id.div_const 32), ?_, ?_⟩,
    fun u hu ↦ hp' _ ?_, fun k v ↦ ?_, fun r ↦ ?_, fun z hz0 ↦ ?_⟩
  · refine k01_hasCompactSupport (R := 7) fun v hv ↦ hz _ ?_
    rw [habs v 32 (by norm_num)]; linarith
  · refine (k01_tsupport_subset (R := 7) fun v hv ↦ hz _ ?_).trans
      (Icc_subset_Ioo (by norm_num) (by norm_num))
    rw [habs v 32 (by norm_num)]; linarith
  · rw [habs u 32 (by norm_num)]
    have := abs_le.2 (mem_Icc.1 hu)
    linarith
  · have h2 : pow2 (k + 12) = pow2 k * 4096 := by
      unfold pow2; rw [zpow_add₀ (by norm_num)]; norm_num
    have h3 : pow2 (k - 1) = pow2 k / 2 := by
      unfold pow2; rw [zpow_sub₀ (by norm_num)]; norm_num
    unfold qk cutoffA
    rw [k01_realSign_mul (pow2_pos (k+12)) v, h2, h3]
    congr 3 <;> ring
  · have : cutoffA β = fun z ↦ (-(Real.pi : ℂ) * Complex.I) *
        ((realSign z : ℂ) * (β (z / 8192) - β (z / 4096))) := by
      funext z; unfold cutoffA; ring
    rw [this]
    refine contDiff_const.mul (k01_sign_mul_contDiff
      (((hs r).comp (contDiff_id.div_const _)).sub ((hs r).comp (contDiff_id.div_const _)))
      (by norm_num : (0:ℝ) < 640) fun v hv ↦ ?_)
    show β (v / 8192) - β (v / 4096) = 0
    rw [hp' _ (by rw [habs v _ (by norm_num)]; linarith),
      hp' _ (by rw [habs v _ (by norm_num)]; linarith), sub_self]
  · by_contra hc
    apply hz0
    unfold cutoffA
    rw [not_and_or, not_le, not_le] at hc
    rcases hc with hc | hc
    · rw [hp' _ (by rw [habs z _ (by norm_num)]; linarith),
        hp' _ (by rw [habs z _ (by norm_num)]; linarith), sub_self, mul_zero]
    · rw [hz _ (by rw [habs z _ (by norm_num)]; linarith),
        hz _ (by rw [habs z _ (by norm_num)]; linarith), sub_self, mul_zero]

/-! ### Smooth and band replacement terms -/

/-- The band index `ℓ` with `t ∈ [2^ℓ, 2^{ℓ+1})`. -/
def bandIndex (t : ℝ) : ℤ := Int.log 2 t

/-- The edge multiplier `-π i sgn(ξ-τ) β((ξ-τ)/s)` of `interval_multiplier_smooth_remainder`
    at the fixed band scale `s`. -/
def bandEdge (β : ℝ → ℂ) (s τ ξ : ℝ) : ℂ :=
  -(Real.pi : ℂ) * Complex.I * (realSign (ξ - τ) : ℂ) * β ((ξ - τ) / s)

/-- The sum of the four corner symbols of the product expansion
    (`interval_multiplier_smooth_remainder`) of the rectangle
    `[-t,t] × [-t²,t²]`, with the parameter-dependent cutoffs replaced by the fixed band
    cutoffs at scales `2^ℓ` and `2^{2ℓ}`, `ℓ = bandIndex t`. -/
def cornerSymbol (β : ℝ → ℂ) (t : ℝ) (ξ : Plane) : ℂ :=
  let ℓ := bandIndex t
  ∑ ε₀ ∈ ({1, -1} : Finset ℝ), ∑ ε₁ ∈ ({1, -1} : Finset ℝ),
    ((ε₀ * ε₁ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 *
      bandEdge β (pow2 ℓ) (ε₀ * t) (ξ 0) * bandEdge β (pow2 (2 * ℓ)) (ε₁ * t ^ 2) (ξ 1)

/-- The Fourier integral of the four band-corner terms. -/
def cornerPartial (β : ℝ → ℂ) (t : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ ξ, cornerSymbol β t ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

lemma k02_dyad (r u : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (r * (1 + (r * u) ^ 2)⁻¹) ≤
      ∑' j : ℕ, ENNReal.ofReal (4 * (1/4 : ℝ) ^ j * r) *
        (Icc (-(2 ^ j / r)) (2 ^ j / r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
  have hw : (1 + (r * u) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  rcases le_or_gt |r * u| 1 with h1 | h1
  · refine le_trans ?_ (ENNReal.le_tsum 0)
    have hu : u ∈ Icc (-(2 ^ 0 / r)) (2 ^ 0 / r) := by
      rw [abs_mul, abs_of_pos hr] at h1
      have : |u| ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
      rw [abs_le] at this
      simpa using this
    rw [indicator_of_mem hu, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [pow_zero, mul_one]
    nlinarith
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1.le (by norm_num : (1:ℝ) < 2)
    refine le_trans ?_ (ENNReal.le_tsum (n + 1))
    have hu : u ∈ Icc (-(2 ^ (n+1) / r)) (2 ^ (n+1) / r) := by
      rw [abs_mul, abs_of_pos hr] at hn2
      have : |u| ≤ 2 ^ (n+1) / r := by rw [le_div_iff₀ hr]; linarith
      rw [abs_le] at this
      exact ⟨this.1, this.2⟩
    rw [indicator_of_mem hu, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx2 : ((2:ℝ) ^ n) ^ 2 ≤ (r * u) ^ 2 := by
      rw [← sq_abs (r * u)]; exact pow_le_pow_left₀ (by positivity) hn1 2
    have h44 : ((2:ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : (4 : ℝ) * (1/4) ^ (n+1) = (((2:ℝ) ^ n) ^ 2)⁻¹ := by
      rw [h44, pow_succ, one_div, inv_pow]; field_simp
    rw [h4]
    have hpos : 0 < ((2:ℝ) ^ n) ^ 2 := by positivity
    have : (1 + (r * u) ^ 2)⁻¹ ≤ (((2:ℝ) ^ n) ^ 2)⁻¹ :=
      inv_anti₀ hpos (by linarith)
    nlinarith

lemma k02_box_closed (a b : Plane) : IsClosed {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

lemma k02_box (F : Plane → ℝ) (x : Plane) (R0 R1 : ℝ) (h0 : 0 < R0) (h1 : 0 < R1) :
    ∫⁻ y, (Icc (-R0) R0).indicator (fun _ ↦ (1:ℝ≥0∞)) (y 0) *
      (Icc (-R1) R1).indicator (fun _ ↦ (1:ℝ≥0∞)) (y 1) * ENNReal.ofReal |F (x - y)| ≤
      ENNReal.ofReal (4 * R0 * R1) * strongMaximal F x := by
  set a : Plane := point (x 0 - R0) (x 1 - R1)
  set b : Plane := point (x 0 + R0) (x 1 + R1)
  set B := {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)} with hB
  rw [← lintegral_sub_left_eq_self _ x]
  have e : ∀ y : Plane, (Icc (-R0) R0).indicator (fun _ ↦ (1:ℝ≥0∞)) ((x - y) 0) *
      (Icc (-R1) R1).indicator (fun _ ↦ (1:ℝ≥0∞)) ((x - y) 1) * ENNReal.ofReal |F (x - (x - y))| =
      B.indicator (fun y ↦ ENNReal.ofReal |F y|) y := by
    intro y
    simp only [sub_sub_cancel, PiLp.sub_apply]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have h0' := hy 0
      have h1' := hy 1
      simp only [a, b, RectangleFourierSum.Internal.Maximal.m02_point0, RectangleFourierSum.Internal.Maximal.m02_point1,
        mem_Icc] at h0' h1'
      rw [indicator_of_mem (by rw [mem_Icc]; constructor <;> linarith),
        indicator_of_mem (by rw [mem_Icc]; constructor <;> linarith)]
      simp
    · rw [indicator_of_notMem hy]
      have : ¬ ((x 0 - y 0) ∈ Icc (-R0) R0 ∧ (x 1 - y 1) ∈ Icc (-R1) R1) := by
        intro ⟨c0, c1⟩
        apply hy
        intro i
        rw [mem_Icc] at c0 c1
        fin_cases i
        · simp only [a, b, mem_Icc]
          constructor <;> simp <;> linarith
        · simp only [a, b, mem_Icc]
          constructor <;> simp <;> linarith
      rw [not_and_or] at this
      rcases this with h | h
      · rw [indicator_of_notMem h]; simp
      · rw [indicator_of_notMem h]; simp
  simp_rw [e]
  rw [lintegral_indicator (k02_box_closed a b).measurableSet]
  have hab : ∀ i, a i < b i := by
    intro i; fin_cases i
    · simp [a, b]; linarith
    · simp [a, b]; linarith
  have hx : ∀ i, x i ∈ Icc (a i) (b i) := by
    intro i; fin_cases i
    · simp [a, b, mem_Icc]; linarith
    · simp [a, b, mem_Icc]; linarith
  have harea : (b 0 - a 0) * (b 1 - a 1) = 4 * R0 * R1 := by
    simp [a, b]; ring
  have hle : (∫⁻ y in B, ENNReal.ofReal |F y|) / ENNReal.ofReal (4 * R0 * R1) ≤
      strongMaximal F x := by
    rw [← harea]
    unfold strongMaximal
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))
  have hne : ENNReal.ofReal (4 * R0 * R1) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [ENNReal.div_le_iff hne ENNReal.ofReal_ne_top] at hle
  rw [mul_comm]; exact hle

lemma k02_hcs_iter (σ : ℝ → ℂ) (h : HasCompactSupport σ) :
    ∀ k : ℕ, HasCompactSupport (iteratedDeriv k σ)
  | 0 => by simpa using h
  | k + 1 => by rw [iteratedDeriv_succ]; exact (k02_hcs_iter σ h k).deriv

lemma k02_tsupp_iter (σ : ℝ → ℂ) : ∀ k : ℕ, tsupport (iteratedDeriv k σ) ⊆ tsupport σ
  | 0 => by simp
  | k + 1 => by rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans (k02_tsupp_iter σ k)

lemma k02_kernel_strong (F : Plane → ℝ) (hF : Measurable F) (k0 k1 : ℝ → ℂ) (A0 A1 r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    (hk0 : ∀ u, ‖k0 u‖ ≤ A0 * (r * (1 + (r * u) ^ 2)⁻¹))
    (hk1 : ∀ u, ‖k1 u‖ ≤ A1 * (s * (1 + (s * u) ^ 2)⁻¹)) (x : Plane) :
    ∫⁻ y, ‖k0 (y 0)‖ₑ * ‖k1 (y 1)‖ₑ * ENNReal.ofReal |F (x - y)| ≤
      ENNReal.ofReal (256 * A0 * A1) * strongMaximal F x := by
  set I : ℝ → ℕ → ℝ → ℝ≥0∞ := fun r j u ↦
    (Icc (-(2 ^ j / r)) (2 ^ j / r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) u with hI
  set c : ℝ → ℕ → ℝ≥0∞ := fun r j ↦ ENNReal.ofReal (4 * (1/4 : ℝ) ^ j * r) with hc
  have hb : ∀ (A r : ℝ) (k : ℝ → ℂ), 0 < r → 0 ≤ A →
      (∀ u, ‖k u‖ ≤ A * (r * (1 + (r * u) ^ 2)⁻¹)) →
      ∀ u, ‖k u‖ₑ ≤ ENNReal.ofReal A * ∑' j, c r j * I r j u := by
    intro A r k hr hA hk u
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖k u‖ ≤ ENNReal.ofReal (A * (r * (1 + (r * u) ^ 2)⁻¹)) :=
          ENNReal.ofReal_le_ofReal (hk u)
      _ = ENNReal.ofReal A * ENNReal.ofReal (r * (1 + (r * u) ^ 2)⁻¹) := ENNReal.ofReal_mul hA
      _ ≤ _ := by gcongr; exact k02_dyad r u hr
  set M := strongMaximal F x with hM
  have hmI : ∀ r j, Measurable (I r j) := fun r j ↦ measurable_const.indicator measurableSet_Icc
  have hc0 : Continuous (fun y : Plane ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun y : Plane ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hFm : Measurable (fun y : Plane ↦ ENNReal.ofReal |F (x - y)|) :=
    ENNReal.measurable_ofReal.comp ((hF.comp (measurable_const.sub measurable_id)).abs)
  set K : ℝ≥0∞ := ENNReal.ofReal A0 * ENNReal.ofReal A1 with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set G : ℕ → ℕ → Plane → ℝ≥0∞ := fun j k y ↦
    c r j * c s k * (I r j (y 0) * I s k (y 1) * ENNReal.ofReal |F (x - y)|) with hG
  have hGm : ∀ j k, Measurable (G j k) := fun j k ↦
    measurable_const.mul ((((hmI r j).comp hc0.measurable).mul
      ((hmI s k).comp hc1.measurable)).mul hFm)
  have hterm : ∀ j k, ∫⁻ y, G j k y ≤ ENNReal.ofReal (64 * (1/2 : ℝ) ^ j * (1/2 : ℝ) ^ k) * M := by
    intro j k
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    have hbox := k02_box F x (2 ^ j / r) (2 ^ k / s) (by positivity) (by positivity)
    calc c r j * c s k * ∫⁻ y, I r j (y 0) * I s k (y 1) * ENNReal.ofReal |F (x - y)|
        ≤ c r j * c s k * (ENNReal.ofReal (4 * (2 ^ j / r) * (2 ^ k / s)) * M) := by
          gcongr
      _ = ENNReal.ofReal (64 * (1/2 : ℝ) ^ j * (1/2 : ℝ) ^ k) * M := by
          rw [← mul_assoc, hc]
          simp only
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have e1 : ∀ n : ℕ, (1/4 : ℝ) ^ n * 2 ^ n = (1/2) ^ n := fun n ↦ by
            rw [← mul_pow]; norm_num
          calc 4 * (1/4 : ℝ) ^ j * r * (4 * (1/4) ^ k * s) * (4 * (2 ^ j / r) * (2 ^ k / s))
              = 64 * ((1/4 : ℝ) ^ j * 2 ^ j) * ((1/4) ^ k * 2 ^ k) := by
                field_simp; norm_num
            _ = _ := by rw [e1, e1]
  have hsum : ∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (64 * (1/2 : ℝ) ^ j * (1/2 : ℝ) ^ k) =
      ENNReal.ofReal 256 := by
    have hs1 : ∀ j : ℕ, Summable (fun k : ℕ ↦ 64 * (1/2 : ℝ) ^ j * (1/2 : ℝ) ^ k) := fun j ↦
      summable_geometric_two.mul_left _
    have hin : ∀ j : ℕ, ∑' k : ℕ, ENNReal.ofReal (64 * (1/2 : ℝ) ^ j * (1/2 : ℝ) ^ k) =
        ENNReal.ofReal (128 * (1/2 : ℝ) ^ j) := by
      intro j
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hs1 j), tsum_mul_left,
        tsum_geometric_two]
      congr 1; ring
    simp_rw [hin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
    norm_num
  calc ∫⁻ y, ‖k0 (y 0)‖ₑ * ‖k1 (y 1)‖ₑ * ENNReal.ofReal |F (x - y)|
      ≤ ∫⁻ y, (ENNReal.ofReal A0 * ∑' j, c r j * I r j (y 0)) *
          (ENNReal.ofReal A1 * ∑' k, c s k * I s k (y 1)) * ENNReal.ofReal |F (x - y)| := by
        refine lintegral_mono fun y ↦ ?_
        gcongr
        · exact hb A0 r k0 hr hA0 hk0 _
        · exact hb A1 s k1 hs hA1 hk1 _
    _ = ∫⁻ y, K * ∑' j, ∑' k, G j k y := by
        refine lintegral_congr fun y ↦ ?_
        have : ∀ j, ∑' k, G j k y = c r j * I r j (y 0) *
            ((∑' k, c s k * I s k (y 1)) * ENNReal.ofReal |F (x - y)|) := by
          intro j
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          congr 1; funext k; simp only [hG]; ring
        simp_rw [this]
        rw [ENNReal.tsum_mul_right]
        rw [hK]; ring
    _ = K * ∑' j, ∑' k, ∫⁻ y, G j k y := by
        rw [lintegral_const_mul' _ _ hKt, lintegral_tsum (fun j ↦ ?_)]
        · congr 1; congr 1; funext j
          exact lintegral_tsum (fun k ↦ (hGm j k).aemeasurable)
        · exact (Measurable.tsum fun k ↦ hGm j k).aemeasurable
    _ ≤ K * ∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (64 * (1/2 : ℝ) ^ j * (1/2 : ℝ) ^ k) * M := by
        gcongr with j k; exact hterm j k
    _ = ENNReal.ofReal (256 * A0 * A1) * M := by
        simp_rw [ENNReal.tsum_mul_right]
        rw [hsum, hK, ← ENNReal.ofReal_mul hA0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- One-dimensional kernel of a smooth compactly supported symbol. -/
lemma k02_ker1 (σ : ℝ → ℂ) (hσ : ∀ r : ℕ, ContDiff ℝ r σ) (hcs : HasCompactSupport σ) :
    ∃ k : ℝ → ℂ, Continuous k ∧ (∀ η, ∫ u, k u * character (-u * η) = σ η) ∧
      ∀ u, ‖k u‖ ≤ ((∫ v, ‖σ v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 σ v‖) *
        (1 + u ^ 2)⁻¹ := by
  set σS : SchwartzMap ℝ ℂ := hcs.toSchwartzMap (contDiff_infty.mpr hσ) with hσS
  have hσS' : (σS : ℝ → ℂ) = σ := rfl
  set kS : SchwartzMap ℝ ℂ := 𝓕⁻ σS
  refine ⟨kS, kS.continuous, fun η ↦ ?_, fun u ↦ ?_⟩
  · have h1 : ∫ u, kS u * character (-u * η) = fourier1 kS η := rfl
    rw [h1, l10_fourier1_eq, ← SchwartzMap.fourier_coe]
    simp [kS, hσS']
  · have hk : (kS : ℝ → ℂ) u = 𝓕 σ (-u) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, hσS']
    rw [hk]
    have hint : ∀ k ≤ 2, Integrable (iteratedDeriv k σ) := fun k hk ↦
      ((hσ k).continuous_iteratedDeriv' k).integrable_of_hasCompactSupport
        (k02_hcs_iter σ hcs k)
    have h := Real.one_add_sq_mul_norm_fourier_le (by exact_mod_cast hσ 2) hint (-u)
    rw [neg_sq] at h
    rw [mul_comm, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h

/-- Translated and dilated kernels. -/
lemma k02_ker_scale (σ k : ℝ → ℂ) (D : ℝ) (hkc : Continuous k)
    (hkσ : ∀ η, ∫ u, k u * character (-u * η) = σ η) (hkD : ∀ u, ‖k u‖ ≤ D * (1 + u ^ 2)⁻¹)
    (τ r : ℝ) (hr : 0 < r) :
    Continuous (fun u ↦ (r : ℂ) * character (τ * u) * k (r * u)) ∧
      Integrable (fun u ↦ (r : ℂ) * character (τ * u) * k (r * u)) ∧
      (∀ η, ∫ u, (r : ℂ) * character (τ * u) * k (r * u) * character (-u * η) = σ ((η - τ) / r)) ∧
      ∀ u, ‖(r : ℂ) * character (τ * u) * k (r * u)‖ ≤ D * (r * (1 + (r * u) ^ 2)⁻¹) := by
  have hD : 0 ≤ D := by
    have := (norm_nonneg _).trans (hkD 0); simp at this; exact this
  have hcont : Continuous (fun u ↦ (r : ℂ) * character (τ * u) * k (r * u)) :=
    (continuous_const.mul (continuous_character.comp (continuous_const.mul continuous_id))).mul
      (hkc.comp (continuous_const.mul continuous_id))
  have hbd : ∀ u, ‖(r : ℂ) * character (τ * u) * k (r * u)‖ ≤ D * (r * (1 + (r * u) ^ 2)⁻¹) := by
    intro u
    rw [norm_mul, norm_mul, norm_character, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      mul_one]
    calc r * ‖k (r * u)‖ ≤ r * (D * (1 + (r * u) ^ 2)⁻¹) := by gcongr; exact hkD _
      _ = _ := by ring
  refine ⟨hcont, ?_, fun η ↦ ?_, hbd⟩
  · have hi : Integrable (fun u : ℝ ↦ D * (r * (1 + (r * u) ^ 2)⁻¹)) := by
      have := (integrable_inv_one_add_sq.comp_mul_left' hr.ne').const_mul (D * r)
      refine this.congr (ae_of_all _ fun u ↦ ?_)
      simp only; ring
    exact hi.mono' hcont.aestronglyMeasurable (ae_of_all _ hbd)
  · have e : ∀ u, (r : ℂ) * character (τ * u) * k (r * u) * character (-u * η) =
        (r : ℂ) * (k (r * u) * character (-(r * u) * ((η - τ) / r))) := by
      intro u
      rw [show -(r * u) * ((η - τ) / r) = τ * u + -u * η by field_simp; ring, character_add]
      ring
    simp_rw [e]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun v ↦ k v * character (-v * ((η - τ) / r))) r, hkσ, abs_inv, abs_of_pos hr]
    rw [Complex.real_smul, ← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul]

lemma k02_c0 : Continuous (fun y : Plane ↦ y 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

lemma k02_c1 : Continuous (fun y : Plane ↦ y 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

lemma k02_prod_int (k0 k1 : ℝ → ℂ) (hk0i : Integrable k0) (hk1i : Integrable k1) :
    Integrable (fun y : Plane ↦ k0 (y 0) * k1 (y 1)) := by
  have h := hk0i.mul_prod hk1i
  refine (RectangleFourierSum.Internal.Maximal.m02_P_mp.integrable_comp_emb
    RectangleFourierSum.Internal.Maximal.m02P.measurableEmbedding
    (g := fun y : Plane ↦ k0 (y 0) * k1 (y 1))).1 ?_
  refine h.congr (ae_of_all _ fun p ↦ ?_)
  obtain ⟨u, v⟩ := p
  simp [RectangleFourierSum.Internal.Maximal.m02_P_apply]

lemma k02_sym_prod (k0 k1 σ0 σ1 : ℝ → ℂ)
    (hσ0 : ∀ η, ∫ u, k0 u * character (-u * η) = σ0 η)
    (hσ1 : ∀ η, ∫ u, k1 u * character (-u * η) = σ1 η) (ξ : Plane) :
    σ0 (ξ 0) * σ1 (ξ 1) =
      ∫ y : Plane, k0 (y 0) * k1 (y 1) * character (-(y 0 * ξ 0 + y 1 * ξ 1)) := by
  rw [← RectangleFourierSum.Internal.Maximal.m02_P_mp.integral_comp' (g := fun y : Plane ↦
    k0 (y 0) * k1 (y 1) * character (-(y 0 * ξ 0 + y 1 * ξ 1)))]
  have e : ∀ p : ℝ × ℝ, k0 ((RectangleFourierSum.Internal.Maximal.m02P p) 0) *
      k1 ((RectangleFourierSum.Internal.Maximal.m02P p) 1) *
      character (-((RectangleFourierSum.Internal.Maximal.m02P p) 0 * ξ 0 +
        (RectangleFourierSum.Internal.Maximal.m02P p) 1 * ξ 1)) =
      (k0 p.1 * character (-p.1 * ξ 0)) * (k1 p.2 * character (-p.2 * ξ 1)) := by
    intro p
    obtain ⟨u, v⟩ := p
    simp only [RectangleFourierSum.Internal.Maximal.m02_P_apply, RectangleFourierSum.Internal.Maximal.m02_point0,
      RectangleFourierSum.Internal.Maximal.m02_point1]
    rw [show -(u * ξ 0 + v * ξ 1) = -u * ξ 0 + -v * ξ 1 by ring, character_add]; ring
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := fun u ↦ k0 u * character (-u * ξ 0))
    (g := fun v ↦ k1 v * character (-v * ξ 1)), hσ0, hσ1]

/-- The convolution bound for a product symbol. -/
lemma k02_conv (k0 k1 σ0 σ1 : ℝ → ℂ) (hk0c : Continuous k0) (hk0i : Integrable k0)
    (hk1c : Continuous k1) (hk1i : Integrable k1)
    (hσ0 : ∀ η, ∫ u, k0 u * character (-u * η) = σ0 η)
    (hσ1 : ∀ η, ∫ u, k1 u * character (-u * η) = σ1 η)
    (h : Plane → ℂ) (hh : Integrable h) (x : Plane) :
    ‖∫ ξ, σ0 (ξ 0) * σ1 (ξ 1) * h ξ * character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ∫⁻ y, ‖k0 (y 0)‖ₑ * ‖k1 (y 1)‖ₑ *
        ‖∫ ξ, h ξ * character ((x - y) 0 * ξ 0 + (x - y) 1 * ξ 1)‖ₑ := by
  set K : Plane → ℂ := fun y ↦ k0 (y 0) * k1 (y 1) with hK
  have hKi : Integrable K := k02_prod_int k0 k1 hk0i hk1i
  have hKc : Continuous K := (hk0c.comp k02_c0).mul (hk1c.comp k02_c1)
  set P : Plane → Plane → ℂ := fun ξ y ↦
    h ξ * K y * character ((x - y) 0 * ξ 0 + (x - y) 1 * ξ 1) with hP
  have hPc : Continuous (fun q : Plane × Plane ↦
      character ((x - q.2) 0 * q.1 0 + (x - q.2) 1 * q.1 1)) := by
    refine continuous_character.comp ?_
    have a0 : Continuous (fun q : Plane × Plane ↦ (x - q.2) 0) :=
      k02_c0.comp (continuous_const.sub continuous_snd)
    have a1 : Continuous (fun q : Plane × Plane ↦ (x - q.2) 1) :=
      k02_c1.comp (continuous_const.sub continuous_snd)
    exact (a0.mul (k02_c0.comp continuous_fst)).add (a1.mul (k02_c1.comp continuous_fst))
  have hPi' : Integrable (fun q : Plane × Plane ↦ h q.1 * K q.2 *
      character ((x - q.2) 0 * q.1 0 + (x - q.2) 1 * q.1 1)) (volume.prod volume) := by
    have m1 : AEStronglyMeasurable (fun q : Plane × Plane ↦ h q.1) (volume.prod volume) :=
      hh.aestronglyMeasurable.comp_fst
    have m2 : AEStronglyMeasurable (fun q : Plane × Plane ↦ K q.2) (volume.prod volume) :=
      (hKc.comp continuous_snd).aestronglyMeasurable
    have i1 : Integrable (fun q : Plane × Plane ↦ ‖h q.1‖ * ‖K q.2‖) (volume.prod volume) :=
      hh.norm.mul_prod hKi.norm
    refine i1.mono' ((m1.mul m2).mul hPc.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    show ‖h q.1 * K q.2 * character ((x - q.2) 0 * q.1 0 + (x - q.2) 1 * q.1 1)‖ ≤
      ‖h q.1‖ * ‖K q.2‖
    rw [norm_mul, norm_mul, norm_character, mul_one]
  have hPi : Integrable (Function.uncurry P) (volume.prod volume) := hPi'
  have e1 : ∫ ξ, σ0 (ξ 0) * σ1 (ξ 1) * h ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      ∫ ξ, ∫ y, P ξ y := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only
    rw [k02_sym_prod k0 k1 σ0 σ1 hσ0 hσ1 ξ, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hP, hK]
    have hc : character ((x - y) 0 * ξ 0 + (x - y) 1 * ξ 1) =
        character (-(y 0 * ξ 0 + y 1 * ξ 1)) * character (x 0 * ξ 0 + x 1 * ξ 1) := by
      rw [← character_add]; congr 1; simp only [PiLp.sub_apply]; ring
    rw [hc]; ring
  rw [e1, integral_integral_swap hPi]
  have e2 : ∀ y, ∫ ξ, P ξ y =
      K y * ∫ ξ, h ξ * character ((x - y) 0 * ξ 0 + (x - y) 1 * ξ 1) := by
    intro y
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hP]; ring
  simp_rw [e2]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun y ↦ ?_
  simp only [hK, enorm_mul]

/-! Slice identities. -/

lemma k02_k07_point_eq (x y : ℝ) : point x y = x • point 1 0 + y • point 0 1 := by
  ext i; fin_cases i <;> simp [point]

lemma k02_k07_point_abs (x y : ℝ) : |x| ≤ ‖point x y‖ ∧ |y| ≤ ‖point x y‖ := by
  have h0 := PiLp.norm_apply_le (point x y) 0
  have h1 := PiLp.norm_apply_le (point x y) 1
  have e0 : (point x y) 0 = x := by simp [point]
  have e1 : (point x y) 1 = y := by simp [point]
  rw [e0, Real.norm_eq_abs] at h0
  rw [e1, Real.norm_eq_abs] at h1
  exact ⟨h0, h1⟩

lemma k02_k07_norm_e0 : ‖point 1 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [point]

lemma k02_k07_w2_int : Integrable (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine this.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

lemma k02_k07_w4_int : Integrable (fun x : ℝ ↦ ((1 + |x|) ^ 4)⁻¹) := by
  refine k02_k07_w2_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))

lemma k02_k07_slice_contDiff (f : SchwartzMap Plane ℂ) (y : ℝ) (r : ℕ) :
    ContDiff ℝ r (fun x ↦ f (point x y)) := by
  have : (fun x ↦ f (point x y)) = fun x ↦ f (x • point 1 0 + y • point 0 1) := by
    funext x; rw [k02_k07_point_eq]
  rw [this]; exact (f.smooth r).comp ((contDiff_id.smul contDiff_const).add contDiff_const)

lemma k02_k07_slice (f : SchwartzMap Plane ℂ) : ∃ C, 0 ≤ C ∧ ∀ k ≤ 2, ∀ x y : ℝ,
    ‖iteratedDeriv k (fun x ↦ f (point x y)) x‖ ≤ C * ((1 + |x|) ^ 2)⁻¹ * ((1 + |y|) ^ 4)⁻¹ := by
  set S := (2:ℝ) ^ 6 * (Finset.Iic ((6:ℕ), (2:ℕ))).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨S, by positivity, fun k hk x y ↦ ?_⟩
  set L : ℝ →L[ℝ] Plane := ContinuousLinearMap.toSpanSingleton ℝ (point 1 0) with hL
  set g : Plane → ℂ := fun z ↦ f (z + y • point 0 1) with hg
  have hfun : (fun x ↦ f (point x y)) = g ∘ L := by
    funext x; rw [k02_k07_point_eq x y]; simp only [g, L, Function.comp, ContinuousLinearMap.toSpanSingleton_apply]
  have hgs : ContDiff ℝ k g := (f.smooth k).comp (contDiff_id.add contDiff_const)
  rw [hfun, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    L.iteratedFDeriv_comp_right hgs x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [L, ContinuousLinearMap.norm_toSpanSingleton, k02_k07_norm_e0, Finset.prod_const_one,
    mul_one]
  rw [hg, iteratedFDeriv_comp_add_right]
  have hp : (ContinuousLinearMap.toSpanSingleton ℝ (point 1 0)) x + y • point 0 1 = point x y := by
    rw [ContinuousLinearMap.toSpanSingleton_apply, k02_k07_point_eq x y]
  rw [hp]
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((6:ℕ), (2:ℕ))) (k := 6)
    (n := k) le_rfl hk f (point x y)
  obtain ⟨hx, hy⟩ := k02_k07_point_abs x y
  have hQ : (1 + |x|) ^ 2 * (1 + |y|) ^ 4 ≤ (1 + ‖point x y‖) ^ 6 := by
    have a1 : (1 + |x|) ^ 2 ≤ (1 + ‖point x y‖) ^ 2 := by gcongr
    have a2 : (1 + |y|) ^ 4 ≤ (1 + ‖point x y‖) ^ 4 := by gcongr
    calc _ ≤ (1 + ‖point x y‖) ^ 2 * (1 + ‖point x y‖) ^ 4 :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = _ := by ring
  have hQp : 0 < (1 + |x|) ^ 2 * (1 + |y|) ^ 4 := by positivity
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hQp]
  have hN := norm_nonneg (iteratedFDeriv ℝ k f (point x y))
  calc ‖iteratedFDeriv ℝ k f (point x y)‖ * ((1 + |x|) ^ 2 * (1 + |y|) ^ 4)
      ≤ ‖iteratedFDeriv ℝ k f (point x y)‖ * (1 + ‖point x y‖) ^ 6 := by gcongr
    _ ≤ S := by rw [mul_comm]; exact h1

lemma k02_k07_realSign_meas : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma k02_k07_realSign_abs (x : ℝ) : |realSign x| ≤ 1 := by
  unfold realSign; split_ifs <;> norm_num

lemma k02_k11_g_bound (f : SchwartzMap Plane ℂ) : ∃ K, 0 ≤ K ∧ ∀ u y : ℝ,
    ‖fourier1 (fun x ↦ f (point x y)) u‖ ≤ (1 + u ^ 2)⁻¹ * (K * ((1 + |y|) ^ 4)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := k02_k07_slice f
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set K1 := C * Iw * (1 + (4 * Real.pi ^ 2)⁻¹) with hK1d
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨K1, hK1, fun u y ↦ ?_⟩
  set w := ((1 + |y|) ^ 4)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  set fy := fun x ↦ f (point x y) with hfy
  have hint : ∀ k ≤ 2, Integrable (iteratedDeriv k fy) ∧
      ∫ v, ‖iteratedDeriv k fy v‖ ≤ C * Iw * w := by
    intro k hk
    have hb : ∀ v, ‖iteratedDeriv k fy v‖ ≤ C * w * ((1 + |v|) ^ 2)⁻¹ := fun v ↦ by
      have := hC k hk v y
      calc _ ≤ C * ((1 + |v|) ^ 2)⁻¹ * w := this
        _ = _ := by ring
    have hgi : Integrable (fun v ↦ C * w * ((1 + |v|) ^ 2)⁻¹) := k02_k07_w2_int.const_mul _
    have hcont : Continuous (iteratedDeriv k fy) :=
      ContDiff.continuous_iteratedDeriv' k (k02_k07_slice_contDiff f y k)
    refine ⟨hgi.mono' hcont.aestronglyMeasurable (ae_of_all _ hb), ?_⟩
    calc ∫ v, ‖iteratedDeriv k fy v‖ ≤ ∫ v, C * w * ((1 + |v|) ^ 2)⁻¹ :=
          integral_mono_of_nonneg (ae_of_all _ fun v ↦ norm_nonneg _) hgi (ae_of_all _ hb)
      _ = C * Iw * w := by rw [integral_const_mul]; ring
  have h2 := Real.one_add_sq_mul_norm_fourier_le (k02_k07_slice_contDiff f y 2)
    (fun k hk ↦ (hint k hk).1) u
  rw [← l10_fourier1_eq] at h2
  have i0 := (hint 0 (by norm_num)).2
  simp only [iteratedDeriv_zero] at i0
  have i2 := (hint 2 le_rfl).2
  have hp : 0 < 1 + u ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
  have i2' : (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 fy v‖ ≤
      (4 * Real.pi ^ 2)⁻¹ * (C * Iw * w) := mul_le_mul_of_nonneg_left i2 (by positivity)
  have e : K1 * w = C * Iw * w + (4 * Real.pi ^ 2)⁻¹ * (C * Iw * w) := by rw [hK1d]; ring
  rw [e]; linarith

lemma k02_k11_point_cont : Continuous (fun p : ℝ × ℝ ↦ point p.1 p.2) := by
  have e : (fun p : ℝ × ℝ ↦ point p.1 p.2) = fun p ↦ p.1 • point 1 0 + p.2 • point 0 1 :=
    funext fun p ↦ k02_k07_point_eq _ _
  rw [e]; fun_prop

lemma k02_k11_g_meas (f : SchwartzMap Plane ℂ) :
    StronglyMeasurable (fun q : ℝ × ℝ ↦ fourier1 (fun x ↦ f (point x q.1)) q.2) := by
  have hc := continuous_character
  have hK : StronglyMeasurable
      (fun p : (ℝ × ℝ) × ℝ ↦ f (point p.2 p.1.1) * character (-p.2 * p.1.2)) := by
    apply Continuous.stronglyMeasurable
    have hp : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ point p.2 p.1.1) :=
      k02_k11_point_cont.comp (f := fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.1)) (by fun_prop)
    exact (f.continuous.comp hp).mul (hc.comp (by fun_prop))
  exact hK.integral_prod_right' (ν := volume)

lemma k02_k11_fourier2_int (f : SchwartzMap Plane ℂ) : Integrable (fourier2 f) := by
  rw [d07_fourier2_eq]; exact (𝓕 f).integrable

lemma k02_k11_fourier2_cont (f : SchwartzMap Plane ℂ) : Continuous (fourier2 f) := by
  rw [d07_fourier2_eq]; exact (𝓕 f).continuous

lemma k02_k11_inner (f : SchwartzMap Plane ℂ) (ξ0 ζ : ℝ) :
    ∫ y, fourier1 (fun x ↦ f (point x y)) ξ0 * character (-y * ζ) = fourier2 f (point ξ0 ζ) := by
  have hfi : Integrable (fun p : ℝ × ℝ ↦ f (Maximal.m02P p)) :=
    (Maximal.m02_P_mp.integrable_comp_emb Maximal.m02P.measurableEmbedding (g := fun z ↦ f z)).2 f.integrable
  have hI : Integrable (fun p : ℝ × ℝ ↦ f (Maximal.m02P p) * character (-(p.1 * ξ0 + p.2 * ζ)))
      (volume.prod volume) := by
    refine hfi.mul_bdd (c := 1) ?_ (ae_of_all _ fun p ↦ (norm_character _).le)
    exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  have e1 : fourier2 f (point ξ0 ζ) =
      ∫ p : ℝ × ℝ, f (Maximal.m02P p) * character (-(p.1 * ξ0 + p.2 * ζ)) := by
    unfold fourier2
    rw [← Maximal.m02_P_mp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    obtain ⟨u, v⟩ := p
    simp [Maximal.m02_P_apply]
  rw [e1, Measure.volume_eq_prod, integral_prod_symm _ hI]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  unfold fourier1
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Maximal.m02_P_apply]
  rw [mul_assoc, ← character_add]
  congr 2; ring

lemma k02_k11_fourier_F (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) (x0 ζ : ℝ) :
    fourier1 (fun y ↦ multiplier1 m (fun x ↦ f (point x y)) x0) ζ =
      ∫ ξ0, m ξ0 * fourier2 f (point ξ0 ζ) * character (x0 * ξ0) := by
  obtain ⟨K, hK0, hK⟩ := k02_k11_g_bound f
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set H : ℝ → ℝ → ℂ := fun y ξ ↦ m ξ * fourier1 (fun x ↦ f (point x y)) ξ * character (x0 * ξ) *
    character (-y * ζ) with hH
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hbi : Integrable (fun z : ℝ × ℝ ↦ ((1 + |z.1|) ^ 4)⁻¹ * (1 + z.2 ^ 2)⁻¹)
        (volume.prod volume) := k02_k07_w4_int.mul_prod integrable_inv_one_add_sq
    refine (hbi.const_mul (B * K)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have h1 := (k02_k11_g_meas f).aestronglyMeasurable (μ := volume.prod volume)
      have hc := continuous_character
      refine (((hm.comp measurable_snd).aestronglyMeasurable.mul h1).mul
        (hc.comp (by fun_prop)).aestronglyMeasurable).mul (hc.comp (by fun_prop)).aestronglyMeasurable
    · obtain ⟨y, ξ⟩ := z
      simp only [Function.uncurry_apply_pair, hH, norm_mul, norm_character, mul_one]
      have := hK ξ y
      calc ‖m ξ‖ * ‖fourier1 (fun x ↦ f (point x y)) ξ‖
          ≤ B * ((1 + ξ ^ 2)⁻¹ * (K * ((1 + |y|) ^ 4)⁻¹)) :=
            mul_le_mul (hB ξ) this (norm_nonneg _) hB0
        _ = _ := by ring
  have e1 : fourier1 (fun y ↦ multiplier1 m (fun x ↦ f (point x y)) x0) ζ =
      ∫ y, ∫ ξ, H y ξ := by
    unfold fourier1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [multiplier1, inverse1, hH]
    rw [← integral_mul_const]
  rw [e1, integral_integral_swap hHi]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [hH]
  rw [← k02_k11_inner f ξ ζ, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only; ring

lemma k02_k11_slice_id (f : SchwartzMap Plane ℂ) (m q : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) (hq : Measurable q) (Bq : ℝ) (hBq : ∀ ξ, ‖q ξ‖ ≤ Bq) (x : Plane) :
    ∫ ζ, q ζ * fourier1 (fun y ↦ multiplier1 m (fun x' ↦ f (point x' y)) (x 0)) ζ *
        character (x 1 * ζ) =
      ∫ ξ, m (ξ 0) * q (ξ 1) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hBq0 : 0 ≤ Bq := (norm_nonneg _).trans (hBq 0)
  have hfi : Integrable (fun p : ℝ × ℝ ↦ fourier2 f (Maximal.m02P p)) :=
    (Maximal.m02_P_mp.integrable_comp_emb Maximal.m02P.measurableEmbedding (g := fourier2 f)).2 (k02_k11_fourier2_int f)
  have hI : Integrable (fun p : ℝ × ℝ ↦ m p.1 * q p.2 * fourier2 f (point p.1 p.2) *
      character (x 0 * p.1 + x 1 * p.2)) (volume.prod volume) := by
    refine (hfi.norm.const_mul (B * Bq)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have h3 : Measurable (fun p : ℝ × ℝ ↦ fourier2 f (point p.1 p.2)) :=
        (k02_k11_fourier2_cont f).measurable.comp k02_k11_point_cont.measurable
      exact (((hm.comp measurable_fst).mul (hq.comp measurable_snd)).mul h3).aestronglyMeasurable.mul
        (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    · simp only [norm_mul, norm_character, mul_one]
      have : Maximal.m02P p = point p.1 p.2 := rfl
      rw [this]
      have := mul_le_mul (hB p.1) (hBq p.2) (norm_nonneg _) hB0
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have e1 : ∫ ξ, m (ξ 0) * q (ξ 1) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      ∫ p : ℝ × ℝ, m p.1 * q p.2 * fourier2 f (point p.1 p.2) *
        character (x 0 * p.1 + x 1 * p.2) := by
    rw [← Maximal.m02_P_mp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    obtain ⟨u, v⟩ := p
    simp [Maximal.m02_P_apply]
  rw [e1, Measure.volume_eq_prod, integral_prod_symm _ hI]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only
  rw [k02_k11_fourier_F f m hm B hB (x 0) ζ, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ξ0 ↦ ?_)
  simp only
  rw [character_add]; ring

lemma k02_k11e_mult_one (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    multiplier1 (fun _ ↦ (1 : ℂ)) φ x = φ x := by
  unfold multiplier1 inverse1
  simp only [one_mul]
  exact l03_inv φ x

lemma k02_k11e_fourier1_schwartz (g : SchwartzMap ℝ ℂ) :
    fourier1 g = ⇑(𝓕 g : SchwartzMap ℝ ℂ) := by
  rw [l10_fourier1_eq, SchwartzMap.fourier_coe]

lemma k02_k11e_hilbert_meas (τ : ℝ) : Measurable (hilbertSymbol τ) := by
  unfold hilbertSymbol
  exact measurable_const.mul
    (Complex.measurable_ofReal.comp (k02_k07_realSign_meas.comp (measurable_id.sub_const τ)))

lemma k02_k11e_hilbert_norm (τ ξ : ℝ) : ‖hilbertSymbol τ ξ‖ ≤ 1 := by
  unfold hilbertSymbol
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact k02_k07_realSign_abs _

lemma k02_k11e_point_tg0 (y : ℝ) : Function.HasTemperateGrowth (fun u : ℝ ↦ point u y) := by
  have e : (fun u : ℝ ↦ point u y) =
      fun u ↦ ContinuousLinearMap.toSpanSingleton ℝ (point 1 0) u + y • point 0 1 := by
    funext u; rw [k02_k07_point_eq, ContinuousLinearMap.toSpanSingleton_apply]
  rw [e]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

lemma k02_k11e_point_tg1 (u : ℝ) : Function.HasTemperateGrowth (fun y : ℝ ↦ point u y) := by
  have e : (fun y : ℝ ↦ point u y) =
      fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (point 0 1) y + u • point 1 0 := by
    funext y; rw [k02_k07_point_eq, ContinuousLinearMap.toSpanSingleton_apply, add_comm]
  rw [e]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

/-- Horizontal slices of a Schwartz function are Schwartz. -/
lemma k02_k11e_slice0 (f : SchwartzMap Plane ℂ) (y : ℝ) :
    ∃ S : SchwartzMap ℝ ℂ, ∀ u, S u = f (point u y) := by
  refine ⟨SchwartzMap.compCLM ℂ (k02_k11e_point_tg0 y) ⟨1, 1, fun u ↦ ?_⟩ f, fun u ↦ rfl⟩
  have := (k02_k07_point_abs u y).1
  rw [Real.norm_eq_abs]; simp only [pow_one, one_mul]; linarith [norm_nonneg (point u y)]

/-- Vertical slices of a Schwartz function are Schwartz. -/
lemma k02_k11e_slice1 (G : SchwartzMap Plane ℂ) (u : ℝ) :
    ∃ S : SchwartzMap ℝ ℂ, ∀ y, S y = G (point u y) := by
  refine ⟨SchwartzMap.compCLM ℂ (k02_k11e_point_tg1 u) ⟨1, 1, fun y ↦ ?_⟩ G, fun y ↦ rfl⟩
  have := (k02_k07_point_abs u y).2
  rw [Real.norm_eq_abs]; simp only [pow_one, one_mul]; linarith [norm_nonneg (point u y)]

/-- A vertical Fourier multiplier acts on the vertical slices. -/
lemma k02_k11e_vert (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ ξ, ‖a ξ‖ ≤ B) (x : Plane) :
    ∫ ξ, a (ξ 1) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      multiplier1 a (fun y ↦ f (point (x 0) y)) (x 1) := by
  have h := k02_k11_slice_id f (fun _ ↦ (1:ℂ)) a measurable_const 1 (fun _ ↦ by simp) ha B hB x
  have hF : (fun y ↦ multiplier1 (fun _ ↦ (1:ℂ)) (fun x' ↦ f (point x' y)) (x 0)) =
      fun y ↦ f (point (x 0) y) := by
    funext y
    obtain ⟨S, hS⟩ := k02_k11e_slice0 f y
    have : (fun x' ↦ f (point x' y)) = ⇑S := funext fun u ↦ (hS u).symm
    rw [this, k02_k11e_mult_one, hS]
  rw [hF] at h
  simp only [one_mul] at h
  rw [← h]
  rfl

/-- The coordinate swap of the plane. -/
def k02_swap : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

lemma k02_k11e_swap0 (z : Plane) : k02_swap z 0 = z 1 := by
  simp [k02_swap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

lemma k02_k11e_swap1 (z : Plane) : k02_swap z 1 = z 0 := by
  simp [k02_swap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

lemma k02_k11e_swap_point (u v : ℝ) : k02_swap (point u v) = point v u := by
  ext i; fin_cases i
  · simp [k02_k11e_swap0]
  · simp [k02_k11e_swap1]

lemma k02_k11e_fourier2_swap (f : SchwartzMap Plane ℂ) (ξ : Plane) :
    fourier2 (fun z ↦ f (k02_swap z)) ξ = fourier2 f (k02_swap ξ) := by
  unfold fourier2
  have hmp := k02_swap.measurePreserving
  rw [← hmp.integral_comp k02_swap.toHomeomorph.measurableEmbedding
    (fun w ↦ f w * character (-(w 0 * (k02_swap ξ) 0 + w 1 * (k02_swap ξ) 1)))]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [k02_k11e_swap0, k02_k11e_swap1]
  congr 2; ring

/-- A horizontal Fourier multiplier acts on the horizontal slices. -/
lemma k02_k11e_horiz (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ ξ, ‖a ξ‖ ≤ B) (x : Plane) :
    ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      multiplier1 a (fun u ↦ f (point u (x 1))) (x 0) := by
  set f' : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ k02_swap.toContinuousLinearEquiv f with hf'
  have hf'a : ∀ z, f' z = f (k02_swap z) := fun z ↦ rfl
  have h := k02_k11e_vert f' a ha B hB (k02_swap x)
  have e1 : (fun y ↦ f' (point ((k02_swap x) 0) y)) = fun u ↦ f (point u (x 1)) := by
    funext y; rw [hf'a, k02_k11e_swap_point, k02_k11e_swap0]
  rw [e1, k02_k11e_swap1] at h
  rw [← h]
  have hmp := k02_swap.measurePreserving
  rw [← hmp.integral_comp k02_swap.toHomeomorph.measurableEmbedding
    (fun ξ ↦ a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hfun : (⇑f' : Plane → ℂ) = fun z ↦ f (k02_swap z) := funext hf'a
  simp only [hfun, k02_k11e_fourier2_swap, k02_k11e_swap0, k02_k11e_swap1]
  congr 2; ring

/-- Kernel data: `k` is a continuous integrable kernel with transform `σ` and
    the scaled majorant `D r (1 + (r u)²)⁻¹`. -/
def k02KD (σ k : ℝ → ℂ) (D r : ℝ) : Prop :=
  Continuous k ∧ Integrable k ∧ (∀ η, ∫ u, k u * character (-u * η) = σ η) ∧
    ∀ u, ‖k u‖ ≤ D * (r * (1 + (r * u) ^ 2)⁻¹)

lemma k02_carl_le (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    carleson1 g x ≤ ENNReal.ofReal (∫ ξ, ‖fourier1 g ξ‖) := by
  unfold carleson1
  refine iSup_le fun τ ↦ ENNReal.ofReal_le_ofReal ?_
  unfold multiplier1 inverse1
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun ξ ↦ ?_)
  · rw [k02_k11e_fourier1_schwartz]; exact (𝓕 g).integrable.norm
  · rw [norm_mul, norm_mul, norm_character, mul_one]
    calc ‖hilbertSymbol τ ξ‖ * ‖fourier1 g ξ‖ ≤ 1 * ‖fourier1 g ξ‖ := by
          gcongr; exact k02_k11e_hilbert_norm τ ξ
      _ = _ := one_mul _

lemma k02_slice0 (z : Plane) (y : ℝ) : Vector.slice 0 z y = point y (z 1) := by
  simp [Vector.slice]

lemma k02_slice1 (z : Plane) (y : ℝ) : Vector.slice 1 z y = point (z 0) y := by
  simp [Vector.slice]

lemma k02_cc_fin (g : SchwartzMap Plane ℂ) (i : Fin 2) (z : Plane) :
    Vector.coordCarleson i g z ≠ ⊤ := by
  unfold Vector.coordCarleson
  fin_cases i
  · obtain ⟨S, hS⟩ := k02_k11e_slice0 g (z 1)
    have : (fun y ↦ g (Vector.slice 0 z y)) = ⇑S := funext fun y ↦ by
      rw [k02_slice0, hS]
    simp only [Fin.zero_eta] at *
    rw [this]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (k02_carl_le S _)
  · obtain ⟨S, hS⟩ := k02_k11e_slice1 g (z 0)
    have : (fun y ↦ g (Vector.slice 1 z y)) = ⇑S := funext fun y ↦ by
      rw [k02_slice1, hS]
    simp only [Fin.mk_one] at *
    rw [this]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (k02_carl_le S _)

lemma k02_inv2 (g : SchwartzMap Plane ℂ) (z : Plane) :
    ∫ ξ, fourier2 g ξ * character (z 0 * ξ 0 + z 1 * ξ 1) = g z := by
  rw [d07_fourier2_eq, ← b01h_inv_plane, ← SchwartzMap.fourierInv_coe]
  simp

/-- Smooth-smooth type. -/
lemma k02_SS (g : SchwartzMap Plane ℂ) (σ0 k0 σ1 k1 : ℝ → ℂ) (D0 r0 D1 r1 : ℝ)
    (h0 : k02KD σ0 k0 D0 r0) (h1 : k02KD σ1 k1 D1 r1) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (x : Plane) :
    ‖∫ ξ, σ0 (ξ 0) * σ1 (ξ 1) * fourier2 g ξ * character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal (256 * D0 * D1) * strongMaximal (fun y ↦ ‖g y‖) x := by
  refine (k02_conv k0 k1 σ0 σ1 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1 _
    (k02_k11_fourier2_int g) x).trans ?_
  refine le_trans (le_of_eq ?_) (k02_kernel_strong (fun y ↦ ‖g y‖) g.continuous.norm.measurable
    k0 k1 D0 D1 r0 r1 hr0 hr1 hD0 hD1 h0.2.2.2 h1.2.2.2 x)
  refine lintegral_congr fun y ↦ ?_
  rw [k02_inv2, abs_norm, ofReal_norm]

/-- Smooth (first) times truncated Hilbert (second). -/
lemma k02_SH (g : SchwartzMap Plane ℂ) (σ0 k0 σ1 k1 : ℝ → ℂ) (D0 r0 D1 r1 N : ℝ)
    (h0 : k02KD σ0 k0 D0 r0) (h1 : k02KD σ1 k1 D1 r1) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (x : Plane) :
    ‖∫ ξ, σ0 (ξ 0) * σ1 (ξ 1) * (hilbertSymbol N (ξ 1) * fourier2 g ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal (256 * D0 * D1) *
        strongMaximal (fun y ↦ (Vector.coordCarleson 1 g y).toReal) x := by
  have hhi : Integrable (fun ξ : Plane ↦ hilbertSymbol N (ξ 1) * fourier2 g ξ) := by
    refine (k02_k11_fourier2_int g).norm.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact ((k02_k11e_hilbert_meas N).comp k02_c1.measurable).aestronglyMeasurable.mul
        (k02_k11_fourier2_cont g).aestronglyMeasurable
    · rw [norm_mul]
      calc ‖hilbertSymbol N (ξ 1)‖ * ‖fourier2 g ξ‖ ≤ 1 * ‖fourier2 g ξ‖ := by
            gcongr; exact k02_k11e_hilbert_norm _ _
        _ = _ := one_mul _
  refine (k02_conv k0 k1 σ0 σ1 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1 _ hhi x).trans ?_
  refine le_trans (lintegral_mono fun y ↦ ?_) (k02_kernel_strong _
    (Vector.q09_carl_meas 1 g).ennreal_toReal k0 k1 D0 D1 r0 r1 hr0 hr1 hD0 hD1 h0.2.2.2 h1.2.2.2 x)
  gcongr
  set z := x - y
  have e : ∫ ξ, hilbertSymbol N (ξ 1) * fourier2 g ξ * character (z 0 * ξ 0 + z 1 * ξ 1) =
      multiplier1 (hilbertSymbol N) (fun y ↦ g (point (z 0) y)) (z 1) :=
    k02_k11e_vert g (hilbertSymbol N) (k02_k11e_hilbert_meas N) 1 (k02_k11e_hilbert_norm N) z
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (k02_cc_fin g 1 z),
    ← ofReal_norm]
  unfold Vector.coordCarleson carleson1
  simp only [k02_slice1]
  exact le_iSup (fun τ ↦ ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ)
    (fun y ↦ g (point (z 0) y)) (z 1)‖) N

/-- Truncated Hilbert (first) times smooth (second). -/
lemma k02_HS (g : SchwartzMap Plane ℂ) (σ0 k0 σ1 k1 : ℝ → ℂ) (D0 r0 D1 r1 N : ℝ)
    (h0 : k02KD σ0 k0 D0 r0) (h1 : k02KD σ1 k1 D1 r1) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (x : Plane) :
    ‖∫ ξ, σ0 (ξ 0) * σ1 (ξ 1) * (hilbertSymbol N (ξ 0) * fourier2 g ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal (256 * D0 * D1) *
        strongMaximal (fun y ↦ (Vector.coordCarleson 0 g y).toReal) x := by
  have hhi : Integrable (fun ξ : Plane ↦ hilbertSymbol N (ξ 0) * fourier2 g ξ) := by
    refine (k02_k11_fourier2_int g).norm.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact ((k02_k11e_hilbert_meas N).comp k02_c0.measurable).aestronglyMeasurable.mul
        (k02_k11_fourier2_cont g).aestronglyMeasurable
    · rw [norm_mul]
      calc ‖hilbertSymbol N (ξ 0)‖ * ‖fourier2 g ξ‖ ≤ 1 * ‖fourier2 g ξ‖ := by
            gcongr; exact k02_k11e_hilbert_norm _ _
        _ = _ := one_mul _
  refine (k02_conv k0 k1 σ0 σ1 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1 _ hhi x).trans ?_
  refine le_trans (lintegral_mono fun y ↦ ?_) (k02_kernel_strong _
    (Vector.q09_carl_meas 0 g).ennreal_toReal k0 k1 D0 D1 r0 r1 hr0 hr1 hD0 hD1 h0.2.2.2 h1.2.2.2 x)
  gcongr
  set z := x - y
  have e : ∫ ξ, hilbertSymbol N (ξ 0) * fourier2 g ξ * character (z 0 * ξ 0 + z 1 * ξ 1) =
      multiplier1 (hilbertSymbol N) (fun u ↦ g (point u (z 1))) (z 0) :=
    k02_k11e_horiz g (hilbertSymbol N) (k02_k11e_hilbert_meas N) 1 (k02_k11e_hilbert_norm N) z
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (k02_cc_fin g 0 z),
    ← ofReal_norm]
  unfold Vector.coordCarleson carleson1
  simp only [k02_slice0]
  exact le_iSup (fun τ ↦ ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ)
    (fun u ↦ g (point u (z 1))) (z 0)‖) N

/-- The band replacement profile `sgn(v) (-π i) (β(v/w) - β(v))`. -/
def k02rho (β : ℝ → ℂ) (w v : ℝ) : ℂ :=
  (realSign v : ℂ) * (-(Real.pi : ℂ) * Complex.I * (β (v / w) - β v))

lemma k02_beta_zero {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {w : ℝ} (hw : 7/32 ≤ |w|) : β w = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  have h1 := hβ.2.2.2.2 h
  rw [mem_Ioo] at h1
  have := abs_lt.2 ⟨by linarith [h1.1], h1.2⟩
  linarith

lemma k02_beta_one {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {w : ℝ} (hw : |w| ≤ 5/32) : β w = 1 :=
  hβ.2.2.2.1 w (by rw [abs_le] at hw; exact ⟨by linarith [hw.1], hw.2⟩)

lemma k02_beta_iter_zero {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (k : ℕ) {w : ℝ} (hw : 7/32 ≤ |w|) :
    iteratedDeriv k β w = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  have h1 := hβ.2.2.2.2 (k02_tsupp_iter β k h)
  rw [mem_Ioo] at h1
  have := abs_lt.2 ⟨by linarith [h1.1], h1.2⟩
  linarith

lemma k02_beta_hcs {β : ℝ → ℂ} (hβ : IsK01Cutoff β) : HasCompactSupport β := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun v hv ↦ ?_
  refine k02_beta_zero hβ ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hv
  rcases hv with hv | hv
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma k02_bdd (φ : ℝ → ℂ) (hc : Continuous φ) (hcs : HasCompactSupport φ) :
    ∃ B, 0 ≤ B ∧ ∀ u, ‖φ u‖ ≤ B := by
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

lemma k02_int_le (φ : ℝ → ℝ) (B : ℝ) (hb : ∀ v, |φ v| ≤ B) (hz : ∀ v, 1 < |v| → φ v = 0) :
    ∫ v, φ v ≤ 2 * B := by
  have e : ∫ v, φ v = ∫ v in Icc (-1 : ℝ) 1, φ v := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro v hv
    refine hz v ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv | hv
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [e]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-1 : ℝ) 1)
    (f := φ) (C := B) (by simp) (fun v _ ↦ by rw [Real.norm_eq_abs]; exact hb v)
  rw [Real.volume_real_Icc] at h
  have := le_abs_self (∫ v in Icc (-1 : ℝ) 1, φ v)
  norm_num at h
  linarith

lemma k02_rho_eventually {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {w : ℝ} (hw : 1 ≤ w) (v : ℝ) :
    k02rho β w =ᶠ[𝓝 v] fun z ↦ (realSign v : ℂ) *
      (-(Real.pi : ℂ) * Complex.I * (β (w⁻¹ * z) - β z)) := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · filter_upwards [Iio_mem_nhds hv] with z hz
    simp only [k02rho, v01_realSign_neg hv, v01_realSign_neg (mem_Iio.1 hz), div_eq_inv_mul]
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-(5/32) : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 5/32)] with z hz
    have hz' : |z| ≤ 5/32 := (abs_lt.2 hz).le
    have hwz : |z / w| ≤ 5/32 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < w by linarith), div_le_iff₀ (show (0:ℝ) < w by linarith)]; nlinarith [abs_nonneg z]
    simp only [k02rho, v01_realSign_zero, k02_beta_one hβ hz', k02_beta_one hβ hwz]
    simp
  · filter_upwards [Ioi_mem_nhds hv] with z hz
    simp only [k02rho, v01_realSign_pos hv, v01_realSign_pos (mem_Ioi.1 hz), div_eq_inv_mul]

lemma k02_rho_smooth {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {w : ℝ} (hw : 1 ≤ w) (r : ℕ) :
    ContDiff ℝ r (k02rho β w) := by
  have e : k02rho β w = fun v ↦ (realSign v : ℂ) *
      (-(Real.pi : ℂ) * Complex.I * (β (v / w) - β v)) := rfl
  rw [e]
  refine v01_sign_mul_contDiff (contDiff_const.mul (((hβ.1 r).comp
    (contDiff_id.div_const w)).sub (hβ.1 r))) (by norm_num : (0:ℝ) < 5/32) fun v hv ↦ ?_
  have hwz : |v / w| ≤ 5/32 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < w by linarith), div_le_iff₀ (show (0:ℝ) < w by linarith)]; nlinarith [abs_nonneg v]
  show -(Real.pi : ℂ) * Complex.I * (β (id v / w) - β v) = 0
  rw [id, k02_beta_one hβ hv.le, k02_beta_one hβ hwz]; ring

lemma k02_rho_zero {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {w : ℝ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    {v : ℝ} (hv : 7/8 ≤ |v|) : k02rho β w v = 0 := by
  have h1 : 7/32 ≤ |v / w| := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < w by linarith), le_div_iff₀ (show (0:ℝ) < w by linarith)]; nlinarith
  simp only [k02rho, k02_beta_zero hβ h1, k02_beta_zero hβ (by linarith : (7/32:ℝ) ≤ |v|)]
  simp

lemma k02_rho_props {β : ℝ → ℂ} (hβ : IsK01Cutoff β) : ∃ D, 0 ≤ D ∧ ∀ w, 1 ≤ w → w ≤ 4 →
    (∀ r : ℕ, ContDiff ℝ r (k02rho β w)) ∧ HasCompactSupport (k02rho β w) ∧
      (∫ v, ‖k02rho β w v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 (k02rho β w) v‖ ≤ D := by
  obtain ⟨B0, hB0, hb0⟩ := k02_bdd β (hβ.1 0).continuous (k02_beta_hcs hβ)
  obtain ⟨B2, hB2, hb2⟩ := k02_bdd (iteratedDeriv 2 β)
    ((hβ.1 2).continuous_iteratedDeriv' 2) (k02_hcs_iter β (k02_beta_hcs hβ) 2)
  refine ⟨2 * (Real.pi * (2 * B0)) + (4 * Real.pi ^ 2)⁻¹ * (2 * (Real.pi * (2 * B2))),
    by positivity, fun w hw1 hw4 ↦ ⟨k02_rho_smooth hβ hw1, ?_, ?_⟩⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun v hv ↦ ?_
    refine k02_rho_zero hβ hw1 hw4 ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv | hv
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  · have hs : |realSign 0| ≤ 1 := by simp [v01_realSign_zero]
    have hsa : ∀ v, ‖(realSign v : ℂ)‖ ≤ 1 := fun v ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold realSign; split_ifs <;> norm_num
    have hpi : ‖-(Real.pi : ℂ) * Complex.I‖ = Real.pi := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    -- formula for the second derivative
    have hd2 : ∀ v, iteratedDeriv 2 (k02rho β w) v = (realSign v : ℂ) *
        (-(Real.pi : ℂ) * Complex.I * ((w⁻¹) ^ 2 • iteratedDeriv 2 β (w⁻¹ * v) -
          iteratedDeriv 2 β v)) := by
      intro v
      rw [(k02_rho_eventually hβ hw1 v).iteratedDeriv_eq, iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field]
      have hc1 : ContDiffAt ℝ 2 (fun z ↦ β (w⁻¹ * z)) v :=
        ((hβ.1 2).comp (contDiff_const.mul contDiff_id)).contDiffAt
      have hc2 : ContDiffAt ℝ 2 β v := (hβ.1 2).contDiffAt
      rw [iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_comp_const_smul (hβ.1 2)]
    have hb : ∀ v, ‖iteratedDeriv 2 (k02rho β w) v‖ ≤ Real.pi * (2 * B2) := by
      intro v
      rw [hd2, norm_mul, norm_mul, hpi]
      have hw' : (w⁻¹) ^ 2 ≤ 1 := by
        have : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
        nlinarith [inv_pos.2 (show (0:ℝ) < w by linarith)]
      have h3 : ‖(w⁻¹) ^ 2 • iteratedDeriv 2 β (w⁻¹ * v) - iteratedDeriv 2 β v‖ ≤ 2 * B2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := hb2 (w⁻¹ * v); have := hb2 v
        nlinarith [norm_nonneg (iteratedDeriv 2 β (w⁻¹ * v))]
      calc ‖(realSign v : ℂ)‖ * (Real.pi * ‖_‖) ≤ 1 * (Real.pi * (2 * B2)) := by
            gcongr; exact hsa v
        _ = _ := one_mul _
    have hz2 : ∀ v, 1 < |v| → ‖iteratedDeriv 2 (k02rho β w) v‖ = 0 := by
      intro v hv
      have h1 : 7/32 ≤ |w⁻¹ * v| := by
        rw [abs_mul, abs_of_pos (inv_pos.2 (by linarith)), ← div_eq_inv_mul,
          le_div_iff₀ (by linarith)]; nlinarith
      rw [hd2, k02_beta_iter_zero hβ 2 h1, k02_beta_iter_zero hβ 2 (by linarith)]
      simp
    have hb0 : ∀ v, ‖k02rho β w v‖ ≤ Real.pi * (2 * B0) := by
      intro v
      simp only [k02rho]
      rw [norm_mul, norm_mul, hpi]
      have h3 : ‖β (v / w) - β v‖ ≤ 2 * B0 := (norm_sub_le _ _).trans (by linarith [hb0 (v/w), hb0 v])
      calc ‖(realSign v : ℂ)‖ * (Real.pi * ‖β (v / w) - β v‖) ≤ 1 * (Real.pi * (2 * B0)) := by
            gcongr; exact hsa v
        _ = _ := one_mul _
    have hz0 : ∀ v, 1 < |v| → ‖k02rho β w v‖ = 0 := fun v hv ↦ by
      rw [k02_rho_zero hβ hw1 hw4 (by linarith), norm_zero]
    have i0 := k02_int_le (fun v ↦ ‖k02rho β w v‖) _ (fun v ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hb0 v) hz0
    have i2 := k02_int_le (fun v ↦ ‖iteratedDeriv 2 (k02rho β w) v‖) _ (fun v ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hb v) hz2
    gcongr

/-! ### Band cutoffs, reflections and band pieces -/

lemma k02_bump (c r R : ℝ) (h0 : 0 < r) (h1 : r < R) :
    ∃ φ : ℝ → ℂ, (∀ n : ℕ, ContDiff ℝ n φ) ∧ HasCompactSupport φ ∧
      tsupport φ = Icc (c - R) (c + R) ∧ ∀ u ∈ Icc (c - r) (c + r), φ u = 1 := by
  let b : ContDiffBump c := ⟨r, R, h0, h1⟩
  have hsupp : Function.support (fun u ↦ (b u : ℂ)) = Function.support b := by
    ext u; simp
  have ht : tsupport (fun u ↦ (b u : ℂ)) = tsupport b := by
    unfold tsupport; rw [hsupp]
  refine ⟨fun u ↦ (b u : ℂ), fun n ↦ Complex.ofRealCLM.contDiff.comp b.contDiff, ?_, ?_, ?_⟩
  · unfold HasCompactSupport; rw [ht]; exact b.hasCompactSupport
  · rw [ht, b.tsupport_eq, Real.closedBall_eq_Icc]
  · intro u hu
    have : u ∈ Metric.closedBall c b.rIn := by rw [Real.closedBall_eq_Icc]; exact hu
    simp [b.one_of_mem_closedBall this]

lemma k02_adm : ∃ A Bb : ℝ → ℂ, AdmissibleBandCutoffs A Bb := by
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := k02_bump (3/2) 1 (11/10) (by norm_num) (by norm_num)
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := k02_bump (11/4) (9/4) (23/10) (by norm_num) (by norm_num)
  refine ⟨A, B, ⟨hA1, hA2, ?_⟩, ⟨hB1, hB2, ?_⟩, fun u hu ↦ hA4 u ?_, fun u hu ↦ hB4 u ?_⟩
  · rw [hA3]; intro u hu; rw [mem_Icc] at hu; rw [mem_Ioo]; constructor <;> linarith [hu.1, hu.2]
  · rw [hB3]; intro u hu; rw [mem_Icc] at hu; rw [mem_Ioo]; constructor <;> linarith [hu.1, hu.2]
  · rw [mem_Icc] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
  · rw [mem_Icc] at hu ⊢; constructor <;> linarith [hu.1, hu.2]

/-- `1` or `-1`. -/
def k02sg (b : Bool) : ℝ := if b then -1 else 1

lemma k02_sg_sq (b : Bool) : k02sg b * k02sg b = 1 := by cases b <;> norm_num [k02sg]

lemma k02_sg_abs (b : Bool) : |k02sg b| = 1 := by cases b <;> norm_num [k02sg]

def k02e (b : Bool) : ℝ ≃ₗᵢ[ℝ] ℝ := if b then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma k02_e_apply (b : Bool) (u : ℝ) : k02e b u = k02sg b * u := by
  cases b <;> simp [k02e, k02sg]

/-- The coordinate reflection `(ξ₀, ξ₁) ↦ (s₀ ξ₀, s₁ ξ₁)`. -/
def k02R (b0 b1 : Bool) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 ↦ if i = 0 then k02e b0 else k02e b1)

lemma k02_R0 (b0 b1 : Bool) (ξ : Plane) : (k02R b0 b1 ξ) 0 = k02sg b0 * ξ 0 := by
  simp [k02R, LinearIsometryEquiv.piLpCongrRight_apply, k02_e_apply]

lemma k02_R1 (b0 b1 : Bool) (ξ : Plane) : (k02R b0 b1 ξ) 1 = k02sg b1 * ξ 1 := by
  simp [k02R, LinearIsometryEquiv.piLpCongrRight_apply, k02_e_apply]

lemma k02_RR (b0 b1 : Bool) (ξ : Plane) : k02R b0 b1 (k02R b0 b1 ξ) = ξ := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta]; rw [k02_R0, k02_R0, ← mul_assoc, k02_sg_sq, one_mul]
  · simp only [Fin.mk_one]; rw [k02_R1, k02_R1, ← mul_assoc, k02_sg_sq, one_mul]

lemma k02_R_dot (b0 b1 : Bool) (z ξ : Plane) :
    (k02R b0 b1 z) 0 * (k02R b0 b1 ξ) 0 + (k02R b0 b1 z) 1 * (k02R b0 b1 ξ) 1 =
      z 0 * ξ 0 + z 1 * ξ 1 := by
  rw [k02_R0, k02_R0, k02_R1, k02_R1]
  have h0 := k02_sg_sq b0; have h1 := k02_sg_sq b1
  linear_combination (z 0 * ξ 0) * h0 + (z 1 * ξ 1) * h1

lemma k02_fourier2_R (b0 b1 : Bool) (f : Plane → ℂ) (ξ : Plane) :
    fourier2 (fun z ↦ f (k02R b0 b1 z)) ξ = fourier2 f (k02R b0 b1 ξ) := by
  unfold fourier2
  have hmp := (k02R b0 b1).measurePreserving
  rw [← hmp.integral_comp (k02R b0 b1).toHomeomorph.measurableEmbedding
    (fun w ↦ f w * character (-(w 0 * (k02R b0 b1 ξ) 0 + w 1 * (k02R b0 b1 ξ) 1)))]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only
  rw [k02_R_dot]

/-- A multiplier with temperate symbol maps Schwartz functions to Schwartz functions. -/
lemma k02_mult_schwartz (f : SchwartzMap Plane ℂ) (q : Plane → ℂ) (hq : q.HasTemperateGrowth) :
    ∃ G : SchwartzMap Plane ℂ, ∀ ξ, fourier2 G ξ = q ξ * fourier2 f ξ := by
  refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ q (𝓕 f)), fun ξ ↦ ?_⟩
  rw [d07_fourier2_eq, d07_fourier2_eq]
  simp only [FourierTransform.fourier_fourierInv_eq]
  rw [SchwartzMap.smulLeftCLM_apply_apply hq, smul_eq_mul]

lemma k02_bandSymbol_smooth {A Bb : ℝ → ℂ} (hab : AdmissibleBandCutoffs A Bb) (ℓ : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (bandSymbol A Bb ℓ) := by
  refine contDiff_infty.2 fun n ↦ ?_
  unfold bandSymbol
  exact ((hab.1.1 n).comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    ((hab.2.1.1 n).comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

lemma k02_q_props {A Bb : ℝ → ℂ} (hab : AdmissibleBandCutoffs A Bb) (ℓ : ℤ) (b0 b1 : Bool) :
    (fun ξ ↦ bandSymbol A Bb ℓ (k02R b0 b1 ξ)).HasTemperateGrowth ∧
      Continuous (fun ξ ↦ bandSymbol A Bb ℓ (k02R b0 b1 ξ)) ∧
      ∃ B, ∀ ξ, ‖bandSymbol A Bb ℓ (k02R b0 b1 ξ)‖ ≤ B := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun ξ ↦ bandSymbol A Bb ℓ (k02R b0 b1 ξ)) :=
    (k02_bandSymbol_smooth hab ℓ).comp (k02R b0 b1).toContinuousLinearEquiv.contDiff
  have hcs : HasCompactSupport (fun ξ ↦ bandSymbol A Bb ℓ (k02R b0 b1 ξ)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane)
      (3 * (2:ℝ) ^ ℓ + 6 * ((2:ℝ) ^ ℓ) ^ 2)) fun ξ hξ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    refine b01h_symb_zero hab ℓ _ ?_
    rwa [LinearIsometryEquiv.norm_map]
  have hc : Continuous (fun ξ ↦ bandSymbol A Bb ℓ (k02R b0 b1 ξ)) := hs.continuous
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨hcs.hasTemperateGrowth hs, hc, B, hB⟩

/-- The `L²` multiplier agrees a.e. with the Fourier integral on Schwartz inputs. -/
lemma k02_mult_ae (f : SchwartzMap Plane ℂ) (m : Plane → ℂ) (hmc : Continuous m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) :
    (multiplierL2 m (asL2 ⇑f) : Plane → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (⇑f) ξ) := by
  have hf2 : MemLp (⇑f) 2 volume := f.memLp 2
  have e1 : asL2 (⇑f) = f.toLp 2 := by rw [b01h_asL2_of _ hf2]; rfl
  set fS : SchwartzMap Plane ℂ := 𝓕 f with hfS
  have e2 : Lp.fourierTransformₗᵢ (X 2) ℂ (f.toLp 2) = fS.toLp 2 :=
    SchwartzMap.toLp_fourier_eq f
  set F : Plane → ℂ := fun ξ ↦ m ξ * 𝓕 (⇑f) ξ with hF
  have hFS : (⇑fS : Plane → ℂ) = 𝓕 (⇑f) := SchwartzMap.fourier_coe f
  have hF1 : Integrable F := by
    refine (fS.integrable.norm.const_mul B).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · rw [hF, ← hFS]; exact hmc.aestronglyMeasurable.mul fS.continuous.aestronglyMeasurable
    · simp only [hF, norm_mul, ← hFS]; exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)
  have hF2 : MemLp F 2 volume := by
    refine MemLp.of_le_mul (c := B) (fS.memLp 2) ?_ (ae_of_all _ fun ξ ↦ ?_)
    · rw [hF, ← hFS]; exact hmc.aestronglyMeasurable.mul fS.continuous.aestronglyMeasurable
    · simp only [hF, norm_mul, ← hFS]; exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)
  have hae : (fun ξ : Plane ↦ m ξ * ((Lp.fourierTransformₗᵢ (X 2) ℂ (asL2 (⇑f)) : Lp ℂ 2 (volume : Measure (X 2))) : Plane → ℂ) ξ) =ᵐ[volume] F := by
    rw [e1, e2]
    filter_upwards [fS.coeFn_toLp 2 volume] with ξ hξ
    simp only [hF]; rw [hξ, hFS]
  have hM : MemLp (fun ξ : Plane ↦ m ξ * ((Lp.fourierTransformₗᵢ (X 2) ℂ (asL2 (⇑f)) : Lp ℂ 2 (volume : Measure (X 2))) : Plane → ℂ) ξ) 2 volume :=
    hF2.ae_eq hae.symm
  unfold multiplierL2
  rw [b01h_asL2_of _ hM, (MemLp.toLp_eq_toLp_iff hM hF2).2 hae]
  exact b01h_L2inv_ae F hF1 hF2

lemma k02_p_bdd {A Bb : ℝ → ℂ} (hab : AdmissibleBandCutoffs A Bb) (ℓ : ℤ) :
    Continuous (bandSymbol A Bb ℓ) ∧ ∃ B, ∀ ξ, ‖bandSymbol A Bb ℓ ξ‖ ≤ B := by
  have hc : Continuous (bandSymbol A Bb ℓ) := (k02_bandSymbol_smooth hab ℓ).continuous
  have hcs : HasCompactSupport (bandSymbol A Bb ℓ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane)
      (3 * (2:ℝ) ^ ℓ + 6 * ((2:ℝ) ^ ℓ) ^ 2)) fun ξ hξ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    exact b01h_symb_zero hab ℓ _ hξ
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨hc, B, hB⟩

/-- The Schwartz band piece is the reflected band projection of the reflected input. -/
lemma k02_bp_ae {A Bb : ℝ → ℂ} (hab : AdmissibleBandCutoffs A Bb) (f : SchwartzMap Plane ℂ)
    (b0 b1 : Bool) (ℓ : ℤ) (G : SchwartzMap Plane ℂ)
    (hG : ∀ ξ, fourier2 G ξ = bandSymbol A Bb ℓ (k02R b0 b1 ξ) * fourier2 f ξ) :
    ∀ᵐ x ∂volume, G x = bandProjection A Bb ℓ (fun z ↦ f (k02R b0 b1 z)) (k02R b0 b1 x) := by
  set R := k02R b0 b1 with hR
  set fR : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.toContinuousLinearEquiv f with hfR
  have hfR' : (⇑fR : Plane → ℂ) = fun z ↦ f (R z) := rfl
  obtain ⟨hpc, B, hB⟩ := k02_p_bdd hab ℓ
  have h1 := k02_mult_ae fR (bandSymbol A Bb ℓ) hpc B hB
  have hmp := R.measurePreserving
  have h2 : ∀ z, 𝓕⁻ (fun ξ ↦ bandSymbol A Bb ℓ ξ * 𝓕 (⇑fR) ξ) z = G (R z) := by
    intro z
    rw [b01h_inv_plane, ← k02_inv2 G (R z)]
    simp_rw [hG]
    rw [← hmp.integral_comp R.toHomeomorph.measurableEmbedding
      (fun η ↦ bandSymbol A Bb ℓ (R η) * fourier2 f η * character ((R z) 0 * η 0 + (R z) 1 * η 1))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only
    rw [k02_RR, k02_R_dot, ← SchwartzMap.fourier_coe, ← d07_fourier2_eq, hfR',
      k02_fourier2_R]
  have h3 : ∀ᵐ z ∂volume, bandProjection A Bb ℓ (⇑fR) z = G (R z) := by
    filter_upwards [h1] with z hz
    exact (show bandProjection A Bb ℓ (⇑fR) z = _ from hz).trans (h2 z)
  have h4 := hmp.quasiMeasurePreserving.ae h3
  filter_upwards [h4] with x hx
  rw [hR, k02_RR] at hx
  rw [← hfR']; exact hx.symm

lemma k02_nn_eLp (p : ℝ) (hp : 0 < p) (f : SchwartzMap Plane ℂ) :
    nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal ‖f x‖) =
      eLpNorm f (ENNReal.ofReal p) volume := by
  unfold nonnegativeLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    f.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp_rw [ofReal_norm]

lemma k02_nn_const_mul (p : ℝ) (hp : 0 < p) (c : ℝ≥0∞) (hc : c ≠ ⊤) (F : Plane → ℝ≥0∞) :
    nonnegativeLpNorm volume p (fun x ↦ c * F x) = c * nonnegativeLpNorm volume p F := by
  unfold nonnegativeLpNorm
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

lemma k02_mink {ι : Type*} (p : ℝ) (hp : 1 ≤ p) (s : Finset ι) (F : ι → Plane → ℝ≥0∞)
    (hF : ∀ i, AEMeasurable (F i) volume) :
    nonnegativeLpNorm volume p (fun x ↦ ∑ i ∈ s, F i x) ≤
      ∑ i ∈ s, nonnegativeLpNorm volume p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold nonnegativeLpNorm
    have hp0 : (0:ℝ) < p := by linarith
    simp [ENNReal.zero_rpow_of_pos hp0, hp0]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : AEMeasurable (fun x ↦ ∑ i ∈ s, F i x) volume :=
      Finset.aemeasurable_fun_sum s fun i _ ↦ hF i
    have := ENNReal.lintegral_Lp_add_le (μ := volume) (hF i) hs hp
    unfold nonnegativeLpNorm at ih ⊢
    exact this.trans (add_le_add le_rfl ih)

lemma k02_sq1 (a : ℝ≥0∞) : (a ^ (2:ℝ)) ^ (1/2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul]; norm_num

lemma k02_le_sq {n : ℕ} (F : Fin n → Plane → ℝ≥0∞) (j : Fin n) (x : Plane) :
    F j x ≤ Vector.sqFun F x := by
  unfold Vector.sqFun
  rw [← k02_sq1 (F j x)]
  exact ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun k ↦ F k x ^ (2:ℝ))
    (fun _ _ ↦ zero_le) (Finset.mem_univ j)) (by norm_num)

/-- Square function of the band pieces. -/
lemma k02_band_sq {A Bb : ℝ → ℂ} (hab : AdmissibleBandCutoffs A Bb) (p : ℝ) (hp : 1 < p)
    (CB : ℝ) (hCB : ∀ g : Plane → ℂ, MemLp g 2 volume → MemLp g (ENNReal.ofReal p) volume →
      nonnegativeLpNorm volume p (parabolicSquareFunction A Bb g) ≤
        ENNReal.ofReal CB * eLpNorm g (ENNReal.ofReal p) volume)
    (f : SchwartzMap Plane ℂ) (b0 b1 : Bool) {n : ℕ} (ℓ : Fin n → ℤ)
    (hinj : Function.Injective ℓ) (G : ℤ → SchwartzMap Plane ℂ)
    (hG : ∀ m ξ, fourier2 (G m) ξ = bandSymbol A Bb m (k02R b0 b1 ξ) * fourier2 f ξ) :
    nonnegativeLpNorm volume p (Vector.sqFun fun j x ↦ ENNReal.ofReal ‖G (ℓ j) x‖) ≤
      ENNReal.ofReal CB * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set R := k02R b0 b1 with hR
  set fR : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.toContinuousLinearEquiv f with hfR
  have hfR' : (⇑fR : Plane → ℂ) = fun z ↦ f (R z) := rfl
  have hae : ∀ᵐ x ∂volume, ∀ m : ℤ,
      G m x = bandProjection A Bb m (fun z ↦ f (R z)) (R x) :=
    ae_all_iff.2 fun m ↦ k02_bp_ae hab f b0 b1 m (G m) (hG m)
  have hpt : ∀ᵐ x ∂volume, Vector.sqFun (fun j x ↦ ENNReal.ofReal ‖G (ℓ j) x‖) x ≤
      parabolicSquareFunction A Bb (⇑fR) (R x) := by
    filter_upwards [hae] with x hx
    unfold Vector.sqFun parabolicSquareFunction
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have e : ∀ j, ENNReal.ofReal ‖G (ℓ j) x‖ ^ (2:ℝ) =
        (fun m ↦ ‖bandProjection A Bb m (⇑fR) (R x)‖ₑ ^ 2) (ℓ j) := by
      intro j
      simp only
      rw [hx, ofReal_norm, ← hfR', ENNReal.rpow_two]
    simp_rw [e]
    rw [← Finset.sum_image (s := Finset.univ) (g := ℓ)
      (f := fun m ↦ ‖bandProjection A Bb m (⇑fR) (R x)‖ₑ ^ 2) (fun i _ j _ h ↦ hinj h)]
    exact ENNReal.sum_le_tsum _
  refine (Vector.q09_norm_mono_ae volume hp0 hpt).trans ?_
  have hmp := R.measurePreserving
  have heq : nonnegativeLpNorm volume p (fun x ↦ parabolicSquareFunction A Bb (⇑fR) (R x)) =
      nonnegativeLpNorm volume p (parabolicSquareFunction A Bb (⇑fR)) := by
    unfold nonnegativeLpNorm
    congr 1
    exact hmp.lintegral_comp_emb R.toHomeomorph.measurableEmbedding
      (fun y ↦ parabolicSquareFunction A Bb (⇑fR) y ^ p)
  rw [heq]
  refine (hCB _ (fR.memLp 2) (fR.memLp _)).trans (le_of_eq ?_)
  congr 1
  rw [hfR']
  exact eLpNorm_comp_measurePreserving (g := (⇑f : Plane → ℂ)) f.continuous.aestronglyMeasurable hmp

/-! ### The symbol decomposition -/

lemma k02_realSign_mul {c : ℝ} (hc : 0 < c) (v : ℝ) : realSign (c * v) = realSign v := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · rw [v01_realSign_neg h, v01_realSign_neg (mul_neg_of_pos_of_neg hc h)]
  · simp
  · rw [v01_realSign_pos h, v01_realSign_pos (mul_pos hc h)]

lemma k02_edge_hil (β : ℝ → ℂ) (s τ ξ : ℝ) :
    bandEdge β s τ ξ = (-(Real.pi : ℂ)) * (hilbertSymbol τ ξ * β ((ξ - τ) / s)) := by
  unfold bandEdge hilbertSymbol; ring

lemma k02_edge_rho (β : ℝ → ℂ) {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (τ ξ : ℝ) :
    bandEdge β (u * s) τ ξ - bandEdge β s τ ξ = k02rho β u ((ξ - τ) / s) := by
  unfold bandEdge k02rho
  have h1 : realSign ((ξ - τ) / s) = realSign (ξ - τ) := by
    rw [div_eq_inv_mul, k02_realSign_mul (inv_pos.2 hs)]
  have h2 : (ξ - τ) / s / u = (ξ - τ) / (u * s) := by field_simp
  rw [h1, h2]; ring

lemma k02_edge_supp {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {s : ℝ} (hs : 0 < s) {τ ξ : ℝ}
    (h : bandEdge β s τ ξ ≠ 0) : |ξ - τ| < 7/32 * s := by
  by_contra hc
  apply h
  have : 7/32 ≤ |(ξ - τ) / s| := by
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]; linarith
  unfold bandEdge; rw [k02_beta_zero hβ this, mul_zero]

lemma k02_edge_meas {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (s τ : ℝ) : Measurable (bandEdge β s τ) := by
  unfold bandEdge
  exact (measurable_const.mul (Complex.measurable_ofReal.comp
    (k02_k07_realSign_meas.comp (measurable_id.sub_const τ)))).mul
    ((hβ.1 0).continuous.measurable.comp ((measurable_id.sub_const τ).div_const s))

lemma k02_edge_bd {β : ℝ → ℂ} (B : ℝ) (hB : ∀ u, ‖β u‖ ≤ B) (s τ ξ : ℝ) :
    ‖bandEdge β s τ ξ‖ ≤ Real.pi * B := by
  unfold bandEdge
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have := k02_k07_realSign_abs (ξ - τ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  calc Real.pi * |realSign (ξ - τ)| * ‖β ((ξ - τ) / s)‖ ≤ Real.pi * 1 * B := by
        gcongr; exact hB _
    _ = _ := by ring

lemma k02_band_bounds {t : ℝ} (ht : 0 < t) :
    0 < pow2 (bandIndex t) ∧ pow2 (bandIndex t) ≤ t ∧ t < 2 * pow2 (bandIndex t) := by
  unfold pow2 bandIndex
  have h1 := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) ht
  have h2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) t
  push_cast at h1 h2
  rw [zpow_add_one₀ (by norm_num)] at h2
  exact ⟨by positivity, h1, by linarith⟩

lemma k02_pow2_two (ℓ : ℤ) : pow2 (2 * ℓ) = pow2 ℓ ^ 2 := by
  unfold pow2; rw [mul_comm, zpow_mul]; norm_cast

/-- Band localization of the replacement terms. -/
lemma k02_band_one {A Bb : ℝ → ℂ} (hab : AdmissibleBandCutoffs A Bb) {t : ℝ} (ht : 0 < t)
    (b0 b1 : Bool) (ξ : Plane) (h0 : |ξ 0 - k02sg b0 * t| < 7/32 * t)
    (h1 : |ξ 1 - k02sg b1 * t ^ 2| < 7/32 * t ^ 2) :
    bandSymbol A Bb (bandIndex t) (k02R b0 b1 ξ) = 1 := by
  obtain ⟨hL, hLt, htL⟩ := k02_band_bounds ht
  set L := pow2 (bandIndex t) with hLdef
  have e1 : (2:ℝ) ^ (-bandIndex t) = L⁻¹ := by rw [hLdef, pow2, zpow_neg]
  have e2 : (2:ℝ) ^ (-(2 * bandIndex t)) = (L ^ 2)⁻¹ := by
    rw [zpow_neg, ← pow2, k02_pow2_two]
  unfold bandSymbol
  rw [k02_R0, k02_R1, e1, e2]
  have s0 : k02sg b0 * ξ 0 - t = k02sg b0 * (ξ 0 - k02sg b0 * t) := by
    rw [mul_sub, ← mul_assoc, k02_sg_sq, one_mul]
  have s1 : k02sg b1 * ξ 1 - t ^ 2 = k02sg b1 * (ξ 1 - k02sg b1 * t ^ 2) := by
    rw [mul_sub, ← mul_assoc, k02_sg_sq, one_mul]
  have a0 : |k02sg b0 * ξ 0 - t| < 7/32 * t := by rw [s0, abs_mul, k02_sg_abs, one_mul]; exact h0
  have a1 : |k02sg b1 * ξ 1 - t ^ 2| < 7/32 * t ^ 2 := by
    rw [s1, abs_mul, k02_sg_abs, one_mul]; exact h1
  rw [abs_lt] at a0 a1
  have hL2 : 0 < L ^ 2 := by positivity
  have ht2 : L ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hL.le hLt 2
  have ht2' : t ^ 2 < 4 * L ^ 2 := by nlinarith
  rw [hab.2.2.1 _ ?_, hab.2.2.2 _ ?_, mul_one]
  · rw [mem_Icc, inv_mul_eq_div, le_div_iff₀ hL2, div_le_iff₀ hL2]
    constructor <;> nlinarith
  · rw [mem_Icc, inv_mul_eq_div, le_div_iff₀ hL, div_le_iff₀ hL]
    constructor <;> nlinarith

/-- Almost every point has good coordinates for an a.e. property on the line. -/
lemma k02_ae_coord (P : ℝ → Prop) (hP : ∀ᵐ u ∂volume, P u) {c : ℝ} (hc : c ≠ 0) (i : Fin 2) :
    ∀ᵐ ξ ∂(volume : Measure Plane), P (ξ i / c) := by
  have h1 : ∀ᵐ v ∂(volume : Measure ℝ), P (v / c) := by
    have := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
      (inv_ne_zero hc)).ae hP
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have hsymm := RectangleFourierSum.Internal.Maximal.m02_P_mp.symm RectangleFourierSum.Internal.Maximal.m02P
  have he : ∀ ξ : Plane, ξ = point (RectangleFourierSum.Internal.Maximal.m02P.symm ξ).1
      (RectangleFourierSum.Internal.Maximal.m02P.symm ξ).2 := by
    intro ξ
    conv_lhs => rw [← RectangleFourierSum.Internal.Maximal.m02P.apply_symm_apply ξ]
    rfl
  fin_cases i
  · have hq : QuasiMeasurePreserving (fun ξ : Plane ↦ ξ 0) volume volume := by
      have e : (fun ξ : Plane ↦ ξ 0) = Prod.fst ∘ RectangleFourierSum.Internal.Maximal.m02P.symm := by
        funext ξ
        conv_lhs => rw [he ξ]
        simp
      rw [e]
      exact Measure.quasiMeasurePreserving_fst.comp hsymm.quasiMeasurePreserving
    exact MeasureTheory.QuasiMeasurePreserving.ae hq h1
  · have hq : QuasiMeasurePreserving (fun ξ : Plane ↦ ξ 1) volume volume := by
      have e : (fun ξ : Plane ↦ ξ 1) = Prod.snd ∘ RectangleFourierSum.Internal.Maximal.m02P.symm := by
        funext ξ
        conv_lhs => rw [he ξ]
        simp
      rw [e]
      exact Measure.quasiMeasurePreserving_snd.comp hsymm.quasiMeasurePreserving
    exact MeasureTheory.QuasiMeasurePreserving.ae hq h1

/-- The non-corner part of the rectangle symbol. -/
def k02D (β a : ℝ → ℂ) (t : ℝ) (ξ : Plane) : ℂ :=
  a (ξ 0 / t) * a (ξ 1 / t ^ 2) +
  ∑ b : Bool, ((k02sg b : ℂ) * (1 / (2 * (Real.pi : ℂ) * Complex.I))) * a (ξ 0 / t) *
      bandEdge β (t ^ 2) (k02sg b * t ^ 2) (ξ 1) +
  ∑ b : Bool, ((k02sg b : ℂ) * (1 / (2 * (Real.pi : ℂ) * Complex.I))) *
      bandEdge β t (k02sg b * t) (ξ 0) * a (ξ 1 / t ^ 2) +
  ∑ b : Bool, ∑ b' : Bool,
    (((k02sg b : ℂ) * k02sg b' * (1 / (2 * (Real.pi : ℂ) * Complex.I)) ^ 2) *
        (bandEdge β t (k02sg b * t) (ξ 0) - bandEdge β (pow2 (bandIndex t)) (k02sg b * t) (ξ 0)) *
        bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) +
      ((k02sg b : ℂ) * k02sg b' * (1 / (2 * (Real.pi : ℂ) * Complex.I)) ^ 2) *
        bandEdge β (pow2 (bandIndex t)) (k02sg b * t) (ξ 0) *
        (bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) -
          bandEdge β (pow2 (2 * bandIndex t)) (k02sg b' * t ^ 2) (ξ 1)))

lemma k02_m_edge (β : ℝ → ℂ) {t : ℝ} (ht : 0 < t) (c ξ : ℝ) :
    -(Real.pi : ℂ) * Complex.I * (realSign (ξ / t - c) : ℂ) * β (ξ / t - c) =
      bandEdge β t (c * t) ξ := by
  unfold bandEdge
  have e : ξ / t - c = (ξ - c * t) / t := by field_simp
  rw [e, div_eq_inv_mul (ξ - c * t), k02_realSign_mul (inv_pos.2 ht), ← div_eq_inv_mul]

/-- The algebraic decomposition, valid a.e. -/
lemma k02_decomp (β a : ℝ → ℂ)
    (ha : ∀ᵐ u ∂volume, (if u ∈ Icc (-1:ℝ) 1 then (1:ℂ) else 0) = a u +
      ((-(Real.pi:ℂ) * Complex.I * (realSign (u - 1) : ℂ) * β (u - 1)) -
        (-(Real.pi:ℂ) * Complex.I * (realSign (u + 1) : ℂ) * β (u + 1))) /
          (2 * (Real.pi:ℂ) * Complex.I))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ξ ∂(volume : Measure Plane),
      (if ξ ∈ parabolicRectangle t then (1:ℂ) else 0) - cornerSymbol β t ξ = k02D β a t ξ := by
  have ht2 : 0 < t ^ 2 := by positivity
  filter_upwards [k02_ae_coord _ ha ht.ne' 0, k02_ae_coord _ ha ht2.ne' 1] with ξ h0 h1
  have hrect : (if ξ ∈ parabolicRectangle t then (1:ℂ) else 0) =
      (if ξ 0 / t ∈ Icc (-1:ℝ) 1 then (1:ℂ) else 0) *
        (if ξ 1 / t ^ 2 ∈ Icc (-1:ℝ) 1 then (1:ℂ) else 0) := by
    have e0 : ξ 0 / t ∈ Icc (-1:ℝ) 1 ↔ |ξ 0| ≤ t := by
      rw [mem_Icc, le_div_iff₀ ht, div_le_iff₀ ht, abs_le]; constructor <;>
        rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have e1 : ξ 1 / t ^ 2 ∈ Icc (-1:ℝ) 1 ↔ |ξ 1| ≤ t ^ 2 := by
      rw [mem_Icc, le_div_iff₀ ht2, div_le_iff₀ ht2, abs_le]; constructor <;>
        rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have hm : ξ ∈ parabolicRectangle t ↔ (|ξ 0| ≤ t ∧ |ξ 1| ≤ t ^ 2) := Iff.rfl
    by_cases hA : |ξ 0| ≤ t <;> by_cases hB : |ξ 1| ≤ t ^ 2 <;> simp [hm, e0, e1, hA, hB]
  rw [hrect, h0, h1]
  have u1 : ξ 0 / t + 1 = ξ 0 / t - (-1) := by ring
  have u2 : ξ 1 / t ^ 2 + 1 = ξ 1 / t ^ 2 - (-1) := by ring
  rw [u1, u2, k02_m_edge β ht, k02_m_edge β ht, k02_m_edge β ht2, k02_m_edge β ht2]
  unfold cornerSymbol k02D
  simp only [Finset.sum_pair (show (1:ℝ) ≠ -1 by norm_num), Fintype.sum_bool, k02sg]
  simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul, k02_pow2_two]
  push_cast
  ring

/-! ### Term bounds at a fixed parameter -/

lemma k02_KD_mk (σ : ℝ → ℂ) (hσ : ∀ r : ℕ, ContDiff ℝ r σ) (hcs : HasCompactSupport σ) (D : ℝ)
    (hD : (∫ v, ‖σ v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 σ v‖ ≤ D)
    (τ r : ℝ) (hr : 0 < r) : ∃ k, k02KD (fun η ↦ σ ((η - τ) / r)) k D r := by
  obtain ⟨k, hkc, hkσ, hkb⟩ := k02_ker1 σ hσ hcs
  have hkD : ∀ u, ‖k u‖ ≤ D * (1 + u ^ 2)⁻¹ := fun u ↦
    (hkb u).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  obtain ⟨c1, c2, c3, c4⟩ := k02_ker_scale σ k D hkc hkσ hkD τ r hr
  exact ⟨_, c1, c2, c3, c4⟩

lemma k02_tSH {β : ℝ → ℂ} (g : SchwartzMap Plane ℂ) (c : ℂ) (hc : ‖c‖ * Real.pi ≤ 1)
    (s0 k0 k1 : ℝ → ℂ) (D r0 s τ : ℝ) (h0 : k02KD s0 k0 D r0)
    (h1 : k02KD (fun η ↦ β ((η - τ) / s)) k1 D s) (hr0 : 0 < r0) (hs : 0 < s) (hD : 0 ≤ D)
    (x : Plane) :
    ‖∫ ξ, c * s0 (ξ 0) * bandEdge β s τ (ξ 1) * fourier2 g ξ *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal (256 * D * D) *
        strongMaximal (fun y ↦ (Vector.coordCarleson 1 g y).toReal) x := by
  have e : (fun ξ : Plane ↦ c * s0 (ξ 0) * bandEdge β s τ (ξ 1) * fourier2 g ξ *
      character (x 0 * ξ 0 + x 1 * ξ 1)) = fun ξ ↦ (c * -(Real.pi : ℂ)) *
      (s0 (ξ 0) * β ((ξ 1 - τ) / s) * (hilbertSymbol τ (ξ 1) * fourier2 g ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1)) := by
    funext ξ; rw [k02_edge_hil]; ring
  rw [e, integral_const_mul, enorm_mul]
  have hcc : ‖c * -(Real.pi : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact ENNReal.ofReal_le_one.2 hc
  calc _ ≤ 1 * ‖∫ ξ, s0 (ξ 0) * β ((ξ 1 - τ) / s) * (hilbertSymbol τ (ξ 1) * fourier2 g ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact k02_SH g s0 k0 _ k1 D r0 D s τ h0 h1 hr0 hs hD hD x

lemma k02_tHS {β : ℝ → ℂ} (g : SchwartzMap Plane ℂ) (c : ℂ) (hc : ‖c‖ * Real.pi ≤ 1)
    (s1 k0 k1 : ℝ → ℂ) (D r1 s τ : ℝ) (h0 : k02KD (fun η ↦ β ((η - τ) / s)) k0 D s)
    (h1 : k02KD s1 k1 D r1) (hr1 : 0 < r1) (hs : 0 < s) (hD : 0 ≤ D) (x : Plane) :
    ‖∫ ξ, c * bandEdge β s τ (ξ 0) * s1 (ξ 1) * fourier2 g ξ *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal (256 * D * D) *
        strongMaximal (fun y ↦ (Vector.coordCarleson 0 g y).toReal) x := by
  have e : (fun ξ : Plane ↦ c * bandEdge β s τ (ξ 0) * s1 (ξ 1) * fourier2 g ξ *
      character (x 0 * ξ 0 + x 1 * ξ 1)) = fun ξ ↦ (c * -(Real.pi : ℂ)) *
      (β ((ξ 0 - τ) / s) * s1 (ξ 1) * (hilbertSymbol τ (ξ 0) * fourier2 g ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1)) := by
    funext ξ; rw [k02_edge_hil]; ring
  rw [e, integral_const_mul, enorm_mul]
  have hcc : ‖c * -(Real.pi : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact ENNReal.ofReal_le_one.2 hc
  calc _ ≤ 1 * ‖∫ ξ, β ((ξ 0 - τ) / s) * s1 (ξ 1) * (hilbertSymbol τ (ξ 0) * fourier2 g ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact k02_HS g _ k0 s1 k1 D s D r1 τ h0 h1 hs hr1 hD hD x

lemma k02_swapG (f G : SchwartzMap Plane ℂ) (q : Plane → ℂ)
    (hG : ∀ ξ, fourier2 G ξ = q ξ * fourier2 f ξ) (S : Plane → ℂ)
    (hS : ∀ ξ, S ξ ≠ 0 → q ξ = 1) (x : Plane) :
    ∫ ξ, S ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      ∫ ξ, S ξ * fourier2 G ξ * character (x 0 * ξ 0 + x 1 * ξ 1) := by
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  by_cases h : S ξ = 0
  · simp [h]
  · simp only; rw [hG, hS ξ h, one_mul]

lemma k02_int_prod (f : SchwartzMap Plane ℂ) (c : ℂ) (s0 s1 : ℝ → ℂ) (h0 : Measurable s0)
    (B0 : ℝ) (hb0 : ∀ u, ‖s0 u‖ ≤ B0) (h1 : Measurable s1) (B1 : ℝ) (hb1 : ∀ u, ‖s1 u‖ ≤ B1)
    (x : Plane) :
    Integrable (fun ξ : Plane ↦ c * s0 (ξ 0) * s1 (ξ 1) * fourier2 f ξ *
      character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  have hB0 : 0 ≤ B0 := (norm_nonneg _).trans (hb0 0)
  refine ((k02_k11_fourier2_int f).norm.const_mul (‖c‖ * B0 * B1)).mono' ?_
    (ae_of_all _ fun ξ ↦ ?_)
  · exact (((measurable_const.mul (h0.comp k02_c0.measurable)).mul
      (h1.comp k02_c1.measurable)).aestronglyMeasurable.mul
      (k02_k11_fourier2_cont f).aestronglyMeasurable).mul
      (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_character, mul_one]
    have := hb0 (ξ 0); have := hb1 (ξ 1)
    gcongr

lemma k02_c1_norm : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]

lemma k02_sgC_norm (b : Bool) : ‖((k02sg b : ℝ) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, k02_sg_abs]

lemma k02_cA (b : Bool) :
    ‖((k02sg b : ℝ) : ℂ) * (1 / (2 * (Real.pi : ℂ) * Complex.I))‖ * Real.pi ≤ 1 := by
  rw [norm_mul, k02_sgC_norm, k02_c1_norm, one_mul]
  have := Real.pi_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith

lemma k02_cB (b b' : Bool) :
    ‖((k02sg b : ℝ) : ℂ) * ((k02sg b' : ℝ) : ℂ) * (1 / (2 * (Real.pi : ℂ) * Complex.I)) ^ 2‖ *
      Real.pi ≤ 1 := by
  rw [norm_mul, norm_mul, k02_sgC_norm, k02_sgC_norm, norm_pow, k02_c1_norm, one_mul, one_mul]
  have := Real.pi_gt_three
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith

/-- The pointwise bound at a fixed parameter. -/
lemma k02_fixed_t {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {A Bb : ℝ → ℂ}
    (hab : AdmissibleBandCutoffs A Bb) (a : ℝ → ℂ) (hac : Continuous a) (Ba : ℝ)
    (hBa : ∀ u, ‖a u‖ ≤ Ba) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ) (D : ℝ) (hD : 0 ≤ D)
    (hKa : ∀ τ r, 0 < r → ∃ k, k02KD (fun η ↦ a ((η - τ) / r)) k D r)
    (hKb : ∀ τ r, 0 < r → ∃ k, k02KD (fun η ↦ β ((η - τ) / r)) k D r)
    (hKr : ∀ w, 1 ≤ w → w ≤ 4 → ∀ τ r, 0 < r →
      ∃ k, k02KD (fun η ↦ k02rho β w ((η - τ) / r)) k D r)
    (f : SchwartzMap Plane ℂ) (G : Bool → Bool → ℤ → SchwartzMap Plane ℂ)
    (hG : ∀ b b' m ξ, fourier2 (G b b' m) ξ = bandSymbol A Bb m (k02R b b' ξ) * fourier2 f ξ)
    {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖∫ ξ, k02D β a t ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal (256 * D * D) * strongMaximal (fun y ↦ ‖f y‖) x +
      ∑ _b : Bool, ENNReal.ofReal (256 * D * D) *
        strongMaximal (fun y ↦ (Vector.coordCarleson 1 f y).toReal) x +
      ∑ _b : Bool, ENNReal.ofReal (256 * D * D) *
        strongMaximal (fun y ↦ (Vector.coordCarleson 0 f y).toReal) x +
      ∑ b : Bool, ∑ b' : Bool,
        (ENNReal.ofReal (256 * D * D) * strongMaximal
            (fun y ↦ (Vector.coordCarleson 1 (G b b' (bandIndex t)) y).toReal) x +
          ENNReal.ofReal (256 * D * D) * strongMaximal
            (fun y ↦ (Vector.coordCarleson 0 (G b b' (bandIndex t)) y).toReal) x) := by
  obtain ⟨hL, hLt, htL⟩ := k02_band_bounds ht
  set ℓ := bandIndex t with hℓ
  set L := pow2 ℓ with hLdef
  set L2 := pow2 (2 * ℓ) with hL2def
  have hL2 : L2 = L ^ 2 := k02_pow2_two ℓ
  have hL2p : 0 < L2 := by rw [hL2]; positivity
  have ht2 : 0 < t ^ 2 := by positivity
  set u := t / L with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ hL]; linarith
  have hu2 : u ≤ 2 := by rw [hudef, div_le_iff₀ hL]; linarith
  have hu0 : 0 < u := by linarith
  have htu : u * L = t := by rw [hudef]; field_simp
  have htu2 : u ^ 2 * L2 = t ^ 2 := by rw [hL2, ← htu]; ring
  have hLL2 : L2 ≤ t ^ 2 := by rw [hL2]; exact pow_le_pow_left₀ hL.le hLt 2
  set c1 : ℂ := 1 / (2 * (Real.pi : ℂ) * Complex.I) with hc1
  set e : Plane → ℂ := fun ξ ↦ character (x 0 * ξ 0 + x 1 * ξ 1) with he
  set K := ENNReal.ofReal (256 * D * D) with hK
  have ham : Measurable a := hac.measurable
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  have hEm : ∀ s τ, Measurable (bandEdge β s τ) := fun s τ ↦ k02_edge_meas hβ s τ
  have hEb : ∀ s τ v, ‖bandEdge β s τ v‖ ≤ Real.pi * Bβ := fun s τ v ↦ k02_edge_bd Bβ hBβ s τ v
  have hEDb : ∀ s s' τ v, ‖bandEdge β s τ v - bandEdge β s' τ v‖ ≤ Real.pi * Bβ + Real.pi * Bβ :=
    fun s s' τ v ↦ (norm_sub_le _ _).trans (add_le_add (hEb _ _ _) (hEb _ _ _))
  -- the five families of integrands
  have i1 := k02_int_prod f 1 (fun v ↦ a (v / t)) (fun v ↦ a (v / t ^ 2))
    (ham.comp (measurable_id.div_const _)) Ba (fun v ↦ hBa _)
    (ham.comp (measurable_id.div_const _)) Ba (fun v ↦ hBa _) x
  have i2 : ∀ b : Bool, Integrable (fun ξ : Plane ↦ ((k02sg b : ℂ) * c1) * a (ξ 0 / t) *
      bandEdge β (t ^ 2) (k02sg b * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ) := fun b ↦
    k02_int_prod f _ (fun v ↦ a (v / t)) _ (ham.comp (measurable_id.div_const _)) Ba
      (fun v ↦ hBa _) (hEm _ _) _ (hEb _ _) x
  have i3 : ∀ b : Bool, Integrable (fun ξ : Plane ↦ ((k02sg b : ℂ) * c1) *
      bandEdge β t (k02sg b * t) (ξ 0) * a (ξ 1 / t ^ 2) * fourier2 f ξ * e ξ) := fun b ↦
    k02_int_prod f _ _ (fun v ↦ a (v / t ^ 2)) (hEm _ _) _ (hEb _ _)
      (ham.comp (measurable_id.div_const _)) Ba (fun v ↦ hBa _) x
  have i4 : ∀ b b' : Bool, Integrable (fun ξ : Plane ↦
      ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
        (bandEdge β t (k02sg b * t) (ξ 0) - bandEdge β L (k02sg b * t) (ξ 0)) *
        bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ) := fun b b' ↦
    k02_int_prod f _ (fun v ↦ bandEdge β t (k02sg b * t) v - bandEdge β L (k02sg b * t) v) _
      ((hEm _ _).sub (hEm _ _)) _ (hEDb _ _ _) (hEm _ _) _ (hEb _ _) x
  have i5 : ∀ b b' : Bool, Integrable (fun ξ : Plane ↦
      ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) * bandEdge β L (k02sg b * t) (ξ 0) *
        (bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) -
          bandEdge β L2 (k02sg b' * t ^ 2) (ξ 1)) * fourier2 f ξ * e ξ) := fun b b' ↦
    k02_int_prod f _ _
      (fun v ↦ bandEdge β (t ^ 2) (k02sg b' * t ^ 2) v - bandEdge β L2 (k02sg b' * t ^ 2) v)
      (hEm _ _) _ (hEb _ _) ((hEm _ _).sub (hEm _ _)) _ (hEDb _ _ _) x
  have hsplit : ∫ ξ, k02D β a t ξ * fourier2 f ξ * e ξ =
      (∫ ξ, 1 * a (ξ 0 / t) * a (ξ 1 / t ^ 2) * fourier2 f ξ * e ξ) +
      ∑ b : Bool, (∫ ξ, ((k02sg b : ℂ) * c1) * a (ξ 0 / t) *
        bandEdge β (t ^ 2) (k02sg b * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ) +
      ∑ b : Bool, (∫ ξ, ((k02sg b : ℂ) * c1) *
        bandEdge β t (k02sg b * t) (ξ 0) * a (ξ 1 / t ^ 2) * fourier2 f ξ * e ξ) +
      ∑ b : Bool, ∑ b' : Bool,
        ((∫ ξ, ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
          (bandEdge β t (k02sg b * t) (ξ 0) - bandEdge β L (k02sg b * t) (ξ 0)) *
          bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ) +
        (∫ ξ, ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) * bandEdge β L (k02sg b * t) (ξ 0) *
          (bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) -
            bandEdge β L2 (k02sg b' * t ^ 2) (ξ 1)) * fourier2 f ξ * e ξ)) := by
    have hfun : (fun ξ ↦ k02D β a t ξ * fourier2 f ξ * e ξ) = fun ξ ↦
        (1 * a (ξ 0 / t) * a (ξ 1 / t ^ 2) * fourier2 f ξ * e ξ) +
        ∑ b : Bool, (((k02sg b : ℂ) * c1) * a (ξ 0 / t) *
          bandEdge β (t ^ 2) (k02sg b * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ) +
        ∑ b : Bool, (((k02sg b : ℂ) * c1) *
          bandEdge β t (k02sg b * t) (ξ 0) * a (ξ 1 / t ^ 2) * fourier2 f ξ * e ξ) +
        ∑ b : Bool, ∑ b' : Bool,
          ((((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
            (bandEdge β t (k02sg b * t) (ξ 0) - bandEdge β L (k02sg b * t) (ξ 0)) *
            bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ) +
          (((k02sg b : ℂ) * k02sg b' * c1 ^ 2) * bandEdge β L (k02sg b * t) (ξ 0) *
            (bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) -
              bandEdge β L2 (k02sg b' * t ^ 2) (ξ 1)) * fourier2 f ξ * e ξ)) := by
      funext ξ
      simp only [k02D, Fintype.sum_bool]
      ring
    rw [hfun, integral_add, integral_add, integral_add, integral_finsetSum,
      integral_finsetSum, integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [integral_add (i4 b b') (i5 b b')]
      · exact fun b' _ ↦ (i4 b b').add (i5 b b')
    all_goals first
      | exact i1
      | exact fun b _ ↦ i2 b
      | exact fun b _ ↦ i3 b
      | exact fun b _ ↦ integrable_finsetSum Finset.univ fun b' _ ↦ (i4 b b').add (i5 b b')
      | exact integrable_finsetSum Finset.univ fun b _ ↦ i2 b
      | exact integrable_finsetSum Finset.univ fun b _ ↦ i3 b
      | exact integrable_finsetSum Finset.univ fun b _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦ (i4 b b').add (i5 b b')
      | exact i1.add (integrable_finsetSum Finset.univ fun b _ ↦ i2 b)
      | exact (i1.add (integrable_finsetSum Finset.univ fun b _ ↦ i2 b)).add
          (integrable_finsetSum Finset.univ fun b _ ↦ i3 b)
  -- kernel data
  have hKa0 : ∀ r, 0 < r → ∃ k, k02KD (fun η ↦ a (η / r)) k D r := fun r hr ↦ by
    simpa only [sub_zero] using hKa 0 r hr
  obtain ⟨ka1, hka1⟩ := hKa0 t ht
  obtain ⟨ka2, hka2⟩ := hKa0 (t ^ 2) ht2
  -- the bounds
  have b1 : ‖∫ ξ, 1 * a (ξ 0 / t) * a (ξ 1 / t ^ 2) * fourier2 f ξ * e ξ‖ₑ ≤
      K * strongMaximal (fun y ↦ ‖f y‖) x := by
    simp only [one_mul]
    exact k02_SS f _ ka1 _ ka2 D t D (t ^ 2) hka1 hka2 ht ht2 hD hD x
  have b2 : ∀ b : Bool, ‖∫ ξ, ((k02sg b : ℂ) * c1) * a (ξ 0 / t) *
      bandEdge β (t ^ 2) (k02sg b * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ‖ₑ ≤
      K * strongMaximal (fun y ↦ (Vector.coordCarleson 1 f y).toReal) x := by
    intro b
    obtain ⟨k1, hk1⟩ := hKb (k02sg b * t ^ 2) (t ^ 2) ht2
    exact k02_tSH f _ (k02_cA b) _ ka1 k1 D t (t ^ 2) _ hka1 hk1 ht ht2 hD x
  have b3 : ∀ b : Bool, ‖∫ ξ, ((k02sg b : ℂ) * c1) *
      bandEdge β t (k02sg b * t) (ξ 0) * a (ξ 1 / t ^ 2) * fourier2 f ξ * e ξ‖ₑ ≤
      K * strongMaximal (fun y ↦ (Vector.coordCarleson 0 f y).toReal) x := by
    intro b
    obtain ⟨k0, hk0⟩ := hKb (k02sg b * t) t ht
    exact k02_tHS f _ (k02_cA b) _ k0 ka2 D (t ^ 2) t _ hk0 hka2 ht2 ht hD x
  have b4 : ∀ b b' : Bool, ‖∫ ξ, ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
      (bandEdge β t (k02sg b * t) (ξ 0) - bandEdge β L (k02sg b * t) (ξ 0)) *
      bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) * fourier2 f ξ * e ξ‖ₑ ≤
      K * strongMaximal (fun y ↦ (Vector.coordCarleson 1 (G b b' ℓ) y).toReal) x := by
    intro b b'
    have hsw := k02_swapG f (G b b' ℓ) _ (hG b b' ℓ) (fun ξ ↦ ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
      (bandEdge β t (k02sg b * t) (ξ 0) - bandEdge β L (k02sg b * t) (ξ 0)) *
      bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1)) (fun ξ hξ ↦ by
        simp only [ne_eq, mul_eq_zero, not_or] at hξ
        obtain ⟨⟨-, hR⟩, hE⟩ := hξ
        refine k02_band_one hab ht b b' ξ ?_ (k02_edge_supp hβ ht2 hE)
        by_cases hE0 : bandEdge β t (k02sg b * t) (ξ 0) = 0
        · rw [hE0, zero_sub, neg_eq_zero] at hR
          exact (k02_edge_supp hβ hL hR).trans_le (by nlinarith)
        · exact k02_edge_supp hβ ht hE0) x
    simp only at hsw
    rw [hsw]
    have hr : ∀ v, bandEdge β t (k02sg b * t) v - bandEdge β L (k02sg b * t) v =
        k02rho β u ((v - k02sg b * t) / L) := fun v ↦ by
      have := k02_edge_rho β hu0 hL (k02sg b * t) v
      rwa [htu] at this
    simp_rw [hr]
    obtain ⟨k0, hk0⟩ := hKr u hu1 (by linarith) (k02sg b * t) L hL
    obtain ⟨k1, hk1⟩ := hKb (k02sg b' * t ^ 2) (t ^ 2) ht2
    exact k02_tSH (G b b' ℓ) _ (k02_cB b b') _ k0 k1 D L (t ^ 2) _ hk0 hk1 hL ht2 hD x
  have b5 : ∀ b b' : Bool, ‖∫ ξ, ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
      bandEdge β L (k02sg b * t) (ξ 0) *
      (bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) - bandEdge β L2 (k02sg b' * t ^ 2) (ξ 1)) *
      fourier2 f ξ * e ξ‖ₑ ≤
      K * strongMaximal (fun y ↦ (Vector.coordCarleson 0 (G b b' ℓ) y).toReal) x := by
    intro b b'
    have hsw := k02_swapG f (G b b' ℓ) _ (hG b b' ℓ) (fun ξ ↦ ((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
      bandEdge β L (k02sg b * t) (ξ 0) *
      (bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) - bandEdge β L2 (k02sg b' * t ^ 2) (ξ 1)))
      (fun ξ hξ ↦ by
        simp only [ne_eq, mul_eq_zero, not_or] at hξ
        obtain ⟨⟨-, hB⟩, hR⟩ := hξ
        refine k02_band_one hab ht b b' ξ ((k02_edge_supp hβ hL hB).trans_le (by nlinarith)) ?_
        by_cases hE1 : bandEdge β (t ^ 2) (k02sg b' * t ^ 2) (ξ 1) = 0
        · rw [hE1, zero_sub, neg_eq_zero] at hR
          exact (k02_edge_supp hβ hL2p hR).trans_le (by nlinarith)
        · exact k02_edge_supp hβ ht2 hE1) x
    simp only at hsw
    rw [hsw]
    have hr : ∀ v, bandEdge β (t ^ 2) (k02sg b' * t ^ 2) v - bandEdge β L2 (k02sg b' * t ^ 2) v =
        k02rho β (u ^ 2) ((v - k02sg b' * t ^ 2) / L2) := fun v ↦ by
      have := k02_edge_rho β (by positivity : 0 < u ^ 2) hL2p (k02sg b' * t ^ 2) v
      rwa [htu2] at this
    simp_rw [hr]
    obtain ⟨k0, hk0⟩ := hKb (k02sg b * t) L hL
    obtain ⟨k1, hk1⟩ := hKr (u ^ 2) (by nlinarith) (by nlinarith) (k02sg b' * t ^ 2) L2 hL2p
    exact k02_tHS (G b b' ℓ) _ (k02_cB b b') _ k0 k1 D L2 L _ hk0 hk1 hL2p hL hD x
  rw [hsplit]
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add
    ((enorm_add_le _ _).trans (add_le_add b1 ((enorm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ ↦ b2 b)))) ((enorm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ ↦ b3 b)))) ((enorm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ ↦ (enorm_sum_le _ _).trans
        (Finset.sum_le_sum fun b' _ ↦ (enorm_add_le _ _).trans (add_le_add (b4 b b') (b5 b b'))))))

/-! ### Assembly -/

lemma k02_sq_meas {n : ℕ} (F : Fin n → Plane → ℝ≥0∞) (hF : ∀ j, Measurable (F j)) :
    Measurable (Vector.sqFun F) := by
  unfold Vector.sqFun
  exact (Finset.measurable_sum _ fun j _ ↦ (hF j).pow_const _).pow_const _

lemma k02_sq_one (F : Plane → ℝ≥0∞) : Vector.sqFun (fun _ : Fin 1 ↦ F) = F := by
  funext x; unfold Vector.sqFun; rw [Fin.sum_univ_one, k02_sq1]

lemma k02_strong_meas (g : Plane → ℝ) : Measurable (strongMaximal g) :=
  RectangleFourierSum.Internal.Maximal.m02_strong_measurable g

lemma k02_mink2 (p : ℝ) (hp : 1 ≤ p) (F G : Plane → ℝ≥0∞) (hF : AEMeasurable F volume)
    (hG : AEMeasurable G volume) :
    nonnegativeLpNorm volume p (fun x ↦ F x + G x) ≤
      nonnegativeLpNorm volume p F + nonnegativeLpNorm volume p G :=
  ENNReal.lintegral_Lp_add_le hF hG hp

/-- The scalar operators of `Vector.vector_carleson_and_strong_maximal` applied to one
    Schwartz function. -/
lemma k02_single (p : ℝ) (hp : 1 < p) (CQ : ℝ)
    (hQ : ∀ (T : Vector.VecOp) (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ),
      nonnegativeLpNorm volume p (Vector.sqFun (fun j ↦ T.apply (f j))) ≤
        ENNReal.ofReal CQ *
          nonnegativeLpNorm volume p (Vector.sqFun (fun j x ↦ ENNReal.ofReal ‖f j x‖)))
    (T : Vector.VecOp) (f : SchwartzMap Plane ℂ) :
    nonnegativeLpNorm volume p (T.apply f) ≤
      ENNReal.ofReal CQ * eLpNorm f (ENNReal.ofReal p) volume := by
  have h := hQ T 1 (fun _ ↦ f)
  rw [k02_sq_one, k02_sq_one (fun x ↦ ENNReal.ofReal ‖f x‖), k02_nn_eLp p (by linarith)] at h
  exact h

/-- Everything in the rectangle multiplier except the four band-corner terms
    (smooth-smooth, mixed terms, and band replacement errors) is bounded on `L^p`,
    uniformly over every finite set of positive rational parameters. -/
theorem smooth_and_band_replacement_terms (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (p : ℝ) (hp : 1 < p) : ∃ C > 0, ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℚ),
    (∀ t ∈ T, 0 < t) →
    nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T,
      ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖) ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  -- the smooth remainder of `interval_multiplier_smooth_remainder`
  have hχ : smoothCompact β (Ioo (-1/4 : ℝ) (1/4)) :=
    ⟨hβ.1, k02_beta_hcs hβ, hβ.2.2.2.2.trans (Ioo_subset_Ioo (by norm_num) (by norm_num))⟩
  have hχ1 : ∃ δ > 0, ∀ u, |u| < δ → β u = 1 :=
    ⟨5/32, by norm_num, fun u hu ↦ k02_beta_one hβ hu.le⟩
  obtain ⟨a, ⟨has, hacs, -⟩, -, ha⟩ := interval_multiplier_smooth_remainder β hχ hχ1
  have hac : Continuous a := (has 0).continuous
  obtain ⟨Ba, -, hBa⟩ := k02_bdd a hac hacs
  obtain ⟨Bβ, -, hBβ⟩ := k02_bdd β (hβ.1 0).continuous (k02_beta_hcs hβ)
  -- kernel constants
  set Da := (∫ v, ‖a v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 a v‖ with hDa
  set Db := (∫ v, ‖β v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 β v‖ with hDb
  obtain ⟨Dr, hDr0, hDr⟩ := k02_rho_props hβ
  have hDa0 : 0 ≤ Da := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hDb0 : 0 ≤ Db := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  set D := Da + Db + Dr with hD
  have hD0 : 0 ≤ D := by positivity
  have hKa : ∀ τ r, 0 < r → ∃ k, k02KD (fun η ↦ a ((η - τ) / r)) k D r := fun τ r hr ↦
    k02_KD_mk a has hacs D (by rw [hD]; linarith) τ r hr
  have hKb : ∀ τ r, 0 < r → ∃ k, k02KD (fun η ↦ β ((η - τ) / r)) k D r := fun τ r hr ↦
    k02_KD_mk β hβ.1 (k02_beta_hcs hβ) D (by rw [hD]; linarith) τ r hr
  have hKr : ∀ w, 1 ≤ w → w ≤ 4 → ∀ τ r, 0 < r →
      ∃ k, k02KD (fun η ↦ k02rho β w ((η - τ) / r)) k D r := fun w h1 h4 τ r hr ↦ by
    obtain ⟨hs, hcs, hb⟩ := hDr w h1 h4
    exact k02_KD_mk _ hs hcs D (by rw [hD]; linarith) τ r hr
  -- the vector-valued Carleson/strong maximal bound and the Littlewood–Paley bound
  obtain ⟨CQ, hCQ, hQ⟩ := Vector.vector_carleson_and_strong_maximal p hp
  obtain ⟨A, Bb, hab⟩ := k02_adm
  obtain ⟨CB, hCB, hB⟩ := parabolic_littlewood_paley_proof A Bb hab p hp
  set K := ENNReal.ofReal (256 * D * D) with hK
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨256 * D * D * (5 * CQ + 8 * (CQ * CB)) + 1, by positivity, fun f T hT ↦ ?_⟩
  -- the band pieces
  have hGex : ∀ (b b' : Bool) (m : ℤ), ∃ G : SchwartzMap Plane ℂ,
      ∀ ξ, fourier2 G ξ = bandSymbol A Bb m (k02R b b' ξ) * fourier2 f ξ :=
    fun b b' m ↦ k02_mult_schwartz f _ (k02_q_props hab m b b').1
  choose G hG using hGex
  set Tl : Finset ℤ := T.image (fun t : ℚ ↦ bandIndex (t : ℝ)) with hTl
  set n := Tl.card
  set ℓj : Fin n → ℤ := fun j ↦ (Tl.equivFin.symm j : ℤ) with hℓj
  have hinj : Function.Injective ℓj := fun i j h ↦
    Tl.equivFin.symm.injective (Subtype.ext h)
  set H0 := strongMaximal (fun y ↦ ‖f y‖) with hH0
  set H1 := strongMaximal (fun y ↦ (Vector.coordCarleson 1 f y).toReal) with hH1
  set H2 := strongMaximal (fun y ↦ (Vector.coordCarleson 0 f y).toReal) with hH2
  set S1 : Bool → Bool → Plane → ℝ≥0∞ := fun b b' ↦ Vector.sqFun (fun j ↦
    strongMaximal (fun y ↦ (Vector.coordCarleson 1 (G b b' (ℓj j)) y).toReal)) with hS1
  set S0 : Bool → Bool → Plane → ℝ≥0∞ := fun b b' ↦ Vector.sqFun (fun j ↦
    strongMaximal (fun y ↦ (Vector.coordCarleson 0 (G b b' (ℓj j)) y).toReal)) with hS0
  -- pointwise domination
  have hkey : ∀ x, (⨆ t ∈ T,
      ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖) ≤
      (K * H0 x + ∑ _b : Bool, K * H1 x + ∑ _b : Bool, K * H2 x) +
        ∑ b : Bool, ∑ b' : Bool, (K * S1 b b' x + K * S0 b b' x) := by
    intro x
    refine iSup₂_le fun t htT ↦ ?_
    have ht : (0 : ℝ) < t := by exact_mod_cast hT t htT
    set e : Plane → ℂ := fun ξ ↦ character (x 0 * ξ 0 + x 1 * ξ 1) with he
    have hrm : MeasurableSet (parabolicRectangle (t : ℝ)) := by
      have : IsClosed (parabolicRectangle (t : ℝ)) :=
        (isClosed_le (continuous_abs.comp k02_c0) continuous_const).inter
          (isClosed_le (continuous_abs.comp k02_c1) continuous_const)
      exact this.measurableSet
    have hfe : Integrable (fun ξ ↦ fourier2 f ξ * e ξ) := by
      refine (k02_k11_fourier2_int f).norm.mono' ((k02_k11_fourier2_cont f).aestronglyMeasurable.mul
        (continuous_character.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
      rw [norm_mul, norm_character, mul_one]
    have hpp : parabolicPartial (t : ℝ) f x =
        ∫ ξ, (if ξ ∈ parabolicRectangle (t : ℝ) then (1:ℂ) else 0) * fourier2 f ξ * e ξ := by
      unfold parabolicPartial
      rw [← integral_indicator hrm]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      by_cases h : ξ ∈ parabolicRectangle (t : ℝ) <;> simp [indicator, h, he]
    have hi1 : Integrable (fun ξ ↦
        (if ξ ∈ parabolicRectangle (t : ℝ) then (1:ℂ) else 0) * fourier2 f ξ * e ξ) := by
      refine (hfe.indicator hrm).congr (ae_of_all _ fun ξ ↦ ?_)
      by_cases h : ξ ∈ parabolicRectangle (t : ℝ) <;> simp [indicator, h]
    set c1 : ℂ := 1 / (2 * (Real.pi : ℂ) * Complex.I)
    have hcorner : (fun ξ ↦ cornerSymbol β (t : ℝ) ξ * fourier2 f ξ * e ξ) = fun ξ ↦
        ∑ b : Bool, ∑ b' : Bool, (((k02sg b : ℂ) * k02sg b' * c1 ^ 2) *
          bandEdge β (pow2 (bandIndex (t : ℝ))) (k02sg b * t) (ξ 0) *
          bandEdge β (pow2 (2 * bandIndex (t : ℝ))) (k02sg b' * (t : ℝ) ^ 2) (ξ 1) *
          fourier2 f ξ * e ξ) := by
      funext ξ
      unfold cornerSymbol
      simp only [Finset.sum_pair (show (1:ℝ) ≠ -1 by norm_num), Fintype.sum_bool, k02sg]
      simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul]
      push_cast
      ring
    have hi2 : Integrable (fun ξ ↦ cornerSymbol β (t : ℝ) ξ * fourier2 f ξ * e ξ) := by
      rw [hcorner]
      exact integrable_finsetSum Finset.univ fun b _ ↦ integrable_finsetSum Finset.univ
        fun b' _ ↦ k02_int_prod f _ _ _ (k02_edge_meas hβ _ _) _ (k02_edge_bd Bβ hBβ _ _)
          (k02_edge_meas hβ _ _) _ (k02_edge_bd Bβ hBβ _ _) x
    have hdiff : parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x =
        ∫ ξ, k02D β a t ξ * fourier2 f ξ * e ξ := by
      rw [hpp, cornerPartial, ← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [k02_decomp β a ha ht] with ξ hξ
      rw [← hξ]; ring
    rw [hdiff, ofReal_norm]
    refine (k02_fixed_t hβ hab a hac Ba hBa Bβ hBβ D hD0 hKa hKb hKr f G hG ht x).trans ?_
    have hmem : bandIndex (t : ℝ) ∈ Tl := Finset.mem_image_of_mem _ htT
    set j := Tl.equivFin ⟨bandIndex (t : ℝ), hmem⟩
    have hj : ℓj j = bandIndex (t : ℝ) := by simp [hℓj, j]
    refine add_le_add le_rfl (Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun b' _ ↦
      add_le_add ?_ ?_)
    · gcongr
      have := k02_le_sq (fun j ↦ strongMaximal
        (fun y ↦ (Vector.coordCarleson 1 (G b b' (ℓj j)) y).toReal)) j x
      rw [hj] at this; exact this
    · gcongr
      have := k02_le_sq (fun j ↦ strongMaximal
        (fun y ↦ (Vector.coordCarleson 0 (G b b' (ℓj j)) y).toReal)) j x
      rw [hj] at this; exact this
  -- measurability
  have mH0 : Measurable H0 := k02_strong_meas _
  have mH1 : Measurable H1 := k02_strong_meas _
  have mH2 : Measurable H2 := k02_strong_meas _
  have mS1 : ∀ b b', Measurable (S1 b b') := fun b b' ↦ k02_sq_meas _ fun j ↦ k02_strong_meas _
  have mS0 : ∀ b b', Measurable (S0 b b') := fun b b' ↦ k02_sq_meas _ fun j ↦ k02_strong_meas _
  -- L^p bounds of the pieces
  set Y := eLpNorm f (ENNReal.ofReal p) volume with hY
  have nH0 : nonnegativeLpNorm volume p H0 ≤ ENNReal.ofReal CQ * Y :=
    k02_single p hp CQ hQ Vector.VecOp.strong f
  have nH1 : nonnegativeLpNorm volume p H1 ≤ ENNReal.ofReal CQ * Y :=
    k02_single p hp CQ hQ (Vector.VecOp.strongCarleson 1) f
  have nH2 : nonnegativeLpNorm volume p H2 ≤ ENNReal.ofReal CQ * Y :=
    k02_single p hp CQ hQ (Vector.VecOp.strongCarleson 0) f
  have nS : ∀ (i : Fin 2) (b b' : Bool), nonnegativeLpNorm volume p (Vector.sqFun (fun j ↦
      strongMaximal (fun y ↦ (Vector.coordCarleson i (G b b' (ℓj j)) y).toReal))) ≤
      ENNReal.ofReal CQ * (ENNReal.ofReal CB * Y) := by
    intro i b b'
    refine (hQ (Vector.VecOp.strongCarleson i) n (fun j ↦ G b b' (ℓj j))).trans ?_
    gcongr
    exact k02_band_sq hab p hp CB hB f b b' ℓj hinj (G b b') (hG b b')
  have hp1 : 1 ≤ p := hp.le
  have hcm : ∀ (F : Plane → ℝ≥0∞), nonnegativeLpNorm volume p (fun x ↦ K * F x) =
      K * nonnegativeLpNorm volume p F := fun F ↦ k02_nn_const_mul p hp0 K hKt F
  calc nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T,
        ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖)
      ≤ nonnegativeLpNorm volume p (fun x ↦
          (K * H0 x + ∑ _b : Bool, K * H1 x + ∑ _b : Bool, K * H2 x) +
          ∑ b : Bool, ∑ b' : Bool, (K * S1 b b' x + K * S0 b b' x)) :=
        Vector.q09_norm_mono volume hp0 hkey
    _ ≤ (K * (ENNReal.ofReal CQ * Y) + ∑ _b : Bool, K * (ENNReal.ofReal CQ * Y) +
          ∑ _b : Bool, K * (ENNReal.ofReal CQ * Y)) +
        ∑ _b : Bool, ∑ _b' : Bool, (K * (ENNReal.ofReal CQ * (ENNReal.ofReal CB * Y)) +
          K * (ENNReal.ofReal CQ * (ENNReal.ofReal CB * Y))) := by
      have m1 : Measurable (fun x ↦ K * H0 x + ∑ _b : Bool, K * H1 x + ∑ _b : Bool, K * H2 x) :=
        ((mH0.const_mul K).add (Finset.measurable_sum _ fun _ _ ↦ mH1.const_mul K)).add
          (Finset.measurable_sum _ fun _ _ ↦ mH2.const_mul K)
      have m2 : ∀ b b', Measurable (fun x ↦ K * S1 b b' x + K * S0 b b' x) := fun b b' ↦
        ((mS1 b b').const_mul K).add ((mS0 b b').const_mul K)
      refine (k02_mink2 p hp1 _ _ m1.aemeasurable (Finset.measurable_sum _ fun b _ ↦
        Finset.measurable_sum _ fun b' _ ↦ m2 b b').aemeasurable).trans (add_le_add ?_ ?_)
      · refine (k02_mink2 p hp1 _ _ ((mH0.const_mul K).add (Finset.measurable_sum _
          fun _ _ ↦ mH1.const_mul K)).aemeasurable (Finset.measurable_sum _
          fun _ _ ↦ mH2.const_mul K).aemeasurable).trans (add_le_add ?_ ?_)
        · refine (k02_mink2 p hp1 _ _ (mH0.const_mul K).aemeasurable (Finset.measurable_sum _
            fun _ _ ↦ mH1.const_mul K).aemeasurable).trans (add_le_add ?_ ?_)
          · rw [hcm]; gcongr
          · refine (k02_mink p hp1 Finset.univ (fun _ x ↦ K * H1 x)
              (fun _ ↦ (mH1.const_mul K).aemeasurable)).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
            rw [hcm]; gcongr
        · refine (k02_mink p hp1 Finset.univ (fun _ x ↦ K * H2 x)
            (fun _ ↦ (mH2.const_mul K).aemeasurable)).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
          rw [hcm]; gcongr
      · refine (k02_mink p hp1 Finset.univ (fun b x ↦ ∑ b' : Bool, (K * S1 b b' x + K * S0 b b' x))
          (fun b ↦ (Finset.measurable_sum _ fun b' _ ↦ m2 b b').aemeasurable)).trans
          (Finset.sum_le_sum fun b _ ↦ ?_)
        refine (k02_mink p hp1 Finset.univ (fun b' x ↦ K * S1 b b' x + K * S0 b b' x)
          (fun b' ↦ (m2 b b').aemeasurable)).trans (Finset.sum_le_sum fun b' _ ↦ ?_)
        refine (k02_mink2 p hp1 _ _ ((mS1 b b').const_mul K).aemeasurable
          ((mS0 b b').const_mul K).aemeasurable).trans (add_le_add ?_ ?_)
        · rw [hcm]; gcongr; exact nS 1 b b'
        · rw [hcm]; gcongr; exact nS 0 b b'
    _ = ENNReal.ofReal (256 * D * D * (5 * CQ + 8 * (CQ * CB))) * Y := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 256 * D * D by positivity), ← hK,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
        ENNReal.ofReal_mul hCQ.le]
      simp only [ENNReal.ofReal_ofNat]
      ring
    _ ≤ ENNReal.ofReal (256 * D * D * (5 * CQ + 8 * (CQ * CB)) + 1) * Y := by
      gcongr; linarith

end RectangleFourierSum.Internal.Discretization
