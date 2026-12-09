module

public import RectangleFourierSum.Analysis
public import RectangleFourierSum.GeneralModel
public import RectangleFourierSum.MaximalCore
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! # Maximal functions and interpolation

Maximal functions and the restricted weak-type interpolation needed for the
`L^p` range `1 < p < ∞`; `restricted_interpolation_holds` discharges the
interpolation hypothesis of `parabolic_maximal_conditional`.

* All maximal functions are `ℝ≥0∞`-valued suprema, so infinity is never
  truncated. `L^p` norms of such functions use `nonnegativeLpNorm`.
* Constants are quantified before every input they must be uniform over.
* `restricted_interpolation_holds` proves the proposition
  `RestrictedInterpolation` that is a hypothesis of `parabolic_maximal_conditional`. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate InnerProduct FourierTransform
namespace RectangleFourierSum.Internal.Maximal
attribute [local instance] Classical.propDecidable

/-! ## Weak (1,1) for Hilbert-valued kernels with input smoothness -/

/-- The closed axis-parallel cube with center `c` and side `s`. -/
def cubeAround {d : ℕ} (c : X d) (s : ℝ) : Set (X d) :=
  {y | ∀ i, |y i - c i| ≤ s / 2}

/-- Input-variable Hörmander condition with dilation constant `Cdil`:
    for every cube `Q` (center `c`, side `s`) and `y ∈ Q`,
    `∫_{|x - c| > Cdil s} ‖K(x,y) - K(x,c)‖ dx ≤ A`. -/
def HormanderInput {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    (Cdil A : ℝ) (K : X d → X d → H) : Prop :=
  ∀ (c : X d) (s : ℝ), 0 < s → ∀ y ∈ cubeAround c s,
    ∫⁻ x in {x | Cdil * s < dist x c}, ‖K x y - K x c‖ₑ ≤ ENNReal.ofReal A

/-- `V` is represented by `K` off the support of every bounded, measurable,
    compactly supported input: for a.e. `x ∉ tsupport f` the kernel integral
    converges absolutely and equals `Vf(x)`. -/
def KernelRepresents {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
    (K : X d → X d → H) : Prop :=
  ∀ f : X d → ℂ, Measurable f → (∃ M : ℝ, ∀ y, ‖f y‖ ≤ M) → HasCompactSupport f →
    ∀ᵐ x ∂volume, x ∉ tsupport f →
      Integrable (fun y ↦ f y • K x y) ∧ (V (asL2 f) : X d → H) x = ∫ y, f y • K x y

lemma m03_dist_le {d : ℕ} {c y : X d} {s : ℝ} (hs : 0 ≤ s) (hy : y ∈ cubeAround c s) :
    dist y c ≤ d * s := by
  rw [EuclideanSpace.dist_eq]
  have h1 : ∑ i, dist (y i) (c i) ^ 2 ≤ ((d : ℝ) * s) ^ 2 := by
    calc ∑ i, dist (y i) (c i) ^ 2 ≤ ∑ _i : Fin d, s ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.dist_eq]
          have := hy i
          have h0 : |y i - c i| ≤ s := by linarith
          exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      _ = (d : ℝ) * s ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * s ^ 2 := by
          gcongr
          rcases Nat.eq_zero_or_pos d with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast h
            nlinarith
      _ = ((d : ℝ) * s) ^ 2 := by ring
  calc Real.sqrt (∑ i, dist (y i) (c i) ^ 2) ≤ Real.sqrt (((d : ℝ) * s) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = d * s := Real.sqrt_sq (by positivity)

lemma m03_isClosed_cubeAround {d : ℕ} (c : X d) (s : ℝ) : IsClosed (cubeAround c s) := by
  have : cubeAround c s = ⋂ i, {y : X d | |y i - c i| ≤ s / 2} := by
    ext y; simp [cubeAround]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma m03_cubeAround_subset_ball {d : ℕ} (c : X d) {s : ℝ} (hs : 0 ≤ s) :
    cubeAround c s ⊆ Metric.closedBall c (d * s) :=
  fun _ hy => Metric.mem_closedBall.mpr (m03_dist_le hs hy)

lemma m03_isCompact_cubeAround {d : ℕ} (c : X d) {s : ℝ} (hs : 0 ≤ s) :
    IsCompact (cubeAround c s) :=
  (isCompact_closedBall c (d * s)).of_isClosed_subset (m03_isClosed_cubeAround c s)
    (m03_cubeAround_subset_ball c hs)

lemma m03_volume_closedBall_le {d : ℕ} (c : X d) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall c R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
  have hsub : Metric.closedBall c R ⊆ (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Icc (fun i => c i - R) (fun i => c i + R)) := by
    intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · intro i
      have := (PiLp.dist_apply_le x c i).trans hx'
      rw [Real.dist_eq] at this
      have := (abs_le.mp this).1
      show c i - R ≤ x i
      linarith
    · intro i
      have := (PiLp.dist_apply_le x c i).trans hx'
      rw [Real.dist_eq] at this
      have := (abs_le.mp this).2
      show x i ≤ c i + R
      linarith
  calc volume (Metric.closedBall c R) ≤ volume ((WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Icc (fun i => c i - R) (fun i => c i + R))) := measure_mono hsub
    _ = ∏ i : Fin d, ENNReal.ofReal ((c i + R) - (c i - R)) := by
      rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    _ = ENNReal.ofReal ((2 * R) ^ d) := by
      rw [ENNReal.ofReal_pow (by positivity)]
      have : ∀ i : Fin d, (c i + R) - (c i - R) = 2 * R := fun i => by ring
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma m03_cube_subset {d : ℕ} (Q : Cube d) : Q.set ⊆ cubeAround Q.center Q.side := by
  intro x hx i
  have h := hx i
  simp only [Cell.set, mem_Ico] at h
  have hc : (Q.center : X d) i = (Q.axis i).center := rfl
  rw [hc, Cell.center]
  have hl : (Q.axis i).length = Q.side := rfl
  rw [hl] at h ⊢
  rw [abs_le]; constructor <;> linarith

lemma m03_set_eq {d : ℕ} (Q : Cube d) :
    Q.set = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico (Q.axis i).left ((Q.axis i).left + Q.side)) := by
  ext x
  simp only [Cube.set, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma m03_volume_cube {d : ℕ} (Q : Cube d) : volume Q.set = ENNReal.ofReal (Q.side ^ d) := by
  rw [m03_set_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (show 0 ≤ Q.side from (pow2_pos _).le)]

/-! ## Hilbert-valued kernels: `L²` helpers -/

lemma m03_asL2_eq {d : ℕ} {f : X d → ℂ} (hf : MemLp f 2 volume) : asL2 f = hf.toLp f := by
  simp [asL2, hf]

lemma m03_coe_asL2 {d : ℕ} {f : X d → ℂ} (hf : MemLp f 2 volume) :
    (asL2 f : X d → ℂ) =ᵐ[volume] f := by
  rw [m03_asL2_eq hf]; exact MemLp.coeFn_toLp hf

lemma m03_asL2_add {d : ℕ} {f g : X d → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    asL2 (f + g) = asL2 f + asL2 g := by
  rw [m03_asL2_eq hf, m03_asL2_eq hg, m03_asL2_eq (hf.add hg), MemLp.toLp_add]

lemma m03_asL2_sum {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → X d → ℂ)
    (h : ∀ i ∈ s, MemLp (F i) 2 volume) : asL2 (∑ i ∈ s, F i) = ∑ i ∈ s, asL2 (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [m03_asL2_eq MemLp.zero, MemLp.toLp_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs : MemLp (∑ j ∈ s, F j) 2 volume :=
      memLp_finsetSum' s (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [m03_asL2_add (h i (Finset.mem_insert_self i s)) hs,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

lemma m03_enorm_asL2 {d : ℕ} {f : X d → ℂ} (hf : MemLp f 2 volume) :
    ‖asL2 f‖ₑ = eLpNorm f 2 volume := by
  rw [Lp.enorm_def]; exact eLpNorm_congr_ae (m03_coe_asL2 hf)

lemma m03_sq_eLpNorm {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := (2 : ℝ≥0)) two_ne_zero hf
  simpa using this

lemma m03_op_enorm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (V : E →L[ℂ] F) {B : ℝ} (hB : ‖V‖ ≤ B) (u : E) :
    ‖V u‖ₑ ≤ ENNReal.ofReal B * ‖u‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_trans (norm_nonneg _) hB)]
  exact ENNReal.ofReal_le_ofReal ((V.le_opNorm u).trans (by gcongr))

lemma m03_memLp_of_bdd {d : ℕ} {f : X d → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M)
    {T : Set (X d)} (hT : IsCompact T) (hfT : ∀ y, y ∉ T → f y = 0) (p : ℝ≥0∞) :
    MemLp f p volume := by
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hg : MemLp (T.indicator (fun _ => M)) p volume :=
    memLp_indicator_const p hTm.nullMeasurableSet M (Or.inr hT.measure_lt_top.ne)
  refine hg.of_le hf.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy, Real.norm_eq_abs]; exact (hM y).trans (le_abs_self M)
  · rw [hfT y hy, indicator_of_notMem hy]; simp

lemma m03_integrable_of_bdd {d : ℕ} {f : X d → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, ‖f y‖ ≤ M) {T : Set (X d)} (hT : IsCompact T) (hfT : ∀ y, y ∉ T → f y = 0) :
    Integrable f volume :=
  memLp_one_iff_integrable.mp (m03_memLp_of_bdd hf hM hT hfT 1)

/-! ## Hilbert-valued kernels: the bad atoms -/

lemma m03_atom {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
    (K : X d → X d → H) (A : ℝ) (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : HormanderInput ((d : ℝ) + 1) A K)
    (c : X d) (s : ℝ) (hs : 0 < s) (b : X d → ℂ) (hbm : Measurable b)
    (hbb : ∃ M : ℝ, ∀ y, ‖b y‖ ≤ M)
    (hbs : ∀ y, y ∉ cubeAround c s → b y = 0) (hb0 : ∫ y, b y = 0) :
    ∫⁻ x in {x | ((d : ℝ) + 1) * s < dist x c}, ‖(V (asL2 b) : X d → H) x‖ₑ ≤
      ENNReal.ofReal A * ∫⁻ y, ‖b y‖ₑ := by
  set S := {x : X d | ((d : ℝ) + 1) * s < dist x c} with hS
  have hSm : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hsupp : Function.support b ⊆ cubeAround c s := by
    intro y hy; by_contra h; exact hy (hbs y h)
  have htsupp : tsupport b ⊆ cubeAround c s :=
    closure_minimal hsupp (m03_isClosed_cubeAround c s)
  have hcpt : HasCompactSupport b :=
    (m03_isCompact_cubeAround c hs.le).of_isClosed_subset (isClosed_tsupport b) htsupp
  have hae := hrep b hbm hbb hcpt
  have hout : ∀ x ∈ S, x ∉ tsupport b := by
    intro x hx hxt
    have h1 := m03_dist_le hs.le (htsupp hxt)
    have h2 : ((d : ℝ) + 1) * s < dist x c := hx
    nlinarith
  have hbi : Integrable b volume := by
    obtain ⟨M, hM⟩ := hbb
    exact m03_integrable_of_bdd hbm hM (m03_isCompact_cubeAround c hs.le) hbs
  have hpt : ∀ᵐ x ∂(volume.restrict S), ‖(V (asL2 b) : X d → H) x‖ₑ ≤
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
  have hmeas : Measurable (fun p : X d × X d => ‖b p.2‖ₑ * ‖K p.1 p.2 - K p.1 c‖ₑ) := by
    have h1 : StronglyMeasurable (fun p : X d × X d => K p.1 p.2) := hK
    have h2 : StronglyMeasurable (fun p : X d × X d => K p.1 c) :=
      hK.comp_measurable (measurable_fst.prodMk measurable_const)
    exact (hbm.comp measurable_snd).enorm.mul (h1.sub h2).enorm
  calc ∫⁻ x in S, ‖(V (asL2 b) : X d → H) x‖ₑ
      ≤ ∫⁻ x in S, ∫⁻ y, ‖b y‖ₑ * ‖K x y - K x c‖ₑ := lintegral_mono_ae hpt
    _ = ∫⁻ y, ∫⁻ x in S, ‖b y‖ₑ * ‖K x y - K x c‖ₑ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ y, ‖b y‖ₑ * ∫⁻ x in S, ‖K x y - K x c‖ₑ := by
        congr 1; funext y; exact lintegral_const_mul' _ _ enorm_ne_top
    _ ≤ ∫⁻ y, ‖b y‖ₑ * ENNReal.ofReal A := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ cubeAround c s
        · gcongr; exact hH c s hs y hy
        · rw [hbs y hy]; simp
    _ = ENNReal.ofReal A * ∫⁻ y, ‖b y‖ₑ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-! ## Hilbert-valued kernels: cube combinatorics -/

lemma m03_cubeAt {d : ℕ} (k : ℤ) (x : X d) : ∃ Q : Cube d, Q.grid = 0 ∧ Q.k = k ∧ x ∈ Q.set := by
  refine ⟨⟨k, fun i => ⌊x i / pow2 k⌋, 0⟩, rfl, rfl, fun i => ?_⟩
  show x i ∈ (Cell.mk k ⌊x i / pow2 k⌋ 0).set
  rw [Cell.mem_set_iff]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma m03_parent {d : ℕ} (S : Cube d) :
    ∃ S' : Cube d, S'.grid = S.grid ∧ S'.k = S.k + 1 ∧ S.set ⊆ S'.set := by
  have h := fun i => Cell.exists_parent S.k (S.index i) (S.grid i)
  choose m hm using h
  exact ⟨⟨S.k + 1, m, S.grid⟩, rfl, rfl, fun x hx i => hm i (hx i)⟩

lemma m03_finite_meets {d : ℕ} (Ks : Finset ℤ) (R : ℝ) :
    {Q : Cube d | Q.grid = 0 ∧ Q.k ∈ Ks ∧ (Q.set ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
  have hsub : {Q : Cube d | Q.grid = 0 ∧ Q.k ∈ Ks ∧ (Q.set ∩ Metric.closedBall 0 R).Nonempty} ⊆
      ⋃ k ∈ Ks, (fun ι : Fin d → ℤ => (⟨k, ι, 0⟩ : Cube d)) ''
        ((Fintype.piFinset fun _ => Finset.Icc (-((⌈R / pow2 k⌉₊ : ℤ) + 1))
          ((⌈R / pow2 k⌉₊ : ℤ) + 1) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
    rintro ⟨k, ι, r⟩ ⟨hg, hk, x, hxQ, hxB⟩
    simp only at hg hk
    subst hg
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_Icc]
    refine ⟨k, hk, ι, fun i => ?_, rfl⟩
    have hp := pow2_pos k
    have hxi := hxQ i
    change x i ∈ (Cell.mk k (ι i) 0).set at hxi
    rw [Cell.mem_set_iff] at hxi
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero] at hxi
    have hxR : |x i| ≤ R := by
      have := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at this
      exact this.trans (by simpa using hxB)
    have h1 : x i / pow2 k ≤ R / pow2 k := div_le_div_of_nonneg_right (le_of_abs_le hxR) hp.le
    have h2 : -(R / pow2 k) ≤ x i / pow2 k := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hxR) hp.le
    have h3 : R / pow2 k ≤ (⌈R / pow2 k⌉₊ : ℝ) := Nat.le_ceil _
    constructor
    · have : (-(((⌈R / pow2 k⌉₊ : ℤ) : ℝ) + 1)) < (ι i : ℝ) + 1 := by push_cast; linarith
      have : -((⌈R / pow2 k⌉₊ : ℤ) + 1) < ι i + 1 := by exact_mod_cast this
      omega
    · have : (ι i : ℝ) ≤ ((⌈R / pow2 k⌉₊ : ℤ) : ℝ) := by push_cast; linarith
      have : ι i ≤ (⌈R / pow2 k⌉₊ : ℤ) := by exact_mod_cast this
      omega
  refine Set.Finite.subset ?_ hsub
  exact Set.Finite.biUnion Ks.finite_toSet fun k _ => Set.Finite.image _ (Finset.finite_toSet _)

/-! ## Hilbert-valued kernels: averages and bad atoms -/

/-- The (Bochner) average of `φ` over a cube. -/
def m03avg {d : ℕ} (φ : X d → ℂ) (Q : Cube d) : ℂ :=
  (volume Q.set).toReal⁻¹ • ∫ y in Q.set, φ y

/-- The bad atom `(φ - avg_Q φ) 1_Q`. -/
def m03bad {d : ℕ} (φ : X d → ℂ) (Q : Cube d) : X d → ℂ :=
  Q.set.indicator fun y => φ y - m03avg φ Q

lemma m03_vol_pos {d : ℕ} (Q : Cube d) : 0 < volume Q.set := by
  rw [m03_volume_cube]; exact ENNReal.ofReal_pos.mpr (pow_pos (pow2_pos _) _)

lemma m03_vol_ne_top {d : ℕ} (Q : Cube d) : volume Q.set ≠ ∞ := by
  rw [m03_volume_cube]; exact ENNReal.ofReal_ne_top

lemma m03_avg_le {d : ℕ} (φ : X d → ℂ) (Q : Cube d) :
    ‖m03avg φ Q‖ₑ * volume Q.set ≤ ∫⁻ y in Q.set, ‖φ y‖ₑ := by
  have h0 := (m03_vol_pos Q).ne'
  have ht := m03_vol_ne_top Q
  have hpos : 0 < (volume Q.set).toReal := ENNReal.toReal_pos h0 ht
  unfold m03avg
  rw [enorm_smul]
  have : ‖(volume Q.set).toReal⁻¹‖ₑ = (volume Q.set)⁻¹ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal ht]
  rw [this, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
  exact enorm_integral_le_lintegral_enorm _

lemma m03_bad_integral {d : ℕ} {φ : X d → ℂ} (hφ : Integrable φ) (Q : Cube d) :
    ∫ y, m03bad φ Q y = 0 := by
  have h0 := (m03_vol_pos Q).ne'
  have ht := m03_vol_ne_top Q
  have hpos : 0 < (volume Q.set).toReal := ENNReal.toReal_pos h0 ht
  unfold m03bad
  rw [integral_indicator (m01_measurableSet_cube Q),
    integral_sub hφ.integrableOn (integrableOn_const ht), setIntegral_const]
  unfold m03avg
  rw [Measure.real, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, sub_self]

lemma m03_bad_lintegral {d : ℕ} (φ : X d → ℂ) (Q : Cube d) :
    ∫⁻ y, ‖m03bad φ Q y‖ₑ ≤ 2 * ∫⁻ y in Q.set, ‖φ y‖ₑ := by
  unfold m03bad
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator (m01_measurableSet_cube Q)]
  calc ∫⁻ y in Q.set, ‖φ y - m03avg φ Q‖ₑ ≤ ∫⁻ y in Q.set, (‖φ y‖ₑ + ‖m03avg φ Q‖ₑ) :=
        lintegral_mono fun y => enorm_sub_le
    _ = (∫⁻ y in Q.set, ‖φ y‖ₑ) + ∫⁻ _y in Q.set, ‖m03avg φ Q‖ₑ :=
        lintegral_add_right _ measurable_const
    _ = (∫⁻ y in Q.set, ‖φ y‖ₑ) + ‖m03avg φ Q‖ₑ * volume Q.set := by
        rw [setLIntegral_const]
    _ ≤ (∫⁻ y in Q.set, ‖φ y‖ₑ) + ∫⁻ y in Q.set, ‖φ y‖ₑ := by gcongr; exact m03_avg_le φ Q
    _ = 2 * ∫⁻ y in Q.set, ‖φ y‖ₑ := by rw [two_mul]

lemma m03_bad_measurable {d : ℕ} {φ : X d → ℂ} (hφ : Measurable φ) (Q : Cube d) :
    Measurable (m03bad φ Q) :=
  (hφ.sub measurable_const).indicator (m01_measurableSet_cube Q)

lemma m03_bad_bdd {d : ℕ} {φ : X d → ℂ} {M : ℝ} (hM : ∀ y, ‖φ y‖ ≤ M) (Q : Cube d) :
    ∀ y, ‖m03bad φ Q y‖ ≤ M + ‖m03avg φ Q‖ := by
  intro y
  unfold m03bad
  by_cases hy : y ∈ Q.set
  · rw [indicator_of_mem hy]; exact (norm_sub_le _ _).trans (by gcongr; exact hM y)
  · rw [indicator_of_notMem hy, norm_zero]
    exact add_nonneg ((norm_nonneg _).trans (hM y)) (norm_nonneg _)

lemma m03_bad_supp {d : ℕ} (φ : X d → ℂ) (Q : Cube d) :
    ∀ y, y ∉ cubeAround Q.center Q.side → m03bad φ Q y = 0 := by
  intro y hy
  unfold m03bad
  exact indicator_of_notMem (fun h => hy (m03_cube_subset Q h)) _

/-! ## Hilbert-valued kernels: the Calderón–Zygmund decomposition at one height -/

lemma m03_coeFn_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) (F : ι → Lp E 2 μ) :
    (⇑(∑ i ∈ s, F i) : α → E) =ᵐ[μ] ∑ i ∈ s, ⇑(F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E 2 μ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (F i) (∑ j ∈ s, F j), ih] with x hx hx'
    rw [hx, Pi.add_apply, hx']; rfl

lemma m03_div {x y : ℝ≥0∞} {s t : ℝ} (ht : 0 < t) (h : x * ENNReal.ofReal t ≤ ENNReal.ofReal s * y) :
    x ≤ ENNReal.ofReal (s / t) * y := by
  have h0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have h1 : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  calc x ≤ ENNReal.ofReal s * y / ENNReal.ofReal t :=
        (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl h1)).mpr h
    _ = ENNReal.ofReal (s / t) * y := by
        rw [ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

lemma m03_cheb2 {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    (F : Lp E 2 μ) (t : ℝ≥0∞) :
    t ^ 2 * μ {x | t < ‖(F : α → E) x‖ₑ} ≤ ‖F‖ₑ ^ 2 := by
  have hsub : {x | t < ‖(F : α → E) x‖ₑ} ⊆ {x | t ^ 2 ≤ ‖(F : α → E) x‖ₑ ^ 2} :=
    fun x (hx : t < _) => show t ^ 2 ≤ _ from pow_le_pow_left₀ zero_le hx.le 2
  have h2 := m03_sq_eLpNorm (Lp.aestronglyMeasurable F)
  simp only [ENNReal.rpow_two] at h2
  rw [Lp.enorm_def, h2]
  calc t ^ 2 * μ {x | t < ‖(F : α → E) x‖ₑ}
      ≤ t ^ 2 * μ {x | t ^ 2 ≤ ‖(F : α → E) x‖ₑ ^ 2} := by gcongr
    _ ≤ _ := mul_meas_ge_le_lintegral₀ (((Lp.aestronglyMeasurable F).enorm).pow_const _) _

/-- The constant of the Hilbert-valued weak (1,1) bound (depends only on `d`). -/
def m03C (d : ℕ) : ℝ := (2 * ((d : ℝ) + 1)) ^ d + 2 ^ (d + 3) + 4

lemma m03C_pos (d : ℕ) : 0 < m03C d := by unfold m03C; positivity

lemma m03_top_mass {d : ℕ} (g0 : X d → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a) (k0 k1 : ℤ)
    (htop : ∀ Q : Cube d, Q.grid = 0 → Q.k = k1 →
      (∫⁻ y in Q.set, g0 y) / volume Q.set ≤ ENNReal.ofReal a)
    (Q : Cube d) (hQ : Q ∈ m01Top volume 0 (Finset.Icc k0 k1) g0 (ENNReal.ofReal a)) :
    ∫⁻ y in Q.set, g0 y ≤ ENNReal.ofReal (2 ^ d * a) * volume Q.set := by
  have h0 := (m03_vol_pos Q).ne'
  have ht := m03_vol_ne_top Q
  obtain ⟨⟨hg, hk, _⟩, hmax⟩ := hQ
  have hk' := Finset.mem_Icc.mp hk
  have h2d : ENNReal.ofReal a ≤ ENNReal.ofReal (2 ^ d * a) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num)))
  rcases eq_or_lt_of_le hk'.2 with hk1 | hk1
  · have := htop Q hg hk1
    rw [ENNReal.div_le_iff h0 ht] at this
    exact this.trans (by gcongr)
  · obtain ⟨P, hPg, hPk, hQP⟩ := m03_parent Q
    have hPnot : ¬ (ENNReal.ofReal a < (∫⁻ y in P.set, g0 y) / volume P.set) := by
      intro hlt
      have := hmax P ⟨hPg.trans hg, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩
        ⟨_, Cube.corner_mem Q, hQP (Cube.corner_mem Q)⟩
      omega
    push Not at hPnot
    rw [ENNReal.div_le_iff (m03_vol_pos P).ne' (m03_vol_ne_top P)] at hPnot
    have hvol : volume P.set = ENNReal.ofReal (2 ^ d) * volume Q.set := by
      rw [m03_volume_cube, m03_volume_cube, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Cube.side, Cube.side, hPk, pow2, pow2, zpow_add_one₀ (by norm_num)]
      ring
    calc ∫⁻ y in Q.set, g0 y ≤ ∫⁻ y in P.set, g0 y := lintegral_mono_set hQP
      _ ≤ ENNReal.ofReal a * volume P.set := hPnot
      _ = ENNReal.ofReal (2 ^ d * a) * volume Q.set := by
        rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul ha, mul_comm a]

lemma m03_off_bound {d : ℕ} {φ : X d → ℂ} (hφm : Measurable φ) (a : ℝ) (ha : 0 ≤ a)
    (k0 k1 : ℤ) (hk : k0 ≤ k1)
    (hosc : ∀ Q : Cube d, Q.grid = 0 → Q.k = k0 → ∀ x ∈ Q.set, ∀ y ∈ Q.set,
      ‖φ x‖ₑ ≤ ‖φ y‖ₑ + ENNReal.ofReal a)
    (x : X d) (hx : x ∉ ⋃ Q ∈ m01Top volume 0 (Finset.Icc k0 k1) (fun y => ‖φ y‖ₑ)
      (ENNReal.ofReal a), Q.set) :
    ‖φ x‖ₑ ≤ ENNReal.ofReal (2 * a) := by
  have hmax : m01Max volume 0 (Finset.Icc k0 k1) (fun y => ‖φ y‖ₑ) x ≤ ENNReal.ofReal a := by
    by_contra h; push Not at h
    obtain ⟨Q, hQ, hxQ⟩ := (m01_lt_iff _ _ _ _ _ x).mp h
    apply hx
    rw [← m01_top_cover]
    exact Set.mem_biUnion hQ hxQ
  obtain ⟨Q0, hg, hk0, hxQ0⟩ := m03_cubeAt (d := d) k0 x
  have havg : (∫⁻ y in Q0.set, ‖φ y‖ₑ) / volume Q0.set ≤ ENNReal.ofReal a := by
    refine le_trans ?_ hmax
    unfold m01Max
    exact le_iSup₂_of_le (f := fun (Q : Cube d) (_ : Q.grid = 0 ∧ Q.k ∈ Finset.Icc k0 k1 ∧
      x ∈ Q.set) => (∫⁻ y in Q.set, ‖φ y‖ₑ) / volume Q.set) Q0
      ⟨hg, Finset.mem_Icc.mpr ⟨hk0.ge, hk0 ▸ hk⟩, hxQ0⟩ le_rfl
  have h0 := (m03_vol_pos Q0).ne'
  have ht := m03_vol_ne_top Q0
  rw [ENNReal.div_le_iff h0 ht] at havg
  have h1 : ‖φ x‖ₑ * volume Q0.set ≤ ∫⁻ y in Q0.set, (‖φ y‖ₑ + ENNReal.ofReal a) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono (hφm.enorm.add measurable_const) fun y hy => hosc Q0 hg hk0 x hxQ0 y hy
  rw [lintegral_add_right _ measurable_const, setLIntegral_const] at h1
  have h2 : ‖φ x‖ₑ * volume Q0.set ≤ ENNReal.ofReal (2 * a) * volume Q0.set := by
    rw [two_mul, ENNReal.ofReal_add ha ha, add_mul]
    exact h1.trans (by gcongr)
  exact (ENNReal.mul_le_mul_iff_left h0 ht).mp h2

/-- The core estimate: one height, a bounded compactly supported input whose
    oscillation on the cubes of generation `k0` is at most `a`. -/
lemma m03_core {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
    (K : X d → X d → H) (A B : ℝ) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : HormanderInput ((d : ℝ) + 1) A K)
    (φ : X d → ℂ) (hφm : Measurable φ) (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (R : ℝ)
    (hR : ∀ y, y ∉ Metric.closedBall (0 : X d) R → φ y = 0)
    (a : ℝ) (ha : 0 < a) (k0 k1 : ℤ) (hk : k0 ≤ k1)
    (hosc : ∀ Q : Cube d, Q.grid = 0 → Q.k = k0 → ∀ x ∈ Q.set, ∀ y ∈ Q.set,
      ‖φ x‖ₑ ≤ ‖φ y‖ₑ + ENNReal.ofReal a)
    (htop : ∀ Q : Cube d, Q.grid = 0 → Q.k = k1 →
      (∫⁻ y in Q.set, ‖φ y‖ₑ) / volume Q.set ≤ ENNReal.ofReal a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 φ) : X d → H) x‖ₑ} ≤
      ENNReal.ofReal (m03C d * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖φ y‖ₑ := by
  have hB0 : 0 ≤ B := (norm_nonneg V).trans hB
  set α := ENNReal.ofReal a with hα
  set I := ∫⁻ y, ‖φ y‖ₑ with hI
  set Top := m01Top volume 0 (Finset.Icc k0 k1) (fun y => ‖φ y‖ₑ) α with hTop
  have hφi : Integrable φ volume := m03_integrable_of_bdd hφm hM (isCompact_closedBall 0 R) hR
  have hφ2 : MemLp φ 2 volume := m03_memLp_of_bdd hφm hM (isCompact_closedBall 0 R) hR 2
  -- the selected cubes form a finite family
  have hfin : Top.Finite := by
    refine (m03_finite_meets (Finset.Icc k0 k1) R).subset ?_
    rintro Q ⟨⟨hg, hk, hgood⟩, -⟩
    refine ⟨hg, hk, ?_⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hz : ∫⁻ y in Q.set, ‖φ y‖ₑ = 0 := by
      rw [setLIntegral_congr_fun (m01_measurableSet_cube Q) (g := fun _ => (0 : ℝ≥0∞))
        (fun y hy => ?_)]
      · simp
      · have : y ∉ Metric.closedBall (0 : X d) R := fun hyB =>
          (Set.eq_empty_iff_forall_notMem.mp hne) y ⟨hy, hyB⟩
        simp [hR y this]
    rw [hz, ENNReal.zero_div] at hgood
    exact not_lt_of_ge zero_le hgood
  set S := hfin.toFinset with hS
  have hmemS : ∀ Q, Q ∈ S ↔ Q ∈ Top := fun Q => Set.Finite.mem_toFinset hfin
  have hdisj : (S : Set (Cube d)).PairwiseDisjoint Cube.set := by
    rw [hS, Set.Finite.coe_toFinset]; exact m01_top_disjoint _ _ _ _ _
  set bsum : X d → ℂ := ∑ Q ∈ S, m03bad φ Q with hbsum
  set g : X d → ℂ := φ - bsum with hg
  set Ω : Set (X d) := ⋃ Q ∈ S, Q.set with hΩ
  have hΩm : MeasurableSet Ω := Finset.measurableSet_biUnion S fun Q _ => m01_measurableSet_cube Q
  -- facts about the selected cubes
  have hmass : ∀ Q ∈ S, ∫⁻ y in Q.set, ‖φ y‖ₑ ≤ ENNReal.ofReal (2 ^ d * a) * volume Q.set :=
    fun Q hQ => m03_top_mass _ a ha.le k0 k1 htop Q ((hmemS Q).mp hQ)
  have hsmall : ∀ Q ∈ S, volume Q.set ≤ α⁻¹ * ∫⁻ y in Q.set, ‖φ y‖ₑ := fun Q hQ =>
    m01_cube_le volume _ Q α (by simpa [hα] using ha) ((hmemS Q).mp hQ).1.2.2
  have havg : ∀ Q ∈ S, ‖m03avg φ Q‖ₑ ≤ ENNReal.ofReal (2 ^ d * a) := by
    intro Q hQ
    exact (ENNReal.mul_le_mul_iff_left (m03_vol_pos Q).ne' (m03_vol_ne_top Q)).mp
      ((m03_avg_le φ Q).trans (hmass Q hQ))
  have hsumI : ∑ Q ∈ S, ∫⁻ y in Q.set, ‖φ y‖ₑ ≤ I := by
    rw [← lintegral_biUnion_finset hdisj (fun Q _ => m01_measurableSet_cube Q)]
    exact setLIntegral_le_lintegral _ _
  -- values of the bad sum
  have hbsum_in : ∀ Q ∈ S, ∀ x ∈ Q.set, bsum x = φ x - m03avg φ Q := by
    intro Q hQ x hx
    rw [hbsum, Finset.sum_apply, Finset.sum_eq_single Q]
    · simp [m03bad, indicator_of_mem hx]
    · intro Q' hQ' hne
      have hx' : x ∉ Q'.set := fun h =>
        Set.disjoint_left.mp (hdisj hQ' hQ hne) h hx
      simp [m03bad, indicator_of_notMem hx']
    · intro h; exact absurd hQ h
  have hbsum_out : ∀ x, x ∉ Ω → bsum x = 0 := by
    intro x hx
    rw [hbsum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    have : x ∉ Q.set := fun h => hx (Set.mem_biUnion hQ h)
    simp [m03bad, indicator_of_notMem this]
  -- the good part
  have hg_in : ∀ Q ∈ S, ∀ x ∈ Q.set, g x = m03avg φ Q := by
    intro Q hQ x hx; simp [hg, hbsum_in Q hQ x hx]
  have hg_out : ∀ x, x ∉ Ω → g x = φ x := by
    intro x hx; simp [hg, hbsum_out x hx]
  have hg_bd : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal (2 ^ (d + 1) * a) := by
    intro x
    by_cases hx : x ∈ Ω
    · obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hx
      rw [hg_in Q hQ x hxQ]
      refine (havg Q hQ).trans (ENNReal.ofReal_le_ofReal ?_)
      have : (2 : ℝ) ^ d ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ d)
      nlinarith
    · rw [hg_out x hx]
      refine (m03_off_bound hφm a ha.le k0 k1 hk hosc x ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · intro h
        obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp h
        exact hx (Set.mem_biUnion ((hmemS Q).mpr hQ) hxQ)
      · have : (2 : ℝ) ≤ 2 ^ (d + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
  have hbad2 : ∀ Q ∈ S, MemLp (m03bad φ Q) 2 volume := fun Q _ =>
    m03_memLp_of_bdd (m03_bad_measurable hφm Q) (m03_bad_bdd hM Q)
      (m03_isCompact_cubeAround _ (pow2_pos _).le) (m03_bad_supp φ Q) 2
  have hbsum2 : MemLp bsum 2 volume := by
    rw [hbsum]; exact memLp_finsetSum' S hbad2
  have hg2 : MemLp g 2 volume := hφ2.sub hbsum2
  have hgm : Measurable g := by
    rw [hg, hbsum]
    have hm : Measurable fun x => ∑ Q ∈ S, m03bad φ Q x :=
      Finset.measurable_sum S fun Q _ => m03_bad_measurable hφm Q
    have e : (∑ Q ∈ S, m03bad φ Q) = fun x => ∑ Q ∈ S, m03bad φ Q x := by
      funext x; simp [Finset.sum_apply]
    rw [e]; exact hφm.sub hm
  have hgI : ∫⁻ x, ‖g x‖ₑ ≤ I := by
    rw [hI, ← lintegral_add_compl _ hΩm, ← lintegral_add_compl (fun y => ‖φ y‖ₑ) hΩm]
    gcongr ?_ + ?_
    · rw [lintegral_biUnion_finset hdisj (fun Q _ => m01_measurableSet_cube Q),
        lintegral_biUnion_finset hdisj (fun Q _ => m01_measurableSet_cube Q)]
      refine Finset.sum_le_sum fun Q hQ => ?_
      rw [setLIntegral_congr_fun (m01_measurableSet_cube Q) (g := fun _ => ‖m03avg φ Q‖ₑ)
        (fun x hx => by rw [hg_in Q hQ x hx]), setLIntegral_const]
      exact m03_avg_le φ Q
    · exact le_of_eq (setLIntegral_congr_fun hΩm.compl (fun x hx => by rw [hg_out x hx]))
  -- splitting the output
  set Ωs : Set (X d) := ⋃ Q ∈ S, Metric.closedBall Q.center (((d : ℝ) + 1) * Q.side) with hΩs
  have hΩsm : MeasurableSet Ωs :=
    Finset.measurableSet_biUnion S fun Q _ => Metric.isClosed_closedBall.measurableSet
  set Gs := {x | α / 2 < ‖(V (asL2 g) : X d → H) x‖ₑ} with hGs_def
  set Bs := {x | α / 2 < ‖(V (asL2 bsum) : X d → H) x‖ₑ} with hBs_def
  have hsplit : asL2 φ = asL2 g + asL2 bsum := by
    rw [← m03_asL2_add hg2 hbsum2]; congr 1; simp [hg]
  have hincl : {x | α < ‖(V (asL2 φ) : X d → H) x‖ₑ} ≤ᵐ[volume]
      (Ωs ∪ Gs ∪ (Bs ∩ Ωsᶜ) : Set (X d)) := by
    filter_upwards [Lp.coeFn_add (V (asL2 g)) (V (asL2 bsum))] with x hx
    intro hxa
    change α < ‖(V (asL2 φ) : X d → H) x‖ₑ at hxa
    show x ∈ Ωs ∪ Gs ∪ (Bs ∩ Ωsᶜ)
    rw [hsplit, map_add, hx, Pi.add_apply] at hxa
    by_cases h1 : x ∈ Ωs
    · exact Or.inl (Or.inl h1)
    by_cases h2 : x ∈ Gs
    · exact Or.inl (Or.inr h2)
    by_cases h3 : x ∈ Bs
    · exact Or.inr ⟨h3, h1⟩
    exfalso
    have hg' : ‖(V (asL2 g) : X d → H) x‖ₑ ≤ α / 2 := not_lt.mp h2
    have hb' : ‖(V (asL2 bsum) : X d → H) x‖ₑ ≤ α / 2 := not_lt.mp h3
    have := (enorm_add_le _ _).trans (add_le_add hg' hb')
    rw [ENNReal.add_halves] at this
    exact absurd hxa (not_lt.mpr this)
  -- the dilated cubes
  have hΩs_vol : volume Ωs ≤ ENNReal.ofReal ((2 * ((d : ℝ) + 1)) ^ d / a) * I := by
    calc volume Ωs ≤ ∑ Q ∈ S, volume (Metric.closedBall Q.center (((d : ℝ) + 1) * Q.side)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ Q ∈ S, ENNReal.ofReal ((2 * ((d : ℝ) + 1)) ^ d) * volume Q.set := by
          refine Finset.sum_le_sum fun Q _ => ?_
          have hs : 0 ≤ Q.side := (pow2_pos _).le
          refine (m03_volume_closedBall_le _ (by positivity)).trans (le_of_eq ?_)
          rw [m03_volume_cube, ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [← mul_pow]; ring
      _ = ENNReal.ofReal ((2 * ((d : ℝ) + 1)) ^ d) * ∑ Q ∈ S, volume Q.set := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 * ((d : ℝ) + 1)) ^ d) * (α⁻¹ * I) := by
          gcongr
          calc ∑ Q ∈ S, volume Q.set ≤ ∑ Q ∈ S, α⁻¹ * ∫⁻ y in Q.set, ‖φ y‖ₑ :=
                Finset.sum_le_sum hsmall
            _ = α⁻¹ * ∑ Q ∈ S, ∫⁻ y in Q.set, ‖φ y‖ₑ := by rw [Finset.mul_sum]
            _ ≤ α⁻¹ * I := by gcongr
      _ = _ := by
          rw [hα, ← ENNReal.ofReal_inv_of_pos ha, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  -- the good part
  have hGs : volume Gs ≤ ENNReal.ofReal (2 ^ (d + 3) * B ^ 2 / a) * I := by
    have hc := m03_cheb2 (V (asL2 g)) (α / 2)
    have h1 : ‖V (asL2 g)‖ₑ ≤ ENNReal.ofReal B * eLpNorm g 2 volume := by
      rw [← m03_enorm_asL2 hg2]; exact m03_op_enorm V hB _
    have h2 : eLpNorm g 2 volume ^ 2 ≤ ENNReal.ofReal (2 ^ (d + 1) * a) * I := by
      have := m03_sq_eLpNorm (μ := volume) hgm.aestronglyMeasurable
      simp only [ENNReal.rpow_two] at this
      rw [this]
      calc ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (d + 1) * a) * ‖g x‖ₑ :=
            lintegral_mono fun x => by rw [pow_two]; gcongr; exact hg_bd x
        _ = ENNReal.ofReal (2 ^ (d + 1) * a) * ∫⁻ x, ‖g x‖ₑ := lintegral_const_mul _ hgm.enorm
        _ ≤ _ := by gcongr
    have h3 : volume Gs * ENNReal.ofReal (a ^ 2 / 4) ≤
        ENNReal.ofReal (B ^ 2 * 2 ^ (d + 1) * a) * I := by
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
        _ ≤ ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (2 ^ (d + 1) * a) * I) := by gcongr
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    have e2 : 2 ^ (d + 3) * B ^ 2 / a = B ^ 2 * 2 ^ (d + 1) * a / (a ^ 2 / 4) := by
      field_simp; ring
    rw [e2]; exact m03_div (by positivity) h3
  -- the bad part
  have hbsplit : (V (asL2 bsum) : X d → H) =ᵐ[volume]
      ∑ Q ∈ S, (V (asL2 (m03bad φ Q)) : X d → H) := by
    rw [hbsum, m03_asL2_sum S _ hbad2, map_sum]
    exact m03_coeFn_sum S _
  have hBs : volume (Bs ∩ Ωsᶜ) ≤ ENNReal.ofReal (4 * A / a) * I := by
    have hint : ∫⁻ x in Ωsᶜ, ‖(V (asL2 bsum) : X d → H) x‖ₑ ≤ ENNReal.ofReal (2 * A) * I := by
      calc ∫⁻ x in Ωsᶜ, ‖(V (asL2 bsum) : X d → H) x‖ₑ
          ≤ ∫⁻ x in Ωsᶜ, ∑ Q ∈ S, ‖(V (asL2 (m03bad φ Q)) : X d → H) x‖ₑ := by
            refine lintegral_mono_ae (ae_restrict_of_ae ?_)
            filter_upwards [hbsplit] with x hx
            rw [hx, Finset.sum_apply]; exact enorm_sum_le _ _
        _ = ∑ Q ∈ S, ∫⁻ x in Ωsᶜ, ‖(V (asL2 (m03bad φ Q)) : X d → H) x‖ₑ :=
            lintegral_finsetSum' S fun Q _ => (Lp.aestronglyMeasurable _).enorm.restrict
        _ ≤ ∑ Q ∈ S, ∫⁻ x in {x | ((d : ℝ) + 1) * Q.side < dist x Q.center},
              ‖(V (asL2 (m03bad φ Q)) : X d → H) x‖ₑ := by
            refine Finset.sum_le_sum fun Q hQ => lintegral_mono_set ?_
            intro x hx
            show ((d : ℝ) + 1) * Q.side < dist x Q.center
            by_contra hle; push Not at hle
            exact hx (Set.mem_biUnion hQ (Metric.mem_closedBall.mpr hle))
        _ ≤ ∑ Q ∈ S, ENNReal.ofReal A * (2 * ∫⁻ y in Q.set, ‖φ y‖ₑ) := by
            refine Finset.sum_le_sum fun Q _ => ?_
            refine (m03_atom V K A hK hrep hH Q.center Q.side (pow2_pos _) (m03bad φ Q)
              (m03_bad_measurable hφm Q) ⟨_, m03_bad_bdd hM Q⟩ (m03_bad_supp φ Q)
              (m03_bad_integral hφi Q)).trans ?_
            gcongr; exact m03_bad_lintegral φ Q
        _ = ENNReal.ofReal (2 * A) * ∑ Q ∈ S, ∫⁻ y in Q.set, ‖φ y‖ₑ := by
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
              {x | α / 2 ≤ ‖(V (asL2 bsum) : X d → H) x‖ₑ} := by
            refine mul_le_mul' le_rfl ?_
            exact (Measure.le_restrict_apply _ _).trans (measure_mono fun x (hx : α / 2 < _) => le_of_lt hx)
        _ ≤ _ := hmk.trans hint
    have e2 : 4 * A / a = 2 * A / (a / 2) := by field_simp; ring
    rw [e2]; exact m03_div (by positivity) h3
  have hP : 0 ≤ (2 * ((d : ℝ) + 1)) ^ d := by positivity
  have hQ2 : 0 ≤ (2 : ℝ) ^ (d + 3) := by positivity
  calc volume {x | α < ‖(V (asL2 φ) : X d → H) x‖ₑ}
      ≤ volume (Ωs ∪ Gs ∪ (Bs ∩ Ωsᶜ)) := measure_mono_ae hincl
    _ ≤ volume Ωs + volume Gs + volume (Bs ∩ Ωsᶜ) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((2 * ((d : ℝ) + 1)) ^ d / a) * I +
          ENNReal.ofReal (2 ^ (d + 3) * B ^ 2 / a) * I + ENNReal.ofReal (4 * A / a) * I := by
        gcongr
    _ = ENNReal.ofReal ((2 * ((d : ℝ) + 1)) ^ d / a + 2 ^ (d + 3) * B ^ 2 / a + 4 * A / a) * I := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), add_mul, add_mul]
    _ ≤ ENNReal.ofReal (m03C d * (1 + A + B ^ 2) / a) * I := by
        gcongr ENNReal.ofReal ?_ * _
        rw [← add_div, ← add_div]
        apply div_le_div_of_nonneg_right _ ha.le
        unfold m03C
        have hAB : 0 ≤ A + B ^ 2 := add_nonneg hA (sq_nonneg B)
        nlinarith [mul_nonneg hP hAB, mul_nonneg hQ2 (add_nonneg zero_le_one hA),
          mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sq_nonneg B)]

/-! ## Hilbert-valued kernels: passing to limits -/

/-- A weak-type bound passes to `L²`-limits whose `L¹`-distance also tends to zero. -/
lemma m03_limit {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
    (f : X d → ℂ) (hf : MemLp f 2 volume) (fn : ℕ → X d → ℂ) (hfn : ∀ n, MemLp (fn n) 2 volume)
    (h2 : Tendsto (fun n => eLpNorm (fn n - f) 2 volume) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y, ‖fn n y - f y‖ₑ) atTop (𝓝 0))
    (c t : ℝ≥0∞) (hc : c ≠ ∞)
    (hn : ∀ n, volume {x | t < ‖(V (asL2 (fn n)) : X d → H) x‖ₑ} ≤ c * ∫⁻ y, ‖fn n y‖ₑ) :
    volume {x | t < ‖(V (asL2 f) : X d → H) x‖ₑ} ≤ c * ∫⁻ y, ‖f y‖ₑ := by
  -- `L²` convergence of the outputs
  have hconv : Tendsto (fun n => eLpNorm (⇑(V (asL2 (fn n))) - ⇑(V (asL2 f))) 2 volume)
      atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (⇑(V (asL2 (fn n))) - ⇑(V (asL2 f))) 2 volume ≤
        ENNReal.ofReal ‖V‖ * eLpNorm (fn n - f) 2 volume := by
      intro n
      rw [← Lp.edist_def, edist_eq_enorm_sub, ← map_sub, ← m03_enorm_asL2 ((hfn n).sub hf),
        m03_asL2_eq ((hfn n).sub hf), m03_asL2_eq (hfn n), m03_asL2_eq hf, MemLp.toLp_sub]
      exact m03_op_enorm V le_rfl _
    have hlim : Tendsto (fun n => ENNReal.ofReal ‖V‖ * eLpNorm (fn n - f) 2 volume) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le) hle
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hconv).exists_seq_tendsto_ae
  set T : ℕ → Set (X d) := fun m =>
    ⋂ i, ⋂ (_ : m ≤ i), {x | t < ‖(V (asL2 (fn (ns i))) : X d → H) x‖ₑ} with hT
  have hTmono : Monotone T := by
    intro m m' hmm' x hx
    simp only [hT, Set.mem_iInter] at hx ⊢
    exact fun i hi => hx i (hmm'.trans hi)
  have hincl : {x | t < ‖(V (asL2 f) : X d → H) x‖ₑ} ≤ᵐ[volume] ⋃ m, T m := by
    filter_upwards [hae] with x hx
    intro hxt
    change t < ‖(V (asL2 f) : X d → H) x‖ₑ at hxt
    have hev := (tendsto_order.1 hx.enorm).1 t hxt
    obtain ⟨m, hm⟩ := eventually_atTop.mp hev
    show x ∈ ⋃ m, T m
    exact Set.mem_iUnion.mpr ⟨m, by simp only [hT, Set.mem_iInter]; exact fun i hi => hm i hi⟩
  have hfa : AEMeasurable (fun y => ‖f y‖ₑ) volume := hf.aestronglyMeasurable.enorm
  have hbd : ∀ n, c * ∫⁻ y, ‖fn n y‖ₑ ≤ c * ((∫⁻ y, ‖f y‖ₑ) + ∫⁻ y, ‖fn n y - f y‖ₑ) := by
    intro n
    gcongr
    rw [← lintegral_add_left' hfa]
    refine lintegral_mono fun y => ?_
    calc ‖fn n y‖ₑ = ‖f y + (fn n y - f y)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖f y‖ₑ + ‖fn n y - f y‖ₑ := enorm_add_le _ _
  calc volume {x | t < ‖(V (asL2 f) : X d → H) x‖ₑ} ≤ volume (⋃ m, T m) := measure_mono_ae hincl
    _ = ⨆ m, volume (T m) := hTmono.measure_iUnion
    _ ≤ c * ∫⁻ y, ‖f y‖ₑ := by
      refine iSup_le fun m => ?_
      have hlim : Tendsto (fun i => c * ((∫⁻ y, ‖f y‖ₑ) + ∫⁻ y, ‖fn (ns i) y - f y‖ₑ)) atTop
          (𝓝 (c * ((∫⁻ y, ‖f y‖ₑ) + 0))) :=
        ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (h1.comp hns.tendsto_atTop))
          (Or.inr hc)
      rw [add_zero] at hlim
      refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨m, fun i hi => ?_⟩)
      calc volume (T m) ≤ volume {x | t < ‖(V (asL2 (fn (ns i))) : X d → H) x‖ₑ} := by
            refine measure_mono fun x hx => ?_
            simp only [hT, Set.mem_iInter] at hx
            exact hx i hi
        _ ≤ _ := (hn (ns i)).trans (hbd (ns i))

/-- The Hilbert-valued weak (1,1) bound for continuous compactly supported inputs. -/
lemma m03_cont {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
    (K : X d → X d → H) (A B : ℝ) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : HormanderInput ((d : ℝ) + 1) A K)
    (φ : X d → ℂ) (hφc : Continuous φ) (hφs : HasCompactSupport φ) (a : ℝ) (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 φ) : X d → H) x‖ₑ} ≤
      ENNReal.ofReal (m03C d * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖φ y‖ₑ := by
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hφs
  obtain ⟨R, hRs⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : X d)
  have hR : ∀ y, y ∉ Metric.closedBall (0 : X d) R → φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hRs h))
  have hφi : Integrable φ volume := hφc.integrable_of_hasCompactSupport hφs
  have hIfin : ∫⁻ y, ‖φ y‖ₑ ≠ ∞ := hφi.2.ne
  obtain ⟨δ, hδ, hδφ⟩ :=
    Metric.uniformContinuous_iff.mp (hφs.uniformContinuous_of_continuous hφc) a ha
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * d + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set k0 : ℤ := -(n : ℤ) with hk0def
  have hk0 : pow2 k0 = (1 / 2 : ℝ) ^ n := by
    rw [hk0def, pow2, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hosc : ∀ Q : Cube d, Q.grid = 0 → Q.k = k0 → ∀ x ∈ Q.set, ∀ y ∈ Q.set,
      ‖φ x‖ₑ ≤ ‖φ y‖ₑ + ENNReal.ofReal a := by
    intro Q _ hQk x hx y hy
    have hs : 0 ≤ Q.side := (pow2_pos _).le
    have hd1 := m03_dist_le hs (m03_cube_subset Q hx)
    have hd2 := m03_dist_le hs (m03_cube_subset Q hy)
    have hxy : dist x y < δ := by
      have hside : Q.side = (1 / 2 : ℝ) ^ n := by rw [Cube.side, hQk, hk0]
      have : dist x y ≤ 2 * d * Q.side := by linarith [dist_triangle_right x y Q.center]
      calc dist x y ≤ 2 * d * Q.side := this
        _ ≤ (2 * d + 1) * Q.side := by nlinarith
        _ < (2 * d + 1) * (δ / (2 * d + 1)) := by
            rw [hside]; exact mul_lt_mul_of_pos_left hn (by positivity)
        _ = δ := by field_simp
    have h1 := hδφ hxy
    calc ‖φ x‖ₑ = ‖φ y + (φ x - φ y)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖φ y‖ₑ + ‖φ x - φ y‖ₑ := enorm_add_le _ _
      _ ≤ ‖φ y‖ₑ + ENNReal.ofReal a := by
        gcongr
        rw [← ofReal_norm, ← dist_eq_norm]; exact ENNReal.ofReal_le_ofReal h1.le
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    by_cases hIa : ∫⁻ y, ‖φ y‖ₑ ≤ ENNReal.ofReal a
    · refine m03_core V K A B hB hA hK hrep hH φ hφc.measurable M hM R hR a ha k0 k0 le_rfl
        hosc ?_
      intro Q _ _
      rw [m03_volume_cube]; simp only [pow_zero, ENNReal.ofReal_one, div_one]
      exact (setLIntegral_le_lintegral _ _).trans hIa
    · push Not at hIa
      obtain ⟨Q, -, -, -⟩ := m03_cubeAt (d := 0) 0 0
      have huniv : ∀ S : Set (X 0), volume S ≤ 1 := by
        intro S
        calc volume S ≤ volume Q.set := measure_mono (fun x _ i => Fin.elim0 i)
          _ = 1 := by rw [m03_volume_cube]; simp
      have hC : m03C 0 = 13 := by unfold m03C; norm_num
      refine (huniv _).trans ?_
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / a) * ENNReal.ofReal a := by
            rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ ha.ne',
              ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (m03C 0 * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖φ y‖ₑ := by
          gcongr
          rw [hC]; nlinarith [sq_nonneg B]
  · set I := ∫⁻ y, ‖φ y‖ₑ with hI
    set N : ℕ := ⌈I.toReal / a⌉₊ + 1 with hN
    set k1 : ℤ := max k0 (N : ℤ) with hk1
    refine m03_core V K A B hB hA hK hrep hH φ hφc.measurable M hM R hR a ha k0 k1
      (le_max_left _ _) hosc ?_
    intro Q _ hQk
    rw [ENNReal.div_le_iff (m03_vol_pos Q).ne' (m03_vol_ne_top Q)]
    have hside : (N : ℝ) ≤ Q.side := by
      have h1 : pow2 (N : ℤ) ≤ pow2 k1 := zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
      have h2 : (N : ℝ) ≤ pow2 (N : ℤ) := by
        rw [pow2, zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self).le
      rw [Cube.side, hQk]; exact h2.trans h1
    have hN1 : (1 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈I.toReal / a⌉₊]
    have hvol : ENNReal.ofReal Q.side ≤ volume Q.set := by
      rw [m03_volume_cube]
      exact ENNReal.ofReal_le_ofReal (le_self_pow₀ (hN1.trans hside) hdpos.ne')
    have hIN : I.toReal ≤ a * Q.side := by
      have : I.toReal / a ≤ N := by
        rw [hN]; push_cast; linarith [Nat.le_ceil (I.toReal / a)]
      rw [div_le_iff₀ ha] at this
      nlinarith
    calc ∫⁻ y in Q.set, ‖φ y‖ₑ ≤ I := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIfin).symm
      _ ≤ ENNReal.ofReal (a * Q.side) := ENNReal.ofReal_le_ofReal hIN
      _ = ENNReal.ofReal a * ENNReal.ofReal Q.side := ENNReal.ofReal_mul ha.le
      _ ≤ ENNReal.ofReal a * volume Q.set := by gcongr

/-- The Hilbert-valued weak (1,1) bound for `L²` inputs supported in a ball. -/
lemma m03_ball {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
    (K : X d → X d → H) (A B : ℝ) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : HormanderInput ((d : ℝ) + 1) A K)
    (f : X d → ℂ) (hf2 : MemLp f 2 volume) (R : ℝ)
    (hR : ∀ y, y ∉ Metric.closedBall (0 : X d) R → f y = 0) (a : ℝ) (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 f) : X d → H) x‖ₑ} ≤
      ENNReal.ofReal (m03C d * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖f y‖ₑ := by
  set χ : X d → ℝ := fun x => max 0 (min 1 (R + 1 - ‖x‖)) with hχ
  have hχc : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ1 : ∀ x : X d, ‖x‖ ≤ R → χ x = 1 := by
    intro x hx
    simp only [hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ0 : ∀ x : X d, R + 1 ≤ ‖x‖ → χ x = 0 := by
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
  have hψ : ∀ n : ℕ, ∃ ψ : X d → ℂ, HasCompactSupport ψ ∧
      eLpNorm (f - ψ) 2 volume ≤ (n : ℝ≥0∞)⁻¹ ∧ Continuous ψ ∧ MemLp ψ 2 volume :=
    fun n => hf2.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  choose ψ hψs hψe hψc hψ2 using hψ
  set φ : ℕ → X d → ℂ := fun n x => (χ x : ℂ) * ψ n x with hφ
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
  set Kb := volume (Metric.closedBall (0 : X d) (R + 1)) ^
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
            (volume.restrict (Metric.closedBall (0 : X d) (R + 1)) univ) ^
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
    (fun n => m03_cont V K A B hB hA hK hrep hH (φ n) (hφc n) (hφs n) a ha)

lemma m03_tail {d : ℕ} (h : X d → ℂ) (hm : AEStronglyMeasurable h volume) (q : ℝ) (hq : 0 < q)
    (hfin : ∫⁻ x, ‖h x‖ₑ ^ q ≠ ∞) :
    Tendsto (fun n : ℕ => ∫⁻ x, ‖((Metric.closedBall (0 : X d) n).indicator h - h) x‖ₑ ^ q)
      atTop (𝓝 0) := by
  have hlim := tendsto_lintegral_of_dominated_convergence' (μ := volume)
    (F := fun n : ℕ => fun x => ‖((Metric.closedBall (0 : X d) n).indicator h - h) x‖ₑ ^ q)
    (f := fun _ => 0) (fun x => ‖h x‖ₑ ^ q)
    (fun n => ((hm.indicator Metric.isClosed_closedBall.measurableSet).sub hm).enorm.pow_const q)
    (fun n => Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      by_cases hx : x ∈ Metric.closedBall (0 : X d) n
      · rw [indicator_of_mem hx, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hq]
        exact zero_le
      · rw [indicator_of_notMem hx, zero_sub, enorm_neg])
    hfin
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine (eventually_ge_atTop N).mono fun n hn => ?_
      have hx : x ∈ Metric.closedBall (0 : X d) n := by
        rw [mem_closedBall_zero_iff]; exact hN.trans (by exact_mod_cast hn)
      simp only [Pi.sub_apply]
      rw [indicator_of_mem hx, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hq])
  simpa using hlim

/-- The Hilbert-valued weak (1,1) bound with explicit constants (`Cdil = d + 1`, `C = m03C d`), in `ℝ≥0∞` form. -/
lemma m03_weak {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
    (K : X d → X d → H) (A B : ℝ) (hB : ‖V‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents V K) (hH : HormanderInput ((d : ℝ) + 1) A K)
    (f : X d → ℂ) (hf2 : MemLp f 2 volume) (hf1 : Integrable f) (a : ℝ) (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < ‖(V (asL2 f) : X d → H) x‖ₑ} ≤
      ENNReal.ofReal (m03C d * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖f y‖ₑ := by
  set fn : ℕ → X d → ℂ := fun n => (Metric.closedBall (0 : X d) n).indicator f with hfn
  have hfn2 : ∀ n, MemLp (fn n) 2 volume := fun n =>
    hf2.indicator (Metric.isClosed_closedBall (x := (0 : X d)) (ε := (n : ℝ))).measurableSet.nullMeasurableSet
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
    (fun n => m03_ball V K A B hB hA hK hrep hH (fn n) (hfn2 n) n
      (fun y hy => indicator_of_notMem hy f) a ha)

/-! ## Restricted weak estimates on simple sums -/

/-- The weak `L^{q,∞}` quasi-norm `sup_{t > 0} t μ{F > t}^{1/q}`. -/
def weakLpNorm {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (q : ℝ) (F : Y → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {y | (t : ℝ≥0∞) < F y} ^ (1 / q)

/-- Bounded measurable functions whose support has finite measure (the input
    class; it contains all simple functions with finite-measure support). -/
def BoundedFiniteSupport {d : ℕ} (f : X d → ℂ) : Prop :=
  Measurable f ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧ volume (Function.support f) < ∞

/-- `T` (the modulus of the output) is positively homogeneous and subadditive
    on the input class, with a.e.-measurable outputs. -/
def SublinearOn {d : ℕ} (T : (X d → ℂ) → X d → ℝ≥0∞) : Prop :=
  (∀ f, BoundedFiniteSupport f → AEMeasurable (T f) volume) ∧
  (∀ (c : ℝ≥0) f, BoundedFiniteSupport f →
    ∀ᵐ x ∂volume, T (fun y ↦ (c : ℂ) * f y) x = c * T f x) ∧
  (∀ f g, BoundedFiniteSupport f → BoundedFiniteSupport g →
    ∀ᵐ x ∂volume, T (f + g) x ≤ T f x + T g x)

/-- Restricted weak type `(q,q)` with constant `A`, for COMPLEX `|h| ≤ 1_E`. -/
def RestrictedWeak {d : ℕ} (T : (X d → ℂ) → X d → ℝ≥0∞) (q A : ℝ) : Prop :=
  ∀ (E : Set (X d)) (h : X d → ℂ), MeasurableSet E → volume E < ∞ →
    Measurable h → dominated h E →
    weakLpNorm volume q (T h) ≤ ENNReal.ofReal A * volume E ^ (1 / q)

/-- The averaged (normable) form of the weak norm,
    `∫_G u ≤ C |G|^{1-1/q}` for every measurable `G` of finite measure. -/
def j01_P {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (q : ℝ) (u : Y → ℝ≥0∞)
    (C : ℝ≥0∞) : Prop :=
  ∀ G : Set Y, MeasurableSet G → μ G < ∞ → ∫⁻ y in G, u y ∂μ ≤ C * μ G ^ (1 - 1 / q)

/-- From the averaged form back to the weak norm (sigma-finite measures). -/
lemma j01_weak_le_of_P {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    {q : ℝ} (hq : 1 < q) {u : Y → ℝ≥0∞} (hu : AEMeasurable u μ) {C : ℝ≥0∞}
    (h : j01_P μ q u C) : weakLpNorm μ q u ≤ C := by
  have hq0 : 0 < q := by linarith
  have hexp : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq0]; exact hq
  unfold weakLpNorm
  refine iSup_le fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have htE0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht0
  have htEt : (t : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hv : Measurable (hu.mk u) := hu.measurable_mk
  have huv : u =ᵐ[μ] hu.mk u := hu.ae_eq_mk
  have hset : μ {y | (t : ℝ≥0∞) < u y} = μ {y | (t : ℝ≥0∞) < hu.mk u y} := by
    apply measure_congr
    filter_upwards [huv] with y hy
    rw [hy]
  have hPv : ∀ G, MeasurableSet G → μ G < ∞ →
      ∫⁻ y in G, hu.mk u y ∂μ ≤ C * μ G ^ (1 - 1 / q) := by
    intro G hG hGf
    rw [← lintegral_congr_ae (ae_restrict_of_ae huv)]
    exact h G hG hGf
  set S := {y | (t : ℝ≥0∞) < hu.mk u y} with hS_def
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hv
  have key : ∀ n, μ (S ∩ spanningSets μ n) ≤ (C / t) ^ q := by
    intro n
    set m := μ (S ∩ spanningSets μ n) with hm_def
    have hmf : m < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
    have hlow : (t : ℝ≥0∞) * m ≤ C * m ^ (1 - 1 / q) := by
      have h1 := hPv _ (hSm.inter (measurableSet_spanningSets μ n)) hmf
      refine le_trans ?_ h1
      rw [← setLIntegral_const]
      exact setLIntegral_mono hv (fun y hy => le_of_lt hy.1)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; exact zero_le
    have hmt : m ≠ ∞ := hmf.ne
    have hpow_ne0 : m ^ (1 - 1 / q) ≠ 0 := by
      intro h0
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact hm0 h0.1
      · exact hmt h0.1
    have hpow_net : m ^ (1 - 1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp.le hmt
    have h2 : (t : ℝ≥0∞) * m ^ (1 / q) ≤ C := by
      rw [← ENNReal.mul_le_mul_iff_left hpow_ne0 hpow_net, mul_assoc,
        ← ENNReal.rpow_add _ _ hm0 hmt, show 1 / q + (1 - 1 / q) = 1 by ring, ENNReal.rpow_one]
      exact hlow
    have h3 : m ^ (1 / q) ≤ C / t := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl htE0) (Or.inl htEt), mul_comm]; exact h2
    calc m = (m ^ (1 / q)) ^ q := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ (C / t) ^ q := ENNReal.rpow_le_rpow h3 hq0.le
  have hU : μ S ≤ (C / t) ^ q := by
    have hmono : Monotone (fun n => S ∩ spanningSets μ n) :=
      fun a b hab => inter_subset_inter_right _ (monotone_spanningSets μ hab)
    have hSU : S = ⋃ n, S ∩ spanningSets μ n := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [hSU, hmono.measure_iUnion]
    exact iSup_le key
  rw [hset]
  calc (t : ℝ≥0∞) * μ S ^ (1 / q) ≤ t * ((C / t) ^ q) ^ (1 / q) := by gcongr
    _ = t * (C / t) := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ = C := ENNReal.mul_div_cancel htE0 htEt

lemma j01_meas_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (q : ℝ) (u : Y → ℝ≥0∞)
    (t : ℝ≥0) : (t : ℝ≥0∞) * μ {y | (t : ℝ≥0∞) < u y} ^ (1 / q) ≤ weakLpNorm μ q u :=
  le_iSup (fun t : ℝ≥0 => (t : ℝ≥0∞) * μ {y | (t : ℝ≥0∞) < u y} ^ (1 / q)) t

lemma j01_dist_bound {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {q : ℝ} (hq : 0 < q)
    (u : Y → ℝ≥0∞) (t : ℝ≥0) (ht : t ≠ 0) :
    μ {y | (t : ℝ≥0∞) < u y} ≤ (weakLpNorm μ q u / t) ^ q := by
  have htE0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
  have htEt : (t : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have h3 : μ {y | (t : ℝ≥0∞) < u y} ^ (1 / q) ≤ weakLpNorm μ q u / t := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl htE0) (Or.inl htEt), mul_comm]
    exact j01_meas_le μ q u t
  calc μ {y | (t : ℝ≥0∞) < u y} = (μ {y | (t : ℝ≥0∞) < u y} ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h3 hq.le

lemma j01_bfs_zero {d : ℕ} : BoundedFiniteSupport (fun _ : X d => (0 : ℂ)) :=
  ⟨measurable_const, ⟨0, fun _ => by simp⟩, by simp⟩

lemma j01_bfs_add {d : ℕ} {f g : X d → ℂ} (hf : BoundedFiniteSupport f)
    (hg : BoundedFiniteSupport g) : BoundedFiniteSupport (f + g) := by
  obtain ⟨hfm, ⟨M, hM⟩, hfs⟩ := hf
  obtain ⟨hgm, ⟨N, hN⟩, hgs⟩ := hg
  refine ⟨hfm.add hgm, ⟨M + N, fun x => (norm_add_le (f x) (g x)).trans
    (add_le_add (hM x) (hN x))⟩, ?_⟩
  exact (measure_mono (Function.support_add f g)).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfs, hgs⟩))

lemma j01_sublinear_sum {d : ℕ} (T : (X d → ℂ) → X d → ℝ≥0∞) (hT : SublinearOn T)
    (S : Finset ℤ) (f : ℤ → X d → ℂ) :
    (∀ k ∈ S, BoundedFiniteSupport (f k)) →
    BoundedFiniteSupport (fun x => ∑ k ∈ S, f k x) ∧
    ∀ᵐ x ∂volume, T (fun x => ∑ k ∈ S, f k x) x ≤ ∑ k ∈ S, T (f k) x := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    refine ⟨j01_bfs_zero, ?_⟩
    filter_upwards [hT.2.1 0 _ j01_bfs_zero] with x hx
    simp at hx
    simp [hx]
  | insert a s ha ih =>
    intro hf
    have e : (fun x => ∑ k ∈ insert a s, f k x) = f a + fun x => ∑ k ∈ s, f k x := by
      funext x; simp [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    rw [e]
    refine ⟨j01_bfs_add hfa ih1, ?_⟩
    filter_upwards [hT.2.2 _ _ hfa ih1, ih2] with x h1 h2
    rw [Finset.sum_insert ha]
    exact h1.trans (add_le_add le_rfl h2)

/-! ## Restricted weak interpolation -/

/-- The two-sided geometric sum `∑_{i ∈ ℤ} 2^{-σ|i|}`. -/
def j02S (σ : ℝ) : ℝ≥0∞ := ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-(σ * |(i : ℝ)|)))

lemma j02_summable {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun i : ℤ => (2 : ℝ) ^ (-(σ * |(i : ℝ)|))) := by
  have hr : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-σ) := by positivity
  have hg : Summable (fun n : ℕ => ((2 : ℝ) ^ (-σ)) ^ n) := summable_geometric_of_lt_one hr0 hr
  have e : ∀ n : ℕ, ((2 : ℝ) ^ (-σ)) ^ n = (2 : ℝ) ^ (-(σ * (n : ℝ))) := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hg.congr fun n => ?_
    rw [e n]; congr 2; push_cast; rw [abs_of_nonneg (by positivity)]
  · refine hg.congr fun n => ?_
    rw [e n]; congr 2; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]

lemma j02S_ne_top {σ : ℝ} (hσ : 0 < σ) : j02S σ ≠ ∞ := by
  unfold j02S
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (j02_summable hσ)]
  exact ENNReal.ofReal_ne_top

lemma j02S_shift (σ : ℝ) (k : ℤ) :
    ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-(σ * |(k : ℝ) - (j : ℝ)|))) = j02S σ := by
  unfold j02S
  have := (Equiv.subLeft k).tsum_eq (fun i : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-(σ * |(i : ℝ)|))))
  rw [← this]
  congr 1; funext j
  simp [Equiv.subLeft_apply]

/-- Dyadic layer cake: `∫ u^p ≤ (2c)^p ∑_j 2^{jp} μ{u > c 2^j}`. -/
lemma j02_layer {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (u : Y → ℝ≥0∞)
    (hu : AEMeasurable u μ) {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∫⁻ y, u y ^ p ∂μ ≤ ENNReal.ofReal ((2 * c) ^ p) *
      ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) *
        μ {y | ENNReal.ofReal (c * (2 : ℝ) ^ (j : ℝ)) < u y} := by
  set F : ℤ → Y → ℝ≥0∞ := fun j => {y | ENNReal.ofReal (c * (2 : ℝ) ^ (j : ℝ)) < u y}.indicator
    (fun _ => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p))) with hF
  have hnull : ∀ j : ℤ, NullMeasurableSet {y | ENNReal.ofReal (c * (2 : ℝ) ^ (j : ℝ)) < u y} μ :=
    fun j => nullMeasurableSet_lt aemeasurable_const hu
  have hpt : ∀ y, u y ^ p ≤ ENNReal.ofReal ((2 * c) ^ p) * ∑' j, F j y := by
    intro y
    rcases eq_or_ne (u y) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos hp]; exact zero_le
    rcases eq_or_ne (u y) ∞ with ht | ht
    · -- the series is infinite
      have hsum : ∑' j, F j y = ∞ := by
        by_contra hne
        set B := (∑' j, F j y).toReal
        obtain ⟨n, hn⟩ := exists_nat_gt B
        obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℝ) / p)
        have hle : F (m : ℤ) y ≤ ∑' j, F j y := ENNReal.le_tsum (f := fun j => F j y) _
        have hmem : y ∈ {y | ENNReal.ofReal (c * (2 : ℝ) ^ (((m : ℤ) : ℝ))) < u y} := by
          show _ < u y; rw [ht]; exact ENNReal.ofReal_lt_top
        rw [hF] at hle
        simp only at hle
        rw [Set.indicator_of_mem hmem] at hle
        have h1 : (2 : ℝ) ^ (((m : ℤ) : ℝ) * p) ≤ B := by
          rw [← ENNReal.ofReal_le_iff_le_toReal hne]; exact hle
        have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (((m : ℤ) : ℝ) * p) := by
          have hmp : (n : ℝ) ≤ ((m : ℤ) : ℝ) * p := by
            push_cast
            have := (div_lt_iff₀ hp).mp hm
            linarith
          calc (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
                rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self).le
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmp
        linarith
      rw [hsum, ENNReal.mul_top (by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact le_top
    set v := (u y).toReal / c with hv
    have hu0 : 0 < (u y).toReal := ENNReal.toReal_pos h0 ht
    have hv0 : 0 < v := div_pos hu0 hc
    obtain ⟨j, hj1, hj2⟩ := exists_mem_Ioc_zpow hv0 (by norm_num : (1 : ℝ) < 2)
    rw [← Real.rpow_intCast] at hj1 hj2
    have huy : u y = ENNReal.ofReal (c * v) := by
      rw [hv, mul_div_cancel₀ _ hc.ne', ENNReal.ofReal_toReal ht]
    have hmem : y ∈ {y | ENNReal.ofReal (c * (2 : ℝ) ^ (j : ℝ)) < u y} := by
      show _ < u y
      rw [huy, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact mul_lt_mul_of_pos_left hj1 hc
    have hterm : F j y ≤ ∑' j, F j y := ENNReal.le_tsum (f := fun j => F j y) _
    rw [hF] at hterm
    simp only at hterm
    rw [Set.indicator_of_mem hmem] at hterm
    calc u y ^ p = ENNReal.ofReal ((c * v) ^ p) := by
          rw [huy, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
      _ ≤ ENNReal.ofReal ((2 * c) ^ p * (2 : ℝ) ^ ((j : ℝ) * p)) := by
          apply ENNReal.ofReal_le_ofReal
          have h2 : (2 : ℝ) ^ (((j + 1 : ℤ) : ℝ)) = 2 * (2 : ℝ) ^ (j : ℝ) := by
            push_cast
            rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
          rw [h2] at hj2
          calc (c * v) ^ p ≤ (c * (2 * (2 : ℝ) ^ (j : ℝ))) ^ p := by
                apply Real.rpow_le_rpow (by positivity) _ hp.le
                exact mul_le_mul_of_nonneg_left hj2 hc.le
            _ = (2 * c) ^ p * (2 : ℝ) ^ ((j : ℝ) * p) := by
                rw [show c * (2 * (2 : ℝ) ^ (j : ℝ)) = (2 * c) * (2 : ℝ) ^ (j : ℝ) by ring,
                  Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
      _ = ENNReal.ofReal ((2 * c) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := by gcongr
  calc ∫⁻ y, u y ^ p ∂μ ≤ ∫⁻ y, ENNReal.ofReal ((2 * c) ^ p) * ∑' j, F j y ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((2 * c) ^ p) * ∑' j, ∫⁻ y, F j y ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum (fun j => aemeasurable_const.indicator₀ (hnull j))]
    _ = _ := by
        congr 1; congr 1; funext j
        rw [hF]; simp only
        rw [lintegral_indicator_const₀ (hnull j)]

/-- A weak-type bound for a scaled function, at a real threshold. -/
lemma j02_piece {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {q : ℝ} (hq : 0 < q)
    (u : Y → ℝ≥0∞) {c A τ : ℝ} (a : ℝ≥0∞) (hc : 0 < c) (hA : 0 < A) (hτ : 0 < τ)
    (hW : weakLpNorm μ q u ≤ ENNReal.ofReal A * a ^ (1 / q)) :
    μ {y | ENNReal.ofReal τ < ENNReal.ofReal c * u y} ≤ ENNReal.ofReal ((c * A / τ) ^ q) * a := by
  have hτc : 0 < τ / c := div_pos hτ hc
  have hset : {y | ENNReal.ofReal τ < ENNReal.ofReal c * u y} =
      {y | (((τ / c).toNNReal : ℝ≥0) : ℝ≥0∞) < u y} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    have e1 : ENNReal.ofReal τ = ENNReal.ofReal c * ENNReal.ofReal (τ / c) := by
      rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
    rw [e1, ENNReal.mul_lt_mul_iff_right (by simpa using hc) ENNReal.ofReal_ne_top]
    rfl
  rw [hset]
  have hne : (τ / c).toNNReal ≠ 0 := by simpa using hτc
  refine (j01_dist_bound μ hq u _ hne).trans ?_
  have h1 : weakLpNorm μ q u / (((τ / c).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal (c * A / τ) * a ^ (1 / q) := by
    calc weakLpNorm μ q u / (((τ / c).toNNReal : ℝ≥0) : ℝ≥0∞)
        ≤ ENNReal.ofReal A * a ^ (1 / q) / ENNReal.ofReal (τ / c) := by
          gcongr; exact le_of_eq rfl
      _ = ENNReal.ofReal A / ENNReal.ofReal (τ / c) * a ^ (1 / q) := by
          rw [ENNReal.mul_div_right_comm]
      _ = ENNReal.ofReal (c * A / τ) * a ^ (1 / q) := by
          rw [← ENNReal.ofReal_div_of_pos hτc]
          congr 2
          field_simp
  calc _ ≤ (ENNReal.ofReal (c * A / τ) * a ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h1 hq.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
        ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]

def j02δ (p q₀ q₁ : ℝ) : ℝ := min ((p - q₀) / (2 * q₀)) ((q₁ - p) / (2 * q₁))

def j02σ (p q₀ q₁ : ℝ) : ℝ := min ((p - q₀) / 2) ((q₁ - p) / 2)

lemma j02δ_pos {p q₀ q₁ : ℝ} (h0 : 1 < q₀) (h01 : q₀ < p) (h1 : p < q₁) : 0 < j02δ p q₀ q₁ :=
  lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))

lemma j02σ_pos {p q₀ q₁ : ℝ} (h01 : q₀ < p) (h1 : p < q₁) : 0 < j02σ p q₀ q₁ :=
  lt_min (by linarith) (by linarith)

lemma j02_exp {p q₀ q₁ : ℝ} (h0 : 1 < q₀) (h01 : q₀ < p) (h1 : p < q₁) (k j : ℤ) :
    (2 : ℝ) ^ ((j : ℝ) * p) * ((2 : ℝ) ^ ((k : ℝ) - j + j02δ p q₀ q₁ * |(k : ℝ) - j|)) ^
      (if j < k then q₀ else q₁) ≤
    (2 : ℝ) ^ ((k : ℝ) * p) * (2 : ℝ) ^ (-(j02σ p q₀ q₁ * |(k : ℝ) - j|)) := by
  set δ := j02δ p q₀ q₁ with hδ
  set σ := j02σ p q₀ q₁ with hσ
  have hδ0 : δ * q₀ ≤ (p - q₀) / 2 := by
    have : δ ≤ (p - q₀) / (2 * q₀) := min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hδ1 : δ * q₁ ≤ (q₁ - p) / 2 := by
    have : δ ≤ (q₁ - p) / (2 * q₁) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hσ0 : σ ≤ (p - q₀) / 2 := min_le_left _ _
  have hσ1 : σ ≤ (q₁ - p) / 2 := min_le_right _ _
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  split_ifs with hjk
  · have hx : (0 : ℝ) < (k : ℝ) - j := by
      have : (j : ℝ) < k := by exact_mod_cast hjk
      linarith
    rw [abs_of_pos hx]
    have := mul_nonneg hx.le (show 0 ≤ p - q₀ - δ * q₀ - σ by linarith)
    nlinarith
  · have hx : (k : ℝ) - j ≤ 0 := by
      have : (k : ℝ) ≤ j := by exact_mod_cast not_lt.mp hjk
      linarith
    rw [abs_of_nonpos hx]
    have := mul_nonneg (neg_nonneg.mpr hx) (show 0 ≤ q₁ - p - δ * q₁ - σ by linarith)
    nlinarith

lemma j02_level_uniq {y : ℝ} {k m : ℤ}
    (hk : (2 : ℝ) ^ ((k : ℝ) - 1) < y ∧ y ≤ (2 : ℝ) ^ (k : ℝ))
    (hm : (2 : ℝ) ^ ((m : ℝ) - 1) < y ∧ y ≤ (2 : ℝ) ^ (m : ℝ)) : k = m := by
  have a : (k : ℝ) - 1 < m := (Real.rpow_lt_rpow_left_iff (by norm_num)).mp (hk.1.trans_le hm.2)
  have b : (m : ℝ) - 1 < k := (Real.rpow_lt_rpow_left_iff (by norm_num)).mp (hm.1.trans_le hk.2)
  have a' : k < m + 1 := by exact_mod_cast (by linarith : (k : ℝ) < m + 1)
  have b' : m < k + 1 := by exact_mod_cast (by linarith : (m : ℝ) < k + 1)
  omega

lemma j02_level_exists {y : ℝ} (hy : 0 < y) :
    ∃ k : ℤ, (2 : ℝ) ^ ((k : ℝ) - 1) < y ∧ y ≤ (2 : ℝ) ^ (k : ℝ) := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hy (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · rw [← Real.rpow_intCast] at hn1
    convert hn1 using 2; push_cast; ring
  · rw [← Real.rpow_intCast] at hn2
    exact hn2

lemma j02_level_sum {d : ℕ} (f : X d → ℂ) (hfm : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p)) *
      volume {x | (2 : ℝ) ^ ((k : ℝ) - 1) < ‖f x‖ ∧ ‖f x‖ ≤ (2 : ℝ) ^ (k : ℝ)} ≤
    ENNReal.ofReal (2 ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  set E : ℤ → Set (X d) := fun k => {x | (2 : ℝ) ^ ((k : ℝ) - 1) < ‖f x‖ ∧ ‖f x‖ ≤ (2 : ℝ) ^ (k : ℝ)}
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    (measurableSet_lt measurable_const hfm.norm).inter (measurableSet_le hfm.norm measurable_const)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro k m hkm
    rw [Function.onFun, Set.disjoint_left]
    intro x hk hm
    exact hkm (j02_level_uniq hk hm)
  set F : X d → ℝ≥0∞ := fun x => ENNReal.ofReal (2 ^ p) * ‖f x‖ₑ ^ p
  have hterm : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p)) * volume (E k) ≤
      ∫⁻ x in E k, F x := by
    intro k
    rw [← setLIntegral_const]
    apply setLIntegral_mono' (hEm k)
    intro x hx
    have h1 : (2 : ℝ) ^ ((k : ℝ) * p) ≤ 2 ^ p * ‖f x‖ ^ p := by
      have e : (2 : ℝ) ^ ((k : ℝ) * p) = 2 ^ p * ((2 : ℝ) ^ ((k : ℝ) - 1)) ^ p := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
      rw [e]
      gcongr
      exact hx.1.le
    calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p)) ≤ ENNReal.ofReal (2 ^ p * ‖f x‖ ^ p) :=
          ENNReal.ofReal_le_ofReal h1
      _ = F x := by
          simp only [F]
          rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  calc ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p)) * volume (E k)
      ≤ ∑' k, ∫⁻ x in E k, F x := ENNReal.tsum_le_tsum hterm
    _ = ∫⁻ x in ⋃ k, E k, F x := (lintegral_iUnion hEm hdisj F).symm
    _ ≤ ∫⁻ x, F x := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma j02_complex_coe (r : ℝ) (h : 0 ≤ r) : ((r.toNNReal : ℝ≥0) : ℂ) = (r : ℂ) := by
  simp [Real.coe_toNNReal _ h]

/-- The distribution estimate for a finite dyadic decomposition and its low tail. -/
private lemma dyadic_decomposition_distribution_bound
    {p q₀ q₁ : ℝ} (h0 : 1 < q₀) (h01 : q₀ < p) (h1 : p < q₁) {d : ℕ}
    (T : (X d → ℂ) → X d → ℝ≥0∞) {A₀ A₁ A : ℝ} (hT : SublinearOn T) (hA : 0 < A)
    (hA₀ : A₀ ≤ A) (hA₁ : A₁ ≤ A)
    (hR₀ : RestrictedWeak T q₀ A₀) (hR₁ : RestrictedWeak T q₁ A₁)
    (f : X d → ℂ) (hfs : volume (Function.support f) < ∞)
    (hSm : MeasurableSet (Function.support f))
    (E : ℤ → Set (X d)) (hEm : ∀ k, MeasurableSet (E k))
    (hEfin : ∀ k, volume (E k) < ∞)
    (n : ℕ) (g hk lo ℓ : ℤ → X d → ℂ)
    (hg_eq : ∀ k, g k = fun y => ((((2 : ℝ) ^ (k : ℝ)).toNNReal : ℝ≥0) : ℂ) * hk k y)
    (hlo_eq : ∀ N, lo N = fun y => ((((2 : ℝ) ^ (N : ℝ)).toNNReal : ℝ≥0) : ℂ) * ℓ N y)
    (hk_meas : ∀ k, Measurable (hk k)) (hk_dom : ∀ k, dominated (hk k) (E k))
    (hk_bfs : ∀ k, BoundedFiniteSupport (hk k))
    (hg_bfs : ∀ k, BoundedFiniteSupport (g k))
    (hℓ_meas : ∀ N, Measurable (ℓ N))
    (hℓ_dom : ∀ N, dominated (ℓ N) (Function.support f))
    (hℓ_bfs : ∀ N, BoundedFiniteSupport (ℓ N))
    (hlo_bfs : ∀ N, BoundedFiniteSupport (lo N))
    (hdecomp : ∀ N : ℤ, (fun x => ∑ k ∈ Finset.Ioc N (n : ℤ), g k x) + lo N = f) :
    ∀ j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) *
      volume {x | ENNReal.ofReal (((j02S (j02δ p q₀ q₁)).toReal + 1) * A *
        (2 : ℝ) ^ (j : ℝ)) < T f x} ≤
      ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p) *
        (2 : ℝ) ^ (-(j02σ p q₀ q₁ * |(k : ℝ) - j|))) * volume (E k) := by
  set δ := j02δ p q₀ q₁ with hδ
  set σ := j02σ p q₀ q₁ with hσ
  set K := (j02S δ).toReal + 1 with hK
  have hδ0 : 0 < δ := j02δ_pos h0 h01 h1
  have hq₀ : 0 < q₀ := by linarith
  have hq₁ : 0 < q₁ := by linarith
  have hcpos : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) := fun k => by positivity
  intro j
  set b : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (((2 : ℝ) ^ ((k : ℝ) - j + δ * |(k : ℝ) - j|)) ^
    (if j < k then q₀ else q₁)) * volume (E k) with hb
  set L : ℤ → ℝ≥0∞ := fun N => ENNReal.ofReal (((2 : ℝ) ^ (N : ℝ) * A /
    (A * (2 : ℝ) ^ (j : ℝ))) ^ q₁) * volume (Function.support f) with hL
  have hN : ∀ N : ℤ, volume {x | ENNReal.ofReal (K * A * (2 : ℝ) ^ (j : ℝ)) < T f x} ≤
      ∑' k, b k + L N := by
    intro N
    set I := Finset.Ioc N (n : ℤ) with hI
    obtain ⟨hsbfs, hsum⟩ := j01_sublinear_sum T hT I g (fun k _ => hg_bfs k)
    have hsplit := hT.2.2 _ _ hsbfs (hlo_bfs N)
    rw [hdecomp N] at hsplit
    have hhom : ∀ᵐ x ∂volume, ∀ k : ℤ,
        T (g k) x = ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * T (hk k) x := by
      rw [ae_all_iff]; intro k
      rw [hg_eq k]; exact hT.2.1 _ _ (hk_bfs k)
    have hhomlo : ∀ᵐ x ∂volume,
        T (lo N) x = ENNReal.ofReal ((2 : ℝ) ^ (N : ℝ)) * T (ℓ N) x := by
      rw [hlo_eq N]; exact hT.2.1 _ _ (hℓ_bfs N)
    set τ : ℤ → ℝ := fun k => A * (2 : ℝ) ^ ((j : ℝ) - δ * |(k : ℝ) - j|) with hτ
    set τ' : ℝ := A * (2 : ℝ) ^ (j : ℝ) with hτ'
    have hτpos : ∀ k, 0 < τ k := fun k => by positivity
    have hτ'pos : 0 < τ' := by positivity
    have hsumτ : ∑ k ∈ I, ENNReal.ofReal (τ k) + ENNReal.ofReal τ' ≤
        ENNReal.ofReal (K * A * (2 : ℝ) ^ (j : ℝ)) := by
      have e1 : ∀ k, ENNReal.ofReal (τ k) =
          ENNReal.ofReal τ' * ENNReal.ofReal ((2 : ℝ) ^ (-(δ * |(j : ℝ) - k|))) := by
        intro k
        rw [← ENNReal.ofReal_mul hτ'pos.le, hτ, hτ', abs_sub_comm, mul_assoc,
          ← Real.rpow_add (by norm_num)]
        ring_nf
      simp_rw [e1]
      rw [← Finset.mul_sum]
      have e2 : ∑ k ∈ I, ENNReal.ofReal ((2 : ℝ) ^ (-(δ * |(j : ℝ) - k|))) ≤ j02S δ := by
        rw [← j02S_shift δ j]; exact ENNReal.sum_le_tsum _
      calc ENNReal.ofReal τ' * ∑ k ∈ I, ENNReal.ofReal ((2 : ℝ) ^ (-(δ * |(j : ℝ) - k|))) +
            ENNReal.ofReal τ'
          ≤ ENNReal.ofReal τ' * j02S δ + ENNReal.ofReal τ' := by gcongr
        _ = ENNReal.ofReal τ' * ENNReal.ofReal K := by
          rw [hK, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
            ENNReal.ofReal_toReal (j02S_ne_top hδ0), ENNReal.ofReal_one, mul_add, mul_one]
        _ = _ := by rw [← ENNReal.ofReal_mul hτ'pos.le, hτ']; ring_nf
    have hsub : {x | ENNReal.ofReal (K * A * (2 : ℝ) ^ (j : ℝ)) < T f x} ≤ᵐ[volume]
        ((⋃ k ∈ I, {x | ENNReal.ofReal (τ k) < T (g k) x}) ∪
          {x | ENNReal.ofReal τ' < T (lo N) x} : Set (X d)) := by
      filter_upwards [hsum, hsplit] with x h1 h2 hx
      by_contra hcon
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_lt] at hcon
      have hx' : ENNReal.ofReal (K * A * (2 : ℝ) ^ (j : ℝ)) < T f x := hx
      refine absurd hx' (not_lt.mpr ?_)
      calc T f x ≤ T (fun x => ∑ k ∈ I, g k x) x + T (lo N) x := h2
        _ ≤ ∑ k ∈ I, T (g k) x + T (lo N) x := add_le_add h1 le_rfl
        _ ≤ ∑ k ∈ I, ENNReal.ofReal (τ k) + ENNReal.ofReal τ' :=
            add_le_add (Finset.sum_le_sum fun k hk => hcon.1 k hk) hcon.2
        _ ≤ _ := hsumτ
    have hpiece : ∀ k, volume {x | ENNReal.ofReal (τ k) < T (g k) x} ≤ b k := by
      intro k
      have hcongr : volume {x | ENNReal.ofReal (τ k) < T (g k) x} =
          volume {x | ENNReal.ofReal (τ k) <
            ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * T (hk k) x} := by
        apply measure_congr
        filter_upwards [hhom] with x hx
        show (ENNReal.ofReal (τ k) < T (g k) x) =
          (ENNReal.ofReal (τ k) < ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) * T (hk k) x)
        rw [hx k]
      rw [hcongr]
      have hqpos : 0 < (if j < k then q₀ else q₁) := by split_ifs <;> assumption
      have hW : weakLpNorm volume (if j < k then q₀ else q₁) (T (hk k)) ≤
          ENNReal.ofReal A * volume (E k) ^ (1 / (if j < k then q₀ else q₁)) := by
        split_ifs
        · exact (hR₀ (E k) (hk k) (hEm k) (hEfin k) (hk_meas k) (hk_dom k)).trans
            (by gcongr)
        · exact (hR₁ (E k) (hk k) (hEm k) (hEfin k) (hk_meas k) (hk_dom k)).trans
            (by gcongr)
      refine (j02_piece volume hqpos (T (hk k)) (volume (E k)) (hcpos k) hA (hτpos k)
        hW).trans (le_of_eq ?_)
      simp only [hb]
      congr 3
      rw [hτ, div_eq_iff (hτpos k).ne']
      rw [show (2 : ℝ) ^ ((k : ℝ) - j + δ * |(k : ℝ) - j|) *
          (A * (2 : ℝ) ^ ((j : ℝ) - δ * |(k : ℝ) - j|)) =
          A * ((2 : ℝ) ^ ((k : ℝ) - j + δ * |(k : ℝ) - j|) *
            (2 : ℝ) ^ ((j : ℝ) - δ * |(k : ℝ) - j|)) by ring,
        ← Real.rpow_add (by norm_num)]
      ring_nf
    have hlopiece : volume {x | ENNReal.ofReal τ' < T (lo N) x} ≤ L N := by
      have hcongr : volume {x | ENNReal.ofReal τ' < T (lo N) x} =
          volume {x | ENNReal.ofReal τ' <
            ENNReal.ofReal ((2 : ℝ) ^ (N : ℝ)) * T (ℓ N) x} := by
        apply measure_congr
        filter_upwards [hhomlo] with x hx
        show (ENNReal.ofReal τ' < T (lo N) x) =
          (ENNReal.ofReal τ' < ENNReal.ofReal ((2 : ℝ) ^ (N : ℝ)) * T (ℓ N) x)
        rw [hx]
      rw [hcongr]
      have hW := (hR₁ (Function.support f) (ℓ N) hSm hfs (hℓ_meas N) (hℓ_dom N)).trans
        (by gcongr : ENNReal.ofReal A₁ * volume (Function.support f) ^ (1 / q₁) ≤
          ENNReal.ofReal A * volume (Function.support f) ^ (1 / q₁))
      exact j02_piece volume hq₁ (T (ℓ N)) (volume (Function.support f)) (hcpos N) hA
        hτ'pos hW
    calc volume {x | ENNReal.ofReal (K * A * (2 : ℝ) ^ (j : ℝ)) < T f x}
        ≤ volume ((⋃ k ∈ I, {x | ENNReal.ofReal (τ k) < T (g k) x}) ∪
          {x | ENNReal.ofReal τ' < T (lo N) x}) := measure_mono_ae hsub
      _ ≤ volume (⋃ k ∈ I, {x | ENNReal.ofReal (τ k) < T (g k) x}) +
          volume {x | ENNReal.ofReal τ' < T (lo N) x} := measure_union_le _ _
      _ ≤ ∑ k ∈ I, volume {x | ENNReal.ofReal (τ k) < T (g k) x} + L N :=
          add_le_add (measure_biUnion_finset_le _ _) hlopiece
      _ ≤ ∑ k ∈ I, b k + L N := by gcongr with k hk; exact hpiece k
      _ ≤ ∑' k, b k + L N := by gcongr; exact ENNReal.sum_le_tsum _
  have hLlim : Tendsto (fun m : ℕ => L (-(m : ℤ))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (((-(m : ℤ)) : ℤ) : ℝ)) atTop (𝓝 0) := by
      have : (fun m : ℕ => (2 : ℝ) ^ (((-(m : ℤ)) : ℤ) : ℝ)) = fun m : ℕ => ((1 : ℝ) / 2) ^ m := by
        funext m; rw [Real.rpow_intCast, zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := ((h2.mul_const A).div_const (A * (2 : ℝ) ^ (j : ℝ))).rpow_const
      (p := q₁) (Or.inr hq₁.le)
    have hreal : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (((-(m : ℤ)) : ℤ) : ℝ) * A /
        (A * (2 : ℝ) ^ (j : ℝ))) ^ q₁) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hq₁.ne'] using h3
    have := ENNReal.Tendsto.mul_const (b := volume (Function.support f))
      (ENNReal.tendsto_ofReal hreal) (Or.inr hfs.ne)
    simpa [hL] using this
  have hle := ge_of_tendsto' (tendsto_const_nhds.add hLlim) (fun m => hN (-(m : ℤ)))
  rw [add_zero] at hle
  calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) *
        volume {x | ENNReal.ofReal (K * A * (2 : ℝ) ^ (j : ℝ)) < T f x}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) * ∑' k, b k := by gcongr
    _ = ∑' k, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) * b k := ENNReal.tsum_mul_left.symm
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum; intro k
      simp only [hb]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (j02_exp h0 h01 h1 k j)) _

/-- Core estimate of `restricted_weak_interpolation_proof` (for a normalising constant `A ≥ A₀, A₁`). -/
lemma j02_core {p q₀ q₁ : ℝ} (h0 : 1 < q₀) (h01 : q₀ < p) (h1 : p < q₁) {d : ℕ}
    (T : (X d → ℂ) → X d → ℝ≥0∞) {A₀ A₁ A : ℝ} (hT : SublinearOn T) (hA : 0 < A)
    (hA₀ : A₀ ≤ A) (hA₁ : A₁ ≤ A) (hR₀ : RestrictedWeak T q₀ A₀) (hR₁ : RestrictedWeak T q₁ A₁)
    (f : X d → ℂ) (hf : BoundedFiniteSupport f) :
    ∫⁻ x, T f x ^ p ≤ ENNReal.ofReal ((2 * (((j02S (j02δ p q₀ q₁)).toReal + 1) * A)) ^ p) *
      (j02S (j02σ p q₀ q₁) * (ENNReal.ofReal (2 ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p)) := by
  set δ := j02δ p q₀ q₁ with hδ
  set σ := j02σ p q₀ q₁ with hσ
  have hδ0 : 0 < δ := j02δ_pos h0 h01 h1
  have hσ0 : 0 < σ := j02σ_pos h01 h1
  have hq₀ : 0 < q₀ := by linarith
  have hq₁ : 0 < q₁ := by linarith
  have hp : 0 < p := by linarith
  set K := (j02S δ).toReal + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨hfm, ⟨M, hM⟩, hfs⟩ := hf
  have hfbfs : BoundedFiniteSupport f := ⟨hfm, ⟨M, hM⟩, hfs⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set E : ℤ → Set (X d) := fun k =>
    {x | (2 : ℝ) ^ ((k : ℝ) - 1) < ‖f x‖ ∧ ‖f x‖ ≤ (2 : ℝ) ^ (k : ℝ)} with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    (measurableSet_lt measurable_const hfm.norm).inter (measurableSet_le hfm.norm measurable_const)
  have hEsupp : ∀ k, E k ⊆ Function.support f := by
    intro k x hx
    have : 0 < ‖f x‖ := lt_of_le_of_lt (by positivity) hx.1
    exact norm_pos_iff.mp this
  have hEfin : ∀ k, volume (E k) < ∞ := fun k => (measure_mono (hEsupp k)).trans_lt hfs
  have hSm : MeasurableSet (Function.support f) := measurableSet_support hfm
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have hK₀ : ∀ k x, x ∈ E k → k ≤ (n : ℤ) := by
    intro k x hx
    have h2 : (2 : ℝ) ^ ((k : ℝ) - 1) < (2 : ℝ) ^ (((n : ℤ) : ℝ)) := by
      calc (2 : ℝ) ^ ((k : ℝ) - 1) < ‖f x‖ := hx.1
        _ ≤ M := hM x
        _ < 2 ^ n := hn
        _ = _ := by rw [Real.rpow_intCast]; simp
    have := (Real.rpow_lt_rpow_left_iff (by norm_num)).mp h2
    have : k < (n : ℤ) + 1 := by exact_mod_cast (by linarith : (k : ℝ) < ((n : ℤ) : ℝ) + 1)
    omega
  -- pieces
  set c : ℤ → ℝ≥0 := fun k => ((2 : ℝ) ^ (k : ℝ)).toNNReal with hc
  have hcpos : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) := fun k => by positivity
  set hk : ℤ → X d → ℂ := fun k x =>
    if x ∈ E k then f x / (((2 : ℝ) ^ (k : ℝ) : ℝ) : ℂ) else 0 with hhk
  set g : ℤ → X d → ℂ := fun k x => if x ∈ E k then f x else 0 with hg
  have hg_eq : ∀ k, g k = fun y => ((c k : ℝ≥0) : ℂ) * hk k y := by
    intro k; funext y
    simp only [hg, hhk, hc, j02_complex_coe _ (hcpos k).le]
    split_ifs
    · have : (((2 : ℝ) ^ (k : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hcpos k).ne'
      field_simp
    · simp
  have hk_meas : ∀ k, Measurable (hk k) := fun k =>
    Measurable.ite (hEm k) (hfm.div_const _) measurable_const
  have hk_dom : ∀ k, dominated (hk k) (E k) := by
    intro k x
    by_cases hx : x ∈ E k
    · simp only [hhk, hx, ite_true, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hcpos k)]
      rw [div_le_one (hcpos k)]; exact hx.2
    · simp [hhk, hx]
  have hk_bfs : ∀ k, BoundedFiniteSupport (hk k) := by
    intro k
    refine ⟨hk_meas k, ⟨1, fun x => (hk_dom k x).trans (by split_ifs <;> norm_num)⟩, ?_⟩
    refine (measure_mono ?_).trans_lt (hEfin k)
    intro x hx
    by_contra hxE
    exact hx (by simp [hhk, hxE])
  have hg_bfs : ∀ k, BoundedFiniteSupport (g k) := by
    intro k
    refine ⟨Measurable.ite (hEm k) hfm measurable_const, ⟨M, fun x => ?_⟩, ?_⟩
    · simp only [hg]; split_ifs
      · exact hM x
      · simpa using hM0
    · refine (measure_mono ?_).trans_lt hfs
      intro x hx
      by_contra hxE
      apply hx
      simp only [hg]; split_ifs with h
      · simpa using hxE
      · rfl
  set lo : ℤ → X d → ℂ := fun N x => if ‖f x‖ ≤ (2 : ℝ) ^ (N : ℝ) then f x else 0 with hlo
  set ℓ : ℤ → X d → ℂ := fun N x =>
    if ‖f x‖ ≤ (2 : ℝ) ^ (N : ℝ) then f x / (((2 : ℝ) ^ (N : ℝ) : ℝ) : ℂ) else 0 with hℓ
  have hlo_eq : ∀ N, lo N = fun y => ((c N : ℝ≥0) : ℂ) * ℓ N y := by
    intro N; funext y
    simp only [hlo, hℓ, hc, j02_complex_coe _ (hcpos N).le]
    split_ifs
    · have : (((2 : ℝ) ^ (N : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hcpos N).ne'
      field_simp
    · simp
  have hℓ_meas : ∀ N, Measurable (ℓ N) := fun N =>
    Measurable.ite (measurableSet_le hfm.norm measurable_const) (hfm.div_const _) measurable_const
  have hℓ_dom : ∀ N, dominated (ℓ N) (Function.support f) := by
    intro N x
    by_cases hx : x ∈ Function.support f
    · simp only [hx, ite_true, hℓ]
      split_ifs with h
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcpos N),
          div_le_one (hcpos N)]; exact h
      · simp
    · have : f x = 0 := by simpa using hx
      simp [hℓ, this]
  have hℓ_bfs : ∀ N, BoundedFiniteSupport (ℓ N) := by
    intro N
    refine ⟨hℓ_meas N, ⟨1, fun x => (hℓ_dom N x).trans (by split_ifs <;> norm_num)⟩, ?_⟩
    refine (measure_mono ?_).trans_lt hfs
    intro x hx
    by_contra hxE
    have : f x = 0 := by simpa using hxE
    exact hx (by simp [hℓ, this])
  have hlo_bfs : ∀ N, BoundedFiniteSupport (lo N) := by
    intro N
    refine ⟨Measurable.ite (measurableSet_le hfm.norm measurable_const) hfm measurable_const,
      ⟨M, fun x => ?_⟩, ?_⟩
    · simp only [hlo]; split_ifs
      · exact hM x
      · simpa using hM0
    · refine (measure_mono ?_).trans_lt hfs
      intro x hx
      by_contra hxE
      have : f x = 0 := by simpa using hxE
      exact hx (by simp [hlo, this])
  -- decomposition
  have hdecomp : ∀ N : ℤ, (fun x => ∑ k ∈ Finset.Ioc N (n : ℤ), g k x) + lo N = f := by
    intro N; funext x
    simp only [Pi.add_apply]
    by_cases hx : ‖f x‖ ≤ (2 : ℝ) ^ (N : ℝ)
    · rw [Finset.sum_eq_zero]
      · simp only [hlo]; rw [ite_eq_left hx, zero_add]
      intro k hkI
      have hkN : N < k := (Finset.mem_Ioc.mp hkI).1
      simp only [hg]
      split_ifs with hxE
      · exfalso
        have := (Real.rpow_lt_rpow_left_iff (by norm_num)).mp (hxE.1.trans_le hx)
        have : k < N + 1 := by exact_mod_cast (by linarith : (k : ℝ) < N + 1)
        omega
      · rfl
    · have hpos : 0 < ‖f x‖ := lt_of_le_of_lt (by positivity) (not_le.mp hx)
      obtain ⟨k, hk1⟩ := j02_level_exists hpos
      have hxk : x ∈ E k := hk1
      have hkI : k ∈ Finset.Ioc N (n : ℤ) := by
        refine Finset.mem_Ioc.mpr ⟨?_, hK₀ k x hxk⟩
        have := (Real.rpow_lt_rpow_left_iff (by norm_num)).mp ((not_le.mp hx).trans_le hk1.2)
        exact_mod_cast this
      rw [Finset.sum_eq_single k]
      · simp only [hg, hlo]; rw [ite_eq_left hxk, ite_eq_right hx, add_zero]
      · intro m _ hmk
        simp only [hg]
        split_ifs with hxm
        · exact absurd (j02_level_uniq hxm hk1) hmk
        · rfl
      · intro h; exact absurd hkI h
  -- per-level estimate
  have hlevel := dyadic_decomposition_distribution_bound h0 h01 h1 T hT hA hA₀ hA₁
    hR₀ hR₁ f hfs hSm E hEm hEfin n g hk lo ℓ hg_eq hlo_eq hk_meas hk_dom
    hk_bfs hg_bfs hℓ_meas hℓ_dom hℓ_bfs hlo_bfs hdecomp
  calc ∫⁻ x, T f x ^ p
      ≤ ENNReal.ofReal ((2 * (K * A)) ^ p) * ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) *
          volume {x | ENNReal.ofReal (K * A * (2 : ℝ) ^ (j : ℝ)) < T f x} :=
        j02_layer volume (T f) (hT.1 f hfbfs) hp (by positivity)
    _ ≤ ENNReal.ofReal ((2 * (K * A)) ^ p) * ∑' j : ℤ, ∑' k : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p) * (2 : ℝ) ^ (-(σ * |(k : ℝ) - j|))) *
            volume (E k) := by
        gcongr with j; exact hlevel j
    _ = ENNReal.ofReal ((2 * (K * A)) ^ p) * ∑' k : ℤ, ∑' j : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p) * (2 : ℝ) ^ (-(σ * |(k : ℝ) - j|))) *
            volume (E k) := by rw [ENNReal.tsum_comm]
    _ = ENNReal.ofReal ((2 * (K * A)) ^ p) * ∑' k : ℤ,
          j02S σ * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p)) * volume (E k)) := by
        congr 1; congr 1; funext k
        rw [← j02S_shift σ k, ← ENNReal.tsum_mul_right]
        congr 1; funext j'
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ = ENNReal.ofReal ((2 * (K * A)) ^ p) *
          (j02S σ * ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p)) * volume (E k)) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr; exact j02_level_sum f hfm hp

/-- The constant of `restricted_weak_interpolation_proof` (depends only on `p, q₀, q₁`). -/
def j02C (p q₀ q₁ : ℝ) : ℝ :=
  2 * ((j02S (j02δ p q₀ q₁)).toReal + 1) * ((j02S (j02σ p q₀ q₁)).toReal * 2 ^ p) ^ (1 / p)

lemma j02_bfs_lintegral_lt_top {d : ℕ} (f : X d → ℂ) (hf : BoundedFiniteSupport f) {p : ℝ}
    (hp : 0 < p) : ∫⁻ x, ‖f x‖ₑ ^ p < ∞ := by
  obtain ⟨hfm, ⟨M, hM⟩, hfs⟩ := hf
  have hSm : MeasurableSet (Function.support f) := measurableSet_support hfm
  calc ∫⁻ x, ‖f x‖ₑ ^ p ≤ ∫⁻ x, (Function.support f).indicator
        (fun _ => ENNReal.ofReal M ^ p) x := by
        apply lintegral_mono; intro x
        by_cases hx : x ∈ Function.support f
        · rw [Set.indicator_of_mem hx]
          show ‖f x‖ₑ ^ p ≤ _
          gcongr
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
        · rw [Set.indicator_of_notMem hx]
          have : f x = 0 := by simpa using hx
          simp [this, ENNReal.zero_rpow_of_pos hp]
    _ = ENNReal.ofReal M ^ p * volume (Function.support f) := lintegral_indicator_const hSm _
    _ < ∞ := ENNReal.mul_lt_top (by
        exact ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hfs

lemma j02_root {X Y : ℝ≥0∞} {B p : ℝ} (hB : 0 ≤ B) (hp : 0 < p)
    (h : X ≤ ENNReal.ofReal (B ^ p) * Y) : X ^ (1 / p) ≤ ENNReal.ofReal B * Y ^ (1 / p) := by
  calc X ^ (1 / p) ≤ (ENNReal.ofReal (B ^ p) * Y) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal (B ^ p) ^ (1 / p) * Y ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal B * Y ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hB,
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Restricted weak interpolation (general form). `C` depends only on `p, q₀, q₁`; it is chosen before the
    dimension and the operator, so it is uniform over all sublinear operators,
    in particular over all finite suprema of linear operators. The conclusion is
    on the bounded finite-support input class (dense in `L^p`). -/
theorem restricted_weak_interpolation_proof (p q₀ q₁ : ℝ)
    (h0 : 1 < q₀) (h01 : q₀ < p) (h1 : p < q₁) :
    ∃ C > (0 : ℝ), ∀ (d : ℕ) (T : (X d → ℂ) → X d → ℝ≥0∞) (A₀ A₁ : ℝ),
      SublinearOn T → 0 ≤ A₀ → 0 ≤ A₁ →
      RestrictedWeak T q₀ A₀ → RestrictedWeak T q₁ A₁ →
      ∀ f : X d → ℂ, BoundedFiniteSupport f →
        nonnegativeLpNorm volume p (T f) ≤
          ENNReal.ofReal (C * (A₀ + A₁)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp : 0 < p := by linarith
  have hσ0 : 0 < j02σ p q₀ q₁ := j02σ_pos h01 h1
  have hC : 0 < j02C p q₀ q₁ := by
    have h1S : 1 ≤ j02S (j02σ p q₀ q₁) := by
      have := ENNReal.le_tsum (f := fun i : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-(j02σ p q₀ q₁ * |(i : ℝ)|)))) 0
      unfold j02S; simpa using this
    have : 0 < (j02S (j02σ p q₀ q₁)).toReal := by
      have h := ENNReal.toReal_mono (j02S_ne_top hσ0) h1S
      simp at h; linarith
    unfold j02C; positivity
  refine ⟨j02C p q₀ q₁, hC, ?_⟩
  intro d T A₀ A₁ hT hA₀ hA₁ hR₀ hR₁ f hf
  set I := ∫⁻ x, ‖f x‖ₑ ^ p with hI
  have hLp : eLpNorm f (ENNReal.ofReal p) volume = I ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
      hf.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have key : ∀ A, 0 < A → A₀ ≤ A → A₁ ≤ A →
      ∫⁻ x, T f x ^ p ≤ ENNReal.ofReal ((j02C p q₀ q₁ * A) ^ p) * I := by
    intro A hA h0' h1'
    refine (j02_core h0 h01 h1 T hT hA h0' h1' hR₀ hR₁ f hf).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_toReal (j02S_ne_top hσ0),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold j02C
    set K := (j02S (j02δ p q₀ q₁)).toReal + 1
    have hY : 0 ≤ (j02S (j02σ p q₀ q₁)).toReal * 2 ^ p := by positivity
    have hK : 0 ≤ K := by positivity
    rw [show 2 * K * ((j02S (j02σ p q₀ q₁)).toReal * 2 ^ p) ^ (1 / p) * A =
        (2 * (K * A)) * ((j02S (j02σ p q₀ q₁)).toReal * 2 ^ p) ^ (1 / p) by ring,
      Real.mul_rpow (x := 2 * (K * A)) (by positivity) (by positivity), ← Real.rpow_mul hY,
      one_div_mul_cancel hp.ne', Real.rpow_one]
    ring
  unfold nonnegativeLpNorm
  rw [hLp]
  rcases lt_or_eq_of_le (add_nonneg hA₀ hA₁) with hpos | hzero
  · exact j02_root (by positivity) hp (key _ hpos (by linarith) (by linarith))
  · have hA₀' : A₀ = 0 := by linarith
    have hA₁' : A₁ = 0 := by linarith
    have hIfin : I ≠ ∞ := (j02_bfs_lintegral_lt_top f hf hp).ne
    have hzero' : ∫⁻ x, T f x ^ p = 0 := by
      have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((j02C p q₀ q₁ * (1 / ((m : ℝ) + 1))) ^ p)
          * I) atTop (𝓝 0) := by
        have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
          (j02C p q₀ q₁)).rpow_const (p := p) (Or.inr hp.le)
        rw [mul_zero, Real.zero_rpow hp.ne'] at h2
        have := ENNReal.Tendsto.mul_const (b := I) (ENNReal.tendsto_ofReal h2) (Or.inr hIfin)
        simpa using this
      have := ge_of_tendsto' hlim (fun m => key (1 / ((m : ℝ) + 1)) (by positivity)
        (by rw [hA₀']; positivity) (by rw [hA₁']; positivity))
      exact le_antisymm this zero_le
    rw [hzero', ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le

/-! ## Restricted weak interpolation for the finite rational parabolic maximal operators -/

lemma j02_char_enorm (u : ℝ) : ‖character u‖ₑ = 1 := by
  rw [← ofReal_norm, norm_character, ENNReal.ofReal_one]

lemma j02_int_mul_char (u : Plane → ℂ) (hu : Integrable u) (ξ : Plane) :
    Integrable (fun x : Plane => u x * character (-(x 0 * ξ 0 + x 1 * ξ 1))) := by
  refine Integrable.mono' hu.norm ?_ (ae_of_all _ fun x => ?_)
  · exact hu.aestronglyMeasurable.mul
      (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_character, mul_one]

lemma j02_fourier_enorm (u : Plane → ℂ) (ξ : Plane) : ‖fourier2 u ξ‖ₑ ≤ ∫⁻ x, ‖u x‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1; funext x; rw [enorm_mul, j02_char_enorm, mul_one]

lemma j02_fourier_cont (u : Plane → ℂ) (hu : Integrable u) : Continuous (fourier2 u) := by
  unfold fourier2
  refine continuous_of_dominated (bound := fun x => ‖u x‖) (fun ξ => ?_) (fun ξ => ?_)
    hu.norm (ae_of_all _ fun x => ?_)
  · exact (j02_int_mul_char u hu ξ).aestronglyMeasurable
  · exact ae_of_all _ fun x => by rw [norm_mul, norm_character, mul_one]
  · exact continuous_const.mul (continuous_character.comp (by fun_prop))

lemma j02_fourier_sub (u v : Plane → ℂ) (hu : Integrable u) (hv : Integrable v) :
    fourier2 (u - v) = fourier2 u - fourier2 v := by
  funext ξ
  simp only [fourier2, Pi.sub_apply, sub_mul]
  exact integral_sub (j02_int_mul_char u hu ξ) (j02_int_mul_char v hv ξ)

lemma j02_fourier_add (u v : Plane → ℂ) (hu : Integrable u) (hv : Integrable v) :
    fourier2 (u + v) = fourier2 u + fourier2 v := by
  funext ξ
  simp only [fourier2, Pi.add_apply, add_mul]
  exact integral_add (j02_int_mul_char u hu ξ) (j02_int_mul_char v hv ξ)

lemma j02_fourier_smul (c : ℂ) (u : Plane → ℂ) :
    fourier2 (fun y => c * u y) = fun ξ => c * fourier2 u ξ := by
  funext ξ
  simp only [fourier2, mul_assoc]
  exact integral_const_mul _ _

lemma j02_rect_compact (t : ℝ) : IsCompact (parabolicRectangle t) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : parabolicRectangle t = {ξ : Plane | |ξ 0| ≤ t} ∩ {ξ : Plane | |ξ 1| ≤ t ^ 2} := by
      ext ξ; simp [parabolicRectangle]
    rw [this]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := t + t ^ 2)).subset ?_
    intro ξ hξ
    obtain ⟨h0, h1⟩ := hξ
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i, ‖ξ.ofLp i‖ ^ 2 ≤ (|ξ 0| + |ξ 1|) ^ 2 := by
      simp only [Fin.sum_univ_two, Real.norm_eq_abs]
      have := abs_nonneg (ξ 0); have := abs_nonneg (ξ 1)
      nlinarith [sq_abs (ξ 0), sq_abs (ξ 1)]
    calc √(∑ i, ‖ξ.ofLp i‖ ^ 2) ≤ √((|ξ 0| + |ξ 1|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |ξ 0| + |ξ 1| := Real.sqrt_sq (by positivity)
      _ ≤ t + t ^ 2 := add_le_add h0 h1

lemma j02_integrand_int (u : Plane → ℂ) (hu : Integrable u) (t : ℝ) (x : Plane) :
    IntegrableOn (fun ξ => fourier2 u ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
      (parabolicRectangle t) :=
  ContinuousOn.integrableOn_compact (j02_rect_compact t)
    ((j02_fourier_cont u hu).mul (continuous_character.comp (by fun_prop))).continuousOn

lemma j02_partial_sub (u v : Plane → ℂ) (hu : Integrable u) (hv : Integrable v) (t : ℝ)
    (x : Plane) : parabolicPartial t (u - v) x = parabolicPartial t u x - parabolicPartial t v x := by
  simp only [parabolicPartial, j02_fourier_sub u v hu hv, Pi.sub_apply, sub_mul]
  exact integral_sub (j02_integrand_int u hu t x) (j02_integrand_int v hv t x)

lemma j02_partial_add (u v : Plane → ℂ) (hu : Integrable u) (hv : Integrable v) (t : ℝ)
    (x : Plane) : parabolicPartial t (u + v) x = parabolicPartial t u x + parabolicPartial t v x := by
  simp only [parabolicPartial, j02_fourier_add u v hu hv, Pi.add_apply, add_mul]
  exact integral_add (j02_integrand_int u hu t x) (j02_integrand_int v hv t x)

lemma j02_partial_smul (c : ℂ) (u : Plane → ℂ) (t : ℝ) (x : Plane) :
    parabolicPartial t (fun y => c * u y) x = c * parabolicPartial t u x := by
  simp only [parabolicPartial, j02_fourier_smul, mul_assoc]
  exact integral_const_mul _ _

lemma j02_partial_enorm (u : Plane → ℂ) (t : ℝ) (x : Plane) :
    ‖parabolicPartial t u x‖ₑ ≤ (∫⁻ y, ‖u y‖ₑ) * volume (parabolicRectangle t) := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← setLIntegral_const]
  refine lintegral_mono fun ξ => ?_
  rw [enorm_mul, j02_char_enorm, mul_one]
  exact j02_fourier_enorm u ξ

lemma j02_partial_cont (u : Plane → ℂ) (hu : Integrable u) (t : ℝ) :
    Continuous (fun x => parabolicPartial t u x) := by
  unfold parabolicPartial
  have hint : IntegrableOn (fun ξ => ‖fourier2 u ξ‖) (parabolicRectangle t) :=
    ContinuousOn.integrableOn_compact (j02_rect_compact t)
      (j02_fourier_cont u hu).norm.continuousOn
  refine continuous_of_dominated (bound := fun ξ => ‖fourier2 u ξ‖) (fun x => ?_)
    (fun x => ae_of_all _ fun ξ => ?_) hint (ae_of_all _ fun ξ => ?_)
  · exact ((j02_fourier_cont u hu).mul (continuous_character.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, norm_character, mul_one]
  · exact continuous_const.mul (continuous_character.comp (by fun_prop))

lemma j02_bfs_integrable {d : ℕ} (f : X d → ℂ) (hf : BoundedFiniteSupport f) : Integrable f := by
  obtain ⟨hfm, ⟨M, hM⟩, hfs⟩ := hf
  have : IntegrableOn f (Function.support f) :=
    Measure.integrableOn_of_bounded hfs.ne hfm.aestronglyMeasurable (M := M)
      (ae_of_all _ fun x => hM x)
  exact (integrableOn_iff_integrable_of_support_subset subset_rfl).mp this

lemma j02_frm_meas (T : Finset ℚ) (u : Plane → ℂ) (hu : Integrable u) :
    Measurable (finiteRationalMaximal T u) := by
  unfold finiteRationalMaximal
  exact Measurable.iSup fun t => Measurable.iSup fun _ =>
    (j02_partial_cont u hu t).norm.measurable.ennreal_ofReal

lemma j02_frm_diff (T : Finset ℚ) (u v : Plane → ℂ) (hu : Integrable u) (hv : Integrable v)
    (x : Plane) : finiteRationalMaximal T u x ≤ finiteRationalMaximal T v x +
      (∑ t ∈ T, volume (parabolicRectangle (t : ℝ))) * ∫⁻ y, ‖u y - v y‖ₑ := by
  unfold finiteRationalMaximal
  refine iSup₂_le fun t ht => ?_
  have h1 : ENNReal.ofReal ‖parabolicPartial (t : ℝ) u x‖ ≤
      ENNReal.ofReal ‖parabolicPartial (t : ℝ) v x‖ +
        ‖parabolicPartial (t : ℝ) u x - parabolicPartial (t : ℝ) v x‖ₑ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := norm_sub_norm_le (parabolicPartial (t : ℝ) u x) (parabolicPartial (t : ℝ) v x)
    linarith
  refine h1.trans (add_le_add (le_iSup₂_of_le t ht le_rfl) ?_)
  rw [← j02_partial_sub u v hu hv]
  refine (j02_partial_enorm _ _ _).trans ?_
  rw [mul_comm]
  gcongr
  · exact Finset.single_le_sum (f := fun t : ℚ => volume (parabolicRectangle (t : ℝ)))
      (fun _ _ => zero_le) ht
  · exact le_rfl

lemma j02_frm_sublinear (T : Finset ℚ) : SublinearOn (d := 2) (finiteRationalMaximal T) := by
  refine ⟨fun f hf => (j02_frm_meas T f (j02_bfs_integrable f hf)).aemeasurable,
    fun c f hf => ae_of_all _ fun x => ?_, fun f g hf hg => ae_of_all _ fun x => ?_⟩
  · unfold finiteRationalMaximal
    simp_rw [j02_partial_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq,
      ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal, ENNReal.mul_iSup]
  · unfold finiteRationalMaximal
    refine iSup₂_le fun t ht => ?_
    rw [j02_partial_add f g (j02_bfs_integrable f hf) (j02_bfs_integrable g hg)]
    calc ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x + parabolicPartial (t : ℝ) g x‖
        ≤ ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x‖ +
            ENNReal.ofReal ‖parabolicPartial (t : ℝ) g x‖ := by
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)

lemma j02_clamp_norm (z : ℂ) : ‖z / ((max 1 ‖z‖ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < max 1 ‖z‖), div_le_one (by positivity)]
  exact le_max_right _ _

lemma j02_clamp_dist (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖z / ((max 1 ‖z‖ : ℝ) : ℂ) - z‖ ≤ ‖z - w‖ := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [max_eq_left hz]; simp
  · rw [max_eq_right hz.le]
    have hz0 : ‖z‖ ≠ 0 := by linarith
    have e : z / ((‖z‖ : ℝ) : ℂ) - z = z * (((1 / ‖z‖ - 1 : ℝ)) : ℂ) := by
      have : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz0
      push_cast; field_simp
    have hle : 1 / ‖z‖ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by linarith)]; exact hz.le
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hle]
    have : ‖z‖ * (-(1 / ‖z‖ - 1)) = ‖z‖ - 1 := by field_simp; ring
    rw [this]
    have := norm_sub_norm_le z w
    linarith

lemma j02_enorm_le {a b : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ‖a‖ ≤ c * ‖b‖) :
    ‖a‖ₑ ≤ ENNReal.ofReal c * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

lemma j02_enorm_le_const {a : ℂ} {c : ℝ} (h : ‖a‖ ≤ c) : ‖a‖ₑ ≤ ENNReal.ofReal c := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h

/-- Approximate a dominated function by a bounded continuous function with compact support. -/
private lemma bounded_continuous_approximation
    (E : Set Plane) (hE : MeasurableSet E) (hEf : volume E < ∞) (h : Plane → ℂ)
    (hh : Measurable h) (hdom : dominated h E) {η : ℝ} (hη : 0 < η) :
    ∃ (U : Set Plane) (g₁ : Plane → ℂ), IsOpen U ∧ volume U < ∞ ∧
      volume U < volume E + ENNReal.ofReal (η / 16) ∧
      Continuous g₁ ∧ HasCompactSupport g₁ ∧ (∀ x, ‖g₁ x‖ ≤ 1) ∧
      (∀ x, x ∉ U → g₁ x = 0) ∧
      ∫⁻ x, ‖h x - g₁ x‖ₑ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (η / 16) +
        ENNReal.ofReal 2 * ENNReal.ofReal (η / 8) := by
  have hη16 : ENNReal.ofReal (η / 16) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hh1 : ∀ x, ‖h x‖ ≤ 1 := fun x => (hdom x).trans (by split_ifs <;> norm_num)
  have hh0 : ∀ x, x ∉ E → h x = 0 := fun x hx => by
    have := hdom x; simp only [hx, ite_false] at this; exact norm_le_zero_iff.mp this
  obtain ⟨K, hKE, hKc, hKm⟩ := hE.exists_isCompact_lt_add hEf.ne hη16
  obtain ⟨U, hEU, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt E (volume E + ENNReal.ofReal (η / 16))
    (ENNReal.lt_add_right hEf.ne hη16)
  have hUfin : volume U < ∞ := hUm.trans (ENNReal.add_lt_top.mpr ⟨hEf, ENNReal.ofReal_lt_top⟩)
  have hKfin : volume K ≠ ∞ := ((measure_mono hKE).trans_lt hEf).ne
  have hEK : volume (E \ K) < ENNReal.ofReal (η / 16) :=
    measure_sdiff_lt_of_lt_add hKc.measurableSet.nullMeasurableSet hKE hKfin hKm
  have hUE : volume (U \ E) < ENNReal.ofReal (η / 16) :=
    measure_sdiff_lt_of_lt_add hE.nullMeasurableSet hEU hEf.ne hUm
  have hUK : volume (U \ K) ≤ ENNReal.ofReal (η / 8) := by
    calc volume (U \ K) ≤ volume ((U \ E) ∪ (E \ K)) := by
          apply measure_mono; intro x hx
          by_cases hxE : x ∈ E
          · exact Or.inr ⟨hxE, hx.2⟩
          · exact Or.inl ⟨hx.1, hxE⟩
      _ ≤ volume (U \ E) + volume (E \ K) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 16) + ENNReal.ofReal (η / 16) := add_le_add hUE.le hEK.le
      _ = ENNReal.ofReal (η / 8) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- continuous compactly supported L¹ approximation
  have hint : Integrable h := by
    have : IntegrableOn h E := Measure.integrableOn_of_bounded hEf.ne hh.aestronglyMeasurable
      (M := 1) (ae_of_all _ fun x => hh1 x)
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp this
    intro x hx; by_contra hxE; exact hx (hh0 x hxE)
  obtain ⟨g₀, hg₀c, hg₀L, hg₀cont, -⟩ :=
    (memLp_one_iff_integrable.mpr hint).exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.one_ne_top hη16
  rw [eLpNorm_one_eq_lintegral_enorm (hh.aestronglyMeasurable.sub hg₀cont.aestronglyMeasurable)] at hg₀L
  simp only [Pi.sub_apply] at hg₀L
  -- Urysohn cutoff
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl
    hKc.isClosed (Set.disjoint_compl_left_iff_subset.mpr (hKE.trans hEU))
  set cl : ℂ → ℂ := fun z => z / ((max 1 ‖z‖ : ℝ) : ℂ) with hcl
  set g₁ : Plane → ℂ := fun x => ((ψ x : ℝ) : ℂ) * cl (g₀ x) with hg₁
  have hcl_cont : Continuous cl := by
    refine continuous_id.div (Complex.continuous_ofReal.comp
      (continuous_const.max continuous_norm)) (fun z => ?_)
    have : (0 : ℝ) < max 1 ‖z‖ := by positivity
    exact_mod_cast this.ne'
  have hg₁cont : Continuous g₁ :=
    (Complex.continuous_ofReal.comp ψ.continuous).mul (hcl_cont.comp hg₀cont)
  have hψnorm : ∀ x, ‖((ψ x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψI x).1]; exact (hψI x).2
  have hg₁le : ∀ x, ‖g₁ x‖ ≤ 1 := fun x => by
    simp only [hg₁, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψnorm x)).trans (j02_clamp_norm _)
  have hg₁U : ∀ x, x ∉ U → g₁ x = 0 := fun x hx => by
    have : ψ x = 0 := hψ0 (Set.mem_compl hx)
    simp [hg₁, this]
  have hg₁supp : Function.support g₁ ⊆ Function.support g₀ := by
    intro x hx; by_contra h0
    have : g₀ x = 0 := by simpa using h0
    exact hx (by simp [hg₁, hcl, this])
  have hg₁cs : HasCompactSupport g₁ := hg₀c.mono hg₁supp
  -- first pointwise bound
  have hpt1 : ∀ x, ‖h x - g₁ x‖ₑ ≤ ENNReal.ofReal 2 * ‖h x - g₀ x‖ₑ +
      (U \ K).indicator (fun _ => ENNReal.ofReal 2) x := by
    intro x
    by_cases hxK : x ∈ K
    · have hψx : ψ x = 1 := hψ1 hxK
      have hg₁x : g₁ x = cl (g₀ x) := by simp [hg₁, hψx]
      have : ‖h x - g₁ x‖ ≤ 2 * ‖h x - g₀ x‖ := by
        rw [hg₁x]
        calc ‖h x - cl (g₀ x)‖ ≤ ‖h x - g₀ x‖ + ‖cl (g₀ x) - g₀ x‖ := by
              have := norm_sub_le (h x - g₀ x) (cl (g₀ x) - g₀ x)
              simpa using this
          _ ≤ ‖h x - g₀ x‖ + ‖g₀ x - h x‖ := add_le_add le_rfl (j02_clamp_dist _ _ (hh1 x))
          _ = 2 * ‖h x - g₀ x‖ := by rw [norm_sub_rev (g₀ x)]; ring
      exact (j02_enorm_le (by norm_num) this).trans le_self_add
    · by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem (show x ∈ U \ K from ⟨hxU, hxK⟩)]
        refine le_trans ?_ le_add_self
        apply j02_enorm_le_const
        calc ‖h x - g₁ x‖ ≤ ‖h x‖ + ‖g₁ x‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hh1 x) (hg₁le x)
          _ = 2 := by norm_num
      · have hxE : x ∉ E := fun hx => hxU (hEU hx)
        rw [hh0 x hxE, hg₁U x hxU]; simp
  have hI1 : ∫⁻ x, ‖h x - g₁ x‖ₑ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (η / 16) +
      ENNReal.ofReal 2 * ENNReal.ofReal (η / 8) := by
    calc ∫⁻ x, ‖h x - g₁ x‖ₑ ≤ ∫⁻ x, (ENNReal.ofReal 2 * ‖h x - g₀ x‖ₑ +
          (U \ K).indicator (fun _ => ENNReal.ofReal 2) x) := lintegral_mono hpt1
      _ = ENNReal.ofReal 2 * (∫⁻ x, ‖h x - g₀ x‖ₑ) + ENNReal.ofReal 2 * volume (U \ K) := by
          have hm1 : Measurable (fun x => ‖h x - g₀ x‖ₑ) := (hh.sub hg₀cont.measurable).enorm
          rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
            lintegral_indicator_const (hUo.measurableSet.diff hKc.measurableSet)]
      _ ≤ _ := by gcongr
  exact ⟨U, g₁, hUo, hUfin, hUm, hg₁cont, hg₁cs, hg₁le, hg₁U, hI1⟩

/-- Approximation of a function `|h| ≤ 1_E` by a Schwartz function dominated by the
    indicator of a slightly larger set, in `L¹`. -/
lemma j02_approx (E : Set Plane) (hE : MeasurableSet E) (hEf : volume E < ∞) (h : Plane → ℂ)
    (hh : Measurable h) (hdom : dominated h E) {η : ℝ} (hη : 0 < η) :
    ∃ (φ : SchwartzMap Plane ℂ) (F : Set Plane), MeasurableSet F ∧ volume F < ∞ ∧
      volume F ≤ volume E + ENNReal.ofReal η ∧ dominated φ F ∧
      ∫⁻ x, ‖h x - φ x‖ₑ ≤ ENNReal.ofReal η := by
  obtain ⟨U, g₁, hUo, hUfin, hUm, hg₁cont, hg₁cs, hg₁le, hg₁U, hI1⟩ :=
    bounded_continuous_approximation E hE hEf h hh hdom hη
  -- smoothing
  set u := (volume U).toReal with hu
  set ε' : ℝ := η / (16 * (u + 1)) with hε'
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨g, hgcd, hgd, hgsupp⟩ := hg₁cont.exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ => ε') continuous_const (fun _ => hε'0)
  set r : ℝ := (1 + ε')⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set φ₀ : Plane → ℂ := fun x => (r : ℂ) * g x with hφ₀
  have hφ₀cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ₀ := contDiff_const.mul hgcd
  have hφ₀supp : Function.support φ₀ ⊆ Function.support g₁ :=
    (Function.support_mul_subset_right _ _).trans hgsupp
  have hφ₀cs : HasCompactSupport φ₀ := hg₁cs.mono hφ₀supp
  set φ := hφ₀cs.toSchwartzMap hφ₀cd with hφ
  have hφx : ∀ x, φ x = φ₀ x := fun x => rfl
  have hgnorm : ∀ x, ‖g x‖ ≤ 1 + ε' := fun x => by
    have h1 := hgd x
    rw [dist_eq_norm] at h1
    calc ‖g x‖ ≤ ‖g₁ x‖ + ‖g x - g₁ x‖ := by
          have := norm_add_le (g₁ x) (g x - g₁ x); simpa using this
      _ ≤ 1 + ε' := add_le_add (hg₁le x) h1.le
  have hgU : ∀ x, x ∉ U → g x = 0 := fun x hx => by
    by_contra h0
    exact (hgsupp h0) (hg₁U x hx)
  refine ⟨φ, U, hUo.measurableSet, hUfin, hUm.le.trans (by gcongr; linarith), ?_, ?_⟩
  · intro x
    rw [hφx]
    by_cases hxU : x ∈ U
    · rw [ite_eq_left hxU]
      simp only [hφ₀, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      calc r * ‖g x‖ ≤ r * (1 + ε') := mul_le_mul_of_nonneg_left (hgnorm x) hr0.le
        _ = 1 := by rw [hr]; field_simp
    · rw [ite_eq_right hxU]; simp [hφ₀, hgU x hxU]
  · have hpt2 : ∀ x, ‖g₁ x - φ₀ x‖ₑ ≤ U.indicator (fun _ => ENNReal.ofReal (2 * ε')) x := by
      intro x
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        apply j02_enorm_le_const
        have e : g x - φ₀ x = (((1 - r : ℝ)) : ℂ) * g x := by
          simp only [hφ₀]; push_cast; ring
        have hr1 : 0 ≤ 1 - r := by
          rw [hr, sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)
        have h2 : ‖g x - φ₀ x‖ ≤ ε' := by
          rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr1]
          calc (1 - r) * ‖g x‖ ≤ (1 - r) * (1 + ε') := mul_le_mul_of_nonneg_left (hgnorm x) hr1
            _ = ε' := by rw [hr]; field_simp; ring
        have h1 := hgd x
        rw [dist_eq_norm] at h1
        calc ‖g₁ x - φ₀ x‖ ≤ ‖g₁ x - g x‖ + ‖g x - φ₀ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε' + ε' := add_le_add (by rw [norm_sub_rev]; exact h1.le) h2
          _ = 2 * ε' := by ring
      · rw [Set.indicator_of_notMem hxU, hg₁U x hxU]
        simp [hφ₀, hgU x hxU]
    have hI2 : ∫⁻ x, ‖g₁ x - φ₀ x‖ₑ ≤ ENNReal.ofReal (η / 8) := by
      calc ∫⁻ x, ‖g₁ x - φ₀ x‖ₑ ≤ ∫⁻ x, U.indicator (fun _ => ENNReal.ofReal (2 * ε')) x :=
            lintegral_mono hpt2
        _ = ENNReal.ofReal (2 * ε') * volume U := lintegral_indicator_const hUo.measurableSet _
        _ = ENNReal.ofReal (2 * ε' * u) := by
            rw [ENNReal.ofReal_mul (p := 2 * ε') (by positivity), hu, ENNReal.ofReal_toReal hUfin.ne]
        _ ≤ ENNReal.ofReal (η / 8) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hε']
            rw [show 2 * (η / (16 * (u + 1))) * u = η / 8 * (u / (u + 1)) by field_simp; ring]
            have : u / (u + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            nlinarith
    have hφ₀meas : Measurable φ₀ := hφ₀cd.continuous.measurable
    calc ∫⁻ x, ‖h x - φ x‖ₑ ≤ ∫⁻ x, (‖h x - g₁ x‖ₑ + ‖g₁ x - φ₀ x‖ₑ) := by
          refine lintegral_mono fun x => ?_
          rw [hφx]
          have := enorm_add_le (h x - g₁ x) (g₁ x - φ₀ x)
          simpa using this
      _ = (∫⁻ x, ‖h x - g₁ x‖ₑ) + ∫⁻ x, ‖g₁ x - φ₀ x‖ₑ :=
          by
          have hm : Measurable (fun x => ‖h x - g₁ x‖ₑ) := (hh.sub hg₁cont.measurable).enorm
          exact lintegral_add_left hm _
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (η / 16) + ENNReal.ofReal 2 * ENNReal.ofReal (η / 8) +
            ENNReal.ofReal (η / 8) := add_le_add hI1 hI2
      _ = ENNReal.ofReal (η / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

lemma j02_eventually_gt {a η : ℕ → ℝ≥0∞} {y t : ℝ≥0∞} (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ n, y ≤ a n + η n) (ht : t < y) : ∀ᶠ n in atTop, t < a n := by
  have h1 : Tendsto (fun n => t + η n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add hη
  filter_upwards [h1.eventually_lt_const ht] with n hn
  exact lt_of_add_lt_add_right (hn.trans_le (h n))

lemma j02_rect_sum_ne_top (T : Finset ℚ) :
    (∑ t ∈ T, volume (parabolicRectangle (t : ℝ))) ≠ ∞ :=
  by
  apply ne_of_lt; rw [ENNReal.sum_lt_top]; intro t _; exact (j02_rect_compact (t : ℝ)).measure_lt_top

/-- The finite rational maximal operator is restricted weak type on all measurable
    `|h| ≤ 1_E`, given the bound on Schwartz inputs. -/
lemma j02_restricted {q C : ℝ} (hq : 0 < q) (hC : 0 < C) (hR : FiniteRationalRestricted q C)
    (T : Finset ℚ) (hT : ∀ t ∈ T, 0 < t) :
    RestrictedWeak (d := 2) (finiteRationalMaximal T) q C := by
  intro E h hE hEf hh hdom
  have hh1 : ∀ x, ‖h x‖ ≤ 1 := fun x => (hdom x).trans (by split_ifs <;> norm_num)
  have hint : Integrable h := by
    have : IntegrableOn h E := Measure.integrableOn_of_bounded hEf.ne hh.aestronglyMeasurable
      (M := 1) (ae_of_all _ fun x => hh1 x)
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp this
    intro x hx; by_contra hxE
    have := hdom x; simp only [hxE, ite_false] at this
    exact hx (norm_le_zero_iff.mp this)
  choose φ F hFm hFfin hFle hφdom hφint using fun n : ℕ =>
    j02_approx E hE hEf h hh hdom (η := 1 / ((n : ℝ) + 1)) (by positivity)
  set cT := ∑ t ∈ T, volume (parabolicRectangle (t : ℝ)) with hcT
  have hdiff : ∀ n x, finiteRationalMaximal T h x ≤ finiteRationalMaximal T (φ n) x +
      cT * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n x
    refine (j02_frm_diff T h (φ n) hint (φ n).integrable x).trans ?_
    gcongr
    exact hφint n
  have hreal : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hη : Tendsto (fun n : ℕ => cT * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hreal)
      (Or.inr (j02_rect_sum_ne_top T)) (a := cT)
    simpa using this
  unfold weakLpNorm
  refine iSup_le fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have htpos : (0 : ℝ) < t := by positivity
  set B := ENNReal.ofReal ((C / (t : ℝ)) ^ q) with hB
  have hset : volume {x | (t : ℝ≥0∞) < finiteRationalMaximal T h x} ≤ B * volume E := by
    set S : ℕ → Set Plane := fun N => ⋂ n ≥ N, {x | (t : ℝ≥0∞) < finiteRationalMaximal T (φ n) x}
      with hS
    have hsub : {x | (t : ℝ≥0∞) < finiteRationalMaximal T h x} ⊆ ⋃ N, S N := by
      intro x hx
      have hev := j02_eventually_gt hη (fun n => hdiff n x) hx
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun n hn => hN n hn⟩
    have hmono : Monotone S := by
      intro N M hNM x hx
      exact Set.mem_iInter₂.mpr fun n hn => Set.mem_iInter₂.mp hx n (hNM.trans hn)
    have hSN : ∀ N, volume (S N) ≤ B * volume E := by
      intro N
      have hlim : Tendsto (fun n : ℕ => B * (volume E + ENNReal.ofReal (1 / ((n : ℝ) + 1))))
          atTop (𝓝 (B * (volume E + 0))) :=
        ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
          (by simpa using ENNReal.tendsto_ofReal hreal)) (Or.inr ENNReal.ofReal_ne_top)
      rw [add_zero] at hlim
      refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      calc volume (S N) ≤ volume {x | (t : ℝ≥0∞) < finiteRationalMaximal T (φ n) x} :=
            measure_mono (Set.iInter₂_subset n hn)
        _ = volume {x | ENNReal.ofReal (t : ℝ) < finiteRationalMaximal T (φ n) x} := by
            rw [ENNReal.ofReal_coe_nnreal]
        _ ≤ B * volume (F n) := hR (F n) (φ n) (hFm n) (hFfin n) (hφdom n) T hT t htpos
        _ ≤ B * (volume E + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by gcongr; exact hFle n
    calc volume {x | (t : ℝ≥0∞) < finiteRationalMaximal T h x} ≤ volume (⋃ N, S N) :=
          measure_mono hsub
      _ = ⨆ N, volume (S N) := hmono.measure_iUnion
      _ ≤ B * volume E := iSup_le hSN
  calc (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) < finiteRationalMaximal T h x} ^ (1 / q)
      ≤ (t : ℝ≥0∞) * (B * volume E) ^ (1 / q) := by gcongr
    _ = ENNReal.ofReal C * volume E ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hB,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity : (0 : ℝ) ≤ 1 / q), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hq.ne', Real.rpow_one, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul htpos.le, mul_div_cancel₀ _ htpos.ne']

lemma j02_pow_le_of_root {X B : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (h : X ^ (1 / p) ≤ B) : X ≤ B ^ p := by
  calc X = (X ^ (1 / p)) ^ p := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ B ^ p := ENNReal.rpow_le_rpow h hp.le

/-- Fatou step: from bounded finite-support inputs to Schwartz inputs. -/
lemma j02_schwartz_frm {p C' : ℝ} (hp : 0 < p) (T : Finset ℚ)
    (hbfs : ∀ g : Plane → ℂ, BoundedFiniteSupport (d := 2) g →
      nonnegativeLpNorm volume p (finiteRationalMaximal T g) ≤
        ENNReal.ofReal C' * eLpNorm g (ENNReal.ofReal p) volume)
    (f : SchwartzMap Plane ℂ) :
    ∫⁻ x, finiteRationalMaximal T f x ^ p ≤
      (ENNReal.ofReal C' * eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  set fn : ℕ → Plane → ℂ := fun n => (Metric.ball (0 : Plane) n).indicator f with hfn
  have hfn_bfs : ∀ n, BoundedFiniteSupport (d := 2) (fn n) := by
    intro n
    refine ⟨f.continuous.measurable.indicator measurableSet_ball,
      ⟨‖f.toBoundedContinuousFunction‖, fun x => ?_⟩, ?_⟩
    · simp only [hfn]
      by_cases hx : x ∈ Metric.ball (0 : Plane) n
      · rw [Set.indicator_of_mem hx]
        have := f.toBoundedContinuousFunction.norm_coe_le_norm x
        simpa using this
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    · exact (measure_mono (Set.support_indicator_subset)).trans_lt measure_ball_lt_top
  have hf_int : Integrable f := f.integrable
  set cT := ∑ t ∈ T, volume (parabolicRectangle (t : ℝ)) with hcT
  have hconv : Tendsto (fun n => ∫⁻ x, ‖f x - fn n x‖ₑ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _x : Plane, 0 := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence (fun x => ‖f x‖ₑ) (fun n => ?_)
      (fun n => ae_of_all _ fun x => ?_) hf_int.2.ne (ae_of_all _ fun x => ?_)
    · exact (f.continuous.measurable.sub
        (f.continuous.measurable.indicator measurableSet_ball)).enorm
    · simp only [hfn]
      by_cases hx : x ∈ Metric.ball (0 : Plane) n
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hx : x ∈ Metric.ball (0 : Plane) n := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hN (by exact_mod_cast hn)
      simp only [hfn]; rw [Set.indicator_of_mem hx]; simp
  have hdiff : ∀ n x, finiteRationalMaximal T f x ≤ finiteRationalMaximal T (fn n) x +
      cT * ∫⁻ y, ‖f y - fn n y‖ₑ := fun n x =>
    j02_frm_diff T f (fn n) hf_int (j02_bfs_integrable _ (hfn_bfs n)) x
  have hη : Tendsto (fun n => cT * ∫⁻ y, ‖f y - fn n y‖ₑ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hconv (Or.inr (j02_rect_sum_ne_top T)) (a := cT)
    simpa using this
  have hpt : ∀ x, finiteRationalMaximal T f x ^ p ≤
      liminf (fun n => finiteRationalMaximal T (fn n) x ^ p) atTop := by
    intro x
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    have hb' : b ^ (1 / p) < finiteRationalMaximal T f x := by
      by_contra hcon
      push Not at hcon
      have := ENNReal.rpow_le_rpow hcon hp.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at this
      exact absurd hb (not_lt.mpr this)
    have hev := j02_eventually_gt hη (fun n => hdiff n x) hb'
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with n hn
    have := ENNReal.rpow_le_rpow hn.le hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at this
  have hfnbound : ∀ n, ∫⁻ x, finiteRationalMaximal T (fn n) x ^ p ≤
      (ENNReal.ofReal C' * eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
    intro n
    refine (j02_pow_le_of_root hp (hbfs _ (hfn_bfs n))).trans ?_
    gcongr
    exact eLpNorm_indicator_le _ measurableSet_ball.nullMeasurableSet
  calc ∫⁻ x, finiteRationalMaximal T f x ^ p
      ≤ ∫⁻ x, liminf (fun n => finiteRationalMaximal T (fn n) x ^ p) atTop := lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ x, finiteRationalMaximal T (fn n) x ^ p) atTop :=
        lintegral_liminf_le' fun n =>
          ((j02_frm_meas T _ (j02_bfs_integrable _ (hfn_bfs n))).pow_const p).aemeasurable
    _ ≤ _ := Filter.liminf_le_of_frequently_le (Frequently.of_forall hfnbound)
        (by isBoundedDefault)

/-- Restricted weak interpolation (application). Discharges the hypothesis
    `RestrictedInterpolation` of `parabolic_maximal_conditional`: restricted weak bounds for the finite
    rational parabolic maximal operators at `q₀ < p < q₁`, uniform over the
    finite rational sets, give the Schwartz maximal bound at `p`. -/
theorem restricted_interpolation_holds : RestrictedInterpolation := by
  intro p q₀ q₁ C₀ C₁ h0 h01 h1 hC₀ hC₁ hR₀ hR₁
  obtain ⟨C₂, hC₂, hJ⟩ := restricted_weak_interpolation_proof p q₀ q₁ h0 h01 h1
  refine ⟨C₂ * (C₀ + C₁), by positivity, ?_⟩
  intro f
  have hp : 0 < p := by linarith
  set Tn : ℕ → Finset ℚ := fun n =>
    ((Finset.range n).biUnion fun i => (Encodable.decode (α := ℚ) i).toFinset).filter
      (fun t => 0 < t) with hTn
  have hTpos : ∀ n, ∀ t ∈ Tn n, 0 < t := fun n t ht => (Finset.mem_filter.mp ht).2
  have hTmono : Monotone Tn := by
    intro n m hnm t ht
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp ht
    obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp h1'
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hnm), hit⟩, h2'⟩
  set B := ENNReal.ofReal (C₂ * (C₀ + C₁)) * eLpNorm f (ENNReal.ofReal p) volume with hB
  have hbound : ∀ n, ∫⁻ x, finiteRationalMaximal (Tn n) f x ^ p ≤ B ^ p := fun n =>
    j02_schwartz_frm hp (Tn n) (fun g hg => hJ 2 (finiteRationalMaximal (Tn n)) C₀ C₁
      (j02_frm_sublinear _) hC₀.le hC₁.le
      (j02_restricted (by linarith) hC₀ hR₀ (Tn n) (hTpos n))
      (j02_restricted (by linarith) hC₁ hR₁ (Tn n) (hTpos n)) g hg) f
  have hsup : ∀ x, parabolicMaximal f x = ⨆ n, finiteRationalMaximal (Tn n) f x := by
    intro x
    rw [(rational_sup_eq_parabolic_sup f).2.1 x]
    apply le_antisymm
    · refine iSup₂_le fun t ht => ?_
      refine le_iSup_of_le (Encodable.encode t + 1) ?_
      have hmem : t ∈ Tn (Encodable.encode t + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Encodable.encode t,
          Finset.mem_range.mpr (Nat.lt_succ_self _), by simp [Encodable.encodek]⟩, ht⟩
      exact le_iSup₂_of_le (f := fun (s : ℚ) (_ : s ∈ Tn (Encodable.encode t + 1)) =>
        ENNReal.ofReal ‖parabolicPartial (s : ℝ) f x‖) t hmem le_rfl
    · refine iSup_le fun n => iSup₂_le fun t ht => ?_
      exact le_iSup₂_of_le (f := fun (s : ℚ) (_ : 0 < s) =>
        ENNReal.ofReal ‖parabolicPartial (s : ℝ) f x‖) t (hTpos n t ht) le_rfl
  have hmeas : ∀ n, Measurable (finiteRationalMaximal (Tn n) f) := fun n =>
    j02_frm_meas _ _ f.integrable
  have hmon : ∀ x, Monotone fun n => finiteRationalMaximal (Tn n) f x := by
    intro x n m hnm
    unfold finiteRationalMaximal
    exact biSup_mono fun t ht => hTmono hnm ht
  have hint : ∫⁻ x, parabolicMaximal f x ^ p ≤ B ^ p := by
    calc ∫⁻ x, parabolicMaximal f x ^ p
        = ∫⁻ x, ⨆ n, finiteRationalMaximal (Tn n) f x ^ p := by
          congr 1; funext x
          rw [hsup x]
          exact Monotone.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
            (ENNReal.monotone_rpow_of_nonneg hp.le) (by simp [ENNReal.zero_rpow_of_pos hp])
      _ = ⨆ n, ∫⁻ x, finiteRationalMaximal (Tn n) f x ^ p :=
          lintegral_iSup' (fun n => ((hmeas n).pow_const p).aemeasurable)
            (ae_of_all _ fun x n m hnm => ENNReal.rpow_le_rpow (hmon x hnm) hp.le)
      _ ≤ B ^ p := iSup_le hbound
  unfold nonnegativeLpNorm
  calc (∫⁻ x, parabolicMaximal f x ^ p) ^ (1 / p) ≤ (B ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-! ## Weak one and strong two give all scalar CZ bounds -/

lemma j03_tail_point (s : ℝ) (hs : 0 < s) (m : ℝ≥0∞) (hm0 : m ≠ 0) (hmt : m ≠ ⊤) :
    ∫⁻ t in Ioi (0:ℝ), {t : ℝ | m ≤ ENNReal.ofReal t}.indicator
      (fun t => ENNReal.ofReal (s * t ^ (-s - 1))) t = m ^ (-s) := by
  have hS : MeasurableSet {t : ℝ | m ≤ ENNReal.ofReal t} :=
    ENNReal.measurable_ofReal measurableSet_Ici
  have hc : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  rw [lintegral_indicator hS, Measure.restrict_restrict hS]
  have e : {t : ℝ | m ≤ ENNReal.ofReal t} ∩ Ioi 0 = Ici m.toReal := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    conv_lhs => rw [← ENNReal.ofReal_toReal hmt]
    change ENNReal.ofReal m.toReal ≤ ENNReal.ofReal t ∧ 0 < t ↔ _
    constructor
    · rintro ⟨h1, h2⟩; exact (ENNReal.ofReal_le_ofReal_iff h2.le).mp h1
    · intro h; exact ⟨ENNReal.ofReal_le_ofReal h, hc.trans_le h⟩
  rw [e, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hint : IntegrableOn (fun t : ℝ => s * t ^ (-s - 1)) (Ioi m.toReal) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul s
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      mul_nonneg hs.le (Real.rpow_nonneg (hc.trans ht).le _)))]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc]
  have e2 : -s - 1 + 1 = -s := by ring
  rw [e2]
  conv_rhs => rw [← ENNReal.ofReal_toReal hmt]
  rw [ENNReal.ofReal_rpow_of_pos hc]
  congr 1
  field_simp

lemma j03_key2 (p t : ℝ) (hp : 1 < p) (hp2 : p < 2) (ht : 0 < t) :
    ENNReal.ofReal (p * t ^ (p - 1)) * ((ENNReal.ofReal t)⁻¹) ^ 2 =
      ENNReal.ofReal (p / (2 - p)) * ENNReal.ofReal ((2 - p) * t ^ (-(2 - p) - 1)) := by
  have hp1 : 0 < 2 - p := by linarith
  rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : t ^ (p - 1) = t ^ (-(2 - p) - 1) * t ^ (2:ℝ) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [this, Real.rpow_two]
  field_simp

lemma j03_swap {d : ℕ} (Φ : ℝ × X d → ℝ≥0∞) (hΦ : Measurable Φ) (k : ℝ → ℝ≥0∞)
    (hk : Measurable k) :
    ∫⁻ t in Ioi (0:ℝ), k t * ∫⁻ x, Φ (t, x) = ∫⁻ x, ∫⁻ t in Ioi (0:ℝ), k t * Φ (t, x) := by
  have h1 : ∀ t, k t * ∫⁻ x, Φ (t, x) = ∫⁻ x, k t * Φ (t, x) := fun t =>
    (lintegral_const_mul _ (hΦ.comp (measurable_const.prodMk measurable_id))).symm
  simp_rw [h1]
  exact lintegral_lintegral_swap ((hk.comp measurable_fst).mul hΦ).aemeasurable

lemma j03_rpow_mul (x : ℝ≥0∞) (p : ℝ) (hp : 1 < p) : x * x ^ (p - 1) = x ^ p := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
  rcases eq_or_ne x ⊤ with rfl | ht
  · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_rpow_of_pos (by linarith),
      ENNReal.top_mul_top]
  have := ENNReal.rpow_add 1 (p - 1) h0 ht
  rw [ENNReal.rpow_one] at this
  rw [← this]; congr 1; ring

lemma j03_rpow_mul2 (x : ℝ≥0∞) (p : ℝ) (h0 : x ≠ 0) (ht : x ≠ ⊤) :
    x ^ 2 * x ^ (-(2 - p)) = x ^ p := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ h0 ht]; congr 1; push_cast; ring

/-- Marcinkiewicz between weak `(1,1)` and strong `(2,2)`, in layer-cake form. -/
lemma j03_marc {d : ℕ} (F G : X d → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G)
    (c1 c2 : ℝ≥0∞) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (h : ∀ t : ℝ, 0 < t → volume {x | ENNReal.ofReal t < F x} ≤
      c1 * (ENNReal.ofReal t)⁻¹ * (∫⁻ x, {x | ENNReal.ofReal t < G x}.indicator G x) +
      c2 * ((ENNReal.ofReal t)⁻¹) ^ 2 *
        (∫⁻ x, {x | G x ≤ ENNReal.ofReal t}.indicator (fun x => G x ^ 2) x)) :
    ∫⁻ x, F x ^ p ≤
      (c1 * ENNReal.ofReal (p / (p - 1)) + c2 * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, G x ^ p := by
  rw [m01_layer volume F hF p (by linarith)]
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (p * t ^ (p - 1)) with hw_def
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hinv : Measurable fun t : ℝ => (ENNReal.ofReal t)⁻¹ :=
    ENNReal.measurable_ofReal.inv
  set Φ1 : ℝ × X d → ℝ≥0∞ :=
    {q : ℝ × X d | ENNReal.ofReal q.1 < G q.2}.indicator (fun q => G q.2) with hΦ1
  set Φ2 : ℝ × X d → ℝ≥0∞ :=
    {q : ℝ × X d | G q.2 ≤ ENNReal.ofReal q.1}.indicator (fun q => G q.2 ^ 2) with hΦ2
  have hΦ1m : Measurable Φ1 := (hG.comp measurable_snd).indicator
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hG.comp measurable_snd))
  have hΦ2m : Measurable Φ2 := ((hG.comp measurable_snd).pow_const 2).indicator
    (measurableSet_le (hG.comp measurable_snd) (ENNReal.measurable_ofReal.comp measurable_fst))
  have hJ1 : ∀ t, ∫⁻ x, {x | ENNReal.ofReal t < G x}.indicator G x = ∫⁻ x, Φ1 (t, x) := fun t => rfl
  have hJ2 : ∀ t, ∫⁻ x, {x | G x ≤ ENNReal.ofReal t}.indicator (fun x => G x ^ 2) x =
      ∫⁻ x, Φ2 (t, x) := fun t => rfl
  have hJ1m : Measurable fun t => ∫⁻ x, Φ1 (t, x) := hΦ1m.lintegral_prod_right'
  have hJ2m : Measurable fun t => ∫⁻ x, Φ2 (t, x) := hΦ2m.lintegral_prod_right'
  set k1 : ℝ → ℝ≥0∞ := fun t => w t * (ENNReal.ofReal t)⁻¹ with hk1
  set k2 : ℝ → ℝ≥0∞ := fun t => w t * ((ENNReal.ofReal t)⁻¹) ^ 2 with hk2
  have hk1m : Measurable k1 := hw.mul hinv
  have hk2m : Measurable k2 := hw.mul (hinv.pow_const 2)
  -- inner integrals
  have hin1 : ∀ x, ∫⁻ t in Ioi (0:ℝ), k1 t * Φ1 (t, x) = ENNReal.ofReal (p / (p - 1)) * G x ^ p := by
    intro x
    have e : ∀ t ∈ Ioi (0:ℝ), k1 t * Φ1 (t, x) = G x * ENNReal.ofReal (p / (p - 1)) *
        {t : ℝ | ENNReal.ofReal t < G x}.indicator
          (fun t => ENNReal.ofReal ((p - 1) * t ^ (p - 1 - 1))) t := by
      intro t ht
      simp only [hk1, hw_def, hΦ1, Set.indicator, Set.mem_ofPred_eq]
      split_ifs
      · rw [m01_key_identity p t hp ht]; ring
      · simp
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul]
    · rw [m01_layer_point (p - 1) (by linarith), mul_comm (G x), mul_assoc, j03_rpow_mul _ p hp]
    · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator
        (ENNReal.measurable_ofReal measurableSet_Iio)
  have hin2 : ∀ x, ∫⁻ t in Ioi (0:ℝ), k2 t * Φ2 (t, x) ≤ ENNReal.ofReal (p / (2 - p)) * G x ^ p := by
    intro x
    have e : ∀ t ∈ Ioi (0:ℝ), k2 t * Φ2 (t, x) = G x ^ 2 * ENNReal.ofReal (p / (2 - p)) *
        {t : ℝ | G x ≤ ENNReal.ofReal t}.indicator
          (fun t => ENNReal.ofReal ((2 - p) * t ^ (-(2 - p) - 1))) t := by
      intro t ht
      simp only [hk2, hw_def, hΦ2, Set.indicator, Set.mem_ofPred_eq]
      split_ifs
      · rw [j03_key2 p t hp hp2 ht]; ring
      · simp
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul]
    · rcases eq_or_ne (G x) 0 with h0 | h0
      · rw [h0]; simp
      rcases eq_or_ne (G x) ⊤ with ht | ht
      · rw [ht, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top (by
          simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos (by linarith) (by linarith))]
        exact le_top
      rw [j03_tail_point (2 - p) (by linarith) _ h0 ht]
      rw [mul_comm (G x ^ 2), mul_assoc, j03_rpow_mul2 _ p h0 ht]
    · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator
        (ENNReal.measurable_ofReal measurableSet_Ici)
  calc ∫⁻ t in Ioi (0:ℝ), w t * volume {x | ENNReal.ofReal t < F x}
      ≤ ∫⁻ t in Ioi (0:ℝ), (c1 * (k1 t * (∫⁻ x, Φ1 (t, x))) + c2 * (k2 t * ∫⁻ x, Φ2 (t, x))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        refine (mul_le_mul' le_rfl (h t ht)).trans (le_of_eq ?_)
        rw [hJ1, hJ2]; simp only [hk1, hk2]; ring
    _ = c1 * (∫⁻ t in Ioi (0:ℝ), k1 t * ∫⁻ x, Φ1 (t, x)) +
          c2 * ∫⁻ t in Ioi (0:ℝ), k2 t * ∫⁻ x, Φ2 (t, x) := by
        have m1 : Measurable (fun t => k1 t * ∫⁻ x, Φ1 (t, x)) := hk1m.mul hJ1m
        have m2 : Measurable (fun t => k2 t * ∫⁻ x, Φ2 (t, x)) := hk2m.mul hJ2m
        have m1' : Measurable (fun t => c1 * (k1 t * ∫⁻ x, Φ1 (t, x))) := m1.const_mul c1
        rw [lintegral_add_left m1', lintegral_const_mul _ m1,
          lintegral_const_mul _ m2]
    _ = c1 * (∫⁻ x, ∫⁻ t in Ioi (0:ℝ), k1 t * Φ1 (t, x)) +
          c2 * ∫⁻ x, ∫⁻ t in Ioi (0:ℝ), k2 t * Φ2 (t, x) := by
        rw [j03_swap Φ1 hΦ1m k1 hk1m, j03_swap Φ2 hΦ2m k2 hk2m]
    _ ≤ c1 * (∫⁻ x, ENNReal.ofReal (p / (p - 1)) * G x ^ p) +
          c2 * ∫⁻ x, ENNReal.ofReal (p / (2 - p)) * G x ^ p := by
        gcongr with x x
        · exact le_of_eq (hin1 x)
        · exact hin2 x
    _ = _ := by
        rw [lintegral_const_mul _ (hG.pow_const p), lintegral_const_mul _ (hG.pow_const p)]
        ring

lemma j03_alg2 (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t) (Y : ℝ≥0∞) :
    ENNReal.ofReal s * Y / ENNReal.ofReal (t / 2) ^ 2 =
      ENNReal.ofReal (4 * s) * ((ENNReal.ofReal t)⁻¹) ^ 2 * Y := by
  rw [div_eq_mul_inv, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos ht,
    ← ENNReal.ofReal_pow (by positivity), mul_right_comm, ← ENNReal.ofReal_mul hs,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

lemma j03_alg1 (s t : ℝ) (ht : 0 < t) (Y : ℝ≥0∞) :
    ENNReal.ofReal (s / (t / 2)) * Y = ENNReal.ofReal (2 * s) * (ENNReal.ofReal t)⁻¹ * Y := by
  by_cases hs : 0 ≤ s
  · rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp
  · push Not at hs
    rw [ENNReal.ofReal_of_nonpos (by
      exact (div_neg_of_neg_of_pos hs (by positivity)).le), ENNReal.ofReal_of_nonpos (by linarith)]
    simp

/-- The case `1 < p < 2` for strongly measurable inputs. -/
lemma j03_low_meas {d : ℕ} (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (T : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)))
    (K : X d → X d → ℂ) (A B : ℝ) (hB : ‖T‖ ≤ B) (hA : 0 ≤ A)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hrep : KernelRepresents T K) (hH : HormanderInput ((d : ℝ) + 1) A K)
    (f : X d → ℂ) (hfm : StronglyMeasurable f) (hf2 : MemLp f 2 volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ x, ‖(T (asL2 f) : X d → ℂ) x‖ₑ ^ p ≤
      (ENNReal.ofReal (2 * (m03C d * (1 + A + B ^ 2))) * ENNReal.ofReal (p / (p - 1)) +
        ENNReal.ofReal (4 * B ^ 2) * ENNReal.ofReal (p / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hB0 : 0 ≤ B := (norm_nonneg T).trans hB
  set G : X d → ℝ≥0∞ := fun x => ‖f x‖ₑ with hG
  have hGm : Measurable G := hfm.measurable.enorm
  have hFm : Measurable fun x => ‖(T (asL2 f) : X d → ℂ) x‖ₑ :=
    (Lp.stronglyMeasurable _).measurable.enorm
  refine j03_marc _ G hFm hGm _ _ p hp hp2 fun t ht => ?_
  set s : Set (X d) := {x | ENNReal.ofReal t < G x} with hs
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
  have hw := m03_weak T K A B hB hA hK hrep hH f1 hf1_2 hf1_1 (t / 2) (by positivity)
  have hst : ENNReal.ofReal (t / 2) ^ 2 *
      volume {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : X d → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (B ^ 2) * ∫⁻ x, ‖f2 x‖ₑ ^ 2 := by
    refine (m03_cheb2 (T (asL2 f2)) _).trans ?_
    have h1 : ‖T (asL2 f2)‖ₑ ≤ ENNReal.ofReal B * eLpNorm f2 2 volume := by
      rw [← m03_enorm_asL2 hf2_2]; exact m03_op_enorm T hB _
    have h2 := m03_sq_eLpNorm (μ := volume) hf2_2.aestronglyMeasurable
    simp only [ENNReal.rpow_two] at h2
    calc ‖T (asL2 f2)‖ₑ ^ 2 ≤ (ENNReal.ofReal B * eLpNorm f2 2 volume) ^ 2 := by gcongr
      _ = ENNReal.ofReal (B ^ 2) * ∫⁻ x, ‖f2 x‖ₑ ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_pow hB0, h2]
  have hst' : volume {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : X d → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (4 * B ^ 2) * ((ENNReal.ofReal t)⁻¹) ^ 2 *
        ∫⁻ x, {x | G x ≤ ENNReal.ofReal t}.indicator (fun x => G x ^ 2) x := by
    have hne : ENNReal.ofReal (t / 2) ^ 2 ≠ 0 := by simp; positivity
    rw [← j03_alg2 _ t (sq_nonneg B) ht, ENNReal.le_div_iff_mul_le (Or.inl hne)
      (Or.inl (by simp)), mul_comm]
    refine hst.trans (le_of_eq ?_)
    congr 2; funext x
    simp only [hf2def, hG, Set.indicator, Set.mem_compl_iff, hs, Set.mem_ofPred_eq, not_lt]
    split_ifs <;> simp
  have hw' : volume {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f1) : X d → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (2 * (m03C d * (1 + A + B ^ 2))) * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x, {x | ENNReal.ofReal t < G x}.indicator G x := by
    refine hw.trans (le_of_eq ?_)
    rw [j03_alg1 _ t ht]
    congr 1; congr 1; funext x
    simp only [hf1, hG, enorm_indicator_eq_indicator_enorm, hs]
  have hincl : {x | ENNReal.ofReal t < ‖(T (asL2 f) : X d → ℂ) x‖ₑ} ≤ᵐ[volume]
      ({x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f1) : X d → ℂ) x‖ₑ} ∪
        {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : X d → ℂ) x‖ₑ} : Set (X d)) := by
    filter_upwards [Lp.coeFn_add (T (asL2 f1)) (T (asL2 f2))] with x hx
    intro hxa
    change ENNReal.ofReal t < ‖(T (asL2 f) : X d → ℂ) x‖ₑ at hxa
    rw [hsplit, map_add, hx, Pi.add_apply] at hxa
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    have a1 : ‖(T (asL2 f1) : X d → ℂ) x‖ₑ ≤ ENNReal.ofReal (t / 2) := not_lt.mp hn.1
    have a2 : ‖(T (asL2 f2) : X d → ℂ) x‖ₑ ≤ ENNReal.ofReal (t / 2) := not_lt.mp hn.2
    have := (enorm_add_le _ _).trans (add_le_add a1 a2)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
    exact absurd hxa (not_lt.mpr this)
  calc volume {x | ENNReal.ofReal t < ‖(T (asL2 f) : X d → ℂ) x‖ₑ}
      ≤ volume ({x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f1) : X d → ℂ) x‖ₑ} ∪
        {x | ENNReal.ofReal (t / 2) < ‖(T (asL2 f2) : X d → ℂ) x‖ₑ}) := measure_mono_ae hincl
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hw' hst')

lemma j03_eLpNorm_eq {d : ℕ} {g : X d → ℂ} (hg : AEStronglyMeasurable g volume) {p : ℝ}
    (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) volume = (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le]

/-- The case `1 < p < 2`. -/
lemma j03_low {d : ℕ} (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    ∃ C > (0 : ℝ), ∀ (T : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)))
      (K : X d → X d → ℂ) (A B : ℝ), ‖T‖ ≤ B → 0 ≤ A →
      StronglyMeasurable (Function.uncurry K) → KernelRepresents T K →
      HormanderInput ((d : ℝ) + 1) A K →
      ∀ f : X d → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (T (asL2 f) : X d → ℂ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * (1 + A + B ^ 2)) * eLpNorm f (ENNReal.ofReal p) volume := by
  set Kp : ℝ := 2 * m03C d * (p / (p - 1)) + 4 * (p / (2 - p)) with hKp
  have hp1 : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  have hKp0 : 0 ≤ Kp := by have := m03C_pos d; positivity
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
  have hmain := j03_low_meas p hp hp2 T K A B hB hA hK hrep hH f' hf'm hf'2 hf'p
  set X1 := 1 + A + B ^ 2 with hX1
  have hX1 : 1 ≤ X1 := by nlinarith [sq_nonneg B]
  have hc : ENNReal.ofReal (2 * (m03C d * X1)) * ENNReal.ofReal (p / (p - 1)) +
      ENNReal.ofReal (4 * B ^ 2) * ENNReal.ofReal (p / (2 - p)) ≤ ENNReal.ofReal (Kp * X1) := by
    have := m03C_pos d
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hKp]
    have h1 : 4 * B ^ 2 * (p / (2 - p)) ≤ 4 * X1 * (p / (2 - p)) := by
      gcongr; nlinarith
    nlinarith
  rw [j03_eLpNorm_eq (Lp.aestronglyMeasurable _) (by linarith),
    j03_eLpNorm_eq hf'm.aestronglyMeasurable (by linarith)]
  calc (∫⁻ x, ‖(T (asL2 f') : X d → ℂ) x‖ₑ ^ p) ^ (1 / p)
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

lemma j03_rpow_real (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) : a ^ (s - 1) * a = a ^ s := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h, Real.zero_rpow hs.ne', mul_zero]
  · rw [Real.rpow_sub_one h.ne']; field_simp

lemma j03_rpow_real2 (a p : ℝ) (ha : 0 ≤ a) (hp : 2 < p) : a ^ (p - 2) * a ^ 2 = a ^ p := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_natCast, ← Real.rpow_add h]; congr 1; push_cast; ring

lemma j03_inner {d : ℕ} (u v : Lp ℂ 2 (volume : Measure (X d))) :
    inner ℂ u v = ∫ x, conj ((u : X d → ℂ) x) * (v : X d → ℂ) x := by
  rw [MeasureTheory.L2.inner_def]
  congr 1; funext x; exact RCLike.inner_apply' _ _

lemma j03_pair {d : ℕ} (T : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)))
    (f G : X d → ℂ) (hf2 : MemLp f 2 volume) (hG2 : MemLp G 2 volume) :
    ∫ x, conj (G x) * (T (asL2 f) : X d → ℂ) x =
      ∫ x, conj (((T†) (asL2 G) : X d → ℂ) x) * f x := by
  have h1 : ∫ x, conj (G x) * (T (asL2 f) : X d → ℂ) x = inner ℂ (asL2 G) (T (asL2 f)) := by
    rw [j03_inner]
    refine integral_congr_ae ?_
    filter_upwards [m03_coe_asL2 hG2] with x hx
    rw [hx]
  have h2 : inner ℂ ((T†) (asL2 G)) (asL2 f) =
      ∫ x, conj (((T†) (asL2 G) : X d → ℂ) x) * f x := by
    rw [j03_inner]
    refine integral_congr_ae ?_
    filter_upwards [m03_coe_asL2 hf2] with x hx
    rw [hx]
  rw [h1, ← h2, ContinuousLinearMap.adjoint_inner_left]

lemma j03_enorm_conj_mul (z w : ℂ) : ‖conj z * w‖ₑ = ‖z‖ₑ * ‖w‖ₑ := by
  rw [enorm_mul, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]

/-- The case `p > 2`, by duality from the case `p' < 2` for the adjoint. -/
lemma j03_high {d : ℕ} (p : ℝ) (hp : 2 < p) (Cq : ℝ)
    (hlow : ∀ (T : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)))
      (K : X d → X d → ℂ) (A B : ℝ), ‖T‖ ≤ B → 0 ≤ A →
      StronglyMeasurable (Function.uncurry K) → KernelRepresents T K →
      HormanderInput ((d : ℝ) + 1) A K →
      ∀ f : X d → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal (p / (p - 1))) volume →
        eLpNorm (T (asL2 f) : X d → ℂ) (ENNReal.ofReal (p / (p - 1))) volume ≤
          ENNReal.ofReal (Cq * (1 + A + B ^ 2)) *
            eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume)
    (T : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)))
    (K' : X d → X d → ℂ) (A B : ℝ) (hB : ‖T‖ ≤ B) (hA : 0 ≤ A)
    (hK' : StronglyMeasurable (Function.uncurry K')) (hrep' : KernelRepresents (T†) K')
    (hH' : HormanderInput ((d : ℝ) + 1) A K')
    (f : X d → ℂ) (hf2 : MemLp f 2 volume) :
    eLpNorm (T (asL2 f) : X d → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Cq * (1 + A + B ^ 2)) * eLpNorm f (ENNReal.ofReal p) volume := by
  set q := p / (p - 1) with hq
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hqp : q.HolderConjugate p := hpq.symm
  have hq0 : 0 < q := hqp.pos
  have hpq_mul : (p - 1) * q = p := by rw [hq]; field_simp
  generalize hu : T (asL2 f) = u
  have hUm : StronglyMeasurable (u : X d → ℂ) := Lp.stronglyMeasurable u
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (Cq * (1 + A + B ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Ff, hFf⟩ : ∃ F, F = eLpNorm f (ENNReal.ofReal p) volume := ⟨_, rfl⟩
  rw [← hc, ← hFf]
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set (X d), E = fun N : ℕ =>
    {x | ‖(u : X d → ℂ) x‖ ≤ (N : ℝ)} ∩ Metric.closedBall (0 : X d) (N : ℝ) := ⟨_, rfl⟩
  have hEm : ∀ N, MeasurableSet (E N) := fun N => hE ▸
    (measurableSet_le hUm.measurable.norm measurable_const).inter
      Metric.isClosed_closedBall.measurableSet
  have hclaim : ∀ N : ℕ, ∫⁻ x in E N, ‖(u : X d → ℂ) x‖ₑ ^ p ≤ (c * Ff) ^ p := by
    intro N
    have hEN := hEm N
    have hmemE : ∀ x, x ∈ E N ↔ ‖(u : X d → ℂ) x‖ ≤ N ∧ x ∈ Metric.closedBall (0 : X d) N := by
      intro x; rw [hE]; rfl
    obtain ⟨G, hG⟩ : ∃ G : X d → ℂ, G = (E N).indicator
        (fun x => ((‖(u : X d → ℂ) x‖ ^ (p - 2) : ℝ) : ℂ) * (u : X d → ℂ) x) := ⟨_, rfl⟩
    have hGin : ∀ x ∈ E N, G x = ((‖(u : X d → ℂ) x‖ ^ (p - 2) : ℝ) : ℂ) * (u : X d → ℂ) x :=
      fun x hx => by rw [hG, indicator_of_mem hx]
    have hGout : ∀ x, x ∉ E N → G x = 0 := fun x hx => by rw [hG, indicator_of_notMem hx]
    have hGm : Measurable G := by
      rw [hG]
      exact ((Complex.measurable_ofReal.comp (hUm.measurable.norm.pow_const _)).mul
        hUm.measurable).indicator hEN
    have hGnorm : ∀ x ∈ E N, ‖G x‖ = ‖(u : X d → ℂ) x‖ ^ (p - 1) := by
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
    have hGsupp : ∀ y, y ∉ Metric.closedBall (0 : X d) N → G y = 0 :=
      fun y hy => hGout y (fun h => hy ((hmemE y).mp h).2)
    have hG2 : MemLp G 2 volume :=
      m03_memLp_of_bdd hGm hGbd (isCompact_closedBall 0 _) hGsupp 2
    have hGq : MemLp G (ENNReal.ofReal q) volume :=
      m03_memLp_of_bdd hGm hGbd (isCompact_closedBall 0 _) hGsupp _
    -- the pairing
    obtain ⟨s, hs⟩ : ∃ s : X d → ℝ, s = (E N).indicator (fun x => ‖(u : X d → ℂ) x‖ ^ p) :=
      ⟨_, rfl⟩
    have hs0 : ∀ x, 0 ≤ s x := fun x => by
      rw [hs]; exact indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) x
    have hheq : ∀ x, conj (G x) * (u : X d → ℂ) x = (s x : ℂ) := by
      intro x
      by_cases hx : x ∈ E N
      · rw [hGin x hx, hs, indicator_of_mem hx, map_mul, Complex.conj_ofReal, mul_assoc,
          Complex.conj_mul', ← j03_rpow_real2 _ p (norm_nonneg _) hp]
        push_cast; ring
      · rw [hGout x hx, hs, indicator_of_notMem hx]; simp
    have hhm : Measurable fun x => conj (G x) * (u : X d → ℂ) x :=
      (Complex.continuous_conj.measurable.comp hGm).mul hUm.measurable
    have hhint : Integrable (fun x => conj (G x) * (u : X d → ℂ) x) volume := by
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
    have hJeq : ∫⁻ x in E N, ‖(u : X d → ℂ) x‖ₑ ^ p =
        ‖∫ x, conj (G x) * (u : X d → ℂ) x‖ₑ := by
      rw [integral_congr_ae (Eventually.of_forall hheq), integral_complex_ofReal,
        ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hs0),
        ofReal_integral_eq_lintegral_ofReal hsint (Eventually.of_forall hs0),
        ← lintegral_indicator hEN]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ E N
      · rw [hs, indicator_of_mem hx, indicator_of_mem hx,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
      · rw [hs, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
    have hinner : ∫ x, conj (G x) * (u : X d → ℂ) x =
        ∫ x, conj (((T†) (asL2 G) : X d → ℂ) x) * f x := by
      rw [← hu]; exact j03_pair T f G hf2 hG2
    -- Hölder and the adjoint bound
    have hV := hlow (T†) K' A B (by rw [LinearIsometryEquiv.norm_map]; exact hB) hA hK' hrep'
      hH' G hG2 hGq
    have hGnormq : eLpNorm G (ENNReal.ofReal q) volume =
        (∫⁻ x in E N, ‖(u : X d → ℂ) x‖ₑ ^ p) ^ (1 / q) := by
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
    generalize hJ : ∫⁻ x in E N, ‖(u : X d → ℂ) x‖ₑ ^ p = J at hJeq hV
    have hJle : J ≤ c * J ^ (1 / q) * Ff := by
      have hJ2 : J = ‖∫ x, conj ((V : X d → ℂ) x) * f x‖ₑ := by rw [hJeq, hinner]
      refine (le_of_eq hJ2).trans ((enorm_integral_le_lintegral_enorm _).trans ?_)
      have e : ∀ x, ‖conj ((V : X d → ℂ) x) * f x‖ₑ =
          ((fun x => ‖(V : X d → ℂ) x‖ₑ) * fun x => ‖f x‖ₑ) x := fun x =>
        j03_enorm_conj_mul _ _
      simp_rw [e]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp
        (Lp.aestronglyMeasurable _).enorm hf2.aestronglyMeasurable.enorm).trans ?_
      rw [← j03_eLpNorm_eq (Lp.aestronglyMeasurable _) hq0,
        ← j03_eLpNorm_eq hf2.aestronglyMeasurable (by linarith), ← hFf]
      rw [hc]
      exact mul_le_mul' hV le_rfl
    have hJtop : J ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal N ^ p * volume (Metric.closedBall (0 : X d) N))
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
          measure_closedBall_lt_top.ne) ?_
      rw [← hJ]
      calc ∫⁻ x in E N, ‖(u : X d → ℂ) x‖ₑ ^ p ≤ ∫⁻ _x in E N, ENNReal.ofReal N ^ p := by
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
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖(u : X d → ℂ) x‖ ‖x‖)
    exact Set.mem_iUnion.mpr ⟨N, (le_max_left _ _).trans hN,
      mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hN)⟩
  have hdens : Measurable fun x => ‖(u : X d → ℂ) x‖ₑ ^ p := hUm.measurable.enorm.pow_const p
  have htot : ∫⁻ x, ‖(u : X d → ℂ) x‖ₑ ^ p ≤ (c * Ff) ^ p := by
    have h1 : ∫⁻ x, ‖(u : X d → ℂ) x‖ₑ ^ p =
        volume.withDensity (fun x => ‖(u : X d → ℂ) x‖ₑ ^ p) (⋃ N, E N) := by
      rw [hEuniv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, hEmono.measure_iUnion]
    refine iSup_le fun N => ?_
    rw [withDensity_apply _ (hEm N)]
    exact hclaim N
  rw [j03_eLpNorm_eq hUm.aestronglyMeasurable (by linarith)]
  calc (∫⁻ x, ‖(u : X d → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤ ((c * Ff) ^ p) ^ (1 / p) := by gcongr
    _ = c * Ff := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]

end RectangleFourierSum.Internal.Maximal
