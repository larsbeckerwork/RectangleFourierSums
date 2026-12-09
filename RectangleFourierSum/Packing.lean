module

public import RectangleFourierSum.Fibers
public import RectangleFourierSum.MaximalCore

@[expose] public section
/-! # Packing estimates

Packing estimates for the coefficients of a tile collection, including local packing
of bad coefficients and the strong-maximal-function majorants. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

lemma v01_realSign_pos {v : ℝ} (hv : 0 < v) : realSign v = 1 := by simp [realSign, hv]

lemma v01_realSign_neg {v : ℝ} (hv : v < 0) : realSign v = -1 := by
  simp [realSign, hv, not_lt.2 hv.le]

lemma v01_realSign_zero : realSign 0 = 0 := by simp [realSign]

/-- `sgn(v) f(v)` is smooth when `f` is smooth and vanishes near `0`. -/
lemma v01_sign_mul_contDiff {f : ℝ → ℂ} {r : ℕ} (hf : ContDiff ℝ r f) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ v, |v| < δ → f v = 0) : ContDiff ℝ r (fun v ↦ (realSign v : ℂ) * f v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : (fun v ↦ (realSign v : ℂ) * f v) =ᶠ[𝓝 x] fun v ↦ -f v := by
      filter_upwards [Iio_mem_nhds hx] with v hv
      rw [v01_realSign_neg hv]; simp
    exact hf.neg.contDiffAt.congr_of_eventuallyEq this
  · have : (fun v ↦ (realSign v : ℂ) * f v) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with v hv
      rw [h0 v (abs_lt.2 hv)]; simp
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have : (fun v ↦ (realSign v : ℂ) * f v) =ᶠ[𝓝 x] fun v ↦ f v := by
      filter_upwards [Ioi_mem_nhds hx] with v hv
      rw [v01_realSign_pos hv]; simp
    exact hf.contDiffAt.congr_of_eventuallyEq this

lemma v01_rhs (χ : ℝ → ℂ) (u : ℝ) :
    ((realSign (u+1) : ℂ) * (1 - χ (u+1)) - (realSign (u-1) : ℂ) * (1 - χ (u-1))) / 2 +
      ((-(Real.pi:ℂ)*Complex.I*(realSign (u-1):ℂ)*χ (u-1)) -
        (-(Real.pi:ℂ)*Complex.I*(realSign (u+1):ℂ)*χ (u+1))) / (2*(Real.pi:ℂ)*Complex.I) =
      ((realSign (u+1) : ℂ) - realSign (u-1)) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  field_simp
  ring

/-- A smooth remainder for the interval multiplier. The endpoint identity is a.e.; the smooth remainder equals 1/2 near both endpoints. -/
theorem interval_multiplier_smooth_remainder (χ : ℝ → ℂ)
    (hχ : smoothCompact χ (Ioo (-1/4:ℝ) (1/4)))
    (hχ1 : ∃ δ > 0, ∀ u, |u| < δ → χ u = 1) :
    ∃ a : ℝ → ℂ, smoothCompact a univ ∧
      (∃ δ > 0, ∀ u, |u-1| < δ ∨ |u+1| < δ → a u = 1/2) ∧
      let m := fun v ↦ -(Real.pi:ℂ)*Complex.I*(realSign v:ℂ)*χ v
      ∀ᵐ u ∂volume, (if u ∈ Icc (-1:ℝ) 1 then (1:ℂ) else 0) =
        a u+(m (u-1)-m (u+1))/(2*(Real.pi:ℂ)*Complex.I) := by
  obtain ⟨⟨hχs, -, hχt⟩, ⟨δ, hδ, hδ1⟩⟩ := hχ, hχ1
  have hz : ∀ v, 1/4 ≤ |v| → χ v = 0 := by
    intro v hv
    by_contra h
    have := hχt (subset_tsupport _ h)
    rw [mem_Ioo] at this
    have : |v| < 1/4 := abs_lt.2 ⟨by linarith [this.1], this.2⟩
    linarith
  set S : ℝ → ℂ := fun v ↦ (realSign v : ℂ) * (1 - χ v) with hSdef
  have hS : ∀ r : ℕ, ContDiff ℝ r S := fun r ↦
    v01_sign_mul_contDiff (contDiff_const.sub (hχs r)) hδ (fun v hv ↦ by rw [hδ1 v hv]; ring)
  refine ⟨fun u ↦ (S (u+1) - S (u-1)) / 2, ⟨fun r ↦ ?_, ?_, by simp⟩, ⟨min δ 1, by positivity, ?_⟩, ?_⟩
  · exact (((hS r).comp (contDiff_id.add contDiff_const)).sub
      ((hS r).comp (contDiff_id.sub contDiff_const))).div_const 2
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2)) fun u hu ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · have h1 : u + 1 < 0 := by linarith
      have h2 : u - 1 < 0 := by linarith
      simp only [hSdef, v01_realSign_neg h1, v01_realSign_neg h2,
        hz (u+1) (by rw [abs_of_neg h1]; linarith), hz (u-1) (by rw [abs_of_neg h2]; linarith)]
      ring
    · have h1 : 0 < u + 1 := by linarith
      have h2 : 0 < u - 1 := by linarith
      simp only [hSdef, v01_realSign_pos h1, v01_realSign_pos h2,
        hz (u+1) (by rw [abs_of_pos h1]; linarith), hz (u-1) (by rw [abs_of_pos h2]; linarith)]
      ring
  · intro u hu
    rcases hu with hu | hu
    · have hu' := abs_lt.1 hu
      have hm1 := min_le_right δ 1
      have h1 : 0 < u + 1 := by linarith
      simp only [hSdef, v01_realSign_pos h1, hz (u+1) (by rw [abs_of_pos h1]; linarith),
        hδ1 (u-1) (lt_of_lt_of_le hu (min_le_left _ _))]
      push_cast; ring
    · have hu' := abs_lt.1 hu
      have hm1 := min_le_right δ 1
      have h2 : u - 1 < 0 := by linarith
      simp only [hSdef, v01_realSign_neg h2, hz (u-1) (by rw [abs_of_neg h2]; linarith),
        hδ1 (u+1) (lt_of_lt_of_le hu (min_le_left _ _))]
      push_cast; ring
  · intro m
    rw [ae_iff]
    refine measure_mono_null (t := ({1, -1} : Set ℝ)) ?_ ((Set.toFinite _).measure_zero _)
    intro u hu
    rw [Set.mem_ofPred_eq] at hu
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    apply hu
    simp only [m, hSdef]
    rw [v01_rhs χ u]
    rcases lt_trichotomy u (-1) with h | h | h
    · rw [ite_eq_right (by rw [mem_Icc]; intro h'; linarith [h'.1]),
        v01_realSign_neg (by linarith : u + 1 < 0), v01_realSign_neg (by linarith : u - 1 < 0)]
      ring
    · exact absurd h hne.2
    rcases lt_trichotomy u 1 with h' | h' | h'
    · rw [ite_eq_left (by rw [mem_Icc]; constructor <;> linarith),
        v01_realSign_pos (by linarith : 0 < u + 1), v01_realSign_neg (by linarith : u - 1 < 0)]
      push_cast; ring
    · exact absurd h' hne.1
    · rw [ite_eq_right (by rw [mem_Icc]; intro h''; linarith [h''.2]),
        v01_realSign_pos (by linarith : 0 < u + 1), v01_realSign_pos (by linarith : 0 < u - 1)]
      ring

structure KernelFamily (d : ℕ) where
  cubes : Finset (Cube d)
  eligible : Cube d → Set (X d)
  kernel : Cube d → X d → X d → ℂ
def KernelFamily.coefficient {d : ℕ} (K : KernelFamily d) (Q : Cube d) (v : X d → ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ K.eligible Q, ENNReal.ofReal ‖∫ y, K.kernel Q z y*v y‖
def KernelFamily.realCoeff {d : ℕ} (K : KernelFamily d) (Q : Cube d) (v : X d → ℂ) : ℝ :=
  (K.coefficient Q v).toReal
def KernelBounds {d : ℕ} (K : KernelFamily d) (A : ℝ) : Prop :=
  OneGrid K.cubes ∧ ∀ Q ∈ K.cubes, ∀ z ∈ K.eligible Q,
    Differentiable ℝ (K.kernel Q z) ∧ ∀ y,
      ‖K.kernel Q z y‖ ≤ A*Q.side^(-(d:ℤ))*(1+pointCubeDist y Q/Q.side)^(-20:ℤ) ∧
      ‖fderiv ℝ (K.kernel Q z) y‖ ≤ A*Q.side^(-(d:ℤ)-1)*(1+pointCubeDist y Q/Q.side)^(-20:ℤ)
def KernelBessel {d : ℕ} (K : KernelFamily d) (B : ℝ) : Prop :=
  ∀ v : X d → ℂ, MemLp v 2 volume →
    (∀ Q ∈ K.cubes, K.coefficient Q v < ∞) ∧
    (∑ Q ∈ K.cubes, (K.realCoeff Q v)^2*Q.vol) ≤ B*l2Sq v
def maximalBadCubes {d : ℕ} (r : Fin d → Fin 3) (Ω : Set (X d)) : Set (Cube d) :=
  {Q | Q.grid = r ∧ Q.set ⊆ Ω ∧ ∀ R : Cube d, R.parentOf Q → ¬ R.set ⊆ Ω}
def badMean {d : ℕ} (u : X d → ℂ) (Q : Cube d) : ℂ := (Q.vol⁻¹:ℂ)*(∫ y in Q.set, u y)
def badPiece {d : ℕ} (u : X d → ℂ) (Q : Cube d) : X d → ℂ :=
  Q.set.indicator (fun y ↦ u y-badMean u Q)
def badSum {d : ℕ} (u : X d → ℂ) (B : Set (Cube d)) (x : X d) : ℂ :=
  ∑' Q : B, badPiece u Q.val x

lemma v08c_v10_center_apply {d : ℕ} (B : Cube d) (i : Fin d) :
    B.center i = (B.axis i).left + B.side / 2 := by
  simp [Cube.center, Cell.center, Cell.length, Cube.side, Cube.axis]

/-! ### Preliminaries -/

def v08_box {d : ℕ} (y : X d) (r : ℝ) : Set (X d) := {x | ∀ i, |x i - y i| ≤ r}

lemma v08_box_le {d : ℕ} (h : X d → ℝ) (a z : X d) (r : ℝ) (hr : 0 < r)
    (hz : ∀ i, |z i - a i| ≤ r) :
    ∫⁻ x in v08_box a r, ENNReal.ofReal |h x| ≤ ENNReal.ofReal ((2*r)^d) * cubeMaximal h z := by
  have hle : (∫⁻ x in v08_box a r, ENNReal.ofReal |h x|) / ENNReal.ofReal ((2*r)^d) ≤
      cubeMaximal h z := by
    unfold cubeMaximal
    refine le_trans ?_ (le_iSup _ a)
    refine le_trans ?_ (le_iSup _ r)
    refine le_trans ?_ (le_iSup _ hr)
    refine le_trans ?_ (le_iSup _ hz)
    exact le_rfl
  rw [mul_comm]
  exact (ENNReal.div_le_iff (by simp; positivity) ENNReal.ofReal_ne_top).mp hle

lemma v08_cube_sub_box {d : ℕ} (Q : Cube d) (y : X d) (hy : y ∈ Q.set) (i : Fin d) :
    |y i - Q.center i| ≤ Q.side / 2 := by
  have hyi := hy i
  rw [Cell.set_eq] at hyi
  have h1 := hyi.1
  have h2 : y i < (Q.axis i).left + Q.side := hyi.2
  rw [v08c_v10_center_apply, abs_le]; constructor <;> linarith

def v08_cubeAt {d : ℕ} (r : Fin d → Fin 3) (k : ℤ) (x : X d) : Cube d :=
  ⟨k, fun i => (cellAt (r i) k (x i)).index, r⟩

lemma v08_mem_cubeAt {d : ℕ} (r : Fin d → Fin 3) (k : ℤ) (x : X d) :
    x ∈ (v08_cubeAt r k x).set := fun i => f01_mem_cellAt (r i) k (x i)

/-! ### Lebesgue differentiation along dyadic cubes -/

lemma v08_norm_le {d : ℕ} (hd : d ≤ 2) (v : X d) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ i, |v i| ≤ s * √2) : ‖v‖ ≤ 2 * s := by
  have hsq : ‖v‖ ^ 2 ≤ (2 * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2 : (s * √2) ^ 2 = 2 * s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, (s * √2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = d * (2 * s ^ 2) := by simp [h2]
      _ ≤ (2 * s) ^ 2 := by
          have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
          nlinarith [sq_nonneg s]
  nlinarith [norm_nonneg v]

lemma v08_diff {d : ℕ} (hd : d = 1 ∨ d = 2) (V : X d → ℝ) (hV : LocallyIntegrable V volume)
    (lam : ℝ) (hlam : 0 ≤ lam) (r : Fin d → Fin 3) :
    ∀ᵐ x ∂volume, (∀ n : ℕ, ∃ z ∈ (v08_cubeAt r (-(n:ℤ)) x).set,
      cubeMaximal V z ≤ ENNReal.ofReal lam) → |V x| ≤ 2 ^ d * lam := by
  have hd2 : d ≤ 2 := by rcases hd with h | h <;> omega
  have hVn : LocallyIntegrable (fun y => ‖V y‖) volume := fun x => by
    obtain ⟨s, hs, h⟩ := hV x; exact ⟨s, hs, h.norm⟩
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (X d))).ae_tendsto_average hVn]
    with x hx hz
  have ht0 := hx.comp (Besicovitch.tendsto_filterAt volume x)
  choose z hzQ hzM using hz
  set Q : ℕ → Cube d := fun n => v08_cubeAt r (-(n:ℤ)) x
  have hside : ∀ n, (Q n).side = ((2:ℝ) ^ n)⁻¹ := by
    intro n; show pow2 (-(n:ℤ)) = _; unfold pow2; rw [zpow_neg, zpow_natCast]
  have hδ : Tendsto (fun n => 2 * (Q n).side) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => by
      have := pow2_pos (Q n).k; show 0 < 2 * pow2 (Q n).k; positivity⟩
    simp_rw [hside]
    have := (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))).const_mul 2
    rw [mul_zero] at this
    exact this
  have ht := ht0.comp hδ
  have hb : ∀ n, ⨍ y in Metric.closedBall x (2 * (Q n).side), ‖V y‖ ≤ 2 ^ d * lam := by
    intro n
    set c := (Q n).center
    set s := (Q n).side
    have hs : 0 < s := pow2_pos _
    set S := Metric.closedBall x (2 * s)
    have hxc : ∀ i, |x i - c i| ≤ s / 2 := fun i => v08_cube_sub_box (Q n) x (v08_mem_cubeAt r _ x) i
    have hSbox : S ⊆ v08_box c (5 * s / 2) := by
      intro y hy i
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have h := PiLp.norm_apply_le (y - x) i
      have e : (y - x) i = y i - x i := by simp
      rw [e, Real.norm_eq_abs] at h
      have := abs_sub_le (y i) (x i) (c i)
      have := hxc i
      linarith
    have hzbox : ∀ i, |z n i - c i| ≤ 5 * s / 2 := fun i =>
      (v08_cube_sub_box (Q n) (z n) (hzQ n) i).trans (by linarith)
    have hI : ∫⁻ y in S, ENNReal.ofReal ‖V y‖ ≤ ENNReal.ofReal ((2 * (5 * s / 2)) ^ d * lam) := by
      calc ∫⁻ y in S, ENNReal.ofReal ‖V y‖ ≤ ∫⁻ y in v08_box c (5 * s / 2), ENNReal.ofReal |V y| := by
            simp_rw [Real.norm_eq_abs]; exact lintegral_mono_set hSbox
        _ ≤ ENNReal.ofReal ((2 * (5 * s / 2)) ^ d) * cubeMaximal V (z n) :=
            v08_box_le V c (z n) _ (by positivity) hzbox
        _ ≤ ENNReal.ofReal ((2 * (5 * s / 2)) ^ d) * ENNReal.ofReal lam := mul_le_mul_right (hzM n) _
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    set a := s * √2
    have ha : 0 < a := by positivity
    set L := (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico (x i - a) (x i + a))
    have hLS : L ⊆ S := by
      intro y hy
      simp only [L, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, mem_Ico] at hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine v08_norm_le hd2 (y - x) s hs.le fun i => ?_
      have e : (y - x) i = y i - x i := by simp
      rw [e, abs_le]
      have := hy i
      constructor <;> linarith [this.1, this.2]
    have hLvol : volume L = ENNReal.ofReal ((2 * a) ^ d) := by
      rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
      have : ∀ i : Fin d, x i + a - (x i - a) = 2 * a := fun i => by ring
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by positivity)]
    have hvol2 : volume S < ∞ := measure_closedBall_lt_top
    have hvS : (2 * a) ^ d ≤ volume.real S := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal hvol2.ne).mp (hLvol ▸ measure_mono hLS)
    have hint : ∫ y in S, ‖V y‖ ≤ (2 * (5 * s / 2)) ^ d * lam := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => norm_nonneg _)
        hV.aestronglyMeasurable.norm.restrict]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hI
    have h2 : (7/5:ℝ) ≤ √2 := by
      rw [show (7/5:ℝ) = √((7/5)^2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h5 : 2 * (5 * s / 2) ≤ 2 * (2 * a) := by
      simp only [a]; nlinarith
    have had : 0 < (2 * a) ^ d := by positivity
    rw [setAverage_eq, smul_eq_mul]
    calc (volume.real S)⁻¹ * ∫ y in S, ‖V y‖ ≤ ((2 * a) ^ d)⁻¹ * ((2 * (5 * s / 2)) ^ d * lam) :=
          mul_le_mul (inv_anti₀ had hvS) hint (integral_nonneg fun y => norm_nonneg _)
            (by positivity)
      _ ≤ ((2 * a) ^ d)⁻¹ * ((2 * (2 * a)) ^ d * lam) := by
          gcongr
      _ = 2 ^ d * lam := by rw [mul_pow (2:ℝ) (2 * a)]; field_simp
  have := le_of_tendsto' ht hb
  rwa [Real.norm_eq_abs] at this

/-! ### Maximal cubes -/

lemma v08_eq_aux {d : ℕ} (r : Fin d → Fin 3) (Ω : Set (X d)) (Q₁ Q₂ : Cube d)
    (h₁ : Q₁ ∈ maximalBadCubes r Ω) (h₂ : Q₂ ∈ maximalBadCubes r Ω) (hk : Q₁.k ≤ Q₂.k)
    (x : X d) (hx₁ : x ∈ Q₁.set) (hx₂ : x ∈ Q₂.set) : Q₁ = Q₂ := by
  obtain ⟨g₁, s₁, m₁⟩ := h₁
  obtain ⟨g₂, s₂, -⟩ := h₂
  rcases eq_or_lt_of_le hk with heq | hlt
  · exact Cube.eq_of_k_eq Q₁ Q₂ x (g₁.trans g₂.symm) heq hx₁ hx₂
  · exfalso
    obtain ⟨P, hPg, hPk, hPsub⟩ := Cube.exists_parent Q₁
    have hPQ : P.set ⊆ Q₂.set :=
      Cube.nested_of_mem P Q₂ (hPg.trans (g₁.trans g₂.symm)) (by omega) x (hPsub hx₁) hx₂
    exact m₁ P ⟨hPg, hPk.symm, hPsub⟩ (hPQ.trans s₂)

lemma v08_eq {d : ℕ} (r : Fin d → Fin 3) (Ω : Set (X d)) (Q₁ Q₂ : Cube d)
    (h₁ : Q₁ ∈ maximalBadCubes r Ω) (h₂ : Q₂ ∈ maximalBadCubes r Ω)
    (x : X d) (hx₁ : x ∈ Q₁.set) (hx₂ : x ∈ Q₂.set) : Q₁ = Q₂ := by
  rcases le_total Q₁.k Q₂.k with hk | hk
  · exact v08_eq_aux r Ω Q₁ Q₂ h₁ h₂ hk x hx₁ hx₂
  · exact (v08_eq_aux r Ω Q₂ Q₁ h₂ h₁ hk x hx₂ hx₁).symm

lemma v08_cover {d : ℕ} (hd : 0 < d) (r : Fin d → Fin 3) (Ω : Set (X d)) (hΩ : volume Ω < ∞)
    (x : X d) (k₀ : ℤ) (hk₀ : (v08_cubeAt r k₀ x).set ⊆ Ω) :
    ∃ Q ∈ maximalBadCubes r Ω, x ∈ Q.set := by
  set M := (volume Ω).toReal
  have hbdd : ∃ b : ℤ, ∀ k : ℤ, (v08_cubeAt r k x).set ⊆ Ω → k ≤ b := by
    refine ⟨⌈M⌉, fun k hk => ?_⟩
    have hvol : ((2:ℝ) ^ k) ^ d ≤ M := by
      have h1 : volume (v08_cubeAt r k x).set ≤ volume Ω := measure_mono hk
      rw [Cube.volume_set] at h1
      have := (ENNReal.ofReal_le_iff_le_toReal hΩ.ne).mp h1
      exact this
    have hkM : (k:ℝ) ≤ M := by
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k:ℝ) ≤ 0 := by exact_mod_cast hk0
        have : 0 ≤ M := ENNReal.toReal_nonneg
        linarith
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
        have h1 : (n:ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : (2:ℝ) ^ n ≤ ((2:ℝ) ^ n) ^ d := le_self_pow₀ (one_le_pow₀ one_le_two) hd.ne'
        rw [zpow_natCast] at hvol
        push_cast
        linarith
    have := Int.le_ceil M
    exact_mod_cast hkM.trans this
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbdd ⟨k₀, hk₀⟩
  refine ⟨v08_cubeAt r k x, ⟨rfl, hk, fun R hR hRΩ => ?_⟩, v08_mem_cubeAt r k x⟩
  obtain ⟨hRg, hRk, hRsub⟩ := hR
  have hxR : x ∈ R.set := hRsub (v08_mem_cubeAt r k x)
  have hR' : R = v08_cubeAt r (k+1) x :=
    Cube.eq_of_k_eq R _ x hRg hRk.symm hxR (v08_mem_cubeAt r _ x)
  have := hmax (k+1) (hR' ▸ hRΩ)
  omega

lemma v08_uncovered {d : ℕ} (hd : 0 < d) (r : Fin d → Fin 3) (V : X d → ℝ) (lam : ℝ)
    (hΩ : volume {x | ENNReal.ofReal lam < cubeMaximal V x} < ∞) (x : X d)
    (hx : ∀ Q ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x}, x ∉ Q.set)
    (k : ℤ) : ∃ z ∈ (v08_cubeAt r k x).set, cubeMaximal V z ≤ ENNReal.ofReal lam := by
  by_contra h
  push Not at h
  obtain ⟨Q, hQ, hxQ⟩ := v08_cover hd r _ hΩ x k (fun z hz => h z hz)
  exact hx Q hQ hxQ

/-- Average of `|V|` over a maximal bad cube. -/
lemma v08_parent_avg {d : ℕ} (r : Fin d → Fin 3) (V : X d → ℝ) (lam : ℝ) (Q : Cube d)
    (hQ : Q ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x}) :
    ∫⁻ y in Q.set, ENNReal.ofReal |V y| ≤ ENNReal.ofReal (2 ^ d * lam * Q.vol) := by
  obtain ⟨-, -, hmax⟩ := hQ
  obtain ⟨P, hPg, hPk, hPsub⟩ := Cube.exists_parent Q
  have hnot := hmax P ⟨hPg, hPk.symm, hPsub⟩
  obtain ⟨z, hzP, hzΩ⟩ := not_subset.mp hnot
  have hzM : cubeMaximal V z ≤ ENNReal.ofReal lam := not_lt.mp hzΩ
  have hPs : P.side = 2 * Q.side := by
    show pow2 P.k = 2 * pow2 Q.k
    rw [hPk]; unfold pow2; rw [zpow_add_one₀ (by norm_num)]; ring
  have hs : 0 < P.side := pow2_pos _
  have hPbox : P.set ⊆ v08_box P.center (P.side / 2) := fun y hy i => v08_cube_sub_box P y hy i
  calc ∫⁻ y in Q.set, ENNReal.ofReal |V y| ≤ ∫⁻ y in v08_box P.center (P.side / 2),
        ENNReal.ofReal |V y| := lintegral_mono_set (hPsub.trans hPbox)
    _ ≤ ENNReal.ofReal ((2 * (P.side / 2)) ^ d) * cubeMaximal V z :=
        v08_box_le V P.center z _ (by positivity) (fun i => v08_cube_sub_box P z hzP i)
    _ ≤ ENNReal.ofReal ((2 * (P.side / 2)) ^ d) * ENNReal.ofReal lam := mul_le_mul_right hzM _
    _ = ENNReal.ofReal (2 ^ d * lam * Q.vol) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Cube.vol, show 2 * (P.side / 2) = P.side by ring, hPs, mul_pow]; ring

lemma v08_integrableOn {d : ℕ} (u : X d → ℂ) (hu : MemLp u 2 volume) (Q : Cube d) :
    IntegrableOn u Q.set := by
  have : IsFiniteMeasure (volume.restrict Q.set) :=
    isFiniteMeasure_restrict.mpr (by rw [Cube.volume_set]; exact ENNReal.ofReal_ne_top)
  exact MemLp.integrable one_le_two (hu.restrict _)

lemma v08_int_norm {d : ℕ} (r : Fin d → Fin 3) (u : X d → ℂ) (V : X d → ℝ) (lam : ℝ)
    (hu : MemLp u 2 volume) (hdom : ∀ᵐ x ∂volume, ‖u x‖ ≤ V x) (hlam : 0 < lam) (Q : Cube d)
    (hQ : Q ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x}) :
    ∫ y in Q.set, ‖u y‖ ≤ 2 ^ d * lam * Q.vol := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => norm_nonneg _)
    hu.aestronglyMeasurable.norm.restrict]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold Cube.vol Cube.side; have := pow2_pos Q.k
                                            positivity) ?_
  refine le_trans ?_ (v08_parent_avg r V lam Q hQ)
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hdom] with y hy
  exact ENNReal.ofReal_le_ofReal (hy.trans (le_abs_self _))

lemma v08_mean_le {d : ℕ} (r : Fin d → Fin 3) (u : X d → ℂ) (V : X d → ℝ) (lam : ℝ)
    (hu : MemLp u 2 volume) (hdom : ∀ᵐ x ∂volume, ‖u x‖ ≤ V x) (hlam : 0 < lam) (Q : Cube d)
    (hQ : Q ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x}) :
    ‖badMean u Q‖ ≤ 2 ^ d * lam := by
  have hv : 0 < Q.vol := by unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity
  unfold badMean
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le]
  calc Q.vol⁻¹ * ‖∫ y in Q.set, u y‖ ≤ Q.vol⁻¹ * (2 ^ d * lam * Q.vol) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          (v08_int_norm r u V lam hu hdom hlam Q hQ)) (inv_nonneg.mpr hv.le)
    _ = 2 ^ d * lam := by field_simp

lemma v08_badSum_eq {d : ℕ} (r : Fin d → Fin 3) (Ω : Set (X d)) (u : X d → ℂ) (Q : Cube d)
    (hQ : Q ∈ maximalBadCubes r Ω) (x : X d) (hx : x ∈ Q.set) :
    badSum u (maximalBadCubes r Ω) x = u x - badMean u Q := by
  unfold badSum
  rw [tsum_eq_single ⟨Q, hQ⟩ fun Q' hne => ?_]
  · exact indicator_of_mem hx _
  · refine indicator_of_notMem (fun hx' => hne ?_) _
    exact Subtype.ext (v08_eq r Ω Q'.val Q Q'.2 hQ x hx' hx)

lemma v08_badSum_zero {d : ℕ} (r : Fin d → Fin 3) (Ω : Set (X d)) (u : X d → ℂ) (x : X d)
    (hx : ∀ Q ∈ maximalBadCubes r Ω, x ∉ Q.set) :
    badSum u (maximalBadCubes r Ω) x = 0 := by
  unfold badSum
  rw [show (fun Q : maximalBadCubes r Ω => badPiece u Q.val x) = fun _ => 0 from
    funext fun Q => indicator_of_notMem (hx Q.val Q.2) _]
  exact tsum_zero

/-- A dominated input has a dyadic Calderón–Zygmund decomposition into a bounded good part and
    mean-zero bad parts on the maximal bad cubes. -/
theorem dominated_input_dyadic_cz {d : ℕ} (hd : d = 1 ∨ d = 2)
    (r : Fin d → Fin 3) (u : X d → ℂ) (V : X d → ℝ) (lam : ℝ)
    (hu : MemLp u 2 volume) (hV : LocallyIntegrable V volume)
    (hdom : ∀ᵐ x ∂volume, ‖u x‖ ≤ V x) (hlam : 0 < lam)
    (hfinite : volume {x | ENNReal.ofReal lam < cubeMaximal V x} < ∞) :
    let B := maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x}
    (∀ᵐ x ∂volume, ‖u x-badSum u B x‖ ≤ (2:ℝ)^d*lam) ∧
    (∀ Q ∈ B, (∫ y, badPiece u Q y) = 0 ∧
      (∫ y, ‖badPiece u Q y‖) ≤ (2:ℝ)^(d+1)*lam*Q.vol) ∧
    MemLp (badSum u B) 2 volume := by
  intro B
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  set Ω := {x | ENNReal.ofReal lam < cubeMaximal V x} with hΩ
  refine ⟨?_, ?_, ?_⟩
  · -- the good part is bounded
    filter_upwards [hdom, v08_diff hd V hV lam hlam.le r] with x hdx hdiff
    by_cases hcov : ∃ Q ∈ B, x ∈ Q.set
    · obtain ⟨Q, hQ, hxQ⟩ := hcov
      rw [v08_badSum_eq r Ω u Q hQ x hxQ, sub_sub_cancel]
      exact v08_mean_le r u V lam hu hdom hlam Q hQ
    · push Not at hcov
      rw [v08_badSum_zero r Ω u x hcov, sub_zero]
      refine hdx.trans ((le_abs_self _).trans (hdiff fun n => ?_))
      exact v08_uncovered hd0 r V lam hfinite x hcov _
  · intro Q hQ
    have hQm := Cube.measurableSet Q
    have hv : 0 < Q.vol := by unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity
    have hint := v08_integrableOn u hu Q
    have hvolR : volume.real Q.set = Q.vol := by
      rw [measureReal_def, Cube.volume_set, ENNReal.toReal_ofReal hv.le]
    constructor
    · unfold badPiece
      rw [integral_indicator hQm, integral_sub hint (integrableOn_const
        (by rw [Cube.volume_set]; exact ENNReal.ofReal_ne_top)), setIntegral_const, hvolR]
      unfold badMean
      rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv.ne'),
        one_mul, sub_self]
    · unfold badPiece
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator hQm]
      have hm := v08_mean_le r u V lam hu hdom hlam Q hQ
      have hn := v08_int_norm r u V lam hu hdom hlam Q hQ
      calc ∫ y in Q.set, ‖u y - badMean u Q‖ ≤ ∫ y in Q.set, (‖u y‖ + ‖badMean u Q‖) :=
            integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
              (hint.norm.add (integrableOn_const
                (by rw [Cube.volume_set]; exact ENNReal.ofReal_ne_top)))
              (Eventually.of_forall fun y => norm_sub_le _ _)
        _ = (∫ y in Q.set, ‖u y‖) + Q.vol * ‖badMean u Q‖ := by
            rw [integral_add hint.norm (integrableOn_const
              (by rw [Cube.volume_set]; exact ENNReal.ofReal_ne_top)), setIntegral_const, hvolR,
              smul_eq_mul]
        _ ≤ 2 ^ d * lam * Q.vol + Q.vol * (2 ^ d * lam) :=
            add_le_add hn (mul_le_mul_of_nonneg_left hm hv.le)
        _ = 2 ^ (d+1) * lam * Q.vol := by ring
  · -- L² membership of the bad sum
    set U := ⋃ Q : B, Q.val.set
    have hUm : MeasurableSet U := MeasurableSet.iUnion fun Q => Cube.measurableSet Q.val
    have hUΩ : U ⊆ Ω := iUnion_subset fun Q => Q.2.2.1
    have hUfin : volume U ≠ ∞ := (lt_of_le_of_lt (measure_mono hUΩ) hfinite).ne
    have hmeas : AEStronglyMeasurable (badSum u B) volume := by
      have h1 : AEStronglyMeasurable (badSum u B) (volume.restrict U) := by
        refine aestronglyMeasurable_iUnion_iff.mpr fun Q => ?_
        refine AEStronglyMeasurable.congr ((hu.aestronglyMeasurable.sub
          (aestronglyMeasurable_const (b := badMean u Q.val))).restrict
          (s := Q.val.set)) ?_
        refine (ae_restrict_iff' (Cube.measurableSet Q.val)).mpr (Eventually.of_forall fun x hx => ?_)
        exact (v08_badSum_eq r Ω u Q.val Q.2 x hx).symm
      have h2 : AEStronglyMeasurable (badSum u B) (volume.restrict Uᶜ) := by
        refine AEStronglyMeasurable.congr (aestronglyMeasurable_const (b := (0:ℂ))) ?_
        refine (ae_restrict_iff' hUm.compl).mpr (Eventually.of_forall fun x hx => ?_)
        refine (v08_badSum_zero r Ω u x fun Q hQ hxQ => hx ?_).symm
        exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩
      have := aestronglyMeasurable_union_iff.mpr ⟨h1, h2⟩
      rwa [union_compl_self, Measure.restrict_univ] at this
    refine MemLp.of_le (hu.norm.add (memLp_indicator_const 2 hUm.nullMeasurableSet
      ((2:ℝ) ^ d * lam) (Or.inr hUfin))) hmeas (Eventually.of_forall fun x => ?_)
    have hg0 : 0 ≤ ‖u x‖ + U.indicator (fun _ => (2:ℝ) ^ d * lam) x := by
      have : 0 ≤ U.indicator (fun _ => (2:ℝ) ^ d * lam) x :=
        indicator_nonneg (fun _ _ => by positivity) x
      positivity
    rw [Pi.add_apply, Real.norm_of_nonneg hg0]
    by_cases hcov : ∃ Q ∈ B, x ∈ Q.set
    · obtain ⟨Q, hQ, hxQ⟩ := hcov
      have hxU : x ∈ U := mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩
      rw [v08_badSum_eq r Ω u Q hQ x hxQ, indicator_of_mem hxU]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (v08_mean_le r u V lam hu hdom hlam Q hQ))
    · push Not at hcov
      rw [v08_badSum_zero r Ω u x hcov, norm_zero]
      exact hg0

/-- Avoidance of fivefold dilates gives separation. Distances use the coordinate sup norm. -/
theorem fivefold_avoidance_separation {d : ℕ} (hd : 0 < d) (Q B R : Cube d)
    (hg : Q.grid = B.grid) (hg' : B.grid = R.grid) :
    (Q.side < B.side → ¬ Q.set ⊆ B.dilate 5 → B.side ≤ cubeDist Q B) ∧
    (¬ B.set ⊆ R.dilate 5 → Q.set ⊆ R.set → B.side ≤ R.side → R.side ≤ cubeDist B Q) := by
  refine ⟨fun hs hQ ↦ ?_, fun hB hQR hs ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Cube.exists_axis_not_subset_dilate Q B 5 hQ
    have hk := Cube.k_lt_of_side_lt Q B hs
    apply cubeDist_ge hd Q B _ i
    intro x hx y hy
    have := Cell.sep_of_not_subset_dilate5 (B.axis i) (Q.axis i)
      (by simp [Cube.axis, hg]) (by simp only [Cube.axis]; omega) hi (x i) (hx i) (y i) (hy i)
    have hpos := pow2_pos B.k
    simp only [Cube.axis] at this
    unfold Cube.side; linarith
  · obtain ⟨i, hi⟩ := Cube.exists_axis_not_subset_dilate B R 5 hB
    have hk := Cube.k_le_of_side_le B R hs
    apply cubeDist_ge hd B Q _ i
    intro x hx y hy
    have hyR := Cube.axis_subset_of_subset Q R hQR i (hy i)
    have := Cell.sep_of_not_subset_dilate5 (R.axis i) (B.axis i)
      (by simp [Cube.axis, hg']) (by simp only [Cube.axis]; omega) hi (x i) (hx i) (y i) hyR
    have hpos := pow2_pos R.k
    simp only [Cube.axis] at this
    unfold Cube.side; linarith

def badCoefficientBound (d : ℕ) (s h D : ℝ) : ℝ :=
  if s ≤ h then s^(d+1)*h^(-(d:ℤ)-1)*(1+D/h)^(-20:ℤ)
  else s^d*h^(20-d)*(D+s)^(-20:ℤ)

lemma v10_cubeDist_comm {d : ℕ} (Q B : Cube d) : cubeDist Q B = cubeDist B Q := by
  unfold cubeDist
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, by simp only [abs_sub_comm]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, by simp only [abs_sub_comm]⟩

lemma v10_cubeDist_le_pcd {d : ℕ} [Nonempty (Fin d)] (B Q : Cube d) (z : X d)
    (hz : z ∈ B.set) : cubeDist B Q ≤ pointCubeDist z Q := by
  unfold pointCubeDist
  refine le_csInf ⟨_, _, Cube.corner_mem Q, rfl⟩ ?_
  rintro r ⟨y, hy, rfl⟩
  unfold cubeDist
  exact csInf_le ⟨0, by rintro r ⟨x, -, y, -, rfl⟩; exact supDist_nonneg x y⟩
    ⟨z, hz, y, hy, rfl⟩

lemma v10_convex {d : ℕ} (B : Cube d) : Convex ℝ B.set := by
  intro x hx y hy a b ha hb hab i
  have : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [this]
  exact (convex_Ico _ _) (hx i) (hy i) ha hb hab

lemma v10_center_apply {d : ℕ} (B : Cube d) (i : Fin d) :
    B.center i = (B.axis i).left + B.side / 2 := by
  simp [Cube.center, Cell.center, Cell.length, Cube.side, Cube.axis]

lemma v10_center_mem {d : ℕ} (B : Cube d) : B.center ∈ B.set := by
  intro i
  rw [v10_center_apply, Cell.set_eq]
  have hp : 0 < B.side := pow2_pos _
  constructor
  · linarith
  · show _ < (B.axis i).left + B.side
    linarith

lemma v10_norm_sub_center_le {d : ℕ} (hd : d ≤ 2) (B : Cube d) (y : X d) (hy : y ∈ B.set) :
    ‖y - B.center‖ ≤ B.side := by
  have hp : 0 < B.side := pow2_pos _
  rw [EuclideanSpace.norm_eq]
  have hi : ∀ i, ‖(y - B.center) i‖ ^ 2 ≤ (B.side / 2) ^ 2 := by
    intro i
    have hyi := hy i
    rw [Cell.set_eq] at hyi
    have h1 := hyi.1
    have h2 : y i < (B.axis i).left + B.side := hyi.2
    have : (y - B.center) i = y i - B.center i := by simp
    rw [this, v10_center_apply, Real.norm_eq_abs, sq_abs]
    have hab : |y i - ((B.axis i).left + B.side / 2)| ≤ B.side / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc (y i - ((B.axis i).left + B.side / 2)) ^ 2
        = |y i - ((B.axis i).left + B.side / 2)| ^ 2 := (sq_abs _).symm
      _ ≤ (B.side / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hsum : ∑ i, ‖(y - B.center) i‖ ^ 2 ≤ B.side ^ 2 := by
    calc ∑ i, ‖(y - B.center) i‖ ^ 2 ≤ ∑ _i : Fin d, (B.side / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => hi i
      _ = d * (B.side / 2) ^ 2 := by simp
      _ ≤ B.side ^ 2 := by
          have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
          nlinarith [sq_nonneg B.side]
  calc √(∑ i, ‖(y - B.center) i‖ ^ 2) ≤ √(B.side ^ 2) := Real.sqrt_le_sqrt hsum
    _ = B.side := Real.sqrt_sq hp.le

lemma v10_decay_anti (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : b ^ (-20:ℤ) ≤ a ^ (-20:ℤ) := by
  rw [zpow_neg, zpow_neg]
  exact inv_anti₀ (zpow_pos ha _) (zpow_le_zpow_left₀ (by norm_num) ha.le hab)

lemma v10_case2_num (d : ℕ) (hd : d ≤ 2) (h s D : ℝ) (hh : 0 < h) (hs : 0 < s) (hsD : s ≤ D) :
    h ^ (-(d:ℤ)) * (1 + D/h) ^ (-20:ℤ) ≤ 2^20 * h ^ (20-d) * (D+s) ^ (-20:ℤ) := by
  have hD : 0 < D := lt_of_lt_of_le hs hsD
  have e1 : (1 + D/h) = (h+D)/h := by field_simp
  have e2 : h ^ (20:ℕ) = h ^ (20-d) * h ^ d := by rw [← pow_add]; congr 1; omega
  rw [e1, zpow_neg, zpow_neg, zpow_neg, zpow_natCast,
    show ((h+D)/h) ^ (20:ℤ) = ((h+D)/h) ^ (20:ℕ) from zpow_natCast _ 20,
    show (D+s) ^ (20:ℤ) = (D+s) ^ (20:ℕ) from zpow_natCast _ 20, div_pow, inv_div, e2]
  have hhd : 0 < h ^ d := pow_pos hh d
  have hh20 : 0 < h ^ (20-d) := pow_pos hh _
  have hl : (h ^ d)⁻¹ * (h ^ (20 - d) * h ^ d / (h + D) ^ 20) = h ^ (20-d) * ((h+D) ^ 20)⁻¹ := by
    field_simp
  rw [hl]
  have hkey : ((h+D) ^ 20)⁻¹ ≤ 2^20 * ((D+s) ^ 20)⁻¹ := by
    have h1 : (D+s)/2 ≤ h + D := by linarith
    have h2 : (((D+s)/2) ^ 20)⁻¹ = 2^20 * ((D+s) ^ 20)⁻¹ := by
      rw [div_pow, inv_div]; ring
    rw [← h2]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 20)
  calc h ^ (20-d) * ((h+D) ^ 20)⁻¹ ≤ h ^ (20-d) * (2^20 * ((D+s) ^ 20)⁻¹) :=
        mul_le_mul_of_nonneg_left hkey hh20.le
    _ = 2^20 * h ^ (20-d) * ((D+s) ^ 20)⁻¹ := by ring

/-- Cancellation and kernel decay bound the coefficient of one bad cube. -/
theorem single_bad_cube_coefficient {d : ℕ} (hd : d = 1 ∨ d = 2) (A B₀ : ℝ)
    (hA : 0 < A) (hB₀ : 0 < B₀) : ∃ C > 0,
    ∀ (K : KernelFamily d) (Q B : Cube d) (b : X d → ℂ) (lam : ℝ),
    KernelBounds K A → Q ∈ K.cubes → Q.grid = B.grid →
    ¬ Q.set ⊆ B.dilate 5 → 0 < lam → Integrable b →
    (∀ᵐ y ∂volume, y ∉ B.set → b y = 0) → (∫ y, b y) = 0 →
    (∫ y, ‖b y‖) ≤ B₀*lam*B.vol →
    K.coefficient Q b ≤ ENNReal.ofReal (C*lam*badCoefficientBound d B.side Q.side (cubeDist B Q)) := by
  refine ⟨2^20 * A * B₀, by positivity, ?_⟩
  intro K Q B b lam hK hQ hgr hdil hlam hb hsupp hint0 hL1
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  have hd2 : d ≤ 2 := by rcases hd with h | h <;> omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  unfold KernelFamily.coefficient
  refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hdiff, hbd⟩ := hK.2 Q hQ z hz
  set k := K.kernel Q z with hkdef
  have hh : 0 < Q.side := pow2_pos _
  have hs : 0 < B.side := pow2_pos _
  have hD : 0 ≤ cubeDist B Q := cubeDist_nonneg' B Q
  set E := (1 + cubeDist B Q / Q.side) ^ (-20:ℤ) with hE
  have hEpos : 0 < E := zpow_pos (by positivity) _
  -- decay on B
  have hdecB : ∀ y ∈ B.set, (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) ≤ E := by
    intro y hy
    refine v10_decay_anti _ _ (by positivity) ?_
    have := v10_cubeDist_le_pcd B Q y hy
    have : cubeDist B Q / Q.side ≤ pointCubeDist y Q / Q.side :=
      div_le_div_of_nonneg_right this hh.le
    linarith
  have hdec1 : ∀ y, (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) ≤ 1 := by
    intro y
    have := v10_decay_anti 1 (1 + pointCubeDist y Q / Q.side) one_pos
      (by have := pointCubeDist_nonneg y Q; have : 0 ≤ pointCubeDist y Q / Q.side := by positivity
          linarith)
    simpa using this
  have hkb : Integrable (fun y => k y * b y) := by
    refine hb.bdd_mul (c := A * Q.side ^ (-(d:ℤ))) hdiff.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    refine (hbd y).1.trans ?_
    have : 0 ≤ A * Q.side ^ (-(d:ℤ)) := by positivity
    calc A * Q.side ^ (-(d:ℤ)) * (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ)
        ≤ A * Q.side ^ (-(d:ℤ)) * 1 := mul_le_mul_of_nonneg_left (hdec1 y) this
      _ = _ := mul_one _
  have hL1' : (∫ y, ‖b y‖) ≤ B₀ * lam * B.side ^ d := hL1
  -- generic estimate
  have hgen : ∀ (f : X d → ℂ) (M : ℝ), 0 ≤ M →
      (∀ y ∈ B.set, ‖f y‖ ≤ M) → ‖∫ y, f y * b y‖ ≤ M * (B₀ * lam * B.side ^ d) := by
    intro f M hM hfM
    refine (norm_integral_le_integral_norm _).trans ?_
    calc (∫ y, ‖f y * b y‖) ≤ ∫ y, M * ‖b y‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
            (hb.norm.const_mul M) ?_
          filter_upwards [hsupp] with y hy
          by_cases hyB : y ∈ B.set
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hfM y hyB) (norm_nonneg _)
          · rw [hy hyB]; simp
      _ = M * ∫ y, ‖b y‖ := integral_const_mul _ _
      _ ≤ M * (B₀ * lam * B.side ^ d) := mul_le_mul_of_nonneg_left hL1' hM
  by_cases hsh : B.side ≤ Q.side
  · -- small bad cube: cancellation
    have hbcb : badCoefficientBound d B.side Q.side (cubeDist B Q) =
        B.side ^ (d+1) * Q.side ^ (-(d:ℤ)-1) * E := by
      unfold badCoefficientBound; rw [ite_eq_left hsh]
    set c := B.center
    have hrw : (∫ y, k y * b y) = ∫ y, (k y - k c) * b y := by
      have h0 : (∫ y, k c * b y) = 0 := by rw [integral_const_mul, hint0, mul_zero]
      rw [show (fun y => (k y - k c) * b y) = fun y => k y * b y - k c * b y by
        ext y; ring, integral_sub hkb (hb.const_mul _), h0, sub_zero]
    have hM : 0 ≤ A * Q.side ^ (-(d:ℤ)-1) * E * B.side := by positivity
    have hfd : ∀ y ∈ B.set, ‖fderiv ℝ k y‖ ≤ A * Q.side ^ (-(d:ℤ)-1) * E := by
      intro y hy
      refine (hbd y).2.trans ?_
      exact mul_le_mul_of_nonneg_left (hdecB y hy) (by positivity)
    have hbound : ∀ y ∈ B.set, ‖k y - k c‖ ≤ A * Q.side ^ (-(d:ℤ)-1) * E * B.side := by
      intro y hy
      have hmv := (v10_convex B).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hdiff x) hfd (v10_center_mem B) hy
      refine hmv.trans ?_
      exact mul_le_mul_of_nonneg_left (v10_norm_sub_center_le hd2 B y hy) (by positivity)
    rw [hrw]
    refine (hgen (fun y => k y - k c) _ hM hbound).trans ?_
    rw [hbcb]
    have hX : 0 ≤ A * B₀ * lam * (B.side ^ (d+1) * Q.side ^ (-(d:ℤ)-1) * E) := by positivity
    calc A * Q.side ^ (-(d:ℤ)-1) * E * B.side * (B₀ * lam * B.side ^ d)
        = A * B₀ * lam * (B.side ^ (d+1) * Q.side ^ (-(d:ℤ)-1) * E) := by ring
      _ ≤ 2^20 * (A * B₀ * lam * (B.side ^ (d+1) * Q.side ^ (-(d:ℤ)-1) * E)) :=
          le_mul_of_one_le_left hX (by norm_num)
      _ = 2^20 * A * B₀ * lam * (B.side ^ (d+1) * Q.side ^ (-(d:ℤ)-1) * E) := by ring
  · -- large bad cube: separation
    push Not at hsh
    have hbcb : badCoefficientBound d B.side Q.side (cubeDist B Q) =
        B.side ^ d * Q.side ^ (20-d) * (cubeDist B Q + B.side) ^ (-20:ℤ) := by
      unfold badCoefficientBound; rw [ite_eq_right (not_le.mpr hsh)]
    have hsep : B.side ≤ cubeDist B Q := by
      rw [← v10_cubeDist_comm]
      exact (fivefold_avoidance_separation hd0 Q B B hgr rfl).1 hsh hdil
    have hM : 0 ≤ A * Q.side ^ (-(d:ℤ)) * E := by positivity
    have hbound : ∀ y ∈ B.set, ‖k y‖ ≤ A * Q.side ^ (-(d:ℤ)) * E := by
      intro y hy
      refine (hbd y).1.trans ?_
      exact mul_le_mul_of_nonneg_left (hdecB y hy) (by positivity)
    refine (hgen k _ hM hbound).trans ?_
    rw [hbcb]
    have hnum := v10_case2_num d hd2 Q.side B.side (cubeDist B Q) hh hs hsep
    have hpos : 0 ≤ A * B₀ * lam * B.side ^ d := by positivity
    calc A * Q.side ^ (-(d:ℤ)) * E * (B₀ * lam * B.side ^ d)
        = (A * B₀ * lam * B.side ^ d) * (Q.side ^ (-(d:ℤ)) * E) := by ring
      _ ≤ (A * B₀ * lam * B.side ^ d) *
            (2^20 * Q.side ^ (20-d) * (cubeDist B Q + B.side) ^ (-20:ℤ)) :=
          mul_le_mul_of_nonneg_left hnum hpos
      _ = 2^20 * A * B₀ * lam *
            (B.side ^ d * Q.side ^ (20-d) * (cubeDist B Q + B.side) ^ (-20:ℤ)) := by ring

lemma bcb_large (d : ℕ) (hd : d ≤ 2) (s h D ρ : ℝ) (hs : 0 < s) (hsh : s ≤ h)
    (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hρD : ρ ≤ D + h) :
    badCoefficientBound d s h D ≤
      2^20 * (s/(ρ+s))^(d+1) * min ((ρ+s)/h) (h/(ρ+s)) := by
  have hh : 0 < h := by linarith
  set R := ρ + s with hRdef
  have hR : 0 < R := by linarith
  unfold badCoefficientBound
  rw [ite_eq_left hsh]
  have e1 : s^(d+1) * h^(-(d:ℤ)-1) * (1+D/h)^(-20:ℤ) =
      (s/h)^(d+1) * ((1+D/h)^20)⁻¹ := by
    rw [show (-(d:ℤ)-1) = -((d+1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      show (-20:ℤ) = -((20:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, div_pow]; ring
  rw [e1]
  have hq : 0 < 1 + D/h := by positivity
  have hsR : 0 ≤ s/R := by positivity
  rcases le_or_gt R h with hRh | hRh
  · -- min = R/h
    rw [min_eq_left (by rw [div_le_div_iff₀ hh hR]; nlinarith)]
    have hRh1 : R/h ≤ 1 := (div_le_one hh).mpr hRh
    have : (s/h)^(d+1) = (s/R)^(d+1) * (R/h)^(d+1) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [this]
    have hpow : (R/h)^(d+1) ≤ R/h := pow_le_of_le_one (by positivity) hRh1 (by omega)
    have hinv : ((1+D/h)^20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by
      have : 0 ≤ D/h := by positivity
      linarith))
    calc (s/R)^(d+1) * (R/h)^(d+1) * ((1+D/h)^20)⁻¹
        ≤ (s/R)^(d+1) * (R/h) * 1 := by gcongr
      _ ≤ 2^20 * (s/R)^(d+1) * (R/h) := by nlinarith [pow_nonneg hsR (d+1), div_pos hR hh]
  · -- min = h/R
    rw [min_eq_right (by rw [div_le_div_iff₀ hR hh]; nlinarith)]
    have hhR1 : h/R ≤ 1 := (div_le_one hR).mpr hRh.le
    have hge : R/(2*h) ≤ 1 + D/h := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 + D/h) * (2*h) = 2*h + 2*D := by field_simp
      rw [this]; linarith
    have hinv : ((1+D/h)^20)⁻¹ ≤ ((R/(2*h))^20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 20)
    have hsplit : (h/R)^20 = (h/R)^(d+1) * (h/R)^(20-(d+1)) := by
      rw [← pow_add]; congr 1; omega
    have hpow : (h/R)^(20-(d+1)) ≤ h/R := pow_le_of_le_one (by positivity) hhR1 (by omega)
    have key : (s/h)^(d+1) * ((R/(2*h))^20)⁻¹ = 2^20 * (s/R)^(d+1) * (h/R)^(20-(d+1)) := by
      have : ((R/(2*h))^20)⁻¹ = 2^20 * (h/R)^20 := by
        rw [← inv_pow, inv_div, div_pow, mul_pow, div_pow]; field_simp
      rw [this, hsplit]
      have : (s/h)^(d+1) * (h/R)^(d+1) = (s/R)^(d+1) := by
        rw [← mul_pow]; congr 1; field_simp
      calc (s/h)^(d+1) * (2^20 * ((h/R)^(d+1) * (h/R)^(20-(d+1))))
          = 2^20 * ((s/h)^(d+1) * (h/R)^(d+1)) * (h/R)^(20-(d+1)) := by ring
        _ = _ := by rw [this]
    calc (s/h)^(d+1) * ((1+D/h)^20)⁻¹ ≤ (s/h)^(d+1) * ((R/(2*h))^20)⁻¹ := by gcongr
      _ = 2^20 * (s/R)^(d+1) * (h/R)^(20-(d+1)) := key
      _ ≤ 2^20 * (s/R)^(d+1) * (h/R) := by gcongr

lemma bcb_small (d : ℕ) (hd : d ≤ 2) (s h D ρ : ℝ) (hh : 0 < h) (hhs : h < s)
    (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hρD : ρ ≤ D + h) :
    badCoefficientBound d s h D ≤ 2^20 * (s/(ρ+s))^(d+1) * (h/s) := by
  have hs : 0 < s := by linarith
  set R := ρ + s with hRdef
  have hR : 0 < R := by linarith
  unfold badCoefficientBound
  rw [ite_eq_right (not_le.mpr hhs)]
  have hRD : R ≤ 2 * (D + s) := by linarith
  have hDs : 0 < D + s := by linarith
  have e1 : (D+s)^(-20:ℤ) = ((D+s)^20)⁻¹ := by
    rw [show (-20:ℤ) = -((20:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [e1]
  have hinv : ((D+s)^20)⁻¹ ≤ ((R/2)^20)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 20)
  have hsR1 : s/R ≤ 1 := (div_le_one hR).mpr (by linarith)
  have hhs1 : h/s ≤ 1 := (div_le_one hs).mpr hhs.le
  -- s^d h^(20-d) (2/R)^20 = 2^20 (s/R)^(d+1) (h/s)^(20-d) (s/R)^(19-d)
  have key : s^d * h^(20-d) * ((R/2)^20)⁻¹ =
      2^20 * (s/R)^(d+1) * ((h/s)^(20-d) * (s/R)^(19-d)) := by
    have h20 : (20 - d) = (19 - d) + 1 := by omega
    have hR20 : R^20 = R^(d+1) * R^(19-d) := by rw [← pow_add]; congr 1; omega
    rw [← inv_pow, inv_div, div_pow, div_pow, div_pow, div_pow, hR20]
    field_simp
    rw [h20, pow_succ, pow_succ]
    ring
  calc s^d * h^(20-d) * ((D+s)^20)⁻¹ ≤ s^d * h^(20-d) * ((R/2)^20)⁻¹ := by gcongr
    _ = 2^20 * (s/R)^(d+1) * ((h/s)^(20-d) * (s/R)^(19-d)) := key
    _ ≤ 2^20 * (s/R)^(d+1) * ((h/s) * 1) := by
        gcongr
        · exact pow_le_of_le_one (by positivity) hhs1 (by omega)
        · exact pow_le_one₀ (by positivity) hsR1
    _ = 2^20 * (s/R)^(d+1) * (h/s) := by ring

/-- Summing the coefficient bounds of one bad cube over the packet scales. -/
theorem bad_cube_dyadic_scale_sum {d : ℕ} (hd : d = 1 ∨ d = 2) : ∃ C > 0,
    ∀ (P : Finset (Cube d)) (B : Cube d) (x : X d),
    (∀ Q ∈ P, Q.grid = B.grid ∧ x ∈ Q.set ∧ ¬ Q.set ⊆ B.dilate 5) →
    (∑ Q ∈ P, badCoefficientBound d B.side Q.side (cubeDist B Q)) ≤
      C*(B.side/(pointCubeDist x B+B.side))^(d+1) := by
  have hd2 : d ≤ 2 := by omega
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨2^20 * 6, by norm_num, ?_⟩
  intro P B x hP
  set s := B.side with hsdef
  set ρ := pointCubeDist x B
  set R := ρ + s with hRdef
  have hs : 0 < s := pow2_pos _
  have hρ : 0 ≤ ρ := pointCubeDist_nonneg x B
  have hR : 0 < R := by linarith
  set A := (s/R)^(d+1)
  have hA : 0 ≤ A := by positivity
  -- termwise bound as a function of the scale
  set g : ℤ → ℝ := fun k ↦
    if B.k ≤ k then 2^20 * A * min (R / pow2 k) (pow2 k / R) else 2^20 * A * (pow2 k / s)
  have hterm : ∀ Q ∈ P, badCoefficientBound d s Q.side (cubeDist B Q) ≤ g Q.k := by
    intro Q hQ
    obtain ⟨-, hxQ, -⟩ := hP Q hQ
    have hρD := pointCubeDist_le x B Q hxQ
    have hD := cubeDist_nonneg' B Q
    have hQs : Q.side = pow2 Q.k := rfl
    simp only [g]
    split_ifs with hk
    · have hsh : s ≤ Q.side := by
        rw [hsdef, hQs]; unfold Cube.side pow2
        exact zpow_le_zpow_right₀ (by norm_num) hk
      have := bcb_large d hd2 s Q.side (cubeDist B Q) ρ hs hsh hD hρ hρD
      rwa [hQs] at this
    · have hhs : Q.side < s := by
        rw [hsdef, hQs]; unfold Cube.side pow2
        exact zpow_lt_zpow_right₀ (by norm_num) (lt_of_not_ge hk)
      have := bcb_small d hd2 s Q.side (cubeDist B Q) ρ (pow2_pos _) hhs hD hρ hρD
      rwa [hQs] at this
  have hinj : Set.InjOn Cube.k (P : Set (Cube d)) := by
    intro Q₁ h₁ Q₂ h₂ hk
    obtain ⟨g₁, x₁, -⟩ := hP Q₁ h₁
    obtain ⟨g₂, x₂, -⟩ := hP Q₂ h₂
    exact Cube.eq_of_k_eq Q₁ Q₂ x (g₁.trans g₂.symm) hk x₁ x₂
  calc ∑ Q ∈ P, badCoefficientBound d s Q.side (cubeDist B Q)
      ≤ ∑ Q ∈ P, g Q.k := Finset.sum_le_sum hterm
    _ = ∑ k ∈ P.image Cube.k, g k := (Finset.sum_image hinj).symm
    _ = ∑ k ∈ (P.image Cube.k).filter (fun k ↦ B.k ≤ k), g k +
        ∑ k ∈ (P.image Cube.k).filter (fun k ↦ ¬ B.k ≤ k), g k :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 2^20 * A * 4 + 2^20 * A * 2 := by
        apply add_le_add
        · rw [Finset.sum_congr rfl (g := fun k ↦ 2^20 * A * min (R / pow2 k) (pow2 k / R))
            (fun k hk ↦ by simp only [g, ite_eq_left (Finset.mem_filter.mp hk).2])]
          rw [← Finset.mul_sum]
          gcongr
          exact sum_min_dyadic_le _ R hR
        · rw [Finset.sum_congr rfl (g := fun k ↦ 2^20 * A * (pow2 k / s))
            (fun k hk ↦ by simp only [g, ite_eq_right (Finset.mem_filter.mp hk).2])]
          rw [← Finset.mul_sum]
          gcongr
          apply sum_pow2_div_le _ s hs
          intro k hk
          have := lt_of_not_ge (Finset.mem_filter.mp hk).2
          rw [hsdef]; unfold Cube.side pow2
          exact zpow_le_zpow_right₀ (by norm_num) this.le
    _ = 2^20 * 6 * (s/(ρ+s))^(d+1) := by ring

lemma v12c_v10_center_apply {d : ℕ} (B : Cube d) (i : Fin d) :
    B.center i = (B.axis i).left + B.side / 2 := by
  simp [Cube.center, Cell.center, Cell.length, Cube.side, Cube.axis]

lemma v12c_v10_norm_sub_center_le {d : ℕ} (hd : d ≤ 2) (B : Cube d) (y : X d) (hy : y ∈ B.set) :
    ‖y - B.center‖ ≤ B.side := by
  have hp : 0 < B.side := pow2_pos _
  rw [EuclideanSpace.norm_eq]
  have hi : ∀ i, ‖(y - B.center) i‖ ^ 2 ≤ (B.side / 2) ^ 2 := by
    intro i
    have hyi := hy i
    rw [Cell.set_eq] at hyi
    have h1 := hyi.1
    have h2 : y i < (B.axis i).left + B.side := hyi.2
    have : (y - B.center) i = y i - B.center i := by simp
    rw [this, v12c_v10_center_apply, Real.norm_eq_abs, sq_abs]
    have hab : |y i - ((B.axis i).left + B.side / 2)| ≤ B.side / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc (y i - ((B.axis i).left + B.side / 2)) ^ 2
        = |y i - ((B.axis i).left + B.side / 2)| ^ 2 := (sq_abs _).symm
      _ ≤ (B.side / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hsum : ∑ i, ‖(y - B.center) i‖ ^ 2 ≤ B.side ^ 2 := by
    calc ∑ i, ‖(y - B.center) i‖ ^ 2 ≤ ∑ _i : Fin d, (B.side / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => hi i
      _ = d * (B.side / 2) ^ 2 := by simp
      _ ≤ B.side ^ 2 := by
          have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
          nlinarith [sq_nonneg B.side]
  calc √(∑ i, ‖(y - B.center) i‖ ^ 2) ≤ √(B.side ^ 2) := Real.sqrt_le_sqrt hsum
    _ = B.side := Real.sqrt_sq hp.le

/-! ### Geometry -/

lemma v12_norm_le_sup {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (x y : X d) :
    ‖x - y‖ ≤ 2 * ⨆ i : Fin d, |x i - y i| := by
  set m := ⨆ i : Fin d, |x i - y i| with hm
  have hm0 : 0 ≤ m := supDist_nonneg x y
  have hle : ∀ i, |x i - y i| ≤ m := fun i =>
    le_ciSup (f := fun i ↦ |x i - y i|) (Finite.bddAbove_range _) i
  rw [EuclideanSpace.norm_eq]
  have hi : ∀ i, ‖(x - y) i‖ ^ 2 ≤ m ^ 2 := by
    intro i
    have : (x - y) i = x i - y i := by simp
    rw [this, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have hsum : ∑ i, ‖(x - y) i‖ ^ 2 ≤ (2 * m) ^ 2 := by
    calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin d, m ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = d * m ^ 2 := by simp
      _ ≤ (2 * m) ^ 2 := by
          have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
          nlinarith [sq_nonneg m]
  calc √(∑ i, ‖(x - y) i‖ ^ 2) ≤ √((2 * m) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * m := Real.sqrt_sq (by positivity)

lemma v12_norm_sub_center {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (Q : Cube d) (y : X d) :
    ‖y - Q.center‖ ≤ 2 * pointCubeDist y Q + Q.side := by
  have key : ∀ q ∈ Q.set, ‖y - Q.center‖ ≤ 2 * (⨆ i : Fin d, |y i - q i|) + Q.side := by
    intro q hq
    calc ‖y - Q.center‖ ≤ ‖y - q‖ + ‖q - Q.center‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (⨆ i : Fin d, |y i - q i|) + Q.side :=
          add_le_add (v12_norm_le_sup hd y q) (v12c_v10_norm_sub_center_le hd Q q hq)
  have : (‖y - Q.center‖ - Q.side) / 2 ≤ pointCubeDist y Q := by
    unfold pointCubeDist
    refine le_csInf ⟨_, _, Cube.corner_mem Q, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    have := key q hq
    linarith
  linarith

/-- `sup_i |x_i - y_i| ≤ dist(x,Q) + side(Q)` for `y ∈ Q`. -/
lemma v12_sup_le {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) (x y : X d) (hy : y ∈ Q.set) :
    (⨆ i : Fin d, |x i - y i|) ≤ pointCubeDist x Q + Q.side := by
  have : (⨆ i : Fin d, |x i - y i|) - Q.side ≤ pointCubeDist x Q := by
    unfold pointCubeDist
    refine le_csInf ⟨_, _, Cube.corner_mem Q, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    have h1 := supDist_triangle x q y
    have h2 := supDist_le_side Q q y hq hy
    linarith
  linarith

lemma v12_pcd_le {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) (x x' : X d) :
    pointCubeDist x Q ≤ pointCubeDist x' Q + dist x x' := by
  have hsup : (⨆ i : Fin d, |x i - x' i|) ≤ dist x x' := by
    refine ciSup_le fun i => ?_
    rw [dist_eq_norm]
    have h := PiLp.norm_apply_le (x - x') i
    have e : (x - x') i = x i - x' i := by simp
    rw [e, Real.norm_eq_abs] at h
    exact h
  have hbdd : BddBelow {r | ∃ y ∈ Q.set, r = ⨆ i : Fin d, |x i - y i|} :=
    ⟨0, by rintro r ⟨y, -, rfl⟩; exact supDist_nonneg x y⟩
  have : pointCubeDist x Q - dist x x' ≤ pointCubeDist x' Q := by
    unfold pointCubeDist
    refine le_csInf ⟨_, _, Cube.corner_mem Q, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    have h1 : pointCubeDist x Q ≤ ⨆ i : Fin d, |x i - q i| := csInf_le hbdd ⟨q, hq, rfl⟩
    have h2 := supDist_triangle x x' q
    unfold pointCubeDist at h1
    linarith
  linarith

lemma v12_pcd_measurable {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) :
    Measurable (fun x : X d => pointCubeDist x Q) :=
  (LipschitzWith.of_le_add (fun x x' => v12_pcd_le Q x x')).continuous.measurable

lemma v12_kernel_measurable {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) :
    Measurable (fun x : X d => (Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) :=
  (measurable_const.div ((v12_pcd_measurable Q).add_const _)).pow_const _

lemma v12_kernel_nonneg {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) (x : X d) :
    0 ≤ (Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1) := by
  have := pointCubeDist_nonneg x Q
  have := pow2_pos Q.k
  unfold Cube.side
  positivity

lemma v12_marc_measurable {d : ℕ} [Nonempty (Fin d)] (B : Finset (Cube d)) :
    Measurable (marcinkiewicz B) := by
  unfold marcinkiewicz
  exact Finset.measurable_sum _ fun Q _ => v12_kernel_measurable Q

lemma v12_marc_nonneg {d : ℕ} [Nonempty (Fin d)] (B : Finset (Cube d)) (x : X d) :
    0 ≤ marcinkiewicz B x :=
  Finset.sum_nonneg fun Q _ => v12_kernel_nonneg Q x

/-! ### Square integrability of one kernel -/

lemma v12_w_int {d : ℕ} (n : ℕ) (hn : d < n) :
    Integrable (fun y : X d => ((1 + ‖y‖) ^ n)⁻¹) := by
  have h := integrable_one_add_norm (E := X d) (μ := volume) (r := n)
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hn)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma v12_wshift_int {d : ℕ} (n : ℕ) (hn : d < n) (c : X d) (h : ℝ) (hh : 0 < h) :
    Integrable (fun y : X d => ((1 + ‖y - c‖ / h) ^ n)⁻¹) := by
  have e : ∀ y : X d, ((1 + ‖y - c‖ / h) ^ n)⁻¹ =
      (fun y : X d => ((1 + ‖y‖) ^ n)⁻¹) (h⁻¹ • (y - c)) := by
    intro y
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    rw [div_eq_inv_mul]
  simp_rw [e]
  exact ((v12_w_int n hn).comp_smul (inv_ne_zero hh.ne')).comp_sub_right c

lemma v12_kernel_sq_le {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (Q : Cube d) (x : X d) :
    ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) ^ 2 ≤
      2 ^ (2*(d+1)) * ((1 + ‖x - Q.center‖ / Q.side) ^ (2*(d+1)))⁻¹ := by
  have hs : 0 < Q.side := pow2_pos _
  have hρ := pointCubeDist_nonneg x Q
  set t := pointCubeDist x Q + Q.side
  set b := 1 + ‖x - Q.center‖ / Q.side
  have ht : 0 < t := by positivity
  have hb : 0 < b := by positivity
  have hbt : b ≤ 2 * (t / Q.side) := by
    have h1 := v12_norm_sub_center hd Q x
    have : ‖x - Q.center‖ / Q.side ≤ (2 * pointCubeDist x Q + Q.side) / Q.side :=
      div_le_div_of_nonneg_right h1 hs.le
    have e1 : (2 * pointCubeDist x Q + Q.side) / Q.side = 2 * (t / Q.side) - 1 := by
      simp only [t]; field_simp; ring
    simp only [b]; linarith
  have hst : Q.side / t ≤ 2 / b := by
    rw [div_le_div_iff₀ ht hb]
    have : b * Q.side ≤ 2 * t := by
      have := mul_le_mul_of_nonneg_right hbt hs.le
      rwa [mul_assoc, div_mul_cancel₀ _ hs.ne'] at this
    linarith
  rw [← pow_mul, mul_comm (d+1) 2]
  calc (Q.side / t) ^ (2*(d+1)) ≤ (2 / b) ^ (2*(d+1)) :=
        pow_le_pow_left₀ (by positivity) hst _
    _ = _ := by rw [div_pow, div_eq_mul_inv]

lemma v12_marc_sq_lt_top {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (B : Finset (Cube d)) :
    ∫⁻ x, ENNReal.ofReal ((marcinkiewicz B x) ^ 2) < ∞ := by
  set G : X d → ℝ := fun x => (B.card : ℝ) * ∑ Q ∈ B,
    2 ^ (2*(d+1)) * ((1 + ‖x - Q.center‖ / Q.side) ^ (2*(d+1)))⁻¹
  have hG : Integrable G := by
    refine (integrable_finsetSum _ fun Q _ => ?_).const_mul _
    exact (v12_wshift_int _ (by omega) Q.center Q.side (pow2_pos _)).const_mul _
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hG.lintegral_lt_top
  unfold marcinkiewicz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ))
    (fun Q => (Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => v12_kernel_sq_le hd Q x)
    (by positivity)

/-! ### The kernel against a nonnegative function -/

def v12_box {d : ℕ} (y : X d) (r : ℝ) : Set (X d) := {x | ∀ i, |x i - y i| ≤ r}

lemma v12_box_meas {d : ℕ} (y : X d) (r : ℝ) : MeasurableSet (v12_box y r) := by
  have : v12_box y r = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Icc (y i - r) (y i + r)) := by
    ext x
    simp only [v12_box, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, mem_Icc,
      Set.mem_ofPred_eq, abs_le]
    refine forall_congr' fun i => ?_
    change _ ↔ y i - r ≤ x i ∧ x i ≤ y i + r
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

lemma v12_box_le {d : ℕ} (h : X d → ℝ) (y : X d) (r : ℝ) (hr : 0 < r) :
    ∫⁻ x in v12_box y r, ENNReal.ofReal |h x| ≤ ENNReal.ofReal ((2*r)^d) * cubeMaximal h y := by
  have hle : (∫⁻ x in v12_box y r, ENNReal.ofReal |h x|) / ENNReal.ofReal ((2*r)^d) ≤
      cubeMaximal h y := by
    unfold cubeMaximal
    refine le_trans ?_ (le_iSup _ y)
    refine le_trans ?_ (le_iSup _ r)
    refine le_trans ?_ (le_iSup _ hr)
    refine le_trans ?_ (le_iSup _ (fun i => by simp [hr.le]))
    exact le_rfl
  rw [mul_comm]
  exact (ENNReal.div_le_iff (by simp; positivity) ENNReal.ofReal_ne_top).mp hle

lemma v12_pointwise {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) (y : X d) (hy : y ∈ Q.set) (x : X d) :
    ENNReal.ofReal ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) ≤
      ∑' j : ℕ, ENNReal.ofReal (2 ^ (d+1) * ((1/2:ℝ) ^ j) ^ (d+1)) *
        (v12_box y (2 ^ j * Q.side)).indicator 1 x := by
  have hs : 0 < Q.side := pow2_pos _
  have hρ := pointCubeDist_nonneg x Q
  set t := pointCubeDist x Q + Q.side with htdef
  have ht : 0 < t := by positivity
  have hex : ∃ j : ℕ, t ≤ 2 ^ j * Q.side := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / Q.side) (one_lt_two : (1:ℝ) < 2)
    exact ⟨n, by rw [div_lt_iff₀ hs] at hn; linarith⟩
  set j := Nat.find hex
  have hj : t ≤ 2 ^ j * Q.side := Nat.find_spec hex
  have hxE : x ∈ v12_box y (2 ^ j * Q.side) := by
    intro i
    have := v12_sup_le Q x y hy
    exact (le_ciSup (f := fun i ↦ |x i - y i|) (Finite.bddAbove_range _) i).trans
      (this.trans hj)
  have hst : Q.side / t ≤ 2 * (1/2:ℝ) ^ j := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hsucc
    · rw [h0, pow_zero, mul_one, div_le_iff₀ ht]; linarith
    · have hmin := Nat.find_min hex (show j - 1 < j by omega)
      push Not at hmin
      have hp : (0:ℝ) < 2 ^ (j-1) * Q.side := by positivity
      calc Q.side / t ≤ Q.side / (2 ^ (j-1) * Q.side) :=
            div_le_div_of_nonneg_left hs.le hp hmin.le
        _ = (1/2:ℝ) ^ (j-1) := by rw [one_div_pow]; field_simp
        _ = 2 * (1/2:ℝ) ^ j := by
            rw [hsucc, Nat.succ_sub_one, pow_succ]; ring
  refine le_trans ?_ (ENNReal.le_tsum j)
  rw [indicator_of_mem hxE, Pi.one_apply, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (Q.side / t) ^ (d+1) ≤ (2 * (1/2:ℝ) ^ j) ^ (d+1) :=
        pow_le_pow_left₀ (by positivity) hst _
    _ = _ := by rw [mul_pow]

lemma v12_key_point {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) (h : X d → ℝ) (hh : Measurable h)
    (y : X d) (hy : y ∈ Q.set) :
    ∫⁻ x, ENNReal.ofReal ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) *
        ENNReal.ofReal |h x| ≤
      ENNReal.ofReal (2 ^ (2*d+2) * Q.side ^ d) * cubeMaximal h y := by
  have hs : 0 < Q.side := pow2_pos _
  have hhm : Measurable fun x => ENNReal.ofReal |h x| :=
    (continuous_abs.measurable.comp hh).ennreal_ofReal
  set a : ℕ → ℝ := fun j => 2 ^ (d+1) * ((1/2:ℝ) ^ j) ^ (d+1)
  calc ∫⁻ x, ENNReal.ofReal ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) *
        ENNReal.ofReal |h x|
      ≤ ∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (a j) *
          ((v12_box y (2 ^ j * Q.side)).indicator (fun x => ENNReal.ofReal |h x|) x) := by
        refine lintegral_mono fun x => ?_
        refine (mul_le_mul_left (v12_pointwise Q y hy x) _).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun j => ?_
        by_cases hx : x ∈ v12_box y (2 ^ j * Q.side)
        · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, zero_mul]
    _ = ∑' j : ℕ, ENNReal.ofReal (a j) *
          ∫⁻ x in v12_box y (2 ^ j * Q.side), ENNReal.ofReal |h x| := by
        rw [lintegral_tsum fun j => ?_]
        · refine tsum_congr fun j => ?_
          rw [lintegral_const_mul _ (hhm.indicator (v12_box_meas _ _)),
            lintegral_indicator (v12_box_meas _ _)]
        · exact ((hhm.indicator (v12_box_meas _ _)).const_mul _).aemeasurable
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (a j) *
          (ENNReal.ofReal ((2 * (2 ^ j * Q.side)) ^ d) * cubeMaximal h y) := by
        refine ENNReal.tsum_le_tsum fun j => mul_le_mul_right ?_ _
        exact v12_box_le h y _ (by positivity)
    _ = ∑' j : ℕ, ENNReal.ofReal (2 ^ (2*d+1) * Q.side ^ d) * ENNReal.ofReal ((1/2:ℝ) ^ j) *
          cubeMaximal h y := by
        refine tsum_congr fun j => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have huv : (1/2:ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
        simp only [a]
        rw [mul_pow, mul_pow]
        have e : ((1/2:ℝ) ^ j) ^ (d+1) * (2 ^ j) ^ d = (1/2:ℝ) ^ j * ((1/2:ℝ) ^ j * 2 ^ j) ^ d := by
          ring
        calc 2 ^ (d+1) * ((1/2:ℝ) ^ j) ^ (d+1) * (2 ^ d * ((2 ^ j) ^ d * Q.side ^ d))
            = 2 ^ (d+1) * 2 ^ d * Q.side ^ d * (((1/2:ℝ) ^ j) ^ (d+1) * (2 ^ j) ^ d) := by ring
          _ = 2 ^ (2*d+1) * Q.side ^ d * (1/2:ℝ) ^ j := by
              rw [e, huv, one_pow, mul_one]; ring
    _ = ENNReal.ofReal (2 ^ (2*d+1) * Q.side ^ d) * ENNReal.ofReal (∑' j : ℕ, (1/2:ℝ) ^ j) *
          cubeMaximal h y := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
          ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) summable_geometric_two]
    _ = ENNReal.ofReal (2 ^ (2*d+2) * Q.side ^ d) * cubeMaximal h y := by
        rw [tsum_geometric_two, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

lemma v12_key {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) (h : X d → ℝ) (hh : Measurable h) :
    ∫⁻ x, ENNReal.ofReal ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) *
        ENNReal.ofReal |h x| ≤
      ENNReal.ofReal (2 ^ (2*d+2)) * ∫⁻ y in Q.set, cubeMaximal h y := by
  have hs : 0 < Q.side := pow2_pos _
  set I := ∫⁻ x, ENNReal.ofReal ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) *
        ENNReal.ofReal |h x|
  have hvol : volume Q.set = ENNReal.ofReal (Q.side ^ d) := Cube.volume_set Q
  have h1 : I * ENNReal.ofReal (Q.side ^ d) ≤
      ENNReal.ofReal (2 ^ (2*d+2)) * (∫⁻ y in Q.set, cubeMaximal h y) *
        ENNReal.ofReal (Q.side ^ d) := by
    calc I * ENNReal.ofReal (Q.side ^ d) = ∫⁻ _ in Q.set, I := by
          rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ y in Q.set, ENNReal.ofReal (2 ^ (2*d+2) * Q.side ^ d) * cubeMaximal h y := by
          refine lintegral_mono_ae ?_
          exact (ae_restrict_iff' (Cube.measurableSet Q)).mpr
            (Eventually.of_forall fun y hy => v12_key_point Q h hh y hy)
      _ = ENNReal.ofReal (2 ^ (2*d+2) * Q.side ^ d) * ∫⁻ y in Q.set, cubeMaximal h y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
  exact (ENNReal.mul_le_mul_iff_left (by simp; positivity) ENNReal.ofReal_ne_top).mp h1

/-- The Marcinkiewicz function has an `L²` bound in dimensions one and two. Finite version; the countable version follows by monotone convergence. -/
theorem marcinkiewicz_l2_dimension_one_two {d : ℕ} (hd : d = 1 ∨ d = 2) :
    ∃ C > 0, ∀ B : Finset (Cube d), (B : Set (Cube d)).PairwiseDisjoint Cube.set →
      (∫⁻ x, ENNReal.ofReal ((marcinkiewicz B x)^2)) ≤ ENNReal.ofReal (C*∑ Q ∈ B, Q.vol) := by
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  have hd2 : d ≤ 2 := by rcases hd with h | h <;> omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨hmeasM, -, hstrong, -⟩ := Maximal.uncentered_and_strong_maximal_bounds.2.1 d
  obtain ⟨C₂, hC₂, hM2⟩ := hstrong 2 (by norm_num)
  set K := (2:ℝ) ^ (2*d+2) * C₂ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K ^ 2, by positivity, ?_⟩
  intro B hB
  set F := marcinkiewicz B
  have hFm : Measurable F := v12_marc_measurable B
  have hF0 : ∀ x, 0 ≤ F x := v12_marc_nonneg B
  set U := ⋃ Q ∈ B, Q.set
  have hUvol : volume U = ENNReal.ofReal (∑ Q ∈ B, Q.vol) := by
    rw [measure_biUnion_finset hB (fun Q _ => Cube.measurableSet Q)]
    simp_rw [Cube.volume_set]
    rw [ENNReal.ofReal_sum_of_nonneg (fun Q _ => by
      unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity)]
  set J := ∫⁻ x, ENNReal.ofReal ((F x) ^ 2)
  have hJ : J < ∞ := v12_marc_sq_lt_top hd2 B
  have hMm : Measurable (cubeMaximal F) := hmeasM F hFm
  -- Step 1: duality with the maximal function
  have h1 : J ≤ ENNReal.ofReal (2 ^ (2*d+2)) * ∫⁻ y in U, cubeMaximal F y := by
    calc J = ∫⁻ x, ∑ Q ∈ B, ENNReal.ofReal ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) *
          ENNReal.ofReal |F x| := by
          refine lintegral_congr fun x => ?_
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun Q _ => v12_kernel_nonneg Q x),
            ← ENNReal.ofReal_mul (Finset.sum_nonneg fun Q _ => v12_kernel_nonneg Q x),
            abs_of_nonneg (hF0 x), sq]
          rfl
      _ = ∑ Q ∈ B, ∫⁻ x, ENNReal.ofReal ((Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)) *
          ENNReal.ofReal |F x| := by
          rw [lintegral_finsetSum]
          intro Q _
          exact (v12_kernel_measurable Q).ennreal_ofReal.mul
            (continuous_abs.measurable.comp hFm).ennreal_ofReal
      _ ≤ ∑ Q ∈ B, ENNReal.ofReal (2 ^ (2*d+2)) * ∫⁻ y in Q.set, cubeMaximal F y :=
          Finset.sum_le_sum fun Q _ => v12_key Q F hFm
      _ = ENNReal.ofReal (2 ^ (2*d+2)) * ∫⁻ y in U, cubeMaximal F y := by
          rw [← Finset.mul_sum, lintegral_biUnion_finset hB (fun Q _ => Cube.measurableSet Q)]
  -- Step 2: Cauchy-Schwarz on U
  have h2 : ∫⁻ y in U, cubeMaximal F y ≤
      (volume U) ^ (1/2:ℝ) * (∫⁻ y, (cubeMaximal F y) ^ (2:ℝ)) ^ (1/2:ℝ) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict U) Real.HolderConjugate.two_two
      (f := fun _ => 1) (g := cubeMaximal F) aemeasurable_const hMm.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
      MeasurableSet.univ, univ_inter] at this
    refine this.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral U _)
      (by norm_num)) _)
  -- Step 3: the maximal L² bound
  have hJeq : ∫⁻ x, ‖F x‖ₑ ^ (2:ℝ) = J := by
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hF0 x), ENNReal.ofReal_pow (hF0 x)]
    norm_cast
  have h3 : (∫⁻ y, (cubeMaximal F y) ^ (2:ℝ)) ^ (1/2:ℝ) ≤ ENNReal.ofReal C₂ * J ^ (1/2:ℝ) := by
    have := hM2 F hFm
    unfold nonnegativeLpNorm at this
    rw [show ENNReal.ofReal 2 = 2 by simp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
      (by norm_num) hFm.aestronglyMeasurable, ENNReal.toReal_ofNat, hJeq] at this
    exact this
  have hall : J ≤ ENNReal.ofReal K * (volume U) ^ (1/2:ℝ) * J ^ (1/2:ℝ) := by
    calc J ≤ ENNReal.ofReal (2 ^ (2*d+2)) * ((volume U) ^ (1/2:ℝ) *
          (ENNReal.ofReal C₂ * J ^ (1/2:ℝ))) := by
          refine h1.trans (mul_le_mul_right (h2.trans ?_) _)
          exact mul_le_mul_right h3 _
      _ = ENNReal.ofReal K * (volume U) ^ (1/2:ℝ) * J ^ (1/2:ℝ) := by
          rw [hK, ENNReal.ofReal_mul (by positivity)]; ring
  -- Step 4: real arithmetic
  set v := ∑ Q ∈ B, Q.vol
  have hv : 0 ≤ v := Finset.sum_nonneg fun Q _ => by
    unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity
  rw [hUvol] at hall
  have hreal : J.toReal ≤ K * √v * √J.toReal := by
    have := ENNReal.toReal_mono (by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_
      · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hJ.ne) hall
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0.le,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hv,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at this
    exact this
  have hJ0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  have hsq : J.toReal ≤ K ^ 2 * v := by
    set a := √J.toReal
    have ha : a * a = J.toReal := Real.mul_self_sqrt hJ0
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hsv : √v * √v = v := Real.mul_self_sqrt hv
    have hsv0 : 0 ≤ √v := Real.sqrt_nonneg _
    have hle : a ≤ K * √v := by
      rcases eq_or_lt_of_le ha0 with h0 | hpos
      · rw [← h0]; positivity
      · have : a * a ≤ (K * √v) * a := by rw [ha]; linarith
        exact le_of_mul_le_mul_right this hpos
    calc J.toReal = a * a := ha.symm
      _ ≤ (K * √v) * (K * √v) := mul_le_mul hle hle ha0 (by positivity)
      _ = K ^ 2 * v := by rw [show (K * √v) * (K * √v) = K ^ 2 * (√v * √v) by ring, hsv]
  calc J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal hJ.ne).symm
    _ ≤ ENNReal.ofReal (K ^ 2 * v) := ENNReal.ofReal_le_ofReal hsq

lemma v13c_v10_center_apply {d : ℕ} (B : Cube d) (i : Fin d) :
    B.center i = (B.axis i).left + B.side / 2 := by
  simp [Cube.center, Cell.center, Cell.length, Cube.side, Cube.axis]

lemma v13c_v10_norm_sub_center_le {d : ℕ} (hd : d ≤ 2) (B : Cube d) (y : X d) (hy : y ∈ B.set) :
    ‖y - B.center‖ ≤ B.side := by
  have hp : 0 < B.side := pow2_pos _
  rw [EuclideanSpace.norm_eq]
  have hi : ∀ i, ‖(y - B.center) i‖ ^ 2 ≤ (B.side / 2) ^ 2 := by
    intro i
    have hyi := hy i
    rw [Cell.set_eq] at hyi
    have h1 := hyi.1
    have h2 : y i < (B.axis i).left + B.side := hyi.2
    have : (y - B.center) i = y i - B.center i := by simp
    rw [this, v13c_v10_center_apply, Real.norm_eq_abs, sq_abs]
    have hab : |y i - ((B.axis i).left + B.side / 2)| ≤ B.side / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc (y i - ((B.axis i).left + B.side / 2)) ^ 2
        = |y i - ((B.axis i).left + B.side / 2)| ^ 2 := (sq_abs _).symm
      _ ≤ (B.side / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hsum : ∑ i, ‖(y - B.center) i‖ ^ 2 ≤ B.side ^ 2 := by
    calc ∑ i, ‖(y - B.center) i‖ ^ 2 ≤ ∑ _i : Fin d, (B.side / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => hi i
      _ = d * (B.side / 2) ^ 2 := by simp
      _ ≤ B.side ^ 2 := by
          have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
          nlinarith [sq_nonneg B.side]
  calc √(∑ i, ‖(y - B.center) i‖ ^ 2) ≤ √(B.side ^ 2) := Real.sqrt_le_sqrt hsum
    _ = B.side := Real.sqrt_sq hp.le

/-! ### Geometry -/

lemma v13_norm_le_sup {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (x y : X d) :
    ‖x - y‖ ≤ 2 * ⨆ i : Fin d, |x i - y i| := by
  set m := ⨆ i : Fin d, |x i - y i| with hm
  have hm0 : 0 ≤ m := supDist_nonneg x y
  have hle : ∀ i, |x i - y i| ≤ m := fun i =>
    le_ciSup (f := fun i ↦ |x i - y i|) (Finite.bddAbove_range _) i
  rw [EuclideanSpace.norm_eq]
  have hi : ∀ i, ‖(x - y) i‖ ^ 2 ≤ m ^ 2 := by
    intro i
    have : (x - y) i = x i - y i := by simp
    rw [this, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have hsum : ∑ i, ‖(x - y) i‖ ^ 2 ≤ (2 * m) ^ 2 := by
    calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin d, m ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = d * m ^ 2 := by simp
      _ ≤ (2 * m) ^ 2 := by
          have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
          nlinarith [sq_nonneg m]
  calc √(∑ i, ‖(x - y) i‖ ^ 2) ≤ √((2 * m) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * m := Real.sqrt_sq (by positivity)

lemma v13_norm_sub_center {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (Q : Cube d) (y : X d) :
    ‖y - Q.center‖ ≤ 2 * pointCubeDist y Q + Q.side := by
  have key : ∀ q ∈ Q.set, ‖y - Q.center‖ ≤ 2 * (⨆ i : Fin d, |y i - q i|) + Q.side := by
    intro q hq
    calc ‖y - Q.center‖ ≤ ‖y - q‖ + ‖q - Q.center‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (⨆ i : Fin d, |y i - q i|) + Q.side :=
          add_le_add (v13_norm_le_sup hd y q) (v13c_v10_norm_sub_center_le hd Q q hq)
  have : (‖y - Q.center‖ - Q.side) / 2 ≤ pointCubeDist y Q := by
    unfold pointCubeDist
    refine le_csInf ⟨_, _, Cube.corner_mem Q, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    have := key q hq
    linarith
  linarith

lemma v13_far {d : ℕ} [Nonempty (Fin d)] (Q R : Cube d) (hQR : Q.set ⊆ R.set) (y : X d)
    (hy : y ∉ R.dilate 3) : R.side ≤ pointCubeDist y Q := by
  have hy' : ∃ i, y i ∉ (R.axis i).dilate 3 := by
    by_contra h
    push Not at h
    exact hy h
  obtain ⟨i, hi⟩ := hy'
  have hL : 0 < R.side := pow2_pos _
  unfold pointCubeDist
  refine le_csInf ⟨_, _, Cube.corner_mem Q, rfl⟩ ?_
  rintro r ⟨q, hq, rfl⟩
  have hqi := hQR hq i
  rw [Cell.set_eq] at hqi
  have h1 := hqi.1
  have h2 : q i < (R.axis i).left + R.side := hqi.2
  have hc : (R.axis i).center = (R.axis i).left + R.side / 2 := rfl
  have hlen : (R.axis i).length = R.side := rfl
  simp only [Cell.dilate, mem_Ico, not_and_or, not_le, not_lt, hc, hlen] at hi
  have : R.side ≤ |y i - q i| := by
    rcases hi with h | h
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact this.trans (le_ciSup (f := fun i ↦ |y i - q i|) (Finite.bddAbove_range _) i)

lemma v13_dilate_eq {d : ℕ} (R : Cube d) :
    R.dilate 3 = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico ((R.axis i).center - 3 * (R.axis i).length / 2)
        ((R.axis i).center + 3 * (R.axis i).length / 2)) := by
  ext x
  simp only [Cube.dilate, Cell.dilate, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma v13_dilate_meas {d : ℕ} (R : Cube d) : MeasurableSet (R.dilate 3) := by
  rw [v13_dilate_eq]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

lemma v13_dilate_volume {d : ℕ} (R : Cube d) :
    volume (R.dilate 3) = ENNReal.ofReal (3 ^ d * R.vol) := by
  rw [v13_dilate_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ i : Fin d, ((R.axis i).center + 3 * (R.axis i).length / 2) -
      ((R.axis i).center - 3 * (R.axis i).length / 2) = 3 * R.side := by
    intro i; show _ = 3 * pow2 R.k
    simp only [Cell.length, Cube.axis]; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Cube.vol, ← mul_pow, ENNReal.ofReal_pow (by have := pow2_pos R.k; unfold Cube.side; positivity)]

/-! ### Decay -/

lemma v13_decay {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (Q : Cube d) (y : X d) :
    (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) ≤
      ((1 + pointCubeDist y Q / Q.side) ^ 10)⁻¹ *
        (2 ^ 10 * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹) := by
  have hh : 0 < Q.side := pow2_pos _
  have hρ := pointCubeDist_nonneg y Q
  set a := 1 + pointCubeDist y Q / Q.side with ha
  set b := 1 + ‖y - Q.center‖ / Q.side with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hba : b ≤ 2 * a := by
    have h1 := v13_norm_sub_center hd Q y
    have : ‖y - Q.center‖ / Q.side ≤ (2 * pointCubeDist y Q + Q.side) / Q.side :=
      div_le_div_of_nonneg_right h1 hh.le
    have e : (2 * pointCubeDist y Q + Q.side) / Q.side = 2 * (pointCubeDist y Q / Q.side) + 1 := by
      field_simp
    rw [ha, hb]; linarith
  have e1 : a ^ (-20:ℤ) = (a ^ 10)⁻¹ * (a ^ 10)⁻¹ := by
    rw [zpow_neg, show (20:ℤ) = ((20:ℕ):ℤ) from rfl, zpow_natCast, ← mul_inv, ← pow_add]
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : (a ^ 10)⁻¹ ≤ ((b / 2) ^ 10)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 10)
  calc (a ^ 10)⁻¹ ≤ ((b / 2) ^ 10)⁻¹ := this
    _ = 2 ^ 10 * (b ^ 10)⁻¹ := by rw [div_pow, inv_div]; ring

lemma v13_decay_gen {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (Q : Cube d) (y : X d) :
    (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) ≤
      1 * (2 ^ 10 * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹) := by
  refine (v13_decay hd Q y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hh : 0 < Q.side := pow2_pos _
  have hρ := pointCubeDist_nonneg y Q
  have : 1 ≤ (1 + pointCubeDist y Q / Q.side) ^ 10 :=
    one_le_pow₀ (by have : 0 ≤ pointCubeDist y Q / Q.side := by positivity
                    linarith)
  exact inv_le_one_of_one_le₀ this

lemma v13_decay_far {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (Q : Cube d) (L : ℝ) (hL : 0 < L)
    (y : X d) (hy : L ≤ pointCubeDist y Q) :
    (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) ≤
      (Q.side / L) ^ 10 * (2 ^ 10 * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹) := by
  refine (v13_decay hd Q y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hh : 0 < Q.side := pow2_pos _
  have h1 : L / Q.side ≤ 1 + pointCubeDist y Q / Q.side := by
    have : L / Q.side ≤ pointCubeDist y Q / Q.side := div_le_div_of_nonneg_right hy hh.le
    linarith
  calc ((1 + pointCubeDist y Q / Q.side) ^ 10)⁻¹ ≤ ((L / Q.side) ^ 10)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 10)
    _ = (Q.side / L) ^ 10 := by rw [← inv_pow, inv_div]

/-! ### The comparison weight -/

lemma v13_w_int {d : ℕ} (hd : d ≤ 2) :
    Integrable (fun y : X d => ((1 + ‖y‖) ^ 10)⁻¹) := by
  have h := integrable_one_add_norm (E := X d) (μ := volume) (r := 10)
    (by rw [finrank_euclideanSpace_fin]; have : (d:ℝ) ≤ 2 := by exact_mod_cast hd
        linarith)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [Real.rpow_neg (by positivity)]
  norm_cast

lemma v13_w_eq {d : ℕ} (c : X d) (h : ℝ) (hh : 0 < h) (y : X d) :
    ((1 + ‖y - c‖ / h) ^ 10)⁻¹ = (fun y : X d => ((1 + ‖y‖) ^ 10)⁻¹) (h⁻¹ • (y - c)) := by
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  rw [div_eq_inv_mul]

lemma v13_wshift_int {d : ℕ} (hd : d ≤ 2) (c : X d) (h : ℝ) (hh : 0 < h) :
    Integrable (fun y : X d => ((1 + ‖y - c‖ / h) ^ 10)⁻¹) := by
  simp_rw [v13_w_eq c h hh]
  exact ((v13_w_int hd).comp_smul (inv_ne_zero hh.ne')).comp_sub_right c

lemma v13_wshift_integral {d : ℕ} (c : X d) (h : ℝ) (hh : 0 < h) :
    ∫ y : X d, ((1 + ‖y - c‖ / h) ^ 10)⁻¹ = h ^ d * ∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹ := by
  simp_rw [v13_w_eq c h hh]
  rw [integral_sub_right_eq_self (fun y : X d => ((1 + ‖h⁻¹ • y‖) ^ 10)⁻¹) c,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y : X d => ((1 + ‖y‖) ^ 10)⁻¹) hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

/-! ### Coefficient estimates -/

lemma v13_integrable {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (K : KernelFamily d) (A : ℝ)
    (hA : 0 < A) (hK : KernelBounds K A) (Q : Cube d) (hQ : Q ∈ K.cubes) (z : X d)
    (hz : z ∈ K.eligible Q) (f : X d → ℂ) (hf : AEStronglyMeasurable f volume) (M : ℝ)
    (hfM : ∀ᵐ y ∂volume, ‖f y‖ ≤ M) :
    Integrable (fun y => K.kernel Q z y * f y) := by
  obtain ⟨hdiff, hbd⟩ := hK.2 Q hQ z hz
  have hh : 0 < Q.side := pow2_pos _
  refine Integrable.mono' (((v13_wshift_int hd Q.center Q.side hh).const_mul
    (A * Q.side ^ (-(d:ℤ)) * 2 ^ 10 * M))) (hdiff.continuous.aestronglyMeasurable.mul hf) ?_
  filter_upwards [hfM] with y hy
  have hM : 0 ≤ M := (norm_nonneg _).trans hy
  rw [norm_mul]
  have hk := (hbd y).1
  have hd' := v13_decay_gen hd Q y
  have hc : 0 ≤ A * Q.side ^ (-(d:ℤ)) := by positivity
  calc ‖K.kernel Q z y‖ * ‖f y‖
      ≤ (A * Q.side ^ (-(d:ℤ)) * (1 * (2 ^ 10 * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹))) * M :=
        mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left hd' hc)) hy (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma v13_coeff_le {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (K : KernelFamily d) (A : ℝ)
    (hA : 0 < A) (hK : KernelBounds K A) (Q : Cube d) (hQ : Q ∈ K.cubes)
    (f : X d → ℂ) (M m : ℝ) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hfM : ∀ᵐ y ∂volume, ‖f y‖ ≤ M)
    (hfar : ∀ y, f y ≠ 0 → (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) ≤
      m * (2 ^ 10 * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹)) :
    K.coefficient Q f ≤
      ENNReal.ofReal (A * M * m * 2 ^ 10 * ∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹) := by
  unfold KernelFamily.coefficient
  refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨-, hbd⟩ := hK.2 Q hQ z hz
  have hh : 0 < Q.side := pow2_pos _
  have hint := (v13_wshift_int hd Q.center Q.side hh).const_mul
    (A * Q.side ^ (-(d:ℤ)) * M * m * 2 ^ 10)
  refine (norm_integral_le_of_norm_le hint ?_).trans (le_of_eq ?_)
  · filter_upwards [hfM] with y hy
    rw [norm_mul]
    have hc : 0 ≤ A * Q.side ^ (-(d:ℤ)) := by positivity
    by_cases h0 : f y = 0
    · rw [h0, norm_zero, mul_zero]; positivity
    · have hk := (hbd y).1
      calc ‖K.kernel Q z y‖ * ‖f y‖
          ≤ (A * Q.side ^ (-(d:ℤ)) * (m * (2 ^ 10 * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹))) *
              M :=
            mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left (hfar y h0) hc)) hy (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
  · rw [integral_const_mul, v13_wshift_integral Q.center Q.side hh]
    have : Q.side ^ (-(d:ℤ)) * Q.side ^ d = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hh d).ne']
    calc A * Q.side ^ (-(d:ℤ)) * M * m * 2 ^ 10 *
          (Q.side ^ d * ∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹)
        = A * M * m * 2 ^ 10 * (∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹) *
            (Q.side ^ (-(d:ℤ)) * Q.side ^ d) := by ring
      _ = _ := by rw [this, mul_one]

lemma v13_coeff_add {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (K : KernelFamily d) (A : ℝ)
    (hA : 0 < A) (hK : KernelBounds K A) (Q : Cube d) (hQ : Q ∈ K.cubes)
    (f₁ f₂ : X d → ℂ) (hf₁ : AEStronglyMeasurable f₁ volume) (hf₂ : AEStronglyMeasurable f₂ volume)
    (M : ℝ) (hM₁ : ∀ᵐ y ∂volume, ‖f₁ y‖ ≤ M) (hM₂ : ∀ᵐ y ∂volume, ‖f₂ y‖ ≤ M) :
    K.coefficient Q (fun y => f₁ y + f₂ y) ≤ K.coefficient Q f₁ + K.coefficient Q f₂ := by
  unfold KernelFamily.coefficient
  refine iSup₂_le fun z hz => ?_
  have i₁ := v13_integrable hd K A hA hK Q hQ z hz f₁ hf₁ M hM₁
  have i₂ := v13_integrable hd K A hA hK Q hQ z hz f₂ hf₂ M hM₂
  have e : (∫ y, K.kernel Q z y * (f₁ y + f₂ y)) =
      (∫ y, K.kernel Q z y * f₁ y) + ∫ y, K.kernel Q z y * f₂ y := by
    rw [← integral_add i₁ i₂]; congr 1; ext y; ring
  rw [e]
  calc ENNReal.ofReal ‖(∫ y, K.kernel Q z y * f₁ y) + ∫ y, K.kernel Q z y * f₂ y‖
      ≤ ENNReal.ofReal (‖∫ y, K.kernel Q z y * f₁ y‖ + ‖∫ y, K.kernel Q z y * f₂ y‖) :=
        ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = ENNReal.ofReal ‖∫ y, K.kernel Q z y * f₁ y‖ +
          ENNReal.ofReal ‖∫ y, K.kernel Q z y * f₂ y‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add (le_iSup₂ (f := fun z _ => ENNReal.ofReal
          ‖∫ y, K.kernel Q z y * f₁ y‖) z hz)
          (le_iSup₂ (f := fun z _ => ENNReal.ofReal ‖∫ y, K.kernel Q z y * f₂ y‖) z hz)

/-! ### Scale sums -/

lemma v13_fiber_vol {d : ℕ} (F : Finset (Cube d)) (R : Cube d) (r : Fin d → Fin 3) (k : ℤ)
    (hF : ∀ Q ∈ F, Q.grid = r ∧ Q.k = k ∧ Q.set ⊆ R.set) :
    ∑ Q ∈ F, Q.vol ≤ R.vol := by
  have hdisj : (F : Set (Cube d)).PairwiseDisjoint Cube.set := by
    intro Q₁ h₁ Q₂ h₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨g₁, k₁, -⟩ := hF Q₁ h₁
    obtain ⟨g₂, k₂, -⟩ := hF Q₂ h₂
    exact hne (Cube.eq_of_k_eq Q₁ Q₂ x (g₁.trans g₂.symm) (k₁.trans k₂.symm) hx₁ hx₂)
  have hm : volume (⋃ Q ∈ F, Q.set) = ∑ Q ∈ F, volume Q.set :=
    measure_biUnion_finset hdisj (fun Q _ => Cube.measurableSet Q)
  have hsub : (⋃ Q ∈ F, Q.set) ⊆ R.set := iUnion₂_subset fun Q hQ => (hF Q hQ).2.2
  have h1 : ∑ Q ∈ F, volume Q.set ≤ volume R.set := hm ▸ measure_mono hsub
  simp_rw [Cube.volume_set] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun Q _ => by unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold Cube.vol Cube.side; have := pow2_pos R.k; positivity)).mp h1

lemma v13_scale_sum {d : ℕ} (hd : 0 < d) (P : Finset (Cube d)) (hP : OneGrid P) (R : Cube d) :
    ∑ Q ∈ P.filter (fun Q ↦ Q.set ⊆ R.set), (Q.side / R.side) * Q.vol ≤ 2 * R.vol := by
  obtain ⟨r, hr⟩ := hP
  set S := P.filter (fun Q ↦ Q.set ⊆ R.set)
  have hL : 0 < R.side := pow2_pos _
  have hvR : 0 ≤ R.vol := by unfold Cube.vol; positivity
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image Cube.k) (g := Cube.k)
    (fun Q hQ => Finset.mem_image_of_mem _ hQ)]
  calc ∑ k ∈ S.image Cube.k, ∑ Q ∈ S with Q.k = k, (Q.side / R.side) * Q.vol
      ≤ ∑ k ∈ S.image Cube.k, (pow2 k / R.side) * R.vol := by
        refine Finset.sum_le_sum fun k hk => ?_
        have e : ∑ Q ∈ S with Q.k = k, (Q.side / R.side) * Q.vol =
            (pow2 k / R.side) * ∑ Q ∈ S with Q.k = k, Q.vol := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q hQ => ?_
          rw [← (Finset.mem_filter.mp hQ).2]; rfl
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by have := pow2_pos k; positivity)
        refine v13_fiber_vol _ R r k fun Q hQ => ?_
        obtain ⟨hQS, hk⟩ := Finset.mem_filter.mp hQ
        obtain ⟨hQP, hsub⟩ := Finset.mem_filter.mp hQS
        exact ⟨hr Q hQP, hk, hsub⟩
    _ = (∑ k ∈ S.image Cube.k, pow2 k / R.side) * R.vol := by rw [Finset.sum_mul]
    _ ≤ 2 * R.vol := by
        refine mul_le_mul_of_nonneg_right ?_ hvR
        refine sum_pow2_div_le _ _ hL fun k hk => ?_
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hk
        have := Cube.k_le_of_subset hd Q R (Finset.mem_filter.mp hQ).2
        unfold Cube.side pow2
        exact zpow_le_zpow_right₀ (by norm_num) this

/-- A bounded good input has local coefficient packing. -/
theorem local_good_coefficient_packing {d : ℕ} (hd : d = 1 ∨ d = 2)
    (A B C₀ : ℝ) (hA : 0 < A) (hB : 0 < B) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ (K : KernelFamily d) (g : X d → ℂ) (lam : ℝ),
      KernelBounds K A → KernelBessel K B → AEStronglyMeasurable g volume → 0 < lam →
      (∀ᵐ x ∂volume, ‖g x‖ ≤ C₀*lam) →
      (∀ Q ∈ K.cubes, K.coefficient Q g < ∞) ∧
      CarlesonPacking K.cubes (fun Q ↦ (K.realCoeff Q g)^2) (C*lam^2) := by
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  have hd2 : d ≤ 2 := by rcases hd with h | h <;> omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  set K0 := ∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹ with hK0
  have hK00 : 0 ≤ K0 := integral_nonneg fun y => by positivity
  set c := A * C₀ * 2 ^ 10 * K0 with hc
  refine ⟨2 * B * C₀ ^ 2 * 3 ^ d + 8 * c ^ 2 + 1, by positivity, ?_⟩
  intro K g lam hK hBes hg hlam hgb
  have hM : 0 ≤ C₀ * lam := by positivity
  have hfin : ∀ (Q : Cube d), Q ∈ K.cubes → ∀ (f : X d → ℂ), (∀ᵐ y ∂volume, ‖f y‖ ≤ C₀ * lam) →
      K.coefficient Q f < ∞ := by
    intro Q hQ f hf
    refine lt_of_le_of_lt (v13_coeff_le hd2 K A hA hK Q hQ f (C₀ * lam) 1 hM zero_le_one hf
      (fun y _ => v13_decay_gen hd2 Q y)) ENNReal.ofReal_lt_top
  refine ⟨fun Q hQ => hfin Q hQ g hgb, ?_⟩
  intro R
  set N := R.dilate 3
  have hNm : MeasurableSet N := v13_dilate_meas R
  set g₁ := N.indicator g
  set g₂ := Nᶜ.indicator g
  have hsplit : g = fun y => g₁ y + g₂ y := by
    ext y; exact (indicator_self_add_compl_apply N g y).symm
  have hg₁m : AEStronglyMeasurable g₁ volume := hg.indicator hNm
  have hg₂m : AEStronglyMeasurable g₂ volume := hg.indicator hNm.compl
  have hb₁ : ∀ᵐ y ∂volume, ‖g₁ y‖ ≤ C₀ * lam := by
    filter_upwards [hgb] with y hy
    by_cases h : y ∈ N
    · simp only [g₁, indicator_of_mem h]; exact hy
    · simp only [g₁, indicator_of_notMem h, norm_zero]; exact hM
  have hb₂ : ∀ᵐ y ∂volume, ‖g₂ y‖ ≤ C₀ * lam := by
    filter_upwards [hgb] with y hy
    by_cases h : y ∈ Nᶜ
    · simp only [g₂, indicator_of_mem h]; exact hy
    · simp only [g₂, indicator_of_notMem h, norm_zero]; exact hM
  -- L² control of the near part
  have hNvol : volume N = ENNReal.ofReal (3 ^ d * R.vol) := v13_dilate_volume R
  have hmem : MemLp g₁ 2 volume := by
    rw [memLp_indicator_iff_restrict hNm.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict N) :=
      isFiniteMeasure_restrict.mpr (by rw [hNvol]; exact ENNReal.ofReal_ne_top)
    exact MemLp.of_bound hg.restrict (C₀ * lam) (ae_restrict_of_ae hgb)
  have hl2 : l2Sq g₁ ≤ (C₀ * lam) ^ 2 * (3 ^ d * R.vol) := by
    unfold l2Sq
    have hvR : 0 ≤ 3 ^ d * R.vol := by unfold Cube.vol Cube.side; have := pow2_pos R.k; positivity
    calc (∫ y, ‖g₁ y‖ ^ 2) ≤ ∫ y, N.indicator (fun _ => (C₀ * lam) ^ 2) y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
            ((integrable_indicator_iff hNm).mpr (integrableOn_const
              (by rw [hNvol]; exact ENNReal.ofReal_ne_top))) ?_
          filter_upwards [hgb] with y hy
          by_cases h : y ∈ N
          · simp only [g₁, indicator_of_mem h]
            exact pow_le_pow_left₀ (norm_nonneg _) hy 2
          · simp only [g₁, indicator_of_notMem h, norm_zero]; norm_num
      _ = (C₀ * lam) ^ 2 * (3 ^ d * R.vol) := by
          rw [integral_indicator_const _ hNm, measureReal_def, hNvol, ENNReal.toReal_ofReal hvR,
            smul_eq_mul, mul_comm]
  obtain ⟨-, hbes⟩ := hBes g₁ hmem
  -- termwise estimate
  have hterm : ∀ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set),
      (K.realCoeff Q g) ^ 2 * Q.vol ≤
        2 * ((K.realCoeff Q g₁) ^ 2 * Q.vol) + 4 * c ^ 2 * lam ^ 2 * ((Q.side / R.side) * Q.vol) := by
    intro Q hQf
    obtain ⟨hQ, hQR⟩ := Finset.mem_filter.mp hQf
    have hL : 0 < R.side := pow2_pos _
    have hh : 0 < Q.side := pow2_pos _
    have hhL : Q.side / R.side ≤ 1 := by
      rw [div_le_one hL]
      unfold Cube.side pow2
      exact zpow_le_zpow_right₀ (by norm_num) (Cube.k_le_of_subset hd0 Q R hQR)
    have hv : 0 ≤ Q.vol := by unfold Cube.vol; positivity
    set X₂ := A * (C₀ * lam) * (Q.side / R.side) ^ 10 * 2 ^ 10 * K0 with hX₂
    have hX0 : 0 ≤ X₂ := by positivity
    have hc2 : K.coefficient Q g₂ ≤ ENNReal.ofReal X₂ := by
      refine v13_coeff_le hd2 K A hA hK Q hQ g₂ (C₀ * lam) _ hM (by positivity) hb₂ ?_
      intro y hy
      have hyN : y ∈ Nᶜ := by
        by_contra h
        exact hy (indicator_of_notMem h g)
      exact v13_decay_far hd2 Q R.side hL y (v13_far Q R hQR y hyN)
    have hc1 : K.coefficient Q g₁ < ∞ := hfin Q hQ g₁ hb₁
    have hadd := v13_coeff_add hd2 K A hA hK Q hQ g₁ g₂ hg₁m hg₂m (C₀ * lam) hb₁ hb₂
    rw [← hsplit] at hadd
    have hr : K.realCoeff Q g ≤ K.realCoeff Q g₁ + X₂ := by
      unfold KernelFamily.realCoeff
      have hne : K.coefficient Q g₁ + K.coefficient Q g₂ ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hc1.ne, (lt_of_le_of_lt hc2 ENNReal.ofReal_lt_top).ne⟩
      refine (ENNReal.toReal_mono hne hadd).trans ?_
      rw [ENNReal.toReal_add hc1.ne (lt_of_le_of_lt hc2 ENNReal.ofReal_lt_top).ne]
      exact add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal hX0 hc2)
    have hr0 : 0 ≤ K.realCoeff Q g := ENNReal.toReal_nonneg
    have hr10 : 0 ≤ K.realCoeff Q g₁ := ENNReal.toReal_nonneg
    have hsq : (K.realCoeff Q g) ^ 2 ≤ 2 * (K.realCoeff Q g₁) ^ 2 + 2 * X₂ ^ 2 := by
      have := pow_le_pow_left₀ hr0 hr 2
      nlinarith [sq_nonneg (K.realCoeff Q g₁ - X₂)]
    have hX2 : X₂ ^ 2 ≤ c ^ 2 * lam ^ 2 * (Q.side / R.side) := by
      have e : X₂ ^ 2 = c ^ 2 * lam ^ 2 * (Q.side / R.side) ^ 20 := by
        rw [hX₂, hc]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (Q.side / R.side) ^ 20 ≤ (Q.side / R.side) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hhL (by norm_num)
        _ = _ := pow_one _
    calc (K.realCoeff Q g) ^ 2 * Q.vol ≤ (2 * (K.realCoeff Q g₁) ^ 2 + 2 * X₂ ^ 2) * Q.vol :=
          mul_le_mul_of_nonneg_right hsq hv
      _ ≤ (2 * (K.realCoeff Q g₁) ^ 2 + 2 * (c ^ 2 * lam ^ 2 * (Q.side / R.side))) * Q.vol := by
          gcongr
      _ ≤ 2 * ((K.realCoeff Q g₁) ^ 2 * Q.vol) +
            4 * c ^ 2 * lam ^ 2 * ((Q.side / R.side) * Q.vol) := by
          have : 0 ≤ c ^ 2 * lam ^ 2 * (Q.side / R.side) * Q.vol := by positivity
          nlinarith
  have hvR : 0 ≤ R.vol := by unfold Cube.vol Cube.side; have := pow2_pos R.k; positivity
  have hsub : ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (K.realCoeff Q g₁) ^ 2 * Q.vol ≤
      ∑ Q ∈ K.cubes, (K.realCoeff Q g₁) ^ 2 * Q.vol :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun Q _ _ => by unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity)
  have hscale := v13_scale_sum hd0 K.cubes hK.1 R
  show ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (K.realCoeff Q g) ^ 2 * Q.vol ≤ _
  calc ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (K.realCoeff Q g) ^ 2 * Q.vol
      ≤ ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set),
          (2 * ((K.realCoeff Q g₁) ^ 2 * Q.vol) +
            4 * c ^ 2 * lam ^ 2 * ((Q.side / R.side) * Q.vol)) := Finset.sum_le_sum hterm
    _ = 2 * ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (K.realCoeff Q g₁) ^ 2 * Q.vol +
          4 * c ^ 2 * lam ^ 2 *
            ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (Q.side / R.side) * Q.vol := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (B * ((C₀ * lam) ^ 2 * (3 ^ d * R.vol))) + 4 * c ^ 2 * lam ^ 2 * (2 * R.vol) := by
        gcongr
        exact (hsub.trans hbes).trans (mul_le_mul_of_nonneg_left hl2 hB.le)
    _ ≤ (2 * B * C₀ ^ 2 * 3 ^ d + 8 * c ^ 2 + 1) * lam ^ 2 * R.vol := by
        have : 0 ≤ lam ^ 2 * R.vol := by positivity
        have e : (2 * B * C₀ ^ 2 * 3 ^ d + 8 * c ^ 2 + 1) * lam ^ 2 * R.vol =
            2 * (B * ((C₀ * lam) ^ 2 * (3 ^ d * R.vol))) + 4 * c ^ 2 * lam ^ 2 * (2 * R.vol) +
              lam ^ 2 * R.vol := by ring
        linarith

lemma v14_dilate_eq {d : ℕ} (R : Cube d) (a : ℝ) :
    R.dilate a = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico ((R.axis i).center - a * (R.axis i).length / 2)
        ((R.axis i).center + a * (R.axis i).length / 2)) := by
  ext x
  simp only [Cube.dilate, Cell.dilate, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma v14_dilate_volume {d : ℕ} (R : Cube d) :
    volume (R.dilate 5) = ENNReal.ofReal (5 ^ d * R.vol) := by
  rw [v14_dilate_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ i : Fin d, ((R.axis i).center + 5 * (R.axis i).length / 2) -
      ((R.axis i).center - 5 * (R.axis i).length / 2) = 5 * R.side := by
    intro i; show _ = 5 * pow2 R.k
    simp only [Cell.length, Cube.axis]; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Cube.vol, ← mul_pow, ENNReal.ofReal_pow (by have := pow2_pos R.k; unfold Cube.side; positivity)]

lemma v14_bad_disj {d : ℕ} (r : Fin d → Fin 3) (Ω : Set (X d)) :
    Pairwise (Function.onFun Disjoint (fun i : maximalBadCubes r Ω => i.val.set)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  exact hij (Subtype.ext (v08_eq r Ω i.val j.val i.2 j.2 x hxi hxj))

lemma v14_near_vol {d : ℕ} (T : Finset (Cube d)) (R : Cube d)
    (hdisj : (T : Set (Cube d)).PairwiseDisjoint Cube.set)
    (hT : ∀ B ∈ T, B.set ⊆ R.dilate 5) :
    ∑ B ∈ T, B.vol ≤ 5 ^ d * R.vol := by
  have hm : volume (⋃ B ∈ T, B.set) = ∑ B ∈ T, volume B.set :=
    measure_biUnion_finset hdisj (fun B _ => Cube.measurableSet B)
  have hsub : (⋃ B ∈ T, B.set) ⊆ R.dilate 5 := iUnion₂_subset hT
  have h1 : ∑ B ∈ T, volume B.set ≤ volume (R.dilate 5) := hm ▸ measure_mono hsub
  rw [v14_dilate_volume] at h1
  simp_rw [Cube.volume_set] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ => by
    unfold Cube.vol Cube.side; have := pow2_pos B.k; positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by
    unfold Cube.vol Cube.side; have := pow2_pos R.k; positivity)).mp h1

lemma v14_bcb_nonneg (d : ℕ) (s h D : ℝ) (hs : 0 < s) (hh : 0 < h) (hD : 0 ≤ D) :
    0 ≤ badCoefficientBound d s h D := by
  unfold badCoefficientBound
  split_ifs <;> positivity

lemma v14_near_fin {d : ℕ} (hd : d = 1 ∨ d = 2) (C₁₁ C₁₂ : ℝ)
    (h11 : ∀ (P : Finset (Cube d)) (B : Cube d) (x : X d),
      (∀ Q ∈ P, Q.grid = B.grid ∧ x ∈ Q.set ∧ ¬ Q.set ⊆ B.dilate 5) →
      (∑ Q ∈ P, badCoefficientBound d B.side Q.side (cubeDist B Q)) ≤
        C₁₁*(B.side/(pointCubeDist x B+B.side))^(d+1))
    (h12 : ∀ B : Finset (Cube d), (B : Set (Cube d)).PairwiseDisjoint Cube.set →
      (∫⁻ x, ENNReal.ofReal ((marcinkiewicz B x)^2)) ≤ ENNReal.ofReal (C₁₂*∑ Q ∈ B, Q.vol))
    (T P : Finset (Cube d)) (hT : (T : Set (Cube d)).PairwiseDisjoint Cube.set)
    (hP : ∀ Q ∈ P, ∀ B ∈ T, Q.grid = B.grid ∧ ¬ Q.set ⊆ B.dilate 5) (c : ℝ) (hc : 0 ≤ c) :
    ∑ Q ∈ P, ENNReal.ofReal ((∑ B ∈ T, c * badCoefficientBound d B.side Q.side (cubeDist B Q))^2)
      * ENNReal.ofReal Q.vol ≤ ENNReal.ofReal (c^2 * C₁₁^2 * C₁₂ * ∑ B ∈ T, B.vol) := by
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  set a : Cube d → ℝ := fun Q => ∑ B ∈ T, c * badCoefficientBound d B.side Q.side (cubeDist B Q)
    with ha
  have ha0 : ∀ Q, 0 ≤ a Q := fun Q => Finset.sum_nonneg fun B _ =>
    mul_nonneg hc (v14_bcb_nonneg d _ _ _ (pow2_pos _) (pow2_pos _) (cubeDist_nonneg' B Q))
  have e1 : ∀ Q ∈ P, ENNReal.ofReal ((a Q)^2) * ENNReal.ofReal Q.vol =
      ∫⁻ x, Q.set.indicator (fun _ => ENNReal.ofReal ((a Q)^2)) x := by
    intro Q _
    rw [lintegral_indicator_const (Cube.measurableSet Q), Cube.volume_set]
  rw [Finset.sum_congr rfl e1, ← lintegral_finsetSum _
    (fun Q _ => measurable_const.indicator (Cube.measurableSet Q))]
  have hpt : ∀ x, ∑ Q ∈ P, Q.set.indicator (fun _ => ENNReal.ofReal ((a Q)^2)) x ≤
      ENNReal.ofReal ((c * C₁₁)^2) * ENNReal.ofReal ((marcinkiewicz T x)^2) := by
    intro x
    set P' := P.filter (fun Q => x ∈ Q.set) with hP'
    have e2 : ∑ Q ∈ P, Q.set.indicator (fun _ => ENNReal.ofReal ((a Q)^2)) x =
        ENNReal.ofReal (∑ Q ∈ P', (a Q)^2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun Q _ => sq_nonneg _), hP', Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hx : x ∈ Q.set
      · rw [indicator_of_mem hx, ite_eq_left hx]
      · rw [indicator_of_notMem hx, ite_eq_right hx]
    rw [e2, ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum0 : 0 ≤ ∑ Q ∈ P', a Q := Finset.sum_nonneg fun Q _ => ha0 Q
    have hl2 : ∑ Q ∈ P', (a Q)^2 ≤ (∑ Q ∈ P', a Q)^2 := by
      rw [sq (∑ Q ∈ P', a Q), Finset.sum_mul]
      refine Finset.sum_le_sum fun Q hQ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun Q _ => ha0 Q) hQ) (ha0 Q)
    have hl1 : ∑ Q ∈ P', a Q ≤ c * C₁₁ * marcinkiewicz T x := by
      have e3 : ∑ Q ∈ P', a Q =
          c * ∑ B ∈ T, ∑ Q ∈ P', badCoefficientBound d B.side Q.side (cubeDist B Q) := by
        simp only [ha]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.mul_sum]
      rw [e3, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      unfold marcinkiewicz
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B hB => h11 P' B x fun Q hQ => ?_
      obtain ⟨hQP, hxQ⟩ := Finset.mem_filter.mp hQ
      exact ⟨(hP Q hQP B hB).1, hxQ, (hP Q hQP B hB).2⟩
    calc ∑ Q ∈ P', (a Q)^2 ≤ (∑ Q ∈ P', a Q)^2 := hl2
      _ ≤ (c * C₁₁ * marcinkiewicz T x)^2 := pow_le_pow_left₀ hsum0 hl1 2
      _ = (c * C₁₁)^2 * (marcinkiewicz T x)^2 := by ring
  calc ∫⁻ x, ∑ Q ∈ P, Q.set.indicator (fun _ => ENNReal.ofReal ((a Q)^2)) x
      ≤ ∫⁻ x, ENNReal.ofReal ((c * C₁₁)^2) * ENNReal.ofReal ((marcinkiewicz T x)^2) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((c * C₁₁)^2) * ∫⁻ x, ENNReal.ofReal ((marcinkiewicz T x)^2) :=
        lintegral_const_mul _
          (ENNReal.measurable_ofReal.comp ((v12_marc_measurable T).pow_const 2))
    _ ≤ ENNReal.ofReal ((c * C₁₁)^2) * ENNReal.ofReal (C₁₂ * ∑ B ∈ T, B.vol) := by
        gcongr; exact h12 T hT
    _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

lemma v14_tsum_sq_le {ι κ : Type*} (P : Finset κ) (a : ι → κ → ℝ≥0∞) (v : κ → ℝ≥0∞)
    (hv : ∀ Q, v Q ≠ ∞) (M : ℝ≥0∞)
    (h : ∀ S : Finset ι, ∑ Q ∈ P, (∑ i ∈ S, a i Q)^2 * v Q ≤ M) :
    ∑ Q ∈ P, (∑' i, a i Q)^2 * v Q ≤ M := by
  refine le_of_tendsto' (f := fun S : Finset ι => ∑ Q ∈ P, (∑ i ∈ S, a i Q)^2 * v Q)
    (x := atTop) ?_ h
  refine tendsto_finsetSum _ fun Q _ => ?_
  have hs : Tendsto (fun S : Finset ι => ∑ i ∈ S, a i Q) atTop (𝓝 (∑' i, a i Q)) :=
    ENNReal.summable.hasSum
  exact ENNReal.Tendsto.mul_const
    (((ENNReal.continuous_pow 2).tendsto _).comp hs) (Or.inr (hv Q))

lemma v14_far_geom {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)] (Q B R : Cube d)
    (hg : Q.grid = B.grid) (hQR : Q.set ⊆ R.set) (hQB : ¬ Q.set ⊆ B.dilate 5)
    (hBR : ¬ B.set ⊆ R.dilate 5) (y : X d) (hy : y ∈ B.set) :
    R.side ≤ pointCubeDist y Q ∧ B.side ≤ pointCubeDist y Q := by
  by_cases hs : B.side ≤ R.side
  · obtain ⟨y₁, hy₁B, hy₁⟩ := not_subset.mp hBR
    have hy3 : y ∉ R.dilate 3 := by
      intro hy3
      apply hy₁
      intro i
      have h3 := hy3 i
      have hb := hy i
      have hb1 := hy₁B i
      rw [Cell.set_eq] at hb hb1
      simp only [Cell.dilate, mem_Ico] at h3 ⊢
      have hlenB : pow2 (B.axis i).k = B.side := rfl
      have hlen : (R.axis i).length = R.side := rfl
      rw [hlenB] at hb hb1; rw [hlen] at h3 ⊢
      have hl : (B.axis i).left ≤ y₁ i := hb1.1
      constructor <;> linarith [hb.1, hb.2, hb1.1, hb1.2, h3.1, h3.2]
    have := v13_far Q R hQR y hy3
    exact ⟨this, hs.trans this⟩
  · push Not at hs
    have hQk := Cube.k_le_of_subset hd Q R hQR
    have hQs : Q.side ≤ R.side := by
      unfold Cube.side pow2; exact zpow_le_zpow_right₀ (by norm_num) hQk
    have h9 := (fivefold_avoidance_separation hd Q B B hg rfl).1 (by linarith) hQB
    rw [v10_cubeDist_comm] at h9
    have h2 := v10_cubeDist_le_pcd B Q y hy
    exact ⟨by linarith, by linarith⟩

lemma v14_pcd_in_cube {d : ℕ} (hd2 : d ≤ 2) [Nonempty (Fin d)] (Q B : Cube d) (y y' : X d)
    (hy : y ∈ B.set) (hy' : y' ∈ B.set) :
    pointCubeDist y' Q ≤ pointCubeDist y Q + 2 * B.side := by
  have h1 := v12_pcd_le Q y' y
  have h2 : dist y' y ≤ 2 * B.side := by
    rw [dist_eq_norm]
    calc ‖y' - y‖ = ‖(y' - B.center) - (y - B.center)‖ := by congr 1; abel
      _ ≤ ‖y' - B.center‖ + ‖y - B.center‖ := norm_sub_le _ _
      _ ≤ B.side + B.side := add_le_add (v10_norm_sub_center_le hd2 B y' hy')
          (v10_norm_sub_center_le hd2 B y hy)
      _ = 2 * B.side := by ring
  linarith

lemma v14_decay_cmp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b ≤ 3 * a) :
    a ^ (-20:ℤ) ≤ 3 ^ 20 * b ^ (-20:ℤ) := by
  have e : ∀ t : ℝ, t ^ (-20:ℤ) = (t ^ 20)⁻¹ := fun t => by
    rw [zpow_neg]; norm_cast
  rw [e, e]
  calc (a ^ 20)⁻¹ = 3 ^ 20 * ((3 * a) ^ 20)⁻¹ := by rw [mul_pow]; field_simp
    _ ≤ 3 ^ 20 * (b ^ 20)⁻¹ := by gcongr

lemma v14_far_piece {d : ℕ} (hd2 : d ≤ 2) [Nonempty (Fin d)] (K : KernelFamily d) (A : ℝ)
    (hA : 0 < A) (hK : KernelBounds K A) (Q : Cube d) (hQ : Q ∈ K.cubes) (z : X d)
    (hz : z ∈ K.eligible Q) (B : Cube d) (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hfar : ∀ y ∈ B.set, L ≤ pointCubeDist y Q ∧ B.side ≤ pointCubeDist y Q)
    (b : X d → ℂ) (hb : Integrable b) (hsupp : ∀ y, y ∉ B.set → b y = 0)
    (hL1 : ∫ y, ‖b y‖ ≤ M * B.vol) :
    ENNReal.ofReal ‖∫ y, K.kernel Q z y * b y‖ ≤
      ∫⁻ y in B.set, ENNReal.ofReal (A * Q.side ^ (-(d:ℤ)) * 3 ^ 20 * (Q.side / L) ^ 10 *
        2 ^ 10 * M * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹) := by
  have hh : 0 < Q.side := pow2_pos _
  have hs : 0 < B.side := pow2_pos _
  have hvB : 0 < B.vol := by unfold Cube.vol; positivity
  obtain ⟨-, hbd⟩ := hK.2 Q hQ z hz
  set G : X d → ℝ := fun y => A * Q.side ^ (-(d:ℤ)) * 3 ^ 20 * (Q.side / L) ^ 10 * 2 ^ 10 * M *
        ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹ with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => by rw [hG]; positivity
  have hclaim : ∀ y' ∈ B.set, ‖∫ y, K.kernel Q z y * b y‖ ≤ G y' * B.vol := by
    intro y' hy'
    set g0 : ℝ := A * Q.side ^ (-(d:ℤ)) * 3 ^ 20 * (Q.side / L) ^ 10 * 2 ^ 10 *
        ((1 + ‖y' - Q.center‖ / Q.side) ^ 10)⁻¹ with hg0
    have hg0n : 0 ≤ g0 := by rw [hg0]; positivity
    have hpt : ∀ y, ‖K.kernel Q z y * b y‖ ≤ g0 * ‖b y‖ := by
      intro y
      by_cases hyB : y ∈ B.set
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        obtain ⟨hLy, hsy⟩ := hfar y hyB
        obtain ⟨hLy', -⟩ := hfar y' hy'
        have hρ := pointCubeDist_nonneg y Q
        have hρ' := pointCubeDist_nonneg y' Q
        have hlip := v14_pcd_in_cube hd2 Q B y y' hyB hy'
        have h3 : 1 + pointCubeDist y' Q / Q.side ≤ 3 * (1 + pointCubeDist y Q / Q.side) := by
          have : pointCubeDist y' Q / Q.side ≤ 3 * (pointCubeDist y Q / Q.side) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hh.le
          linarith
        have hc := v14_decay_cmp _ _ (by positivity) (by positivity) h3
        have hfa := v13_decay_far hd2 Q L hL y' hLy'
        calc ‖K.kernel Q z y‖
            ≤ A * Q.side ^ (-(d:ℤ)) * (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) := (hbd y).1
          _ ≤ A * Q.side ^ (-(d:ℤ)) * (3 ^ 20 * ((Q.side / L) ^ 10 *
                (2 ^ 10 * ((1 + ‖y' - Q.center‖ / Q.side) ^ 10)⁻¹))) :=
              mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hfa (by positivity)))
                (by positivity)
          _ = g0 := by rw [hg0]; ring
      · rw [hsupp y hyB]; simp
    calc ‖∫ y, K.kernel Q z y * b y‖ ≤ ∫ y, g0 * ‖b y‖ :=
          norm_integral_le_of_norm_le (hb.norm.const_mul g0) (Eventually.of_forall hpt)
      _ = g0 * ∫ y, ‖b y‖ := integral_const_mul _ _
      _ ≤ g0 * (M * B.vol) := mul_le_mul_of_nonneg_left hL1 hg0n
      _ = G y' * B.vol := by rw [hG, hg0]; ring
  have h1 : ENNReal.ofReal ‖∫ y, K.kernel Q z y * b y‖ * ENNReal.ofReal B.vol ≤
      (∫⁻ y in B.set, ENNReal.ofReal (G y)) * ENNReal.ofReal B.vol := by
    calc ENNReal.ofReal ‖∫ y, K.kernel Q z y * b y‖ * ENNReal.ofReal B.vol
        = ∫⁻ _ in B.set, ENNReal.ofReal ‖∫ y, K.kernel Q z y * b y‖ := by
          rw [setLIntegral_const, Cube.volume_set]
      _ ≤ ∫⁻ y in B.set, ENNReal.ofReal (G y) * ENNReal.ofReal B.vol := by
          refine setLIntegral_mono' (Cube.measurableSet B) fun y hy => ?_
          rw [← ENNReal.ofReal_mul (hG0 y)]
          exact ENNReal.ofReal_le_ofReal (hclaim y hy)
      _ = _ := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_left (by simp [hvB]) ENNReal.ofReal_ne_top).mp h1

lemma v14_coeff_split {d : ℕ} (hd : d = 1 ∨ d = 2) (A C₁₀ : ℝ) (hA : 0 < A)
    (h10 : ∀ (K : KernelFamily d) (Q B : Cube d) (b : X d → ℂ) (lam : ℝ),
      KernelBounds K A → Q ∈ K.cubes → Q.grid = B.grid →
      ¬ Q.set ⊆ B.dilate 5 → 0 < lam → Integrable b →
      (∀ᵐ y ∂volume, y ∉ B.set → b y = 0) → (∫ y, b y) = 0 →
      (∫ y, ‖b y‖) ≤ (2:ℝ)^(d+1)*lam*B.vol →
      K.coefficient Q b ≤
        ENNReal.ofReal (C₁₀*lam*badCoefficientBound d B.side Q.side (cubeDist B Q)))
    (K : KernelFamily d) (r : Fin d → Fin 3) (u : X d → ℂ) (V : X d → ℝ) (lam : ℝ)
    (hK : KernelBounds K A) (hr : ∀ Q ∈ K.cubes, Q.grid = r)
    (hu : MemLp u 2 volume) (hV : LocallyIntegrable V volume)
    (hdom : ∀ᵐ x ∂volume, ‖u x‖ ≤ V x)
    (hlam : 0 < lam) (hfin : volume {x | ENNReal.ofReal lam < cubeMaximal V x} < ∞)
    (hsep : ∀ Q ∈ K.cubes, ∀ R ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x},
      ¬ Q.set ⊆ R.dilate 5)
    (R Q : Cube d) (hQ : Q ∈ K.cubes) (hQR : Q.set ⊆ R.set) :
    K.coefficient Q (badSum u (maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x})) ≤
      (∑' i : maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x},
        if i.val.set ⊆ R.dilate 5 then
          ENNReal.ofReal (C₁₀*lam*badCoefficientBound d i.val.side Q.side (cubeDist i.val Q))
        else 0) +
      ENNReal.ofReal (A * 3 ^ 20 * 2 ^ 10 * 2 ^ (d+1) * (∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹) * lam *
        (Q.side / R.side) ^ 10) := by
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  have hd2 : d ≤ 2 := by rcases hd with h | h <;> omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨-, hV08, -⟩ := dominated_input_dyadic_cz hd r u V lam hu hV hdom hlam hfin
  set Ω := {x | ENNReal.ofReal lam < cubeMaximal V x} with hΩ
  set bad := maximalBadCubes r Ω with hbad
  have hh : 0 < Q.side := pow2_pos _
  have hL : 0 < R.side := pow2_pos _
  set M : ℝ := (2:ℝ)^(d+1) * lam with hMdef
  have hM : 0 ≤ M := by positivity
  have hpm : ∀ i : bad, AEStronglyMeasurable (badPiece u i.val) volume := fun i =>
    (hu.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator (Cube.measurableSet _)
  have hpi : ∀ i : bad, Integrable (badPiece u i.val) := fun i =>
    ((v08_integrableOn u hu i.val).sub (integrableOn_const
      (by rw [Cube.volume_set]; exact ENNReal.ofReal_ne_top))).integrable_indicator
      (Cube.measurableSet _)
  have hps : ∀ i : bad, ∀ y, y ∉ i.val.set → badPiece u i.val y = 0 := fun i y hy =>
    indicator_of_notMem hy _
  have hp0 : ∀ i : bad, (∫ y, badPiece u i.val y) = 0 := fun i => (hV08 i.val i.2).1
  have hp1 : ∀ i : bad, (∫ y, ‖badPiece u i.val y‖) ≤ M * i.val.vol := fun i =>
    (hV08 i.val i.2).2
  unfold KernelFamily.coefficient
  refine iSup₂_le fun z hz => ?_
  obtain ⟨hdiff, hbd⟩ := hK.2 Q hQ z hz
  have hKb : ∀ y, ‖K.kernel Q z y‖ ≤ A * Q.side ^ (-(d:ℤ)) := by
    intro y
    refine (hbd y).1.trans ?_
    have h1 : (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) ≤ 1 := by
      have := pointCubeDist_nonneg y Q
      have : 0 ≤ pointCubeDist y Q / Q.side := by positivity
      exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    calc _ ≤ A * Q.side ^ (-(d:ℤ)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  set k := K.kernel Q z with hk
  have hkm : AEStronglyMeasurable k volume := hdiff.continuous.aestronglyMeasurable
  have hfin' : ∑' i : bad, ∫⁻ y, ‖k y * badPiece u i.val y‖ₑ ≠ ∞ := by
    have hterm : ∀ i : bad, ∫⁻ y, ‖k y * badPiece u i.val y‖ₑ ≤
        ENNReal.ofReal (A * Q.side ^ (-(d:ℤ)) * M) * volume i.val.set := by
      intro i
      calc ∫⁻ y, ‖k y * badPiece u i.val y‖ₑ
          ≤ ∫⁻ y, ENNReal.ofReal (A * Q.side ^ (-(d:ℤ))) * ‖badPiece u i.val y‖ₑ := by
            refine lintegral_mono fun y => ?_
            rw [enorm_mul, ← ofReal_norm (k y)]
            gcongr
            exact hKb y
        _ = ENNReal.ofReal (A * Q.side ^ (-(d:ℤ))) *
              ENNReal.ofReal (∫ y, ‖badPiece u i.val y‖) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ofReal_integral_norm_eq_lintegral_enorm (hpi i)]
        _ ≤ ENNReal.ofReal (A * Q.side ^ (-(d:ℤ))) * ENNReal.ofReal (M * i.val.vol) := by
            gcongr; exact hp1 i
        _ = _ := by
            have hv : 0 ≤ i.val.vol := by
              unfold Cube.vol Cube.side; have := pow2_pos i.val.k; positivity
            rw [Cube.volume_set, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_mul_left, ← measure_iUnion (v14_bad_disj r Ω) (fun i => Cube.measurableSet _)]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hfin.ne (measure_mono ?_))
    exact iUnion_subset fun i => i.2.2.1
  have hint : (∫ y, k y * badSum u bad y) = ∑' i : bad, ∫ y, k y * badPiece u i.val y := by
    have e : (fun y => k y * badSum u bad y) = fun y => ∑' i : bad, k y * badPiece u i.val y := by
      funext y; unfold badSum; rw [tsum_mul_left]
    rw [e]
    exact integral_tsum (fun i => hkm.mul (hpm i)) hfin'
  rw [hint, ofReal_norm]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  set w : X d → ℝ≥0∞ := fun y => ENNReal.ofReal (A * Q.side ^ (-(d:ℤ)) * 3 ^ 20 *
    (Q.side / R.side) ^ 10 * 2 ^ 10 * M * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹) with hw
  have hterm : ∀ i : bad, ‖∫ y, k y * badPiece u i.val y‖ₑ ≤
      (if i.val.set ⊆ R.dilate 5 then
        ENNReal.ofReal (C₁₀*lam*badCoefficientBound d i.val.side Q.side (cubeDist i.val Q))
        else 0)
      + (if i.val.set ⊆ R.dilate 5 then 0 else ∫⁻ y in i.val.set, w y) := by
    intro i
    rw [← ofReal_norm]
    by_cases hn : i.val.set ⊆ R.dilate 5
    · rw [ite_eq_left hn, ite_eq_left hn, add_zero]
      refine le_trans ?_ (h10 K Q i.val (badPiece u i.val) lam hK hQ
        ((hr Q hQ).trans i.2.1.symm) (hsep Q hQ i.val i.2) hlam (hpi i)
        (Eventually.of_forall (hps i)) (hp0 i) (hp1 i))
      exact le_iSup₂ (f := fun z _ => ENNReal.ofReal ‖∫ y, K.kernel Q z y * badPiece u i.val y‖)
        z hz
    · rw [ite_eq_right hn, ite_eq_right hn, zero_add]
      exact v14_far_piece hd2 K A hA hK Q hQ z hz i.val R.side M hL hM
        (fun y hy => v14_far_geom hd0 Q i.val R ((hr Q hQ).trans i.2.1.symm) hQR
          (hsep Q hQ i.val i.2) hn y hy)
        _ (hpi i) (hps i) (hp1 i)
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_add]
  refine add_le_add le_rfl ?_
  have hwi : Integrable (fun y : X d => A * Q.side ^ (-(d:ℤ)) * 3 ^ 20 *
      (Q.side / R.side) ^ 10 * 2 ^ 10 * M * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹) :=
    (v13_wshift_int hd2 Q.center Q.side hh).const_mul _
  calc ∑' i : bad, (if i.val.set ⊆ R.dilate 5 then 0 else ∫⁻ y in i.val.set, w y)
      ≤ ∑' i : bad, ∫⁻ y in i.val.set, w y :=
        ENNReal.tsum_le_tsum fun i => by split_ifs <;> simp
    _ = ∫⁻ y in ⋃ i : bad, i.val.set, w y :=
        (lintegral_iUnion (fun i => Cube.measurableSet _) (v14_bad_disj r Ω) w).symm
    _ ≤ ∫⁻ y, w y := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, (A * Q.side ^ (-(d:ℤ)) * 3 ^ 20 * (Q.side / R.side) ^ 10 *
          2 ^ 10 * M * ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹)) :=
        (ofReal_integral_eq_lintegral_ofReal hwi
          (Eventually.of_forall fun y => by positivity)).symm
    _ = _ := by
        congr 1
        rw [integral_const_mul, v13_wshift_integral Q.center Q.side hh]
        have : Q.side ^ (-(d:ℤ)) * Q.side ^ d = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hh d).ne']
        rw [hMdef]
        linear_combination (A * 3 ^ 20 * (Q.side / R.side) ^ 10 * 2 ^ 10 * 2 ^ (d+1) * lam *
          (∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹)) * this

/-- The bad part of a dominated input has local coefficient packing. -/
theorem local_bad_coefficient_packing {d : ℕ} (hd : d = 1 ∨ d = 2)
    (A B : ℝ) (hA : 0 < A) : ∃ C > 0,
    ∀ (K : KernelFamily d) (r : Fin d → Fin 3) (u : X d → ℂ) (V : X d → ℝ) (lam : ℝ),
    KernelBounds K A → KernelBessel K B → (∀ Q ∈ K.cubes, Q.grid = r) →
    MemLp u 2 volume → LocallyIntegrable V volume → (∀ᵐ x ∂volume, ‖u x‖ ≤ V x) →
    0 < lam → volume {x | ENNReal.ofReal lam < cubeMaximal V x} < ∞ →
    let bad := maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x}
    (∀ Q ∈ K.cubes, ∀ R ∈ bad, ¬ Q.set ⊆ R.dilate 5) →
    CarlesonPacking K.cubes (fun Q ↦ (K.realCoeff Q (badSum u bad))^2) (C*lam^2) := by
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨C₁₀, hC₁₀, h10⟩ := single_bad_cube_coefficient hd A ((2:ℝ)^(d+1)) hA (by positivity)
  obtain ⟨C₁₁, hC₁₁, h11⟩ := bad_cube_dyadic_scale_sum hd
  obtain ⟨C₁₂, hC₁₂, h12⟩ := marcinkiewicz_l2_dimension_one_two hd
  set I₀ := ∫ y : X d, ((1 + ‖y‖) ^ 10)⁻¹ with hI₀def
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun y => by positivity
  set Cf := A * 3 ^ 20 * 2 ^ 10 * 2 ^ (d+1) * I₀ with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set Cn := C₁₀^2 * C₁₁^2 * C₁₂ * 5^d with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  have hvol : ∀ Q : Cube d, 0 ≤ Q.vol := fun Q => by
    unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity
  refine ⟨2 * Cn + 4 * Cf^2 + 1, by positivity, ?_⟩
  intro K r u V lam hK hKB hr hu hV hdom hlam hfin bad hsep
  show ∀ R : Cube d, _
  intro R
  set P' := K.cubes.filter (fun Q ↦ Q.set ⊆ R.set) with hP'
  set a : bad → Cube d → ℝ≥0∞ := fun i Q => if i.val.set ⊆ R.dilate 5 then
      ENNReal.ofReal (C₁₀*lam*badCoefficientBound d i.val.side Q.side (cubeDist i.val Q)) else 0
    with ha
  set N : Cube d → ℝ≥0∞ := fun Q => ∑' i : bad, a i Q with hN
  have hnear : ∑ Q ∈ P', (N Q)^2 * ENNReal.ofReal Q.vol ≤
      ENNReal.ofReal (Cn * lam^2 * R.vol) := by
    refine v14_tsum_sq_le P' a (fun Q => ENNReal.ofReal Q.vol) (fun Q => ENNReal.ofReal_ne_top) _
      fun S => ?_
    set T : Finset (Cube d) := (S.filter (fun i : bad => i.val.set ⊆ R.dilate 5)).map
      (Function.Embedding.subtype _) with hT
    have hTbad : ∀ B ∈ T, B ∈ bad ∧ B.set ⊆ R.dilate 5 := by
      intro B hB
      rw [hT, Finset.mem_map] at hB
      obtain ⟨i, hi, rfl⟩ := hB
      exact ⟨i.2, (Finset.mem_filter.mp hi).2⟩
    have hTdisj : (T : Set (Cube d)).PairwiseDisjoint Cube.set := by
      intro B₁ h₁ B₂ h₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      exact hne (v08_eq r _ B₁ B₂ (hTbad B₁ h₁).1 (hTbad B₂ h₂).1 x hx₁ hx₂)
    have hnn : ∀ Q, ∀ B : Cube d, 0 ≤ (C₁₀*lam) * badCoefficientBound d B.side Q.side (cubeDist B Q) :=
      fun Q B => mul_nonneg (by positivity)
        (v14_bcb_nonneg d _ _ _ (pow2_pos _) (pow2_pos _) (cubeDist_nonneg' B Q))
    have esum : ∀ Q, ∑ i ∈ S, a i Q =
        ENNReal.ofReal (∑ B ∈ T, (C₁₀*lam) * badCoefficientBound d B.side Q.side (cubeDist B Q)) := by
      intro Q
      rw [ENNReal.ofReal_sum_of_nonneg (fun B _ => hnn Q B), hT, Finset.sum_map, Finset.sum_filter]
      rfl
    calc ∑ Q ∈ P', (∑ i ∈ S, a i Q)^2 * ENNReal.ofReal Q.vol
        = ∑ Q ∈ P', ENNReal.ofReal ((∑ B ∈ T, (C₁₀*lam) *
            badCoefficientBound d B.side Q.side (cubeDist B Q))^2) * ENNReal.ofReal Q.vol := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [esum Q, ENNReal.ofReal_pow (Finset.sum_nonneg fun B _ => hnn Q B)]
      _ ≤ ENNReal.ofReal ((C₁₀*lam)^2 * C₁₁^2 * C₁₂ * ∑ B ∈ T, B.vol) :=
          v14_near_fin hd C₁₁ C₁₂ h11 h12 T P' hTdisj (fun Q hQ B hB =>
            ⟨(hr Q (Finset.mem_filter.mp hQ).1).trans (hTbad B hB).1.1.symm,
             hsep Q (Finset.mem_filter.mp hQ).1 B (hTbad B hB).1⟩) _ (by positivity)
      _ ≤ ENNReal.ofReal (Cn * lam^2 * R.vol) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := v14_near_vol T R hTdisj (fun B hB => (hTbad B hB).2)
          rw [hCn]
          calc (C₁₀*lam)^2 * C₁₁^2 * C₁₂ * ∑ B ∈ T, B.vol
              ≤ (C₁₀*lam)^2 * C₁₁^2 * C₁₂ * (5^d * R.vol) := by gcongr
            _ = _ := by ring
  have hQb : ∀ Q ∈ P', K.coefficient Q (badSum u bad) ≤
      N Q + ENNReal.ofReal (Cf * lam * (Q.side / R.side) ^ 10) := by
    intro Q hQ
    obtain ⟨hQK, hQR⟩ := Finset.mem_filter.mp hQ
    exact v14_coeff_split hd A C₁₀ hA h10 K r u V lam hK hr hu hV hdom hlam hfin hsep R Q hQK hQR
  have hNfin : ∀ Q ∈ P', N Q ≠ ∞ := by
    intro Q hQ h
    have hv : 0 < Q.vol := by unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity
    have h1 : (N Q)^2 * ENNReal.ofReal Q.vol ≤ ENNReal.ofReal (Cn * lam^2 * R.vol) :=
      le_trans (Finset.single_le_sum (f := fun Q => (N Q)^2 * ENNReal.ofReal Q.vol)
        (fun _ _ => zero_le) hQ) hnear
    have h3 : (N Q)^2 * ENNReal.ofReal Q.vol ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    apply h3
    rw [h]
    simp [hv]
  have hnear' : ∑ Q ∈ P', ((N Q).toReal)^2 * Q.vol ≤ Cn * lam^2 * R.vol := by
    have e : ∑ Q ∈ P', (N Q)^2 * ENNReal.ofReal Q.vol =
        ENNReal.ofReal (∑ Q ∈ P', ((N Q).toReal)^2 * Q.vol) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun Q _ => mul_nonneg (sq_nonneg _) (hvol Q))]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hNfin Q hQ)]
    rw [e] at hnear
    exact (ENNReal.ofReal_le_ofReal_iff (by have := hvol R; positivity)).mp hnear
  have hreal : ∀ Q ∈ P', (K.realCoeff Q (badSum u bad))^2 * Q.vol ≤
      2 * ((N Q).toReal^2 * Q.vol) + 2 * Cf^2 * lam^2 * ((Q.side / R.side) * Q.vol) := by
    intro Q hQ
    obtain ⟨hQK, hQR⟩ := Finset.mem_filter.mp hQ
    have hh : 0 < Q.side := pow2_pos _
    have hL : 0 < R.side := pow2_pos _
    have hhL : Q.side ≤ R.side := by
      have := Cube.k_le_of_subset hd0 Q R hQR
      unfold Cube.side pow2; exact zpow_le_zpow_right₀ (by norm_num) this
    set t := Q.side / R.side with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := div_le_one_of_le₀ hhL hL.le
    set F := Cf * lam * t ^ 10 with hFdef
    have hF0 : 0 ≤ F := by positivity
    have hle : K.realCoeff Q (badSum u bad) ≤ (N Q).toReal + F := by
      unfold KernelFamily.realCoeff
      have h1 := hQb Q hQ
      have h2 : (N Q + ENNReal.ofReal F).toReal = (N Q).toReal + F := by
        rw [ENNReal.toReal_add (hNfin Q hQ) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hF0]
      rw [← h2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hNfin Q hQ, ENNReal.ofReal_ne_top⟩) h1
    have hr0 : 0 ≤ K.realCoeff Q (badSum u bad) := ENNReal.toReal_nonneg
    have hn0 : 0 ≤ (N Q).toReal := ENNReal.toReal_nonneg
    have hsq : (K.realCoeff Q (badSum u bad))^2 ≤ 2 * (N Q).toReal^2 + 2 * F^2 := by
      have := pow_le_pow_left₀ hr0 hle 2
      nlinarith [sq_nonneg ((N Q).toReal - F)]
    have hF2 : F^2 ≤ Cf^2 * lam^2 * t := by
      have h20 : t ^ 20 ≤ t := by
        calc t^20 ≤ t^1 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
          _ = t := pow_one t
      calc F^2 = Cf^2 * lam^2 * t^20 := by rw [hFdef]; ring
        _ ≤ Cf^2 * lam^2 * t := by gcongr
    have hv := hvol Q
    calc (K.realCoeff Q (badSum u bad))^2 * Q.vol
        ≤ (2 * (N Q).toReal^2 + 2 * F^2) * Q.vol := mul_le_mul_of_nonneg_right hsq hv
      _ ≤ (2 * (N Q).toReal^2 + 2 * (Cf^2 * lam^2 * t)) * Q.vol := by gcongr
      _ = _ := by ring
  show ∑ Q ∈ P', (K.realCoeff Q (badSum u bad))^2 * Q.vol ≤
    (2 * Cn + 4 * Cf^2 + 1) * lam^2 * R.vol
  have hsc := v13_scale_sum hd0 K.cubes hK.1 R
  have hpos : 0 ≤ lam^2 * R.vol := mul_nonneg (sq_nonneg lam) (hvol R)
  calc ∑ Q ∈ P', (K.realCoeff Q (badSum u bad))^2 * Q.vol
      ≤ ∑ Q ∈ P', (2 * ((N Q).toReal^2 * Q.vol) +
          2 * Cf^2 * lam^2 * ((Q.side / R.side) * Q.vol)) := Finset.sum_le_sum hreal
    _ = 2 * ∑ Q ∈ P', (N Q).toReal^2 * Q.vol +
          2 * Cf^2 * lam^2 * ∑ Q ∈ P', (Q.side / R.side) * Q.vol := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (Cn * lam^2 * R.vol) + 2 * Cf^2 * lam^2 * (2 * R.vol) := by
        gcongr
    _ ≤ _ := by nlinarith [hpos]

lemma v15_kernel_memLp {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (K : KernelFamily d) (A : ℝ)
    (hA : 0 < A) (hK : KernelBounds K A) (Q : Cube d) (hQ : Q ∈ K.cubes) (z : X d)
    (hz : z ∈ K.eligible Q) : MemLp (K.kernel Q z) 2 volume := by
  obtain ⟨hdiff, hbd⟩ := hK.2 Q hQ z hz
  have hh : 0 < Q.side := pow2_pos _
  set w : X d → ℝ := fun y => ((1 + ‖y - Q.center‖ / Q.side) ^ 10)⁻¹ with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
  have hw1 : ∀ y, w y ≤ 1 := fun y => by
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    have : 0 ≤ ‖y - Q.center‖ / Q.side := by positivity
    linarith
  have hwm : Measurable w := by
    simp only [hw]; fun_prop
  have hwL2 : MemLp w 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hwm.aestronglyMeasurable).2 ?_
    refine (v13_wshift_int hd Q.center Q.side hh).mono' (by fun_prop) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 y)]
    rw [abs_of_nonneg (by positivity)]
    calc w y ^ 2 = w y * w y := sq _
      _ ≤ w y * 1 := mul_le_mul_of_nonneg_left (hw1 y) (hw0 y)
      _ = _ := mul_one _
  refine (hwL2.const_mul (A * Q.side ^ (-(d:ℤ)) * 2 ^ 10)).of_le
    hdiff.continuous.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hc : 0 ≤ A * Q.side ^ (-(d:ℤ)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := hw0 y; positivity)]
  calc ‖K.kernel Q z y‖ ≤ A * Q.side ^ (-(d:ℤ)) * (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) :=
        (hbd y).1
    _ ≤ A * Q.side ^ (-(d:ℤ)) * (1 * (2 ^ 10 * w y)) :=
        mul_le_mul_of_nonneg_left (v13_decay_gen hd Q y) hc
    _ = _ := by ring

lemma v15_coeff_add {d : ℕ} (hd : d ≤ 2) [Nonempty (Fin d)] (K : KernelFamily d) (A : ℝ)
    (hA : 0 < A) (hK : KernelBounds K A) (Q : Cube d) (hQ : Q ∈ K.cubes)
    (f₁ f₂ : X d → ℂ) (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) :
    K.coefficient Q (fun y => f₁ y + f₂ y) ≤ K.coefficient Q f₁ + K.coefficient Q f₂ := by
  unfold KernelFamily.coefficient
  refine iSup₂_le fun z hz => ?_
  have hk := v15_kernel_memLp hd K A hA hK Q hQ z hz
  have i₁ : Integrable (fun y => K.kernel Q z y * f₁ y) := hk.integrable_mul hf₁
  have i₂ : Integrable (fun y => K.kernel Q z y * f₂ y) := hk.integrable_mul hf₂
  have e : (∫ y, K.kernel Q z y * (f₁ y + f₂ y)) =
      (∫ y, K.kernel Q z y * f₁ y) + ∫ y, K.kernel Q z y * f₂ y := by
    rw [← integral_add i₁ i₂]; congr 1; ext y; ring
  rw [e]
  calc ENNReal.ofReal ‖(∫ y, K.kernel Q z y * f₁ y) + ∫ y, K.kernel Q z y * f₂ y‖
      ≤ ENNReal.ofReal (‖∫ y, K.kernel Q z y * f₁ y‖ + ‖∫ y, K.kernel Q z y * f₂ y‖) :=
        ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = ENNReal.ofReal ‖∫ y, K.kernel Q z y * f₁ y‖ +
          ENNReal.ofReal ‖∫ y, K.kernel Q z y * f₂ y‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add (le_iSup₂ (f := fun z _ => ENNReal.ofReal
          ‖∫ y, K.kernel Q z y * f₁ y‖) z hz)
          (le_iSup₂ (f := fun z _ => ENNReal.ofReal ‖∫ y, K.kernel Q z y * f₂ y‖) z hz)

/-- Local packing gives local moments of the packet coefficients. -/
theorem local_packet_packing_and_moments {d : ℕ} (hd : d = 1 ∨ d = 2)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : ∃ C > 0,
    ∀ (K : KernelFamily d) (r : Fin d → Fin 3) (u : X d → ℂ) (V : X d → ℝ) (lam : ℝ),
    KernelBounds K A → KernelBessel K B → (∀ Q ∈ K.cubes, Q.grid = r) →
    MemLp u 2 volume → LocallyIntegrable V volume → (∀ᵐ x ∂volume, ‖u x‖ ≤ V x) →
    0 < lam → volume {x | ENNReal.ofReal lam < cubeMaximal V x} < ∞ →
    (∀ Q ∈ K.cubes, ∀ R ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x},
      ¬ Q.set ⊆ R.dilate 5) →
    CarlesonPacking K.cubes (fun Q ↦ (K.realCoeff Q u)^2) (C*lam^2) ∧
    ∀ (R₀ : Cube d) (n : ℕ),
      (∫ x in R₀.set, (positiveSum (K.cubes.filter (fun Q ↦ Q.set ⊆ R₀.set))
        (fun Q ↦ (K.realCoeff Q u)^2) x)^n) ≤
          (Nat.factorial n:ℝ)*(C*lam^2)^n*R₀.vol := by
  have hd0 : 0 < d := by rcases hd with h | h <;> omega
  have hd2 : d ≤ 2 := by rcases hd with h | h <;> omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨C₁₃, hC₁₃, h13⟩ := local_good_coefficient_packing hd A B ((2:ℝ)^d) hA hB (by positivity)
  obtain ⟨C₁₄, hC₁₄, h14⟩ := local_bad_coefficient_packing hd A B hA
  refine ⟨2 * C₁₃ + 2 * C₁₄, by positivity, ?_⟩
  intro K r u V lam hK hBes hr hu hV hdom hlam hfin hsep
  set bad := maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x} with hbad
  obtain ⟨hgb, -, hbL2⟩ := dominated_input_dyadic_cz hd r u V lam hu hV hdom hlam hfin
  set b := badSum u bad with hbdef
  set g : X d → ℂ := fun x => u x - b x with hgdef
  have hgL2 : MemLp g 2 volume := hu.sub hbL2
  obtain ⟨-, hpg⟩ := h13 K g lam hK hBes hgL2.aestronglyMeasurable hlam hgb
  have hpb : CarlesonPacking K.cubes (fun Q ↦ (K.realCoeff Q b)^2) (C₁₄*lam^2) :=
    h14 K r u V lam hK hBes hr hu hV hdom hlam hfin hsep
  have hu_eq : u = fun y => g y + b y := by
    funext y; simp [hgdef]
  have hpt : ∀ Q ∈ K.cubes,
      (K.realCoeff Q u)^2 ≤ 2 * (K.realCoeff Q g)^2 + 2 * (K.realCoeff Q b)^2 := by
    intro Q hQ
    have hfg := (hBes g hgL2).1 Q hQ
    have hfb := (hBes b hbL2).1 Q hQ
    have hle : K.coefficient Q u ≤ K.coefficient Q g + K.coefficient Q b := by
      rw [hu_eq]; exact v15_coeff_add hd2 K A hA hK Q hQ g b hgL2 hbL2
    have h1 : K.realCoeff Q u ≤ K.realCoeff Q g + K.realCoeff Q b := by
      unfold KernelFamily.realCoeff
      rw [← ENNReal.toReal_add hfg.ne hfb.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfg.ne, hfb.ne⟩) hle
    have h0 : 0 ≤ K.realCoeff Q u := ENNReal.toReal_nonneg
    have h0g : 0 ≤ K.realCoeff Q g := ENNReal.toReal_nonneg
    have h0b : 0 ≤ K.realCoeff Q b := ENNReal.toReal_nonneg
    nlinarith [sq_nonneg (K.realCoeff Q g - K.realCoeff Q b)]
  have hvol : ∀ Q : Cube d, 0 ≤ Q.vol := fun Q => by
    unfold Cube.vol Cube.side; have := pow2_pos Q.k; positivity
  have hpack : CarlesonPacking K.cubes (fun Q ↦ (K.realCoeff Q u)^2)
      ((2 * C₁₃ + 2 * C₁₄)*lam^2) := by
    intro R
    calc ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (K.realCoeff Q u)^2 * Q.vol
        ≤ ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set),
            (2 * (K.realCoeff Q g)^2 + 2 * (K.realCoeff Q b)^2) * Q.vol := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          exact mul_le_mul_of_nonneg_right (hpt Q (Finset.mem_filter.mp hQ).1) (hvol Q)
      _ = 2 * ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (K.realCoeff Q g)^2 * Q.vol +
          2 * ∑ Q ∈ K.cubes.filter (fun Q ↦ Q.set ⊆ R.set), (K.realCoeff Q b)^2 * Q.vol := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun Q _ => by ring
      _ ≤ 2 * (C₁₃ * lam^2 * R.vol) + 2 * (C₁₄ * lam^2 * R.vol) := by
          gcongr
          · exact hpg R
          · exact hpb R
      _ = _ := by ring
  refine ⟨hpack, fun R₀ n => ?_⟩
  exact positive_dyadic_factorial_moment K.cubes _ _ (by positivity) ⟨r, hr⟩
    (fun Q _ => sq_nonneg _) hpack R₀ n

def packetKernel2 (P : Finset (Cube 2)) (E : Cube 2 → Set Plane)
    (Φ : SchwartzMap ℝ ℂ) (φ : Cell → SchwartzMap ℝ ℂ) : KernelFamily 2 :=
  ⟨P, E, fun Q z y ↦ ((Q.side^(-(1/2:ℝ)):ℝ):ℂ)*dilation Q.side Φ (z 0-y 0)*conj (φ (Q.axis 1) (y 1))⟩
def packetKernel1 (P : Finset (Cube 1)) (φ : Cell → SchwartzMap ℝ ℂ) : KernelFamily 1 :=
  ⟨P, fun _ ↦ {0}, fun Q _ y ↦ ((Q.side^(-(1/2:ℝ)):ℝ):ℂ)*conj (φ (Q.axis 0) (y 0))⟩

/-! ### Frequency classes of a two-tree -/

lemma v16_zpow20 (x : ℝ) : x ^ (-20:ℤ) = (x ^ 20)⁻¹ := by
  rw [show (-20:ℤ) = -((20:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]

lemma v16_zpow40 (x : ℝ) : x ^ (-(40:ℤ)) = (x ^ 40)⁻¹ := by
  rw [show (-(40:ℤ)) = -((40:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]

lemma v16_schwartz_decay (f : SchwartzMap ℝ ℂ) :
    ∃ M > 0, ∀ t, ‖f t‖ ≤ M * (1 + |t|) ^ (-20:ℤ) := by
  set M := 2 ^ 20 * (Finset.Iic ((20:ℕ), (0:ℕ))).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f + 1
  refine ⟨M, by positivity, fun t => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((20:ℕ), (0:ℕ)))
    (k := 20) (n := 0) le_rfl le_rfl f t
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, show (2:ℝ) ^ ((20:ℕ), (0:ℕ)).1 = 2 ^ 20 from rfl] at h
  have hp : 0 < (1 + |t|) ^ 20 := by positivity
  rw [v16_zpow20, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  linarith

lemma v16_modulation_zero (f : ℝ → ℂ) : modulation (-0) f = f := by
  funext x; simp [modulation, character]

lemma v16_adapted_bounds {A : ℝ} {I : Cell} {ψ : SchwartzMap ℝ ℂ} (h : Adapted1 A I 0 ψ) (x : ℝ) :
    ‖ψ x‖ ≤ A * I.length ^ (-(1/2:ℝ)) * (1 + |x - I.center| / I.length) ^ (-(40:ℤ)) ∧
    ‖deriv ψ x‖ ≤ A * (I.length ^ (-(1/2:ℝ)) * I.length⁻¹) *
      (1 + |x - I.center| / I.length) ^ (-(40:ℤ)) := by
  have hl : 0 < I.length := pow2_pos _
  have h0 := h 0 (by norm_num) x
  have h1 := h 1 (by norm_num) x
  rw [v16_modulation_zero, iteratedDeriv_zero] at h0
  rw [v16_modulation_zero, iteratedDeriv_one] at h1
  refine ⟨by simpa using h0, ?_⟩
  refine h1.trans (le_of_eq ?_)
  congr 2
  rw [Nat.cast_one, Real.rpow_sub hl, Real.rpow_one, div_eq_mul_inv]

/-! ### Part A: kernel bounds -/

lemma v16_proj_norm (i : Fin 2) : ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    simpa using PiLp.norm_apply_le y i

lemma v16_coord_hasFDerivAt {F : ℝ → ℂ} (i : Fin 2) (y : Plane) (F'' : ℂ)
    (hF : HasDerivAt F F'' (y i)) :
    HasFDerivAt (fun y : Plane => F (y i))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) F'').comp
        (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) y :=
  hF.hasFDerivAt.comp y (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt

lemma v16_coord_norm (i : Fin 2) (c : ℂ) :
    ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp
        (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ ‖c‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h1 : ‖(1 : ℝ →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have := v16_proj_norm i
  calc ‖(1 : ℝ →L[ℝ] ℝ)‖ * ‖c‖ * ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖
      ≤ 1 * ‖c‖ * 1 := by gcongr
    _ = ‖c‖ := by ring

lemma v16_pcd_le (Q : Cube 2) (z y : Plane) (hz : z ∈ Q.set) :
    pointCubeDist y Q ≤ |y 0 - z 0| + |y 1 - (Q.axis 1).center| := by
  set q : Plane := point (z 0) ((Q.axis 1).center)
  have hq : q ∈ Q.set := by
    intro i
    fin_cases i
    · exact hz 0
    · show (Q.axis 1).center ∈ (Q.axis 1).set
      rw [Cell.set_eq]
      have hp := pow2_pos (Q.axis 1).k
      simp only [Cell.center, Cell.length, mem_Ico]
      constructor <;> linarith
  have hq0 : q 0 = z 0 := by simp [q, point]
  have hq1 : q 1 = (Q.axis 1).center := by simp [q, point]
  unfold pointCubeDist
  have hbdd : BddBelow {r | ∃ w ∈ Q.set, r = ⨆ i : Fin 2, |y i - w i|} :=
    ⟨0, by rintro r ⟨w, -, rfl⟩; exact supDist_nonneg y w⟩
  refine (csInf_le hbdd ⟨q, hq, rfl⟩).trans ?_
  refine ciSup_le fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hq0]; linarith [abs_nonneg (y 1 - (Q.axis 1).center)]
  · simp only [Fin.mk_one, Fin.isValue, hq1]; linarith [abs_nonneg (y 0 - z 0)]

lemma v16_decay_combine (α β ρ h : ℝ) (hh : 0 < h) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hle : ρ ≤ α + β) :
    (1 + α / h) ^ (-20:ℤ) * (1 + β / h) ^ (-(40:ℤ)) ≤ (1 + ρ / h) ^ (-20:ℤ) := by
  rw [v16_zpow20, v16_zpow20, v16_zpow40]
  have ha0 : 0 ≤ α / h := by positivity
  have hb0 : 0 ≤ β / h := by positivity
  have ha : 1 ≤ 1 + α / h := by linarith
  have hb : 1 ≤ 1 + β / h := by linarith
  have h1 : 1 + ρ / h ≤ (1 + α / h) * (1 + β / h) := by
    have : ρ / h ≤ α / h + β / h := by rw [← add_div]; exact div_le_div_of_nonneg_right hle hh.le
    nlinarith [mul_nonneg (by positivity : 0 ≤ α / h) (by positivity : 0 ≤ β / h)]
  have h2 : ((1 + β / h) ^ 40)⁻¹ ≤ ((1 + β / h) ^ 20)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hb (by norm_num))
  calc ((1 + α / h) ^ 20)⁻¹ * ((1 + β / h) ^ 40)⁻¹
      ≤ ((1 + α / h) ^ 20)⁻¹ * ((1 + β / h) ^ 20)⁻¹ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (((1 + α / h) * (1 + β / h)) ^ 20)⁻¹ := by rw [mul_pow, mul_inv]
    _ ≤ ((1 + ρ / h) ^ 20)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 20)

lemma v16_half_powers (h : ℝ) (hh : 0 < h) :
    h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ)) = h⁻¹ := by
  rw [← Real.rpow_add hh]; norm_num; exact Real.rpow_neg_one h

lemma v16_kernel_bounds (A M : ℝ) (hA : 0 < A) (hM : 0 < M) (Φ : SchwartzMap ℝ ℂ)
    (hΦ : ∀ t, ‖Φ t‖ ≤ M * (1 + |t|) ^ (-20:ℤ) ∧ ‖deriv Φ t‖ ≤ M * (1 + |t|) ^ (-20:ℤ))
    (Q : Cube 2) (ψ : SchwartzMap ℝ ℂ) (hψ : Adapted1 A (Q.axis 1) 0 ψ) (z : Plane)
    (hz : z ∈ Q.set) :
    let K : Plane → ℂ := fun y ↦
      ((Q.side^(-(1/2:ℝ)):ℝ):ℂ)*dilation Q.side Φ (z 0-y 0)*conj (ψ (y 1))
    Differentiable ℝ K ∧ ∀ y,
      ‖K y‖ ≤ (2*A*M)*Q.side^(-((2:ℕ):ℤ))*(1+pointCubeDist y Q/Q.side)^(-20:ℤ) ∧
      ‖fderiv ℝ K y‖ ≤ (2*A*M)*Q.side^(-((2:ℕ):ℤ)-1)*(1+pointCubeDist y Q/Q.side)^(-20:ℤ) := by
  intro K
  set h := Q.side with hhdef
  have hh : 0 < h := pow2_pos _
  have hlen : (Q.axis 1).length = h := rfl
  set c := (Q.axis 1).center
  set a : ℂ := ((h^(-(1/2:ℝ)):ℝ):ℂ) * (h⁻¹:ℂ)
  set F : ℝ → ℂ := fun t => a * Φ ((z 0 - t) / h)
  set G : ℝ → ℂ := fun s => conj (ψ s)
  have hK : K = fun y => F (y 0) * G (y 1) := by
    funext y; simp only [K, F, G, a, dilation]; ring
  -- derivatives of the factors
  set F' : ℝ → ℂ := fun t => a * ((-h⁻¹ : ℝ) • deriv Φ ((z 0 - t) / h))
  have hF : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    have hin : HasDerivAt (fun t : ℝ => (z 0 - t) / h) (-h⁻¹) t := by
      have := ((hasDerivAt_id t).const_sub (z 0)).div_const h
      simpa [neg_div, div_eq_mul_inv] using this
    have hΦd : HasDerivAt (fun u : ℝ => Φ u) (deriv Φ ((z 0 - t) / h)) ((z 0 - t) / h) :=
      (Φ.differentiableAt).hasDerivAt
    exact (hΦd.scomp t hin).const_mul a
  have hG : ∀ s, HasDerivAt G (conj (deriv ψ s)) s := fun s => by
    have := (Complex.conjCLE.hasFDerivAt (x := ψ s)).comp_hasDerivAt s
      (ψ.differentiableAt.hasDerivAt)
    simpa [G, Function.comp_def] using this
  have hKd : ∀ y : Plane, HasFDerivAt K
      (F (y 0) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (conj (deriv ψ (y 1)))).comp
        (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)) +
       G (y 1) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' (y 0))).comp
        (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ))) y := by
    intro y
    rw [hK]
    exact (v16_coord_hasFDerivAt 0 y _ (hF (y 0))).mul
      (v16_coord_hasFDerivAt 1 y _ (hG (y 1)))
  -- norms of the factors
  have ha : ‖a‖ = h ^ (-(1/2:ℝ)) * h⁻¹ := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
    rw [abs_of_pos (Real.rpow_pos_of_pos hh _), abs_of_pos hh]
  have hα : ∀ t, |(z 0 - t) / h| = |t - z 0| / h := fun t => by
    rw [abs_div, abs_of_pos hh, abs_sub_comm]
  have hFn : ∀ t, ‖F t‖ ≤ h ^ (-(1/2:ℝ)) * h⁻¹ * (M * (1 + |t - z 0| / h) ^ (-20:ℤ)) := by
    intro t
    simp only [F, norm_mul, ha]
    rw [← hα]
    exact mul_le_mul_of_nonneg_left (hΦ _).1 (by positivity)
  have hF'n : ∀ t, ‖F' t‖ ≤ h ^ (-(1/2:ℝ)) * h⁻¹ * h⁻¹ * (M * (1 + |t - z 0| / h) ^ (-20:ℤ)) := by
    intro t
    simp only [F', norm_mul, norm_smul, ha, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hh]
    rw [← hα]
    have := (hΦ ((z 0 - t) / h)).2
    calc h ^ (-(1/2:ℝ)) * h⁻¹ * (h⁻¹ * ‖deriv Φ ((z 0 - t) / h)‖)
        = h ^ (-(1/2:ℝ)) * h⁻¹ * h⁻¹ * ‖deriv Φ ((z 0 - t) / h)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hGn : ∀ s, ‖G s‖ ≤ A * h ^ (-(1/2:ℝ)) * (1 + |s - c| / h) ^ (-(40:ℤ)) := fun s => by
    simp only [G, Complex.norm_conj]; exact (v16_adapted_bounds hψ s).1
  have hG'n : ∀ s, ‖conj (deriv ψ s)‖ ≤
      A * (h ^ (-(1/2:ℝ)) * h⁻¹) * (1 + |s - c| / h) ^ (-(40:ℤ)) := fun s => by
    rw [Complex.norm_conj]; exact (v16_adapted_bounds hψ s).2
  have hdec : ∀ y : Plane, (1 + |y 0 - z 0| / h) ^ (-20:ℤ) * (1 + |y 1 - c| / h) ^ (-(40:ℤ)) ≤
      (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := fun y =>
    v16_decay_combine _ _ _ h hh (abs_nonneg _) (abs_nonneg _)
      (by have : Nonempty (Fin 2) := ⟨0⟩; exact pointCubeDist_nonneg y Q) (v16_pcd_le Q z y hz)
  have hhalf := v16_half_powers h hh
  have hz2 : h ^ (-((2:ℕ):ℤ)) = h⁻¹ * h⁻¹ := by
    rw [zpow_neg, zpow_natCast, sq, mul_inv]
  have hz3 : h ^ (-((2:ℕ):ℤ) - 1) = h⁻¹ * h⁻¹ * h⁻¹ := by
    rw [show -((2:ℕ):ℤ) - 1 = -((3:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, pow_succ, sq,
      mul_inv, mul_inv]
  refine ⟨fun y => (hKd y).differentiableAt, fun y => ⟨?_, ?_⟩⟩
  · rw [hK, norm_mul]
    have hD := hdec y
    have e1 := hFn (y 0)
    have e2 := hGn (y 1)
    have hx0 : 0 ≤ (1 + |y 0 - z 0| / h) ^ (-20:ℤ) := by positivity
    have hx1 : 0 ≤ (1 + |y 1 - c| / h) ^ (-(40:ℤ)) := by positivity
    calc ‖F (y 0)‖ * ‖G (y 1)‖
        ≤ (h ^ (-(1/2:ℝ)) * h⁻¹ * (M * (1 + |y 0 - z 0| / h) ^ (-20:ℤ))) *
          (A * h ^ (-(1/2:ℝ)) * (1 + |y 1 - c| / h) ^ (-(40:ℤ))) :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ = A * M * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * h⁻¹ *
          ((1 + |y 0 - z 0| / h) ^ (-20:ℤ) * (1 + |y 1 - c| / h) ^ (-(40:ℤ))) := by ring
      _ ≤ A * M * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * h⁻¹ *
          (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by gcongr
      _ ≤ (2*A*M) * h ^ (-((2:ℕ):ℤ)) * (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by
          rw [hhalf, hz2]
          have : 0 ≤ A * M * h⁻¹ * h⁻¹ * (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by
            have : Nonempty (Fin 2) := ⟨0⟩
            have := pointCubeDist_nonneg y Q
            positivity
          nlinarith
  · rw [(hKd y).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hD := hdec y
    have e1 := hFn (y 0)
    have e2 := hGn (y 1)
    have e3 := hF'n (y 0)
    have e4 := hG'n (y 1)
    have n1 := v16_coord_norm 1 (conj (deriv ψ (y 1)))
    have n0 := v16_coord_norm 0 (F' (y 0))
    have hx0 : 0 ≤ (1 + |y 0 - z 0| / h) ^ (-20:ℤ) := by positivity
    have hx1 : 0 ≤ (1 + |y 1 - c| / h) ^ (-(40:ℤ)) := by positivity
    have hP : 0 ≤ (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by
      have : Nonempty (Fin 2) := ⟨0⟩
      have := pointCubeDist_nonneg y Q
      positivity
    calc ‖F (y 0)‖ * ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (conj (deriv ψ (y 1)))).comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)‖ +
          ‖G (y 1)‖ * ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' (y 0))).comp
            (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)‖
        ≤ (h ^ (-(1/2:ℝ)) * h⁻¹ * (M * (1 + |y 0 - z 0| / h) ^ (-20:ℤ))) *
            (A * (h ^ (-(1/2:ℝ)) * h⁻¹) * (1 + |y 1 - c| / h) ^ (-(40:ℤ))) +
          (A * h ^ (-(1/2:ℝ)) * (1 + |y 1 - c| / h) ^ (-(40:ℤ))) *
            (h ^ (-(1/2:ℝ)) * h⁻¹ * h⁻¹ * (M * (1 + |y 0 - z 0| / h) ^ (-20:ℤ))) := by
          gcongr
          · exact n1.trans e4
          · exact n0.trans e3
      _ = 2 * A * M * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * h⁻¹ * h⁻¹ *
          ((1 + |y 0 - z 0| / h) ^ (-20:ℤ) * (1 + |y 1 - c| / h) ^ (-(40:ℤ))) := by ring
      _ ≤ 2 * A * M * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * h⁻¹ * h⁻¹ *
          (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by gcongr
      _ = (2*A*M) * h ^ (-((2:ℕ):ℤ)-1) * (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by
          rw [hhalf, hz3]; ring

/-! ### Part B1: lattice sums -/

lemma v16_zpow36_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : q ^ (-36:ℤ) ≤ p ^ (-36:ℤ) := by
  rw [show (-36:ℤ) = -((36:ℕ):ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le hpq 36)

lemma v16_int_sum (T : Finset ℤ) (x : ℝ) :
    ∑ n ∈ T, (1 + |x - n|) ^ (-36:ℤ) ≤ (2 ^ 36 + 1) * e04Sm := by
  set a := ⌊x⌋
  have ha1 : (a:ℝ) ≤ x := Int.floor_le x
  have ha2 : x < (a:ℝ) + 1 := Int.lt_floor_add_one x
  rw [← Finset.sum_filter_add_sum_filter_not T (fun n => a ≤ n)]
  have hup : ∑ n ∈ T.filter (fun n => a ≤ n), (1 + |x - n|) ^ (-36:ℤ) ≤ 2 ^ 36 * e04Sm := by
    have hinj : Set.InjOn (fun n : ℤ => (n - a).toNat) (T.filter (fun n => a ≤ n) : Set ℤ) := by
      intro n hn m hm h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn hm
      simp only at h
      omega
    calc ∑ n ∈ T.filter (fun n => a ≤ n), (1 + |x - n|) ^ (-36:ℤ)
        ≤ ∑ n ∈ T.filter (fun n => a ≤ n), 2 ^ 36 * e04f ((n - a).toNat : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have han : a ≤ n := (Finset.mem_filter.mp hn).2
          have hm : (((n - a).toNat : ℕ) : ℝ) = (n:ℝ) - a := by
            rw [show ((n - a).toNat : ℝ) = (((n - a).toNat : ℤ) : ℝ) by norm_cast,
              Int.toNat_of_nonneg (by omega)]; push_cast; ring
          rw [e04f, hm]
          have hp : 0 < (1 + ((n:ℝ) - a)) / 2 := by
            have : (a:ℝ) ≤ n := by exact_mod_cast han
            linarith
          have hle : (1 + ((n:ℝ) - a)) / 2 ≤ 1 + |x - n| := by
            have := neg_abs_le (x - n)
            have := abs_nonneg (x - n)
            linarith
          calc (1 + |x - n|) ^ (-36:ℤ) ≤ ((1 + ((n:ℝ) - a)) / 2) ^ (-36:ℤ) :=
                v16_zpow36_anti hp hle
            _ = 2 ^ 36 * (1 + ((n:ℝ) - a)) ^ (-36:ℤ) := by
                rw [div_zpow, show (-36:ℤ) = -((36:ℕ):ℤ) by norm_num, zpow_neg, zpow_neg,
                  zpow_natCast, zpow_natCast]
                field_simp
      _ = 2 ^ 36 * ∑ m ∈ (T.filter (fun n => a ≤ n)).image (fun n : ℤ => (n - a).toNat),
            e04f (m : ℝ) := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ 2 ^ 36 * e04Sm := mul_le_mul_of_nonneg_left (e04_finsum _) (by norm_num)
  have hlow : ∑ n ∈ T.filter (fun n => ¬ a ≤ n), (1 + |x - n|) ^ (-36:ℤ) ≤ e04Sm := by
    have hinj : Set.InjOn (fun n : ℤ => (a - 1 - n).toNat)
        (T.filter (fun n => ¬ a ≤ n) : Set ℤ) := by
      intro n hn m hm h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn hm
      simp only at h
      omega
    calc ∑ n ∈ T.filter (fun n => ¬ a ≤ n), (1 + |x - n|) ^ (-36:ℤ)
        ≤ ∑ n ∈ T.filter (fun n => ¬ a ≤ n), e04f ((a - 1 - n).toNat : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have han : n < a := lt_of_not_ge (Finset.mem_filter.mp hn).2
          have hm : (((a - 1 - n).toNat : ℕ) : ℝ) = (a:ℝ) - 1 - n := by
            rw [show ((a - 1 - n).toNat : ℝ) = (((a - 1 - n).toNat : ℤ) : ℝ) by norm_cast,
              Int.toNat_of_nonneg (by omega)]; push_cast; ring
          rw [e04f, hm]
          have hn' : (n:ℝ) + 1 ≤ a := by exact_mod_cast han
          have hp : 0 < 1 + ((a:ℝ) - 1 - n) := by linarith
          have hle : 1 + ((a:ℝ) - 1 - n) ≤ 1 + |x - n| := by
            have := le_abs_self (x - n)
            linarith
          exact v16_zpow36_anti hp hle
      _ = ∑ m ∈ (T.filter (fun n => ¬ a ≤ n)).image (fun n : ℤ => (a - 1 - n).toNat),
            e04f (m : ℝ) := by
          rw [Finset.sum_image hinj]
      _ ≤ e04Sm := e04_finsum _
  linarith

lemma v16_center_div (I : Cell) (t : ℝ) :
    |t - I.center| / I.length =
      |(t / I.length - (-1:ℝ) ^ I.k * (I.grid : ℕ) / 3 - 1 / 2) - (I.index : ℝ)| := by
  have hl : 0 < I.length := pow2_pos _
  rw [← abs_of_pos hl, ← abs_div, abs_of_pos hl]
  congr 1
  simp only [Cell.center, Cell.left]
  field_simp
  ring

lemma v16_lattice (S : Finset Cell) (k : ℤ) (g : Fin 3) (hS : ∀ I ∈ S, I.k = k ∧ I.grid = g)
    (t : ℝ) : ∑ I ∈ S, (1 + |t - I.center| / pow2 k) ^ (-36:ℤ) ≤ (2 ^ 36 + 1) * e04Sm := by
  set x := t / pow2 k - (-1:ℝ) ^ k * (g : ℕ) / 3 - 1 / 2
  have he : ∀ I ∈ S, (1 + |t - I.center| / pow2 k) ^ (-36:ℤ) =
      (fun n : ℤ => (1 + |x - n|) ^ (-36:ℤ)) I.index := by
    intro I hI
    obtain ⟨hk, hg⟩ := hS I hI
    have hl : I.length = pow2 k := by rw [Cell.length, hk]
    simp only
    rw [← hl, v16_center_div, hl, hk, hg]
  have hinj : Set.InjOn Cell.index (S : Set Cell) := by
    intro I hI J hJ h
    obtain ⟨hk, hg⟩ := hS I hI
    obtain ⟨hk', hg'⟩ := hS J hJ
    exact e05_cell_ext I J (hk.trans hk'.symm) h (hg.trans hg'.symm)
  rw [Finset.sum_congr rfl he, ← Finset.sum_image hinj (f := fun n : ℤ => (1 + |x - n|) ^ (-36:ℤ))]
  exact v16_int_sum _ x

/-! ### Part B2: the one-dimensional Bessel inequality -/

lemma v16_fourier1_eq (f : SchwartzMap ℝ ℂ) :
    fourier1 (f : ℝ → ℂ) = ((𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
  ext ξ
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold fourier1
  congr 1
  ext v
  rw [smul_eq_mul, mul_comm]
  congr 1
  unfold character
  congr 3
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma v16_orth (f g : SchwartzMap ℝ ℂ)
    (hdis : ∀ ξ, fourier1 f ξ = 0 ∨ fourier1 g ξ = 0) : ∫ x, f x * conj (g x) = 0 := by
  have hP := SchwartzMap.integral_inner_fourier_fourier g f
  have e1 : (∫ x, f x * conj (g x)) = ∫ x, inner ℂ (g x) (f x) := by
    congr 1
  rw [e1, ← hP]
  have : ∀ ξ, inner ℂ ((𝓕 g) ξ) ((𝓕 f) ξ) = 0 := by
    intro ξ
    rw [RCLike.inner_apply]
    have hf := congrFun (v16_fourier1_eq f) ξ
    have hg := congrFun (v16_fourier1_eq g) ξ
    rcases hdis ξ with h0 | h0
    · rw [← hf, h0, zero_mul]
    · rw [← hg, h0, map_zero, mul_zero]
  simp_rw [this]
  simp

def v16_gamma (A : ℝ) (I J : Cell) : ℝ :=
  if I.k = J.k then A ^ 2 * e03K * (1 + |I.center - J.center| / I.length) ^ (-36:ℤ) else 0

lemma v16_gamma_nonneg (A : ℝ) (I J : Cell) : 0 ≤ v16_gamma A I J := by
  have hK : 0 ≤ e03K := integral_nonneg fun z ↦ by positivity
  unfold v16_gamma; split_ifs
  · have : 0 < 1 + |I.center - J.center| / I.length := by
      have := pow2_pos I.k; unfold Cell.length; positivity
    positivity
  · exact le_rfl

lemma v16_gamma_symm (A : ℝ) (I J : Cell) : v16_gamma A I J = v16_gamma A J I := by
  unfold v16_gamma
  by_cases h : I.k = J.k
  · rw [ite_eq_left h, ite_eq_left h.symm, abs_sub_comm, Cell.length, Cell.length, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma v16_gamma_row (A : ℝ) (g : Fin 3) (S : Finset Cell) (hS : ∀ J ∈ S, J.grid = g) (I : Cell) :
    ∑ J ∈ S, v16_gamma A I J ≤ A ^ 2 * e03K * ((2 ^ 36 + 1) * e04Sm) := by
  have hK : 0 ≤ e03K := integral_nonneg fun z ↦ by positivity
  rw [← Finset.sum_filter_add_sum_filter_not S (fun J => J.k = I.k)]
  have h2 : ∑ J ∈ S.filter (fun J => ¬ J.k = I.k), v16_gamma A I J = 0 :=
    Finset.sum_eq_zero fun J hJ => by
      unfold v16_gamma
      rw [ite_eq_right (fun h => (Finset.mem_filter.mp hJ).2 h.symm)]
  rw [h2, add_zero]
  have h1 : ∑ J ∈ S.filter (fun J => J.k = I.k), v16_gamma A I J =
      A ^ 2 * e03K * ∑ J ∈ S.filter (fun J => J.k = I.k),
        (1 + |I.center - J.center| / pow2 I.k) ^ (-36:ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    unfold v16_gamma
    rw [ite_eq_left (Finset.mem_filter.mp hJ).2.symm]; rfl
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact v16_lattice _ I.k g (fun J hJ => ⟨(Finset.mem_filter.mp hJ).2,
    hS J (Finset.mem_filter.mp hJ).1⟩) I.center

lemma v16_bdd (ψ : SchwartzMap ℝ ℂ) : ∃ C, ∀ x, ‖ψ x‖ ≤ C := by
  obtain ⟨M, hM, h⟩ := v16_schwartz_decay ψ
  refine ⟨M, fun x => (h x).trans ?_⟩
  have : (1 + |x|) ^ (-20:ℤ) ≤ 1 := by
    rw [v16_zpow20]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg x]))
  nlinarith

lemma v16_int_prod (ψ₁ ψ₂ : SchwartzMap ℝ ℂ) : Integrable (fun x => ψ₁ x * conj (ψ₂ x)) := by
  obtain ⟨C, hC⟩ := v16_bdd ψ₁
  have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (ψ₂.integrable (μ := volume))).bdd_mul (c := C)
    ψ₁.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  simpa using h

lemma v16b_zpow36 (x : ℝ) : x ^ (-36:ℤ) = (x ^ 36)⁻¹ := by
  rw [show (-36:ℤ) = -((36:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]

/-- The identification `ℝ × ℝ ≃ Plane`, `(t, s) ↦ point t s`. -/
def v16b_e : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma v16b_e_mp : MeasurePreserving v16b_e volume volume := by
  have h1 := (volume_preserving_finTwoArrow ℝ).symm
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact h2.comp h1

lemma v16b_e0 (p : ℝ × ℝ) : v16b_e p 0 = p.1 := rfl

lemma v16b_e1 (p : ℝ × ℝ) : v16b_e p 1 = p.2 := rfl

lemma v16b_fubini (k ψ : ℝ → ℂ) (v : Plane → ℂ) :
    ‖∫ y : Plane, k (y 0) * conj (ψ (y 1)) * v y‖ₑ ≤
      ∫⁻ t, ‖k t‖ₑ * ‖∫ s, v (v16b_e (t, s)) * conj (ψ s)‖ₑ := by
  rw [← v16b_e_mp.integral_comp' (fun y : Plane => k (y 0) * conj (ψ (y 1)) * v y)]
  simp only [v16b_e0, v16b_e1]
  by_cases hi : Integrable (fun p : ℝ × ℝ => k p.1 * conj (ψ p.2) * v (v16b_e p))
  · rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl] at hi ⊢
    rw [integral_prod _ hi]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun x => ?_))
    show ‖∫ y, k x * conj (ψ y) * v (v16b_e (x, y))‖ₑ = _
    rw [← enorm_mul, ← integral_const_mul]
    congr 2
    funext s; ring
  · rw [integral_undef hi, enorm_zero]; exact zero_le

lemma v16b_kernel_pt (M h z0 c : ℝ) (Φ : SchwartzMap ℝ ℂ) (hM : 0 < M)
    (hΦ : ∀ u, ‖Φ u‖ ≤ M * (1 + |u|) ^ (-36:ℤ)) (hh : 0 < h) (hz : |z0 - c| ≤ h / 2) (t : ℝ) :
    ‖((h^(-(1/2:ℝ)):ℝ):ℂ) * dilation h Φ (z0 - t)‖ ≤
      M * 2 ^ 36 * (h ^ (-(1/2:ℝ)) * h⁻¹) * (1 + |t - c| / h) ^ (-36:ℤ) := by
  have hr : 0 < h ^ (-(1/2:ℝ)) := Real.rpow_pos_of_pos hh _
  simp only [dilation, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    abs_of_pos hr]
  have h1 : (1 + |(z0 - t) / h|) ^ (-36:ℤ) ≤ 2 ^ 36 * (1 + |t - c| / h) ^ (-36:ℤ) := by
    have hp : 0 < (1 + |t - c| / h) / 2 := by positivity
    have hle : (1 + |t - c| / h) / 2 ≤ 1 + |(z0 - t) / h| := by
      rw [abs_div, abs_of_pos hh]
      have h2 : |t - c| ≤ |z0 - t| + h / 2 := by
        calc |t - c| = |(t - z0) + (z0 - c)| := by ring_nf
          _ ≤ |t - z0| + |z0 - c| := abs_add_le _ _
          _ ≤ |z0 - t| + h / 2 := by rw [abs_sub_comm t z0]; linarith
      have h3 : |t - c| / h ≤ |z0 - t| / h + 1 / 2 := by
        have := div_le_div_of_nonneg_right h2 hh.le
        rw [add_div, show h / 2 / h = 1 / 2 by field_simp] at this
        exact this
      have : 0 ≤ |z0 - t| / h := by positivity
      linarith
    calc (1 + |(z0 - t) / h|) ^ (-36:ℤ) ≤ ((1 + |t - c| / h) / 2) ^ (-36:ℤ) :=
          v16_zpow36_anti hp hle
      _ = 2 ^ 36 * (1 + |t - c| / h) ^ (-36:ℤ) := by
          rw [div_zpow, show (-36:ℤ) = -((36:ℕ):ℤ) by norm_num, zpow_neg, zpow_neg,
            zpow_natCast, zpow_natCast]
          field_simp
  have hΦt := hΦ ((z0 - t) / h)
  have hX : 0 ≤ (1 + |t - c| / h) ^ (-36:ℤ) := by positivity
  calc h ^ (-(1/2:ℝ)) * (h⁻¹ * ‖Φ ((z0 - t) / h)‖)
      ≤ h ^ (-(1/2:ℝ)) * (h⁻¹ * (M * (2 ^ 36 * (1 + |t - c| / h) ^ (-36:ℤ)))) := by
        gcongr
        exact hΦt.trans (mul_le_mul_of_nonneg_left h1 hM.le)
    _ = _ := by ring

lemma v16b_cs (ω : ℝ → ℝ) (hω : Measurable ω) (a : ℝ → ℂ) (ha : AEStronglyMeasurable a) :
    (∫⁻ t, ENNReal.ofReal (ω t) * ‖a t‖ₑ) ^ 2 ≤
      (∫⁻ t, ENNReal.ofReal (ω t)) * ∫⁻ t, ENNReal.ofReal (ω t) * ‖a t‖ₑ ^ 2 := by
  have hf : AEMeasurable (fun t => ENNReal.ofReal (ω t)) := hω.ennreal_ofReal.aemeasurable
  have hg : AEMeasurable (fun t => ENNReal.ofReal (ω t) * ‖a t‖ₑ ^ 2) :=
    hf.mul (ha.enorm.pow_const 2)
  have key := ENNReal.lintegral_mul_norm_pow_le hf hg (p := 1/2) (q := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have hpt : ∀ t, ENNReal.ofReal (ω t) ^ (1/2:ℝ) * (ENNReal.ofReal (ω t) * ‖a t‖ₑ ^ 2) ^ (1/2:ℝ) =
      ENNReal.ofReal (ω t) * ‖a t‖ₑ := by
    intro t
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [show ENNReal.ofReal (ω t) * (ENNReal.ofReal (ω t) * ‖a t‖ₑ ^ 2) =
      (ENNReal.ofReal (ω t) * ‖a t‖ₑ) ^ (2:ℝ) by rw [ENNReal.rpow_two]; ring]
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [hpt] at key
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1/2:ℝ)) ^ 2 = x := by
    intro x; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ((∫⁻ t, ENNReal.ofReal (ω t)) ^ (1/2:ℝ) *
        (∫⁻ t, ENNReal.ofReal (ω t) * ‖a t‖ₑ ^ 2) ^ (1/2:ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le key 2
    _ = _ := by rw [mul_pow, hsq, hsq]

lemma v16b_weight_int (c h : ℝ) (hh : 0 < h) :
    ∫⁻ t, ENNReal.ofReal ((1 + |t - c| / h) ^ (-36:ℤ)) ≤ ENNReal.ofReal (h * e03K) := by
  rw [← e03_scaled_integral c h hh, ofReal_integral_eq_lintegral_ofReal
    (e03_scaled_integrable c h hh) (Eventually.of_forall fun t => Real.rpow_nonneg (by positivity) _)]
  refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ 1 + |t - c| / h := by have : 0 ≤ |t - c| / h := by positivity
                                      linarith
  calc (1 + |t - c| / h) ^ (-36:ℤ) ≤ (1 + |t - c| / h) ^ (-2:ℤ) :=
        zpow_le_zpow_right₀ h1 (by norm_num)
    _ = (1 + |t - c| / h) ^ (-(2:ℝ)) := by rw [← Real.rpow_intCast]; norm_num

lemma v16b_sq_enorm (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma v16b_bessel_t (S : Finset Cell) (ψ : Cell → SchwartzMap ℝ ℂ) (Cg : ℝ) (hCg : 0 ≤ Cg)
    (hbes : ∀ f : ℝ → ℂ, MemLp f 2 volume →
      ∑ I ∈ S, ‖∫ x, f x * conj (ψ I x)‖ ^ 2 ≤ Cg * ∫ x, ‖f x‖ ^ 2)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f) :
    ∑ I ∈ S, ‖∫ x, f x * conj (ψ I x)‖ₑ ^ 2 ≤ ENNReal.ofReal (Cg + 1) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  by_cases hfin : ∫⁻ x, ‖f x‖ₑ ^ 2 = ⊤
  · rw [hfin, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero]; linarith)]; exact le_top
  have hint : Integrable (fun x => ‖f x‖ ^ 2) := by
    refine ⟨hf.norm.pow 2, ?_⟩
    show ∫⁻ x, ‖‖f x‖ ^ 2‖ₑ < ⊤
    simp only [enorm_pow, enorm_norm]
    exact lt_top_iff_ne_top.2 hfin
  have hL2 : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hf).2 hint
  have h1 := hbes f hL2
  have hI0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => by positivity
  simp_rw [v16b_sq_enorm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity),
    ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  nlinarith

lemma v16b_slices (v : Plane → ℂ) (hv : MemLp v 2 volume) :
    ∫⁻ t, ∫⁻ s, ‖v (v16b_e (t, s))‖ₑ ^ 2 = ENNReal.ofReal (l2Sq v) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => v (v16b_e p)) :=
    hv.aestronglyMeasurable.comp_measurePreserving v16b_e_mp
  refine (lintegral_prod (μ := volume) (ν := volume) (fun p : ℝ × ℝ => ‖v (v16b_e p)‖ₑ ^ 2)
    (hm.enorm.pow_const 2)).symm.trans ?_
  rw [show ((volume : Measure ℝ).prod volume) = (volume : Measure (ℝ × ℝ)) from rfl]
  rw [v16b_e_mp.lintegral_comp_emb v16b_e.measurableEmbedding (fun y => ‖v y‖ₑ ^ 2)]
  have hint := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  rw [l2Sq, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
  exact lintegral_congr fun y => v16b_sq_enorm _

lemma v16b_cube_ext (Q Q' : Cube 2) (h0 : Q.axis 0 = Q'.axis 0) (h1 : Q.axis 1 = Q'.axis 1) :
    Q = Q' := by
  obtain ⟨k, ι, g⟩ := Q
  obtain ⟨k', ι', g'⟩ := Q'
  simp only [Cube.axis, Cell.mk.injEq] at h0 h1
  obtain ⟨hk, hi0, hg0⟩ := h0
  obtain ⟨-, hi1, hg1⟩ := h1
  subst hk
  have hι : ι = ι' := funext fun i => by fin_cases i <;> assumption
  have hg : g = g' := funext fun i => by fin_cases i <;> assumption
  subst hι hg; rfl

lemma v16b_group (P : Finset (Cube 2)) (r : Fin 2 → Fin 3) (hP : ∀ Q ∈ P, Q.grid = r)
    (f : Cell → ℝ) (hf : ∀ I, 0 ≤ f I) (t : ℝ) :
    ∑ Q ∈ P, (1 + |t - (Q.axis 0).center| / Q.side) ^ (-36:ℤ) * f (Q.axis 1) ≤
      ((2 ^ 36 + 1) * e04Sm) * ∑ I ∈ P.image (fun Q => Q.axis 1), f I := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q => Q.axis 1) (t := P.image (fun Q => Q.axis 1))
    (fun Q hQ => Finset.mem_image_of_mem _ hQ), Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have e1 : ∑ Q ∈ P with Q.axis 1 = I,
      (1 + |t - (Q.axis 0).center| / Q.side) ^ (-36:ℤ) * f (Q.axis 1) =
      (∑ J ∈ (P.filter (fun Q => Q.axis 1 = I)).image (fun Q => Q.axis 0),
        (1 + |t - J.center| / pow2 I.k) ^ (-36:ℤ)) * f I := by
    rw [Finset.sum_image, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQI := (Finset.mem_filter.mp hQ).2
      have hs : Q.side = pow2 I.k := by rw [← hQI]; rfl
      rw [hs, hQI]
    · intro Q hQ Q' hQ' h
      exact v16b_cube_ext Q Q' h
        (((Finset.mem_filter.mp hQ).2).trans ((Finset.mem_filter.mp hQ').2).symm)
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (hf I)
  refine v16_lattice _ I.k (r 0) (fun J hJ => ?_) t
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hJ
  have hQ' := Finset.mem_filter.mp hQ
  refine ⟨by rw [← hQ'.2]; rfl, ?_⟩
  show Q.grid 0 = r 0
  rw [hP Q hQ'.1]

lemma v16b_group_e (P : Finset (Cube 2)) (r : Fin 2 → Fin 3) (hP : ∀ Q ∈ P, Q.grid = r)
    (g : Cell → ℂ) (t : ℝ) :
    ∑ Q ∈ P, ENNReal.ofReal ((1 + |t - (Q.axis 0).center| / Q.side) ^ (-36:ℤ)) *
        ‖g (Q.axis 1)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 ^ 36 + 1) * e04Sm) * ∑ I ∈ P.image (fun Q => Q.axis 1), ‖g I‖ₑ ^ 2 := by
  have hω : ∀ Q : Cube 2, 0 ≤ (1 + |t - (Q.axis 0).center| / Q.side) ^ (-36:ℤ) := fun Q => by
    positivity
  simp_rw [v16b_sq_enorm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ => by positivity),
    ← ENNReal.ofReal_mul (by norm_num [e04Sm])]
  rw [show ∑ Q ∈ P, ENNReal.ofReal ((1 + |t - (Q.axis 0).center| / Q.side) ^ (-36:ℤ)) *
        ENNReal.ofReal (‖g (Q.axis 1)‖ ^ 2) =
      ∑ Q ∈ P, ENNReal.ofReal ((1 + |t - (Q.axis 0).center| / Q.side) ^ (-36:ℤ) *
        ‖g (Q.axis 1)‖ ^ 2) from
      Finset.sum_congr rfl fun Q _ => (ENNReal.ofReal_mul (hω Q)).symm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun Q _ => mul_nonneg (hω Q) (by positivity))]
  exact ENNReal.ofReal_le_ofReal (v16b_group P r hP (fun I => ‖g I‖ ^ 2) (fun I => by positivity) t)

lemma v16b_ofReal3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (Y : ℝ≥0∞) :
    ENNReal.ofReal x * (ENNReal.ofReal y * Y) * ENNReal.ofReal z =
      ENNReal.ofReal (x * y * z) * Y := by
  rw [ENNReal.ofReal_mul (mul_nonneg hx hy), ENNReal.ofReal_mul hx]; ring

/-! ### Assembly -/

lemma v16_bounds_mono (K : KernelFamily 2) {A A' : ℝ} (h : KernelBounds K A) (hA : A ≤ A') :
    KernelBounds K A' := by
  refine ⟨h.1, fun Q hQ z hz => ⟨(h.2 Q hQ z hz).1, fun y => ⟨?_, ?_⟩⟩⟩
  · refine ((h.2 Q hQ z hz).2 y).1.trans ?_
    have h1 : 0 ≤ Q.side ^ (-((2:ℕ):ℤ)) := zpow_nonneg (pow2_pos _).le _
    have h2 : 0 ≤ (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) :=
      zpow_nonneg (by have := pointCubeDist_nonneg y Q; have : 0 < Q.side := pow2_pos Q.k; positivity) _
    gcongr
  · refine ((h.2 Q hQ z hz).2 y).2.trans ?_
    have h1 : 0 ≤ Q.side ^ (-((2:ℕ):ℤ)-1) := zpow_nonneg (pow2_pos _).le _
    have h2 : 0 ≤ (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) :=
      zpow_nonneg (by have := pointCubeDist_nonneg y Q; have : 0 < Q.side := pow2_pos Q.k; positivity) _
    gcongr

lemma v16_bessel_mono {d : ℕ} (K : KernelFamily d) {B B' : ℝ} (h : KernelBessel K B) (hB : B ≤ B') :
    KernelBessel K B' := by
  intro v hv
  refine ⟨(h v hv).1, (h v hv).2.trans ?_⟩
  have : 0 ≤ l2Sq v := integral_nonneg fun x => by positivity
  gcongr

def badCells (r : Fin 3) (V : ℝ → ℝ) (lam : ℝ) : Set Cell :=
  {I | I.grid = r ∧ I.set ⊆ {x | ENNReal.ofReal lam < maximal1 (fun y ↦ (V y:ℂ)) x} ∧
    ∀ J : Cell, I.childOf J → ¬ J.set ⊆ {x | ENNReal.ofReal lam < maximal1 (fun y ↦ (V y:ℂ)) x}}

lemma v17_char_tg (ξ : ℝ) : (fun x : ℝ ↦ character (ξ*x)).HasTemperateGrowth := by
  unfold character
  have h1 : (fun x : ℝ ↦ 2*Real.pi*(ξ*x)).HasTemperateGrowth := by fun_prop
  have := Complex.hasTemperateGrowth_exp_mul_I.comp h1
  convert this using 2 with x
  simp [Function.comp_apply]

/-- Modulation of a Schwartz function. -/
def v17_mod (ξ : ℝ) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ character (ξ*x)) f

lemma v17_mod_apply (ξ : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    v17_mod ξ f x = character (ξ*x) * f x := by
  rw [v17_mod, SchwartzMap.smulLeftCLM_apply_apply (v17_char_tg ξ), smul_eq_mul]

lemma v17_fourier_mod (ξ : ℝ) (f : SchwartzMap ℝ ℂ) (η : ℝ) :
    fourier1 (v17_mod (-ξ) f) η = fourier1 f (η + ξ) := by
  unfold fourier1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [v17_mod_apply]
  have : character (-ξ * y) * character (-y * η) = character (-y * (η + ξ)) := by
    rw [← character_add]; congr 1; ring
  rw [← this]; ring

lemma v17_tsupport_mod (ξ : ℝ) (f : SchwartzMap ℝ ℂ) :
    tsupport (fourier1 (v17_mod (-ξ) f)) ⊆ (fun η => η + ξ) ⁻¹' tsupport (fourier1 f) := by
  have e : fourier1 (v17_mod (-ξ) f) = fourier1 f ∘ (fun η => η + ξ) := by
    funext η; exact v17_fourier_mod ξ f η
  rw [e]
  exact tsupport_comp_subset_preimage _ (by fun_prop)

lemma v17_coeff_demod (ξ : ℝ) (φ : SchwartzMap ℝ ℂ) (h : ℝ → ℂ) :
    ∫ t, conj (v17_mod (-ξ) φ t) * (character (-ξ * t) * h t) = coeff h φ := by
  unfold coeff
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [v17_mod_apply, map_mul]
  have h1 : conj (character (-ξ * t)) * character (-ξ * t) = 1 := by
    rw [Complex.conj_mul', norm_character]; simp
  calc conj (character (-ξ * t)) * conj (φ t) * (character (-ξ * t) * h t)
      = (conj (character (-ξ * t)) * character (-ξ * t)) * (h t * conj (φ t)) := by ring
    _ = h t * conj (φ t) := by rw [h1, one_mul]

/-- Adaptation survives a bounded frequency shift. -/
lemma v17_adapted (A ξ0 lc : ℝ) (hA : 0 ≤ A) (I : Cell) (φ : SchwartzMap ℝ ℂ)
    (hφ : Adapted1 A I lc φ) (hoff : |lc - ξ0| ≤ 2050 / I.length) :
    Adapted1 (A * (1 + 2*Real.pi*2050)^40) I 0 (v17_mod (-ξ0) φ) := by
  intro r hr x
  have hL : 0 < I.length := pow2_pos _
  set L := I.length with hLdef
  set a : ℝ := 2*Real.pi*2050 with ha
  have ha0 : 0 ≤ a := by positivity
  set τ := lc - ξ0 with hτ
  set m : ℝ → ℂ := modulation (-lc) φ with hm
  have hfun : modulation (-0) (v17_mod (-ξ0) φ) =
      fun x => character (τ * x) * m x := by
    rw [v16_modulation_zero]
    funext x
    simp only [v17_mod_apply, hm, modulation]
    rw [← mul_assoc, ← character_add]; congr 2; ring
  rw [hfun]
  have hc1 : ContDiffAt ℝ r (fun x : ℝ => character (τ * x)) x :=
    (w05_char_smooth τ r).contDiffAt
  have hc2 : ContDiffAt ℝ r m x := by
    have : ContDiff ℝ r m := by
      rw [hm]; unfold modulation
      exact (w05_char_smooth (-lc) r).mul (φ.smooth r)
    exact this.contDiffAt
  rw [iteratedDeriv_fun_mul hc1 hc2]
  set w := (1 + |x - I.center| / L) ^ (-(40:ℤ)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hterm : ∀ i ∈ Finset.range (r+1),
      ‖(r.choose i : ℂ) * iteratedDeriv i (fun x : ℝ => character (τ * x)) x *
        iteratedDeriv (r - i) m x‖ ≤
      (r.choose i : ℝ) * a^i * (A * L ^ (-(1/2:ℝ) - r) * w) := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_mul, w05_char_iter_norm]
    have h2 := hφ (r - i) (by omega) x
    have hτb : 2 * Real.pi * |τ| ≤ a / L := by
      rw [ha]
      calc 2 * Real.pi * |τ| ≤ 2 * Real.pi * (2050 / L) := by gcongr
        _ = 2 * Real.pi * 2050 / L := by ring
    have hpow : (2 * Real.pi * |τ|)^i ≤ (a / L)^i := pow_le_pow_left₀ (by positivity) hτb i
    have hrp : L ^ (-(1/2:ℝ) - ((r - i : ℕ) : ℝ)) = L ^ (-(1/2:ℝ) - r) * L ^ i := by
      rw [← Real.rpow_natCast L i, ← Real.rpow_add hL, Nat.cast_sub hi']; congr 1; ring
    have hcn : ‖((r.choose i : ℕ) : ℂ)‖ = (r.choose i : ℝ) := by
      rw [Complex.norm_natCast]
    rw [hcn]
    calc (r.choose i : ℝ) * (2 * Real.pi * |τ|)^i * ‖iteratedDeriv (r - i) m x‖
        ≤ (r.choose i : ℝ) * (a / L)^i *
          (A * L ^ (-(1/2:ℝ) - ((r - i : ℕ) : ℝ)) * w) := by
          gcongr
      _ = (r.choose i : ℝ) * a^i * (A * L ^ (-(1/2:ℝ) - r) * w) * ((L^i)⁻¹ * L^i) := by
          rw [hrp, div_pow]; field_simp
      _ = _ := by rw [inv_mul_cancel₀ (by positivity), mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (r+1), (r.choose i : ℝ) * a^i = (a + 1)^r := by
    rw [add_pow]; refine Finset.sum_congr rfl fun i _ => ?_; rw [one_pow]; ring
  rw [hsum]
  have hle : (a + 1)^r ≤ (1 + a)^40 := by
    rw [add_comm]; exact pow_le_pow_right₀ (by linarith) hr
  have hp : 0 ≤ A * L ^ (-(1/2:ℝ) - r) * w := by positivity
  calc (a + 1)^r * (A * L ^ (-(1/2:ℝ) - r) * w) ≤ (1 + a)^40 * (A * L ^ (-(1/2:ℝ) - r) * w) := by
        gcongr
    _ = _ := by ring

/-! ### Transfer between cells and one-dimensional cubes -/

def v17_cc (I : Cell) : Cube 1 := ⟨I.k, fun _ => I.index, fun _ => I.grid⟩

lemma v17_cc_axis (I : Cell) : (v17_cc I).axis 0 = I := rfl

lemma v17_cc_side (I : Cell) : (v17_cc I).side = I.length := rfl

lemma v17_cc_vol (I : Cell) : (v17_cc I).vol = I.length := by
  simp [Cube.vol, v17_cc_side]

lemma v17_cc_inj {I J : Cell} (h : v17_cc I = v17_cc J) : I = J := by
  rw [← v17_cc_axis I, ← v17_cc_axis J, h]

lemma v17_E_apply (y : X 1) : Maximal.m02E1 y = y 0 := rfl

lemma v17_symm_apply (t : ℝ) (i : Fin 1) : Maximal.m02E1.symm t i = t := rfl

lemma v17_mem_cube (Q : Cube 1) (x : X 1) : x ∈ Q.set ↔ x 0 ∈ (Q.axis 0).set := by
  simp only [Cube.set, Set.mem_ofPred_eq, Fin.forall_fin_one]

lemma v17_mem_dilate (Q : Cube 1) (a : ℝ) (x : X 1) :
    x ∈ Q.dilate a ↔ x 0 ∈ (Q.axis 0).dilate a := by
  simp only [Cube.dilate, Set.mem_ofPred_eq, Fin.forall_fin_one]

lemma v17_cc_subset (I J : Cell) : (v17_cc I).set ⊆ (v17_cc J).set ↔ I.set ⊆ J.set := by
  constructor
  · intro h t ht
    have h1 : Maximal.m02E1.symm t ∈ (v17_cc I).set := by
      rw [v17_mem_cube, v17_symm_apply, v17_cc_axis]; exact ht
    have := h h1
    rw [v17_mem_cube, v17_symm_apply, v17_cc_axis] at this; exact this
  · intro h x hx
    rw [v17_mem_cube, v17_cc_axis] at hx ⊢; exact h hx

lemma v17_enorm_real (r : ℝ) : ‖((r : ℝ) : ℂ)‖ₑ = ‖r‖ₑ := by
  simp only [enorm, Complex.nnnorm_real]

lemma v17_cubeMax_eq (V : ℝ → ℝ) (x : X 1) :
    cubeMaximal (fun y : X 1 => V (y 0)) x = maximal1 (fun y => (V y : ℂ)) (x 0) := by
  rw [Maximal.m02_cubeMaximal_eq, Maximal.m02_maximal1_eq]
  set g : ℝ → ℝ≥0∞ := fun t => ‖V t‖ₑ with hg
  have hg' : (fun y : ℝ => ‖((V y : ℝ) : ℂ)‖ₑ) = g := by
    funext t; exact v17_enorm_real _
  rw [hg']
  change Maximal.m02CubeMax (fun z => g (Maximal.m02E1 z)) x = Maximal.maximal1E g (x 0)
  apply le_antisymm
  · unfold Maximal.m02CubeMax
    refine iSup_le fun a => iSup_le fun h => iSup_le fun hh => iSup_le fun hx => ?_
    have hset : Maximal.m02CubeSet a h = Maximal.m02E1 ⁻¹' Icc (a 0 - h) (a 0 + h) := by
      ext z
      simp only [Set.mem_preimage, Maximal.m02CubeSet, Set.mem_ofPred_eq, Fin.forall_fin_one,
        Set.mem_Icc, v17_E_apply, abs_le]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith
    rw [hset, Maximal.m02_E1_mp.setLIntegral_comp_preimage_emb Maximal.m02E1.measurableEmbedding]
    have hden : ENNReal.ofReal ((2 * h) ^ 1) = ENNReal.ofReal (a 0 + h - (a 0 - h)) := by
      congr 1; ring
    rw [hden]
    have hx0 := abs_le.mp (hx 0)
    exact Maximal.m02_avg_le_max1E g (x 0) _ _ (by linarith) ⟨by linarith, by linarith⟩
  · have := Maximal.m02_max1E_le_cube g (x 0)
    have hx : Maximal.m02E1.symm (x 0) = x := Maximal.m02E1.symm_apply_apply x
    rw [hx] at this
    exact this

lemma v17_locInt (V : ℝ → ℝ) (hV : LocallyIntegrable V volume) :
    LocallyIntegrable (fun y : X 1 => V (y 0)) volume := by
  rw [locallyIntegrable_iff] at hV ⊢
  intro K hK
  have hcont : Continuous (fun y : X 1 => y 0) := by fun_prop
  have hKc : IsCompact (Maximal.m02E1 '' K) := hK.image hcont
  have h1 := hV _ hKc
  rw [← Maximal.m02_E1_mp.integrableOn_comp_preimage Maximal.m02E1.measurableEmbedding,
    Set.preimage_image_eq K Maximal.m02E1.injective] at h1
  exact h1

lemma v17_realCoeff (S : Finset (Cube 1)) (ψ : Cell → SchwartzMap ℝ ℂ) (Q : Cube 1)
    (g : ℝ → ℂ) :
    (packetKernel1 S ψ).realCoeff Q (fun y => g (y 0)) =
      Q.side ^ (-(1/2:ℝ)) * ‖∫ t, conj (ψ (Q.axis 0) t) * g t‖ := by
  unfold KernelFamily.realCoeff KernelFamily.coefficient packetKernel1
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
  rw [ENNReal.toReal_ofReal (norm_nonneg _)]
  have hs : 0 ≤ Q.side ^ (-(1/2:ℝ)) := Real.rpow_nonneg (pow2_pos _).le _
  have e : (∫ y : X 1, ((Q.side ^ (-(1/2:ℝ)) : ℝ) : ℂ) * conj (ψ (Q.axis 0) (y 0)) * g (y 0)) =
      ∫ t, ((Q.side ^ (-(1/2:ℝ)) : ℝ) : ℂ) * conj (ψ (Q.axis 0) t) * g t :=
    Maximal.m02_E1_mp.integral_comp' (f := Maximal.m02E1)
      (fun t => ((Q.side ^ (-(1/2:ℝ)) : ℝ) : ℂ) * conj (ψ (Q.axis 0) t) * g t)
  rw [e]
  simp_rw [mul_assoc]
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]

lemma v17_sq_vol (s x : ℝ) (hs : 0 < s) : (s ^ (-(1/2:ℝ)) * x)^2 * s ^ 1 = x^2 := by
  have : (s ^ (-(1/2:ℝ)))^2 * s = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hs.ne']
  calc (s ^ (-(1/2:ℝ)) * x)^2 * s ^ 1 = ((s ^ (-(1/2:ℝ)))^2 * s) * x^2 := by ring
    _ = _ := by rw [this, one_mul]

/-! ### Frequency classes of a two-tree -/

def v17_off (ξ : ℝ) (p : Tile) : ℤ := ⌊ξ / p.omega.length⌋ - p.omega.index

lemma v17_omega_left (ω : Cell) (h : ω.grid = 0) : ω.left = ω.length * ω.index := by
  simp [Cell.left, h]

lemma v17_off_mem (ξ : ℝ) (p : Tile) (hg : p.omega.grid = 0) (hξ : ξ ∈ p.omega.dilate 3) :
    v17_off ξ p ∈ Finset.Icc (-1 : ℤ) 1 := by
  simp only [Finset.mem_Icc, v17_off]
  have hl : 0 < p.omega.length := pow2_pos _
  set L := p.omega.length
  have hc : p.omega.center = L * p.omega.index + L / 2 := by
    rw [Cell.center, v17_omega_left _ hg]
  obtain ⟨h1, h2⟩ := hξ
  rw [hc] at h1 h2
  have e1 : (p.omega.index : ℝ) - 1 ≤ ξ / L := by
    rw [le_div_iff₀ hl]; linarith
  have e2 : ξ / L < (p.omega.index : ℝ) + 2 := by
    rw [div_lt_iff₀ hl]; linarith
  have f1 : p.omega.index - 1 ≤ ⌊ξ / L⌋ := Int.le_floor.2 (by push_cast; exact e1)
  have f2 : ⌊ξ / L⌋ < p.omega.index + 2 := Int.floor_lt.2 (by push_cast; exact e2)
  constructor <;> omega

lemma v17_cell_ext {I J : Cell} (h1 : I.k = J.k) (h2 : I.index = J.index) (h3 : I.grid = J.grid) :
    I = J := by
  cases I; cases J; simp_all

lemma v17_term (S : Finset (Cube 1)) (ψ : Cell → SchwartzMap ℝ ℂ) (Q : Cube 1) (ξ : ℝ)
    (φ0 : SchwartzMap ℝ ℂ) (h : ℝ → ℂ) (hψ : ψ (Q.axis 0) = v17_mod (-ξ) φ0) :
    ((packetKernel1 S ψ).realCoeff Q (fun y => character (-ξ * y 0) * h (y 0)))^2 * Q.vol =
      ‖coeff h φ0‖^2 := by
  have e := v17_realCoeff S ψ Q (fun t => character (-ξ * t) * h t)
  beta_reduce at e
  rw [e, hψ, v17_coeff_demod, Cube.vol]
  exact v17_sq_vol _ _ (pow2_pos _)

lemma v17_dilate_mono (I : Cell) {a b : ℝ} (hab : a ≤ b) : I.dilate a ⊆ I.dilate b := by
  have hl : 0 < I.length := pow2_pos _
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have : a * I.length ≤ b * I.length := mul_le_mul_of_nonneg_right hab hl.le
  constructor <;> linarith

end RectangleFourierSum.Internal
