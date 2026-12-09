module

public import RectangleFourierSum.VectorValued
public import RectangleFourierSum.LpTorus
public import Carleson.TwoSidedCarleson.MainTheorem

@[expose] public section

/-! # The diagonal term

The diagonal part of the operator: a modulated Calderón--Zygmund operator, bounded
via the two-sided metric Carleson theorem of the `Carleson` library in `Upstream/`.

To apply the metric-space theorem `two_sided_metric_carleson`,
`euclidean_linear_phase_metric_instances` and the kernel adapter
`diagonal_kernel_two_sided_metric_data` verify, concretely on the Euclidean plane, every
inequality and every structural field of the upstream classes

* `MeasureTheory.DoublingMeasure X (defaultA a)`,
* `CompatibleFunctions ℝ X (defaultA a)` (with `Θ = ℚ²`, `coeΘ ξ = 2π ξ·x`,
  and `dist_{x,r} ξ η = 4π max(r,0) |ξ-η|`),
* `IsCancellative X (defaultτ a)`,
* `IsTwoSidedKernel a K` and the hypothesis
  `HasBoundedStrongType (czOperator K r) 2 2 volume volume (C_Ts a)`,

where `defaultA a = 2^a`, `defaultτ a = a⁻¹`, `C_K a = C_Ts a = 2^(a^3)`.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate FourierTransform
namespace RectangleFourierSum.Internal.Diagonal
attribute [local instance] Classical.propDecidable
attribute [-instance] InnerProductSpace.DoublingMeasure
open RectangleFourierSum.Internal.Vector (TestFn modMax CZKernel OffSupportRep LinearOnTest WeakTypeTest
  weightedNorm dot modulated_bounds_for_rubio_weights rubio_weight_only_vector_extrapolation)

/-! ## Euclidean linear phases as upstream metric data -/

/-- A rational frequency vector, viewed in the plane. -/
def ratVec (ξ : Fin 2 → ℚ) : Plane := point (ξ 0) (ξ 1)

/-- The linear phase `θ_ξ(x) = 2π ξ·x` (upstream `coeΘ ξ`, real valued). -/
def linearPhase (ξ : Fin 2 → ℚ) (x : Plane) : ℝ :=
  2 * Real.pi * ((ξ 0 : ℝ) * x 0 + (ξ 1 : ℝ) * x 1)

/-- The phase distance `d_{x,r}(ξ,η) = 4π max(r,0) |ξ-η|` (independent of the center). -/
def phaseDist (r : ℝ) (ξ η : Fin 2 → ℚ) : ℝ :=
  4 * Real.pi * max r 0 * ‖ratVec ξ - ratVec η‖

/-- Ball of the phase pseudometric with scale `r`, center `ζ`, radius `ρ`. -/
def phaseBall (r : ℝ) (ζ : Fin 2 → ℚ) (ρ : ℝ) : Set (Fin 2 → ℚ) :=
  {η | phaseDist r η ζ < ρ}

/-- Upstream `localOscillation E θ_ξ θ_η`, transcribed. -/
def phaseOscillation (E : Set Plane) (ξ η : Fin 2 → ℚ) : ℝ≥0∞ :=
  ⨆ z ∈ E ×ˢ E, ENNReal.ofReal
    ‖linearPhase ξ z.1 - linearPhase η z.1 - linearPhase ξ z.2 + linearPhase η z.2‖

/-- Upstream `iLipENorm φ x₀ R` (inhomogeneous Lipschitz norm on a ball), transcribed. -/
def iLipENormPlane (φ : Plane → ℂ) (x₀ : Plane) (R : ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ ball x₀ R, ‖φ x‖ₑ) +
  ENNReal.ofReal R * ⨆ (x ∈ ball x₀ R) (y ∈ ball x₀ R) (_ : x ≠ y), ‖φ x - φ y‖ₑ / edist x y

@[simp] lemma z01_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

@[simp] lemma z01_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

lemma z01_norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

lemma z01_norm (x : Plane) : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [← z01_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma z01_coord_le (x : Plane) (k : Fin 2) : |x k| ≤ ‖x‖ := by
  rw [z01_norm]
  apply Real.abs_le_sqrt
  fin_cases k <;> simp <;> positivity

lemma z01_inner (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma z01_phase_sub (ξ η : Fin 2 → ℚ) (z : Plane) :
    linearPhase ξ z - linearPhase η z = 2 * Real.pi * inner ℝ (ratVec ξ - ratVec η) z := by
  rw [z01_inner]; simp [linearPhase, ratVec]; ring

lemma z01_ball_radius {x₁ x₂ : Plane} {r₁ r₂ : ℝ} (h : ball x₁ r₁ ⊆ ball x₂ r₂) (hr : 0 < r₁) :
    r₁ ≤ r₂ := by
  set e : Plane := point 1 0
  have he : ‖e‖ = 1 := by rw [z01_norm]; simp [e]
  by_contra hlt
  push Not at hlt
  have h0 : x₁ ∈ ball x₂ r₂ := h (mem_ball_self hr)
  have hr2 : 0 < r₂ := lt_of_le_of_lt dist_nonneg h0
  set s := (r₁ + r₂) / 2
  have hs1 : s < r₁ := by simp only [s]; linarith
  have hs2 : r₂ < s := by simp only [s]; linarith
  have hp : x₁ + s • e ∈ ball x₂ r₂ := h (by
    rw [mem_ball, dist_eq_norm]; simp [norm_smul, he, abs_of_pos (by linarith : (0:ℝ) < s)]; exact hs1)
  have hq : x₁ - s • e ∈ ball x₂ r₂ := h (by
    rw [mem_ball, dist_eq_norm]; simp [norm_smul, he, abs_of_pos (by linarith : (0:ℝ) < s)]; exact hs1)
  have hpq : dist (x₁ + s • e) (x₁ - s • e) = 2 * s := by
    rw [dist_eq_norm]
    have : x₁ + s • e - (x₁ - s • e) = (2 * s) • e := by
      rw [mul_smul]; abel_nf; simp [two_smul]
    rw [this, norm_smul, he]; simp; linarith
  have := dist_triangle_right (x₁ + s • e) (x₁ - s • e) x₂
  rw [mem_ball] at hp hq
  linarith

lemma z01_phaseDist_nonneg (r : ℝ) (ξ η : Fin 2 → ℚ) : 0 ≤ phaseDist r ξ η := by
  unfold phaseDist; have := Real.pi_pos; positivity

lemma z01_round_bound (t h : ℝ) (hh : 0 < h) (ht : |t| < 4 * h) :
    round (t / h) ∈ Finset.Icc (-4 : ℤ) 4 ∧ |t - h * (round (t / h) : ℝ)| ≤ h / 2 := by
  have h1 := abs_sub_round (t / h)
  have h2 : |t / h| < 4 := by
    rw [abs_div, abs_of_pos hh, div_lt_iff₀ hh]; linarith
  constructor
  · rw [Finset.mem_Icc]
    have h3 : |(round (t / h) : ℝ)| < 5 := by
      calc |(round (t / h) : ℝ)| = |t / h - (t / h - round (t / h))| := by ring_nf
        _ ≤ |t / h| + |t / h - round (t / h)| := abs_sub _ _
        _ < 5 := by linarith
    rw [abs_lt] at h3
    have a1 : (-5 : ℝ) < (round (t / h) : ℤ) := h3.1
    have a2 : ((round (t / h) : ℤ) : ℝ) < 5 := h3.2
    have b1 : (-5 : ℤ) < round (t / h) := by exact_mod_cast a1
    have b2 : round (t / h) < 5 := by exact_mod_cast a2
    exact ⟨by omega, by omega⟩
  · have : t - h * (round (t / h) : ℝ) = h * (t / h - round (t / h)) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hh]
    nlinarith

lemma z01_cover (r ρ : ℝ) (ζ : Fin 2 → ℚ) : ∃ S : Finset (Fin 2 → ℚ), S.card ≤ 2 ^ 7 ∧
    phaseBall r ζ (2 * ρ) ⊆ ⋃ ζ' ∈ S, phaseBall r ζ' ρ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · refine ⟨∅, by simp, ?_⟩
    intro η hη
    simp only [phaseBall, mem_ofPred_eq] at hη
    have := z01_phaseDist_nonneg r η ζ
    exfalso; linarith
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨{ζ}, by simp, ?_⟩
    intro η _
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, phaseBall, mem_ofPred_eq]
    simp [phaseDist, max_eq_right hr, hρ]
  set c := 4 * Real.pi * r with hc
  have hcpos : 0 < c := by have := Real.pi_pos; positivity
  set ρ' := ρ / c
  have hρ' : 0 < ρ' := div_pos hρ hcpos
  obtain ⟨h, hh1, hh2⟩ := exists_rat_btwn (show ρ' / 2 < ρ' by linarith)
  have hhpos : (0 : ℝ) < h := by linarith
  let F : ℤ × ℤ → (Fin 2 → ℚ) := fun p => ![ζ 0 + h * p.1, ζ 1 + h * p.2]
  refine ⟨(Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).image F, ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    simp
  intro η hη
  simp only [phaseBall, mem_ofPred_eq, phaseDist, max_eq_left hr.le] at hη
  have hn : ‖ratVec η - ratVec ζ‖ < 2 * ρ' := by
    rw [show 2 * ρ' = (2 * ρ) / c by simp only [ρ']; ring, lt_div_iff₀ hcpos, mul_comm]
    exact hη
  have ht : ∀ k : Fin 2, |((η k : ℝ) - ζ k)| < 4 * (h : ℝ) := by
    intro k
    have := z01_coord_le (ratVec η - ratVec ζ) k
    have e : (ratVec η - ratVec ζ) k = (η k : ℝ) - ζ k := by
      fin_cases k <;> simp [ratVec]
    rw [e] at this
    linarith
  obtain ⟨hi0, hd0⟩ := z01_round_bound _ _ hhpos (ht 0)
  obtain ⟨hi1, hd1⟩ := z01_round_bound _ _ hhpos (ht 1)
  set i0 := round (((η 0 : ℝ) - ζ 0) / h)
  set i1 := round (((η 1 : ℝ) - ζ 1) / h)
  simp only [mem_iUnion, Finset.mem_image, Finset.mem_product]
  refine ⟨F (i0, i1), ⟨(i0, i1), ⟨hi0, hi1⟩, rfl⟩, ?_⟩
  simp only [phaseBall, mem_ofPred_eq, phaseDist, max_eq_left hr.le]
  have hsq : ‖ratVec η - ratVec (F (i0, i1))‖ ^ 2 < ρ' ^ 2 := by
    rw [z01_norm_sq]
    have e0 : (ratVec η - ratVec (F (i0, i1))) 0 = (η 0 : ℝ) - ζ 0 - h * i0 := by
      simp [ratVec, F]; ring
    have e1 : (ratVec η - ratVec (F (i0, i1))) 1 = (η 1 : ℝ) - ζ 1 - h * i1 := by
      simp [ratVec, F]; ring
    rw [e0, e1]
    have q0 := sq_le_sq' (abs_le.mp hd0).1 (abs_le.mp hd0).2
    have q1 := sq_le_sq' (abs_le.mp hd1).1 (abs_le.mp hd1).2
    nlinarith
  have hlt : ‖ratVec η - ratVec (F (i0, i1))‖ < ρ' :=
    abs_lt_of_sq_lt_sq' hsq hρ'.le |>.2 |> fun h => by
      simpa [abs_of_nonneg (norm_nonneg _)] using h
  calc c * ‖ratVec η - ratVec (F (i0, i1))‖ < c * ρ' := mul_lt_mul_of_pos_left hlt hcpos
    _ = ρ := by simp only [ρ']; field_simp

lemma z01_osc (x : Plane) (r : ℝ) (ξ η : Fin 2 → ℚ) :
    phaseOscillation (ball x r) ξ η ≤ ENNReal.ofReal (phaseDist r ξ η) := by
  unfold phaseOscillation
  refine iSup₂_le fun z hz => ?_
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨h1, h2⟩ := hz
  rw [mem_ball] at h1 h2
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg h1
  have e : linearPhase ξ z.1 - linearPhase η z.1 - linearPhase ξ z.2 + linearPhase η z.2 =
      2 * Real.pi * inner ℝ (ratVec ξ - ratVec η) (z.1 - z.2) := by
    rw [inner_sub_right, mul_sub, ← z01_phase_sub, ← z01_phase_sub]; ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have hd : ‖z.1 - z.2‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    have := dist_triangle_right z.1 z.2 x
    linarith
  have hi := abs_real_inner_le_norm (ratVec ξ - ratVec η) (z.1 - z.2)
  unfold phaseDist
  rw [max_eq_left hr.le]
  have hp := Real.pi_pos
  calc 2 * Real.pi * |inner ℝ (ratVec ξ - ratVec η) (z.1 - z.2)|
      ≤ 2 * Real.pi * (‖ratVec ξ - ratVec η‖ * (2 * r)) := by
        gcongr
        exact hi.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    _ = 4 * Real.pi * r * ‖ratVec ξ - ratVec η‖ := by ring

lemma z01_dist_scale (r s c : ℝ) (ξ η : Fin 2 → ℚ) (h : max r 0 ≤ c * max s 0) :
    phaseDist r ξ η ≤ c * phaseDist s ξ η := by
  unfold phaseDist
  have hp := Real.pi_pos
  calc 4 * Real.pi * max r 0 * ‖ratVec ξ - ratVec η‖
      ≤ 4 * Real.pi * (c * max s 0) * ‖ratVec ξ - ratVec η‖ := by gcongr
    _ = _ := by ring

lemma z01_dist_scale' (r s c : ℝ) (ξ η : Fin 2 → ℚ) (h : c * max s 0 ≤ max r 0) :
    c * phaseDist s ξ η ≤ phaseDist r ξ η := by
  unfold phaseDist
  have hp := Real.pi_pos
  calc c * (4 * Real.pi * max s 0 * ‖ratVec ξ - ratVec η‖)
      = 4 * Real.pi * (c * max s 0) * ‖ratVec ξ - ratVec η‖ := by ring
    _ ≤ _ := by gcongr

/-- The cancellative estimate (with constant `2^7`). -/
lemma z01_cancel (x : Plane) (r : ℝ) (φ : Plane → ℂ) (hr : 0 < r) (hL : iLipENormPlane φ x r ≠ ∞)
    (hs : Function.support φ ⊆ ball x r) (ξ η : Fin 2 → ℚ) :
    ‖∫ z, Complex.exp (Complex.I * ((linearPhase ξ z : ℂ) - (linearPhase η z : ℂ))) * φ z‖ₑ ≤
      ((2 ^ 7 : ℕ) : ℝ≥0∞) * volume (ball x r) * iLipENormPlane φ x r *
        (1 + ENNReal.ofReal (phaseDist r ξ η)) ^ (-(((7 : ℕ) : ℝ))⁻¹) := by
  set B := ball x r with hB
  set m := (volume (ball (0 : Plane) 1)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hvol : ∀ (y : Plane) (ρ : ℝ), 0 ≤ ρ → volume (ball y ρ) = ENNReal.ofReal (ρ ^ 2 * m) := by
    intro y ρ hρ
    rw [Measure.addHaar_ball _ _ hρ, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (sq_nonneg _),
      hm, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  set S := ⨆ z ∈ B, ‖φ z‖ₑ with hSdef
  set Lp := ⨆ (z ∈ B) (w ∈ B) (_ : z ≠ w), ‖φ z - φ w‖ₑ / edist z w with hLpdef
  have hLeq : iLipENormPlane φ x r = S + ENNReal.ofReal r * Lp := rfl
  rw [hLeq] at hL ⊢
  have hSfin : S ≠ ∞ := fun h => hL (by rw [h, top_add])
  have hLpfin : Lp ≠ ∞ := by
    intro h; apply hL; rw [h, ENNReal.mul_top (by simpa using hr), add_top]
  set s := S.toReal
  set l := Lp.toReal
  have hS_eq : S = ENNReal.ofReal s := (ENNReal.ofReal_toReal hSfin).symm
  have hLp_eq : Lp = ENNReal.ofReal l := (ENNReal.ofReal_toReal hLpfin).symm
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have hφ0 : ∀ z, z ∉ B → φ z = 0 := fun z hz => by
    by_contra h; exact hz (hs (Function.mem_support.mpr h))
  have hbd : ∀ z, ‖φ z‖ ≤ s := by
    intro z
    by_cases hz : z ∈ B
    · have : ‖φ z‖ₑ ≤ S := le_iSup₂ (f := fun z (_ : z ∈ B) => ‖φ z‖ₑ) z hz
      rw [hS_eq, ← ofReal_norm] at this
      exact (ENNReal.ofReal_le_ofReal_iff hs0).mp this
    · rw [hφ0 z hz, norm_zero]; exact hs0
  have hlip : ∀ z w, z ∈ B → w ∈ B → ‖φ z - φ w‖ ≤ l * ‖z - w‖ := by
    intro z w hz hw
    by_cases hzw : z = w
    · subst hzw; simp
    have h1 : ‖φ z - φ w‖ₑ / edist z w ≤ Lp := by
      refine le_trans ?_ (le_iSup₂ (f := fun z (_ : z ∈ B) =>
        ⨆ (w ∈ B) (_ : z ≠ w), ‖φ z - φ w‖ₑ / edist z w) z hz)
      refine le_trans ?_ (le_iSup₂ (f := fun w (_ : w ∈ B) =>
        ⨆ (_ : z ≠ w), ‖φ z - φ w‖ₑ / edist z w) w hw)
      exact le_iSup (f := fun (_ : z ≠ w) => ‖φ z - φ w‖ₑ / edist z w) hzw
    rw [ENNReal.div_le_iff (edist_pos.mpr hzw).ne' (edist_ne_top z w), hLp_eq, edist_dist,
      dist_eq_norm, ← ENNReal.ofReal_mul hl0, ← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  set E : Plane → ℂ := fun z =>
    Complex.exp (Complex.I * ((linearPhase ξ z : ℂ) - (linearPhase η z : ℂ))) with hEdef
  have hEnorm : ∀ z, ‖E z‖ = 1 := by
    intro z
    have : Complex.I * ((linearPhase ξ z : ℂ) - (linearPhase η z : ℂ)) =
        ((linearPhase ξ z - linearPhase η z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [E, this, Complex.norm_exp_ofReal_mul_I]
  have hE0 : ∀ z, E z ≠ 0 := fun z h0 => by
    have := hEnorm z; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hEcont : Continuous E := by simp only [E, linearPhase]; fun_prop
  change ‖∫ z, E z * φ z‖ₑ ≤ _
  set N := ‖∫ z, E z * φ z‖ with hNdef
  rw [← ofReal_norm]
  set v := ratVec ξ - ratVec η with hv
  set D := phaseDist r ξ η with hDdef
  have hD : D = 4 * Real.pi * r * ‖v‖ := by simp only [D, phaseDist, max_eq_left hr.le, v]
  have hD0 : 0 ≤ D := z01_phaseDist_nonneg _ _ _
  set Q := r ^ 2 * m * (s + r * l) with hQ
  have hN0 : 0 ≤ N := norm_nonneg _
  suffices hN : N * (1 + D) ≤ Q * 128 by
    have hD1 : 0 < 1 + D := by linarith
    have hpow : ENNReal.ofReal (1 / (1 + D)) ≤
        (1 + ENNReal.ofReal D) ^ (-(((7:ℕ):ℝ))⁻¹) := by
      have h1 : (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal D := le_self_add
      calc ENNReal.ofReal (1 / (1 + D)) = (1 + ENNReal.ofReal D) ^ (-1 : ℝ) := by
            rw [ENNReal.rpow_neg_one, one_div, ENNReal.ofReal_inv_of_pos hD1,
              ENNReal.ofReal_add zero_le_one hD0, ENNReal.ofReal_one]
        _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hN' : N ≤ 128 * (r ^ 2 * m) * (s + r * l) * (1 / (1 + D)) := by
      rw [mul_one_div, le_div_iff₀ hD1]; linarith
    calc ENNReal.ofReal N ≤ ENNReal.ofReal (128 * (r ^ 2 * m) * (s + r * l) * (1 / (1 + D))) :=
          ENNReal.ofReal_le_ofReal hN'
      _ = ((2 ^ 7 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 * m) *
            (ENNReal.ofReal s + ENNReal.ofReal r * ENNReal.ofReal l) * ENNReal.ofReal (1 / (1 + D)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hs0 (by positivity),
            ENNReal.ofReal_mul hr.le]
          norm_num
      _ ≤ _ := by rw [hvol x r hr.le, ← hS_eq, ← hLp_eq]; gcongr
  have htriv : N ≤ s * (r ^ 2 * m) := by
    have h1 : ENNReal.ofReal N ≤ ENNReal.ofReal (s * (r ^ 2 * m)) := by
      rw [hNdef, ofReal_norm]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      calc ∫⁻ z, ‖E z * φ z‖ₑ ≤ ∫⁻ z, B.indicator (fun _ => ENNReal.ofReal s) z := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ B
            · rw [indicator_of_mem hz, enorm_mul, ← ofReal_norm (E z), hEnorm,
                ENNReal.ofReal_one, one_mul, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hbd z)
            · simp [hφ0 z hz]
        _ = ENNReal.ofReal s * volume B := lintegral_indicator_const measurableSet_ball _
        _ = _ := by rw [hvol x r hr.le, ← ENNReal.ofReal_mul hs0]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hcanc : ∀ (_ : 0 < ‖v‖), 1 ≤ 2 * r * ‖v‖ →
      2 * N ≤ l * (1 / (2 * ‖v‖)) * (r ^ 2 * m) + 4 * s * (r * (1 / (2 * ‖v‖)) * m) := by
    intro hvpos hrv
    set t := 1 / (2 * ‖v‖) with ht
    have ht0 : 0 < t := by positivity
    have htr : t ≤ r := by rw [ht, div_le_iff₀ (by positivity)]; linarith
    set h : Plane := (1 / (2 * ‖v‖ ^ 2)) • v with hh
    have hhn : ‖h‖ = t := by
      rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ht]
      field_simp
    have hshift : ∀ z, E (z + h) = - E z := by
      intro z
      have e0 : linearPhase ξ (z + h) - linearPhase η (z + h) =
          (linearPhase ξ z - linearPhase η z) + Real.pi := by
        rw [z01_phase_sub, z01_phase_sub, ← hv, inner_add_right, hh, inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp
      have e1 : ((linearPhase ξ (z + h) : ℂ) - (linearPhase η (z + h) : ℂ)) =
          ((linearPhase ξ z : ℂ) - (linearPhase η z : ℂ)) + (Real.pi : ℂ) := by
        have := congrArg (fun u : ℝ => (u : ℂ)) e0
        push_cast at this
        exact this
      simp only [E]
      rw [e1, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      ring
    by_cases hmeas : AEStronglyMeasurable φ volume
    swap
    · have hnm : ¬ AEStronglyMeasurable (fun z => E z * φ z) volume := by
        intro hF; apply hmeas
        have := ((hEcont.inv₀ hE0).aestronglyMeasurable).mul hF
        refine this.congr (Eventually.of_forall fun z => ?_)
        simp only [Pi.mul_apply]
        exact inv_mul_cancel_left₀ (hE0 z) (φ z)
      have : N = 0 := by simp only [N, integral_non_aestronglyMeasurable hnm, norm_zero]
      rw [this, mul_zero]; positivity
    have hφint : Integrable φ volume := by
      have hg : Integrable (B.indicator (fun _ => s)) volume :=
        (integrable_indicator_iff measurableSet_ball).mpr
          (integrableOn_const measure_ball_lt_top.ne (by simp))
      refine hg.mono' hmeas (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]; exact hbd z
      · rw [indicator_of_notMem hz, hφ0 z hz, norm_zero]
    have hF1 : Integrable (fun z => E z * φ z) volume :=
      hφint.bdd_mul hEcont.aestronglyMeasurable (Eventually.of_forall fun z => (hEnorm z).le)
    have hF2 : Integrable (fun z => E z * φ (z + h)) volume :=
      (hφint.comp_add_right h).bdd_mul hEcont.aestronglyMeasurable
        (Eventually.of_forall fun z => (hEnorm z).le)
    have hI : ∫ z, E z * φ z = - ∫ z, E z * φ (z + h) := by
      rw [← integral_add_right_eq_self (fun z => E z * φ z) h, ← integral_neg]
      congr 1; funext z; rw [hshift]; ring
    have h2 : 2 * N = ‖∫ z, E z * (φ z - φ (z + h))‖ := by
      have : ∫ z, E z * (φ z - φ (z + h)) = 2 * ∫ z, E z * φ z := by
        simp_rw [mul_sub]
        rw [integral_sub hF1 hF2, hI]; ring
      rw [this, norm_mul]; simp [N]
    set A := B \ ball x (r - t) with hAdef
    have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hpt : ∀ z, ‖E z * (φ z - φ (z + h))‖ₑ ≤
        B.indicator (fun _ => ENNReal.ofReal (l * t)) z + A.indicator (fun _ => ENNReal.ofReal s) z +
          A.indicator (fun _ => ENNReal.ofReal s) (z + h) := by
      intro z
      rw [enorm_mul, ← ofReal_norm (E z), hEnorm, ENNReal.ofReal_one, one_mul]
      have hdz : dist (z + h) z = t := by rw [dist_eq_norm]; simp [hhn]
      by_cases hz : z ∈ B <;> by_cases hzh : z + h ∈ B
      · refine le_trans ?_ (le_add_right (le_add_right le_rfl))
        rw [indicator_of_mem hz, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have := hlip z (z + h) hz hzh
        rw [show z - (z + h) = -h by abel, norm_neg, hhn] at this
        exact this
      · have hzA : z ∈ A := ⟨hz, fun hzi => hzh (by
          rw [mem_ball] at hzi ⊢; have := dist_triangle (z + h) z x; linarith)⟩
        refine le_trans ?_ (le_add_right (le_add_left le_rfl))
        rw [indicator_of_mem hzA, hφ0 _ hzh, sub_zero, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbd z)
      · have hzA : z + h ∈ A := ⟨hzh, fun hzi => hz (by
          rw [mem_ball] at hzi ⊢; have := dist_triangle z (z + h) x; rw [dist_comm] at hdz; linarith)⟩
        refine le_trans ?_ (le_add_left le_rfl)
        rw [indicator_of_mem hzA, hφ0 _ hz, zero_sub, enorm_neg, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbd _)
      · simp [hφ0 _ hz, hφ0 _ hzh]
    have hvA : volume A ≤ ENNReal.ofReal (2 * r * t * m) := by
      rw [hAdef, measure_sdiff_le_iff_le_add measurableSet_ball.nullMeasurableSet
        (ball_subset_ball (by linarith)) measure_ball_lt_top.ne, hvol x r hr.le,
        hvol x (r - t) (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have : 0 ≤ t ^ 2 * m := by positivity
      nlinarith
    have hlint : ∫⁻ z, ‖E z * (φ z - φ (z + h))‖ₑ ≤ ENNReal.ofReal (l * t) * volume B +
        ENNReal.ofReal s * volume A + ENNReal.ofReal s * volume A := by
      refine (lintegral_mono hpt).trans (le_of_eq ?_)
      have htr := lintegral_add_right_eq_self (μ := volume)
        (A.indicator fun _ => ENNReal.ofReal s) h
      rw [lintegral_add_right (g := fun a => A.indicator (fun _ => ENNReal.ofReal s) (a + h)) _
        ((measurable_const.indicator hA).comp (measurable_add_const h)),
        lintegral_add_left (measurable_const.indicator measurableSet_ball)]
      rw [htr, lintegral_indicator_const measurableSet_ball, lintegral_indicator_const hA]
    have hfin : ENNReal.ofReal (2 * N) ≤ ENNReal.ofReal (l * t * (r ^ 2 * m) +
        4 * s * (r * t * m)) := by
      rw [h2, ofReal_norm]
      refine (enorm_integral_le_lintegral_enorm _).trans (hlint.trans ?_)
      rw [hvol x r hr.le]
      calc ENNReal.ofReal (l * t) * ENNReal.ofReal (r ^ 2 * m) + ENNReal.ofReal s * volume A +
            ENNReal.ofReal s * volume A
          ≤ ENNReal.ofReal (l * t) * ENNReal.ofReal (r ^ 2 * m) +
            ENNReal.ofReal s * ENNReal.ofReal (2 * r * t * m) +
            ENNReal.ofReal s * ENNReal.ofReal (2 * r * t * m) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs0,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  by_cases hcase : 0 < ‖v‖ ∧ 1 ≤ 2 * r * ‖v‖
  · obtain ⟨hvpos, hrv⟩ := hcase
    have h2 := hcanc hvpos hrv
    have h3 : 2 * N * ‖v‖ ≤ l * r ^ 2 * m / 2 + 2 * s * r * m := by
      have := mul_le_mul_of_nonneg_right h2 hvpos.le
      have e : (l * (1 / (2 * ‖v‖)) * (r ^ 2 * m) + 4 * s * (r * (1 / (2 * ‖v‖)) * m)) * ‖v‖ =
          l * r ^ 2 * m / 2 + 2 * s * r * m := by field_simp; ring
      rw [e] at this; exact this
    have h4 : N * (r * ‖v‖) ≤ Q := by
      have h5 : N * ‖v‖ ≤ l * r ^ 2 * m / 4 + s * r * m := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hr.le
      have h7 : 0 ≤ l * r ^ 3 * m := by positivity
      have e : N * (r * ‖v‖) = r * (N * ‖v‖) := by ring
      rw [e, hQ]
      nlinarith
    have h8 : 1 + D ≤ 128 * (r * ‖v‖) := by rw [hD]; nlinarith
    calc N * (1 + D) ≤ N * (128 * (r * ‖v‖)) := mul_le_mul_of_nonneg_left h8 hN0
      _ = 128 * (N * (r * ‖v‖)) := by ring
      _ ≤ 128 * Q := by linarith
      _ = Q * 128 := by ring
  · have hD8 : D ≤ 8 := by
      rw [hD]
      rcases (norm_nonneg v).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have : 2 * r * ‖v‖ < 1 := by
          by_contra hc; exact hcase ⟨h0, by linarith⟩
        nlinarith
    have hQ' : s * (r ^ 2 * m) ≤ Q := by
      rw [hQ]; have : 0 ≤ r ^ 2 * m * (r * l) := by positivity
      nlinarith
    calc N * (1 + D) ≤ N * 128 := mul_le_mul_of_nonneg_left (by linarith) hN0
      _ ≤ Q * 128 := by nlinarith

/-- For some fixed `a ≥ 4`, Euclidean `ℝ²` with Lebesgue measure and the rational
    linear phases satisfy every field of upstream `DoublingMeasure ℝ² (2^a)`,
    `CompatibleFunctions ℝ ℝ² (2^a)` and `IsCancellative ℝ² (1/a)`.
    The three blocks are, in order: the doubling-measure fields; the compatible-function
    fields (continuity and injectivity of `coeΘ`, pseudometric axioms of `dist_{x,r}`,
    `eq_zero`, `localOscillation_le_cdist`, `cdist_mono`, `cdist_le`, `le_cdist`,
    `allBallsCoverBalls`); and `enorm_integral_exp_le'`.  All rational phases are
    quantified at once, so the constants are independent of any finite subset. -/
theorem euclidean_linear_phase_metric_instances :
    ∃ a : ℕ, 4 ≤ a ∧
      -- `DoublingMeasure Plane (defaultA a)`
      (CompleteSpace Plane ∧ LocallyCompactSpace Plane ∧ BorelSpace Plane ∧
        IsLocallyFiniteMeasure (volume : Measure Plane) ∧ (volume : Measure Plane) ≠ 0 ∧
        ∀ (x : Plane) (r : ℝ),
          volume (ball x (2 * r)) ≤ ((2 ^ a : ℕ) : ℝ≥0∞) * volume (ball x r)) ∧
      -- `CompatibleFunctions ℝ Plane (defaultA a)` with `Θ = Fin 2 → ℚ`
      ((∀ ξ, Continuous (linearPhase ξ)) ∧
        (∀ ξ η, (∀ x, linearPhase ξ x = linearPhase η x) → ξ = η) ∧
        (∀ r : ℝ, (∀ ξ, phaseDist r ξ ξ = 0) ∧ (∀ ξ η, phaseDist r ξ η = phaseDist r η ξ) ∧
          ∀ ξ η ζ, phaseDist r ξ ζ ≤ phaseDist r ξ η + phaseDist r η ζ) ∧
        (∃ o : Plane, ∀ ξ, linearPhase ξ o = 0) ∧
        (∀ (x : Plane) (r : ℝ) (ξ η : Fin 2 → ℚ),
          phaseOscillation (ball x r) ξ η ≤ ENNReal.ofReal (phaseDist r ξ η)) ∧
        (∀ (x₁ x₂ : Plane) (r₁ r₂ : ℝ) (ξ η : Fin 2 → ℚ),
          ball x₁ r₁ ⊆ ball x₂ r₂ → phaseDist r₁ ξ η ≤ phaseDist r₂ ξ η) ∧
        (∀ (x₁ x₂ : Plane) (r : ℝ) (ξ η : Fin 2 → ℚ),
          dist x₁ x₂ < 2 * r → phaseDist (2 * r) ξ η ≤ ((2 ^ a : ℕ) : ℝ) * phaseDist r ξ η) ∧
        (∀ (x₁ x₂ : Plane) (r : ℝ) (ξ η : Fin 2 → ℚ),
          ball x₁ r ⊆ ball x₂ (((2 ^ a : ℕ) : ℝ) * r) →
            2 * phaseDist r ξ η ≤ phaseDist (((2 ^ a : ℕ) : ℝ) * r) ξ η) ∧
        (∀ (r ρ : ℝ) (ζ : Fin 2 → ℚ), ∃ S : Finset (Fin 2 → ℚ), S.card ≤ 2 ^ a ∧
          phaseBall r ζ (2 * ρ) ⊆ ⋃ ζ' ∈ S, phaseBall r ζ' ρ)) ∧
      -- `IsCancellative Plane (defaultτ a)`
      (∀ (x : Plane) (r : ℝ) (φ : Plane → ℂ), 0 < r → iLipENormPlane φ x r ≠ ∞ →
        Function.support φ ⊆ ball x r → ∀ ξ η : Fin 2 → ℚ,
          ‖∫ z, Complex.exp (Complex.I * ((linearPhase ξ z : ℂ) - (linearPhase η z : ℂ))) * φ z‖ₑ ≤
            ((2 ^ a : ℕ) : ℝ≥0∞) * volume (ball x r) * iLipENormPlane φ x r *
              (1 + ENNReal.ofReal (phaseDist r ξ η)) ^ (-((a : ℝ)⁻¹))) := by
  refine ⟨7, by norm_num, ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ⟨0, ?_⟩, z01_osc, ?_, ?_, ?_, z01_cover⟩, z01_cancel⟩
  · intro h
    exact (measure_ball_pos volume (0 : Plane) one_pos).ne' (by rw [h]; rfl)
  · intro x r
    rcases le_or_gt r 0 with hr | hr
    · rw [ball_eq_empty.mpr (by linarith)]; simp
    rw [Measure.addHaar_ball _ _ (by linarith), Measure.addHaar_ball _ _ hr.le,
      finrank_euclideanSpace_fin]
    calc ENNReal.ofReal ((2 * r) ^ 2) * volume (ball (0 : Plane) 1)
        ≤ ENNReal.ofReal (128 * r ^ 2) * volume (ball (0 : Plane) 1) := by gcongr; nlinarith
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
        norm_num
  · intro ξ; unfold linearPhase; fun_prop
  · intro ξ η h
    have h0 := h (point 1 0)
    have h1 := h (point 0 1)
    simp [linearPhase, Real.pi_ne_zero] at h0 h1
    funext k; fin_cases k
    · exact h0
    · exact h1
  · intro r
    refine ⟨fun ξ => by simp [phaseDist], fun ξ η => by simp only [phaseDist]; rw [norm_sub_rev],
      fun ξ η ζ => ?_⟩
    unfold phaseDist
    have hp := Real.pi_pos
    have := norm_sub_le_norm_sub_add_norm_sub (ratVec ξ) (ratVec η) (ratVec ζ)
    have h0 : 0 ≤ 4 * Real.pi * max r 0 := by positivity
    nlinarith
  · intro ξ; simp [linearPhase]
  · intro x₁ x₂ r₁ r₂ ξ η h
    rcases le_or_gt r₁ 0 with h1 | h1
    · unfold phaseDist; rw [max_eq_right h1]; simp only [mul_zero, zero_mul]
      exact z01_phaseDist_nonneg r₂ ξ η
    · have := z01_ball_radius h h1
      simpa using z01_dist_scale r₁ r₂ 1 ξ η (by simp; exact Or.inl ⟨this, by linarith⟩)
  · intro x₁ x₂ r ξ η _
    apply z01_dist_scale
    push_cast
    rcases le_or_gt r 0 with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]; simp
    · rw [max_eq_left (by linarith), max_eq_left h.le]; linarith
  · intro x₁ x₂ r ξ η _
    apply z01_dist_scale'
    push_cast
    rcases le_or_gt r 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h.le]; exact le_max_of_le_left (by linarith)

/-! ## Uniform radial truncations -/

/-- The truncated convolution `T_{>r} f(x) = ∫_{|x-y| ≥ r} k(x-y) f(y) dy`
    (upstream `czOperator` for `K x y = k (x-y)`). -/
def truncatedConvolution (k : Plane → ℂ) (r : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ y in (ball x r)ᶜ, k (x - y) * f y

/-- Upstream `BoundedFiniteSupport f volume`, transcribed. -/
def BoundedFiniteSupport (f : Plane → ℂ) : Prop :=
  MemLp f ∞ volume ∧ volume (Function.support f) < ∞

/-- The diagonal kernel with its value at the origin reset to zero. -/
def diagonalKernel0 (ψ : SchwartzMap ℝ ℂ) (y : Plane) : ℂ :=
  if y = 0 then 0 else diagonalKernel ψ y

/-- The bilinear map used for scalar convolutions. -/
abbrev z02L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

lemma z02_conv_apply (D f : Plane → ℂ) (x : Plane) :
    MeasureTheory.convolution D f z02L volume x = ∫ t, D t * f (x - t) := by
  simp [convolution_def]

lemma z02_cs (D f : Plane → ℂ) (hD : AEStronglyMeasurable D volume)
    (hf : AEStronglyMeasurable f volume) (x : Plane) :
    (∫⁻ t, ‖D t‖ₑ * ‖f (x - t)‖ₑ) ^ (2:ℝ) ≤
      (∫⁻ t, ‖D t‖ₑ) * ∫⁻ t, ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ) := by
  have hfx : AEStronglyMeasurable (fun t => f (x - t)) volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have ha : AEMeasurable (fun t => ‖D t‖ₑ ^ (1/2:ℝ)) volume := hD.enorm.pow_const _
  have hb : AEMeasurable (fun t => ‖D t‖ₑ ^ (1/2:ℝ) * ‖f (x - t)‖ₑ) volume :=
    ha.mul hfx.enorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two ha hb
  have e1 : ∀ t, ((fun t => ‖D t‖ₑ ^ (1/2:ℝ)) * fun t => ‖D t‖ₑ ^ (1/2:ℝ) * ‖f (x - t)‖ₑ) t
      = ‖D t‖ₑ * ‖f (x - t)‖ₑ := by
    intro t
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ t, (‖D t‖ₑ ^ (1/2:ℝ)) ^ (2:ℝ) = ‖D t‖ₑ := by
    intro t; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ t, (‖D t‖ₑ ^ (1/2:ℝ) * ‖f (x - t)‖ₑ) ^ (2:ℝ) = ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ) := by
    intro t; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]
  simp only [e1, e2, e3] at h
  calc (∫⁻ t, ‖D t‖ₑ * ‖f (x - t)‖ₑ) ^ (2:ℝ)
      ≤ ((∫⁻ t, ‖D t‖ₑ) ^ (1/2:ℝ) * (∫⁻ t, ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ)) ^ (1/2:ℝ)) ^ (2:ℝ) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

lemma z02_young (D f : Plane → ℂ) (hD : AEStronglyMeasurable D volume)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (MeasureTheory.convolution D f z02L volume) 2 volume ≤ eLpNorm D 1 volume * eLpNorm f 2 volume := by
  have hconv : AEStronglyMeasurable (MeasureTheory.convolution D f z02L volume) volume :=
    hD.convolution z02L hf
  rw [eLpNorm_one_eq_lintegral_enorm hD]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hconv,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  set A := ∫⁻ t, ‖D t‖ₑ
  set F2 := ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ)
  have hpt : ∀ x, ‖MeasureTheory.convolution D f z02L volume x‖ₑ ^ (2:ℝ) ≤
      A * ∫⁻ t, ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ) := by
    intro x
    refine le_trans ?_ (z02_cs D f hD hf x)
    gcongr
    rw [z02_conv_apply]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    simp [enorm_mul]
  have hjoint : AEMeasurable (Function.uncurry fun x t => ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : Plane × Plane => D p.2) (volume.prod volume) :=
      hD.comp_snd
    have h2 : AEStronglyMeasurable (fun p : Plane × Plane => f (p.1 - p.2)) (volume.prod volume) :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.enorm.mul (h2.enorm.pow_const _)
  have hint : ∫⁻ x, ‖MeasureTheory.convolution D f z02L volume x‖ₑ ^ (2:ℝ) ≤ A * A * F2 := by
    calc ∫⁻ x, ‖MeasureTheory.convolution D f z02L volume x‖ₑ ^ (2:ℝ)
        ≤ ∫⁻ x, A * ∫⁻ t, ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ) := lintegral_mono hpt
      _ = A * ∫⁻ x, ∫⁻ t, ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ) := by
          exact lintegral_const_mul'' A (hjoint.lintegral_prod_right' :)
      _ = A * ∫⁻ t, ∫⁻ x, ‖D t‖ₑ * ‖f (x - t)‖ₑ ^ (2:ℝ) := by
          rw [lintegral_lintegral_swap hjoint]
      _ = A * ∫⁻ t, ‖D t‖ₑ * F2 := by
          congr 1; refine lintegral_congr fun t => ?_
          rw [lintegral_const_mul' _ _ enorm_ne_top]
          congr 1
          exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ (2:ℝ)) t
      _ = A * A * F2 := by rw [lintegral_mul_const'' _ hD.enorm, mul_assoc]
  calc (∫⁻ x, ‖MeasureTheory.convolution D f z02L volume x‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))
      ≤ (A * A * F2) ^ (1 / (2:ℝ)) := by gcongr
    _ = A * F2 ^ (1 / (2:ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma z02_finrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

/-- Tail integral: `∫_{|y| > r} r |y|^{-3} dy = 2 |B(0,1)|`. -/
lemma z02_tail_integral (r : ℝ) (hr : 0 < r) :
    ∫⁻ y : Plane, ENNReal.ofReal ((Ioi r).indicator (fun t => r * t ^ (-3:ℝ)) ‖y‖) =
      ENNReal.ofReal (2 * volume.real (ball (0:Plane) 1)) := by
  set h : ℝ → ℝ := (Ioi r).indicator (fun t => r * t ^ (-3:ℝ)) with hh
  have hpow : ∀ t ∈ Ioi r, t ^ (Module.finrank ℝ Plane - 1) • h t = r * t ^ (-2:ℝ) := by
    intro t ht
    have ht0 : 0 < t := hr.trans ht
    rw [z02_finrank, hh, indicator_of_mem ht, smul_eq_mul]
    norm_num
    field_simp
  have hpow0 : ∀ t ∈ Ioi (0:ℝ), t ^ (Module.finrank ℝ Plane - 1) • h t =
      (Ioi r).indicator (fun t => r * t ^ (-2:ℝ)) t := by
    intro t ht
    by_cases htr : t ∈ Ioi r
    · rw [hpow t htr, indicator_of_mem htr]
    · rw [hh, indicator_of_notMem htr, indicator_of_notMem htr, smul_zero]
  have hIr : IntegrableOn (fun t : ℝ => r * t ^ (-2:ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul r
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (Module.finrank ℝ Plane - 1) • h t) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun t ht => (hpow0 t ht).symm) measurableSet_Ioi
    exact (hIr.integrable_indicator measurableSet_Ioi).integrableOn
  have hint : Integrable (fun y : Plane => h ‖y‖) volume :=
    (integrable_fun_norm_addHaar volume).mpr hint1
  have hnn : ∀ t, 0 ≤ h t := by
    intro t; rw [hh]; by_cases ht : t ∈ Ioi r
    · rw [indicator_of_mem ht]; exact mul_nonneg hr.le (Real.rpow_nonneg (hr.le.trans ht.le) _)
    · rw [indicator_of_notMem ht]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => hnn _)]
  congr 1
  rw [integral_fun_norm_addHaar volume h, setIntegral_congr_fun measurableSet_Ioi hpow0,
    setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_of_le_right hr.le,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr, z02_finrank]
  norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ hr.ne', mul_one]

/-! ### The bump at scale `r` -/

/-- The volume of the unit ball. -/
def z02V : ℝ := volume.real (ball (0:Plane) 1)

lemma z02_V_pos : 0 < z02V := by
  unfold z02V
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma z02_vol_ball (x : Plane) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (ball x ρ) = ENNReal.ofReal (ρ ^ 2 * z02V) := by
  rw [Measure.addHaar_ball volume x hρ, z02_finrank, ENNReal.ofReal_mul (by positivity), z02V,
    ofReal_measureReal measure_ball_lt_top.ne]

def z02bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0:Plane) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩

def z02phi (r : ℝ) (hr : 0 < r) : Plane → ℝ := (z02bump r hr).normed volume

def z02phic (r : ℝ) (hr : 0 < r) : Plane → ℂ := fun x => ((z02phi r hr x : ℝ) : ℂ)

lemma z02_phi_nonneg (r : ℝ) (hr : 0 < r) (x : Plane) : 0 ≤ z02phi r hr x :=
  ContDiffBump.nonneg_normed _ _

lemma z02_phi_int (r : ℝ) (hr : 0 < r) : ∫ x, z02phi r hr x = 1 :=
  ContDiffBump.integral_normed _

lemma z02_phi_zero (r : ℝ) (hr : 0 < r) (x : Plane) (hx : r ≤ ‖x‖) : z02phi r hr x = 0 := by
  have : x ∉ Function.support (z02phi r hr) := by
    unfold z02phi; rw [ContDiffBump.support_normed_eq]
    simp only [mem_ball, dist_zero_right, not_lt]; exact hx
  exact Function.notMem_support.mp this

lemma z02_phi_le (r : ℝ) (hr : 0 < r) (x : Plane) : z02phi r hr x ≤ 4 / (r ^ 2 * z02V) := by
  have h := (z02bump r hr).normed_le_div_measure_closedBall_rOut volume 2
    (by show r ≤ 2 * (r/2); linarith) x
  change _ ≤ _ / volume.real (closedBall 0 r) at h
  rw [Measure.addHaar_real_closedBall volume _ hr.le, z02_finrank] at h
  unfold z02phi z02V; convert h using 1; norm_num

lemma z02_phi_contDiff (r : ℝ) (hr : 0 < r) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (z02phic r hr) :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff_normed _)

lemma z02_phi_cs (r : ℝ) (hr : 0 < r) : HasCompactSupport (z02phic r hr) :=
  (ContDiffBump.hasCompactSupport_normed _).comp_left Complex.ofReal_zero

lemma z02_phi_cont (r : ℝ) (hr : 0 < r) : Continuous (z02phic r hr) :=
  (z02_phi_contDiff r hr).continuous

lemma z02_phic_norm (r : ℝ) (hr : 0 < r) (x : Plane) : ‖z02phic r hr x‖ = z02phi r hr x := by
  simp [z02phic, abs_of_nonneg (z02_phi_nonneg r hr x)]

lemma z02_phic_enorm (r : ℝ) (hr : 0 < r) (x : Plane) :
    ‖z02phic r hr x‖ₑ = ENNReal.ofReal (z02phi r hr x) := by
  rw [← ofReal_norm, z02_phic_norm]

lemma z02_phi_integrable (r : ℝ) (hr : 0 < r) : Integrable (z02phi r hr) :=
  (ContDiffBump.contDiff_normed (n := 0) _).continuous.integrable_of_hasCompactSupport
    (ContDiffBump.hasCompactSupport_normed _)

lemma z02_phic_L1 (r : ℝ) (hr : 0 < r) : eLpNorm (z02phic r hr) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_enorm (z02_phi_cont r hr).aestronglyMeasurable]
  simp_rw [z02_phic_enorm]
  rw [← ofReal_integral_eq_lintegral_ofReal (z02_phi_integrable r hr)
    (Eventually.of_forall (z02_phi_nonneg r hr)), z02_phi_int, ENNReal.ofReal_one]

lemma z02_phic_L2 (r : ℝ) (hr : 0 < r) :
    eLpNorm (z02phic r hr) 2 volume ≤ ENNReal.ofReal (4 / (r ^ 2 * z02V)) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (z02_phi_cont r hr).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  gcongr
  calc ∫⁻ x, ‖z02phic r hr x‖ₑ ^ (2:ℝ)
      ≤ ∫⁻ x, ENNReal.ofReal (4 / (r ^ 2 * z02V)) * ENNReal.ofReal (z02phi r hr x) := by
        refine lintegral_mono fun x => ?_
        rw [z02_phic_enorm, ENNReal.rpow_two, sq]
        gcongr
        exact z02_phi_le r hr x
    _ = ENNReal.ofReal (4 / (r ^ 2 * z02V)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (z02_phi_integrable r hr)
          (Eventually.of_forall (z02_phi_nonneg r hr)), z02_phi_int, ENNReal.ofReal_one, mul_one]

/-! ### The smoothed kernel `K = k ⋆ φ_r` -/

lemma z02_locint (k : Plane → ℂ) (hloc : ∀ R > 0, IntegrableOn k (ball 0 R)) :
    LocallyIntegrable k volume := by
  intro x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds ?_, hloc _ (by positivity)⟩
  simp

def z02K (k : Plane → ℂ) (r : ℝ) (hr : 0 < r) : Plane → ℂ :=
  MeasureTheory.convolution k (z02phic r hr) z02L volume

def z02S (r : ℝ) (hr : 0 < r) : SchwartzMap Plane ℂ :=
  (z02_phi_cs r hr).toSchwartzMap (z02_phi_contDiff r hr)

lemma z02_S_coe (r : ℝ) (hr : 0 < r) : ⇑(z02S r hr) = z02phic r hr := rfl

lemma z02_K_aesm (k : Plane → ℂ) (hkm : Measurable k) (r : ℝ) (hr : 0 < r) :
    AEStronglyMeasurable (z02K k r hr) volume :=
  hkm.aestronglyMeasurable.convolution z02L (z02_phi_cont r hr).aestronglyMeasurable

lemma z02_K_L2 (C : ℝ) (k : Plane → ℂ)
    (hL2 : ∀ f : SchwartzMap Plane ℂ,
      eLpNorm (fun x ↦ ∫ y, k y * f (x - y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (r : ℝ) (hr : 0 < r) :
    eLpNorm (z02K k r hr) 2 volume ≤ ENNReal.ofReal C * eLpNorm (z02phic r hr) 2 volume := by
  have h := hL2 (z02S r hr)
  rw [z02_S_coe] at h
  convert h using 3
  rw [z02K, z02_conv_apply]

lemma z02_zpow_anti (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    b ^ (-(n:ℤ)) ≤ a ^ (-(n:ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ ha.le hab n)

lemma z02_mvt (C : ℝ) (k : Plane → ℂ)
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (y z : Plane) (hz : ‖z‖ < ‖y‖ / 2) :
    ‖k y - k (y - z)‖ ≤ 8 * C * ‖y‖ ^ (-3:ℤ) * ‖z‖ := by
  have hy : 0 < ‖y‖ := by linarith [norm_nonneg z]
  have hmem : ∀ w ∈ ball y (‖y‖ / 2), ‖y‖ / 2 ≤ ‖w‖ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le y w
    rw [norm_sub_rev] at hw
    linarith
  have hC : 0 ≤ C := by
    have h := (hder y (norm_pos_iff.mp hy)).2.1
    have : 0 < ‖y‖ ^ (-2:ℤ) := zpow_pos hy _
    by_contra hc; push Not at hc
    nlinarith [norm_nonneg (k y)]
  have hdiff : ∀ w ∈ ball y (‖y‖ / 2), DifferentiableAt ℝ k w := fun w hw =>
    (hder w (norm_pos_iff.mp (by linarith [hmem w hw]))).1
  have hbound : ∀ w ∈ ball y (‖y‖ / 2), ‖fderiv ℝ k w‖ ≤ 8 * C * ‖y‖ ^ (-3:ℤ) := by
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith [hmem w hw])
    refine (hder w hw0).2.2.trans ?_
    have h1 : ‖w‖ ^ (-3:ℤ) ≤ (‖y‖ / 2) ^ (-3:ℤ) := by
      have := z02_zpow_anti (‖y‖ / 2) ‖w‖ (by positivity) (hmem w hw) 3
      simpa using this
    have h2 : (‖y‖ / 2) ^ (-3:ℤ) = 8 * ‖y‖ ^ (-3:ℤ) := by
      rw [div_zpow]; simp only [zpow_neg]; norm_num; ring
    calc C * ‖w‖ ^ (-3:ℤ) ≤ C * (‖y‖ / 2) ^ (-3:ℤ) := mul_le_mul_of_nonneg_left h1 hC
      _ = 8 * C * ‖y‖ ^ (-3:ℤ) := by rw [h2]; ring
  have hyz : y - z ∈ ball y (‖y‖ / 2) := by
    rw [mem_ball, dist_eq_norm]; simpa using hz
  have h := (convex_ball y (‖y‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_ball_self (by positivity)) hyz
  rw [norm_sub_rev, show y - z - y = -z by abel, norm_neg] at h
  exact h

lemma z02_convex_K (k : Plane → ℂ) (hloc : ∀ R > 0, IntegrableOn k (ball 0 R))
    (r : ℝ) (hr : 0 < r) (y : Plane) :
    Integrable (fun z => k (y - z) * z02phic r hr z) volume ∧
    z02K k r hr y = ∫ z, k (y - z) * z02phic r hr z := by
  have hex := (z02_phi_cs r hr).convolutionExists_right z02L (z02_locint k hloc)
    (z02_phi_cont r hr) y
  have hi : Integrable (fun t => k t * z02phic r hr (y - t)) volume := by
    simpa [ConvolutionExistsAt] using hex
  constructor
  · simpa using hi.comp_sub_left y
  · rw [z02K, z02_conv_apply]
    rw [← integral_sub_left_eq_self (fun z => k (y - z) * z02phic r hr z) volume y]
    simp

lemma z02_diff (C : ℝ) (k : Plane → ℂ) (hloc : ∀ R > 0, IntegrableOn k (ball 0 R))
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (r : ℝ) (hr : 0 < r) (y : Plane) (hy : 2 * r ≤ ‖y‖) :
    ‖k y - z02K k r hr y‖ ≤ 8 * C * r * ‖y‖ ^ (-3:ℤ) := by
  obtain ⟨hi, hK⟩ := z02_convex_K k hloc r hr y
  have hphic : Integrable (z02phic r hr) volume :=
    (z02_phi_cont r hr).integrable_of_hasCompactSupport (z02_phi_cs r hr)
  have hky : k y = ∫ z, k y * z02phic r hr z := by
    rw [integral_const_mul]
    have : ∫ z, z02phic r hr z = 1 := by
      simp only [z02phic]; rw [integral_complex_ofReal, z02_phi_int]; simp
    rw [this, mul_one]
  have heq : k y - z02K k r hr y = ∫ z, (k y - k (y - z)) * z02phic r hr z := by
    rw [hK]; nth_rewrite 1 [hky]; rw [← integral_sub (hphic.const_mul _) hi]
    · congr 1; funext z; ring
  rw [heq]
  have hbd : Integrable (fun z => 8 * C * r * ‖y‖ ^ (-3:ℤ) * z02phi r hr z) volume :=
    (z02_phi_integrable r hr).const_mul _
  refine (norm_integral_le_of_norm_le hbd (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [norm_mul, z02_phic_norm]
    by_cases hz : r ≤ ‖z‖
    · rw [z02_phi_zero r hr z hz]; simp
    · push Not at hz
      have hm := z02_mvt C k hder y z (by linarith)
      have hy0 : 0 ≤ ‖y‖ ^ (-3:ℤ) := zpow_nonneg (norm_nonneg _) _
      have hC : 0 ≤ C := by
        have hy' : 0 < ‖y‖ := by linarith
        have h := (hder y (norm_pos_iff.mp hy')).2.1
        have : 0 < ‖y‖ ^ (-2:ℤ) := zpow_pos hy' _
        by_contra hc; push Not at hc
        nlinarith [norm_nonneg (k y)]
      have : ‖k y - k (y - z)‖ ≤ 8 * C * r * ‖y‖ ^ (-3:ℤ) := by
        calc ‖k y - k (y - z)‖ ≤ 8 * C * ‖y‖ ^ (-3:ℤ) * ‖z‖ := hm
          _ ≤ 8 * C * ‖y‖ ^ (-3:ℤ) * r := by gcongr
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_right this (z02_phi_nonneg r hr z)
  · rw [integral_const_mul, z02_phi_int, mul_one]

/-! ### The L¹ bound for `D = k 1_{|y| ≥ r} - K` -/

def z02kt (k : Plane → ℂ) (r : ℝ) : Plane → ℂ := fun t => if r ≤ ‖t‖ then k t else 0

lemma z02_kt_meas (k : Plane → ℂ) (hkm : Measurable k) (r : ℝ) : Measurable (z02kt k r) :=
  Measurable.ite (measurableSet_le measurable_const measurable_norm) hkm measurable_const

lemma z02_C_nonneg (C : ℝ) (k : Plane → ℂ)
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ)) : 0 ≤ C := by
  set y : Plane := EuclideanSpace.single 0 1
  have hy' : 0 < ‖y‖ := by simp [y]
  have h := (hder y (norm_pos_iff.mp hy')).2.1
  have : 0 < ‖y‖ ^ (-2:ℤ) := zpow_pos hy' _
  by_contra hc; push Not at hc
  nlinarith [norm_nonneg (k y)]

lemma z02_kt_ball (C : ℝ) (k : Plane → ℂ)
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (r : ℝ) (hr : 0 < r) :
    ∫⁻ y in ball 0 (2 * r), ‖z02kt k r y‖ₑ ≤ ENNReal.ofReal (4 * C * z02V) := by
  have hC := z02_C_nonneg C k hder
  have hpt : ∀ y, ‖z02kt k r y‖ₑ ≤ ENNReal.ofReal (C * r ^ (-2:ℤ)) := by
    intro y
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    unfold z02kt
    split_ifs with h
    · have hy : 0 < ‖y‖ := hr.trans_le h
      refine ((hder y (norm_pos_iff.mp hy)).2.1).trans ?_
      have := z02_zpow_anti r ‖y‖ hr h 2
      exact mul_le_mul_of_nonneg_left (by simpa using this) hC
    · simp; positivity
  calc ∫⁻ y in ball 0 (2 * r), ‖z02kt k r y‖ₑ
      ≤ ∫⁻ y in ball 0 (2 * r), ENNReal.ofReal (C * r ^ (-2:ℤ)) := lintegral_mono hpt
    _ = ENNReal.ofReal (C * r ^ (-2:ℤ)) * ENNReal.ofReal ((2 * r) ^ 2 * z02V) := by
        rw [setLIntegral_const, z02_vol_ball _ _ (by positivity)]
    _ = ENNReal.ofReal (4 * C * z02V) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [zpow_neg, zpow_ofNat]; field_simp; ring

def z02c16 : ℝ := (16:ℝ) ^ (1/2:ℝ)

lemma z02_K_ball (C : ℝ) (k : Plane → ℂ) (hkm : Measurable k)
    (hL2 : ∀ f : SchwartzMap Plane ℂ,
      eLpNorm (fun x ↦ ∫ y, k y * f (x - y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (r : ℝ) (hr : 0 < r) :
    ∫⁻ y in ball 0 (2 * r), ‖z02K k r hr y‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal z02c16 := by
  have hV := z02_V_pos
  have hm := z02_K_aesm k hkm r hr
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (μ := volume.restrict (ball (0:Plane) (2 * r))) (by norm_num) hm.restrict
  rw [eLpNorm_one_eq_lintegral_enorm hm.restrict] at h1
  refine h1.trans ?_
  rw [Measure.restrict_apply_univ, z02_vol_ball _ _ (by positivity)]
  have h2 : eLpNorm (z02K k r hr) 2 (volume.restrict (ball (0:Plane) (2 * r))) ≤
      ENNReal.ofReal C * ENNReal.ofReal (4 / (r ^ 2 * z02V)) ^ (1/2:ℝ) :=
    (eLpNorm_restrict_le _ _ _ _).trans ((z02_K_L2 C k hL2 r hr).trans
      (by gcongr; exact z02_phic_L2 r hr))
  have he : (1 / ENNReal.toReal 1 - 1 / ENNReal.toReal 2 : ℝ) = 1/2 := by norm_num
  rw [he]
  calc eLpNorm (z02K k r hr) 2 (volume.restrict (ball 0 (2 * r))) *
        ENNReal.ofReal ((2 * r) ^ 2 * z02V) ^ (1/2:ℝ)
      ≤ ENNReal.ofReal C * ENNReal.ofReal (4 / (r ^ 2 * z02V)) ^ (1/2:ℝ) *
        ENNReal.ofReal ((2 * r) ^ 2 * z02V) ^ (1/2:ℝ) := by
        gcongr
    _ = ENNReal.ofReal C * ENNReal.ofReal z02c16 := by
        rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), z02c16,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 3
        field_simp; ring

def z02c0 : ℝ := 4 * z02V + z02c16 + 16 * z02V

lemma z02_c0_pos : 0 < z02c0 := by
  have := z02_V_pos
  have : 0 ≤ z02c16 := by unfold z02c16; positivity
  unfold z02c0; positivity

lemma z02_D_L1 (C : ℝ) (k : Plane → ℂ) (hkm : Measurable k)
    (hloc : ∀ R > 0, IntegrableOn k (ball 0 R))
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (hL2 : ∀ f : SchwartzMap Plane ℂ,
      eLpNorm (fun x ↦ ∫ y, k y * f (x - y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (r : ℝ) (hr : 0 < r) :
    eLpNorm (z02kt k r - z02K k r hr) 1 volume ≤ ENNReal.ofReal (C * z02c0) := by
  have hC := z02_C_nonneg C k hder
  have hV := z02_V_pos
  have hKm := z02_K_aesm k hkm r hr
  have hktm := z02_kt_meas k hkm r
  rw [eLpNorm_one_eq_lintegral_enorm ((hktm.aestronglyMeasurable).sub hKm),
    ← lintegral_add_compl _ (measurableSet_ball (x := (0:Plane)) (ε := 2 * r))]
  have hB : ∫⁻ y in ball 0 (2 * r), ‖(z02kt k r - z02K k r hr) y‖ₑ ≤
      ENNReal.ofReal (4 * C * z02V) + ENNReal.ofReal C * ENNReal.ofReal z02c16 := by
    calc ∫⁻ y in ball 0 (2 * r), ‖(z02kt k r - z02K k r hr) y‖ₑ
        ≤ ∫⁻ y in ball 0 (2 * r), (‖z02kt k r y‖ₑ + ‖z02K k r hr y‖ₑ) :=
          lintegral_mono fun y => by simpa using enorm_sub_le
      _ = (∫⁻ y in ball 0 (2 * r), ‖z02kt k r y‖ₑ) + ∫⁻ y in ball 0 (2 * r), ‖z02K k r hr y‖ₑ :=
          lintegral_add_left hktm.enorm _
      _ ≤ _ := add_le_add (z02_kt_ball C k hder r hr) (z02_K_ball C k hkm hL2 r hr)
  set h : ℝ → ℝ := (Ioi r).indicator (fun t => r * t ^ (-3:ℝ)) with hh
  have hBc : ∫⁻ y in (ball 0 (2 * r))ᶜ, ‖(z02kt k r - z02K k r hr) y‖ₑ ≤
      ENNReal.ofReal (8 * C) * ENNReal.ofReal (2 * z02V) := by
    calc ∫⁻ y in (ball 0 (2 * r))ᶜ, ‖(z02kt k r - z02K k r hr) y‖ₑ
        ≤ ∫⁻ y : Plane in (ball 0 (2 * r))ᶜ, ENNReal.ofReal (8 * C) * ENNReal.ofReal (h ‖y‖) := by
          refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun y hy => ?_)
          · exact (measurable_const.mul
              (ENNReal.measurable_ofReal.comp (((measurable_const.mul
                (measurable_id.pow_const _)).indicator measurableSet_Ioi).comp measurable_norm))).aemeasurable
          simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hy
          have hyr : ‖y‖ ∈ Ioi r := by simp only [mem_Ioi]; linarith
          have hy0 : 0 < ‖y‖ := hr.trans hyr
          rw [hh, indicator_of_mem hyr, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          have hkt : z02kt k r y = k y := by simp [z02kt, show r ≤ ‖y‖ by linarith]
          rw [Pi.sub_apply, hkt]
          refine (z02_diff C k hloc hder r hr y hy).trans_eq ?_
          rw [show (-3:ℝ) = ((-3:ℤ):ℝ) by norm_num, Real.rpow_intCast]; ring
      _ ≤ ∫⁻ y : Plane, ENNReal.ofReal (8 * C) * ENNReal.ofReal (h ‖y‖) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (8 * C) * ENNReal.ofReal (2 * z02V) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hh, z02_tail_integral r hr]; rfl
  calc _ ≤ (ENNReal.ofReal (4 * C * z02V) + ENNReal.ofReal C * ENNReal.ofReal z02c16) +
        ENNReal.ofReal (8 * C) * ENNReal.ofReal (2 * z02V) := add_le_add hB hBc
    _ = ENNReal.ofReal (C * z02c0) := by
        have : 0 ≤ z02c16 := by unfold z02c16; positivity
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), z02c0]
        congr 1; ring

/-! ### `K ⋆ f` is bounded on `L²` -/

lemma z02_Kf (C : ℝ) (k : Plane → ℂ) (hkm : Measurable k)
    (hloc : ∀ R > 0, IntegrableOn k (ball 0 R))
    (hL2 : ∀ f : SchwartzMap Plane ℂ,
      eLpNorm (fun x ↦ ∫ y, k y * f (x - y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (r : ℝ) (hr : 0 < r) (f : Plane → ℂ) (hf2 : MemLp f 2 volume) (hf1 : Integrable f) :
    eLpNorm (MeasureTheory.convolution (z02K k r hr) f z02L volume) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 volume := by
  set K := z02K k r hr with hKdef
  have hKm := z02_K_aesm k hkm r hr
  have hφ2 : MemLp (z02phic r hr) 2 volume :=
    (z02_phi_cont r hr).memLp_of_hasCompactSupport (z02_phi_cs r hr)
  have hK2 : MemLp K 2 volume :=
    (z02_K_L2 C k hL2 r hr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ2)
  set fn : ℕ → Plane → ℂ := fun n => (closedBall (0:Plane) n).indicator f with hfn
  have hfn_int : ∀ n, Integrable (fn n) := fun n => hf1.indicator measurableSet_closedBall
  have hfn_cs : ∀ n, HasCompactSupport (fn n) := fun n =>
    HasCompactSupport.intro (isCompact_closedBall 0 (n:ℝ)) (fun x hx => indicator_of_notMem hx f)
  have hfn_m : ∀ n, AEStronglyMeasurable (fn n) volume := fun n => (hfn_int n).1
  -- step 1: each approximant
  have hstep : ∀ n, eLpNorm (MeasureTheory.convolution K (fn n) z02L volume) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 volume := by
    intro n
    set g := MeasureTheory.convolution (z02phic r hr) (fn n) z02L volume with hg
    have hgcs : HasCompactSupport g := (z02_phi_cs r hr).convolution z02L (hfn_cs n)
    have hgcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      (z02_phi_cs r hr).contDiff_convolution_left z02L (z02_phi_contDiff r hr)
        (hfn_int n).locallyIntegrable
    have hassoc : MeasureTheory.convolution K (fn n) z02L volume =
        fun x ↦ ∫ y, k y * (hgcs.toSchwartzMap hgcd) (x - y) := by
      funext x
      have hlk := z02_locint k hloc
      have := convolution_assoc (f := k) (g := z02phic r hr) (k := fn n) (x₀ := x)
        z02L z02L z02L z02L (fun a b c => by simp [mul_assoc])
        hkm.aestronglyMeasurable (z02_phi_cont r hr).aestronglyMeasurable (hfn_m n)
        (Eventually.of_forall fun y =>
          (z02_phi_cs r hr).convolutionExists_right z02L hlk (z02_phi_cont r hr) y)
        (Eventually.of_forall fun y =>
          (z02_phi_cs r hr).norm.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
            (z02_phi_cont r hr).norm (hfn_int n).norm.locallyIntegrable y)
        (((z02_phi_cs r hr).norm.convolution (ContinuousLinearMap.mul ℝ ℝ)
            (hfn_cs n).norm).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) (hlk.mono_enorm hkm.aestronglyMeasurable.norm (Eventually.of_forall fun x => by simp))
          ((z02_phi_cs r hr).norm.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
            (z02_phi_cont r hr).norm (hfn_int n).norm.locallyIntegrable) x)
      rw [hKdef, z02K, this, z02_conv_apply]
      rfl
    rw [hassoc]
    refine (hL2 _).trans ?_
    gcongr
    change eLpNorm g 2 volume ≤ _
    refine (z02_young _ _ (z02_phi_cont r hr).aestronglyMeasurable (hfn_m n)).trans ?_
    rw [z02_phic_L1, one_mul]
    exact eLpNorm_indicator_le f measurableSet_closedBall.nullMeasurableSet
  -- step 2: pointwise convergence and Fatou
  have hlim : ∀ x, Tendsto (fun n => MeasureTheory.convolution K (fn n) z02L volume x) atTop
      (𝓝 (MeasureTheory.convolution K f z02L volume x)) := by
    intro x
    simp only [z02_conv_apply]
    have hex := ConvolutionExists.of_memLp_memLp (L := z02L) hK2 hf2 x
    have hbi : Integrable (fun t => K t * f (x - t)) volume := by
      simpa [ConvolutionExistsAt] using hex
    refine tendsto_integral_of_dominated_convergence (fun t => ‖K t * f (x - t)‖)
      (fun n => hKm.mul ((hfn_m n).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x))) hbi.norm
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, norm_mul]
      gcongr
      exact norm_indicator_le_norm_self _ _
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x - t‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : x - t ∈ closedBall (0:Plane) n := by
        rw [mem_closedBall, dist_zero_right]
        exact hN.trans (by exact_mod_cast hn)
      simp [hfn, indicator_of_mem this]
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
    (fun n => hKm.convolution z02L (hfn_m n)) _ (hKm.convolution z02L hf2.aestronglyMeasurable)
    (Eventually.of_forall hlim)
  exact hfatou.trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall hstep))

/-! ### The general Cotlar-free truncation bound -/

lemma z02_general (C : ℝ) (hC : 0 < C) (k : Plane → ℂ) (hkm : Measurable k)
    (hloc : ∀ R > 0, IntegrableOn k (ball 0 R))
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (hL2 : ∀ f : SchwartzMap Plane ℂ,
      eLpNorm (fun x ↦ ∫ y, k y * f (x - y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (r : ℝ) (hr : 0 < r) (f : Plane → ℂ) (hfi : MemLp f ⊤ volume)
    (hfs : volume (Function.support f) < ⊤) :
    AEStronglyMeasurable (fun x => ∫ y in (ball x r)ᶜ, k (x - y) * f y) volume ∧
    eLpNorm (fun x => ∫ y in (ball x r)ᶜ, k (x - y) * f y) 2 volume ≤
      ENNReal.ofReal (C * (1 + z02c0)) * eLpNorm f 2 volume := by
  have hf2 : MemLp f 2 volume := hfi.mono_exponent_of_measure_support_ne_top
    (fun x hx => Function.notMem_support.mp hx) hfs.ne le_top
  have hf1' : MemLp f 1 volume := hfi.mono_exponent_of_measure_support_ne_top
    (fun x hx => Function.notMem_support.mp hx) hfs.ne le_top
  have hf1 : Integrable f := memLp_one_iff_integrable.mp hf1'
  have hfm := hf2.aestronglyMeasurable
  set kt := z02kt k r
  set K := z02K k r hr
  have heq : (fun x => ∫ y in (ball x r)ᶜ, k (x - y) * f y) =
      MeasureTheory.convolution kt f z02L volume := by
    funext x
    rw [z02_conv_apply, ← integral_indicator measurableSet_ball.compl]
    rw [← integral_sub_left_eq_self (fun t => kt t * f (x - t)) volume x]
    congr 1; funext y
    simp only [sub_sub_cancel]
    by_cases hy : y ∈ (ball x r)ᶜ
    · rw [indicator_of_mem hy]
      simp only [mem_compl_iff, mem_ball, not_lt] at hy
      rw [dist_comm, dist_eq_norm] at hy
      simp [kt, z02kt, hy]
    · rw [indicator_of_notMem hy]
      simp only [mem_compl_iff, mem_ball, not_not] at hy
      rw [dist_comm, dist_eq_norm] at hy
      simp [kt, z02kt, not_le.mpr hy]
  have hKm := z02_K_aesm k hkm r hr
  have hktm : AEStronglyMeasurable kt volume := (z02_kt_meas k hkm r).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (kt - K) volume := hktm.sub hKm
  have hD1 := z02_D_L1 C k hkm hloc hder hL2 r hr
  have hDL : MemLp (kt - K) 1 volume := hD1.trans_lt ENNReal.ofReal_lt_top
  have hφ2 : MemLp (z02phic r hr) 2 volume :=
    (z02_phi_cont r hr).memLp_of_hasCompactSupport (z02_phi_cs r hr)
  have hK2 : MemLp K 2 volume :=
    (z02_K_L2 C k hL2 r hr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ2)
  have hsplit : MeasureTheory.convolution kt f z02L volume =
      MeasureTheory.convolution K f z02L volume +
        MeasureTheory.convolution (kt - K) f z02L volume := by
    have := ConvolutionExists.add_distrib (L := z02L) (μ := volume)
      (ConvolutionExists.of_memLp_memLp (L := z02L) hK2 hf2)
      (ConvolutionExists.of_memLp_memLp (L := z02L) hDL hfi)
    rw [← this]; congr 1; abel
  rw [heq]
  refine ⟨hktm.convolution z02L hfm, ?_⟩
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  have h1 := z02_Kf C k hkm hloc hL2 r hr f hf2 hf1
  have h2 := (z02_young (kt - K) f hDm hfm).trans (mul_le_mul_left hD1 _)
  calc _ ≤ ENNReal.ofReal C * eLpNorm f 2 volume +
        ENNReal.ofReal (C * z02c0) * eLpNorm f 2 volume := add_le_add h1 h2
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add hC.le (mul_nonneg hC.le z02_c0_pos.le)]
        congr 2; ring

/-! ### The diagonal kernel -/

lemma z02_dil_le (ψ : SchwartzMap ℝ ℂ) (j : ℕ) (u : ℝ) :
    ‖dilation ((2:ℝ)^(j+1)) ψ u‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ * (1/2:ℝ)^(j+1) := by
  unfold dilation
  rw [norm_mul, mul_comm]
  gcongr
  · exact SchwartzMap.norm_le_seminorm ℝ ψ _
  · simp

lemma z02_dk_bound (ψ : SchwartzMap ℝ ℂ) : ∃ M, 0 ≤ M ∧ ∀ y, ‖diagonalKernel ψ y‖ ≤ M := by
  set S := SchwartzMap.seminorm ℝ 0 0 ψ
  have hS : 0 ≤ S := apply_nonneg _ _
  set g : ℕ × ℕ → ℝ := fun jk => (S * (1/2:ℝ)^(jk.1+1)) * (S * (1/2:ℝ)^(jk.2+1))
  have hg1 : Summable (fun j : ℕ => S * (1/2:ℝ)^(j+1)) :=
    (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left S
  have hgs : Summable g :=
    Summable.mul_of_nonneg hg1 hg1 (fun j => by positivity) (fun j => by positivity)
  refine ⟨∑' jk, g jk, tsum_nonneg (fun jk => by positivity), fun y => ?_⟩
  refine tsum_of_norm_bounded hgs.hasSum (fun jk => ?_)
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (z02_dil_le ψ _ _) (z02_dil_le ψ _ _) (norm_nonneg _) (by positivity)
  · simp; positivity

lemma z02_dk0_eq (ψ : SchwartzMap ℝ ℂ) (y : Plane) (hy : y ≠ 0) :
    diagonalKernel0 ψ =ᶠ[𝓝 y] diagonalKernel ψ := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with w hw
  simp only [mem_compl_iff, mem_singleton_iff] at hw
  simp [diagonalKernel0, hw]

lemma z02_dk0_hyps (ψ : SchwartzMap ℝ ℂ) (C : ℝ)
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ (diagonalKernel ψ) y ∧
        ‖diagonalKernel ψ y‖ ≤ C*‖y‖^(-2:ℤ) ∧ ‖fderiv ℝ (diagonalKernel ψ) y‖ ≤ C*‖y‖^(-3:ℤ))
    (hL2 : ∀ f : SchwartzMap Plane ℂ,
        eLpNorm (fun x ↦ ∫ y, diagonalKernel ψ y*f (x-y)) 2 volume ≤
          ENNReal.ofReal C*eLpNorm f 2 volume) :
    Measurable (diagonalKernel0 ψ) ∧ (∀ R > 0, IntegrableOn (diagonalKernel0 ψ) (ball 0 R)) ∧
    (∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ (diagonalKernel0 ψ) y ∧
        ‖diagonalKernel0 ψ y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧
        ‖fderiv ℝ (diagonalKernel0 ψ) y‖ ≤ C * ‖y‖ ^ (-3 : ℤ)) ∧
    (∀ f : SchwartzMap Plane ℂ,
        eLpNorm (fun x ↦ ∫ y, diagonalKernel0 ψ y * f (x - y)) 2 volume ≤
          ENNReal.ofReal C * eLpNorm f 2 volume) := by
  have hmeas : Measurable (diagonalKernel0 ψ) := by
    refine measurable_of_continuousOn_compl_singleton 0 ?_
    intro y hy
    have hy0 : y ≠ 0 := hy
    exact ((hder y hy0).1.continuousAt.congr (z02_dk0_eq ψ y hy0).symm).continuousWithinAt
  refine ⟨hmeas, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨M, hM0, hM⟩ := z02_dk_bound ψ
    refine Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne
      hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    unfold diagonalKernel0; split_ifs
    · simpa using hM0
    · exact hM y
  · intro y hy
    have he := z02_dk0_eq ψ y hy
    refine ⟨(hder y hy).1.congr_of_eventuallyEq he, ?_, ?_⟩
    · rw [he.eq_of_nhds]; exact (hder y hy).2.1
    · rw [he.fderiv_eq]; exact (hder y hy).2.2
  · intro f
    refine le_of_eq_of_le ?_ (hL2 f)
    congr 1; funext x
    refine integral_congr_ae ?_
    have h0 : ∀ᵐ y : Plane ∂volume, y ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with y hy
    simp [diagonalKernel0, hy]

/-- (i) General Cotlar adapter: the truncation constant depends only on the
    size/gradient/L2 constant `C`.  The full operator is the ordinary integral, which is
    why local integrability of `k` near the origin is assumed (it holds for the diagonal
    kernel, whose scales are all `≥ 2`).  (ii) The diagonal kernel, reset at zero, has
    uniformly L2-bounded truncations on bounded finitely supported inputs. -/
theorem diagonal_uniform_radial_truncations :
    (∀ C > 0, ∃ C' > 0, ∀ k : Plane → ℂ, Measurable k →
      (∀ R > 0, IntegrableOn k (ball 0 R)) →
      (∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ)) →
      (∀ f : SchwartzMap Plane ℂ,
        eLpNorm (fun x ↦ ∫ y, k y * f (x - y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume) →
      ∀ r > 0, ∀ f : Plane → ℂ, BoundedFiniteSupport f →
        AEStronglyMeasurable (truncatedConvolution k r f) volume ∧
        eLpNorm (truncatedConvolution k r f) 2 volume ≤ ENNReal.ofReal C' * eLpNorm f 2 volume) ∧
    ∀ ψ : SchwartzMap ℝ ℂ, Annular ψ → ∃ C > 0, ∀ r > 0, ∀ f : Plane → ℂ,
      BoundedFiniteSupport f →
        AEStronglyMeasurable (truncatedConvolution (diagonalKernel0 ψ) r f) volume ∧
        eLpNorm (truncatedConvolution (diagonalKernel0 ψ) r f) 2 volume ≤
          ENNReal.ofReal C * eLpNorm f 2 volume := by
  have hI : ∀ C > 0, ∃ C' > 0, ∀ k : Plane → ℂ, Measurable k →
      (∀ R > 0, IntegrableOn k (ball 0 R)) →
      (∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ)) →
      (∀ f : SchwartzMap Plane ℂ,
        eLpNorm (fun x ↦ ∫ y, k y * f (x - y)) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume) →
      ∀ r > 0, ∀ f : Plane → ℂ, BoundedFiniteSupport f →
        AEStronglyMeasurable (truncatedConvolution k r f) volume ∧
        eLpNorm (truncatedConvolution k r f) 2 volume ≤
          ENNReal.ofReal C' * eLpNorm f 2 volume := by
    intro C hC
    refine ⟨C * (1 + z02c0), mul_pos hC (by linarith [z02_c0_pos]), ?_⟩
    intro k hkm hloc hder hL2 r hr f hf
    exact z02_general C hC k hkm hloc hder hL2 r hr f hf.1 hf.2
  refine ⟨hI, fun ψ hψ => ?_⟩
  obtain ⟨C, hC, hder, -, hL2⟩ := diagonal_kernel_estimates ψ hψ
  obtain ⟨hm, hloc, hder0, hL20⟩ := z02_dk0_hyps ψ C hder hL2
  obtain ⟨C', hC', h⟩ := hI C hC
  exact ⟨C', hC', fun r hr f hf => h _ hm hloc hder0 hL20 r hr f hf⟩

/-- The diagonal operator with linear modulation `ξ`:
    `∫ K(y) e(ξ·y) f(x-y) dy`, the same normalization as `diagonalMaximal`. -/
def linearModulatedDiagonal (ψ : SchwartzMap ℝ ℂ) (ξ : Plane) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ y, diagonalKernel ψ y * character (ξ 0 * y 0 + ξ 1 * y 1) * f (x - y)

/-- Maximum over a finite set of linear modulations. -/
def finiteModulationMaximal (ψ : SchwartzMap ℝ ℂ) (S : Finset Plane) (f : Plane → ℂ)
    (x : Plane) : ℝ≥0∞ :=
  ⨆ ξ ∈ S, ENNReal.ofReal ‖linearModulatedDiagonal ψ ξ f x‖

/-- The phase pseudometric at scale `r` on `ℚ²`. -/
abbrev z03Metric (r : ℝ) : PseudoMetricSpace (Fin 2 → ℚ) where
  dist ξ η := phaseDist r ξ η
  dist_self ξ := by simp [phaseDist]
  dist_comm ξ η := by simp only [phaseDist]; rw [norm_sub_rev]
  dist_triangle ξ η ζ := by
    show phaseDist r ξ ζ ≤ phaseDist r ξ η + phaseDist r η ζ
    unfold phaseDist
    have hp := Real.pi_pos
    have := norm_sub_le_norm_sub_add_norm_sub (ratVec ξ) (ratVec η) (ratVec ζ)
    have h0 : 0 ≤ 4 * Real.pi * max r 0 := by positivity
    nlinarith

/-- Linear phases as upstream function distances. -/
abbrev z03FD : FunctionDistances ℝ Plane where
  Θ := Fin 2 → ℚ
  coeΘ ξ := ⟨linearPhase ξ, by unfold linearPhase; fun_prop⟩
  coeΘ_injective {ξ η} h := by
    have h0 := h (point 1 0)
    have h1 := h (point 0 1)
    simp [linearPhase, Real.pi_ne_zero, point] at h0 h1
    funext k; fin_cases k
    · exact h0
    · exact h1
  metric _ r := z03Metric r

/-- The doubling-measure instance. -/
abbrev z03DM (a : ℕ)
    (h : ∀ (x : Plane) (r : ℝ), volume (ball x (2 * r)) ≤ ((2 ^ a : ℕ) : ℝ≥0∞) * volume (ball x r)) :
    DoublingMeasure Plane (defaultA a : ℕ) where
  measure_ball_two_le_same x r := by
    have := h x r
    convert this using 2
    norm_cast

/-- The compatible-functions instance. -/
abbrev z03CF (a : ℕ)
    (hosc : ∀ (x : Plane) (r : ℝ) (ξ η : Fin 2 → ℚ),
          phaseOscillation (ball x r) ξ η ≤ ENNReal.ofReal (phaseDist r ξ η))
    (hmono : ∀ (x₁ x₂ : Plane) (r₁ r₂ : ℝ) (ξ η : Fin 2 → ℚ),
          ball x₁ r₁ ⊆ ball x₂ r₂ → phaseDist r₁ ξ η ≤ phaseDist r₂ ξ η)
    (hle : ∀ (x₁ x₂ : Plane) (r : ℝ) (ξ η : Fin 2 → ℚ),
          dist x₁ x₂ < 2 * r → phaseDist (2 * r) ξ η ≤ ((2 ^ a : ℕ) : ℝ) * phaseDist r ξ η)
    (hge : ∀ (x₁ x₂ : Plane) (r : ℝ) (ξ η : Fin 2 → ℚ),
          ball x₁ r ⊆ ball x₂ (((2 ^ a : ℕ) : ℝ) * r) →
            2 * phaseDist r ξ η ≤ phaseDist (((2 ^ a : ℕ) : ℝ) * r) ξ η)
    (hcov : ∀ (r ρ : ℝ) (ζ : Fin 2 → ℚ), ∃ S : Finset (Fin 2 → ℚ), S.card ≤ 2 ^ a ∧
          phaseBall r ζ (2 * ρ) ⊆ ⋃ ζ' ∈ S, phaseBall r ζ' ρ) :
    CompatibleFunctions ℝ Plane (defaultA a) where
  toFunctionDistances := z03FD
  eq_zero := ⟨0, fun ξ => by show linearPhase ξ 0 = 0; simp [linearPhase]⟩
  localOscillation_le_cdist {x r f g} := hosc x r f g
  cdist_mono {x₁ x₂ r₁ r₂ f g} h := hmono x₁ x₂ r₁ r₂ f g h
  cdist_le {x₁ x₂ r f g} h := by
    show phaseDist (2 * r) f g ≤ ((2 ^ a : ℕ) : ℝ) * phaseDist r f g
    exact hle x₁ x₂ r f g h
  le_cdist {x₁ x₂ r f g} h := by
    show 2 * phaseDist r f g ≤ phaseDist (((2 ^ a : ℕ) : ℝ) * r) f g
    exact hge x₁ x₂ r f g h
  allBallsCoverBalls {x r} := by
    intro ρ ζ
    obtain ⟨S, hS, hsub⟩ := hcov r ρ ζ
    exact ⟨S, hS, hsub⟩

/-! ### Analytic facts about the modulated diagonal operator -/

lemma z03_dk_meas (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) : Measurable (diagonalKernel ψ) := by
  obtain ⟨C, -, hder, -, -⟩ := diagonal_kernel_estimates ψ hψ
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  intro y hy
  exact (hder y hy).1.continuousAt.continuousWithinAt

lemma z03_dk0_meas (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) : Measurable (diagonalKernel0 ψ) := by
  unfold diagonalKernel0
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (z03_dk_meas ψ hψ)

lemma z03_dk_bound (ψ : SchwartzMap ℝ ℂ) : ∃ M, 0 ≤ M ∧ ∀ y, ‖diagonalKernel ψ y‖ ≤ M := by
  set S := SchwartzMap.seminorm ℝ 0 0 ψ
  have hS : 0 ≤ S := apply_nonneg _ _
  have hdil : ∀ (j : ℕ) (u : ℝ), ‖dilation ((2:ℝ)^(j+1)) ψ u‖ ≤ S * (1/2:ℝ)^(j+1) := by
    intro j u
    unfold dilation
    rw [norm_mul, mul_comm]
    gcongr
    · exact SchwartzMap.norm_le_seminorm ℝ ψ _
    · simp
  set g : ℕ × ℕ → ℝ := fun jk => (S * (1/2:ℝ)^(jk.1+1)) * (S * (1/2:ℝ)^(jk.2+1))
  have hg1 : Summable (fun j : ℕ => S * (1/2:ℝ)^(j+1)) :=
    (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left S
  have hgs : Summable g :=
    Summable.mul_of_nonneg hg1 hg1 (fun j => by positivity) (fun j => by positivity)
  refine ⟨∑' jk, g jk, tsum_nonneg (fun jk => by positivity), fun y => ?_⟩
  refine tsum_of_norm_bounded hgs.hasSum (fun jk => ?_)
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (hdil _ _) (hdil _ _) (norm_nonneg _) (by positivity)
  · simp; positivity

lemma z03_dk0_bound (ψ : SchwartzMap ℝ ℂ) : ∃ M, 0 ≤ M ∧ ∀ y, ‖diagonalKernel ψ y‖ ≤ M ∧
    ‖diagonalKernel0 ψ y‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := z03_dk_bound ψ
  refine ⟨M, hM0, fun y => ⟨hM y, ?_⟩⟩
  unfold diagonalKernel0; split_ifs
  · simpa using hM0
  · exact hM y

lemma z03_integrand_int (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (ξ : Plane) (f : Plane → ℂ)
    (hf : Integrable f) (x : Plane) :
    Integrable (fun y => diagonalKernel ψ y * character (ξ 0 * y 0 + ξ 1 * y 1) * f (x - y)) := by
  obtain ⟨M, hM0, hM⟩ := z03_dk0_bound ψ
  have hf' : Integrable (fun y => f (x - y)) := hf.comp_sub_left x
  refine hf'.bdd_mul (c := M) ?_ (ae_of_all _ fun y => ?_)
  · refine ((z03_dk_meas ψ hψ).mul ?_).aestronglyMeasurable
    unfold character; fun_prop
  · rw [norm_mul, norm_character, mul_one]; exact (hM y).1

lemma z03_T_le_trunc (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (f : Plane → ℂ) (hf : Integrable f)
    (x : Plane) (ξ : Fin 2 → ℚ) :
    ‖linearModulatedDiagonal ψ (ratVec ξ) f x‖ₑ ≤
      ⨆ (R₁ : ℝ) (R₂ : ℝ) (_ : 0 < R₁) (_ : R₁ < R₂),
        ‖∫ y in Set.Annulus.oo x R₁ R₂, diagonalKernel0 ψ (x - y) * f y *
          Complex.exp (Complex.I * (linearPhase (-ξ) y : ℂ))‖ₑ := by
  obtain ⟨M, hM0, hM⟩ := z03_dk0_bound ψ
  set g : Plane → ℂ := fun y => diagonalKernel0 ψ (x - y) * f y *
    Complex.exp (Complex.I * (linearPhase (-ξ) y : ℂ)) with hg
  have hgi : Integrable g := by
    have h1 : Integrable (fun y => f y * Complex.exp (Complex.I * (linearPhase (-ξ) y : ℂ))) := by
      refine hf.mul_bdd (c := 1) ?_ (ae_of_all _ fun y => ?_)
      · unfold linearPhase; fun_prop
      · rw [Complex.norm_exp]
        simp
    refine (h1.bdd_mul (c := M) ?_ (ae_of_all _ fun y => (hM (x - y)).2)).congr
      (ae_of_all _ fun y => ?_)
    · exact ((z03_dk0_meas ψ hψ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · simp only [hg]; ring
  -- step 1: change of variables and the modulation factor
  have hL : linearModulatedDiagonal ψ (ratVec ξ) f x =
      character ((ξ 0 : ℝ) * x 0 + (ξ 1 : ℝ) * x 1) * ∫ y, g y := by
    unfold linearModulatedDiagonal
    rw [← integral_const_mul]
    conv_rhs => rw [← integral_sub_left_eq_self _ volume x]
    have h0 : ∀ᵐ y : Plane ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    refine integral_congr_ae ?_
    filter_upwards [h0] with y hy
    have hr0 : (ratVec ξ) 0 = (ξ 0 : ℝ) := by simp [ratVec, point]
    have hr1 : (ratVec ξ) 1 = (ξ 1 : ℝ) := by simp [ratVec, point]
    simp only [hg, sub_sub_cancel, diagonalKernel0, hy, ite_false, character, linearPhase, hr0, hr1,
      PiLp.sub_apply, Pi.neg_apply, Rat.cast_neg]
    have hE : Complex.exp (((2 * Real.pi * ((ξ 0 : ℝ) * y 0 + (ξ 1 : ℝ) * y 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * ((ξ 0 : ℝ) * x 0 + (ξ 1 : ℝ) * x 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((2 * Real.pi * (-(ξ 0 : ℝ) * (x 0 - y 0) +
          -(ξ 1 : ℝ) * (x 1 - y 1)) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hE]; ring
  have hnorm : ‖linearModulatedDiagonal ψ (ratVec ξ) f x‖ₑ = ‖∫ y, g y‖ₑ := by
    rw [hL, enorm_mul, ← ofReal_norm, norm_character]; simp
  rw [hnorm]
  -- step 2: exhaustion by annuli
  set s : ℕ → Set Plane := fun n => Set.Annulus.oo x (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) with hs
  have hsm : ∀ n, MeasurableSet (s n) := by
    intro n
    exact measurableSet_lt measurable_const (measurable_const.dist measurable_id) |>.inter
      (measurableSet_lt (measurable_const.dist measurable_id) measurable_const)
  have hmono : Monotone s := by
    intro n m hnm y hy
    simp only [hs, Set.Annulus.oo, Set.mem_ofPred_eq, Set.mem_Ioo] at hy ⊢
    have h1 : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine ⟨lt_of_le_of_lt ?_ hy.1, by linarith [hy.2]⟩
    gcongr
  have hU : ∫ y in ⋃ n, s n, g y = ∫ y, g y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    by_contra hne
    apply hy
    have hyx : y ≠ x := by
      rintro rfl; apply hne; simp [hg, diagonalKernel0]
    have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (dist x y) (1 / dist x y))
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [hs, Set.Annulus.oo, Set.mem_ofPred_eq, Set.mem_Ioo]
    have h1 := (le_max_left _ _).trans_lt hn
    have h2 := (le_max_right _ _).trans_lt hn
    constructor
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hd] at h2
      nlinarith
    · linarith
  have ht := tendsto_setIntegral_of_monotone hsm hmono hgi.integrableOn
  rw [hU] at ht
  refine le_of_tendsto' (continuous_enorm.tendsto _ |>.comp ht) fun n => ?_
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  refine le_iSup_of_le (1 / ((n : ℝ) + 2)) (le_iSup_of_le ((n : ℝ) + 2)
    (le_iSup_of_le (by positivity) (le_iSup_of_le ?_ le_rfl)))
  rw [div_lt_iff₀ hn2]; nlinarith

/-- The rational-modulation maximal operator (countable supremum). -/
def z03T (ψ : SchwartzMap ℝ ℂ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ⨆ ξ : Fin 2 → ℚ, ‖linearModulatedDiagonal ψ (ratVec ξ) f x‖ₑ

/-! ### The normalized diagonal kernel as upstream two-sided kernel -/

lemma z03_mvt (C : ℝ) (hC : 0 ≤ C) (k : Plane → ℂ)
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ k y ∧
        ‖k y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ k y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (y z : Plane) (hy : y ≠ 0) (hz : 2 * ‖z‖ ≤ ‖y‖) :
    ‖k y - k (y - z)‖ ≤ 8 * C * ‖y‖ ^ (-3:ℤ) * ‖z‖ := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmem : ∀ w ∈ closedBall y (‖y‖ / 2), ‖y‖ / 2 ≤ ‖w‖ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := norm_sub_norm_le y w
    rw [norm_sub_rev] at hw
    linarith
  have hdiff : ∀ w ∈ closedBall y (‖y‖ / 2), DifferentiableAt ℝ k w := fun w hw =>
    (hder w (norm_pos_iff.mp (by linarith [hmem w hw]))).1
  have hbound : ∀ w ∈ closedBall y (‖y‖ / 2), ‖fderiv ℝ k w‖ ≤ 8 * C * ‖y‖ ^ (-3:ℤ) := by
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith [hmem w hw])
    refine (hder w hw0).2.2.trans ?_
    have h1 : ‖w‖ ^ (-3:ℤ) ≤ (‖y‖ / 2) ^ (-3:ℤ) := by
      rw [zpow_neg, zpow_neg, show (3:ℤ) = ((3:ℕ):ℤ) by norm_num, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hmem w hw) 3)
    have h2 : (‖y‖ / 2) ^ (-3:ℤ) = 8 * ‖y‖ ^ (-3:ℤ) := by
      rw [div_zpow]; simp only [zpow_neg]; norm_num; ring
    calc C * ‖w‖ ^ (-3:ℤ) ≤ C * (‖y‖ / 2) ^ (-3:ℤ) := mul_le_mul_of_nonneg_left h1 hC
      _ = 8 * C * ‖y‖ ^ (-3:ℤ) := by rw [h2]; ring
  have hyz : y - z ∈ closedBall y (‖y‖ / 2) := by
    rw [mem_closedBall, dist_eq_norm, show y - z - y = -z by abel, norm_neg]; linarith
  have h := (convex_closedBall y (‖y‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_closedBall_self (by positivity)) hyz
  rw [norm_sub_rev, show y - z - y = -z by abel, norm_neg] at h
  exact h

lemma z03_vol (x : Plane) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (ball x ρ) = ENNReal.ofReal (ρ ^ 2 * volume.real (ball (0 : Plane) 1)) := by
  rw [Measure.addHaar_ball volume x hρ]
  simp only [finrank_euclideanSpace_fin]
  rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal measure_ball_lt_top.ne]

lemma z03_V_pos : 0 < volume.real (ball (0 : Plane) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- Real form of the Hölder estimate for the normalized kernel. -/
lemma z03_holder (ψ : SchwartzMap ℝ ℂ) (C c V : ℝ) (a : ℕ) (ha : 4 ≤ a) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hV : 0 < V) (hcCV : c * (8 * C * V) ≤ (2 : ℝ) ^ (a ^ 3))
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ (diagonalKernel ψ) y ∧
        ‖diagonalKernel ψ y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ (diagonalKernel ψ) y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (Y Z : Plane) (hYZ : 2 * ‖Z‖ ≤ ‖Y‖) :
    ‖(c : ℂ) * diagonalKernel0 ψ Y - (c : ℂ) * diagonalKernel0 ψ (Y - Z)‖ ≤
      (‖Z‖ / ‖Y‖) ^ ((a : ℝ)⁻¹) * ((2 : ℝ) ^ (a ^ 3) / (‖Y‖ ^ 2 * V)) := by
  rcases eq_or_ne Y 0 with rfl | hY
  · have : Z = 0 := by simpa using (show ‖Z‖ ≤ 0 by simp at hYZ; linarith [norm_nonneg Z])
    subst this; simp
  have hY' : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hYZ0 : Y - Z ≠ 0 := by
    intro h
    have : ‖Y‖ ≤ ‖Z‖ := by rw [sub_eq_zero] at h; rw [h]
    linarith [norm_nonneg Z]
  have h0 : diagonalKernel0 ψ Y = diagonalKernel ψ Y := by simp [diagonalKernel0, hY]
  have h1 : diagonalKernel0 ψ (Y - Z) = diagonalKernel ψ (Y - Z) := by simp [diagonalKernel0, hYZ0]
  rw [h0, h1, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  have hm := z03_mvt C hC (diagonalKernel ψ) hder Y Z hY hYZ
  set t := ‖Z‖ / ‖Y‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hY']; linarith [norm_nonneg Z]
  have hta : t ≤ t ^ ((a : ℝ)⁻¹) := Real.self_le_rpow_of_le_one ht0 ht1
    (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ a)))
  have hZ : ‖Z‖ = t * ‖Y‖ := by rw [ht, div_mul_cancel₀ _ hY'.ne']
  have hz3 : ‖Y‖ ^ (-3:ℤ) = (‖Y‖ ^ 3)⁻¹ := by
    rw [zpow_neg, show (3:ℤ) = ((3:ℕ):ℤ) by norm_num, zpow_natCast]
  calc c * ‖diagonalKernel ψ Y - diagonalKernel ψ (Y - Z)‖
      ≤ c * (8 * C * ‖Y‖ ^ (-3:ℤ) * ‖Z‖) := mul_le_mul_of_nonneg_left hm hc
    _ = t * ((c * (8 * C * V)) / (‖Y‖ ^ 2 * V)) := by
        rw [hz3, hZ]; field_simp
    _ ≤ t ^ ((a : ℝ)⁻¹) * ((2 : ℝ) ^ (a ^ 3) / (‖Y‖ ^ 2 * V)) := by
        gcongr

lemma z03_size (ψ : SchwartzMap ℝ ℂ) (C c V : ℝ) (a : ℕ) (hc : 0 ≤ c)
    (hV : 0 < V) (hcCV : c * (C * V) ≤ (2 : ℝ) ^ (a ^ 3))
    (hder : ∀ y : Plane, y ≠ 0 → DifferentiableAt ℝ (diagonalKernel ψ) y ∧
        ‖diagonalKernel ψ y‖ ≤ C * ‖y‖ ^ (-2 : ℤ) ∧ ‖fderiv ℝ (diagonalKernel ψ) y‖ ≤ C * ‖y‖ ^ (-3 : ℤ))
    (Y : Plane) :
    ‖(c : ℂ) * diagonalKernel0 ψ Y‖ ≤ (2 : ℝ) ^ (a ^ 3) / (‖Y‖ ^ 2 * V) := by
  rcases eq_or_ne Y 0 with rfl | hY
  · simp [diagonalKernel0]
  have hY' : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have h0 : diagonalKernel0 ψ Y = diagonalKernel ψ Y := by simp [diagonalKernel0, hY]
  rw [h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  have h2 : ‖Y‖ ^ (-2:ℤ) = (‖Y‖ ^ 2)⁻¹ := by
    rw [zpow_neg, show (2:ℤ) = ((2:ℕ):ℤ) by norm_num, zpow_natCast]
  calc c * ‖diagonalKernel ψ Y‖ ≤ c * (C * ‖Y‖ ^ (-2:ℤ)) :=
        mul_le_mul_of_nonneg_left (hder Y hY).2.1 hc
    _ = (c * (C * V)) / (‖Y‖ ^ 2 * V) := by rw [h2]; field_simp
    _ ≤ _ := by gcongr

/-- For each `a ≥ 4` some positive multiple
    `K x y = c · k₀(x-y)` of the reset diagonal kernel satisfies every field of upstream
    `IsTwoSidedKernel a K` (with `C_K a = 2^(a^3)`, `vol x y = |B(x, |x-y|)|`) and the
    hypothesis `hT` of `two_sided_metric_carleson` with `C_Ts a = 2^(a^3)`.  The kernel bounds
    come from `diagonal_kernel_estimates` and `diagonal_uniform_radial_truncations`, after
    normalizing the kernel by a positive scalar. -/
theorem diagonal_kernel_two_sided_metric_data (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ)
    (a : ℕ) (ha : 4 ≤ a) : ∃ c : ℝ, 0 < c ∧
    let K : Plane → Plane → ℂ := fun x y ↦ (c : ℂ) * diagonalKernel0 ψ (x - y)
    Measurable (fun p : Plane × Plane ↦ K p.1 p.2) ∧
    (∀ x y : Plane, ‖K x y‖ ≤ (2 : ℝ) ^ (a ^ 3) / (volume (ball x (dist x y))).toReal) ∧
    (∀ x y y' : Plane, 2 * dist y y' ≤ dist x y →
      ‖K x y - K x y'‖ ≤ (dist y y' / dist x y) ^ ((a : ℝ)⁻¹) *
        ((2 : ℝ) ^ (a ^ 3) / (volume (ball x (dist x y))).toReal)) ∧
    (∀ x x' y : Plane, 2 * dist x x' ≤ dist x y →
      ‖K x y - K x' y‖ₑ ≤ (edist x x' / edist x y) ^ ((a : ℝ)⁻¹) *
        (((2 : ℝ≥0∞) ^ (a ^ 3)) / volume (ball x (dist x y)))) ∧
    ∀ r > 0, ∀ f : Plane → ℂ, BoundedFiniteSupport f →
      AEStronglyMeasurable (fun x ↦ ∫ y in (ball x r)ᶜ, K x y * f y) volume ∧
      eLpNorm (fun x ↦ ∫ y in (ball x r)ᶜ, K x y * f y) 2 volume ≤
        (2 : ℝ≥0∞) ^ (a ^ 3) * eLpNorm f 2 volume := by
  obtain ⟨C, hC, hder, -, -⟩ := diagonal_kernel_estimates ψ hψ
  obtain ⟨C₂, hC₂, htr⟩ := diagonal_uniform_radial_truncations.2 ψ hψ
  set V : ℝ := volume.real (ball (0 : Plane) 1) with hVdef
  have hV : 0 < V := z03_V_pos
  set c : ℝ := (9 * C * V + C₂ + 1)⁻¹ with hcdef
  have hden : 0 < 9 * C * V + C₂ + 1 := by positivity
  have hc : 0 < c := inv_pos.mpr hden
  have h2a : (1 : ℝ) ≤ 2 ^ (a ^ 3) := one_le_pow₀ (by norm_num)
  have hcx : ∀ u : ℝ, 0 ≤ u → u ≤ 9 * C * V + C₂ + 1 → c * u ≤ (2 : ℝ) ^ (a ^ 3) := by
    intro u hu hu'
    refine le_trans ?_ h2a
    rw [hcdef, inv_mul_le_iff₀ hden, mul_one]; exact hu'
  have hc8 : c * (8 * C * V) ≤ (2 : ℝ) ^ (a ^ 3) := hcx _ (by positivity) (by nlinarith)
  have hc1 : c * (C * V) ≤ (2 : ℝ) ^ (a ^ 3) := hcx _ (by positivity) (by nlinarith)
  have hc2 : c * C₂ ≤ (2 : ℝ) ^ (a ^ 3) := hcx _ hC₂.le (by nlinarith)
  have hvolr : ∀ x y : Plane, (volume (ball x (dist x y))).toReal = ‖x - y‖ ^ 2 * V := by
    intro x y
    rw [z03_vol x _ dist_nonneg, ENNReal.toReal_ofReal (by positivity), dist_eq_norm]
  refine ⟨c, hc, ?_⟩
  intro K
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_const.mul ((z03_dk0_meas ψ hψ).comp (measurable_fst.sub measurable_snd))
  · intro x y
    rw [hvolr]
    exact z03_size ψ C c V a hc.le hV hc1 hder (x - y)
  · intro x y y' h
    rw [hvolr]
    have := z03_holder ψ C c V a ha hC.le hc.le hV hc8 hder (x - y) (y' - y)
      (by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y' y]; exact h)
    rw [show x - y - (y' - y) = x - y' by abel] at this
    rw [dist_eq_norm y y', norm_sub_rev y y', dist_eq_norm x y]
    exact this
  · intro x x' y h
    have hR := z03_holder ψ C c V a ha hC.le hc.le hV hc8 hder (x - y) (x - x')
      (by rw [← dist_eq_norm, ← dist_eq_norm]; exact h)
    rw [show x - y - (x - x') = x' - y by abel] at hR
    rcases eq_or_ne x y with rfl | hxy
    · have : x = x' := by
        have : dist x x' ≤ 0 := by simp at h; linarith [dist_nonneg (x := x) (y := x')]
        exact dist_le_zero.mp this
      subst this; simp
    have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [← ofReal_norm, edist_dist, edist_dist, z03_vol x _ dist_nonneg, dist_eq_norm x x',
      dist_eq_norm x y,
      ← ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      show (2 : ℝ≥0∞) ^ (a ^ 3) = ENNReal.ofReal ((2 : ℝ) ^ (a ^ 3)) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hR
  · intro r hr f hf
    obtain ⟨hm, hL⟩ := htr r hr f hf
    have heq : (fun x ↦ ∫ y in (ball x r)ᶜ, K x y * f y) =
        (c : ℂ) • truncatedConvolution (diagonalKernel0 ψ) r f := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold truncatedConvolution
      rw [ ← integral_const_mul]
      congr 1; funext y; simp only [K]; ring
    rw [heq]
    refine ⟨hm.const_smul _, ?_⟩
    rw [eLpNorm_const_smul]
    calc ‖(c : ℂ)‖ₑ * eLpNorm (truncatedConvolution (diagonalKernel0 ψ) r f) 2 volume
        ≤ ENNReal.ofReal c * (ENNReal.ofReal C₂ * eLpNorm f 2 volume) := by
          gcongr
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le]
      _ = ENNReal.ofReal (c * C₂) * eLpNorm f 2 volume := by
          rw [ENNReal.ofReal_mul hc.le, mul_assoc]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (a ^ 3)) * eLpNorm f 2 volume := by gcongr
      _ = _ := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num

/-! ## Scalar bounds for the linear-modulation maximal operator -/

lemma z03_cont_xi (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (f : Plane → ℂ) (hf : Integrable f)
    (x : Plane) : Continuous (fun ξ : Plane => linearModulatedDiagonal ψ ξ f x) := by
  obtain ⟨M, hM0, hM⟩ := z03_dk0_bound ψ
  unfold linearModulatedDiagonal
  refine continuous_of_dominated (bound := fun y => M * ‖f (x - y)‖) (fun ξ => ?_)
    (fun ξ => ae_of_all _ fun y => ?_) ((hf.comp_sub_left x).norm.const_mul M)
    (ae_of_all _ fun y => ?_)
  · exact (z03_integrand_int ψ hψ ξ f hf x).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_character, mul_one]
    exact mul_le_mul_of_nonneg_right (hM y).1 (norm_nonneg _)
  · unfold character; fun_prop

lemma z03_point_eta (ξ : Plane) : point (ξ 0) (ξ 1) = ξ := by
  ext i; fin_cases i <;> simp [point]

lemma z03_le_T (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (f : Plane → ℂ) (hf : Integrable f)
    (x : Plane) (ξ : Plane) : ‖linearModulatedDiagonal ψ ξ f x‖ₑ ≤ z03T ψ f x := by
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have hcont : Continuous fun p : ℝ × ℝ => point p.1 p.2 := by
    unfold point
    exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  rw [← z03_point_eta ξ]
  refine hd.induction_on (p := fun p : ℝ × ℝ =>
    ‖linearModulatedDiagonal ψ (point p.1 p.2) f x‖ₑ ≤ z03T ψ f x) ((ξ 0), (ξ 1)) ?_ ?_
  · exact isClosed_le (continuous_enorm.comp ((z03_cont_xi ψ hψ f hf x).comp hcont))
      continuous_const
  · rintro ⟨u, v⟩
    refine le_trans (le_of_eq ?_) (le_iSup _ (![u, v] : Fin 2 → ℚ))
    simp [ratVec]

lemma z03_meas_L (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (ξ : Plane) (f : Plane → ℂ)
    (hf : Measurable f) : Measurable (linearModulatedDiagonal ψ ξ f) := by
  unfold linearModulatedDiagonal
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  refine Measurable.stronglyMeasurable ?_
  have h1 : Measurable fun p : Plane × Plane => diagonalKernel ψ p.2 :=
    (z03_dk_meas ψ hψ).comp measurable_snd
  have h2 : Measurable fun p : Plane × Plane => character (ξ 0 * p.2 0 + ξ 1 * p.2 1) := by
    unfold character; fun_prop
  have h3 : Measurable fun p : Plane × Plane => f (p.1 - p.2) :=
    hf.comp (measurable_fst.sub measurable_snd)
  exact (h1.mul h2).mul h3

lemma z03_T_meas (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (f : Plane → ℂ) (hf : Measurable f) :
    Measurable (z03T ψ f) := by
  unfold z03T
  exact Measurable.iSup fun ξ => (z03_meas_L ψ hψ _ f hf).enorm

lemma z03_sublinear (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) :
    RectangleFourierSum.Internal.Maximal.SublinearOn (d := 2) (z03T ψ) := by
  refine ⟨fun f hf => (z03_T_meas ψ hψ f hf.1).aemeasurable,
    fun c f hf => ae_of_all _ fun x => ?_, fun f g hf hg => ae_of_all _ fun x => ?_⟩
  · unfold z03T
    rw [ENNReal.mul_iSup]
    congr 1; funext ξ
    have : linearModulatedDiagonal ψ (ratVec ξ) (fun y => (c : ℂ) * f y) x =
        (c : ℂ) * linearModulatedDiagonal ψ (ratVec ξ) f x := by
      unfold linearModulatedDiagonal
      rw [← integral_const_mul]; congr 1; funext y; ring
    rw [this, enorm_mul]
    congr 1
    rw [← ofReal_norm]; simp
  · have hfi := RectangleFourierSum.Internal.Maximal.j02_bfs_integrable f hf
    have hgi := RectangleFourierSum.Internal.Maximal.j02_bfs_integrable g hg
    unfold z03T
    refine iSup_le fun ξ => ?_
    have : linearModulatedDiagonal ψ (ratVec ξ) (f + g) x =
        linearModulatedDiagonal ψ (ratVec ξ) f x + linearModulatedDiagonal ψ (ratVec ξ) g x := by
      unfold linearModulatedDiagonal
      rw [← integral_add (z03_integrand_int ψ hψ _ f hfi x) (z03_integrand_int ψ hψ _ g hgi x)]
      congr 1; funext y; simp only [Pi.add_apply]; ring
    rw [this]
    exact (enorm_add_le _ _).trans (add_le_add (le_iSup (fun ξ =>
      ‖linearModulatedDiagonal ψ (ratVec ξ) f x‖ₑ) ξ) (le_iSup (fun ξ =>
      ‖linearModulatedDiagonal ψ (ratVec ξ) g x‖ₑ) ξ))

lemma z03_upstream (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 1 < q → q ≤ 2 → ∃ A : ℝ, 0 ≤ A ∧
      ∀ (F G : Set Plane) (f : Plane → ℂ), MeasurableSet F → MeasurableSet G → Measurable f →
        volume F < ∞ → (∀ x, ‖f x‖ ≤ F.indicator 1 x) →
        ∫⁻ x in G, ENNReal.ofReal c * z03T ψ f x ≤
          ENNReal.ofReal A * volume G ^ (1 - 1 / q) * volume F ^ (1 / q) := by
  obtain ⟨a, ha, ⟨-, -, -, -, -, hdbl⟩, ⟨-, -, -, -, hosc, hmono, hle, hge, hcov⟩, hcanc⟩ :=
    euclidean_linear_phase_metric_instances
  obtain ⟨c, hc, hKm, hK1, hK2, hK3, hT⟩ := diagonal_kernel_two_sided_metric_data ψ hψ a ha
  let := z03DM a hdbl
  let := z03CF a hosc hmono hle hge hcov
  have : IsCancellative Plane (defaultτ a) := by
    constructor
    intro x r φ hr h1 h2 f g
    have := hcanc x r φ hr h1 h2 f g
    have he : edist_{x, r} f g = ENNReal.ofReal (phaseDist r f g) := edist_dist _ _
    rw [he]
    convert this using 3
    all_goals rfl
  have hCK : ((C_K (a : ℝ) : ℝ≥0) : ℝ) = (2 : ℝ) ^ (a ^ 3) := by
    simp only [C_K, NNReal.coe_rpow, NNReal.coe_ofNat]
    rw [show (a : ℝ) ^ 3 = ((a ^ 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hCKe : ((C_K (a : ℝ) : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (a ^ 3) := by
    rw [← ENNReal.ofReal_coe_nnreal, hCK]; norm_num
  set K : Plane → Plane → ℂ := fun x y ↦ (c : ℂ) * diagonalKernel0 ψ (x - y) with hKdef
  have : IsTwoSidedKernel a K :=
    { measurable_K := hKm
      norm_K_le_vol_inv := fun x y => by rw [hCK]; exact hK1 x y
      norm_K_sub_le := fun {x y y'} h => by rw [hCK]; exact hK2 x y y' h
      enorm_K_sub_le' := fun {x x' y} h => by rw [hCKe]; exact hK3 x x' y h }
  have hT' : ∀ r > 0, HasBoundedStrongType (czOperator K r) 2 2 volume volume (C_Ts a) := by
    intro r hr g hg
    have h := hT r hr g ⟨hg.memLp_top, hg.measure_support_lt⟩
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp [C_Ts]
  have hpt : ∀ g : Plane → ℂ, Integrable g → ∀ x,
      ENNReal.ofReal c * z03T ψ g x ≤ carlesonOperator K g x := by
    intro g hg x
    unfold z03T
    rw [ENNReal.mul_iSup]
    refine iSup_le fun ξ => ?_
    refine (mul_le_mul_right (z03_T_le_trunc ψ hψ g hg x ξ) _).trans ?_
    refine le_trans ?_ (le_iSup _ (-ξ : Fin 2 → ℚ))
    unfold linearizedCarlesonOperator carlesonOperatorIntegrand
    simp only [ENNReal.mul_iSup]
    gcongr with R₁ R₂ h1 h2
    refine le_of_eq ?_
    have hI : (∫ y in Annulus.oo x R₁ R₂, K x y * g y * Complex.exp (Complex.I * ↑(linearPhase (-ξ) y))) =
        (c : ℂ) * ∫ y in Annulus.oo x R₁ R₂,
          diagonalKernel0 ψ (x - y) * g y * Complex.exp (Complex.I * ↑(linearPhase (-ξ) y)) := by
      rw [← integral_const_mul]; congr 1; funext y; simp only [hKdef]; ring
    show _ = ‖∫ y in Annulus.oo x R₁ R₂, K x y * g y * Complex.exp (Complex.I * ↑(linearPhase (-ξ) y))‖ₑ
    rw [hI, enorm_mul]; congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine ⟨c, hc, fun q hq1 hq2 => ?_⟩
  have hq0 : 0 < q := by linarith
  have hqi : 0 < 1 - q⁻¹ := by
    rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hq1
  set qN : ℝ≥0 := q.toNNReal with hqN
  have hqNc : (qN : ℝ) = q := Real.coe_toNNReal _ hq0.le
  set q'N : ℝ≥0 := ((1 - q⁻¹)⁻¹).toNNReal with hq'N
  have hq'Nc : (q'N : ℝ) = (1 - q⁻¹)⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hqi).le
  have hHC : qN.HolderConjugate q'N := by
    rw [NNReal.holderConjugate_iff]
    refine ⟨by rw [← NNReal.coe_lt_coe, hqNc]; exact_mod_cast hq1, ?_⟩
    ext
    simp only [NNReal.coe_add, NNReal.coe_inv, hqNc, hq'Nc, NNReal.coe_one, inv_inv]
    ring
  refine ⟨C10_0_1 a qN, NNReal.coe_nonneg _, fun F G f hF hG hfm hFfin hf => ?_⟩
  have hint : Integrable f := by
    refine Integrable.mono' ((integrableOn_const (C := (1:ℝ)) hFfin.ne).integrable_indicator hF)
      hfm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    show ‖f x‖ ≤ F.indicator (fun _ => (1:ℝ)) x
    exact hf x
  calc ∫⁻ x in G, ENNReal.ofReal c * z03T ψ f x ≤ ∫⁻ x in G, carlesonOperator K f x :=
        lintegral_mono fun x => hpt f hint x
    _ ≤ (C10_0_1 a qN : ℝ≥0∞) * volume G ^ ((q'N : ℝ))⁻¹ * volume F ^ ((qN : ℝ))⁻¹ :=
        two_sided_metric_carleson ha ⟨by rw [← NNReal.coe_lt_coe, hqNc]; exact_mod_cast hq1,
          by rw [← NNReal.coe_le_coe, hqNc]; exact_mod_cast hq2⟩ hHC hF hG hT' hfm hf
    _ = _ := by
        rw [ENNReal.ofReal_coe_nnreal]
        congr 2
        · rw [hq'Nc, inv_inv, one_div]
        · rw [hqNc, one_div]

lemma z03_rw (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (c : ℝ) (hc : 0 < c) (q A : ℝ) (hq : 1 < q)
    (hA : ∀ (F G : Set Plane) (f : Plane → ℂ), MeasurableSet F → MeasurableSet G → Measurable f →
        volume F < ∞ → (∀ x, ‖f x‖ ≤ F.indicator 1 x) →
        ∫⁻ x in G, ENNReal.ofReal c * z03T ψ f x ≤
          ENNReal.ofReal A * volume G ^ (1 - 1 / q) * volume F ^ (1 / q)) :
    RectangleFourierSum.Internal.Maximal.RestrictedWeak (d := 2) (z03T ψ) q (A / c) := by
  intro E h hE hEf hh hdom
  have hind : ∀ x, ‖h x‖ ≤ E.indicator 1 x := by
    intro x; have := hdom x
    by_cases hx : x ∈ E <;> simp_all
  refine RectangleFourierSum.Internal.Maximal.j01_weak_le_of_P volume hq
    (z03_T_meas ψ hψ h hh).aemeasurable fun G hG hGf => ?_
  have h1 := hA E G h hE hG hh hEf hind
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [ENNReal.ofReal_div_of_pos hc]
  calc ∫⁻ x in G, z03T ψ h x
      = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ∫⁻ x in G, z03T ψ h x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal A * volume G ^ (1 - 1 / q) * volume E ^ (1 / q)) := by
        gcongr
    _ = _ := by rw [ENNReal.div_eq_inv_mul]; ring

/-! ## The diagonal square estimate -/

/-- The band-`ℓ` diagonal maximal operator `T^{(ℓ)}_diag` of the multiscale diagonal bound:
    conjugation of `diagonalMaximal` by the parabolic dilation. -/
def bandDiagonalMaximal (ψ : SchwartzMap ℝ ℂ) (ell : ℤ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  diagonalMaximal ψ (fun u ↦ f (parabolicDilation (-ell) u)) (parabolicDilation ell x)

/-- The unmodulated diagonal convolution operator, used as `T₀` in `modulated_bounds_for_rubio_weights`. -/
def z04T0 (ψ : SchwartzMap ℝ ℂ) (g : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ y, diagonalKernel0 ψ (x - y) * g y

lemma z04_modMax_eq (ψ : SchwartzMap ℝ ℂ) (Ξ : Finset Plane) (g : Plane → ℂ) (x : Plane) :
    modMax (z04T0 ψ) Ξ g x = finiteModulationMaximal ψ Ξ g x := by
  unfold modMax finiteModulationMaximal
  refine iSup_congr fun ξ => iSup_congr fun _ => ?_
  congr 2
  unfold z04T0 linearModulatedDiagonal
  rw [← integral_const_mul]
  conv_lhs => rw [← integral_sub_left_eq_self (μ := volume) _ x]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : Plane)] with y hy
  simp only [sub_sub_cancel, diagonalKernel0, ite_eq_right hy]
  have : character (dot ξ x) * character (-dot ξ (x - y)) =
      character (ξ 0 * y 0 + ξ 1 * y 1) := by
    rw [character_mul]; congr 1; simp [dot, Fin.sum_univ_two]; ring
  rw [← this]; ring

lemma z04_cz (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) : ∃ A, CZKernel (diagonalKernel0 ψ) A := by
  obtain ⟨C, -, hder, -, hL2⟩ := diagonal_kernel_estimates ψ hψ
  obtain ⟨-, -, hder0, -⟩ := z02_dk0_hyps ψ C hder hL2
  refine ⟨C, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hder0 z hz
  refine ⟨h1, ?_, ?_⟩
  · convert h2 using 3
  · convert h3 using 3; norm_num

lemma z04_test_bfs {g : Plane → ℂ} (hg : TestFn g) :
    RectangleFourierSum.Internal.Maximal.BoundedFiniteSupport (d := 2) g := by
  obtain ⟨hm, hcs, M, hM⟩ := hg
  exact ⟨hm, ⟨M, hM⟩, (measure_mono (subset_tsupport g)).trans_lt hcs.isCompact.measure_lt_top⟩

lemma z04_int (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (g : Plane → ℂ) (hg : Integrable g)
    (x : Plane) : Integrable (fun y => diagonalKernel0 ψ (x - y) * g y) := by
  obtain ⟨M, hM0, hM⟩ := z03_dk0_bound ψ
  refine hg.bdd_mul (c := M) ?_ (ae_of_all _ fun y => (hM _).2)
  exact ((z03_dk0_meas ψ hψ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable

lemma z04_lin (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) : LinearOnTest (z04T0 ψ) := by
  intro f g c hf hg
  have hfi := RectangleFourierSum.Internal.Maximal.j02_bfs_integrable f (z04_test_bfs hf)
  have hgi := RectangleFourierSum.Internal.Maximal.j02_bfs_integrable g (z04_test_bfs hg)
  refine ae_of_all _ fun x => ?_
  simp only [z04T0]
  rw [← integral_const_mul, ← integral_add (z04_int ψ hψ f hfi x)
    ((z04_int ψ hψ g hgi x).const_mul c)]
  congr 1; funext y; ring

lemma z04_rep (ψ : SchwartzMap ℝ ℂ) : OffSupportRep (z04T0 ψ) (diagonalKernel0 ψ) :=
  fun _ _ => ae_of_all _ fun _ _ => rfl

lemma z04_bfs_bound (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (r : ℝ) (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C > 0, ∀ g : Plane → ℂ, RectangleFourierSum.Internal.Maximal.BoundedFiniteSupport (d := 2) g →
      nonnegativeLpNorm volume r (z03T ψ g) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r) volume := by
  obtain ⟨c, hc, hup⟩ := z03_upstream ψ hψ
  set q₀ := (1 + r) / 2 with hq₀
  set q₁ := (r + 2) / 2 with hq₁
  obtain ⟨A₀, hA₀, h₀⟩ := hup q₀ (by linarith) (by linarith)
  obtain ⟨A₁, hA₁, h₁⟩ := hup q₁ (by linarith) (by linarith)
  have hR₀ := z03_rw ψ hψ c hc q₀ A₀ (by linarith) h₀
  have hR₁ := z03_rw ψ hψ c hc q₁ A₁ (by linarith) h₁
  obtain ⟨C, hC, hJ⟩ := RectangleFourierSum.Internal.Maximal.restricted_weak_interpolation_proof r q₀ q₁
    (by linarith) (by linarith) (by linarith)
  have hB := hJ 2 (z03T ψ) (A₀ / c) (A₁ / c) (z03_sublinear ψ hψ) (by positivity) (by positivity)
    hR₀ hR₁
  exact ⟨C * (A₀ / c + A₁ / c) + 1, by positivity, fun g hg => (hB g hg).trans (by gcongr; linarith)⟩

lemma z04_weak (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (r : ℝ) (hr : r ∈ Ioo (1:ℝ) 2) :
    ∃ B : ℝ, ∀ Ξ : Finset Plane, WeakTypeTest r B (modMax (z04T0 ψ) Ξ) := by
  obtain ⟨C, hC, hb⟩ := z04_bfs_bound ψ hψ r hr.1 hr.2
  refine ⟨C, fun Ξ g hg a ha => ?_⟩
  have hbfs := z04_test_bfs hg
  have hgi := RectangleFourierSum.Internal.Maximal.j02_bfs_integrable g hbfs
  set F := z03T ψ g with hF
  have hle : ∀ x, modMax (z04T0 ψ) Ξ g x ≤ F x := fun x => by
    rw [z04_modMax_eq]; unfold finiteModulationMaximal
    exact iSup₂_le fun ξ _ => by rw [ofReal_norm]; exact z03_le_T ψ hψ g hgi x ξ
  have hr0 : 0 < r := by linarith [hr.1]
  have hsub : {x | ENNReal.ofReal a < modMax (z04T0 ψ) Ξ g x} ⊆
      {x | ENNReal.ofReal a ^ r ≤ F x ^ r} := fun x hx =>
    ENNReal.rpow_le_rpow ((le_of_lt hx).trans (hle x)) hr0.le
  have hcheb : ENNReal.ofReal a ^ r * volume {x | ENNReal.ofReal a ^ r ≤ F x ^ r} ≤
      ∫⁻ x, F x ^ r :=
    mul_meas_ge_le_lintegral₀ ((z03_T_meas ψ hψ g hbfs.1).pow_const r).aemeasurable _
  have hN := hb g hbfs
  have hI : ∫⁻ x, F x ^ r ≤ (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r) volume) ^ r := by
    unfold nonnegativeLpNorm at hN
    calc ∫⁻ x, F x ^ r = ((∫⁻ x, F x ^ r) ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow hN hr0.le
  have hapos : ENNReal.ofReal a ^ r ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ha) ENNReal.ofReal_ne_top).ne'
  have haTop : ENNReal.ofReal a ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top
  calc volume {x | ENNReal.ofReal a < modMax (z04T0 ψ) Ξ g x}
      ≤ volume {x | ENNReal.ofReal a ^ r ≤ F x ^ r} := measure_mono hsub
    _ ≤ (∫⁻ x, F x ^ r) / ENNReal.ofReal a ^ r := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hapos) (Or.inl haTop), mul_comm]; exact hcheb
    _ ≤ (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r) volume) ^ r / ENNReal.ofReal a ^ r := by
        gcongr
    _ = _ := by rw [ENNReal.div_rpow_of_nonneg _ _ hr0.le]

lemma z04_sq (X Y c : ℝ≥0∞) (h : X ^ (1/2:ℝ) ≤ c * Y ^ (1/2:ℝ)) : X ≤ c ^ (2:ℝ) * Y := by
  have := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (1/2:ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at this

lemma z04_fmm_meas (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (S : Finset Plane) (g : Plane → ℂ)
    (hg : Measurable g) : Measurable (finiteModulationMaximal ψ S g) := by
  unfold finiteModulationMaximal
  have := Measurable.biSup (S : Set Plane) S.countable_toSet
    (fun ξ _ => (z03_meas_L ψ hψ ξ g hg).norm.ennreal_ofReal)
  simpa using this

/-- Ball truncations converge under each linear modulated diagonal operator. -/
private lemma linearModulatedDiagonal_tendsto_ball_indicator
    (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (g : Plane → ℂ) (hgi : Integrable g) :
    ∀ ξ x, Tendsto (fun n : ℕ =>
      linearModulatedDiagonal ψ ξ ((ball (0 : Plane) n).indicator g) x) atTop
      (𝓝 (linearModulatedDiagonal ψ ξ g x)) := by
  obtain ⟨K, hK0, hK⟩ := z03_dk0_bound ψ
  set gn : ℕ → Plane → ℂ := fun n => (ball (0 : Plane) n).indicator g with hgn
  have hgni : ∀ n, Integrable (gn n) := fun n => hgi.indicator measurableSet_ball
  intro ξ x
  unfold linearModulatedDiagonal
  refine tendsto_integral_of_dominated_convergence (fun y => K * ‖g (x - y)‖)
    (fun n => (z03_integrand_int ψ hψ ξ _ (hgni n) x).aestronglyMeasurable)
    ((hgi.comp_sub_left x).norm.const_mul K) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => ?_)
  · rw [norm_mul, norm_mul, norm_character, mul_one]
    refine mul_le_mul (hK y).1 ?_ (norm_nonneg _) hK0
    exact norm_indicator_le_norm_self _ _
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x - y‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hx : x - y ∈ Metric.ball (0 : Plane) n := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hN (by exact_mod_cast hn)
    rw [Set.indicator_of_mem hx]

/-- A finite modulation supremum is bounded by the liminf of convergent approximations. -/
private lemma finiteModulationMaximal_le_liminf
    (ψ : SchwartzMap ℝ ℂ) (Ξ : Finset Plane) (g : Plane → ℂ) (gn : ℕ → Plane → ℂ)
    (hlim : ∀ ξ x, Tendsto (fun n => linearModulatedDiagonal ψ ξ (gn n) x) atTop
      (𝓝 (linearModulatedDiagonal ψ ξ g x))) :
    ∀ x, finiteModulationMaximal ψ Ξ g x ≤
      liminf (fun n => finiteModulationMaximal ψ Ξ (gn n) x) atTop := by
  intro x
  unfold finiteModulationMaximal
  refine iSup₂_le fun ξ hξ => ?_
  rw [ofReal_norm]
  have ht : Tendsto (fun n => ‖linearModulatedDiagonal ψ ξ (gn n) x‖ₑ) atTop
      (𝓝 ‖linearModulatedDiagonal ψ ξ g x‖ₑ) := (continuous_enorm.tendsto _).comp (hlim ξ x)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [← ofReal_norm]
  exact le_iSup₂ (f := fun ξ _ => ENNReal.ofReal ‖linearModulatedDiagonal ψ ξ (gn n) x‖) ξ hξ

lemma z04_ext (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (w : Plane → ℝ) (hwm : Measurable w) (C : ℝ)
    (H : ∀ (Ξ : Finset Plane) (f : Plane → ℂ), TestFn f →
      weightedNorm w 2 (modMax (z04T0 ψ) Ξ f) ≤
        ENNReal.ofReal C * weightedNorm w 2 (fun x ↦ ENNReal.ofReal ‖f x‖))
    (Ξ : Finset Plane) (g : Plane → ℂ) (hg : Continuous g) (hgi : Integrable g) (M : ℝ)
    (hM : ∀ x, ‖g x‖ ≤ M) :
    ∫⁻ x, finiteModulationMaximal ψ Ξ g x ^ (2:ℝ) * ENNReal.ofReal (w x) ≤
      ENNReal.ofReal C ^ (2:ℝ) * ∫⁻ x, ENNReal.ofReal ‖g x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) := by
  set gn : ℕ → Plane → ℂ := fun n => (ball (0:Plane) n).indicator g with hgn
  have hgnT : ∀ n, TestFn (gn n) := fun n => by
    refine ⟨hg.measurable.indicator measurableSet_ball,
      HasCompactSupport.intro (isCompact_closedBall (0:Plane) n) fun x hx => ?_,
      M, fun x => (norm_indicator_le_norm_self _ _).trans (hM x)⟩
    have : x ∉ ball (0:Plane) n := fun h => hx (ball_subset_closedBall h)
    simp [hgn, this]
  have hlim := linearModulatedDiagonal_tendsto_ball_indicator ψ hψ g hgi
  have hpt0 := finiteModulationMaximal_le_liminf ψ Ξ g gn hlim
  have hpt : ∀ x, finiteModulationMaximal ψ Ξ g x ^ (2:ℝ) * ENNReal.ofReal (w x) ≤
      liminf (fun n => finiteModulationMaximal ψ Ξ (gn n) x ^ (2:ℝ) * ENNReal.ofReal (w x))
        atTop := by
    intro x
    have hmono : Monotone fun t : ℝ≥0∞ => t ^ (2:ℝ) * ENNReal.ofReal (w x) :=
      fun a b hab => mul_le_mul_left (ENNReal.rpow_le_rpow hab (by norm_num)) _
    have hc : Continuous fun t : ℝ≥0∞ => t ^ (2:ℝ) * ENNReal.ofReal (w x) :=
      (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp
        (ENNReal.continuous_rpow_const)
    have := hmono.map_liminf_of_continuousAt (F := atTop)
      (fun n => finiteModulationMaximal ψ Ξ (gn n) x) hc.continuousAt
    refine (hmono (hpt0 x)).trans (le_of_eq ?_)
    exact this
  have hbound : ∀ n, ∫⁻ x, finiteModulationMaximal ψ Ξ (gn n) x ^ (2:ℝ) * ENNReal.ofReal (w x) ≤
      ENNReal.ofReal C ^ (2:ℝ) * ∫⁻ x, ENNReal.ofReal ‖g x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) := by
    intro n
    have h1 := H Ξ (gn n) (hgnT n)
    simp only [weightedNorm, z04_modMax_eq] at h1
    refine (z04_sq _ _ _ h1).trans (mul_le_mul_right (lintegral_mono fun x => mul_le_mul_left
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (norm_indicator_le_norm_self _ _))
        (by norm_num)) _) _)
  calc ∫⁻ x, finiteModulationMaximal ψ Ξ g x ^ (2:ℝ) * ENNReal.ofReal (w x)
      ≤ ∫⁻ x, liminf (fun n => finiteModulationMaximal ψ Ξ (gn n) x ^ (2:ℝ) *
          ENNReal.ofReal (w x)) atTop := lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ x, finiteModulationMaximal ψ Ξ (gn n) x ^ (2:ℝ) *
          ENNReal.ofReal (w x)) atTop :=
        lintegral_liminf_le' fun n =>
          (((z04_fmm_meas ψ hψ Ξ _ (hgnT n).1).pow_const (2:ℝ)).mul hwm.ennreal_ofReal).aemeasurable
    _ ≤ _ := Filter.liminf_le_of_frequently_le (Frequently.of_forall hbound)
          (by isBoundedDefault)

/-! ### Parabolic changes of variables -/

lemma z04_dil_eq (ℓ : ℤ) : parabolicDilation ℓ = ⇑(w09_lin ℓ) :=
  funext fun u => (w09_lin_apply ℓ u).symm

lemma z04_dil_cont (ℓ : ℤ) : Continuous (parabolicDilation ℓ) := by
  rw [z04_dil_eq]; exact LinearMap.continuous_of_finiteDimensional _

lemma z04_dil_meas (ℓ : ℤ) : Measurable (parabolicDilation ℓ) := (z04_dil_cont ℓ).measurable

lemma z04_dil_inv (ℓ : ℤ) (x : Plane) :
    parabolicDilation (-ℓ) (parabolicDilation ℓ x) = x := by
  have h1 : pow2 (-ℓ) * pow2 ℓ = 1 := by
    unfold pow2; rw [← zpow_add₀ (by norm_num)]; simp
  have h2 : pow2 (-(2 * ℓ)) * pow2 (2 * ℓ) = 1 := by
    unfold pow2; rw [← zpow_add₀ (by norm_num)]; simp
  ext j
  fin_cases j <;> simp [parabolicDilation, point, ← mul_assoc, h1, h2]

lemma z04_dil_inv' (ℓ : ℤ) (x : Plane) :
    parabolicDilation ℓ (parabolicDilation (-ℓ) x) = x := by
  simpa using z04_dil_inv (-ℓ) x

/-- The parabolic dilation as a measurable equivalence. -/
def z04E (ℓ : ℤ) : Plane ≃ᵐ Plane where
  toFun := parabolicDilation ℓ
  invFun := parabolicDilation (-ℓ)
  left_inv x := z04_dil_inv ℓ x
  right_inv x := z04_dil_inv' ℓ x
  measurable_toFun := z04_dil_meas ℓ
  measurable_invFun := z04_dil_meas (-ℓ)

lemma z04_map (ℓ : ℤ) : Measure.map (parabolicDilation ℓ) (volume : Measure Plane) =
    ENNReal.ofReal (pow2 (-3*ℓ)) • volume := by
  have hdet : LinearMap.det (w09_lin ℓ) ≠ 0 := by rw [w09_lin_det]; exact (pow2_pos _).ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane) hdet
  rw [z04_dil_eq, hmap, w09_lin_det, w09_pow2_inv, abs_of_pos (pow2_pos _)]
  congr 3; ring

lemma z04_cov (ℓ : ℤ) (Φ : Plane → ℝ≥0∞) :
    ∫⁻ x, Φ (parabolicDilation ℓ x) = ENNReal.ofReal (pow2 (-3*ℓ)) * ∫⁻ y, Φ y := by
  have h := lintegral_map_equiv Φ (z04E ℓ) (μ := volume)
  have hm : Measure.map (z04E ℓ) volume = ENNReal.ofReal (pow2 (-3*ℓ)) • volume := z04_map ℓ
  rw [hm, lintegral_smul_measure] at h
  exact h.symm

lemma z04_qmp (ℓ : ℤ) : QuasiMeasurePreserving (parabolicDilation ℓ) volume volume := by
  refine ⟨z04_dil_meas ℓ, ?_⟩
  rw [z04_map]; exact Measure.smul_absolutelyContinuous

lemma z04_pow2_cancel (ℓ : ℤ) :
    ENNReal.ofReal (pow2 (-3*ℓ)) * ENNReal.ofReal (pow2 (-3*(-ℓ))) = 1 := by
  rw [← ENNReal.ofReal_mul (pow2_pos _).le, w09_pow2_mul, show -3*ℓ + -3*(-ℓ) = 0 by ring]
  simp [pow2]

lemma z04_band_cov (ℓ : ℤ) (w : Plane → ℝ) (F : Plane → ℝ≥0∞) (f : Plane → ℂ) (D : ℝ≥0∞)
    (h : ∫⁻ y, F y ^ (2:ℝ) * ENNReal.ofReal (w (parabolicDilation (-ℓ) y)) ≤
      D * ∫⁻ y, ENNReal.ofReal ‖f (parabolicDilation (-ℓ) y)‖ ^ (2:ℝ) *
        ENNReal.ofReal (w (parabolicDilation (-ℓ) y))) :
    ∫⁻ x, F (parabolicDilation ℓ x) ^ (2:ℝ) * ENNReal.ofReal (w x) ≤
      D * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) := by
  have e1 := z04_cov ℓ (fun y => F y ^ (2:ℝ) * ENNReal.ofReal (w (parabolicDilation (-ℓ) y)))
  simp only [z04_dil_inv] at e1
  have e2 := z04_cov (-ℓ) (fun x => ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (w x))
  rw [e1]; rw [e2] at h
  calc ENNReal.ofReal (pow2 (-3*ℓ)) *
        ∫⁻ y, F y ^ (2:ℝ) * ENNReal.ofReal (w (parabolicDilation (-ℓ) y))
      ≤ ENNReal.ofReal (pow2 (-3*ℓ)) * (D * (ENNReal.ofReal (pow2 (-3*(-ℓ))) *
          ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (w x))) := mul_le_mul_right h _
    _ = (ENNReal.ofReal (pow2 (-3*ℓ)) * ENNReal.ofReal (pow2 (-3*(-ℓ)))) * D *
          ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) := by ring
    _ = _ := by rw [z04_pow2_cancel, one_mul]

/-! ### Rubio weights under parabolic dilations -/

lemma z04_box_meas (a b : Plane) : MeasurableSet {z : Plane | ∀ i, z i ∈ Icc (a i) (b i)} := by
  have : {z : Plane | ∀ i, z i ∈ Icc (a i) (b i)} =
      ⋂ i : Fin 2, (fun z : Plane => z i) ⁻¹' Icc (a i) (b i) := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (by fun_prop)

lemma z04_cube_le_strong (v : Plane → ℝ) (y : Plane) : cubeMaximal v y ≤ strongMaximal v y := by
  unfold cubeMaximal strongMaximal
  refine iSup_le fun a => iSup_le fun h => iSup_le fun hh => iSup_le fun hy => ?_
  have hy0 := hy 0; have hy1 := hy 1
  rw [abs_le] at hy0 hy1
  refine le_iSup_of_le (point (a 0 - h) (a 1 - h)) (le_iSup_of_le (point (a 0 + h) (a 1 + h))
    (le_iSup_of_le ?_ (le_iSup_of_le ?_ (le_of_eq ?_))))
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · have hset : {z : Plane | ∀ i, |z i - a i| ≤ h} =
        {z : Plane | ∀ i, z i ∈ Icc ((point (a 0 - h) (a 1 - h)) i) ((point (a 0 + h) (a 1 + h)) i)} := by
      ext z
      show (∀ i : Fin 2, |z i - a i| ≤ h) ↔ (∀ i : Fin 2, z i ∈ Icc _ _)
      simp only [Fin.forall_fin_two, abs_le, mem_Icc, z01_point0, z01_point1]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hset]; congr 2; simp; ring

lemma z04_strong_comp (u : Plane → ℝ) (ℓ : ℤ) (y : Plane) :
    strongMaximal (fun z => u (parabolicDilation (-ℓ) z)) y ≤
      strongMaximal u (parabolicDilation (-ℓ) y) := by
  unfold strongMaximal
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hy => ?_
  set m := -ℓ with hm
  have hd0 : ∀ z : Plane, (parabolicDilation m z) 0 = pow2 m * z 0 := fun z => by
    simp [parabolicDilation]
  have hd1 : ∀ z : Plane, (parabolicDilation m z) 1 = pow2 (2*m) * z 1 := fun z => by
    simp [parabolicDilation]
  have hp0 := pow2_pos m
  have hp1 := pow2_pos (2*m)
  set a' := parabolicDilation m a with ha'
  set b' := parabolicDilation m b with hb'
  have hmem : ∀ z : Plane, (∀ i, z i ∈ Icc (a i) (b i)) ↔
      (∀ i, (parabolicDilation m z) i ∈ Icc (a' i) (b' i)) := by
    intro z
    simp only [Fin.forall_fin_two, mem_Icc, ha', hb', hd0, hd1]
    rw [mul_le_mul_iff_of_pos_left hp0, mul_le_mul_iff_of_pos_left hp0,
      mul_le_mul_iff_of_pos_left hp1, mul_le_mul_iff_of_pos_left hp1]
  set S := {z : Plane | ∀ i, z i ∈ Icc (a i) (b i)} with hS
  set S' := {z : Plane | ∀ i, z i ∈ Icc (a' i) (b' i)} with hS'
  have hind : (S.indicator fun z => ENNReal.ofReal |u (parabolicDilation m z)|) =
      fun z => S'.indicator (fun z => ENNReal.ofReal |u z|) (parabolicDilation m z) := by
    funext z
    by_cases hz : z ∈ S
    · have hz' : parabolicDilation m z ∈ S' := (hmem z).1 hz
      rw [indicator_of_mem hz, indicator_of_mem hz']
    · have hz' : parabolicDilation m z ∉ S' := fun h => hz ((hmem z).2 h)
      rw [indicator_of_notMem hz, indicator_of_notMem hz']
  have hint : ∫⁻ z in S, ENNReal.ofReal |u (parabolicDilation m z)| =
      ENNReal.ofReal (pow2 (-3*m)) * ∫⁻ z in S', ENNReal.ofReal |u z| := by
    rw [← lintegral_indicator (z04_box_meas a b), ← lintegral_indicator (z04_box_meas a' b'), hind,
      z04_cov m]
  have harea : (b' 0 - a' 0) * (b' 1 - a' 1) = pow2 (3*m) * ((b 0 - a 0) * (b 1 - a 1)) := by
    rw [ha', hb', hd0, hd0, hd1, hd1, show 3*m = m + 2*m by ring, ← w09_pow2_mul]; ring
  have hc0 : ENNReal.ofReal (pow2 (-3*m)) ≠ 0 := by simpa using pow2_pos (-3*m)
  have hcan : ENNReal.ofReal (pow2 (-3*m)) * ENNReal.ofReal (pow2 (3*m)) = 1 := by
    have := z04_pow2_cancel m; rwa [show -3*(-m) = 3*m by ring] at this
  have heq : (∫⁻ z in S, ENNReal.ofReal |u (parabolicDilation m z)|) /
        ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) =
      (∫⁻ z in S', ENNReal.ofReal |u z|) / ENNReal.ofReal ((b' 0 - a' 0) * (b' 1 - a' 1)) := by
    rw [hint, harea, ENNReal.ofReal_mul (pow2_pos _).le,
      ← ENNReal.mul_div_mul_left _ (ENNReal.ofReal (pow2 (3*m)) * _) hc0 ENNReal.ofReal_ne_top,
      ← mul_assoc, hcan, one_mul]
  have hab' : ∀ i, a' i < b' i := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta]; rw [ha', hb', hd0, hd0]; exact mul_lt_mul_of_pos_left (hab 0) hp0
    · simp only [Fin.mk_one]; rw [ha', hb', hd1, hd1]; exact mul_lt_mul_of_pos_left (hab 1) hp1
  rw [heq]
  exact le_iSup_of_le a' (le_iSup_of_le b' (le_iSup_of_le hab'
    (le_iSup_of_le ((hmem y).1 hy) le_rfl)))

lemma z04_rubio_comp (u : Plane → ℝ) (B : ℝ) (ℓ : ℤ) (hu : Measurable u) (hpos : ∀ x, 0 < u x)
    (hM : ∀ᵐ x ∂volume, strongMaximal u x ≤ ENNReal.ofReal (B * u x)) :
    Measurable (fun z => u (parabolicDilation (-ℓ) z)) ∧
    (∀ᵐ z ∂volume, 0 < u (parabolicDilation (-ℓ) z)) ∧
    ∀ᵐ z ∂volume, cubeMaximal (fun z => u (parabolicDilation (-ℓ) z)) z ≤
      ENNReal.ofReal (B * u (parabolicDilation (-ℓ) z)) := by
  refine ⟨hu.comp (z04_dil_meas _), ae_of_all _ fun z => hpos _, ?_⟩
  filter_upwards [(z04_qmp (-ℓ)).ae hM] with z hz
  exact (z04_cube_le_strong _ z).trans ((z04_strong_comp u ℓ z).trans hz)

/-! ### Band operators over finite sets of parameters -/

/-- The band-`ℓ` diagonal maximal operator with `t` restricted to a finite set `T`. -/
def z04Fin (ψ : SchwartzMap ℝ ℂ) (T : Finset ℝ) (ℓ : ℤ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  finiteModulationMaximal ψ (T.image fun t => point t (t ^ 2))
    (fun u => f (parabolicDilation (-ℓ) u)) (parabolicDilation ℓ x)

lemma z04_comp_int (ℓ : ℤ) (f : SchwartzMap Plane ℂ) :
    Integrable (fun u => f (parabolicDilation (-ℓ) u)) := by
  refine ⟨(f.continuous.comp (z04_dil_cont _)).aestronglyMeasurable, ?_⟩
  show ∫⁻ a, ‖f (parabolicDilation (-ℓ) a)‖ₑ < ⊤
  rw [z04_cov (-ℓ) (fun x => ‖f x‖ₑ)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.integrable.2

lemma z04_band (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (ℓ : ℤ) (w : Plane → ℝ) (hwm : Measurable w) (C : ℝ)
    (H : ∀ (Ξ : Finset Plane) (f : Plane → ℂ), TestFn f →
      weightedNorm (fun z => w (parabolicDilation (-ℓ) z)) 2 (modMax (z04T0 ψ) Ξ f) ≤
        ENNReal.ofReal C * weightedNorm (fun z => w (parabolicDilation (-ℓ) z)) 2
          (fun x ↦ ENNReal.ofReal ‖f x‖))
    (T : Finset ℝ) (f : SchwartzMap Plane ℂ) :
    ∫⁻ x, z04Fin ψ T ℓ f x ^ (2:ℝ) * ENNReal.ofReal (w x) ≤
      ENNReal.ofReal C ^ (2:ℝ) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) := by
  unfold z04Fin
  refine z04_band_cov ℓ w _ f _ (z04_ext ψ hψ _ (hwm.comp (z04_dil_meas _)) C H _ _ (f.continuous.comp (z04_dil_cont _))
    (z04_comp_int ℓ f) ‖f.toBoundedContinuousFunction‖ fun x => ?_)
  have := f.toBoundedContinuousFunction.norm_coe_le_norm (parabolicDilation (-ℓ) x)
  simpa using this

lemma z04_fmm_ne_top (ψ : SchwartzMap ℝ ℂ) (S : Finset Plane) (g : Plane → ℂ) (hg : Integrable g)
    (x : Plane) : finiteModulationMaximal ψ S g x ≠ ⊤ := by
  obtain ⟨M, hM0, hM⟩ := z03_dk0_bound ψ
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ y, M * ‖g (x - y)‖)) ?_
  unfold finiteModulationMaximal
  refine iSup₂_le fun ξ _ => ENNReal.ofReal_le_ofReal ?_
  unfold linearModulatedDiagonal
  refine norm_integral_le_of_norm_le ((hg.comp_sub_left x).norm.const_mul M)
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_mul, norm_character, mul_one]
  exact mul_le_mul_of_nonneg_right (hM y).1 (norm_nonneg _)

lemma z04_q08_form {n : ℕ} (w : Plane → ℝ) (hw : ∀ x, 0 ≤ w x) (hwmeas : Measurable w) (F : Fin n → Plane → ℝ≥0∞)
    (hF : ∀ j x, F j x ≠ ⊤) (hFm : ∀ j, Measurable (F j)) (f : Fin n → Plane → ℂ)
    (hfm : ∀ j, Measurable (f j)) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, ∫⁻ x, F j x ^ (2:ℝ) * ENNReal.ofReal (w x) ≤
      ENNReal.ofReal c ^ (2:ℝ) * ∫⁻ x, ENNReal.ofReal ‖f j x‖ ^ (2:ℝ) * ENNReal.ofReal (w x)) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, (F j x).toReal ^ 2) * w x)) ≤
      ENNReal.ofReal (c ^ 2) * ∫⁻ x, ENNReal.ofReal ((∑ j, ‖f j x‖ ^ 2) * w x) := by
  have e1 : ∀ x, ENNReal.ofReal ((∑ j, (F j x).toReal ^ 2) * w x) =
      ∑ j, F j x ^ (2:ℝ) * ENNReal.ofReal (w x) := by
    intro x
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => by have := hw x; positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hF j x), ENNReal.rpow_two]
  have e2 : ∀ x, ENNReal.ofReal ((∑ j, ‖f j x‖ ^ 2) * w x) =
      ∑ j, ENNReal.ofReal ‖f j x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) := by
    intro x
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => by have := hw x; positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]
  simp only [e1, e2]
  have hwm : ∀ j, Measurable fun x => ENNReal.ofReal ‖f j x‖ ^ (2:ℝ) := fun j =>
    ((hfm j).norm.ennreal_ofReal).pow_const _
  rw [lintegral_finsetSum' (f := fun j x => F j x ^ (2:ℝ) * ENNReal.ofReal (w x)) _
    fun j _ => (((hFm j).pow_const (2:ℝ)).mul hwmeas.ennreal_ofReal).aemeasurable]
  rw [ENNReal.ofReal_pow hc, ← ENNReal.rpow_two]
  calc ∑ j, ∫⁻ x, F j x ^ (2:ℝ) * ENNReal.ofReal (w x)
      ≤ ∑ j, ENNReal.ofReal c ^ (2:ℝ) *
          ∫⁻ x, ENNReal.ofReal ‖f j x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) :=
        Finset.sum_le_sum fun j _ => h j
    _ = ENNReal.ofReal c ^ (2:ℝ) *
          ∫⁻ x, ∑ j, ENNReal.ofReal ‖f j x‖ ^ (2:ℝ) * ENNReal.ofReal (w x) := by
        rw [← Finset.mul_sum, lintegral_finsetSum'
          (f := fun j x => ENNReal.ofReal ‖f j x‖ ^ (2:ℝ) * ENNReal.ofReal (w x)) _
          fun j _ => ((hwm j).mul hwmeas.ennreal_ofReal).aemeasurable]

lemma z04_sqrt_conv {n : ℕ} (F : Fin n → ℝ≥0∞) (hF : ∀ i, F i ≠ ⊤) :
    ENNReal.ofReal (Real.sqrt (∑ i, (F i).toReal ^ 2)) = (∑ i, F i ^ (2:ℝ)) ^ (1/2:ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hF i), ENNReal.rpow_two]

lemma z04_point_cont : Continuous fun t : ℝ => point t (t ^ 2) := by
  have hcont : Continuous fun p : ℝ × ℝ => point p.1 p.2 := by
    unfold point
    exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  exact hcont.comp (continuous_id.prodMk (continuous_pow 2))

lemma z04_sup_eq (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (g : Plane → ℂ) (hg : Integrable g)
    (e : ℕ → ℚ) (he : Function.Surjective e) (x : Plane) :
    ⨆ N : ℕ, finiteModulationMaximal ψ
      (((Finset.range N).image (fun k => (e k : ℝ))).image (fun t => point t (t ^ 2))) g x =
      diagonalMaximal ψ g x := by
  have hL : ∀ t : ℝ, ENNReal.ofReal ‖linearModulatedDiagonal ψ (point t (t ^ 2)) g x‖ =
      ENNReal.ofReal ‖∫ y, diagonalKernel ψ y * character (t * y 0 + t ^ 2 * y 1) * g (x - y)‖ := by
    intro t; unfold linearModulatedDiagonal; simp
  unfold diagonalMaximal
  apply le_antisymm
  · refine iSup_le fun N => ?_
    unfold finiteModulationMaximal
    refine iSup₂_le fun ξ hξ => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hξ
    rw [hL]; exact le_iSup (fun t : ℝ => ENNReal.ofReal
      ‖∫ y, diagonalKernel ψ y * character (t * y 0 + t ^ 2 * y 1) * g (x - y)‖) t
  · refine iSup_le fun t => ?_
    rw [← hL]
    refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun t : ℝ =>
      ENNReal.ofReal ‖linearModulatedDiagonal ψ (point t (t ^ 2)) g x‖ ≤ _) t ?_ ?_
    · exact isClosed_le (ENNReal.continuous_ofReal.comp (continuous_norm.comp
        ((z03_cont_xi ψ hψ g hg x).comp z04_point_cont))) continuous_const
    · intro q
      obtain ⟨k, rfl⟩ := he q
      refine le_iSup_of_le (k + 1) ?_
      unfold finiteModulationMaximal
      refine le_iSup₂_of_le (f := fun ξ _ => ENNReal.ofReal ‖linearModulatedDiagonal ψ ξ g x‖)
        (point (e k : ℝ) ((e k : ℝ) ^ 2)) ?_ le_rfl
      exact Finset.mem_image.2 ⟨(e k : ℝ), Finset.mem_image.2 ⟨k, Finset.mem_range.2
        (Nat.lt_succ_self k), rfl⟩, rfl⟩

lemma z04_nn_mono (p : ℝ) (hp : 0 < p) (F G : Plane → ℝ≥0∞) (h : ∀ x, F x ≤ G x) :
    nonnegativeLpNorm volume p F ≤ nonnegativeLpNorm volume p G := by
  unfold nonnegativeLpNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp.le)
    (by positivity)

/-- Square estimate for every finite family of bands (repetitions allowed), and,
    as the second conjunct, the bandwise supremum bound (the multiscale diagonal bound).
    The `P_ℓ f` specialization is obtained by composing with the parabolic Littlewood–Paley
    estimate `parabolic_littlewood_paley_proof`. -/
theorem diagonal_rubio_vector_bound (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ)
    (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ (n : ℕ) (ell : Fin n → ℤ) (f : Fin n → SchwartzMap Plane ℂ),
      nonnegativeLpNorm volume p
          (fun x ↦ (∑ i, (bandDiagonalMaximal ψ (ell i) (f i) x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal C * eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume ∧
      nonnegativeLpNorm volume p (fun x ↦ ⨆ i : Fin n,
        diagonalMaximal ψ (fun u ↦ f i (parabolicDilation (-ell i) u)) (parabolicDilation (ell i) x)) ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2)) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA⟩ := z04_cz ψ hψ
  have hW := z04_weak ψ hψ
  set Bw : ℝ → ℝ := fun r => if h : r ∈ Ioo (1:ℝ) 2 then Classical.choose (hW r h) else 0
    with hBw
  have hWT : ∀ r ∈ Ioo (1:ℝ) 2, ∀ Ξ' : Finset Plane,
      WeakTypeTest r (Bw r) (modMax (z04T0 ψ) Ξ') := by
    intro r hr Ξ'
    simp only [hBw, dite_eq_left hr]
    exact Classical.choose_spec (hW r hr) Ξ'
  have hQ7 := fun B : ℝ => modulated_bounds_for_rubio_weights 2 A B Bw
  set A₁ : ℝ → ℝ := fun B => (Classical.choose (hQ7 B).1) ^ 2 with hA₁
  set A₂ : ℝ → ℝ → ℝ := fun B θ =>
    if h : θ ∈ Ioo (0:ℝ) 1 then (Classical.choose ((hQ7 B).2 θ h)) ^ 2 else 0 with hA₂
  obtain ⟨C, hC, hQ8⟩ := rubio_weight_only_vector_extrapolation A₁ A₂ p hp
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  refine ⟨C, hC, fun n ell f => ?_⟩
  set TN : ℕ → Finset ℝ := fun N => (Finset.range N).image (fun k => (e k : ℝ)) with hTN
  set FN : ℕ → Fin n → Plane → ℝ≥0∞ := fun N i x => z04Fin ψ (TN N) (ell i) (f i) x with hFN
  have hFtop : ∀ N i x, FN N i x ≠ ⊤ := fun N i x =>
    z04_fmm_ne_top ψ _ _ (z04_comp_int (ell i) (f i)) _
  have hFm : ∀ N i, Measurable (FN N i) := fun N i =>
    (z04_fmm_meas ψ hψ _ _ ((f i).continuous.comp (z04_dil_cont _)).measurable).comp
      (z04_dil_meas _)
  set R := ENNReal.ofReal C * eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖f i x‖ ^ 2))
    (ENNReal.ofReal p) volume with hR
  have hfin : ∀ N, eLpNorm (fun x => Real.sqrt (∑ i, (FN N i x).toReal ^ 2))
      (ENNReal.ofReal p) volume ≤ R := by
    intro N
    refine hQ8 n (fun i x => (FN N i x).toReal) (fun i x => ‖f i x‖)
      (fun j => ⟨(hFm N j).ennreal_toReal, (f j).continuous.norm.measurable,
        fun x => ⟨ENNReal.toReal_nonneg, norm_nonneg _⟩⟩) ?_
    intro u B hu hpos hM
    have hs1 := Classical.choose_spec (hQ7 B).1
    refine ⟨?_, fun θ hθ => ?_⟩
    · refine z04_q08_form u (fun x => (hpos x).le) hu (FN N) (hFtop N) (hFm N) (fun i x => f i x)
        (fun j => (f j).continuous.measurable) _ hs1.1.le fun j => ?_
      obtain ⟨hm, hp', hc⟩ := z04_rubio_comp u B (ell j) hu hpos hM
      exact z04_band ψ hψ (ell j) u hu _ (fun Ξ g hg => hs1.2 _ _ Ξ _ g hA (z04_rep ψ)
        (z04_lin ψ hψ) hWT hm hp' hc hg) (TN N) (f j)
    · have hs2 := Classical.choose_spec ((hQ7 B).2 θ hθ)
      have hA2 : A₂ B θ = (Classical.choose ((hQ7 B).2 θ hθ)) ^ 2 := dite_eq_left hθ
      rw [hA2]
      refine z04_q08_form (fun x => u x ^ (-θ)) (fun x => Real.rpow_nonneg (hpos x).le _) (hu.pow_const _) (FN N)
        (hFtop N) (hFm N) (fun i x => f i x) (fun j => (f j).continuous.measurable) _ hs2.1.le
        fun j => ?_
      obtain ⟨hm, hp', hc⟩ := z04_rubio_comp u B (ell j) hu hpos hM
      exact z04_band ψ hψ (ell j) (fun x => u x ^ (-θ)) (hu.pow_const _) _ (fun Ξ g hg => hs2.2 _ _ Ξ _ g hA
        (z04_rep ψ) (z04_lin ψ hψ) hWT hm hp' hc hg) (TN N) (f j)
  set G : ℕ → Plane → ℝ≥0∞ := fun N x => (∑ i, FN N i x ^ (2:ℝ)) ^ (1/2:ℝ) with hG
  set band : Fin n → Plane → ℝ≥0∞ := fun i x => bandDiagonalMaximal ψ (ell i) (f i) x with hband
  set Ginf : Plane → ℝ≥0∞ := fun x => (∑ i, band i x ^ (2:ℝ)) ^ (1/2:ℝ) with hGinf
  have hGm : ∀ N, Measurable (G N) := fun N =>
    (Finset.measurable_sum _ fun i _ => (hFm N i).pow_const _).pow_const _
  have hGbound : ∀ N, ∫⁻ x, G N x ^ p ≤ R ^ p := by
    intro N
    have h := hfin N
    have hsm : AEStronglyMeasurable (fun x => Real.sqrt (∑ i, (FN N i x).toReal ^ 2)) volume :=
      (Finset.measurable_sum _ fun i _ => (hFm N i).ennreal_toReal.pow_const 2).sqrt
        |>.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hp0.le] at h
    have e : ∀ x, ‖Real.sqrt (∑ i, (FN N i x).toReal ^ 2)‖ₑ = G N x := fun x => by
      rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), z04_sqrt_conv _ (fun i => hFtop N i x)]
    simp only [e] at h
    calc ∫⁻ x, G N x ^ p = ((∫⁻ x, G N x ^ p) ^ (1/p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ R ^ p := ENNReal.rpow_le_rpow h hp0.le
  have hFmono : ∀ i x, Monotone fun N => FN N i x := by
    intro i x N M hNM
    show finiteModulationMaximal ψ _ _ _ ≤ finiteModulationMaximal ψ _ _ _
    unfold finiteModulationMaximal
    exact biSup_mono fun ξ hξ => Finset.image_subset_image
      (Finset.image_subset_image (Finset.range_mono hNM)) hξ
  have hFlim : ∀ i x, Tendsto (fun N => FN N i x) atTop (𝓝 (band i x)) := by
    intro i x
    have := tendsto_atTop_iSup (hFmono i x)
    have heq : ⨆ N, FN N i x = band i x :=
      z04_sup_eq ψ hψ _ (z04_comp_int (ell i) (f i)) e he _
    rwa [heq] at this
  have hGlim : ∀ x, Tendsto (fun N => G N x ^ p) atTop (𝓝 (Ginf x ^ p)) := by
    intro x
    have h1 : Tendsto (fun N => ∑ i, FN N i x ^ (2:ℝ)) atTop (𝓝 (∑ i, band i x ^ (2:ℝ))) :=
      tendsto_finsetSum _ fun i _ => (ENNReal.continuous_rpow_const.tendsto _).comp (hFlim i x)
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_rpow_const.tendsto _).comp h1)
  have hGmono : ∀ x, Monotone fun N => G N x ^ p := by
    intro x N M hNM
    exact ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ =>
      ENNReal.rpow_le_rpow (hFmono i x hNM) (by norm_num)) (by norm_num)) hp0.le
  have hlimI := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
    (fun N => ((hGm N).pow_const p).aemeasurable) (Eventually.of_forall hGmono)
    (Eventually.of_forall hGlim)
  have hInt : ∫⁻ x, Ginf x ^ p ≤ R ^ p := le_of_tendsto' hlimI hGbound
  have hfirst : nonnegativeLpNorm volume p Ginf ≤ R := by
    unfold nonnegativeLpNorm
    calc (∫⁻ x, Ginf x ^ p) ^ (1/p) ≤ (R ^ p) ^ (1/p) := ENNReal.rpow_le_rpow hInt (by positivity)
      _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine ⟨hfirst, (z04_nn_mono p hp0 _ Ginf fun x => ?_).trans hfirst⟩
  refine iSup_le fun i => ?_
  calc band i x = (band i x ^ (2:ℝ)) ^ (1/2:ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ Ginf x := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j => band j x ^ (2:ℝ))
        (fun j _ => by positivity) (Finset.mem_univ i)) (by norm_num)

end RectangleFourierSum.Internal.Diagonal
