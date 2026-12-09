module

public import RectangleFourierSum.Definitions
public import RectangleFourierSum.Grids
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
/-! # Wave packets

Wave packets adapted to the parabolic tiles: localization and decay of packet
coefficients, Fourier-series expansions of localized translates, and the horizontal
packet expansion of a multiplier. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ComplexConjugate BigOperators FourierTransform NNReal
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

def Adapted2 (A : ℝ) (Q : SquareTile) (ξ : Plane) (φ : Plane → ℂ) : Prop :=
  ∀ r : ℕ, r ≤ 40 → ∀ x,
    ‖iteratedFDeriv ℝ r (fun y ↦ character (-(ξ 0*y 0+ξ 1*y 1))*φ y) x‖ ≤
      A*Q.square.side^(-(1:ℝ)-r)*(1+‖x-Q.square.center‖/Q.square.side)^(-40:ℤ)
def squareCoeff (g : Plane → ℂ) (ψ : SquareTile → SchwartzMap Plane ℂ) (Q : SquareTile) : ℂ :=
  (Q.square.side⁻¹ : ℂ)*coeff g (ψ Q)
def asL2R (f : ℝ → ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if h : MemLp f 2 volume then h.toLp f else 0
def multiplierL2R (m f : ℝ → ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (asL2R (fun ξ ↦ m ξ*(Lp.fourierTransformₗᵢ ℝ ℂ (asL2R f)) ξ))

/-- Counting lemma: cells of one grid, all containing the point `y + c * length`, whose
lengths lie in a window `[u/b, u/a]` of ratio `< 2^(n+1)`, number at most `n+1`. -/
lemma w02_card (S : Finset Cell) (y c u a b : ℝ) (n : ℕ) (ha : 0 < a)
    (hab : b < a * pow2 ((n:ℤ)+1))
    (hg : ∀ ω ∈ S, ω.grid = 0) (hmem : ∀ ω ∈ S, y + c*ω.length ∈ ω.set)
    (hu : ∀ ω ∈ S, a*ω.length ≤ u ∧ u ≤ b*ω.length) : S.card ≤ n+1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨ω0, h0, hmin⟩ := S.exists_min_image Cell.k hne
  have hinj : Set.InjOn Cell.k S := by
    intro ω hω ω' hω' hk
    obtain ⟨k, i, g⟩ := ω
    obtain ⟨k', i', g'⟩ := ω'
    simp only at hk
    subst hk
    have hg1 : g = 0 := hg _ hω
    have hg2 : g' = 0 := hg _ hω'
    subst hg1; subst hg2
    have := Cell.index_unique k 0 (y + c*pow2 k) i i' (hmem _ hω) (hmem _ hω')
    subst this; rfl
  have hsub : S.image Cell.k ⊆ Finset.Icc ω0.k (ω0.k + n) := by
    intro j hj
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_Icc]
    refine ⟨hmin ω hω, ?_⟩
    have h1 := (hu ω hω).1
    have h2 := (hu ω0 h0).2
    have hp0 : 0 < pow2 ω0.k := pow2_pos _
    have h3 : b * pow2 ω0.k < a * pow2 ((n:ℤ)+1) * pow2 ω0.k :=
      mul_lt_mul_of_pos_right hab hp0
    have h4 : a * pow2 ((n:ℤ)+1) * pow2 ω0.k = a * pow2 (ω0.k + n + 1) := by
      unfold pow2; rw [mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; ring
    have h5 : pow2 ω.k < pow2 (ω0.k + n + 1) := by
      have : a * pow2 ω.k < a * pow2 (ω0.k + n + 1) := by
        have : a * ω.length < a * pow2 (ω0.k + n + 1) := by
          calc a * ω.length ≤ u := h1
            _ ≤ b * ω0.length := h2
            _ < _ := by rw [← h4]; exact h3
        exact this
      exact lt_of_mul_lt_mul_left this ha.le
    have h6 : ω.k < ω0.k + n + 1 := by
      unfold pow2 at h5
      exact (zpow_lt_zpow_iff_right₀ one_lt_two).mp h5
    omega
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]; omega

def translateFourierCoeff (ρ Ψ : ℝ → ℂ) (n : ℤ) (u : ℝ) : ℂ :=
  (1/2:ℂ)*(∫ s in Icc (-1:ℝ) 1, ρ s*Ψ (s+u)*character (-(n:ℝ)*s/2))

/-- Fourier coefficient of a period-`L` function:
    `â(n) = L⁻¹ ∫_0^L a(x) e^{-2πinx/L} dx`. -/
def w04c_periodicCoeff (L : ℝ) (a : ℝ → ℂ) (n : ℤ) : ℂ :=
  (L⁻¹ : ℂ) * ∫ x in (0:ℝ)..L, a x * character (-((n:ℝ) * x / L))

/-- Symmetric partial sum `∑_{|n| ≤ N} â(n) e^{2πinx/L}`. -/
def w04c_periodicPartialSum (L : ℝ) (a : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N:ℤ)) N, w04c_periodicCoeff L a n * character ((n:ℝ) * x / L)

lemma w04c_b09_char_eq (L : ℝ) (n : ℤ) (x : ℝ) :
    character ((n:ℝ) * x / L) = _root_.fourier n (x : AddCircle L) := by
  rw [fourier_coe_apply, character]; congr 1; push_cast; ring

/-- The continuous function on `AddCircle L` induced by a continuous periodic function. -/
def w04c_b09_lift (L : ℝ) (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x) (hc : Continuous a) :
    C(AddCircle L, ℂ) :=
  ⟨Function.Periodic.lift (f := a) (c := L) hper, hc.quotient_liftOn' _⟩

lemma w04c_b09_lift_coe (L : ℝ) (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x) (hc : Continuous a)
    (x : ℝ) : w04c_b09_lift L a hper hc (x : AddCircle L) = a x := rfl

lemma w04c_b09_coeff_eq (L : ℝ) [Fact (0 < L)] (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x)
    (hc : Continuous a) (n : ℤ) :
    w04c_periodicCoeff L a n = fourierCoeff (w04c_b09_lift L a hper hc) n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, w04c_periodicCoeff, Complex.real_smul]
  congr 1
  · push_cast; simp [one_div]
  · apply intervalIntegral.integral_congr
    intro x _
    simp only [smul_eq_mul, w04c_b09_lift_coe]
    rw [mul_comm, ← w04c_b09_char_eq]
    congr 2; push_cast; ring

lemma w04c_b09_bdd (L : ℝ) (b : ℝ → ℂ) (hper : ∀ x, b (x + L) = b x) (hc : Continuous b)
    (hL : 0 < L) : ∃ M, ∀ x, ‖b x‖ ≤ M := by
  have := Fact.mk hL
  refine ⟨‖w04c_b09_lift L b hper hc‖, fun x ↦ ?_⟩
  rw [← w04c_b09_lift_coe L b hper hc x]
  exact (w04c_b09_lift L b hper hc).norm_coe_le_norm _

lemma w04c_b09_coeff_le (L : ℝ) (hL : 0 < L) (b : ℝ → ℂ) (M : ℝ) (hM : ∀ x, ‖b x‖ ≤ M) (n : ℤ) :
    ‖w04c_periodicCoeff L b n‖ ≤ M := by
  rw [w04c_periodicCoeff, norm_mul]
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

lemma w04c_b09_char_exp (L : ℝ) (n : ℤ) (x : ℝ) :
    character (-((n:ℝ) * x / L)) =
      Complex.exp ((-(2 * Real.pi * Complex.I * n / L)) * (x : ℂ)) := by
  rw [character]; congr 1; push_cast; ring

lemma w04c_b09_coeff_deriv (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ 1 a)
    (hper : ∀ x, a (x + L) = a x) (n : ℤ) :
    w04c_periodicCoeff L (deriv a) n = (2 * Real.pi * Complex.I * n / L) * w04c_periodicCoeff L a n := by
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
  unfold w04c_periodicCoeff
  simp_rw [w04c_b09_char_exp L n]
  rw [← hc]
  have e1 : ∫ x in (0:ℝ)..L, deriv a x * Complex.exp (c * (x : ℂ)) =
      ∫ x in (0:ℝ)..L, Complex.exp (c * (x : ℂ)) * deriv a x := by
    congr 1; funext x; ring
  have e2 : ∫ x in (0:ℝ)..L, c * Complex.exp (c * (x : ℂ)) * a x =
      c * ∫ x in (0:ℝ)..L, a x * Complex.exp (c * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  rw [e1, ibp, e2, hc]
  ring

lemma w04c_b09_iter_periodic (L : ℝ) (a : ℝ → ℂ) (hper : ∀ x, a (x + L) = a x) (k : ℕ) :
    ∀ x, iteratedDeriv k a (x + L) = iteratedDeriv k a x := by
  induction k with
  | zero => simpa using hper
  | succ k ih =>
    intro x
    have hf : (fun y ↦ iteratedDeriv k a (y + L)) = iteratedDeriv k a := funext ih
    rw [iteratedDeriv_succ, ← deriv_comp_add_const, hf]

lemma w04c_b09_iter_smooth (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k a) := by
  rw [iteratedDeriv_eq_iterate]; exact ha.iterate_deriv k

lemma w04c_b09_coeff_iter (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hper : ∀ x, a (x + L) = a x) (n : ℤ) (k : ℕ) :
    w04c_periodicCoeff L (iteratedDeriv k a) n =
      (2 * Real.pi * Complex.I * n / L) ^ k * w04c_periodicCoeff L a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, w04c_b09_coeff_deriv L hL _ ((w04c_b09_iter_smooth a ha k).of_le (by simp))
      (w04c_b09_iter_periodic L a hper k) n, ih, pow_succ]
    ring

lemma w04c_b09_norm_factor (L : ℝ) (hL : 0 < L) (n : ℤ) :
    ‖(2 * Real.pi * Complex.I * n / L : ℂ)‖ = 2 * Real.pi * |(n:ℝ)| / L := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hL, abs_of_pos Real.pi_pos]
  norm_num

lemma w04c_b09_decay_eq (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hper : ∀ x, a (x + L) = a x) (n : ℤ) (hn : n ≠ 0) (k : ℕ) :
    ‖w04c_periodicCoeff L a n‖ = (L / (2 * Real.pi * |(n:ℝ)|)) ^ k *
      ‖w04c_periodicCoeff L (iteratedDeriv k a) n‖ := by
  rw [w04c_b09_coeff_iter L hL a ha hper n k, norm_mul, norm_pow, w04c_b09_norm_factor L hL n,
    ← mul_assoc, ← mul_pow]
  have hn' : (0:ℝ) < |(n:ℝ)| := by positivity
  have : L / (2 * Real.pi * |(n:ℝ)|) * (2 * Real.pi * |(n:ℝ)| / L) = 1 := by
    field_simp
  rw [this, one_pow, one_mul]

lemma w04c_b09_smooth_of (a : ℝ → ℂ) (ha : ∀ r : ℕ, ContDiff ℝ r a) : ContDiff ℝ (⊤ : ℕ∞) a :=
  contDiff_infty.2 ha

lemma w04c_b09_partial_le (N : ℕ) :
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

lemma w04c_b09_summable_nat : Summable (fun n : ℕ ↦ 1 / ((n:ℝ) + 1) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    (fun N ↦ (w04c_b09_partial_le N).trans (sub_le_self _ (by positivity)))

lemma w04c_b09_summable_int : Summable (fun n : ℤ ↦ 1 / (|(n:ℝ)| + 1) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · convert w04c_b09_summable_nat using 2 with n
    push_cast; rw [abs_of_nonneg (by positivity)]
  · convert w04c_b09_summable_nat using 2 with n
    push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]

lemma w04c_b09_summable (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hper : ∀ x, a (x + L) = a x) : Summable (fun n : ℤ ↦ ‖w04c_periodicCoeff L a n‖) := by
  obtain ⟨M, hM⟩ := w04c_b09_bdd L (iteratedDeriv 2 a) (w04c_b09_iter_periodic L a hper 2)
    ((w04c_b09_iter_smooth a ha 2).continuous) hL
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hs : Summable (fun n : ℤ ↦ (4 * (L / (2 * Real.pi)) ^ 2 * M) * (1 / (|(n:ℝ)| + 1) ^ 2)) :=
    w04c_b09_summable_int.mul_left _
  refine Summable.of_norm_bounded_eventually hs ?_
  have : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0:ℤ)).eventually_cofinite_notMem
  filter_upwards [this] with n hn
  rw [norm_norm, w04c_b09_decay_eq L hL a ha hper n hn 2]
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
  calc (L / (2 * Real.pi * |(n:ℝ)|)) ^ 2 * ‖w04c_periodicCoeff L (iteratedDeriv 2 a) n‖
      ≤ (4 * (L / (2 * Real.pi)) ^ 2 * (1 / (|(n:ℝ)| + 1) ^ 2)) * M :=
        mul_le_mul h1 (w04c_b09_coeff_le L hL _ M hM n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma w04c_b09_tendsto_Icc : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N:ℤ)) N) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro M N h
    apply Finset.Icc_subset_Icc <;> omega
  · intro x
    refine ⟨x.natAbs, ?_⟩
    rw [Finset.mem_Icc]; omega

/-- Smooth periodic Fourier inversion: part (i) of `smooth_periodic_fourier_inversion`. -/
lemma w04c_b09_part1 (L : ℝ) (hL : 0 < L) (a : ℝ → ℂ) (ha0 : ∀ r : ℕ, ContDiff ℝ r a)
    (hper : ∀ x, a (x + L) = a x) :
    Summable (fun n : ℤ ↦ ‖w04c_periodicCoeff L a n‖) ∧
      (∀ x, HasSum (fun n : ℤ ↦ w04c_periodicCoeff L a n * character ((n:ℝ) * x / L)) (a x)) ∧
      TendstoUniformly (fun N x ↦ w04c_periodicPartialSum L a N x) a atTop := by
  have ha := w04c_b09_smooth_of a ha0
  have hfact : Fact (0 < L) := ⟨hL⟩
  have hs := w04c_b09_summable L hL a ha hper
  have hsum : ∀ x, HasSum (fun n : ℤ ↦ w04c_periodicCoeff L a n * character ((n:ℝ) * x / L)) (a x) := by
    intro x
    have hc : Continuous a := ha.continuous
    have hs' : Summable (fourierCoeff (w04c_b09_lift L a hper hc)) := by
      have : fourierCoeff (w04c_b09_lift L a hper hc) = w04c_periodicCoeff L a := by
        funext n; rw [w04c_b09_coeff_eq L a hper hc n]
      rw [this]; exact hs.of_norm
    have := has_pointwise_sum_fourier_series_of_summable hs' (x : AddCircle L)
    rw [w04c_b09_lift_coe] at this
    convert this using 2 with n
    rw [smul_eq_mul, w04c_b09_coeff_eq L a hper hc n, w04c_b09_char_eq]
  refine ⟨hs, hsum, ?_⟩
  have hu := tendstoUniformly_tsum (f := fun n x ↦ w04c_periodicCoeff L a n * character ((n:ℝ) * x / L))
    hs (fun n x ↦ by rw [norm_mul, norm_character, mul_one])
  have hlim : (fun x ↦ ∑' n : ℤ, w04c_periodicCoeff L a n * character ((n:ℝ) * x / L)) = a := by
    funext x; exact (hsum x).tsum_eq
  rw [hlim] at hu
  exact fun u hu' ↦ w04c_b09_tendsto_Icc.eventually (hu u hu')

/-! ### Fourier series of localized translates: characters and periodization -/

lemma w04_char_int (u : ℝ) (k : ℤ) : character (u + k) = character u := by
  rw [character_add]
  have : character (k:ℝ) = 1 := by
    unfold character
    have e : ((2 * Real.pi * (k:ℝ) : ℝ) : ℂ) * Complex.I = (k:ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
  rw [this, mul_one]

/-- Period-`L` periodization. -/
def w04_per (L : ℝ) (h : ℝ → ℂ) (y : ℝ) : ℂ := ∑ᶠ k : ℤ, h (y + k * L)

lemma w04_per_eq (L : ℝ) (hL : 0 < L) (h : ℝ → ℂ) (hz : ∀ x, L/2 ≤ |x| → h x = 0)
    (y : ℝ) (hy : y ∈ Icc (-L/2) (L/2)) : w04_per L h y = h y := by
  unfold w04_per
  rw [finsum_eq_single _ (0:ℤ)]
  · simp
  · intro k hk
    apply hz
    have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have h1 : |(k:ℝ)| * L ≤ |y + k*L| + |y| := by
      calc |(k:ℝ)| * L = |(y + k*L) + (-y)| := by
            rw [show y + k*L + -y = k*L by ring, abs_mul, abs_of_pos hL]
        _ ≤ |y + k*L| + |-y| := abs_add_le _ _
        _ = |y + k*L| + |y| := by rw [abs_neg]
    have h2 : |y| ≤ L/2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have h3 := mul_le_mul_of_nonneg_right hk1 hL.le
    linarith

lemma w04_per_periodic (L : ℝ) (h : ℝ → ℂ) (y : ℝ) :
    w04_per L h (y + L) = w04_per L h y := by
  unfold w04_per
  calc ∑ᶠ k : ℤ, h (y + L + k*L)
      = ∑ᶠ k : ℤ, (fun j : ℤ ↦ h (y + j*L)) (Equiv.addRight (1:ℤ) k) := by
        congr 1; funext k; simp only [Equiv.coe_addRight]; push_cast; ring_nf
    _ = _ := finsum_comp_equiv (Equiv.addRight (1:ℤ)) (f := fun j : ℤ ↦ h (y + j*L))

lemma w04_per_contDiff (L : ℝ) (hL : 0 < L) (h : ℝ → ℂ) (hh : ∀ r : ℕ, ContDiff ℝ r h)
    (hz : ∀ x, L/2 ≤ |x| → h x = 0) (r : ℕ) : ContDiff ℝ r (w04_per L h) := by
  rw [contDiff_iff_contDiffAt]
  intro y0
  set N : ℕ := ⌈|y0|/L⌉₊ + 1 with hN
  have hNL : |y0| + L ≤ (N:ℝ) * L := by
    have h1 : |y0|/L ≤ (⌈|y0|/L⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N:ℝ) = (⌈|y0|/L⌉₊ : ℝ) + 1 := by rw [hN]; push_cast; ring
    rw [h2]
    have h3 : |y0| = |y0|/L * L := by field_simp
    nlinarith
  have hev : w04_per L h =ᶠ[𝓝 y0] (fun y ↦ ∑ k ∈ Finset.Icc (-(N:ℤ)) N, h (y + k*L)) := by
    have hb : Metric.ball y0 (L/2) ∈ 𝓝 y0 := Metric.ball_mem_nhds _ (by linarith)
    filter_upwards [hb] with y hy
    unfold w04_per
    apply finsum_eq_sum_of_support_subset
    intro k hk
    rw [Function.mem_support] at hk
    simp only [Finset.coe_Icc, mem_Icc]
    by_contra hcon
    apply hk; apply hz
    have hk' : (N:ℝ) + 1 ≤ |(k:ℝ)| := by
      rcases not_and_or.mp hcon with h1 | h1
      · push Not at h1
        have : (k:ℝ) ≤ -(N:ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -(N:ℤ) - 1)
        exact le_abs.mpr (Or.inr (by linarith))
      · push Not at h1
        have : (N:ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : (N:ℤ) + 1 ≤ k)
        exact le_abs.mpr (Or.inl this)
    have hy' : |y| ≤ |y0| + L/2 := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have := abs_sub_abs_le_abs_sub y y0
      linarith
    have h1 : |(k:ℝ)| * L ≤ |y + k*L| + |y| := by
      calc |(k:ℝ)| * L = |(y + k*L) + (-y)| := by
            rw [show y + k*L + -y = k*L by ring, abs_mul, abs_of_pos hL]
        _ ≤ |y + k*L| + |-y| := abs_add_le _ _
        _ = |y + k*L| + |y| := by rw [abs_neg]
    have h3 := mul_le_mul_of_nonneg_right hk' hL.le
    nlinarith
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (ContDiff.sum fun k _ ↦ (hh r).comp (contDiff_id.add contDiff_const)).contDiffAt

lemma w04_coeff_eq (L : ℝ) (hL : 0 < L) (h : ℝ → ℂ) (hz : ∀ x, L/2 ≤ |x| → h x = 0) (n : ℤ) :
    w04c_periodicCoeff L (w04_per L h) n =
      (L⁻¹ : ℂ) * ∫ y in Icc (-L/2) (L/2), h y * character (-((n:ℝ)*y/L)) := by
  unfold w04c_periodicCoeff
  congr 1
  have hper : Function.Periodic (fun y ↦ w04_per L h y * character (-((n:ℝ)*y/L))) L := by
    intro y
    simp only
    rw [w04_per_periodic]
    congr 1
    have : -((n:ℝ)*(y+L)/L) = -((n:ℝ)*y/L) + ((-n : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, w04_char_int]
  have := hper.intervalIntegral_add_eq 0 (-L/2)
  rw [zero_add, show -L/2 + L = L/2 by ring] at this
  rw [this, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  simp only
  rw [w04_per_eq L hL h hz y hy]

/-- Pointwise Fourier inversion on `[-L/2, L/2]` for a smooth function vanishing
outside `(-L/2, L/2)`. -/
lemma w04_inversion (L : ℝ) (hL : 0 < L) (h : ℝ → ℂ) (hh : ∀ r : ℕ, ContDiff ℝ r h)
    (hz : ∀ x, L/2 ≤ |x| → h x = 0) (x : ℝ) (hx : x ∈ Icc (-L/2) (L/2)) :
    HasSum (fun n : ℤ ↦ ((L⁻¹ : ℂ) * ∫ y in Icc (-L/2) (L/2),
      h y * character (-((n:ℝ)*y/L))) * character ((n:ℝ)*x/L)) (h x) := by
  have := (w04c_b09_part1 L hL (w04_per L h) (w04_per_contDiff L hL h hh hz)
    (w04_per_periodic L h)).2.1 x
  rw [w04_per_eq L hL h hz x hx] at this
  simpa only [w04_coeff_eq L hL h hz] using this

/-! ### Fourier series of localized translates: the localized translate integral -/

/-- `∫ ρ(s) Ψ(s+u) e(-w s) ds`. -/
def w04_J (ρ Ψ : ℝ → ℂ) (w u : ℝ) : ℂ := ∫ s, ρ s * Ψ (s+u) * character (-(w*s))

/-- Smooth with all derivatives bounded by `C (1+|x|)^(-N)`. -/
def w04_Nice (N : ℕ) (Ψ : ℝ → ℂ) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r Ψ) ∧
    ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C * (1+|x|)^(-(N:ℤ))

lemma w04_int (f : ℝ → ℂ) (hf : Continuous f) (R : ℝ) (hR : ∀ s, R < |s| → f s = 0) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun x hx ↦ hR x (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx; exact hx)))

lemma w04_weight_le_one (N : ℕ) (x : ℝ) : (1+|x|)^(-(N:ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by linarith [abs_nonneg x]) (by simp)

lemma w04_weight_pos (N : ℕ) (x : ℝ) : 0 < (1+|x|)^(-(N:ℤ)) :=
  zpow_pos (by linarith [abs_nonneg x]) _

lemma w04_Nice.nonneg {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w04_Nice N Ψ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C * (1+|x|)^(-(N:ℤ)) := by
  obtain ⟨C, hC⟩ := hΨ.2 k
  refine ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (w04_weight_pos N x).le

lemma w04_Nice.bdd {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w04_Nice N Ψ) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hΨ.nonneg k
  exact ⟨C, fun x ↦ (hC x).trans (mul_le_of_le_one_right hC0 (w04_weight_le_one N x))⟩

lemma w04_Nice.deriv {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w04_Nice N Ψ) : w04_Nice N (deriv Ψ) := by
  refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
  · have := hΨ.1 (r+1)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at this
    exact this.2.2
  · obtain ⟨C, hC⟩ := hΨ.2 (k+1)
    exact ⟨C, fun x ↦ by rw [← iteratedDeriv_succ']; exact hC x⟩

lemma w04_Nice.iter {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w04_Nice N Ψ) (a : ℕ) :
    w04_Nice N (iteratedDeriv a Ψ) := by
  induction a with
  | zero => simpa using hΨ
  | succ a ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma w04_Nice.zero {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w04_Nice N Ψ) : w04_Nice 0 Ψ := by
  refine ⟨hΨ.1, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hΨ.bdd k
  exact ⟨C, fun x ↦ by simpa using hC x⟩

lemma w04_J_hasDerivAt (ρ Ψ : ℝ → ℂ) (hρc : Continuous ρ) (R : ℝ)
    (hR : ∀ s, R < |s| → ρ s = 0) (hΨ : ContDiff ℝ 1 Ψ) (C : ℝ) (hC : ∀ x, ‖deriv Ψ x‖ ≤ C)
    (w u : ℝ) : HasDerivAt (w04_J ρ Ψ w) (w04_J ρ (deriv Ψ) w u) u := by
  unfold w04_J
  have hρi : Integrable ρ := w04_int ρ hρc R hR
  have hΨc : Continuous Ψ := hΨ.continuous
  have hdc : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hch : Continuous character := continuous_character
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := volume) (x₀ := u)
    (F := fun v s ↦ ρ s * Ψ (s+v) * character (-(w*s)))
    (F' := fun v s ↦ ρ s * deriv Ψ (s+v) * character (-(w*s)))
    (bound := fun s ↦ ‖ρ s‖ * C) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun v ↦
      (by fun_prop : Continuous fun s ↦ ρ s * Ψ (s+v) * character (-(w*s))).aestronglyMeasurable
  · refine w04_int _ (by fun_prop) R (fun s hs ↦ ?_)
    rw [hR s hs]; ring
  · exact (by fun_prop : Continuous fun s ↦
      ρ s * deriv Ψ (s+u) * character (-(w*s))).aestronglyMeasurable
  · refine Eventually.of_forall fun s x _ ↦ ?_
    rw [norm_mul, norm_mul, norm_character, mul_one]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact hρi.norm.mul_const C
  · refine Eventually.of_forall fun s x _ ↦ ?_
    have h1 : HasDerivAt Ψ (deriv Ψ (s+x)) (s+x) :=
      (hΨ.differentiable one_ne_zero (s+x)).hasDerivAt
    exact ((h1.comp_const_add s x).const_mul (ρ s)).mul_const _

lemma w04_J_deriv_eq (ρ Ψ : ℝ → ℂ) (hρc : Continuous ρ) (R : ℝ)
    (hR : ∀ s, R < |s| → ρ s = 0) {N : ℕ} (hΨ : w04_Nice N Ψ) (w : ℝ) :
    deriv (w04_J ρ Ψ w) = w04_J ρ (deriv Ψ) w := by
  obtain ⟨C, hC⟩ := hΨ.bdd 1
  funext u
  exact (w04_J_hasDerivAt ρ Ψ hρc R hR (hΨ.1 1) C (fun x ↦ by simpa using hC x) w u).deriv

lemma w04_J_iter (ρ : ℝ → ℂ) (hρc : Continuous ρ) (R : ℝ)
    (hR : ∀ s, R < |s| → ρ s = 0) {N : ℕ} (w : ℝ) (a : ℕ) :
    ∀ Ψ : ℝ → ℂ, w04_Nice N Ψ → iteratedDeriv a (w04_J ρ Ψ w) = w04_J ρ (iteratedDeriv a Ψ) w := by
  induction a with
  | zero => intro Ψ _; simp
  | succ a ih =>
    intro Ψ hΨ
    rw [iteratedDeriv_succ', w04_J_deriv_eq ρ Ψ hρc R hR hΨ w, ih _ hΨ.deriv,
      ← iteratedDeriv_succ']

lemma w04_weight_cmp (N : ℕ) (R : ℝ) (hR : 0 ≤ R) (s u : ℝ) (hs : |s| ≤ R) :
    (1+|s+u|)^(-(N:ℤ)) ≤ (1+R)^N * (1+|u|)^(-(N:ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have h3 : 1+|u| ≤ (1+R)*(1+|s+u|) := by
    have : |u| ≤ |s+u| + |s| := by
      calc |u| = |(s+u) + (-s)| := by ring_nf
        _ ≤ |s+u| + |-s| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    nlinarith [abs_nonneg (s+u)]
  have h4 : (1+|u|)^N ≤ ((1+R)*(1+|s+u|))^N := pow_le_pow_left₀ (by positivity) h3 N
  rw [mul_pow] at h4
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma w04_iter_zero (f : ℝ → ℂ) (R : ℝ) (hR : ∀ s, R < |s| → f s = 0) (k : ℕ) (s : ℝ)
    (hs : R < |s|) : iteratedDeriv k f s = 0 := by
  have hsub : tsupport f ⊆ Metric.closedBall 0 R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    by_contra h; exact hx (hR x (not_le.mp h))
  have : s ∉ Function.support (iteratedFDeriv ℝ k f) := fun h ↦ by
    have := hsub (support_iteratedFDeriv_subset k h)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this; linarith
  rw [Function.notMem_support] at this
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, this, norm_zero]

lemma w04_h_bound (ρ Ψ : ℝ → ℂ) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ s, R < |s| → ρ s = 0) {N : ℕ} (hΨ : w04_Nice N Ψ) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ u s, ‖iteratedDeriv k (fun s ↦ ρ s * Ψ (s+u)) s‖ ≤
      (Icc (-R) R).indicator (fun _ ↦ K * (1+|u|)^(-(N:ℤ))) s := by
  have hA : ∀ i : ℕ, ∃ A, 0 ≤ A ∧ ∀ s, ‖iteratedDeriv i ρ s‖ ≤ A := by
    intro i
    have hc : Continuous (iteratedDeriv i ρ) := (hρ i).continuous_iteratedDeriv i le_rfl
    have hcs : HasCompactSupport (iteratedDeriv i ρ) :=
      HasCompactSupport.intro (isCompact_closedBall 0 R) (fun x hx ↦ w04_iter_zero ρ R hR i x
        (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx; exact hx))
    obtain ⟨A, hA⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨max A 0, le_max_right _ _, fun s ↦ (hA s).trans (le_max_left _ _)⟩
  choose A hA0 hA using hA
  choose B hB0 hB using hΨ.nonneg
  refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * A i * (B (k-i) * (1+R)^N),
    Finset.sum_nonneg fun i _ ↦ by have := hA0 i; have := hB0 (k-i); positivity, fun u s ↦ ?_⟩
  by_cases hs : |s| ≤ R
  · have hmem : s ∈ Icc (-R) R := abs_le.mp hs
    rw [indicator_of_mem hmem, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hg : ContDiff ℝ k (fun y ↦ Ψ (y+u)) := (hΨ.1 k).comp (contDiff_id.add contDiff_const)
    refine (norm_iteratedFDeriv_mul_le (f := ρ) (g := fun y ↦ Ψ (y+u)) (hρ k) hg s
      le_rfl).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_comp_add_const]
    have h1 := hA i s
    have h2 := (hB (k-i) (s+u)).trans
      (mul_le_mul_of_nonneg_left (w04_weight_cmp N R hR0 s u hs) (hB0 _))
    calc (k.choose i : ℝ) * ‖iteratedDeriv i ρ s‖ * ‖iteratedDeriv (k-i) Ψ (s+u)‖
        ≤ (k.choose i : ℝ) * A i * (B (k-i) * ((1+R)^N * (1+|u|)^(-(N:ℤ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hA0 i))
      _ = _ := by ring
  · rw [indicator_of_notMem (show s ∉ Icc (-R) R from fun h ↦ hs (abs_le.mpr h)),
      w04_iter_zero _ R _ k s (not_le.mp hs), norm_zero]
    intro x hx; rw [hR x hx, zero_mul]

lemma w04_one_add_pow (t : ℝ) (ht : 0 ≤ t) (M : ℕ) : (1+t)^M ≤ 2^M * (1+t^M) := by
  rcases le_total t 1 with h | h
  · calc (1+t)^M ≤ 2^M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ ≤ 2^M * (1+t^M) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht M])
  · calc (1+t)^M ≤ (2*t)^M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ = 2^M * t^M := mul_pow _ _ _
      _ ≤ 2^M * (1+t^M) := by gcongr; linarith

lemma w04_int_ind (k : ℕ) (h : ℝ → ℂ) (R K : ℝ) (hR : 0 ≤ R)
    (hb : ∀ s, ‖iteratedDeriv k h s‖ ≤ (Icc (-R) R).indicator (fun _ ↦ K) s) :
    ∫ s, ‖iteratedDeriv k h s‖ ≤ 2*R*K := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun s ↦ norm_nonneg _)
    ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall hb)).trans (le_of_eq ?_)
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  ring

lemma w04_J_bound (ρ Ψ : ℝ → ℂ) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ s, R < |s| → ρ s = 0) {N : ℕ} (hΨ : w04_Nice N Ψ) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ w u, ‖w04_J ρ Ψ w u‖ ≤ C * (1+|w|)^(-(M:ℤ)) * (1+|u|)^(-(N:ℤ)) := by
  obtain ⟨K0, hK00, hK0⟩ := w04_h_bound ρ Ψ hρ R hR0 hR hΨ 0
  obtain ⟨KM, hKM0, hKM⟩ := w04_h_bound ρ Ψ hρ R hR0 hR hΨ M
  refine ⟨2^M * (2*R*(K0 + KM)), by positivity, fun w u ↦ ?_⟩
  set h : ℝ → ℂ := fun s ↦ ρ s * Ψ (s+u) with hh
  have hsm : ∀ r : ℕ, ContDiff ℝ r h := fun r ↦
    (hρ r).mul ((hΨ.1 r).comp (contDiff_id.add contDiff_const))
  have hz : ∀ s, R < |s| → h s = 0 := fun s hs ↦ by simp [hh, hR s hs]
  have hint : ∀ k : ℕ, Integrable (iteratedDeriv k h) := fun k ↦
    w04_int _ ((hsm k).continuous_iteratedDeriv k le_rfl) R
      (fun s hs ↦ w04_iter_zero h R hz k s hs)
  have hJ : w04_J ρ Ψ w u = 𝓕 h w := by
    rw [Real.fourier_real_eq]; unfold w04_J
    congr 1; funext s
    simp only [Circle.smul_def, smul_eq_mul, hh, character, Real.fourierChar_apply]
    rw [mul_comm]; congr 2; push_cast; ring
  have key := Real.one_add_pow_mul_norm_fourier_le (hsm M) (fun k _ ↦ hint k) w
  set W := (1+|u|)^(-(N:ℤ)) with hWdef
  have hW := w04_weight_pos N u
  have e1 : ∫ v, ‖h v‖ ≤ 2*R*(K0*W) := by
    have := w04_int_ind 0 h R (K0*W) hR0 (hK0 u)
    simpa using this
  have e2 : ∫ v, ‖iteratedDeriv M h v‖ ≤ 2*R*(KM*W) := w04_int_ind M h R (KM*W) hR0 (hKM u)
  have hpi : ((2*Real.pi)^M)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.two_le_pi]))
  have e3 : ((2*Real.pi)^M)⁻¹ * ∫ v, ‖iteratedDeriv M h v‖ ≤ 2*R*(KM*W) :=
    (mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) hpi).trans e2
  have key2 : (1+|w|^M) * ‖w04_J ρ Ψ w u‖ ≤ 2*R*(K0+KM)*W := by
    rw [hJ]; nlinarith
  rw [zpow_neg, zpow_natCast]
  have hp : 0 < (1+|w|)^M := by positivity
  calc ‖w04_J ρ Ψ w u‖ = ((1+|w|)^M)⁻¹ * ((1+|w|)^M * ‖w04_J ρ Ψ w u‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    _ ≤ ((1+|w|)^M)⁻¹ * (2^M * (2*R*(K0+KM)*W)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp.le)
        calc (1+|w|)^M * ‖w04_J ρ Ψ w u‖ ≤ (2^M * (1+|w|^M)) * ‖w04_J ρ Ψ w u‖ := by
              gcongr; exact w04_one_add_pow _ (abs_nonneg _) M
          _ = 2^M * ((1+|w|^M) * ‖w04_J ρ Ψ w u‖) := by ring
          _ ≤ 2^M * (2*R*(K0+KM)*W) := by gcongr
    _ = _ := by ring

lemma w04_fourier_conv (g Ψ : ℝ → ℂ) (hg : Continuous g) (R : ℝ)
    (hgR : ∀ s, R < |s| → g s = 0) (hΨ : Integrable Ψ) (hΨc : Continuous Ψ) (ξ : ℝ) :
    fourier1 (fun u ↦ ∫ s, g s * Ψ (s+u)) ξ = (∫ s, g s * character (s*ξ)) * fourier1 Ψ ξ := by
  have hgi : Integrable g := w04_int g hg R hgR
  have hch : Continuous character := continuous_character
  have hinner : ∀ s, ∫ u, g s * Ψ (s+u) * character (-u*ξ) =
      g s * character (s*ξ) * fourier1 Ψ ξ := by
    intro s
    have h2 : ∫ u, Ψ (s+u) * character (-(s+u)*ξ) = ∫ v, Ψ v * character (-v*ξ) :=
      integral_add_left_eq_self (μ := volume) (fun v ↦ Ψ v * character (-v*ξ)) s
    calc ∫ u, g s * Ψ (s+u) * character (-u*ξ)
        = ∫ u, (g s * character (s*ξ)) * (Ψ (s+u) * character (-(s+u)*ξ)) := by
          congr 1; funext u
          rw [show -u*ξ = s*ξ + (-(s+u)*ξ) by ring, character_add]; ring
      _ = (g s * character (s*ξ)) * ∫ u, Ψ (s+u) * character (-(s+u)*ξ) :=
          integral_const_mul _ _
      _ = _ := by rw [h2]; rfl
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ g p.2 * Ψ (p.2+p.1) * character (-p.1*ξ)) := by
    fun_prop
  have hint : Integrable (Function.uncurry fun u s ↦ g s * Ψ (s+u) * character (-u*ξ))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun u s ↦ g s * Ψ (s+u) * character (-u*ξ))
        (volume.prod volume) := hc2.aestronglyMeasurable
    rw [integrable_prod_iff' hm]
    constructor
    · refine Eventually.of_forall fun s ↦ ?_
      refine Integrable.mono' ((hΨ.comp_add_left s).norm.const_mul ‖g s‖)
        (by fun_prop : Continuous fun u ↦ g s * Ψ (s+u) * character (-u*ξ)).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      simp only [Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, norm_character, mul_one]
    · refine (hgi.norm.mul_const (∫ v, ‖Ψ v‖)).congr (Eventually.of_forall fun s ↦ ?_)
      show _ = ∫ u, ‖g s * Ψ (s+u) * character (-u*ξ)‖
      simp_rw [norm_mul, norm_character, mul_one]
      rw [integral_const_mul]
      congr 1
      exact (integral_add_left_eq_self (μ := volume) (fun v ↦ ‖Ψ v‖) s).symm
  show ∫ u, (∫ s, g s * Ψ (s+u)) * character (-u*ξ) = _
  calc ∫ u, (∫ s, g s * Ψ (s+u)) * character (-u*ξ)
      = ∫ u, ∫ s, g s * Ψ (s+u) * character (-u*ξ) := by
        congr 1; funext u; rw [← integral_mul_const]
    _ = ∫ s, ∫ u, g s * Ψ (s+u) * character (-u*ξ) := integral_integral_swap hint
    _ = ∫ s, g s * character (s*ξ) * fourier1 Ψ ξ := by
        congr 1; funext s; exact hinner s
    _ = _ := integral_mul_const _ _

lemma w05_conj_char (u : ℝ) : conj (character u) = character (-u) := by
  unfold character; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- The coordinate equivalence `Plane ≃ ℝ × ℝ`. -/
def w05_e : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma w05_e_apply (y : Plane) : w05_e y = (y 0, y 1) := rfl

lemma w05_e_symm_apply (a b : ℝ) : w05_e.symm (a, b) = point a b := by
  apply w05_e.injective
  rw [MeasurableEquiv.apply_symm_apply, w05_e_apply]
  simp [point]

lemma w05_mp : MeasurePreserving w05_e volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma w05_integral (F : ℝ × ℝ → ℂ) : ∫ y : Plane, F (y 0, y 1) = ∫ p, F p :=
  w05_mp.integral_comp' F

lemma w05_lintegral (F : ℝ × ℝ → ℝ≥0∞) : ∫⁻ y : Plane, F (y 0, y 1) = ∫⁻ p, F p :=
  w05_mp.lintegral_comp_emb w05_e.measurableEmbedding F

lemma w05_cont0 : Continuous (fun y : Plane ↦ y 0) := by fun_prop

lemma w05_cont1 : Continuous (fun y : Plane ↦ y 1) := by fun_prop

/-- Tensor product of two functions on the line. -/
def w05_T (f g : ℝ → ℂ) (y : Plane) : ℂ := f (y 0) * g (y 1)

lemma w05_T_eLpNorm (f g : ℝ → ℂ) (hfc : Continuous f) (hgc : Continuous g) :
    eLpNorm (w05_T f g) 2 volume = eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hf : AEStronglyMeasurable f := hfc.aestronglyMeasurable
  have hg : AEStronglyMeasurable g := hgc.aestronglyMeasurable
  have hT : AEStronglyMeasurable (w05_T f g) :=
    ((hfc.comp w05_cont0).mul (hgc.comp w05_cont1)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hT,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  have : ∫⁻ y : Plane, ‖w05_T f g y‖ₑ ^ (2:ℝ≥0∞).toReal =
      ∫⁻ y : Plane, (fun p : ℝ × ℝ ↦ ‖f p.1‖ₑ ^ (2:ℝ≥0∞).toReal * ‖g p.2‖ₑ ^ (2:ℝ≥0∞).toReal)
        (y 0, y 1) := by
    congr 1; funext y
    simp only [w05_T, enorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rw [this]
  exact (w05_lintegral _).trans (lintegral_prod_mul (hf.enorm.pow_const _) (hg.enorm.pow_const _))

lemma w05_T_fourier (f g : ℝ → ℂ) (ξ : Plane) :
    fourier2 (w05_T f g) ξ = fourier1 f (ξ 0) * fourier1 g (ξ 1) := by
  unfold fourier2 fourier1
  have : ∀ x : Plane, w05_T f g x * character (-(x 0 * ξ 0 + x 1 * ξ 1)) =
      (fun p : ℝ × ℝ ↦ (f p.1 * character (-p.1 * ξ 0)) * (g p.2 * character (-p.2 * ξ 1)))
        (x 0, x 1) := by
    intro x
    simp only [w05_T]
    rw [show -(x 0 * ξ 0 + x 1 * ξ 1) = -x 0 * ξ 0 + -x 1 * ξ 1 by ring, character_add]
    ring
  set F : ℝ × ℝ → ℂ := fun p ↦ (f p.1 * character (-p.1 * ξ 0)) * (g p.2 * character (-p.2 * ξ 1))
    with hF
  calc ∫ x : Plane, w05_T f g x * character (-(x 0 * ξ 0 + x 1 * ξ 1))
      = ∫ x : Plane, F (x 0, x 1) := by congr 1; funext x; exact this x
    _ = ∫ p, F p := w05_integral F
    _ = _ := integral_prod_mul (fun a ↦ f a * character (-a * ξ 0))
      (fun b ↦ g b * character (-b * ξ 1))

lemma w05_T_tsupport (f g : ℝ → ℂ) :
    tsupport (fourier2 (w05_T f g)) ⊆
      {ξ : Plane | ξ 0 ∈ tsupport (fourier1 f) ∧ ξ 1 ∈ tsupport (fourier1 g)} := by
  refine closure_minimal (fun ξ hξ ↦ ?_)
    (((isClosed_tsupport _).preimage w05_cont0).inter ((isClosed_tsupport _).preimage w05_cont1))
  rw [Function.mem_support, w05_T_fourier] at hξ
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hξ), subset_tsupport _ (right_ne_zero_of_mul hξ)⟩

lemma w05_comp_proj (f : ℝ → ℂ) (i : Fin 2) (r : ℕ) (hf : ContDiff ℝ r f) (y : Plane) :
    ‖iteratedFDeriv ℝ r (fun y : Plane ↦ f (y i)) y‖ ≤ ‖iteratedDeriv r f (y i)‖ := by
  have e : (fun y : Plane ↦ f (y i)) = f ∘ (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le y i)
  have hprod : ∏ _j : Fin r, ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
    by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hp
  calc ‖iteratedFDeriv ℝ r f ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y)‖ *
        ∏ _j : Fin r, ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖
      ≤ ‖iteratedFDeriv ℝ r f ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedDeriv r f (y i)‖ := by
        rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]; rfl

lemma w05_T_contDiff {n : WithTop ℕ∞} (f g : ℝ → ℂ) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (w05_T f g) :=
  (hf.comp (EuclideanSpace.proj (0:Fin 2) : Plane →L[ℝ] ℝ).contDiff).mul
    (hg.comp (EuclideanSpace.proj (1:Fin 2) : Plane →L[ℝ] ℝ).contDiff)

lemma w05_T_deriv (f g : ℝ → ℂ) (r : ℕ) (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (y : Plane) :
    ‖iteratedFDeriv ℝ r (w05_T f g) y‖ ≤ ∑ i ∈ Finset.range (r+1),
      (r.choose i : ℝ) * ‖iteratedDeriv i f (y 0)‖ * ‖iteratedDeriv (r-i) g (y 1)‖ := by
  have hf' : ContDiff ℝ r (fun y : Plane ↦ f (y 0)) :=
    hf.comp (EuclideanSpace.proj (0:Fin 2) : Plane →L[ℝ] ℝ).contDiff
  have hg' : ContDiff ℝ r (fun y : Plane ↦ g (y 1)) :=
    hg.comp (EuclideanSpace.proj (1:Fin 2) : Plane →L[ℝ] ℝ).contDiff
  refine (norm_iteratedFDeriv_mul_le (f := fun y : Plane ↦ f (y 0)) (g := fun y : Plane ↦ g (y 1))
    hf' hg' y le_rfl).trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 := w05_comp_proj f 0 i (hf.of_le (by exact_mod_cast hi')) y
  have h2 := w05_comp_proj g 1 (r-i) (hg.of_le (by exact_mod_cast Nat.sub_le r i)) y
  gcongr

lemma w05_norm_le (y : Plane) : ‖y‖ ≤ |y 0| + |y 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  calc Real.sqrt (|y 0|^2 + |y 1|^2) ≤ Real.sqrt ((|y 0| + |y 1|)^2) :=
        Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)])
    _ = |y 0| + |y 1| := Real.sqrt_sq (by positivity)

/-- Tensor product of two Schwartz functions. -/
def w05_TS (f g : SchwartzMap ℝ ℂ) : SchwartzMap Plane ℂ where
  toFun := w05_T f g
  smooth' := w05_T_contDiff f g (f.smooth ⊤) (g.smooth ⊤)
  decay' := by
    intro k n
    set Sf : ℕ → ℝ := fun i ↦ 2^k * (Finset.Iic (k,i)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
    set Sg : ℕ → ℝ := fun i ↦ 2^k * (Finset.Iic (k,i)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) g
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * Sf i * Sg (n-i), fun y ↦ ?_⟩
    have hf1 : ∀ i x, (1+|x|)^k * ‖iteratedDeriv i f x‖ ≤ Sf i := fun i x ↦ by
      have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,i)) le_rfl le_rfl f x
      rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at this
    have hg1 : ∀ i x, (1+|x|)^k * ‖iteratedDeriv i g x‖ ≤ Sg i := fun i x ↦ by
      have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,i)) le_rfl le_rfl g x
      rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at this
    have hy : ‖y‖^k ≤ (1+|y 0|)^k * (1+|y 1|)^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by nlinarith [w05_norm_le y, abs_nonneg (y 0), abs_nonneg (y 1)]) k
    have hD := w05_T_deriv f g n ((f.smooth ⊤).of_le (by exact_mod_cast le_top))
      ((g.smooth ⊤).of_le (by exact_mod_cast le_top)) y
    calc ‖y‖^k * ‖iteratedFDeriv ℝ n (w05_T f g) y‖
        ≤ (1+|y 0|)^k * (1+|y 1|)^k * ∑ i ∈ Finset.range (n+1),
            (n.choose i : ℝ) * ‖iteratedDeriv i f (y 0)‖ * ‖iteratedDeriv (n-i) g (y 1)‖ :=
          mul_le_mul hy hD (norm_nonneg _) (by positivity)
      _ = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
            ((1+|y 0|)^k * ‖iteratedDeriv i f (y 0)‖) *
            ((1+|y 1|)^k * ‖iteratedDeriv (n-i) g (y 1)‖) := by
          rw [Finset.mul_sum]; congr 1; funext i; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have := hf1 i (y 0); have := hg1 (n-i) (y 1)
          gcongr

/-- `L²` bound from pointwise decay. -/
lemma w05_L2 (f : ℝ → ℂ) (hf : Continuous f) (K s z : ℝ) (hs : 0 < s) (hK : 0 ≤ K)
    (hb : ∀ y, ‖f y‖ ≤ K * (1+|y-z|/s)^(-1:ℤ)) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (K * Real.sqrt (s * Real.pi)) := by
  have hint : Integrable (fun y : ℝ ↦ K^2 * (1 + ((y-z)/s)^2)⁻¹) := by
    have h1 : Integrable (fun y : ℝ ↦ (1 + (y/s)^2)⁻¹) := by
      simpa using (integrable_inv_one_add_sq.comp_div hs.ne')
    exact (h1.comp_sub_right z).const_mul _
  have hval : ∫ y : ℝ, K^2 * (1 + ((y-z)/s)^2)⁻¹ = K^2 * (s * Real.pi) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_sub_right_eq_self (fun y ↦ (1 + (y/s)^2)⁻¹) z,
      Measure.integral_comp_div (fun y ↦ (1 + y^2)⁻¹) s, integral_univ_inv_one_add_sq, abs_of_pos hs,
      smul_eq_mul]
  have hpt : ∀ y, ‖f y‖ₑ ^ (2:ℝ≥0∞).toReal ≤ ENNReal.ofReal (K^2 * (1 + ((y-z)/s)^2)⁻¹) := by
    intro y
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have ht : 0 ≤ |y-z|/s := by positivity
    have h1 := hb y
    rw [zpow_neg_one] at h1
    have h2 : ‖f y‖^(2:ℝ) = ‖f y‖^2 := by norm_cast
    rw [h2]
    have h3 : ‖f y‖^2 ≤ (K * (1+|y-z|/s)⁻¹)^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h3.trans ?_
    rw [mul_pow, inv_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    have : ((y-z)/s)^2 = (|y-z|/s)^2 := by rw [div_pow, div_pow, sq_abs]
    rw [this]; nlinarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  calc (∫⁻ y, ‖f y‖ₑ ^ (2:ℝ≥0∞).toReal) ^ (1 / (2:ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal (K^2 * (s * Real.pi))) ^ (1 / (2:ℝ≥0∞).toReal) := by
        gcongr
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun y ↦ by positivity)]
        exact lintegral_mono hpt
    _ = ENNReal.ofReal (K * Real.sqrt (s * Real.pi)) := by
        rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hK]

lemma w05_holder (G H : Plane → ℂ) (hG : MemLp G 2 volume) (hH : MemLp H 2 volume) :
    Integrable (fun Y ↦ G Y * H Y) ∧
      ∫ Y, ‖G Y * H Y‖ ≤ (eLpNorm G 2 volume).toReal * (eLpNorm H 2 volume).toReal := by
  have hm : MemLp (G * H) 1 volume := hG.mul hH
  have hi : Integrable (fun Y ↦ G Y * H Y) := memLp_one_iff_integrable.mp hm
  refine ⟨hi, ?_⟩
  have h1 : eLpNorm (fun Y ↦ G Y * H Y) 1 volume ≤ 1 * eLpNorm G 2 volume * eLpNorm H 2 volume :=
    eLpNorm_le_eLpNorm_mul_eLpNorm (fun a b : ℂ ↦ a * b) 1 (by fun_prop)
      hG.aestronglyMeasurable hH.aestronglyMeasurable
      (Eventually.of_forall fun Y ↦ by simp [nnnorm_mul])
  rw [one_mul] at h1
  rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hG.eLpNorm_ne_top hH.eLpNorm_ne_top) h1
  exact hi.aestronglyMeasurable

/-! ### Horizontal packet expansion: the localized translate integral -/

/-- `∫ ρ(s) Ψ(s+u) e(-w s) ds`. -/
def w05_J (ρ Ψ : ℝ → ℂ) (w u : ℝ) : ℂ := ∫ s, ρ s * Ψ (s+u) * character (-(w*s))

/-- Smooth with all derivatives bounded by `C (1+|x|)^(-N)`. -/
def w05_Nice (N : ℕ) (Ψ : ℝ → ℂ) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r Ψ) ∧
    ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C * (1+|x|)^(-(N:ℤ))

lemma w05_int (f : ℝ → ℂ) (hf : Continuous f) (R : ℝ) (hR : ∀ s, R < |s| → f s = 0) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun x hx ↦ hR x (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx; exact hx)))

lemma w05_weight_le_one (N : ℕ) (x : ℝ) : (1+|x|)^(-(N:ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by linarith [abs_nonneg x]) (by simp)

lemma w05_weight_pos (N : ℕ) (x : ℝ) : 0 < (1+|x|)^(-(N:ℤ)) :=
  zpow_pos (by linarith [abs_nonneg x]) _

lemma w05_Nice.nonneg {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w05_Nice N Ψ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C * (1+|x|)^(-(N:ℤ)) := by
  obtain ⟨C, hC⟩ := hΨ.2 k
  refine ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (w05_weight_pos N x).le

lemma w05_Nice.bdd {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w05_Nice N Ψ) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hΨ.nonneg k
  exact ⟨C, fun x ↦ (hC x).trans (mul_le_of_le_one_right hC0 (w05_weight_le_one N x))⟩

lemma w05_Nice.deriv {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w05_Nice N Ψ) : w05_Nice N (deriv Ψ) := by
  refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
  · have := hΨ.1 (r+1)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at this
    exact this.2.2
  · obtain ⟨C, hC⟩ := hΨ.2 (k+1)
    exact ⟨C, fun x ↦ by rw [← iteratedDeriv_succ']; exact hC x⟩

lemma w05_Nice.iter {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w05_Nice N Ψ) (a : ℕ) :
    w05_Nice N (iteratedDeriv a Ψ) := by
  induction a with
  | zero => simpa using hΨ
  | succ a ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma w05_Nice.zero {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w05_Nice N Ψ) : w05_Nice 0 Ψ := by
  refine ⟨hΨ.1, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hΨ.bdd k
  exact ⟨C, fun x ↦ by simpa using hC x⟩

lemma w05_J_hasDerivAt (ρ Ψ : ℝ → ℂ) (hρc : Continuous ρ) (R : ℝ)
    (hR : ∀ s, R < |s| → ρ s = 0) (hΨ : ContDiff ℝ 1 Ψ) (C : ℝ) (hC : ∀ x, ‖deriv Ψ x‖ ≤ C)
    (w u : ℝ) : HasDerivAt (w05_J ρ Ψ w) (w05_J ρ (deriv Ψ) w u) u := by
  unfold w05_J
  have hρi : Integrable ρ := w05_int ρ hρc R hR
  have hΨc : Continuous Ψ := hΨ.continuous
  have hdc : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hch : Continuous character := continuous_character
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := volume) (x₀ := u)
    (F := fun v s ↦ ρ s * Ψ (s+v) * character (-(w*s)))
    (F' := fun v s ↦ ρ s * deriv Ψ (s+v) * character (-(w*s)))
    (bound := fun s ↦ ‖ρ s‖ * C) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun v ↦
      (by fun_prop : Continuous fun s ↦ ρ s * Ψ (s+v) * character (-(w*s))).aestronglyMeasurable
  · refine w05_int _ (by fun_prop) R (fun s hs ↦ ?_)
    rw [hR s hs]; ring
  · exact (by fun_prop : Continuous fun s ↦
      ρ s * deriv Ψ (s+u) * character (-(w*s))).aestronglyMeasurable
  · refine Eventually.of_forall fun s x _ ↦ ?_
    rw [norm_mul, norm_mul, norm_character, mul_one]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact hρi.norm.mul_const C
  · refine Eventually.of_forall fun s x _ ↦ ?_
    have h1 : HasDerivAt Ψ (deriv Ψ (s+x)) (s+x) :=
      (hΨ.differentiable one_ne_zero (s+x)).hasDerivAt
    exact ((h1.comp_const_add s x).const_mul (ρ s)).mul_const _

lemma w05_J_deriv_eq (ρ Ψ : ℝ → ℂ) (hρc : Continuous ρ) (R : ℝ)
    (hR : ∀ s, R < |s| → ρ s = 0) {N : ℕ} (hΨ : w05_Nice N Ψ) (w : ℝ) :
    deriv (w05_J ρ Ψ w) = w05_J ρ (deriv Ψ) w := by
  obtain ⟨C, hC⟩ := hΨ.bdd 1
  funext u
  exact (w05_J_hasDerivAt ρ Ψ hρc R hR (hΨ.1 1) C (fun x ↦ by simpa using hC x) w u).deriv

lemma w05_J_contDiff (ρ : ℝ → ℂ) (hρc : Continuous ρ) (R : ℝ)
    (hR : ∀ s, R < |s| → ρ s = 0) {N : ℕ} (w : ℝ) (r : ℕ) :
    ∀ Ψ : ℝ → ℂ, w05_Nice N Ψ → ContDiff ℝ r (w05_J ρ Ψ w) := by
  have hdiff : ∀ Ψ : ℝ → ℂ, w05_Nice N Ψ → Differentiable ℝ (w05_J ρ Ψ w) := by
    intro Ψ hΨ u
    obtain ⟨C, hC⟩ := hΨ.bdd 1
    exact (w05_J_hasDerivAt ρ Ψ hρc R hR (hΨ.1 1) C (fun x ↦ by simpa using hC x) w u
      ).differentiableAt
  induction r with
  | zero => intro Ψ hΨ; exact contDiff_zero.mpr (hdiff Ψ hΨ).continuous
  | succ r ih =>
    intro Ψ hΨ
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff Ψ hΨ, by simp, ?_⟩
    rw [w05_J_deriv_eq ρ Ψ hρc R hR hΨ w]
    exact ih _ hΨ.deriv

lemma w05_b_smooth (Ψ : SchwartzMap ℝ ℂ) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (n : ℤ) (r : ℕ) : ContDiff ℝ r (translateFourierCoeff ρ Ψ n) := by
  have hρz : ∀ s, 1 < |s| → ρ s = 0 := by
    intro s hs
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have := hρ.2.2 h
    rw [mem_Ioo] at this
    rcases lt_abs.mp hs with h1 | h1 <;> linarith
  have hΨs : ∀ r : ℕ, ContDiff ℝ r (Ψ : ℝ → ℂ) := fun r ↦
    (Ψ.smooth ⊤).of_le (by exact_mod_cast le_top)
  have hnice : w05_Nice 0 Ψ := ⟨hΨs, fun k ↦
    ⟨(Finset.Iic (0,k)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) Ψ, fun x ↦ by
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (0,k)) le_rfl le_rfl Ψ x
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
      simpa using h⟩⟩
  have hform : translateFourierCoeff ρ Ψ n =
      w05_J (fun s ↦ (1/2:ℂ) * ρ s * character (-(n:ℝ)*s/2)) Ψ 0 := by
    funext u; unfold translateFourierCoeff w05_J
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_const_mul]
    · congr 1; funext s
      simp only [zero_mul, neg_zero]
      rw [show character 0 = 1 by simp [character]]; ring
    · intro s hs
      have : 1 < |s| := by
        by_contra h; push Not at h; exact hs (abs_le.mp h)
      rw [hρz s this]; ring
  rw [hform]
  have hch := continuous_character
  exact w05_J_contDiff _ (by have := (hρ.1 0).continuous; fun_prop) 1
    (fun s hs ↦ by rw [hρz s hs]; ring) 0 r Ψ hnice

lemma w05_char_lin (τ : ℝ) : (fun y : ℝ ↦ character (τ*y)) =
    fun y : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * τ) * (y:ℂ)) := by
  funext y; unfold character; congr 1; push_cast; ring

lemma w05_exp_hasDerivAt (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul c
  have := h1.cexp
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

lemma w05_char_iter (τ : ℝ) (j : ℕ) : iteratedDeriv j (fun y : ℝ ↦ character (τ*y)) =
    fun y ↦ (2 * Real.pi * Complex.I * τ)^j * character (τ*y) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y ↦ character (τ*y))
      ((2 * Real.pi * Complex.I * τ) * character (τ*y)) y := by
    intro y
    rw [w05_char_lin, congr_fun (w05_char_lin τ) y]
    exact w05_exp_hasDerivAt _ y
  induction j with
  | zero => funext y; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    rw [((hd y).const_mul ((2 * Real.pi * Complex.I * τ)^j)).deriv]
    ring

lemma w05_char_iter_norm (τ : ℝ) (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j (fun y : ℝ ↦ character (τ*y)) y‖ = (2 * Real.pi * |τ|)^j := by
  rw [w05_char_iter, norm_mul, norm_character, mul_one, norm_pow]
  congr 1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  ring

lemma w05_char_smooth (τ : ℝ) (r : ℕ) : ContDiff ℝ r (fun y : ℝ ↦ character (τ*y)) := by
  rw [w05_char_lin]; exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- The reflected, dilated, conjugated coefficient function. -/
def w05_G (b : ℝ → ℂ) (s z : ℝ) (y : ℝ) : ℂ := conj (b ((z - y)/s))

lemma w05_G_eq (b : ℝ → ℂ) (s z : ℝ) : w05_G b s z =
    (Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ) ∘ (fun y ↦ (fun t ↦ b (t + z/s)) ((-s⁻¹) * y)) := by
  funext y; simp only [w05_G, Function.comp_apply, Complex.conjLIE_apply]
  congr 2; ring

lemma w05_G_smooth (b : ℝ → ℂ) (hb : ∀ r : ℕ, ContDiff ℝ r b) (s z : ℝ) (r : ℕ) :
    ContDiff ℝ r (w05_G b s z) := by
  rw [w05_G_eq]
  exact (Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ).contDiff.comp
    ((hb r).comp ((contDiff_const.mul contDiff_id).add contDiff_const))

lemma w05_G_iter (b : ℝ → ℂ) (hb : ∀ r : ℕ, ContDiff ℝ r b) (s z : ℝ) (hs : 0 < s) (a : ℕ)
    (y : ℝ) : ‖iteratedDeriv a (w05_G b s z) y‖ = s⁻¹^a * ‖iteratedDeriv a b ((z-y)/s)‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, w05_G_eq,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_comp_const_smul (f := fun t ↦ b (t + z/s))
      (by exact (hb a).comp (contDiff_id.add contDiff_const)),
    iteratedDeriv_comp_add_const, norm_smul, norm_pow, norm_neg, norm_inv, Real.norm_eq_abs,
    abs_of_pos hs]
  congr 3; field_simp; ring_nf

/-- The horizontal factor `c e(τ y) conj(b((z-y)/s))`. -/
def w05_h (b : ℝ → ℂ) (s τ z c : ℝ) (y : ℝ) : ℂ :=
  (c:ℂ) * (character (τ*y) * w05_G b s z y)

lemma w05_h_smooth (b : ℝ → ℂ) (hb : ∀ r : ℕ, ContDiff ℝ r b) (s τ z c : ℝ) (r : ℕ) :
    ContDiff ℝ r (w05_h b s τ z c) :=
  contDiff_const.mul ((w05_char_smooth τ r).mul (w05_G_smooth b hb s z r))

lemma w05_h_decay (b : ℝ → ℂ) (hb : ∀ r : ℕ, ContDiff ℝ r b)
    (hbd : ∀ a N : ℕ, ∃ K, ∀ u, ‖iteratedDeriv a b u‖ ≤ K * (1+|u|)^(-(N:ℤ)))
    (s τ z c : ℝ) (hs : 0 < s) (k m : ℕ) :
    ∃ C, ∀ y : ℝ, ‖y‖^k * ‖iteratedFDeriv ℝ m (w05_h b s τ z c) y‖ ≤ C := by
  have hK : ∀ a : ℕ, ∃ K, 0 ≤ K ∧ ∀ u, ‖iteratedDeriv a b u‖ ≤ K * (1+|u|)^(-(k:ℤ)) := by
    intro a
    obtain ⟨K, hK⟩ := hbd a k
    refine ⟨max K 0, le_max_right _ _, fun u ↦ (hK u).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (w05_weight_pos k u).le
  choose K hK0 hK using hK
  refine ⟨‖(c:ℂ)‖ * ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * (2 * Real.pi * |τ|)^i *
    (s⁻¹^(m-i) * K (m-i) * (1+|z|+s)^k), fun y ↦ ?_⟩
  set w := (z-y)/s with hw
  have hyw : (1+|y|) ≤ (1+|z|+s) * (1+|w|) := by
    have : |y| ≤ |z| + s*|w| := by
      rw [hw, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne']
      have := abs_sub_abs_le_abs_sub y z
      have := abs_sub_comm y z
      linarith [abs_nonneg (z-y)]
    nlinarith [abs_nonneg w, abs_nonneg z]
  have hyk : ‖y‖^k * (1+|w|)^(-(k:ℤ)) ≤ (1+|z|+s)^k := by
    rw [Real.norm_eq_abs, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [abs_nonneg w]) k
  have hEG : ContDiff ℝ m (fun y ↦ character (τ*y) * w05_G b s z y) :=
    (w05_char_smooth τ m).mul (w05_G_smooth b hb s z m)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  unfold w05_h
  rw [iteratedDeriv_const_mul _ hEG.contDiffAt, norm_mul, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hL := norm_iteratedFDeriv_mul_le (f := fun y ↦ character (τ*y)) (g := w05_G b s z)
    (w05_char_smooth τ m) (w05_G_smooth b hb s z m) y (le_refl (m:WithTop ℕ∞))
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, w05_char_iter_norm,
    w05_G_iter b hb s z hs] at hL
  calc ‖y‖^k * (‖(c:ℂ)‖ * ‖iteratedFDeriv ℝ m (fun y ↦ character (τ*y) * w05_G b s z y) y‖)
      ≤ ‖y‖^k * (‖(c:ℂ)‖ * ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * (2 * Real.pi * |τ|)^i *
          (s⁻¹^(m-i) * ‖iteratedDeriv (m-i) b w‖)) := by
        gcongr
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hL
    _ = ‖(c:ℂ)‖ * ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * (2 * Real.pi * |τ|)^i *
          (s⁻¹^(m-i) * (‖y‖^k * ‖iteratedDeriv (m-i) b w‖)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1; funext i; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine Finset.sum_le_sum fun i _ ↦ ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ‖y‖^k * ‖iteratedDeriv (m-i) b w‖ ≤ ‖y‖^k * (K (m-i) * (1+|w|)^(-(k:ℤ))) :=
              mul_le_mul_of_nonneg_left (hK _ w) (by positivity)
          _ = K (m-i) * (‖y‖^k * (1+|w|)^(-(k:ℤ))) := by ring
          _ ≤ K (m-i) * (1+|z|+s)^k := mul_le_mul_of_nonneg_left hyk (hK0 _)

/-- The horizontal factor as a Schwartz function. -/
def w05_hS (b : ℝ → ℂ) (hb : ∀ r : ℕ, ContDiff ℝ r b)
    (hbd : ∀ a N : ℕ, ∃ K, ∀ u, ‖iteratedDeriv a b u‖ ≤ K * (1+|u|)^(-(N:ℤ)))
    (s τ z c : ℝ) (hs : 0 < s) : SchwartzMap ℝ ℂ where
  toFun := w05_h b s τ z c
  smooth' := contDiff_infty.2 (w05_h_smooth b hb s τ z c)
  decay' := w05_h_decay b hb hbd s τ z c hs

lemma w05_h_fourier (b : ℝ → ℂ) (s τ z c : ℝ) (hs : 0 < s) (ξ : ℝ) :
    fourier1 (w05_h b s τ z c) ξ =
      (c:ℂ) * s * character ((τ - ξ)*z) * conj (fourier1 b (s*(ξ-τ))) := by
  unfold fourier1 w05_h w05_G
  set F : ℝ → ℂ := fun w ↦ character ((τ - ξ)*z) * conj (b w * character (-w * (s*(ξ-τ))))
    with hF
  have e1 : ∀ y, (c:ℂ) * (character (τ*y) * conj (b ((z-y)/s))) * character (-y*ξ) =
      (c:ℂ) * (fun t ↦ F (t/s)) (z - y) := by
    intro y
    simp only [hF, map_mul, w05_conj_char]
    have e2 : -(-((z-y)/s) * (s*(ξ-τ))) = (z - y)*(ξ-τ) := by field_simp
    rw [e2]
    have e3 : character (τ*y) * character (-y*ξ) =
        character ((τ - ξ)*z) * character ((z-y)*(ξ-τ)) := by
      rw [← character_add, ← character_add]; congr 1; ring
    calc (c:ℂ) * (character (τ*y) * conj (b ((z-y)/s))) * character (-y*ξ)
        = (c:ℂ) * ((character (τ*y) * character (-y*ξ)) * conj (b ((z-y)/s))) := by ring
      _ = _ := by rw [e3]; ring
  simp_rw [e1]
  have hsub := integral_sub_left_eq_self (fun t ↦ F (t/s)) volume z
  rw [integral_const_mul, hsub,
    Measure.integral_comp_div F s, abs_of_pos hs, hF, integral_const_mul, integral_conj]
  simp only [Complex.real_smul]
  ring

lemma w05_h_L2 (b : ℝ → ℂ) (hbc : Continuous b) (B : ℝ) (hB0 : 0 ≤ B)
    (hb : ∀ u, ‖b u‖ ≤ B * (1+|u|)^(-1:ℤ)) (s τ z c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) :
    eLpNorm (w05_h b s τ z c) 2 volume ≤ ENNReal.ofReal (c * B * Real.sqrt (s * Real.pi)) := by
  have hch := continuous_character
  apply w05_L2 _ (by unfold w05_h w05_G; fun_prop) (c*B) s z hs (by positivity)
  intro y
  unfold w05_h w05_G
  rw [norm_mul, norm_mul, norm_character, one_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (hb _).trans (le_of_eq ?_)
  congr 3
  rw [abs_div, abs_of_pos hs, abs_sub_comm]

lemma w05_cG_bound (b : ℝ → ℂ) (hb : ∀ r : ℕ, ContDiff ℝ r b) (s z : ℝ) (hs : 0 < s)
    (c K M : ℝ) (hc : 0 ≤ c) (a : ℕ)
    (hba : ∀ u, ‖iteratedDeriv a b u‖ ≤ K * M * (1+|u|)^(-40:ℤ))
    (hcM : c * M = s^(-(1/2:ℝ))) (y : ℝ) :
    ‖iteratedDeriv a (fun y ↦ (c:ℂ) * w05_G b s z y) y‖ ≤
      K * s^(-(1/2:ℝ) - a) * (1+|y-z|/s)^(-40:ℤ) := by
  rw [iteratedDeriv_const_mul _ (w05_G_smooth b hb s z a).contDiffAt, norm_mul,
    w05_G_iter b hb s z hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hw : |(z-y)/s| = |y-z|/s := by rw [abs_div, abs_of_pos hs, abs_sub_comm]
  have h1 := hba ((z-y)/s)
  rw [hw] at h1
  have hsa : s⁻¹^a = s^(-(a:ℝ)) := by
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, inv_pow]
  have hsplit : s^(-(1/2:ℝ) - a) = s^(-(1/2:ℝ)) * s^(-(a:ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hs]
  rw [hsa, hsplit, ← hcM]
  have hpos : 0 ≤ s^(-(a:ℝ)) := by positivity
  calc c * (s^(-(a:ℝ)) * ‖iteratedDeriv a b ((z-y)/s)‖)
      ≤ c * (s^(-(a:ℝ)) * (K * M * (1+|y-z|/s)^(-40:ℤ))) := by gcongr
    _ = K * (c * M * s^(-(a:ℝ))) * (1+|y-z|/s)^(-40:ℤ) := by ring

lemma w05_weight_mul (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : γ ≤ α + β) :
    (1+α)^(-40:ℤ) * (1+β)^(-40:ℤ) ≤ (1+γ)^(-40:ℤ) := by
  rw [← mul_zpow, show (-40:ℤ) = -((40:ℕ):ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

lemma w05_adapted (b : ℝ → ℂ) (hb : ∀ r : ℕ, ContDiff ℝ r b) (s τ z c : ℝ) (hs : 0 < s)
    (Kh : ℝ) (hKh : 0 ≤ Kh)
    (hG : ∀ a ≤ 40, ∀ y, ‖iteratedDeriv a (fun y ↦ (c:ℂ) * w05_G b s z y) y‖ ≤
      Kh * s^(-(1/2:ℝ) - a) * (1+|y-z|/s)^(-40:ℤ))
    (φ1 : ℝ → ℂ) (hφs : ∀ r : ℕ, ContDiff ℝ r φ1) (ξ1 c1 A : ℝ) (hA : 0 ≤ A)
    (hφ : ∀ a ≤ 40, ∀ y, ‖iteratedDeriv a (modulation (-ξ1) φ1) y‖ ≤
      A * s^(-(1/2:ℝ) - a) * (1+|y-c1|/s)^(-40:ℤ))
    (r : ℕ) (hr : r ≤ 40) (x : Plane) :
    ‖iteratedFDeriv ℝ r (fun y : Plane ↦ character (-(τ*y 0+ξ1*y 1)) *
        w05_T (w05_h b s τ z c) φ1 y) x‖ ≤
      2^40 * Kh * A * s^(-(1:ℝ) - r) * (1+‖x - point z c1‖/s)^(-40:ℤ) := by
  have hfun : (fun y : Plane ↦ character (-(τ*y 0+ξ1*y 1)) * w05_T (w05_h b s τ z c) φ1 y) =
      w05_T (fun y ↦ (c:ℂ) * w05_G b s z y) (modulation (-ξ1) φ1) := by
    funext y
    simp only [w05_T, w05_h, modulation]
    have : character (-(τ*y 0+ξ1*y 1)) * character (τ * y 0) = character (-ξ1 * y 1) := by
      rw [← character_add]; congr 1; ring
    calc character (-(τ*y 0+ξ1*y 1)) * ((c:ℂ) * (character (τ * y 0) * w05_G b s z (y 0)) *
          φ1 (y 1))
        = (character (-(τ*y 0+ξ1*y 1)) * character (τ * y 0)) * ((c:ℂ) * w05_G b s z (y 0) *
          φ1 (y 1)) := by ring
      _ = _ := by rw [this]; ring
  rw [hfun]
  have hf1 : ContDiff ℝ r (fun y ↦ (c:ℂ) * w05_G b s z y) :=
    contDiff_const.mul (w05_G_smooth b hb s z r)
  have hf2 : ContDiff ℝ r (modulation (-ξ1) φ1) := (w05_char_smooth (-ξ1) r).mul (hφs r)
  refine (w05_T_deriv _ _ r hf1 hf2 x).trans ?_
  have hW : (1+|x 0-z|/s)^(-40:ℤ) * (1+|x 1-c1|/s)^(-40:ℤ) ≤ (1+‖x - point z c1‖/s)^(-40:ℤ) := by
    apply w05_weight_mul _ _ _ (by positivity) (by positivity) (by positivity)
    have := w05_norm_le (x - point z c1)
    have e0 : (x - point z c1) 0 = x 0 - z := by simp [point]
    have e1 : (x - point z c1) 1 = x 1 - c1 := by simp [point]
    rw [e0, e1] at this
    rw [← add_div]; exact div_le_div_of_nonneg_right this hs.le
  have hterm : ∀ i ∈ Finset.range (r+1), (r.choose i : ℝ) *
      ‖iteratedDeriv i (fun y ↦ (c:ℂ) * w05_G b s z y) (x 0)‖ *
      ‖iteratedDeriv (r-i) (modulation (-ξ1) φ1) (x 1)‖ ≤
      (r.choose i : ℝ) * (Kh * A * s^(-(1:ℝ) - r) * (1+‖x - point z c1‖/s)^(-40:ℤ)) := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hG i (by omega) (x 0)
    have h2 := hφ (r-i) (by omega) (x 1)
    have hs' : s^(-(1/2:ℝ) - i) * s^(-(1/2:ℝ) - ((r-i : ℕ):ℝ)) = s^(-(1:ℝ) - r) := by
      rw [← Real.rpow_add hs, Nat.cast_sub hi']; congr 1; ring
    have hw1 : 0 ≤ (1+|x 0-z|/s)^(-40:ℤ) := by positivity
    have hw2 : 0 ≤ (1+|x 1-c1|/s)^(-40:ℤ) := by positivity
    calc (r.choose i : ℝ) * ‖iteratedDeriv i (fun y ↦ (c:ℂ) * w05_G b s z y) (x 0)‖ *
          ‖iteratedDeriv (r-i) (modulation (-ξ1) φ1) (x 1)‖
        ≤ (r.choose i : ℝ) * (Kh * s^(-(1/2:ℝ) - i) * (1+|x 0-z|/s)^(-40:ℤ)) *
          (A * s^(-(1/2:ℝ) - ((r-i : ℕ):ℝ)) * (1+|x 1-c1|/s)^(-40:ℤ)) := by
          gcongr
      _ = (r.choose i : ℝ) * (Kh * A * (s^(-(1/2:ℝ) - i) * s^(-(1/2:ℝ) - ((r-i : ℕ):ℝ))) *
          ((1+|x 0-z|/s)^(-40:ℤ) * (1+|x 1-c1|/s)^(-40:ℤ))) := by ring
      _ ≤ _ := by
          rw [hs']
          gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ i ∈ Finset.range (r+1), (r.choose i : ℝ)) = 2^r := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  rw [hsum]
  have h2r : (2:ℝ)^r ≤ 2^40 := pow_le_pow_right₀ (by norm_num) hr
  have hp : 0 ≤ Kh * A * s^(-(1:ℝ) - r) * (1+‖x - point z c1‖/s)^(-40:ℤ) := by positivity
  calc (2:ℝ)^r * (Kh * A * s^(-(1:ℝ) - r) * (1+‖x - point z c1‖/s)^(-40:ℤ))
      ≤ 2^40 * (Kh * A * s^(-(1:ℝ) - r) * (1+‖x - point z c1‖/s)^(-40:ℤ)) := by gcongr
    _ = _ := by ring

/-! ### Horizontal packet expansion: the weights `(1+|n|)^(-20)` -/

lemma w05_partial1 (N : ℕ) :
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

lemma w05_partial2 (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 2) ^ 2 ≤ 1 - 1 / ((N:ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : 1 / ((N:ℝ) + 2) ^ 2 ≤ 1 / ((N:ℝ) + 1) - 1 / (((N+1:ℕ):ℝ) + 1) := by
      push_cast
      have h0 : (0:ℝ) ≤ N := N.cast_nonneg
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma w05_w_le (t : ℝ) (ht : 1 ≤ t) : t^(-20:ℤ) ≤ 1 / t^2 := by
  rw [show (-20:ℤ) = -((20:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ ht (by norm_num)

lemma w05_w_hasSum : ∃ S, S ≤ 3 ∧ HasSum (fun n : ℤ ↦ (1+|(n:ℝ)|)^(-20:ℤ)) S := by
  have h1nn : ∀ n : ℕ, 0 ≤ (1+|((n:ℤ):ℝ)|)^(-20:ℤ) := fun n ↦ by positivity
  have h2nn : ∀ n : ℕ, 0 ≤ (1+|((-((n:ℤ)+1) : ℤ):ℝ)|)^(-20:ℤ) := fun n ↦ by positivity
  have h1le : ∀ n : ℕ, (1+|((n:ℤ):ℝ)|)^(-20:ℤ) ≤ 1 / ((n:ℝ) + 1) ^ 2 := by
    intro n
    have : 1+|((n:ℤ):ℝ)| = (n:ℝ) + 1 := by push_cast; rw [abs_of_nonneg (by positivity)]; ring
    rw [this]; exact w05_w_le _ (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
  have h2le : ∀ n : ℕ, (1+|((-((n:ℤ)+1) : ℤ):ℝ)|)^(-20:ℤ) ≤ 1 / ((n:ℝ) + 2) ^ 2 := by
    intro n
    have : 1+|((-((n:ℤ)+1) : ℤ):ℝ)| = (n:ℝ) + 2 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring
    rw [this]; exact w05_w_le _ (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
  have hp1 : ∀ N, ∑ i ∈ Finset.range N, (1+|((i:ℤ):ℝ)|)^(-20:ℤ) ≤ 2 := fun N ↦
    (Finset.sum_le_sum fun i _ ↦ h1le i).trans ((w05_partial1 N).trans (by
      have : 0 ≤ 2 / ((N:ℝ) + 1) := by positivity
      linarith))
  have hp2 : ∀ N, ∑ i ∈ Finset.range N, (1+|((-((i:ℤ)+1) : ℤ):ℝ)|)^(-20:ℤ) ≤ 1 := fun N ↦
    (Finset.sum_le_sum fun i _ ↦ h2le i).trans ((w05_partial2 N).trans (by
      have : 0 ≤ 1 / ((N:ℝ) + 1) := by positivity
      linarith))
  have hs1 := summable_of_sum_range_le h1nn hp1
  have hs2 := summable_of_sum_range_le h2nn hp2
  refine ⟨_, ?_, HasSum.of_nat_of_neg_add_one hs1.hasSum hs2.hasSum⟩
  have := Real.tsum_le_of_sum_range_le h1nn hp1
  have := Real.tsum_le_of_sum_range_le h2nn hp2
  linarith

lemma w05_cs (w a : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, 0 ≤ a n) (hws : Summable w)
    (hwa : Summable (fun n ↦ w n * a n ^ 2)) :
    Summable (fun n ↦ w n * a n) ∧
      (∑' n, w n * a n)^2 ≤ (∑' n, w n) * ∑' n, w n * a n ^ 2 := by
  have hf : ∀ n, 0 ≤ Real.sqrt (w n) := fun n ↦ Real.sqrt_nonneg _
  have hg : ∀ n, 0 ≤ Real.sqrt (w n) * a n := fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (ha n)
  have ef : ∀ n, Real.sqrt (w n) ^ (2:ℝ) = w n := fun n ↦ by
    rw [Real.rpow_two, Real.sq_sqrt (hw n)]
  have eg : ∀ n, (Real.sqrt (w n) * a n) ^ (2:ℝ) = w n * a n ^ 2 := fun n ↦ by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw n)]
  have efg : ∀ n, Real.sqrt (w n) * (Real.sqrt (w n) * a n) = w n * a n := fun n ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt (hw n)]
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hf hg
    (by simp_rw [ef]; exact hws) (by simp_rw [eg]; exact hwa)
  simp_rw [efg, ef, eg] at h
  refine ⟨h.1, ?_⟩
  have hS : 0 ≤ ∑' n, w n := tsum_nonneg hw
  have hT : 0 ≤ ∑' n, w n * a n ^ 2 := tsum_nonneg fun n ↦ by have := hw n; positivity
  have hL : 0 ≤ ∑' n, w n * a n := tsum_nonneg fun n ↦ mul_nonneg (hw n) (ha n)
  calc (∑' n, w n * a n)^2
      ≤ ((∑' n, w n) ^ (1/(2:ℝ)) * (∑' n, w n * a n ^ 2) ^ (1/(2:ℝ)))^2 :=
        pow_le_pow_left₀ hL h.2 2
    _ = (∑' n, w n) * ∑' n, w n * a n ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((∑' n, w n * a n ^ 2) ^ (1/(2:ℝ))),
          ← Real.rpow_mul hS, ← Real.rpow_mul hT]
        norm_num

/-! ### Horizontal packet expansion: the expansion -/

lemma w05_point0 (a b : ℝ) : (point a b) 0 = a := by simp [point]

lemma w05_point1 (a b : ℝ) : (point a b) 1 = b := by simp [point]

lemma w05_point_eta (Y : Plane) : point (Y 0) (Y 1) = Y := by
  rw [← w05_e_symm_apply, ← w05_e_apply, MeasurableEquiv.symm_apply_apply]

lemma w05_memLp_T (f1 f2 : ℝ → ℂ) (h1 : Continuous f1) (h2 : Continuous f2)
    (h1' : eLpNorm f1 2 volume < ⊤) (h2' : eLpNorm f2 2 volume < ⊤) :
    MemLp (w05_T f1 f2) 2 volume := by
  rw [memLp_iff, w05_T_eLpNorm f1 f2 h1 h2]; exact ENNReal.mul_lt_top h1' h2'

lemma w05_eLpNorm_conj (f : ℝ → ℂ) (hf : Continuous f) :
    eLpNorm (fun t ↦ conj (f t)) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_conj.comp hf).aestronglyMeasurable
    hf.aestronglyMeasurable (Eventually.of_forall fun _ ↦ Complex.norm_conj _)

lemma w05_expansion (Ψ : ℝ → ℂ) (hΨc : Continuous Ψ) (CΨ : ℝ) (hCΨ : 0 ≤ CΨ)
    (hΨd : ∀ w, ‖Ψ w‖ ≤ CΨ * (1+|w|)^(-1:ℤ))
    (b : ℤ → ℝ → ℂ) (hbc : ∀ n, Continuous (b n))
    (hb1 : ∀ v ∈ Icc (-1/2:ℝ) (1/2), ∀ u,
      HasSum (fun n : ℤ ↦ character ((n:ℝ)*v/2) * b n u) (Ψ (v+u)))
    (B : ℝ) (hB : 0 ≤ B) (hbB : ∀ n u, ‖b n u‖ ≤ B * (1+|(n:ℝ)|)^(-20:ℤ) * (1+|u|)^(-1:ℤ))
    (φ1 : ℝ → ℂ) (hφc : Continuous φ1) (hφ2 : eLpNorm φ1 2 volume < ⊤)
    (s τ z x : ℝ) (hs : 0 < s) (hx : |x - z| ≤ s/2)
    (g : Plane → ℂ) (hg : MemLp g 2 volume) :
    ‖coeff (fun y ↦ horizontalConvolution (modulation τ (dilation s Ψ)) g (point x y)) φ1‖^2 ≤
      3 * s * ∑' n : ℤ, (1+|(n:ℝ)|)^(-20:ℤ) *
        ‖(s⁻¹:ℂ) * coeff g (w05_T (w05_h (b n) s τ z (s^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ))) φ1)‖^2 := by
  have hch := continuous_character
  set K' := modulation τ (dilation s Ψ) with hK'
  have hK'eq : ∀ t, K' t = character (τ*t) * ((s⁻¹:ℂ) * Ψ (t/s)) := by
    intro t; simp only [hK', modulation, dilation]
  have hK'c : Continuous K' := by
    have : K' = fun t ↦ character (τ*t) * ((s⁻¹:ℂ) * Ψ (t/s)) := funext hK'eq
    rw [this]; fun_prop
  set v := (x - z)/s with hv
  have hvI : v ∈ Icc (-1/2:ℝ) (1/2) := by
    rw [abs_le] at hx
    constructor
    · rw [hv, le_div_iff₀ hs]; linarith
    · rw [hv, div_le_iff₀ hs]; linarith
  set w : ℤ → ℝ := fun n ↦ (1+|(n:ℝ)|)^(-20:ℤ) with hw
  set cn : ℤ → ℝ := fun n ↦ s^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ) with hcn
  set ψ : ℤ → Plane → ℂ := fun n ↦ w05_T (w05_h (b n) s τ z (cn n)) φ1 with hψ
  set a : ℤ → ℂ := fun n ↦ (s⁻¹:ℂ) * coeff g (ψ n) with ha
  set gN := (eLpNorm g 2 volume).toReal with hgN
  set φN := (eLpNorm φ1 2 volume).toReal with hφN
  have hgN0 : 0 ≤ gN := ENNReal.toReal_nonneg
  have hφN0 : 0 ≤ φN := ENNReal.toReal_nonneg
  have hwnn : ∀ n, 0 ≤ w n := fun n ↦ by simp only [hw]; positivity
  have hφc' : Continuous (fun t ↦ conj (φ1 t)) := Complex.continuous_conj.comp hφc
  have hφ2' : eLpNorm (fun t ↦ conj (φ1 t)) 2 volume = eLpNorm φ1 2 volume :=
    w05_eLpNorm_conj φ1 hφc
  have hφ2'' : eLpNorm (fun t ↦ conj (φ1 t)) 2 volume < ⊤ := by rw [hφ2']; exact hφ2
  -- the kernel slice is square integrable
  have hKslice : eLpNorm (fun t ↦ K' (x - t)) 2 volume < ⊤ := by
    refine lt_of_le_of_lt (w05_L2 (fun t ↦ K' (x - t)) (by fun_prop)
      (s⁻¹ * CΨ) s x hs (by positivity) ?_) ENNReal.ofReal_lt_top
    intro t
    show ‖K' (x - t)‖ ≤ _
    rw [hK'eq, norm_mul, norm_character, one_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
    refine (hΨd _).trans (le_of_eq ?_)
    congr 3; rw [abs_div, abs_of_pos hs, abs_sub_comm]
  -- the integrand on the plane
  set F : Plane → ℂ := fun Y ↦ g Y * (K' (x - Y 0) * conj (φ1 (Y 1))) with hF
  have hFint : Integrable F :=
    (w05_holder g _ hg (w05_memLp_T _ _ (hK'c.comp (continuous_const.sub continuous_id)) hφc'
      hKslice hφ2'')).1
  have hstep1 : coeff (fun y ↦ horizontalConvolution K' g (point x y)) φ1 = ∫ Y, F Y := by
    set H : ℝ × ℝ → ℂ := fun p ↦ g (point p.1 p.2) * (K' (x - p.1) * conj (φ1 p.2)) with hH
    have hHF : ∀ Y : Plane, H (Y 0, Y 1) = F Y := fun Y ↦ by
      simp only [hH, hF, w05_point_eta]
    have hHint : Integrable H (volume.prod volume) := by
      have : H ∘ w05_e = F := funext fun Y ↦ hHF Y
      have h2 := (w05_mp.integrable_comp_emb w05_e.measurableEmbedding (g := H)).mp
      rw [this] at h2
      exact h2 hFint
    unfold coeff horizontalConvolution convolution
    simp only [w05_point0, w05_point1]
    calc ∫ y, (∫ y', K' (x - y') * g (point y' y)) * conj (φ1 y) = ∫ y, ∫ y', H (y', y) := by
          congr 1; funext y; rw [← integral_mul_const]; congr 1; funext y'; simp only [hH]; ring
      _ = ∫ p, H p := (integral_prod_symm H hHint).symm
      _ = ∫ Y : Plane, H (Y 0, Y 1) := (w05_integral H).symm
      _ = ∫ Y, F Y := by congr 1; funext Y; exact hHF Y
  -- the series terms
  set α : ℤ → ℂ := fun n ↦ character (τ*x) * character ((n:ℝ)*v/2) * (s⁻¹:ℂ) with hα
  set fn : ℤ → ℝ → ℂ := fun n t ↦ α n * (character (-(τ * t)) * b n ((z - t)/s)) with hfn
  set Fn : ℤ → Plane → ℂ := fun n Y ↦ g Y * (fn n (Y 0) * conj (φ1 (Y 1))) with hFn
  have hFsum : ∀ Y, HasSum (fun n ↦ Fn n Y) (F Y) := by
    intro Y
    have h := (hb1 v hvI ((z - Y 0)/s)).mul_left
      (g Y * (character (τ*x) * (s⁻¹:ℂ)) * character (-(τ * Y 0)) * conj (φ1 (Y 1)))
    have e1 : v + (z - Y 0)/s = (x - Y 0)/s := by rw [hv]; field_simp; ring
    rw [e1] at h
    convert h using 1
    · funext n; simp only [hFn, hfn, hα]; ring
    · simp only [hF, hK'eq]
      rw [show τ * (x - Y 0) = τ*x + -(τ * Y 0) by ring, character_add]; ring
  have hfnc : ∀ n, Continuous (fn n) := by
    intro n; have := hbc n; simp only [hfn]; fun_prop
  have hfnL2 : ∀ n, eLpNorm (fn n) 2 volume ≤
      ENNReal.ofReal (s⁻¹ * B * w n * Real.sqrt (s * Real.pi)) := by
    intro n
    refine w05_L2 _ (hfnc n) (s⁻¹ * B * w n) s z hs
      (by have := hwnn n; positivity) (fun t ↦ ?_)
    have hαn : ‖α n‖ = s⁻¹ := by
      simp only [hα]
      rw [norm_mul, norm_mul, norm_character, norm_character, one_mul, one_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    show ‖α n * (character (-(τ * t)) * b n ((z - t) / s))‖ ≤ _
    rw [norm_mul, hαn, norm_mul, norm_character, one_mul]
    calc s⁻¹ * ‖b n ((z-t)/s)‖ ≤ s⁻¹ * (B * w n * (1+|(z-t)/s|)^(-1:ℤ)) :=
          mul_le_mul_of_nonneg_left (hbB n _) (by positivity)
      _ = _ := by rw [abs_div, abs_of_pos hs, abs_sub_comm]; ring
  have hFnI : ∀ n, Integrable (Fn n) ∧
      ∫ Y, ‖Fn n Y‖ ≤ gN * ((s⁻¹ * B * Real.sqrt (s * Real.pi)) * φN) * w n := by
    intro n
    have hm := w05_memLp_T (fn n) _ (hfnc n) hφc'
      (lt_of_le_of_lt (hfnL2 n) ENNReal.ofReal_lt_top) hφ2''
    obtain ⟨hi, hle⟩ := w05_holder g _ hg hm
    refine ⟨hi, hle.trans ?_⟩
    rw [w05_T_eLpNorm _ _ (hfnc n) hφc', hφ2', ENNReal.toReal_mul]
    have h1 : (eLpNorm (fn n) 2 volume).toReal ≤ s⁻¹ * B * w n * Real.sqrt (s * Real.pi) :=
      ENNReal.toReal_le_of_le_ofReal (by have := hwnn n; positivity) (hfnL2 n)
    calc gN * ((eLpNorm (fn n) 2 volume).toReal * φN)
        ≤ gN * ((s⁻¹ * B * w n * Real.sqrt (s * Real.pi)) * φN) := by gcongr
      _ = _ := by ring
  obtain ⟨S, hS3, hSw⟩ := w05_w_hasSum
  have hsumnorm : Summable (fun n ↦ ∫ Y, ‖Fn n Y‖) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hFnI n).2) (hSw.summable.mul_left _)
  have hser := hasSum_integral_of_summable_integral_norm (fun n ↦ (hFnI n).1) hsumnorm
  have hint_eq : ∫ Y, ∑' n, Fn n Y = ∫ Y, F Y := by
    congr 1; funext Y; exact (hFsum Y).tsum_eq
  rw [hint_eq, ← hstep1] at hser
  -- identify the terms
  have hcn0 : ∀ n, 0 < cn n := fun n ↦ by simp only [hcn]; positivity
  have hcninv : ∀ n, (cn n)⁻¹ = Real.sqrt s * w n := by
    intro n
    simp only [hcn, hw]
    rw [mul_inv, Real.rpow_neg hs.le, inv_inv, ← zpow_neg, Real.sqrt_eq_rpow]
  have hterm : ∀ n, ∫ Y, Fn n Y =
      (character (τ*x) * character ((n:ℝ)*v/2)) * ((Real.sqrt s * w n : ℝ) : ℂ) * a n := by
    intro n
    have hc0 : ((cn n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hcn0 n).ne'
    have hpt : ∀ Y, Fn n Y = (α n * ((cn n : ℝ) : ℂ)⁻¹) * (g Y * conj (ψ n Y)) := by
      intro Y
      simp only [hFn, hfn, hψ, w05_T, w05_h, w05_G, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, w05_conj_char]
      try field_simp
    rw [show (fun Y ↦ Fn n Y) = fun Y ↦ (α n * ((cn n : ℝ) : ℂ)⁻¹) * (g Y * conj (ψ n Y)) from
      funext hpt, integral_const_mul]
    simp only [ha, coeff, hα]
    rw [show ((cn n : ℝ) : ℂ)⁻¹ = ((Real.sqrt s * w n : ℝ) : ℂ) by
      rw [← Complex.ofReal_inv, hcninv n]]
    ring
  have hχ : ∀ n, ‖character (τ*x) * character ((n:ℝ)*v/2)‖ = 1 := fun n ↦ by
    rw [norm_mul, norm_character, norm_character, one_mul]
  have hnorm_term : ∀ n, ‖∫ Y, Fn n Y‖ = Real.sqrt s * (w n * ‖a n‖) := by
    intro n
    rw [hterm, norm_mul, norm_mul, hχ, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := hwnn n; positivity)]
    ring
  -- a uniform bound for the coefficients
  set Abd := s⁻¹ * (gN * (B * Real.sqrt Real.pi * φN)) with hAbd
  have ha_bd : ∀ n, ‖a n‖ ≤ Abd := by
    intro n
    have hhc : Continuous (w05_h (b n) s τ z (cn n)) := by
      have := hbc n; unfold w05_h w05_G; fun_prop
    have hhc' : Continuous (fun t ↦ conj (w05_h (b n) s τ z (cn n) t)) :=
      Complex.continuous_conj.comp hhc
    have hhL2 := w05_h_L2 (b n) (hbc n) (B * w n) (by have := hwnn n; positivity)
      (fun u ↦ by have := hbB n u; simpa only [hw, mul_assoc] using this) s τ z (cn n) hs
      (hcn0 n).le
    have hval : cn n * (B * w n) * Real.sqrt (s * Real.pi) = B * Real.sqrt Real.pi := by
      have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
      have h1 : cn n * w n = (Real.sqrt s)⁻¹ := by
        have h2 : w n = (cn n)⁻¹ / Real.sqrt s := by rw [hcninv n]; field_simp
        rw [h2, mul_div_assoc', mul_inv_cancel₀ (hcn0 n).ne', one_div]
      rw [Real.sqrt_mul hs.le, show cn n * (B * w n) * (Real.sqrt s * Real.sqrt Real.pi) =
        (cn n * w n) * Real.sqrt s * (B * Real.sqrt Real.pi) by ring, h1,
        inv_mul_cancel₀ hs'.ne', one_mul]
    have e : (fun Y ↦ conj (ψ n Y)) = w05_T (fun t ↦ conj (w05_h (b n) s τ z (cn n) t))
        (fun t ↦ conj (φ1 t)) := by
      funext Y; simp only [hψ, w05_T, map_mul]
    have hT : MemLp (fun Y ↦ conj (ψ n Y)) 2 volume := by
      rw [e]
      exact w05_memLp_T _ _ hhc' hφc' (by
        rw [w05_eLpNorm_conj _ hhc]; exact lt_of_le_of_lt hhL2 ENNReal.ofReal_lt_top) hφ2''
    obtain ⟨_, hle⟩ := w05_holder g _ hg hT
    have hnT : (eLpNorm (fun Y ↦ conj (ψ n Y)) 2 volume).toReal ≤ B * Real.sqrt Real.pi * φN := by
      rw [e, w05_T_eLpNorm _ _ hhc' hφc', w05_eLpNorm_conj _ hhc, hφ2', ENNReal.toReal_mul]
      have := ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg (hcn0 n).le (mul_nonneg hB (hwnn n))) (Real.sqrt_nonneg _)) hhL2
      rw [hval] at this
      exact mul_le_mul_of_nonneg_right this hφN0
    calc ‖a n‖ = s⁻¹ * ‖∫ Y, g Y * conj (ψ n Y)‖ := by
          simp only [ha, coeff]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      _ ≤ s⁻¹ * (gN * (B * Real.sqrt Real.pi * φN)) := by
          gcongr
          exact (norm_integral_le_integral_norm _).trans
            (hle.trans (mul_le_mul_of_nonneg_left hnT hgN0))
  have hsa2 : Summable (fun n ↦ w n * ‖a n‖^2) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hwnn n) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha_bd n) 2) (hwnn n))
      (hSw.summable.mul_right (Abd^2))
  obtain ⟨hsa1, hcs⟩ := w05_cs w (fun n ↦ ‖a n‖) hwnn (fun n ↦ norm_nonneg _) hSw.summable hsa2
  have hfeq : (fun n ↦ ‖∫ Y, Fn n Y‖) = fun n ↦ Real.sqrt s * (w n * ‖a n‖) := funext hnorm_term
  have hsumT : Summable (fun n ↦ ‖∫ Y, Fn n Y‖) := by
    rw [hfeq]; exact hsa1.mul_left _
  have hSeq : ∑' n, w n = S := hSw.tsum_eq
  calc ‖coeff (fun y ↦ horizontalConvolution K' g (point x y)) φ1‖^2
      = ‖∑' n, ∫ Y, Fn n Y‖^2 := by rw [hser.tsum_eq]
    _ ≤ (∑' n, ‖∫ Y, Fn n Y‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm hsumT) 2
    _ = (Real.sqrt s * ∑' n, w n * ‖a n‖)^2 := by rw [hfeq, tsum_mul_left]
    _ = s * (∑' n, w n * ‖a n‖)^2 := by rw [mul_pow, Real.sq_sqrt hs.le]
    _ ≤ s * ((∑' n, w n) * ∑' n, w n * ‖a n‖^2) := by gcongr
    _ ≤ s * (3 * ∑' n, w n * ‖a n‖^2) := by
        rw [hSeq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS3
          (tsum_nonneg fun n ↦ mul_nonneg (hwnn n) (sq_nonneg _))) hs.le
    _ = 3 * s * ∑' n, w n * ‖a n‖^2 := by ring

lemma w05_bump : ∃ ρ : ℝ → ℂ, smoothCompact ρ (Ioo (-1) 1) ∧
    ∀ s ∈ Icc (-1/2:ℝ) (1/2), ρ s = 1 := by
  let f : ContDiffBump (0:ℝ) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
  refine ⟨fun s ↦ ((f s : ℝ) : ℂ), ⟨fun r ↦ Complex.ofRealCLM.contDiff.comp f.contDiff, ?_, ?_⟩, ?_⟩
  · exact f.hasCompactSupport.comp_left Complex.ofReal_zero
  · refine (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f).trans ?_
    rw [f.tsupport_eq]
    intro y hy
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy
    have hy' : |y| ≤ 3/4 := hy
    have := abs_le.mp hy'
    constructor <;> linarith [this.1, this.2]
  · intro s hs
    have h : s ∈ Metric.closedBall (0:ℝ) f.rIn := by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      show |s| ≤ 1/2
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    show ((f s : ℝ) : ℂ) = 1
    rw [f.one_of_mem_closedBall h]; simp

lemma w05_sdecay (Ψ : SchwartzMap ℝ ℂ) : ∃ C, 0 ≤ C ∧ ∀ w, ‖Ψ w‖ ≤ C * (1+|w|)^(-1:ℤ) := by
  obtain ⟨C0, -, h0⟩ := Ψ.decay 0 0
  obtain ⟨C1, -, h1⟩ := Ψ.decay 1 0
  have hC0 : 0 ≤ C0 := le_trans (by positivity) (h0 0)
  have hC1 : 0 ≤ C1 := le_trans (by positivity) (h1 0)
  refine ⟨C0 + C1, by positivity, fun w ↦ ?_⟩
  have a0 := h0 w
  have a1 := h1 w
  simp only [pow_zero, one_mul, pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at a0 a1
  rw [zpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (Ψ w)]

lemma w05_rpow_sqrt (s : ℝ) (hs : 0 < s) :
    s^(-(1/2:ℝ)) * Real.sqrt (s * Real.pi) = Real.sqrt Real.pi := by
  rw [Real.sqrt_mul hs.le, Real.sqrt_eq_rpow s, ← mul_assoc, ← Real.rpow_add hs]; norm_num

lemma w05_cellAt (r : Fin 3) (k : ℤ) (x : ℝ) :
    |x - (cellAt r k x).center| ≤ (cellAt r k x).length / 2 := by
  have hl : 0 < pow2 k := pow2_pos k
  simp only [Cell.center, Cell.left, Cell.length, cellAt]
  set e := (-1:ℝ)^k * ((r:ℕ):ℝ)/3
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x / pow2 k - e)) hl.le
  have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / pow2 k - e)) hl
  have hx : pow2 k * (x / pow2 k) = x := by field_simp
  rw [abs_le]; constructor <;> nlinarith

lemma w05_phiL2 (A : ℝ) (hA : 0 < A) (I : Cell) (ξ : ℝ) (φ : SchwartzMap ℝ ℂ)
    (h : Adapted1 A I ξ φ) : eLpNorm φ 2 volume ≤ ENNReal.ofReal (A * Real.sqrt Real.pi) := by
  have hs : 0 < I.length := pow2_pos _
  have := w05_L2 φ φ.continuous (A * I.length^(-(1/2:ℝ))) I.length I.center hs
    (by have := Real.rpow_nonneg hs.le (-(1/2:ℝ)); positivity) (fun y ↦ ?_)
  · rwa [mul_assoc, w05_rpow_sqrt _ hs] at this
  have h0 := h 0 (by norm_num) y
  simp only [iteratedDeriv_zero, modulation, norm_mul, norm_character, one_mul, Nat.cast_zero,
    sub_zero] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by
    have := Real.rpow_nonneg hs.le (-(1/2:ℝ)); positivity))
  exact zpow_le_zpow_right₀ (by have := div_nonneg (abs_nonneg (y - I.center)) hs.le; linarith)
    (by norm_num)

/-! ### Smooth frequency decoupling: the localized translate integral -/

/-- Smooth with all derivatives bounded by `C (1+|x|)^(-N)`. -/
def w06_Nice (N : ℕ) (Ψ : ℝ → ℂ) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r Ψ) ∧
    ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C * (1+|x|)^(-(N:ℤ))

lemma w06_weight_le_one (N : ℕ) (x : ℝ) : (1+|x|)^(-(N:ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by linarith [abs_nonneg x]) (by simp)

lemma w06_weight_pos (N : ℕ) (x : ℝ) : 0 < (1+|x|)^(-(N:ℤ)) :=
  zpow_pos (by linarith [abs_nonneg x]) _

lemma w06_Nice.nonneg {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w06_Nice N Ψ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C * (1+|x|)^(-(N:ℤ)) := by
  obtain ⟨C, hC⟩ := hΨ.2 k
  refine ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (w06_weight_pos N x).le

lemma w06_Nice.bdd {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w06_Nice N Ψ) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedDeriv k Ψ x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hΨ.nonneg k
  exact ⟨C, fun x ↦ (hC x).trans (mul_le_of_le_one_right hC0 (w06_weight_le_one N x))⟩

lemma w06_Nice.deriv {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w06_Nice N Ψ) : w06_Nice N (deriv Ψ) := by
  refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
  · have := hΨ.1 (r+1)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at this
    exact this.2.2
  · obtain ⟨C, hC⟩ := hΨ.2 (k+1)
    exact ⟨C, fun x ↦ by rw [← iteratedDeriv_succ']; exact hC x⟩

lemma w06_Nice.iter {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w06_Nice N Ψ) (a : ℕ) :
    w06_Nice N (iteratedDeriv a Ψ) := by
  induction a with
  | zero => simpa using hΨ
  | succ a ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma w06_Nice.zero {N : ℕ} {Ψ : ℝ → ℂ} (hΨ : w06_Nice N Ψ) : w06_Nice 0 Ψ := by
  refine ⟨hΨ.1, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hΨ.bdd k
  exact ⟨C, fun x ↦ by simpa using hC x⟩

/-! ### Smooth frequency decoupling: specific helpers -/

open SchwartzMap in
lemma w08_L2inv_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-! ### Elementary facts -/

lemma w08_char_eq (u : ℝ) : character u = (Real.fourierChar u : ℂ) := by
  simp [character, Real.fourierChar_apply]

lemma w08_char_neg (u : ℝ) : character (-u) = conj (character u) := by
  simp only [w08_char_eq, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

@[simp] lemma w08_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

@[simp] lemma w08_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

def w08P : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma w08_P_mp : MeasurePreserving w08P :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

lemma w08_P_apply (p : ℝ × ℝ) : w08P p = point p.1 p.2 := rfl

lemma w08_point_cont : Continuous (fun p : ℝ × ℝ ↦ point p.1 p.2) := by
  unfold point
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp <;> fun_prop

lemma w08_inner (a b : ℝ) (ζ : Plane) : inner ℝ ζ (point a b) = ζ 0 * a + ζ 1 * b := by
  simp [point, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma w08_norm_sq (a b : ℝ) : ‖point a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [point, Fin.sum_univ_two]

/-- Decay of a Schwartz function in both coordinates. -/
lemma w08_decay (h : SchwartzMap Plane ℂ) : ∃ C, 0 ≤ C ∧ ∀ a b : ℝ,
    ‖h (point a b)‖ ≤ C * ((1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹) := by
  set C := SchwartzMap.seminorm ℝ 0 0 h + 2 * SchwartzMap.seminorm ℝ 2 0 h +
    SchwartzMap.seminorm ℝ 4 0 h
  refine ⟨C, by positivity, fun a b ↦ ?_⟩
  have h0 := SchwartzMap.norm_pow_mul_le_seminorm ℝ h 0 (point a b)
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ h 2 (point a b)
  have h4 := SchwartzMap.norm_pow_mul_le_seminorm ℝ h 4 (point a b)
  have hn := w08_norm_sq a b
  have h4' : ‖point a b‖ ^ 4 = (a ^ 2 + b ^ 2) ^ 2 := by rw [← hn]; ring
  rw [hn] at h2; rw [h4'] at h4
  simp only [pow_zero, one_mul] at h0
  have hpos : 0 < (1 + a ^ 2) * (1 + b ^ 2) := by positivity
  rw [← mul_inv, le_mul_inv_iff₀ hpos]
  have hx := norm_nonneg (h (point a b))
  have : (1 + a ^ 2) * (1 + b ^ 2) ≤ 1 + 2 * (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2) ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  calc ‖h (point a b)‖ * ((1 + a ^ 2) * (1 + b ^ 2))
      ≤ ‖h (point a b)‖ * (1 + 2 * (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left this hx
    _ = ‖h (point a b)‖ + 2 * ((a ^ 2 + b ^ 2) * ‖h (point a b)‖) +
        (a ^ 2 + b ^ 2) ^ 2 * ‖h (point a b)‖ := by ring
    _ ≤ C := by simp only [C]; linarith

/-! ### Fubini identities on `ℝ × ℝ` -/

lemma w08_conv (K : ℝ → ℂ) (hK : Integrable K) (H : ℝ × ℝ → ℂ) (hH : Integrable H) (x : ℝ) :
    ∫ z, K (x - z) * ∫ p, H p * character (z * p.1) =
      ∫ p, H p * fourier1 K p.1 * character (x * p.1) := by
  have hint : Integrable (Function.uncurry fun (z : ℝ) (p : ℝ × ℝ) ↦
      K (x - z) * (H p * character (z * p.1))) (volume.prod volume) := by
    refine ((hK.comp_sub_left x).norm.mul_prod hH.norm).mono ?_ ?_
    · refine ((hK.comp_sub_left x).1.comp_fst).mul (hH.1.comp_snd.mul ?_)
      exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun q ↦ ?_
      rcases q with ⟨z, p⟩
      simp only [Function.uncurry_apply_pair, norm_mul, norm_character, mul_one, norm_norm, le_refl]
  calc ∫ z, K (x - z) * ∫ p, H p * character (z * p.1)
      = ∫ z, ∫ p, K (x - z) * (H p * character (z * p.1)) := by
        congr 1; ext z; rw [integral_const_mul]
    _ = ∫ p, ∫ z, K (x - z) * (H p * character (z * p.1)) := integral_integral_swap hint
    _ = ∫ p, H p * fourier1 K p.1 * character (x * p.1) := by
        congr 1; ext p
        have e1 : ∀ z, K (x - z) * (H p * character (z * p.1)) =
            H p * (K (x - z) * character ((x - (x - z)) * p.1)) := by
          intro z; simp only [sub_sub_cancel]; ring
        simp_rw [e1]
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun w ↦ K w * character ((x - w) * p.1)) volume x]
        unfold fourier1
        have e2 : ∀ w, K w * character ((x - w) * p.1) =
            character (x * p.1) * (K w * character (-w * p.1)) := by
          intro w; rw [show (x - w) * p.1 = x * p.1 + (-w * p.1) by ring, character_add]; ring
        simp_rw [e2]; rw [integral_const_mul]; ring

def w08G (H : ℝ × ℝ → ℂ) (z y : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, H p * character (y * p.2) * character (z * p.1)

def w08T (φ : ℝ → ℂ) (H : ℝ × ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, H p * conj (fourier1 φ p.2) * character (x * p.1)

lemma w08_pair (φ : ℝ → ℂ) (hφ : Integrable φ) (H : ℝ × ℝ → ℂ) (hH : Integrable H) (x : ℝ) :
    ∫ y, w08G H x y * conj (φ y) = w08T φ H x := by
  have hint : Integrable (Function.uncurry fun (y : ℝ) (p : ℝ × ℝ) ↦
      H p * character (y * p.2) * character (x * p.1) * conj (φ y)) (volume.prod volume) := by
    refine (hφ.norm.mul_prod hH.norm).mono ?_ ?_
    · refine ((hH.1.comp_snd.mul ?_).mul ?_).mul ?_
      · exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
      · exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
      · exact hφ.1.comp_fst.star
    · refine Filter.Eventually.of_forall fun q ↦ ?_
      rcases q with ⟨y, p⟩
      simp only [Function.uncurry_apply_pair, norm_mul, norm_character, mul_one, RCLike.norm_conj, norm_norm]
      rw [mul_comm]
  unfold w08G w08T
  calc ∫ y, (∫ p, H p * character (y * p.2) * character (x * p.1)) * conj (φ y)
      = ∫ y, ∫ p, H p * character (y * p.2) * character (x * p.1) * conj (φ y) := by
        congr 1; ext y; rw [integral_mul_const]
    _ = ∫ p, ∫ y, H p * character (y * p.2) * character (x * p.1) * conj (φ y) :=
        integral_integral_swap hint
    _ = _ := by
        congr 1; ext p
        have e1 : ∀ y, H p * character (y * p.2) * character (x * p.1) * conj (φ y) =
            (H p * character (x * p.1)) * conj (φ y * character (-y * p.2)) := by
          intro y
          rw [map_mul, show -y * p.2 = -(y * p.2) by ring, w08_char_neg,
            Complex.conj_conj]; ring
        simp_rw [e1]
        rw [integral_const_mul, integral_conj]
        unfold fourier1; ring

/-! ### From the plane to `ℝ × ℝ` -/

lemma w08_inv_point (Fp : Plane → ℂ) (z y : ℝ) :
    𝓕⁻ Fp (point z y) = w08G (fun p ↦ Fp (point p.1 p.2)) z y := by
  rw [Real.fourierInv_eq,
    ← w08_P_mp.integral_comp' (g := fun v : Plane ↦ 𝐞 (inner ℝ v (point z y)) • Fp v)]
  unfold w08G
  congr 1; ext p
  rw [w08_P_apply, w08_inner, Circle.smul_def, ← w08_char_eq]
  simp only [w08_point0, w08_point1, smul_eq_mul]
  rw [show p.1 * z + p.2 * y = y * p.2 + z * p.1 by ring, character_add]; ring

lemma w08_schwartz_inv (f : SchwartzMap Plane ℂ) : (f : Plane → ℂ) = 𝓕⁻ (𝓕 (f : Plane → ℂ)) := by
  have h := congrArg (fun g : SchwartzMap Plane ℂ ↦ (g : Plane → ℂ)) (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap Plane ℂ) f)
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at h
  exact h.symm

lemma w08_F_int (f : SchwartzMap Plane ℂ) : Integrable (𝓕 (f : Plane → ℂ)) :=
  (𝓕 f).integrable

lemma w08_F2_int (f : SchwartzMap Plane ℂ) :
    Integrable (fun p : ℝ × ℝ ↦ 𝓕 (f : Plane → ℂ) (point p.1 p.2)) :=
  (w08_P_mp.integrable_comp_emb w08P.measurableEmbedding).mpr (w08_F_int f)

lemma w08_asL2_of {d : ℕ} (g : X d → ℂ) (hg : MemLp g 2) : asL2 g = hg.toLp g := by
  unfold asL2; split_ifs with h
  · rfl
  · exact absurd hg h

lemma w08_asL2 (f : SchwartzMap Plane ℂ) : asL2 (f : Plane → ℂ) = f.toLp 2 := by
  unfold asL2; split_ifs with h
  · rfl
  · exact absurd (f.memLp 2) h

lemma w08_L2_mult (f : SchwartzMap Plane ℂ) (M : Plane → ℂ) (hM : Measurable M)
    (hMb : ∀ v, ‖M v‖ ≤ 1) :
    ∀ᵐ q : ℝ × ℝ, (multiplierL2 M (asL2 (f : Plane → ℂ)) : Plane → ℂ) (point q.1 q.2) =
      w08G (fun p ↦ M (point p.1 p.2) * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) q.1 q.2 := by
  set MF : Plane → ℂ := fun ξ ↦ M ξ * 𝓕 (f : Plane → ℂ) ξ with hMFdef
  have h1 : (Lp.fourierTransformₗᵢ (X 2) ℂ (asL2 (f : Plane → ℂ)) : Plane → ℂ) =ᵐ[volume]
      𝓕 (f : Plane → ℂ) := by
    rw [w08_asL2]
    have := SchwartzMap.toLp_fourier_eq (E := Plane) (F := ℂ) f
    change (Lp.fourierTransformₗᵢ (X 2) ℂ (f.toLp 2)) = _ at this
    rw [this]
    exact SchwartzMap.coeFn_toLp _ _ _
  have hMF1 : Integrable MF :=
    (w08_F_int f).bdd_mul hM.aestronglyMeasurable (Filter.Eventually.of_forall hMb)
  have hMF2 : MemLp MF 2 := by
    refine ((𝓕 f).memLp 2).of_le (f := MF) (hM.aestronglyMeasurable.mul
      (𝓕 f).continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [MF, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hMb v)
  have hae : (fun ξ ↦ M ξ * (Lp.fourierTransformₗᵢ (X 2) ℂ (asL2 (f : Plane → ℂ)) :
      Plane → ℂ) ξ) =ᵐ[volume] MF := by
    filter_upwards [h1] with ξ hξ; rw [hξ]
  have hasL2 : asL2 (fun ξ ↦ M ξ * (Lp.fourierTransformₗᵢ (X 2) ℂ (asL2 (f : Plane → ℂ)) :
      Plane → ℂ) ξ) = hMF2.toLp MF := by
    have hmem := hMF2.ae_eq hae.symm
    rw [w08_asL2_of _ hmem]
    exact MemLp.toLp_congr _ _ hae
  have hL := w08_L2inv_ae MF hMF1 hMF2
  have hL' : (multiplierL2 M (asL2 (f : Plane → ℂ)) : Plane → ℂ) =ᵐ[volume] 𝓕⁻ MF := by
    unfold multiplierL2; rw [hasL2]; exact hL
  have := w08_P_mp.quasiMeasurePreserving.ae_eq_comp hL'
  filter_upwards [this] with q hq
  simp only [Function.comp_apply, w08_P_apply] at hq
  rw [hq, w08_inv_point]

lemma w08_int_char (H : ℝ × ℝ → ℂ) (hH : Integrable H) (u : ℝ × ℝ → ℝ) (hu : Continuous u) :
    Integrable (fun p ↦ H p * character (u p)) :=
  hH.mul_bdd (continuous_character.comp hu).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ (norm_character _).le)

lemma w08_iter (H : ℝ × ℝ → ℂ) (hH : Integrable H) (z y : ℝ) :
    w08G H z y = ∫ a, (∫ b, H (a, b) * character (y * b)) * character (z * a) := by
  unfold w08G
  have hint : Integrable (fun p : ℝ × ℝ ↦ H p * character (y * p.2) * character (z * p.1))
      (volume.prod volume) :=
    w08_int_char _ (w08_int_char H hH (fun p ↦ y * p.2) (by fun_prop)) (fun p ↦ z * p.1) (by fun_prop)
  refine (integral_prod _ hint).trans ?_
  congr 1; ext a; simp only; rw [integral_mul_const]

lemma w08_fourier1_eq (g : ℝ → ℂ) : fourier1 g = 𝓕 g := by
  ext ξ
  rw [Real.fourier_real_eq, fourier1]
  congr 1; ext v
  rw [Circle.smul_def, ← w08_char_eq, smul_eq_mul, mul_comm, neg_mul]

lemma w08_inv_real (q : ℝ → ℂ) (z : ℝ) : 𝓕⁻ q z = ∫ a, q a * character (z * a) := by
  rw [Real.fourierInv_eq]
  congr 1; ext a
  rw [Circle.smul_def, ← w08_char_eq, smul_eq_mul, mul_comm]
  congr 2

lemma w08_slice (f : SchwartzMap Plane ℂ) (y ξ : ℝ) :
    fourier1 (fun z ↦ f (point z y)) ξ = ∫ b, 𝓕 (f : Plane → ℂ) (point ξ b) * character (y * b) := by
  set F := 𝓕 (f : Plane → ℂ) with hFdef
  set q : ℝ → ℂ := fun a ↦ ∫ b, F (point a b) * character (y * b) with hq
  obtain ⟨Cf, hCf0, hCf⟩ := w08_decay f
  obtain ⟨CF, hCF0, hCF⟩ := w08_decay (𝓕 f)
  have hFcont : Continuous F := (𝓕 f).continuous
  -- the slice is the inverse Fourier transform of `q`
  have hslice : (fun z ↦ f (point z y)) = 𝓕⁻ q := by
    ext z
    have := congrFun (w08_schwartz_inv f) (point z y)
    rw [this, w08_inv_point, w08_iter _ (w08_F2_int f), w08_inv_real]
  have hbound : ∀ a b, ‖F (point a b) * character (y * b)‖ ≤ CF * (1 + b ^ 2)⁻¹ := by
    intro a b
    rw [norm_mul, norm_character, mul_one]
    refine (hCF a b).trans ?_
    gcongr
    calc (1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹ ≤ 1 * (1 + b ^ 2)⁻¹ := by
          gcongr; exact inv_le_one_of_one_le₀ (by nlinarith)
      _ = _ := one_mul _
  have hqcont : Continuous q := by
    refine continuous_of_dominated (bound := fun b ↦ CF * (1 + b ^ 2)⁻¹) ?_ ?_ ?_ ?_
    · intro a
      exact ((hFcont.comp (w08_point_cont.comp (by fun_prop : Continuous fun b : ℝ ↦ (a, b)))).mul
        (continuous_character.comp (by fun_prop))).aestronglyMeasurable
    · intro a; exact Filter.Eventually.of_forall (hbound a)
    · exact integrable_inv_one_add_sq.const_mul _
    · refine Filter.Eventually.of_forall fun b ↦ ?_
      exact (hFcont.comp (w08_point_cont.comp (by fun_prop : Continuous fun a : ℝ ↦ (a, b)))).mul
        continuous_const
  have hqint : Integrable q := by
    refine (integrable_inv_one_add_sq.const_mul (CF * ∫ b : ℝ, (1 + b ^ 2)⁻¹)).mono'
      hqcont.aestronglyMeasurable (Filter.Eventually.of_forall fun a ↦ ?_)
    have hb : ∀ b, ‖F (point a b) * character (y * b)‖ ≤
        CF * (1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹ := by
      intro b; rw [norm_mul, norm_character, mul_one, mul_assoc]; exact hCF a b
    refine (norm_integral_le_of_norm_le ((integrable_inv_one_add_sq).const_mul
      (CF * (1 + a ^ 2)⁻¹)) (Filter.Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [integral_const_mul]; ring
  have hFq : 𝓕 q = fun z ↦ f (point (-z) y) := by
    ext z
    have := congrFun hslice (-z)
    rw [this, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hFqint : Integrable (𝓕 q) := by
    rw [hFq]
    refine (integrable_inv_one_add_sq.const_mul Cf).mono'
      ((f.continuous.comp (w08_point_cont.comp (by fun_prop :
        Continuous fun z : ℝ ↦ (-z, y)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    refine (hCf (-z) y).trans ?_
    rw [neg_sq]
    have : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h2 : 0 ≤ (1 + z ^ 2)⁻¹ := by positivity
    calc Cf * ((1 + z ^ 2)⁻¹ * (1 + y ^ 2)⁻¹) ≤ Cf * ((1 + z ^ 2)⁻¹ * 1) := by gcongr
      _ = Cf * (1 + z ^ 2)⁻¹ := by ring
  rw [hslice, w08_fourier1_eq]
  exact hqint.fourier_fourierInv_eq hFqint hqcont.continuousAt

/-! ### The seven terms -/

lemma w08_khat (K : ℝ → ℂ) (hK : Integrable K) :
    Continuous (fourier1 K) ∧ ∀ t, ‖fourier1 K t‖ ≤ ∫ v, ‖K v‖ := by
  rw [w08_fourier1_eq]
  refine ⟨?_, fun t ↦ Real.norm_fourier_le_integral_norm K t⟩
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hK)]
  exact (Real.Lp.fourierTransform _).continuous

lemma w08_bdd_int (H : ℝ × ℝ → ℂ) (hH : Integrable H) (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m) (C : ℝ) (hmC : ∀ p, ‖m p‖ ≤ C) :
    Integrable (fun p ↦ m p * H p) :=
  hH.bdd_mul hm (Filter.Eventually.of_forall hmC)

lemma w08_T0 (f : SchwartzMap Plane ℂ) (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    coeff (fun y ↦ f (point x y)) φ =
      w08T φ (fun p ↦ 𝓕 (f : Plane → ℂ) (point p.1 p.2)) x := by
  rw [← w08_pair φ φ.integrable _ (w08_F2_int f) x]
  unfold coeff
  congr 1; ext y
  simp only
  rw [congrFun (w08_schwartz_inv f) (point x y), w08_inv_point]

lemma w08_T1 (f : SchwartzMap Plane ℂ) (φ : SchwartzMap ℝ ℂ) (m : ℝ → ℂ) (hm : Measurable m)
    (hmb : ∀ t, ‖m t‖ ≤ 1) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier m f (point x y)) φ =
      w08T φ (fun p ↦ m p.1 * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) x := by
  have hH : Integrable (fun p : ℝ × ℝ ↦ m p.1 * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) :=
    w08_bdd_int _ (w08_F2_int f) _ (hm.comp measurable_fst).aestronglyMeasurable 1
      (fun p ↦ hmb p.1)
  rw [← w08_pair φ φ.integrable _ hH x]
  unfold coeff
  congr 1; ext y
  congr 1
  rw [w08_iter _ hH]
  unfold horizontalMultiplier multiplier1 inverse1
  simp only [w08_point0, w08_point1]
  congr 1; ext ξ
  rw [w08_slice, ← integral_const_mul]
  congr 2; ext b; ring

lemma w08_T2 (f : SchwartzMap Plane ℂ) (φ : SchwartzMap ℝ ℂ) (M : Plane → ℂ)
    (hM : Measurable M) (hMb : ∀ v, ‖M v‖ ≤ 1) :
    ∀ᵐ x, coeff (fun y ↦ (multiplierL2 M (asL2 (f : Plane → ℂ)) : Plane → ℂ) (point x y)) φ =
      w08T φ (fun p ↦ M (point p.1 p.2) * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) x := by
  have hH : Integrable (fun p : ℝ × ℝ ↦ M (point p.1 p.2) * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) :=
    w08_bdd_int _ (w08_F2_int f) _ (hM.comp w08P.measurable).aestronglyMeasurable 1
      (fun p ↦ hMb _)
  have h := Measure.ae_ae_of_ae_prod (w08_L2_mult f M hM hMb)
  filter_upwards [h] with x hx
  rw [← w08_pair φ φ.integrable _ hH x]
  unfold coeff
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy]

lemma w08_T3 (f : SchwartzMap Plane ℂ) (φ : SchwartzMap ℝ ℂ) (M : Plane → ℂ)
    (hM : Measurable M) (hMb : ∀ v, ‖M v‖ ≤ 1) (K : ℝ → ℂ) (hK : Integrable K) (x : ℝ) :
    coeff (fun y ↦ horizontalConvolution K
        (multiplierL2 M (asL2 (f : Plane → ℂ)) : Plane → ℂ) (point x y)) φ =
      w08T φ (fun p ↦ M (point p.1 p.2) * 𝓕 (f : Plane → ℂ) (point p.1 p.2) *
        fourier1 K p.1) x := by
  set H : ℝ × ℝ → ℂ := fun p ↦ M (point p.1 p.2) * 𝓕 (f : Plane → ℂ) (point p.1 p.2) with hHdef
  have hH : Integrable H :=
    w08_bdd_int _ (w08_F2_int f) _ (hM.comp w08P.measurable).aestronglyMeasurable 1
      (fun p ↦ hMb _)
  obtain ⟨hKc, hKb⟩ := w08_khat K hK
  have hHK : Integrable (fun p ↦ H p * fourier1 K p.1) := by
    have := w08_bdd_int H hH (fun p ↦ fourier1 K p.1) (hKc.comp continuous_fst).aestronglyMeasurable
      _ (fun p ↦ hKb p.1)
    simpa [mul_comm] using this
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae (w08_L2_mult f M hM hMb)
  have h := Measure.ae_ae_of_ae_prod hswap
  rw [← w08_pair φ φ.integrable _ hHK x]
  unfold coeff
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  congr 1
  unfold horizontalConvolution convolution
  simp only [w08_point0, w08_point1]
  calc ∫ z, K (x - z) * (multiplierL2 M (asL2 (f : Plane → ℂ)) : Plane → ℂ) (point z y)
      = ∫ z, K (x - z) * ∫ p, (H p * character (y * p.2)) * character (z * p.1) := by
        refine integral_congr_ae ?_
        filter_upwards [hy] with z hz
        simp only [Prod.swap] at hz
        rw [hz]; rfl
    _ = ∫ p, (H p * character (y * p.2)) * fourier1 K p.1 * character (x * p.1) :=
        w08_conv K hK _ (w08_int_char H hH _ (by fun_prop)) x
    _ = w08G (fun p ↦ H p * fourier1 K p.1) x y := by
        unfold w08G; congr 1; ext p; ring

lemma w08_asL2R_of (g : ℝ → ℂ) (hg : MemLp g 2) : asL2R g = hg.toLp g := by
  unfold asL2R; split_ifs with h
  · rfl
  · exact absurd hg h

lemma w08_Phi (φ : SchwartzMap ℝ ℂ) :
    Continuous (fun b ↦ conj (fourier1 φ b)) ∧ ∀ b, ‖conj (fourier1 φ b)‖ ≤ ∫ v, ‖φ v‖ := by
  obtain ⟨h1, h2⟩ := w08_khat φ φ.integrable
  exact ⟨h1.star, fun b ↦ by rw [RCLike.norm_conj]; exact h2 b⟩

lemma w08_HPhi_int (φ : SchwartzMap ℝ ℂ) (H : ℝ × ℝ → ℂ) (hH : Integrable H) :
    Integrable (fun p ↦ H p * conj (fourier1 φ p.2)) := by
  obtain ⟨h1, h2⟩ := w08_Phi φ
  have := w08_bdd_int H hH (fun p ↦ conj (fourier1 φ p.2)) (h1.comp continuous_snd).aestronglyMeasurable
    _ (fun p ↦ h2 p.2)
  simpa [mul_comm] using this

lemma w08T_int (φ : SchwartzMap ℝ ℂ) (H : ℝ × ℝ → ℂ) (hH : Integrable H) (x : ℝ) :
    Integrable (fun p ↦ H p * conj (fourier1 φ p.2) * character (x * p.1)) :=
  w08_int_char _ (w08_HPhi_int φ H hH) _ (by fun_prop)

lemma w08T_add (φ : SchwartzMap ℝ ℂ) (H₁ H₂ : ℝ × ℝ → ℂ) (h₁ : Integrable H₁)
    (h₂ : Integrable H₂) (x : ℝ) :
    w08T φ (fun p ↦ H₁ p + H₂ p) x = w08T φ H₁ x + w08T φ H₂ x := by
  unfold w08T
  rw [← integral_add (w08T_int φ H₁ h₁ x) (w08T_int φ H₂ h₂ x)]
  congr 1; ext p; ring

lemma w08T_sub (φ : SchwartzMap ℝ ℂ) (H₁ H₂ : ℝ × ℝ → ℂ) (h₁ : Integrable H₁)
    (h₂ : Integrable H₂) (x : ℝ) :
    w08T φ (fun p ↦ H₁ p - H₂ p) x = w08T φ H₁ x - w08T φ H₂ x := by
  unfold w08T
  rw [← integral_sub (w08T_int φ H₁ h₁ x) (w08T_int φ H₂ h₂ x)]
  congr 1; ext p; ring

lemma w08T_cmul (φ : SchwartzMap ℝ ℂ) (H : ℝ × ℝ → ℂ) (c : ℂ) (x : ℝ) :
    w08T φ (fun p ↦ c * H p) x = c * w08T φ H x := by
  unfold w08T
  rw [← integral_const_mul]
  congr 1; ext p; ring

lemma w08T_iter (φ : SchwartzMap ℝ ℂ) (H : ℝ × ℝ → ℂ) (hH : Integrable H) (x : ℝ) :
    w08T φ H x = ∫ a, (∫ b, H (a, b) * conj (fourier1 φ b)) * character (x * a) := by
  unfold w08T
  refine (integral_prod _ (w08T_int φ H hH x)).trans ?_
  congr 1; ext a; simp only; rw [integral_mul_const]

lemma w08_T5 (φ : SchwartzMap ℝ ℂ) (H : ℝ × ℝ → ℂ) (hH : Integrable H) (CH : ℝ) (hCH0 : 0 ≤ CH)
    (hCH : ∀ a b, ‖H (a, b)‖ ≤ CH * ((1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹))
    (a : ℝ → ℂ) (ha : a =ᵐ[volume] w08T φ H) (m : ℝ → ℂ) (hm : Measurable m)
    (hmb : ∀ t, ‖m t‖ ≤ 1) :
    (multiplierL2R m a : ℝ → ℂ) =ᵐ[volume] w08T φ (fun p ↦ m p.1 * H p) := by
  obtain ⟨hΦc, hΦb⟩ := w08_Phi φ
  set CΦ := ∫ v, ‖φ v‖
  have hCΦ : 0 ≤ CΦ := integral_nonneg fun _ ↦ norm_nonneg _
  set A : ℝ → ℂ := fun a ↦ ∫ b, H (a, b) * conj (fourier1 φ b) with hAdef
  have hHΦ := w08_HPhi_int φ H hH
  have hA1 : Integrable A := hHΦ.integral_prod_left
  set I0 := ∫ b : ℝ, (1 + b ^ 2)⁻¹
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ by positivity
  set B := CH * CΦ * I0
  have hAb : ∀ a, ‖A a‖ ≤ B * (1 + a ^ 2)⁻¹ := by
    intro a
    have hb : ∀ b, ‖H (a, b) * conj (fourier1 φ b)‖ ≤ CH * CΦ * (1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹ := by
      intro b
      rw [norm_mul]
      calc ‖H (a, b)‖ * ‖conj (fourier1 φ b)‖ ≤ (CH * ((1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹)) * CΦ :=
            mul_le_mul (hCH a b) (hΦb b) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul
      (CH * CΦ * (1 + a ^ 2)⁻¹)) (Filter.Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [integral_const_mul]; ring
  have hA2 : MemLp A 2 := by
    refine (memLp_two_iff_integrable_sq_norm hA1.1).mpr ?_
    refine (integrable_inv_one_add_sq.const_mul (B ^ 2)).mono' (hA1.1.norm.pow 2)
      (Filter.Eventually.of_forall fun a ↦ ?_)
    have h1 : 0 < 1 + a ^ 2 := by positivity
    have h2 : (1 + a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h3 : 0 ≤ (1 + a ^ 2)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖A a‖ ^ 2 ≤ (B * (1 + a ^ 2)⁻¹) ^ 2 := by gcongr; exact hAb a
      _ = B ^ 2 * ((1 + a ^ 2)⁻¹ * (1 + a ^ 2)⁻¹) := by ring
      _ ≤ B ^ 2 * ((1 + a ^ 2)⁻¹ * 1) := by gcongr
      _ = B ^ 2 * (1 + a ^ 2)⁻¹ := by ring
  have hTA : ∀ x, w08T φ H x = 𝓕⁻ A x := by
    intro x; rw [w08T_iter φ H hH, w08_inv_real]
  have hL := w08_L2inv_ae A hA1 hA2
  set X := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hA2.toLp A) with hX
  have ha' : a =ᵐ[volume] (X : ℝ → ℂ) := by
    filter_upwards [ha, hL] with x h1 h2
    rw [h1, h2, hTA]
  have hamem : MemLp a 2 := (Lp.memLp X).ae_eq ha'.symm
  have hasL2R : asL2R a = X := by
    rw [w08_asL2R_of a hamem]
    exact (MemLp.toLp_congr hamem (Lp.memLp X) ha').trans (Lp.toLp_coeFn X _)
  set mA : ℝ → ℂ := fun ξ ↦ m ξ * A ξ with hmAdef
  have hmA1 : Integrable mA := hA1.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hmb)
  have hmA2 : MemLp mA 2 := by
    refine hA2.of_le (hm.aestronglyMeasurable.mul hA1.1) (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [mA, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hmb v)
  have hae : (fun ξ ↦ m ξ * (hA2.toLp A : ℝ → ℂ) ξ) =ᵐ[volume] mA := by
    filter_upwards [hA2.coeFn_toLp] with ξ hξ; rw [hξ]
  have hmul : multiplierL2R m a = (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hmA2.toLp mA) := by
    unfold multiplierL2R
    rw [hasL2R, hX, LinearIsometryEquiv.apply_symm_apply,
      w08_asL2R_of _ (hmA2.ae_eq hae.symm), MemLp.toLp_congr _ hmA2 hae]
  rw [hmul]
  filter_upwards [w08_L2inv_ae mA hmA1 hmA2] with x hx
  rw [hx, w08_inv_real, w08T_iter φ (fun p ↦ m p.1 * H p) (w08_bdd_int H hH _ (hm.comp measurable_fst).aestronglyMeasurable
    1 (fun p ↦ hmb p.1))]
  congr 1; ext t
  simp only [mA, A]
  rw [← integral_const_mul]
  congr 2; ext b; ring

lemma w08_T6 (φ : SchwartzMap ℝ ℂ) (H : ℝ × ℝ → ℂ) (hH : Integrable H)
    (a : ℝ → ℂ) (ha : a =ᵐ[volume] w08T φ H) (K : ℝ → ℂ) (hK : Integrable K) (x : ℝ) :
    convolution K a x = w08T φ (fun p ↦ H p * fourier1 K p.1) x := by
  unfold convolution
  calc ∫ z, K (x - z) * a z = ∫ z, K (x - z) * ∫ p, (H p * conj (fourier1 φ p.2)) *
        character (z * p.1) := by
        refine integral_congr_ae ?_
        filter_upwards [ha] with z hz
        rw [hz]; rfl
    _ = ∫ p, (H p * conj (fourier1 φ p.2)) * fourier1 K p.1 * character (x * p.1) :=
        w08_conv K hK _ (w08_HPhi_int φ H hH) x
    _ = _ := by unfold w08T; congr 1; ext p; ring

lemma w08_fourier_K (Ψ : ℝ → ℂ) (s : ℝ) (hs : 0 < s) (τ a : ℝ) :
    fourier1 (modulation τ (dilation s Ψ)) a = fourier1 Ψ (s * (a - τ)) := by
  unfold fourier1 modulation dilation
  have e : ∀ y, character (τ * y) * ((s⁻¹ : ℂ) * Ψ (y / s)) * character (-y * a) =
      (fun u ↦ (s⁻¹ : ℂ) * (Ψ u * character (-u * (s * (a - τ))))) (y / s) := by
    intro y
    simp only
    have : -(y / s) * (s * (a - τ)) = τ * y + -y * a := by field_simp; ring
    rw [this, character_add]; ring
  simp_rw [e]
  rw [Measure.integral_comp_div (fun u ↦ (s⁻¹ : ℂ) * (Ψ u * character (-u * (s * (a - τ))))) s,
    integral_const_mul, abs_of_pos hs, Complex.real_smul, ← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_mul]

lemma w08_K_int (Ψ : SchwartzMap ℝ ℂ) (s : ℝ) (hs : 0 < s) (τ : ℝ) :
    Integrable (modulation τ (dilation s Ψ)) := by
  unfold modulation dilation
  have h1 : Integrable (fun y ↦ (s⁻¹ : ℂ) * Ψ (y / s)) :=
    (Ψ.integrable.comp_div hs.ne').const_mul _
  exact h1.bdd_mul (continuous_character.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ (norm_character _).le)

lemma w08_ind_bound (E : Set Plane) (v : Plane) : ‖E.indicator (fun _ ↦ (1:ℂ)) v‖ ≤ 1 := by
  by_cases h : v ∈ E
  · rw [Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem h]; simp

lemma w08_coord (i : Fin 2) : Continuous (fun ζ : Plane ↦ ζ i) := by fun_prop

lemma w08_hilb_meas (τ : ℝ) : Measurable (hilbertSymbol τ) := by
  have hrs : Measurable realSign := by
    unfold realSign
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)
  unfold hilbertSymbol
  exact measurable_const.mul (Complex.measurable_ofReal.comp (hrs.comp (measurable_id.sub_const τ)))

lemma w08_hilb_bound (τ t : ℝ) : ‖hilbertSymbol τ t‖ ≤ 1 := by
  unfold hilbertSymbol realSign
  split_ifs <;> simp

def parabolicDilation (ell : ℤ) (x : Plane) : Plane :=
  point (pow2 ell*x 0) (pow2 (2*ell)*x 1)

lemma w09_pow2_mul (a b : ℤ) : pow2 a * pow2 b = pow2 (a + b) := by
  unfold pow2; rw [zpow_add₀ two_ne_zero]

lemma w09_pow2_inv (a : ℤ) : (pow2 a)⁻¹ = pow2 (-a) := by
  unfold pow2; rw [zpow_neg]

/-- The parabolic dilation as a linear map. -/
def w09_lin (ell : ℤ) : Plane →ₗ[ℝ] Plane :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm : (Fin 2 → ℝ) →ₗ[ℝ] Plane) ∘ₗ
    Matrix.toLin' (Matrix.diagonal ![pow2 ell, pow2 (2*ell)]) ∘ₗ
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.symm : Plane →ₗ[ℝ] (Fin 2 → ℝ))

lemma w09_lin_apply (ell : ℤ) (u : Plane) : w09_lin ell u = parabolicDilation ell u := by
  ext i
  fin_cases i <;> simp [w09_lin, parabolicDilation, point, Matrix.mulVec_diagonal]

lemma w09_lin_det (ell : ℤ) : LinearMap.det (w09_lin ell) = pow2 (3*ell) := by
  rw [w09_lin, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [w09_pow2_mul]; congr 1; ring

end RectangleFourierSum.Internal
