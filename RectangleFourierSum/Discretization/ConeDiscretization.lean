module

public import RectangleFourierSum.Discretization.GenModelCore

@[expose] public section

/-! # Discretization of the four oriented cones

Packet representations, reflections, cone decompositions, randomized vertical
symbols and the continuous-to-discrete limit prove
`complete_discretization_given_orientation_bound`, conditional on the generalized
finite-model bounds. The tree proof supplies those bounds independently. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform

namespace RectangleFourierSum.Internal.Discretization
open RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ### The first-cone packet representation -/

lemma k11_sum_Icc (g : ℤ → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.Icc (1:ℤ) N, g j = ∑ s ∈ Finset.range N, g ((s:ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, show ((n+1 : ℕ) : ℤ) = (n:ℤ) + 1 by push_cast; ring,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
    ring

/-- Part (a): the horizontal telescoping identity. -/
lemma k11_tele (β : ℝ → ℂ) (k : ℤ) (t ξ₀ : ℝ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (k + 7), qk β j (ξ₀ - t) =
      -(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 (k + 12)) t ξ₀ +
        (Real.pi : ℂ) * Complex.I * (realSign (ξ₀ - t) : ℂ) * (1 - β (ξ₀ - t)) := by
  set N := (k+7).toNat with hNdef
  have hN : (N : ℤ) = k + 7 := Int.toNat_of_nonneg (by omega)
  rw [← hN, k11_sum_Icc]
  have e1 : ∀ s : ℕ, qk β ((s:ℤ)+1) (ξ₀ - t) = -(Real.pi:ℂ) * Complex.I * (realSign (ξ₀ - t) : ℂ) *
      (β ((2:ℝ)^s * (ξ₀ - t)) - β ((2:ℝ)^(s+1) * (ξ₀ - t))) := by
    intro s
    unfold qk pow2
    rw [show (s:ℤ)+1-1 = ((s:ℕ):ℤ) by ring, zpow_natCast,
      show ((s:ℤ)+1) = ((s+1 : ℕ):ℤ) by push_cast; ring, zpow_natCast]
  simp_rw [e1]
  rw [cone_partition_and_telescoping.2]
  have hp : pow2 (k + 12) * (ξ₀ - t) / 32 = (2:ℝ) ^ N * (ξ₀ - t) := by
    have : pow2 (k + 12) = (2:ℝ) ^ N * 32 := by
      unfold pow2
      rw [show k + 12 = (N:ℤ) + 5 by omega, zpow_add₀ (by norm_num), zpow_natCast]
      norm_num
    rw [this]; ring
  unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
  simp only
  rw [hp]
  ring

lemma k11_gridShift_abs (a : Fin 3) (m : ℤ) : |gridShift a m| ≤ 2/3 := by
  unfold gridShift
  have h1 : |(-1 : ℝ) ^ (-m)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have h2 : ((a : ℕ) : ℝ) ≤ 2 := by
    have := a.isLt; exact_mod_cast (by omega : (a:ℕ) ≤ 2)
  rw [abs_div, abs_mul, h1, one_mul, Nat.abs_cast]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith

/-- Part (d): only classes with `512 < |c| < 2048` contribute. -/
lemma k11_support (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ) (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ)
    (a : Fin 3) (e : Bool) (c : ℝ) (ν : ℤ) (v : ℝ)
    (h : selectorMode β (χ₀ a e) ρ c ν v ≠ 0) : 512 < |c| ∧ |c| < 2048 := by
  obtain ⟨-, hK01⟩ := annular_cutoff_with_grid_margin
  obtain ⟨-, -, -, -, -, -, hAsupp⟩ := hK01 β hβ
  by_contra hc
  apply h
  unfold selectorMode
  have hz : EqOn (fun u ↦ ρ u * cutoffA β (v - u - c) * (χ₀ a e v : ℂ) *
      character (-(ν : ℝ) * u / 2)) (fun _ ↦ 0) (Icc (-1 : ℝ) 1) := by
    intro u hu
    simp only
    by_cases hv : χ₀ a e v = 0
    · simp [hv]
    have hvs : v ∈ Ioo (-5/12 : ℝ) (5/12) := hχ.2.2.1 a e (subset_tsupport _ hv)
    have hA : cutoffA β (v - u - c) = 0 := by
      by_contra hA
      obtain ⟨h1, h2⟩ := hAsupp _ hA
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hvs
      rw [not_and_or, not_lt, not_lt] at hc
      rcases hc with hc | hc
      · rcases abs_cases c with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;>
        rcases abs_cases (v - u - c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
      · rcases abs_cases c with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;>
        rcases abs_cases (v - u - c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
    simp [hA]
  rw [setIntegral_congr_fun measurableSet_Icc hz]
  simp

lemma k11_center (m n : ℤ) (a : Fin 3) :
    pow2 m * (Cell.mk (-m) n a).center = n + gridShift a m + 1/2 := by
  unfold Cell.center Cell.left Cell.length gridShift
  simp only
  have : pow2 m * pow2 (-m) = 1 := by unfold pow2; rw [← zpow_add₀ two_ne_zero]; simp
  linear_combination ((n:ℝ) + (-1:ℝ)^(-m) * ((a:ℕ):ℝ)/3 + 1/2) * this

/-- Part (b), in terms of `cutoffA`. -/
lemma k11_vertical (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ) (hχ : IsK03Partition χ₀)
    (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1)) (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1)
    (m : ℤ) (t ξ₁ : ℝ) :
    HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ Finset.Icc (⌊pow2 m * t ^ 2⌋ - 2100) (⌊pow2 m * t ^ 2⌋ + 2100),
          character ((ν : ℝ) * pow2 m * (t ^ 2 - (Cell.mk (-m) ⌊pow2 m * t ^ 2⌋ 0).center) / 2) *
            selectorMode β (χ₀ a (decide (Even m))) ρ ((⌊pow2 m * t ^ 2⌋ : ℝ) - n - gridShift a m) ν
              (pow2 m * (ξ₁ - (Cell.mk (-m) n a).center)))
        (cutoffA β (pow2 m * (ξ₁ - t ^ 2))) := by
  set b := ⌊pow2 m * t ^ 2⌋ with hb
  set W := Finset.Icc (b - 2100) (b + 2100) with hW
  set e := decide (Even m)
  set u := pow2 m * t ^ 2 - b - 1/2 with hu
  have hu' : u ∈ Icc (-1/2 : ℝ) (1/2) := by
    have h1 := Int.floor_le (pow2 m * t ^ 2)
    have h2 := Int.lt_floor_add_one (pow2 m * t ^ 2)
    rw [← hb] at h1 h2
    constructor <;> linarith
  have hph : ∀ ν : ℤ, character ((ν : ℝ) * pow2 m * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) =
      character ((ν : ℝ) * u / 2) := by
    intro ν
    have hc := k11_center m b 0
    have hg : gridShift 0 m = 0 := by simp [gridShift]
    rw [hg] at hc
    congr 1
    rw [hu]
    linear_combination (-(ν:ℝ) / 2) * hc
  obtain ⟨-, -, hK05⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  set A := cutoffA β (pow2 m * (ξ₁ - t ^ 2)) with hA
  have key : ∀ a : Fin 3, ∀ n : ℤ, HasSum (fun ν : ℤ ↦
      character ((ν : ℝ) * pow2 m * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) *
        selectorMode β (χ₀ a e) ρ ((b : ℝ) - n - gridShift a m) ν
          (pow2 m * (ξ₁ - (Cell.mk (-m) n a).center)))
      (A * (gridPartition χ₀ a n m ξ₁ : ℂ)) := by
    intro a n
    have := hK05 a e ((b : ℝ) - n - gridShift a m) u (pow2 m * (ξ₁ - (Cell.mk (-m) n a).center)) hu'
    have hc := k11_center m n a
    have e1 : pow2 m * (ξ₁ - (Cell.mk (-m) n a).center) - u - ((b : ℝ) - n - gridShift a m) =
        pow2 m * (ξ₁ - t ^ 2) := by rw [hu]; linear_combination (-1:ℝ) * hc
    have e2 : χ₀ a e (pow2 m * (ξ₁ - (Cell.mk (-m) n a).center)) = gridPartition χ₀ a n m ξ₁ := by
      unfold gridPartition; congr 1; linear_combination (-1:ℝ) * hc
    rw [e1, e2] at this
    simp_rw [hph]
    exact this
  have hsum := hasSum_sum (s := Finset.univ) fun a _ ↦ hasSum_sum (s := W) fun n _ ↦ key a n
  convert hsum using 1
  -- the finite sum of the partition equals one where `A ≠ 0`
  by_cases hA0 : A = 0
  · simp [hA0]
  have hz : ∀ an ∉ (Finset.univ ×ˢ W), gridPartition χ₀ an.1 an.2 m ξ₁ = 0 := by
    rintro ⟨a, n⟩ hn
    by_contra hg
    have hne : cutoffA β (pow2 m * (ξ₁ - t ^ 2)) * (gridPartition χ₀ a n m ξ₁ : ℂ) ≠ 0 :=
      mul_ne_zero hA0 (by exact_mod_cast hg)
    have h4 := (finite_rational_separation_classes β hβ χ₀ hχ m (t ^ 2) ξ₁ a n hne).2.1.2
    have hs := k11_gridShift_abs a m
    apply hn
    rw [Finset.mem_product, hW, Finset.mem_Icc]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h5 : |((b - n : ℤ) : ℝ)| < 1794 := by
      push_cast
      calc |(b:ℝ) - n| = |((b:ℝ) - n - gridShift a m) + gridShift a m| := by ring_nf
        _ ≤ |(b:ℝ) - n - gridShift a m| + |gridShift a m| := abs_add_le _ _
        _ < 1794 := by rw [← hb] at h4; linarith
    have h6 : |b - n| < 1794 := by exact_mod_cast h5
    rw [abs_lt] at h6
    constructor <;> omega
  have h1 := hχ.2.2.2 m ξ₁
  have h2 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (Fin 3 × ℤ)) hz
  have h3 := h1.unique h2
  rw [Finset.sum_product] at h3
  have : ∑ a : Fin 3, ∑ n ∈ W, A * (gridPartition χ₀ a n m ξ₁ : ℂ) =
      A * ((∑ a : Fin 3, ∑ n ∈ W, gridPartition χ₀ a n m ξ₁ : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  rw [this, ← h3]; simp

/-! ### Fourier identities for the slice input -/

lemma k11_g_bound (f : SchwartzMap Plane ℂ) : ∃ K, 0 ≤ K ∧ ∀ u y : ℝ,
    ‖fourier1 (fun x ↦ f (point x y)) u‖ ≤ (1 + u ^ 2)⁻¹ * (K * ((1 + |y|) ^ 4)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := k07_slice f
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
    have hgi : Integrable (fun v ↦ C * w * ((1 + |v|) ^ 2)⁻¹) := k07_w2_int.const_mul _
    have hcont : Continuous (iteratedDeriv k fy) :=
      ContDiff.continuous_iteratedDeriv' k (k07_slice_contDiff f y k)
    refine ⟨hgi.mono' hcont.aestronglyMeasurable (ae_of_all _ hb), ?_⟩
    calc ∫ v, ‖iteratedDeriv k fy v‖ ≤ ∫ v, C * w * ((1 + |v|) ^ 2)⁻¹ :=
          integral_mono_of_nonneg (ae_of_all _ fun v ↦ norm_nonneg _) hgi (ae_of_all _ hb)
      _ = C * Iw * w := by rw [integral_const_mul]; ring
  have h2 := Real.one_add_sq_mul_norm_fourier_le (k07_slice_contDiff f y 2)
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

lemma k11_point_cont : Continuous (fun p : ℝ × ℝ ↦ point p.1 p.2) := by
  have e : (fun p : ℝ × ℝ ↦ point p.1 p.2) = fun p ↦ p.1 • point 1 0 + p.2 • point 0 1 :=
    funext fun p ↦ k07_point_eq _ _
  rw [e]; fun_prop

lemma k11_g_meas (f : SchwartzMap Plane ℂ) :
    StronglyMeasurable (fun q : ℝ × ℝ ↦ fourier1 (fun x ↦ f (point x q.1)) q.2) := by
  have hc := continuous_character
  have hK : StronglyMeasurable
      (fun p : (ℝ × ℝ) × ℝ ↦ f (point p.2 p.1.1) * character (-p.2 * p.1.2)) := by
    apply Continuous.stronglyMeasurable
    have hp : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ point p.2 p.1.1) :=
      k11_point_cont.comp (f := fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.1)) (by fun_prop)
    exact (f.continuous.comp hp).mul (hc.comp (by fun_prop))
  exact hK.integral_prod_right' (ν := volume)

lemma k11_fourier2_int (f : SchwartzMap Plane ℂ) : Integrable (fourier2 f) := by
  rw [d07_fourier2_eq]; exact (𝓕 f).integrable

lemma k11_fourier2_cont (f : SchwartzMap Plane ℂ) : Continuous (fourier2 f) := by
  rw [d07_fourier2_eq]; exact (𝓕 f).continuous

lemma k11_inner (f : SchwartzMap Plane ℂ) (ξ0 ζ : ℝ) :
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

lemma k11_fourier_F (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) (x0 ζ : ℝ) :
    fourier1 (fun y ↦ multiplier1 m (fun x ↦ f (point x y)) x0) ζ =
      ∫ ξ0, m ξ0 * fourier2 f (point ξ0 ζ) * character (x0 * ξ0) := by
  obtain ⟨K, hK0, hK⟩ := k11_g_bound f
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set H : ℝ → ℝ → ℂ := fun y ξ ↦ m ξ * fourier1 (fun x ↦ f (point x y)) ξ * character (x0 * ξ) *
    character (-y * ζ) with hH
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hbi : Integrable (fun z : ℝ × ℝ ↦ ((1 + |z.1|) ^ 4)⁻¹ * (1 + z.2 ^ 2)⁻¹)
        (volume.prod volume) := k07_w4_int.mul_prod integrable_inv_one_add_sq
    refine (hbi.const_mul (B * K)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have h1 := (k11_g_meas f).aestronglyMeasurable (μ := volume.prod volume)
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
  rw [← k11_inner f ξ ζ, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only; ring

lemma k11_slice_id (f : SchwartzMap Plane ℂ) (m q : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) (hq : Measurable q) (Bq : ℝ) (hBq : ∀ ξ, ‖q ξ‖ ≤ Bq) (x : Plane) :
    ∫ ζ, q ζ * fourier1 (fun y ↦ multiplier1 m (fun x' ↦ f (point x' y)) (x 0)) ζ *
        character (x 1 * ζ) =
      ∫ ξ, m (ξ 0) * q (ξ 1) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hBq0 : 0 ≤ Bq := (norm_nonneg _).trans (hBq 0)
  have hfi : Integrable (fun p : ℝ × ℝ ↦ fourier2 f (Maximal.m02P p)) :=
    (Maximal.m02_P_mp.integrable_comp_emb Maximal.m02P.measurableEmbedding (g := fourier2 f)).2 (k11_fourier2_int f)
  have hI : Integrable (fun p : ℝ × ℝ ↦ m p.1 * q p.2 * fourier2 f (point p.1 p.2) *
      character (x 0 * p.1 + x 1 * p.2)) (volume.prod volume) := by
    refine (hfi.norm.const_mul (B * Bq)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have h3 : Measurable (fun p : ℝ × ℝ ↦ fourier2 f (point p.1 p.2)) :=
        (k11_fourier2_cont f).measurable.comp k11_point_cont.measurable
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
  rw [k11_fourier_F f m hm B hB (x 0) ζ, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ξ0 ↦ ?_)
  simp only
  rw [character_add]; ring

lemma k11_summable : Summable (fun ν : ℤ ↦ (1 + |(ν:ℝ)|) ^ (-(2:ℤ))) := by
  have hn : Summable (fun n : ℕ ↦ ((((n + 1 : ℕ)) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> refine hn.congr (fun n ↦ ?_)
  · simp only [Int.cast_natCast, Nat.abs_cast, zpow_neg, zpow_two]; push_cast; ring
  · simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, zpow_neg, zpow_two]; push_cast; ring

/-- Part (c): the packet expansion of the first-cone operator. -/
lemma k11_packet (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ) (hχ : IsK03Partition χ₀)
    (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1)) (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1)
    (b₀ : ℝ → ℂ) (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1)
    (k : ℤ) (t : ℝ) (f : SchwartzMap Plane ℂ) (x : Plane) :
      let Φ : ℝ → ℂ := fun v ↦ β (v / 32)
      let m := k + 12
      let b : ℤ := ⌊pow2 m * t ^ 2⌋
      ∃ S : ℤ → Fin 3 → ℤ → ℂ,
        (∀ (ν : ℤ) (a : Fin 3) (n : ℤ),
          HasSum (fun j : ℤ ↦
              coeff (lowPassInput Φ (pow2 m) t f (x 0))
                (halfFrameAnalysis (pow2 m) (Cell.mk (-m) n a).center b₀ j) *
              halfFrameSynthesis (pow2 m) (Cell.mk (-m) n a).center b₀
                (selectorMode β (χ₀ a (decide (Even m))) ρ ((b : ℝ) - n - gridShift a m) ν) j (x 1))
            (S ν a n)) ∧
        HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ Finset.Icc (b - 2100) (b + 2100),
            character ((ν : ℝ) * pow2 m * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) * S ν a n)
          (∫ ξ, highHilbertSymbol Φ (pow2 m) t (ξ 0) * qk β k (ξ 1 - t ^ 2) * fourier2 f ξ *
            character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  intro Φ m b
  obtain ⟨-, hK01⟩ := annular_cutoff_with_grid_margin
  obtain ⟨-, -, hΦ, hΦ1, hqk, hAs, hAsupp⟩ := hK01 β hβ
  obtain ⟨hsm, hdec, -⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  set e := decide (Even m) with he
  set h := pow2 m with hh
  have hh0 : 0 < h := pow2_pos m
  set W := Finset.Icc (b - 2100) (b + 2100) with hW
  set sm : Fin 3 → ℤ → ℤ → ℝ → ℂ := fun a n ν ↦
    selectorMode β (χ₀ a e) ρ ((b : ℝ) - n - gridShift a m) ν with hsmd
  set cn : Fin 3 → ℤ → ℝ := fun a n ↦ (Cell.mk (-m) n a).center with hcn
  set F := lowPassInput Φ h t f (x 0) with hF
  refine ⟨fun ν a n ↦ multiplier1 (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) F (x 1), ?_, ?_⟩
  · intro ν a n
    have K7 := finite_selector_spatial_packet_tails Φ hΦ b₀ hb hreal hb1 1
      (fun _ ↦ sm a n ν) (fun _ ↦ hsm a e _ ν) {t} {(m, cn a n)} (|x 0| + |x 1|) f
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := K7 ε hε
    refine ⟨Finset.Icc (-(R:ℤ)) R, fun J hJ ↦ ?_⟩
    rw [dist_eq_norm]
    exact hR J hJ x (by linarith [abs_nonneg (x 1)]) (by linarith [abs_nonneg (x 0)]) t
      (Finset.mem_singleton_self _) 0 (m, cn a n) (Finset.mem_singleton_self _)
  · -- symbols
    have hΦc : Continuous Φ := (hΦ.1 0).continuous
    obtain ⟨BΦ, hBΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
    obtain ⟨hHm, hHb⟩ := k07_hs Φ hΦc BΦ hBΦ h t
    have hAc : Continuous (cutoffA β) := (hAs 0).continuous
    have hAcs : HasCompactSupport (cutoffA β) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -1792) (b := 1792)) fun z hz ↦ ?_
      by_contra h0
      obtain ⟨-, h2⟩ := hAsupp z h0
      exact hz (abs_le.1 h2)
    obtain ⟨BA, hBA⟩ := hAc.bounded_above_of_compact_support hAcs
    set q : ℝ → ℂ := fun v ↦ qk β k (v - t ^ 2) with hq
    have hqc : Continuous q := by
      have : q = fun v ↦ cutoffA β (pow2 (k + 12) * (v - t ^ 2)) := funext fun v ↦ hqk k _
      rw [this]; exact hAc.comp (by fun_prop)
    have hqb : ∀ v, ‖q v‖ ≤ BA := fun v ↦ by simp only [hq, hqk k]; exact hBA _
    have hid := k11_slice_id f (highHilbertSymbol Φ h t) q hHm (1 + BΦ) hHb hqc.measurable BA hqb x
    simp only [hq] at hid
    rw [← hid]
    have hFe : F = fun y ↦ multiplier1 (highHilbertSymbol Φ h t) (fun x' ↦ f (point x' y)) (x 0) :=
      k07_lpi Φ h t f (x 0)
    rw [← hFe]
    -- the Fourier transform of the input
    set X : ℝ → ℂ := fun ζ ↦ fourier1 F ζ * character (x 1 * ζ) with hX
    obtain ⟨D, hD0, hD⟩ := k07_Fbound f (highHilbertSymbol Φ h t) (1 + BΦ)
      ((norm_nonneg _).trans (hHb 0)) hHb
    set BF := D * ∫ y : ℝ, ((1 + |y|) ^ 4)⁻¹ with hBF
    have hXb : ∀ ζ, ‖X ζ‖ ≤ BF := by
      intro ζ
      simp only [hX, norm_mul, norm_character, mul_one]
      unfold fourier1
      rw [hBF, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (k07_w4_int.const_mul D) (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, norm_character, mul_one, hFe]
      exact hD (x 0) y
    have hXm : AEStronglyMeasurable X volume := by
      have e1 : X = fun ζ ↦ (∫ ξ0, highHilbertSymbol Φ h t ξ0 * fourier2 f (point ξ0 ζ) *
          character (x 0 * ξ0)) * character (x 1 * ζ) := by
        funext ζ; simp only [hX]; rw [hFe, k11_fourier_F f _ hHm (1 + BΦ) hHb (x 0) ζ]
      rw [e1]
      refine StronglyMeasurable.aestronglyMeasurable ?_
      refine StronglyMeasurable.mul ?_ (continuous_character.comp (by fun_prop)).stronglyMeasurable
      refine StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦
        highHilbertSymbol Φ h t p.2 * fourier2 f (point p.2 p.1) * character (x 0 * p.2)) ?_
      refine Measurable.stronglyMeasurable ?_
      refine ((hHm.comp measurable_snd).mul ?_).mul (continuous_character.comp (by fun_prop)).measurable
      exact (k11_fourier2_cont f).measurable.comp
        (k11_point_cont.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) (by fun_prop)).measurable
    -- mode bounds
    obtain ⟨C0, hC0, hC0b⟩ := hdec 0 2
    simp only [iteratedDeriv_zero] at hC0b
    set ind : Fin 3 → ℤ → ℝ → ℝ := fun a n ↦
      Set.indicator (Icc (cn a n - 1 / h) (cn a n + 1 / h)) (fun _ ↦ (1:ℝ)) with hind
    have hindi : ∀ a n, Integrable (ind a n) := fun a n ↦
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (measure_Icc_lt_top (a := cn a n - 1 / h) (b := cn a n + 1 / h)).ne)
    have hind0 : ∀ a n ζ, 0 ≤ ind a n ζ := fun a n ζ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    set w : ℤ → ℝ := fun ν ↦ (1 + |(ν:ℝ)|) ^ (-(2:ℤ)) with hw
    have hw0 : ∀ ν, 0 ≤ w ν := fun ν ↦ by simp only [hw]; positivity
    have hMb : ∀ ν a n ζ, ‖sm a n ν (h * (ζ - cn a n))‖ ≤ C0 * w ν * ind a n ζ := by
      intro ν a n ζ
      by_cases hz : ζ ∈ Icc (cn a n - 1 / h) (cn a n + 1 / h)
      · simp only [hind, Set.indicator_of_mem hz, mul_one]
        exact hC0b a e _ ν _
      · simp only [hind, Set.indicator_of_notMem hz, mul_zero, norm_le_zero_iff]
        refine image_eq_zero_of_notMem_tsupport fun hs ↦ ?_
        have h1 := (hsm a e _ ν).2.2 hs
        rw [mem_Ioo] at h1
        apply hz
        have h2 : |h * (ζ - cn a n)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hh0, ← le_div_iff₀' hh0, abs_le] at h2
        constructor <;> linarith [h2.1, h2.2]
    have hMc : ∀ ν a n, Continuous (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) := fun ν a n ↦
      ((hsm a e _ ν).1 0).continuous.comp (by fun_prop)
    have hMI : ∀ ν a n, Integrable (fun ζ ↦ sm a n ν (h * (ζ - cn a n)) * X ζ) := by
      intro ν a n
      refine (((hindi a n).const_mul (C0 * w ν * BF))).mono'
        ((hMc ν a n).aestronglyMeasurable.mul hXm) (ae_of_all _ fun ζ ↦ ?_)
      rw [norm_mul]
      have := mul_le_mul (hMb ν a n ζ) (hXb ζ) (norm_nonneg _) (mul_nonneg (mul_nonneg hC0.le (hw0 ν)) (hind0 a n ζ))
      linarith [this, show C0 * w ν * ind a n ζ * BF = C0 * w ν * BF * ind a n ζ by ring]
    set G : ℤ → ℝ → ℂ := fun ν ζ ↦ (∑ a : Fin 3, ∑ n ∈ W,
      character ((ν : ℝ) * h * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) *
        sm a n ν (h * (ζ - cn a n))) * X ζ with hG
    have hfun : (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ W,
        character ((ν : ℝ) * h * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) *
          multiplier1 (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) F (x 1)) =
        fun ν ↦ ∫ ζ, G ν ζ := by
      funext ν
      simp only [hG, Finset.sum_mul]
      rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun n _ ↦ ?_)]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum _ (fun n _ ↦ ?_)]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [multiplier1, inverse1]
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
          simp only [hX]; ring
        · simp_rw [mul_assoc]; exact (hMI ν a n).const_mul _
      · simp_rw [mul_assoc]; exact (hMI ν a n).const_mul _
    show HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ W,
        character ((ν : ℝ) * h * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) *
          multiplier1 (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) F (x 1)) _
    rw [hfun]
    set Wd : ℝ → ℝ := fun ζ ↦ ∑ a : Fin 3, ∑ n ∈ W, ind a n ζ with hWd
    have hWdi : Integrable Wd := integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun n _ ↦ hindi a n
    have hlim := fun ζ ↦ (k11_vertical β hβ χ₀ hχ ρ hρ hρ1 m t ζ).mul_right (X ζ)
    have e2 : ∫ ζ, qk β k (ζ - t ^ 2) * fourier1 F ζ * character (x 1 * ζ) =
        ∫ ζ, cutoffA β (pow2 m * (ζ - t ^ 2)) * X ζ := by
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      simp only [hX, hqk k]; ring
    rw [e2]
    refine hasSum_integral_of_dominated_convergence (fun ν ζ ↦ C0 * BF * w ν * Wd ζ) ?_ ?_ ?_ ?_
      (ae_of_all _ hlim)
    · intro ν
      exact (Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
          (aestronglyMeasurable_const.mul (hMc ν a n).aestronglyMeasurable)).mul hXm
    · intro ν
      refine ae_of_all _ fun ζ ↦ ?_
      simp only [hG]
      rw [norm_mul]
      have hs : ‖∑ a : Fin 3, ∑ n ∈ W,
          character ((ν : ℝ) * h * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) *
            sm a n ν (h * (ζ - cn a n))‖ ≤ C0 * w ν * Wd ζ := by
        refine (norm_sum_le _ _).trans ?_
        simp only [hWd, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_character, one_mul]
        exact hMb ν a n ζ
      have hWd0 : 0 ≤ Wd ζ := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun n _ ↦ hind0 a n ζ
      calc _ ≤ C0 * w ν * Wd ζ * BF := mul_le_mul hs (hXb ζ) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · exact ae_of_all _ fun ζ ↦ ((k11_summable.mul_left (C0 * BF)).mul_right (Wd ζ))
    · have : (fun ζ ↦ ∑' ν, C0 * BF * w ν * Wd ζ) = fun ζ ↦ (∑' ν, C0 * BF * w ν) * Wd ζ :=
        funext fun ζ ↦ tsum_mul_right
      rw [this]; exact hWdi.const_mul _

lemma k11e_tele (β : ℝ → ℂ) (K : ℤ) (τ ξ : ℝ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ - τ) =
      -(Real.pi : ℂ) * (lowHilbertSymbol β 1 τ ξ - lowHilbertSymbol β (pow2 K.toNat) τ ξ) := by
  set N := K.toNat with hNdef
  have hIcc : Finset.Icc (1 : ℤ) K = Finset.Icc (1 : ℤ) (N : ℤ) := by
    rcases le_or_gt K 0 with h | h
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
    · rw [Int.toNat_of_nonneg h.le]
  rw [hIcc, k11_sum_Icc]
  have e1 : ∀ s : ℕ, qk β ((s:ℤ)+1) (ξ - τ) = -(Real.pi:ℂ) * Complex.I * (realSign (ξ - τ) : ℂ) *
      (β ((2:ℝ)^s * (ξ - τ)) - β ((2:ℝ)^(s+1) * (ξ - τ))) := by
    intro s
    unfold qk pow2
    rw [show (s:ℤ)+1-1 = ((s:ℕ):ℤ) by ring, zpow_natCast,
      show ((s:ℤ)+1) = ((s+1 : ℕ):ℤ) by push_cast; ring, zpow_natCast]
  simp_rw [e1]
  rw [cone_partition_and_telescoping.2]
  unfold lowHilbertSymbol hilbertSymbol pow2
  rw [zpow_natCast, one_mul]
  ring

lemma k11e_horiz_symbol (β : ℝ → ℂ) (t ξ : ℝ) :
    (Real.pi : ℂ) * Complex.I * (realSign (ξ - t) : ℂ) * (1 - β (ξ - t)) =
      (Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) 32 t ξ := by
  unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
  simp only
  rw [show (32 : ℝ) * (ξ - t) / 32 = ξ - t by ring]
  ring

lemma k11e_mult_one (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    multiplier1 (fun _ ↦ (1 : ℂ)) φ x = φ x := by
  unfold multiplier1 inverse1
  simp only [one_mul]
  exact l03_inv φ x

lemma k11e_fourier1_schwartz (g : SchwartzMap ℝ ℂ) :
    fourier1 g = ⇑(𝓕 g : SchwartzMap ℝ ℂ) := by
  rw [l10_fourier1_eq, SchwartzMap.fourier_coe]

lemma k11e_mult_cont (g : SchwartzMap ℝ ℂ) (m : ℝ → ℂ) (hm : Measurable m) (B : ℝ)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) : Continuous (multiplier1 m g) := by
  unfold multiplier1 inverse1
  rw [k11e_fourier1_schwartz]
  refine continuous_of_dominated (bound := fun ξ ↦ B * ‖(𝓕 g : SchwartzMap ℝ ℂ) ξ‖) ?_ ?_ ?_ ?_
  · intro x
    exact ((hm.aestronglyMeasurable.mul (𝓕 g).continuous.aestronglyMeasurable).mul
      (continuous_character.comp (by fun_prop)).aestronglyMeasurable)
  · intro x
    refine ae_of_all _ fun ξ ↦ ?_
    rw [norm_mul, norm_mul, norm_character, mul_one]
    exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)
  · exact (𝓕 g).integrable.norm.const_mul B
  · exact ae_of_all _ fun ξ ↦ continuous_const.mul (continuous_character.comp (by fun_prop))

lemma k11e_hilbert_meas (τ : ℝ) : Measurable (hilbertSymbol τ) := by
  unfold hilbertSymbol
  exact measurable_const.mul
    (Complex.measurable_ofReal.comp (k07_realSign_meas.comp (measurable_id.sub_const τ)))

lemma k11e_hilbert_norm (τ ξ : ℝ) : ‖hilbertSymbol τ ξ‖ ≤ 1 := by
  unfold hilbertSymbol
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact k07_realSign_abs _

lemma k11e_carleson1_meas (g : SchwartzMap ℝ ℂ) : Measurable (carleson1 g) := by
  have h : LowerSemicontinuous (carleson1 g) := by
    unfold carleson1
    refine lowerSemicontinuous_iSup fun τ ↦ ?_
    exact (ENNReal.continuous_ofReal.comp (k11e_mult_cont g _ (k11e_hilbert_meas τ) 1
      (k11e_hilbert_norm τ)).norm).lowerSemicontinuous
  exact h.measurable

lemma k11e_sgn_rep (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c) (ξ : ℝ) :
    ∫ τ, deriv c τ * (realSign (ξ - τ) : ℂ) = 2 * c ξ := by
  have hd : ∀ x, HasDerivAt c (deriv c x) x := fun x ↦
    ((hc.differentiable one_ne_zero) x).hasDerivAt
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hdi : Integrable (deriv c) := hdc.integrable_of_hasCompactSupport hcs.deriv
  have ht := hcs.is_zero_at_infty
  rw [cocompact_eq_atBot_atTop] at ht
  have h1 : ∫ τ in Iic ξ, deriv c τ = c ξ - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hd x) hdi.integrableOn
      (ht.mono_left le_sup_left)
  have h2 : ∫ τ in Ioi ξ, deriv c τ = 0 - c ξ :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hd x) hdi.integrableOn
      (ht.mono_left le_sup_right)
  have hFi : Integrable (fun τ ↦ deriv c τ * (realSign (ξ - τ) : ℂ)) := by
    refine hdi.mul_bdd (c := 1) ?_ (ae_of_all _ fun τ ↦ ?_)
    · exact (Complex.measurable_ofReal.comp
        (k07_realSign_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact k07_realSign_abs _
  rw [← intervalIntegral.integral_Iic_add_Ioi hFi.integrableOn hFi.integrableOn,
    integral_Iic_eq_integral_Iio]
  have e1 : ∫ τ in Iio ξ, deriv c τ * (realSign (ξ - τ) : ℂ) = ∫ τ in Iio ξ, deriv c τ := by
    refine setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦ ?_
    rw [k01_realSign_pos (sub_pos.2 (mem_Iio.1 hτ))]; simp
  have e2 : ∫ τ in Ioi ξ, deriv c τ * (realSign (ξ - τ) : ℂ) = ∫ τ in Ioi ξ, -deriv c τ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    rw [k01_realSign_neg (sub_neg.2 (mem_Ioi.1 hτ))]; simp
  rw [e1, e2, integral_neg, ← integral_Iic_eq_integral_Iio, h1, h2]
  ring

lemma k11e_smooth_dom (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c)
    (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    ENNReal.ofReal ‖multiplier1 c g x‖ ≤ (∫⁻ τ, ‖deriv c τ‖ₑ) * carleson1 g x := by
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hdi : Integrable (deriv c) := hdc.integrable_of_hasCompactSupport hcs.deriv
  set G := (𝓕 g : SchwartzMap ℝ ℂ) with hG
  set M : ℝ → ℂ := fun τ ↦ multiplier1 (hilbertSymbol τ) g x with hM
  set H : ℝ → ℝ → ℂ := fun ξ τ ↦ (2:ℂ)⁻¹ * (deriv c τ * (realSign (ξ - τ) : ℂ) *
    (G ξ * character (x * ξ))) with hH
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine (G.integrable.norm.mul_prod hdi.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact measurable_const.mul (((hdc.measurable.comp measurable_snd).mul
        (Complex.measurable_ofReal.comp (k07_realSign_meas.comp
          (measurable_fst.sub measurable_snd)))).mul ((G.continuous.measurable.comp measurable_fst).mul
          ((continuous_character.comp (continuous_const.mul continuous_id)).measurable.comp measurable_fst)))
    · obtain ⟨ξ, τ⟩ := p
      simp only [Function.uncurry_apply_pair, hH, norm_mul, norm_inv, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, norm_character, mul_one]
      have hs := k07_realSign_abs (ξ - τ)
      calc 2⁻¹ * (‖deriv c τ‖ * |realSign (ξ - τ)| * ‖G ξ‖)
          ≤ 1 * (‖deriv c τ‖ * 1 * ‖G ξ‖) := by gcongr; norm_num
        _ = ‖G ξ‖ * ‖deriv c τ‖ := by ring
  have key : multiplier1 c g x = ∫ τ, (2:ℂ)⁻¹ * (deriv c τ * (-Complex.I * M τ)) := by
    have e1 : multiplier1 c g x = ∫ ξ, ∫ τ, H ξ τ := by
      unfold multiplier1 inverse1
      rw [k11e_fourier1_schwartz]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only [hH]
      rw [integral_const_mul, integral_mul_const, k11e_sgn_rep c hc hcs ξ]
      ring
    rw [e1, integral_integral_swap hHi]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp only [hH, hM]
    have e2 : multiplier1 (hilbertSymbol τ) g x =
        Complex.I * ∫ ξ, (realSign (ξ - τ) : ℂ) * (G ξ * character (x * ξ)) := by
      unfold multiplier1 inverse1 hilbertSymbol
      rw [k11e_fourier1_schwartz, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only; ring
    rw [e2, integral_const_mul]
    have e3 : ∫ ξ, deriv c τ * (realSign (ξ - τ) : ℂ) * (G ξ * character (x * ξ)) =
        deriv c τ * ∫ ξ, (realSign (ξ - τ) : ℂ) * (G ξ * character (x * ξ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only; ring
    rw [e3]
    have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [← mul_assoc (-Complex.I), hI, one_mul]
  rw [key, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_mul_const _ hdc.measurable.enorm]
  refine lintegral_mono fun τ ↦ ?_
  simp only [enorm_mul, enorm_neg]
  have h2 : ‖(2:ℂ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_ofNat]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  have hMτ : ‖M τ‖ₑ ≤ carleson1 g x := by
    rw [← ofReal_norm]
    exact le_iSup (fun τ ↦ ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ) g x‖) τ
  rw [hI, one_mul]
  calc ‖(2:ℂ)⁻¹‖ₑ * (‖deriv c τ‖ₑ * ‖M τ‖ₑ) ≤ 1 * (‖deriv c τ‖ₑ * carleson1 g x) := by
        gcongr
    _ = _ := one_mul _

lemma k11e_point_tg0 (y : ℝ) : Function.HasTemperateGrowth (fun u : ℝ ↦ point u y) := by
  have e : (fun u : ℝ ↦ point u y) =
      fun u ↦ ContinuousLinearMap.toSpanSingleton ℝ (point 1 0) u + y • point 0 1 := by
    funext u; rw [k07_point_eq, ContinuousLinearMap.toSpanSingleton_apply]
  rw [e]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

lemma k11e_point_tg1 (u : ℝ) : Function.HasTemperateGrowth (fun y : ℝ ↦ point u y) := by
  have e : (fun y : ℝ ↦ point u y) =
      fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (point 0 1) y + u • point 1 0 := by
    funext y; rw [k07_point_eq, ContinuousLinearMap.toSpanSingleton_apply, add_comm]
  rw [e]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

/-- Horizontal slices of a Schwartz function are Schwartz. -/
lemma k11e_slice0 (f : SchwartzMap Plane ℂ) (y : ℝ) :
    ∃ S : SchwartzMap ℝ ℂ, ∀ u, S u = f (point u y) := by
  refine ⟨SchwartzMap.compCLM ℂ (k11e_point_tg0 y) ⟨1, 1, fun u ↦ ?_⟩ f, fun u ↦ rfl⟩
  have := (k07_point_abs u y).1
  rw [Real.norm_eq_abs]; simp only [pow_one, one_mul]; linarith [norm_nonneg (point u y)]

/-- Vertical slices of a Schwartz function are Schwartz. -/
lemma k11e_slice1 (G : SchwartzMap Plane ℂ) (u : ℝ) :
    ∃ S : SchwartzMap ℝ ℂ, ∀ y, S y = G (point u y) := by
  refine ⟨SchwartzMap.compCLM ℂ (k11e_point_tg1 u) ⟨1, 1, fun y ↦ ?_⟩ G, fun y ↦ rfl⟩
  have := (k07_point_abs u y).2
  rw [Real.norm_eq_abs]; simp only [pow_one, one_mul]; linarith [norm_nonneg (point u y)]

/-- A vertical Fourier multiplier acts on the vertical slices. -/
lemma k11e_vert (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ ξ, ‖a ξ‖ ≤ B) (x : Plane) :
    ∫ ξ, a (ξ 1) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      multiplier1 a (fun y ↦ f (point (x 0) y)) (x 1) := by
  have h := k11_slice_id f (fun _ ↦ (1:ℂ)) a measurable_const 1 (fun _ ↦ by simp) ha B hB x
  have hF : (fun y ↦ multiplier1 (fun _ ↦ (1:ℂ)) (fun x' ↦ f (point x' y)) (x 0)) =
      fun y ↦ f (point (x 0) y) := by
    funext y
    obtain ⟨S, hS⟩ := k11e_slice0 f y
    have : (fun x' ↦ f (point x' y)) = ⇑S := funext fun u ↦ (hS u).symm
    rw [this, k11e_mult_one, hS]
  rw [hF] at h
  simp only [one_mul] at h
  rw [← h]
  rfl

/-- The coordinate swap of the plane. -/
def k11eSwap : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

lemma k11e_swap0 (z : Plane) : k11eSwap z 0 = z 1 := by
  simp [k11eSwap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

lemma k11e_swap1 (z : Plane) : k11eSwap z 1 = z 0 := by
  simp [k11eSwap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

lemma k11e_swap_point (u v : ℝ) : k11eSwap (point u v) = point v u := by
  ext i; fin_cases i
  · simp [k11e_swap0]
  · simp [k11e_swap1]

lemma k11e_fourier2_swap (f : SchwartzMap Plane ℂ) (ξ : Plane) :
    fourier2 (fun z ↦ f (k11eSwap z)) ξ = fourier2 f (k11eSwap ξ) := by
  unfold fourier2
  have hmp := k11eSwap.measurePreserving
  rw [← hmp.integral_comp k11eSwap.toHomeomorph.measurableEmbedding
    (fun w ↦ f w * character (-(w 0 * (k11eSwap ξ) 0 + w 1 * (k11eSwap ξ) 1)))]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [k11e_swap0, k11e_swap1]
  congr 2; ring

/-- A horizontal Fourier multiplier acts on the horizontal slices. -/
lemma k11e_horiz (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ ξ, ‖a ξ‖ ≤ B) (x : Plane) :
    ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) =
      multiplier1 a (fun u ↦ f (point u (x 1))) (x 0) := by
  set f' : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ k11eSwap.toContinuousLinearEquiv f with hf'
  have hf'a : ∀ z, f' z = f (k11eSwap z) := fun z ↦ rfl
  have h := k11e_vert f' a ha B hB (k11eSwap x)
  have e1 : (fun y ↦ f' (point ((k11eSwap x) 0) y)) = fun u ↦ f (point u (x 1)) := by
    funext y; rw [hf'a, k11e_swap_point, k11e_swap0]
  rw [e1, k11e_swap1] at h
  rw [← h]
  have hmp := k11eSwap.measurePreserving
  rw [← hmp.integral_comp k11eSwap.toHomeomorph.measurableEmbedding
    (fun ξ ↦ a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hfun : (⇑f' : Plane → ℂ) = fun z ↦ f (k11eSwap z) := funext hf'a
  simp only [hfun, k11e_fourier2_swap, k11e_swap0, k11e_swap1]
  congr 2; ring

/-- The two-dimensional multiplier with a temperate horizontal symbol is Schwartz. -/
lemma k11e_mult2 (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : a.HasTemperateGrowth) :
    ∃ G : SchwartzMap Plane ℂ, ∀ x : Plane,
      G x = ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) := by
  have ha2 : (fun ξ : Plane ↦ a (ξ 0)).HasTemperateGrowth :=
    ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasTemperateGrowth
  refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : Plane ↦ a (ξ 0)) (𝓕 f)), fun x ↦ ?_⟩
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, d07_fourier2_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only
  rw [SchwartzMap.smulLeftCLM_apply_apply ha2, smul_eq_mul, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul, d07_inner, real_inner_comm, character]
  push_cast
  ring_nf

lemma k11e_eLpNorm_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ) (hp : 0 < p)
    (g : X → ℂ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le]

lemma k11e_lp_pow {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ) (hp : 0 < p)
    (F : X → ℝ≥0∞) (g : X → ℂ) (hg : AEStronglyMeasurable g μ) (C : ℝ)
    (h : nonnegativeLpNorm μ p F ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) μ) :
    ∫⁻ x, F x ^ p ∂μ ≤ ENNReal.ofReal C ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  unfold nonnegativeLpNorm at h
  rw [k11e_eLpNorm_eq μ p hp g hg] at h
  have h2 := ENNReal.rpow_le_rpow h hp.le
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h2
  exact h2

lemma k11e_lp_of_pow {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ) (hp : 0 < p)
    (F : X → ℝ≥0∞) (g : X → ℂ) (hg : AEStronglyMeasurable g μ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∫⁻ x, F x ^ p ∂μ ≤ ENNReal.ofReal K * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) :
    nonnegativeLpNorm μ p F ≤
      ENNReal.ofReal (K ^ (1 / p)) * eLpNorm g (ENNReal.ofReal p) μ := by
  unfold nonnegativeLpNorm
  rw [k11e_eLpNorm_eq μ p hp g hg, ← ENNReal.ofReal_rpow_of_nonneg hK (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

lemma k11e_holder_tsum (v Y : ℤ → ℝ≥0∞) (p : ℝ) (hp : 1 ≤ p) :
    (∑' n, v n * Y n) ^ p ≤ (∑' n, v n) ^ (p - 1) * ∑' n, v n * Y n ^ p := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 - p⁻¹ := by
    have : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    linarith
  have h1 : ∑' n, v n * Y n ≤
      (∑' n, v n) ^ (1 - p⁻¹) * (∑' n, v n * Y n ^ p) ^ p⁻¹ := by
    refine ENNReal.summable.tsum_le_of_sum_le fun s ↦ ?_
    refine (ENNReal.inner_le_weight_mul_Lp_of_nonneg s hp v Y).trans ?_
    gcongr
    · exact ENNReal.sum_le_tsum s
    · exact ENNReal.sum_le_tsum s
  refine (ENNReal.rpow_le_rpow h1 hp0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  congr 2
  field_simp

lemma k11e_plane_le (F : Plane → ℝ≥0∞) : ∫⁻ z, F z ≤ ∫⁻ u, ∫⁻ v, F (point u v) := by
  rw [← Maximal.m02_P_mp.lintegral_comp_emb Maximal.m02P.measurableEmbedding,
    Measure.volume_eq_prod]
  exact lintegral_prod_le _

lemma k11e_beta_zero {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {w : ℝ} (hw : 7/32 ≤ |w|) : β w = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  have h1 := hβ.2.2.2.2 h
  rw [mem_Ioo] at h1
  have := abs_lt.2 ⟨by linarith [h1.1], h1.2⟩
  linarith

lemma k11e_beta_hcs {β : ℝ → ℂ} (hβ : IsK01Cutoff β) : HasCompactSupport β :=
  k01_hasCompactSupport (R := 7/32) fun _ hv ↦ k11e_beta_zero hβ hv.le

lemma k11e_beta_bdd {β : ℝ → ℂ} (hβ : IsK01Cutoff β) : ∃ B, 0 ≤ B ∧ ∀ u, ‖β u‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((hβ.1 0).continuous).bounded_above_of_compact_support (k11e_beta_hcs hβ)
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

lemma k11e_Phi {β : ℝ → ℂ} (hβ : IsK01Cutoff β) :
    smoothCompact (fun v ↦ β (v / 32)) (Ioo (-8) 8) ∧ ∀ u ∈ Icc (-4 : ℝ) 4, β (u / 32) = 1 := by
  have hz : ∀ v : ℝ, 7 < |v| → β (v / 32) = 0 := fun v hv ↦ by
    refine k11e_beta_zero hβ ?_
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 32), le_div_iff₀ (by norm_num)]
    linarith
  refine ⟨⟨fun r ↦ (hβ.1 r).comp (contDiff_id.div_const 32), k01_hasCompactSupport hz,
    (k01_tsupport_subset hz).trans fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩,
    fun u hu ↦ hβ.2.2.2.1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩

lemma k11e_m0_eq (β : ℝ → ℂ) (ξ : ℝ) :
    highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ξ =
      (realSign ξ : ℂ) * (Complex.I * (1 - β ξ)) := by
  unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
  simp only [sub_zero]
  rw [show (32 : ℝ) * ξ / 32 = ξ by ring]
  ring

lemma k11e_m0_tg {β : ℝ → ℂ} (hβ : IsK01Cutoff β) :
    (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0).HasTemperateGrowth := by
  set m := highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 with hm
  have hme : m = fun ξ ↦ (realSign ξ : ℂ) * (Complex.I * (1 - β ξ)) :=
    funext (k11e_m0_eq β)
  have hsm : ∀ r : ℕ, ContDiff ℝ r m := fun r ↦ by
    rw [hme]
    refine k01_sign_mul_contDiff (contDiff_const.mul (contDiff_const.sub (hβ.1 r)))
      (by norm_num : (0:ℝ) < 5/32) fun v hv ↦ ?_
    rw [hβ.2.2.2.1 v ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩]; ring
  have hinf : ContDiff ℝ (⊤ : ℕ∞) m := contDiff_infty.2 hsm
  obtain ⟨B, hB0, hB⟩ := k11e_beta_bdd hβ
  -- the derivative has compact support
  have hloc : ∀ x : ℝ, 1 < |x| → fderiv ℝ m x = 0 := by
    intro x hx
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; norm_num at hx) with hneg | hpos
    · have hx' : x < -1 := by
        have := abs_of_neg hneg; linarith
      have : m =ᶠ[𝓝 x] fun _ ↦ -Complex.I := by
        filter_upwards [Iio_mem_nhds (show x < -1/2 by linarith)] with v hv
        rw [hme]; simp only
        rw [k01_realSign_neg (by linarith [mem_Iio.1 hv]),
          k11e_beta_zero hβ (by rw [abs_of_neg (by linarith [mem_Iio.1 hv])]; linarith [mem_Iio.1 hv])]
        push_cast; ring
      rw [this.fderiv_eq]; simp
    · have hx' : 1 < x := by
        have := abs_of_pos hpos; linarith
      have : m =ᶠ[𝓝 x] fun _ ↦ Complex.I := by
        filter_upwards [Ioi_mem_nhds (show 1/2 < x by linarith)] with v hv
        rw [hme]; simp only
        rw [k01_realSign_pos (by linarith [mem_Ioi.1 hv]),
          k11e_beta_zero hβ (by rw [abs_of_pos (by linarith [mem_Ioi.1 hv])]; linarith [mem_Ioi.1 hv])]
        push_cast; ring
      rw [this.fderiv_eq]; simp
  have hcs : HasCompactSupport (fderiv ℝ m) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx ↦ ?_
    refine hloc x ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have := neg_abs_le x; linarith
    · linarith [le_abs_self x]
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ m) := hinf.fderiv_right (by simp)
  refine Function.HasTemperateGrowth.of_fderiv (hcs.hasTemperateGrowth hfd)
    (hinf.differentiable (by simp)) (k := 0) (C := 1 + B) fun x ↦ ?_
  rw [pow_zero, mul_one, hme]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
  have h1 := k07_realSign_abs x
  have h2 : ‖1 - β x‖ ≤ 1 + B := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hB x])
  calc |realSign x| * ‖1 - β x‖ ≤ 1 * (1 + B) := by gcongr
    _ = 1 + B := one_mul _

lemma k11e_low_meas_bdd {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (B : ℝ) (hB : ∀ u, ‖β u‖ ≤ B)
    (s N : ℝ) : Measurable (lowHilbertSymbol β s N) ∧ ∀ ξ, ‖lowHilbertSymbol β s N ξ‖ ≤ B := by
  refine ⟨(k11e_hilbert_meas N).mul (((hβ.1 0).continuous.comp (by fun_prop)).measurable),
    fun ξ ↦ ?_⟩
  unfold lowHilbertSymbol
  rw [norm_mul]
  calc ‖hilbertSymbol N ξ‖ * ‖β (s * (ξ - N))‖ ≤ 1 * B :=
        mul_le_mul (k11e_hilbert_norm N ξ) (hB _) (norm_nonneg _) zero_le_one
    _ = B := one_mul _

/-- Properties of a rescaled compactly supported smooth coefficient. -/
lemma k11e_coef_props (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-73) 73)) (κ : ℂ) :
    let c : ℝ → ℂ := fun ξ ↦ κ * η (32 * ξ)
    c.HasTemperateGrowth ∧ Measurable c ∧ ContDiff ℝ 1 c ∧ HasCompactSupport c ∧
      (∀ ξ, deriv c ξ = κ * (deriv η (32 * ξ) * 32)) := by
  intro c
  have hsm : ∀ r : ℕ, ContDiff ℝ r c := fun r ↦
    contDiff_const.mul ((hη.1 r).comp (contDiff_const.mul contDiff_id))
  have hcs : HasCompactSupport c := by
    refine k01_hasCompactSupport (R := 3) fun v hv ↦ ?_
    simp only [c]
    have h0 : η (32 * v) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have h1 := hη.2.2 h
      rw [mem_Icc] at h1
      have : |32 * v| ≤ 73 := abs_le.2 h1
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 32)] at this
      linarith
    rw [h0, mul_zero]
  refine ⟨hcs.hasTemperateGrowth (contDiff_infty.2 hsm), (hsm 0).continuous.measurable,
    by exact_mod_cast hsm 1, hcs, fun ξ ↦ ?_⟩
  have hd : HasDerivAt η (deriv η (32 * ξ)) (32 * ξ) :=
    (((hη.1 1).differentiable one_ne_zero) _).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ ↦ 32 * x) 32 ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (32:ℝ)
  have h4 := hd.scomp ξ h2
  have h3 := h4.const_mul κ
  convert h3.deriv using 1
  all_goals first | rfl | (rw [Complex.real_smul]; push_cast; ring)

lemma k11e_coef_deriv_int (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-73) 73)) (κ : ℂ) (B : ℝ)
    (hB : ∀ u, ‖κ * deriv η u‖ ≤ B) :
    ∫⁻ ξ, ‖deriv (fun ξ ↦ κ * η (32 * ξ)) ξ‖ₑ ≤ ENNReal.ofReal (32 * B) * ENNReal.ofReal 6 := by
  obtain ⟨-, -, -, -, hder⟩ := k11e_coef_props η hη κ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hpt : ∀ ξ, ‖deriv (fun ξ ↦ κ * η (32 * ξ)) ξ‖ₑ ≤
      (Icc (-3 : ℝ) 3).indicator (fun _ ↦ ENNReal.ofReal (32 * B)) ξ := by
    intro ξ
    rw [hder ξ]
    by_cases hξ : ξ ∈ Icc (-3 : ℝ) 3
    · rw [indicator_of_mem hξ, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc, norm_mul, Complex.norm_ofNat]
      linarith [hB (32 * ξ)]
    · rw [indicator_of_notMem hξ]
      have : deriv η (32 * ξ) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
        have h1 := hη.2.2 (tsupport_deriv_subset h)
        rw [mem_Icc] at h1
        apply hξ
        constructor <;> linarith [h1.1, h1.2]
      rw [this]; simp
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  norm_num

lemma k11e_int_aux (f : SchwartzMap Plane ℂ) (h : Plane → ℂ) (hm : Measurable h) (B : ℝ)
    (hb : ∀ ξ, ‖h ξ‖ ≤ B) (x : Plane) :
    Integrable (fun ξ ↦ h ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  refine ((k11_fourier2_int f).norm.const_mul B).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact ((hm.aestronglyMeasurable.mul (k11_fourier2_cont f).aestronglyMeasurable).mul
      (continuous_character.comp (by fun_prop)).aestronglyMeasurable)
  · rw [norm_mul, norm_mul, norm_character, mul_one]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

lemma k11e_low_id {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (Ba : ℝ) (hBa : ∀ ξ, ‖a ξ‖ ≤ Ba)
    (G : SchwartzMap Plane ℂ)
    (hG : ∀ x : Plane, G x = ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (S : ℝ → SchwartzMap ℝ ℂ) (hS : ∀ x0 y, S x0 y = G (point x0 y)) (s N : ℝ) (x : Plane) :
    ∫ ξ, a (ξ 0) * lowHilbertSymbol β s N (ξ 1) * fourier2 f ξ *
        character (x 0 * ξ 0 + x 1 * ξ 1) =
      multiplier1 (lowHilbertSymbol β s N) (S (x 0)) (x 1) := by
  obtain ⟨hq, hqb⟩ := k11e_low_meas_bdd hβ Bβ hBβ s N
  have h := k11_slice_id f a (lowHilbertSymbol β s N) ha Ba hBa hq Bβ hqb x
  rw [← h]
  have hF : (fun y ↦ multiplier1 a (fun x' ↦ f (point x' y)) (x 0)) = ⇑(S (x 0)) := by
    funext y
    rw [hS, hG, k11e_horiz f a ha Ba hBa (point (x 0) y), Maximal.m02_point0,
      Maximal.m02_point1]
  rw [hF]
  rfl

lemma k11e_sym_bound {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (CΦ : ℝ) (hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x)
    (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (Ba : ℝ) (hBa : ∀ ξ, ‖a ξ‖ ≤ Ba)
    (G : SchwartzMap Plane ℂ)
    (hG : ∀ x : Plane, G x = ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (S : ℝ → SchwartzMap ℝ ℂ) (hS : ∀ x0 y, S x0 y = G (point x0 y)) (s N : ℝ) (hs : 0 < s)
    (x : Plane) :
    ‖∫ ξ, a (ξ 0) * ((lowHilbertSymbol β 1 N (ξ 1) - lowHilbertSymbol β s N (ξ 1)) *
        fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))‖ₑ ≤
      2 * ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 (S (x 0))) (x 1) := by
  have hBa0 : 0 ≤ Ba := (norm_nonneg _).trans (hBa 0)
  have hc0 : Continuous (fun ξ : Plane ↦ ξ 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun ξ : Plane ↦ ξ 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hint : ∀ r : ℝ, Integrable (fun ξ : Plane ↦ a (ξ 0) * lowHilbertSymbol β r N (ξ 1) *
      fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) := by
    intro r
    obtain ⟨hq, hqb⟩ := k11e_low_meas_bdd hβ Bβ hBβ r N
    refine k11e_int_aux f (fun ξ ↦ a (ξ 0) * lowHilbertSymbol β r N (ξ 1))
      ((ha.comp hc0.measurable).mul (hq.comp hc1.measurable)) (Ba * Bβ) (fun ξ ↦ ?_) x
    rw [norm_mul]; exact mul_le_mul (hBa _) (hqb _) (norm_nonneg _) hBa0
  have e : (fun ξ : Plane ↦ a (ξ 0) * ((lowHilbertSymbol β 1 N (ξ 1) -
      lowHilbertSymbol β s N (ξ 1)) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))) =
      fun ξ ↦ a (ξ 0) * lowHilbertSymbol β 1 N (ξ 1) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1) -
        a (ξ 0) * lowHilbertSymbol β s N (ξ 1) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1) := by
    funext ξ; ring
  rw [e, integral_sub (hint 1) (hint s)]
  refine (enorm_sub_le).trans ?_
  rw [k11e_low_id hβ Bβ hBβ f a ha Ba hBa G hG S hS 1 N x,
    k11e_low_id hβ Bβ hBβ f a ha Ba hBa G hG S hS s N x, ← ofReal_norm, ← ofReal_norm,
    mul_assoc, two_mul]
  exact add_le_add (hCΦ _ 1 N _ one_pos) (hCΦ _ s N _ hs)

/-- The constant of `uncentered_and_strong_maximal_bounds` for `maximalE`. -/
def k11eCM (p : ℝ) : ℝ := (2 * 18 ^ 1) * (2 * 6 ^ 1) ^ (p - 1) * (p / (p - 1))

lemma k11e_max_Lp (p : ℝ) (hp : 1 < p) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, Hunt.maximalE g x ^ p ≤ ENNReal.ofReal (k11eCM p) * ∫⁻ x, g x ^ p :=
  Maximal.m02_max1_int g hg p hp

lemma k11e_vert_Lp (p : ℝ) (hp : 1 < p) (CH : ℝ) (hCH : CarlesonBound p CH)
    (S : SchwartzMap ℝ ℂ) :
    ∫⁻ x, Hunt.maximalE (carleson1 S) x ^ p ≤
      ENNReal.ofReal (k11eCM p) * (ENNReal.ofReal CH ^ p * ∫⁻ y, ‖S y‖ₑ ^ p) := by
  refine (k11e_max_Lp p hp _ (k11e_carleson1_meas S)).trans ?_
  gcongr
  exact k11e_lp_pow volume p (by linarith) _ S S.continuous.aestronglyMeasurable CH (hCH S)

lemma k11e_slice_m0 (p : ℝ) (hp : 1 < p) (CH : ℝ) (hCH : CarlesonBound p CH)
    (Φ : ℝ → ℂ) (CΨ : ℝ) (hCΨ : ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      ENNReal.ofReal ‖multiplier1 (highHilbertSymbol Φ 32 0) g x‖ ≤
        carleson1 g x + ENNReal.ofReal CΨ * Hunt.maximalE (carleson1 g) x)
    (T : SchwartzMap ℝ ℂ) :
    ∫⁻ u, ‖multiplier1 (highHilbertSymbol Φ 32 0) T u‖ₑ ^ p ≤
      2 ^ (p - 1) * (1 + ENNReal.ofReal CΨ ^ p * ENNReal.ofReal (k11eCM p)) *
        (ENNReal.ofReal CH ^ p * ∫⁻ u, ‖T u‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  set car := carleson1 T with hcar
  have hcm : Measurable car := k11e_carleson1_meas T
  have hMm : Measurable (Hunt.maximalE car) := Maximal.m02_max1_measurable car
  have hIc : ∫⁻ u, car u ^ p ≤ ENNReal.ofReal CH ^ p * ∫⁻ u, ‖T u‖ₑ ^ p :=
    k11e_lp_pow volume p (by linarith) _ T T.continuous.aestronglyMeasurable CH (hCH T)
  have hpt : ∀ u, ‖multiplier1 (highHilbertSymbol Φ 32 0) T u‖ₑ ^ p ≤
      2 ^ (p - 1) * (car u ^ p + ENNReal.ofReal CΨ ^ p * Hunt.maximalE car u ^ p) := by
    intro u
    have h1 : ‖multiplier1 (highHilbertSymbol Φ 32 0) T u‖ₑ ≤
        car u + ENNReal.ofReal CΨ * Hunt.maximalE car u := by
      rw [← ofReal_norm]; exact hCΨ T u
    refine (ENNReal.rpow_le_rpow h1 hp0).trans ?_
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
  refine (lintegral_mono hpt).trans ?_
  have hmeas : Measurable (fun u ↦ car u ^ p + ENNReal.ofReal CΨ ^ p * Hunt.maximalE car u ^ p) :=
    (hcm.pow_const p).add ((hMm.pow_const p).const_mul _)
  rw [lintegral_const_mul _ hmeas,
    lintegral_add_left (hcm.pow_const p), lintegral_const_mul _ (hMm.pow_const p)]
  have hM := k11e_max_Lp p hp car hcm
  calc 2 ^ (p - 1) * ((∫⁻ u, car u ^ p) + ENNReal.ofReal CΨ ^ p * ∫⁻ u, Hunt.maximalE car u ^ p)
      ≤ 2 ^ (p - 1) * ((∫⁻ u, car u ^ p) + ENNReal.ofReal CΨ ^ p *
          (ENNReal.ofReal (k11eCM p) * ∫⁻ u, car u ^ p)) := by gcongr
    _ = 2 ^ (p - 1) * (1 + ENNReal.ofReal CΨ ^ p * ENNReal.ofReal (k11eCM p)) *
          ∫⁻ u, car u ^ p := by ring
    _ ≤ _ := by gcongr

lemma k11e_slice_c (p : ℝ) (hp : 1 < p) (CH : ℝ) (hCH : CarlesonBound p CH)
    (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c) (D : ℝ≥0∞)
    (hD : ∫⁻ τ, ‖deriv c τ‖ₑ ≤ D) (T : SchwartzMap ℝ ℂ) :
    ∫⁻ u, ‖multiplier1 c T u‖ₑ ^ p ≤ D ^ p * (ENNReal.ofReal CH ^ p * ∫⁻ u, ‖T u‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hcm : Measurable (carleson1 T) := k11e_carleson1_meas T
  have hpt : ∀ u, ‖multiplier1 c T u‖ₑ ^ p ≤ D ^ p * carleson1 T u ^ p := by
    intro u
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    refine ENNReal.rpow_le_rpow ?_ hp0
    rw [← ofReal_norm]
    exact (k11e_smooth_dom c hc hcs T u).trans (by gcongr)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (hcm.pow_const p)]
  gcongr
  exact k11e_lp_pow volume p (by linarith) _ T T.continuous.aestronglyMeasurable CH (hCH T)

/-- The weights `(1+|n|)^{-2}`. -/
def k11eV (n : ℤ) : ℝ := (1 + |(n:ℝ)|) ^ (-(2:ℤ))

lemma k11e_V_pos (n : ℤ) : 0 < k11eV n := by unfold k11eV; positivity

/-- The pointwise decoupled bound for the bounded term at a fixed parameter `t`. -/
lemma k11e_pointwise {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (CΦ : ℝ) (hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x)
    (f : SchwartzMap Plane ℂ) (η : ℤ → ℝ → ℂ) (hηc : ∀ n, Continuous (η n))
    (C0 : ℝ) (hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n)
    (t : ℝ) (ph : ℤ → ℂ) (hph : ∀ n, ‖ph n‖ = 1)
    (hηs : ∀ ξ : ℝ, HasSum (fun n : ℤ ↦ ph n * η n (32 * ξ))
      (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ξ - highHilbertSymbol (fun v ↦ β (v / 32)) 32 t ξ))
    (B0 : ℝ) (hm0m : Measurable (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0))
    (hm0b : ∀ ξ, ‖highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ξ‖ ≤ B0)
    (hmtm : Measurable (highHilbertSymbol (fun v ↦ β (v / 32)) 32 t))
    (hmtb : ∀ ξ, ‖highHilbertSymbol (fun v ↦ β (v / 32)) 32 t ξ‖ ≤ B0)
    (G0 : SchwartzMap Plane ℂ)
    (hG0 : ∀ x : Plane, G0 x = ∫ ξ, highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 (ξ 0) *
      fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (S0 : ℝ → SchwartzMap ℝ ℂ) (hS0 : ∀ x0 y, S0 x0 y = G0 (point x0 y))
    (hcm : ∀ n, Measurable (fun ξ ↦ ((k11eV n : ℂ))⁻¹ * η n (32 * ξ)))
    (Gc : ℤ → SchwartzMap Plane ℂ)
    (hGc : ∀ n (x : Plane), Gc n x = ∫ ξ, ((k11eV n : ℂ))⁻¹ * η n (32 * ξ 0) *
      fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (Sc : ℤ → ℝ → SchwartzMap ℝ ℂ) (hSc : ∀ n x0 y, Sc n x0 y = Gc n (point x0 y))
    (K : ℤ) (x : Plane) :
    ENNReal.ofReal ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) * (1 - β (ξ 0 - t)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t ^ 2)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖ ≤
      ENNReal.ofReal (Real.pi ^ 2) * (2 * ENNReal.ofReal CΦ *
          Hunt.maximalE (carleson1 (S0 (x 0))) (x 1) +
        ∑' n, ENNReal.ofReal (k11eV n) * (2 * ENNReal.ofReal CΦ *
          Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1))) := by
  set Φ : ℝ → ℂ := fun v ↦ β (v / 32) with hΦ
  set s : ℝ := pow2 K.toNat with hs
  have hs0 : 0 < s := pow2_pos _
  set N : ℝ := t ^ 2 with hN
  set A : Plane → ℂ := fun ξ ↦ (lowHilbertSymbol β 1 N (ξ 1) - lowHilbertSymbol β s N (ξ 1)) *
    fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) with hA
  have hc0 : Continuous (fun ξ : Plane ↦ ξ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun ξ : Plane ↦ ξ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  obtain ⟨hl1m, hl1b⟩ := k11e_low_meas_bdd hβ Bβ hBβ 1 N
  obtain ⟨hlsm, hlsb⟩ := k11e_low_meas_bdd hβ Bβ hBβ s N
  have hAm : Measurable A := by
    refine ((((hl1m.comp hc1.measurable).sub (hlsm.comp hc1.measurable)).mul
      (k11_fourier2_cont f).measurable).mul ?_)
    exact (continuous_character.comp (by fun_prop)).measurable
  have hAb : ∀ ξ, ‖A ξ‖ ≤ 2 * Bβ * ‖fourier2 f ξ‖ := by
    intro ξ
    simp only [hA, norm_mul, norm_character, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    linarith [hl1b (ξ 1), hlsb (ξ 1)]
  have hAi : Integrable A :=
    ((k11_fourier2_int f).norm.const_mul (2 * Bβ)).mono' hAm.aestronglyMeasurable
      (ae_of_all _ hAb)
  have hmulint : ∀ h : ℝ → ℂ, Measurable h → ∀ B : ℝ, (∀ ξ, ‖h ξ‖ ≤ B) →
      Integrable (fun ξ : Plane ↦ h (ξ 0) * A ξ) := by
    intro h hm B hb
    refine (hAi.norm.const_mul B).mono' ((hm.comp hc0.measurable).mul hAm).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  -- the integrand
  have hint : ∀ ξ : Plane, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) *
      (1 - β (ξ 0 - t)) * (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t ^ 2)) * fourier2 f ξ *
      character (x 0 * ξ 0 + x 1 * ξ 1) =
      -(Real.pi : ℂ) ^ 2 * (highHilbertSymbol Φ 32 0 (ξ 0) * A ξ -
        (highHilbertSymbol Φ 32 0 (ξ 0) - highHilbertSymbol Φ 32 t (ξ 0)) * A ξ) := by
    intro ξ
    rw [k11e_horiz_symbol β t (ξ 0), k11e_tele β K N (ξ 1)]
    simp only [hA]; ring
  -- dominated convergence for the mode expansion
  set F : ℤ → Plane → ℂ := fun n ξ ↦ ph n * η n (32 * ξ 0) * A ξ with hF
  have hsum : HasSum (fun n ↦ ∫ ξ, F n ξ)
      (∫ ξ, (highHilbertSymbol Φ 32 0 (ξ 0) - highHilbertSymbol Φ 32 t (ξ 0)) * A ξ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n ξ ↦ C0 * k11eV n * ‖A ξ‖) (fun n ↦ ?_) (fun n ↦ ae_of_all _ fun ξ ↦ ?_)
      (ae_of_all _ fun ξ ↦ ?_) ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact (aestronglyMeasurable_const.mul
        ((hηc n).comp (continuous_const.mul hc0)).aestronglyMeasurable).mul hAm.aestronglyMeasurable
    · simp only [hF, norm_mul, hph, one_mul]
      exact mul_le_mul_of_nonneg_right (hC0 n _) (norm_nonneg _)
    · exact (k11_summable.mul_left C0).mul_right _
    · have : (fun ξ ↦ ∑' n, C0 * k11eV n * ‖A ξ‖) = fun ξ ↦ (∑' n, C0 * k11eV n) * ‖A ξ‖ :=
        funext fun ξ ↦ tsum_mul_right
      rw [this]; exact hAi.norm.const_mul _
    · simpa [hF, mul_assoc] using (hηs (ξ 0)).mul_right (A ξ)
  have hFn : ∀ n, ∫ ξ, F n ξ = ph n * ((k11eV n : ℂ) *
      ∫ ξ, ((k11eV n : ℂ))⁻¹ * η n (32 * ξ 0) * A ξ) := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hv : (k11eV n : ℂ) ≠ 0 := by exact_mod_cast (k11e_V_pos n).ne'
    simp only [hF]
    field_simp
  -- assemble
  have hm0i := hmulint _ hm0m B0 hm0b
  have hdi : Integrable (fun ξ : Plane ↦
      (highHilbertSymbol Φ 32 0 (ξ 0) - highHilbertSymbol Φ 32 t (ξ 0)) * A ξ) :=
    hmulint _ (hm0m.sub hmtm) (B0 + B0) fun ξ ↦ (norm_sub_le _ _).trans (add_le_add (hm0b _) (hmtb _))
  rw [integral_congr_ae (ae_of_all _ hint), integral_const_mul, integral_sub hm0i hdi,
    ← hsum.tsum_eq, ofReal_norm, enorm_mul]
  have hpi : ‖-(Real.pi : ℂ) ^ 2‖ₑ = ENNReal.ofReal (Real.pi ^ 2) := by
    rw [← ofReal_norm, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hpi]
  gcongr
  refine (enorm_sub_le).trans (add_le_add ?_ ((enorm_tsum_le_tsum_enorm).trans ?_))
  · exact k11e_sym_bound hβ Bβ hBβ CΦ hCΦ f _ hm0m B0 hm0b G0 hG0 S0 hS0 s N hs0 x
  · refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [hFn n, enorm_mul, enorm_mul, ← ofReal_norm (ph n), hph n, ENNReal.ofReal_one, one_mul,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n)]
    gcongr
    have hcb : ∀ ξ, ‖((k11eV n : ℂ))⁻¹ * η n (32 * ξ)‖ ≤ C0 := by
      intro ξ
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n),
        inv_mul_le_iff₀ (k11e_V_pos n)]
      have := hC0 n (32 * ξ)
      linarith [mul_comm C0 (k11eV n)]
    have := k11e_sym_bound hβ Bβ hBβ CΦ hCΦ f _ (hcm n) C0 hcb (Gc n) (hGc n) (Sc n) (hSc n)
      s N hs0 x
    simpa only [hA, mul_assoc] using this

lemma k11e_plane_mult (p : ℝ) (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a)
    (Ba : ℝ) (hBa : ∀ ξ, ‖a ξ‖ ≤ Ba) (G : SchwartzMap Plane ℂ)
    (hG : ∀ x : Plane, G x = ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (Ka : ℝ≥0∞) (hKa : ∀ T : SchwartzMap ℝ ℂ,
      ∫⁻ u, ‖multiplier1 a T u‖ₑ ^ p ≤ Ka * ∫⁻ u, ‖T u‖ₑ ^ p) :
    ∫⁻ u, ∫⁻ y, ‖G (point u y)‖ₑ ^ p ≤ Ka * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hGm : Measurable (fun z ↦ ‖G z‖ₑ ^ p) := G.continuous.measurable.enorm.pow_const p
  have hfm : Measurable (fun z ↦ ‖f z‖ₑ ^ p) := f.continuous.measurable.enorm.pow_const p
  have hfm2 : Measurable (fun y ↦ ∫⁻ u, ‖f (point u y)‖ₑ ^ p) := by
    have : Measurable (fun q : ℝ × ℝ ↦ ‖f (point q.1 q.2)‖ₑ ^ p) :=
      (f.continuous.comp k11_point_cont).measurable.enorm.pow_const p
    exact this.lintegral_prod_left'
  rw [← Maximal.m02_plane_int _ hGm, Maximal.m02_plane_int' _ hGm, Maximal.m02_plane_int' _ hfm,
    ← lintegral_const_mul _ hfm2]
  refine lintegral_mono fun y ↦ ?_
  obtain ⟨T, hT⟩ := k11e_slice0 f y
  have hTf : (fun u ↦ f (point u y)) = ⇑T := funext fun u ↦ (hT u).symm
  have e : ∀ u, G (point u y) = multiplier1 a T u := by
    intro u
    rw [hG, k11e_horiz f a ha Ba hBa (point u y), Maximal.m02_point0, Maximal.m02_point1, hTf]
  simp only [e]
  refine (hKa T).trans (le_of_eq ?_)
  simp only [hT]

/-- Part (e) of `first_cone_constructed_packet_representation`: the telescoped bounded term
    is bounded on `L^p`, uniformly in the finite parameter set and the upper scale `K`. This
    is a two-dimensional maximal estimate, obtained by composing one-dimensional
    Carleson-type and maximal bounds in the two coordinates. -/
theorem k11_bounded_term (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∀ p : ℝ, 1 < p → ∃ C > 0, ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℝ) (K : ℤ),
      (∀ t ∈ T, t ∈ Ico (1 : ℝ) 2) →
      nonnegativeLpNorm volume p (fun x : Plane ↦ ⨆ t ∈ T, ENNReal.ofReal
        ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) * (1 - β (ξ 0 - t)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t ^ 2)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  intro p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨hH1, hH2⟩ := Hunt.carleson_hilbert_and_smooth_truncation
  obtain ⟨CH, -, hCH⟩ := hH1 p hp
  obtain ⟨Bβ, hBβ0, hBβ⟩ := k11e_beta_bdd hβ
  obtain ⟨CΦ, -, hCΦ'⟩ := hH2 β hβ.1 (k11e_beta_hcs hβ)
  have hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x := fun g s N x hs ↦
    (hCΦ' g s N x hs).1
  obtain ⟨hΦsc, hΦ1⟩ := k11e_Phi hβ
  obtain ⟨CΨ, -, hCΨ'⟩ := hH2 (fun v ↦ β (v / 32)) hΦsc.1 hΦsc.2.1
  have hCΨ : ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      ENNReal.ofReal ‖multiplier1 (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0) g x‖ ≤
        carleson1 g x + ENNReal.ofReal CΨ * Hunt.maximalE (carleson1 g) x := fun g x ↦
    (hCΨ' g 32 0 x (by norm_num)).2
  obtain ⟨η, hηsc0, hηdec, -, hηsum, -⟩ :=
    bounded_shift_smooth_decoupling (fun v ↦ β (v / 32)) hΦsc hΦ1 64 (by norm_num)
  have hηsc : ∀ n, smoothCompact (η n) (Icc (-73) 73) := fun n ↦ by
    have := hηsc0 n; norm_num at this; exact this
  obtain ⟨C0, -, hC0'⟩ := hηdec 0 2
  obtain ⟨C1, -, hC1'⟩ := hηdec 1 2
  have hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n := fun n u ↦ by
    have := hC0' n u; simpa [k11eV] using this
  have hC1 : ∀ n u, ‖deriv (η n) u‖ ≤ C1 * k11eV n := fun n u ↦ by
    have := hC1' n u; simpa [k11eV, iteratedDeriv_one] using this
  have hΦc : Continuous (fun v ↦ β (v / 32)) := (hΦsc.1 0).continuous
  have hBΦ : ∀ u, ‖(fun v ↦ β (v / 32)) u‖ ≤ Bβ := fun u ↦ hBβ _
  obtain ⟨hm0m, hm0b⟩ := k07_hs _ hΦc Bβ hBΦ 32 0
  -- the coefficient symbols
  set cf : ℤ → ℝ → ℂ := fun n ξ ↦ ((k11eV n : ℂ))⁻¹ * η n (32 * ξ) with hcf
  have hcfp := fun n ↦ k11e_coef_props (η n) (hηsc n) ((k11eV n : ℂ))⁻¹
  set D : ℝ≥0∞ := ENNReal.ofReal (32 * C1) * ENNReal.ofReal 6 with hD
  have hcfD : ∀ n, ∫⁻ τ, ‖deriv (cf n) τ‖ₑ ≤ D := by
    intro n
    refine k11e_coef_deriv_int (η n) (hηsc n) _ C1 fun u ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n),
      inv_mul_le_iff₀ (k11e_V_pos n)]
    have := hC1 n u
    linarith [mul_comm C1 (k11eV n)]
  have hcfb : ∀ n ξ, ‖cf n ξ‖ ≤ C0 := by
    intro n ξ
    simp only [hcf]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n),
      inv_mul_le_iff₀ (k11e_V_pos n)]
    have := hC0 n (32 * ξ)
    linarith [mul_comm C0 (k11eV n)]
  -- constants
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ 2) * (2 * ENNReal.ofReal CΦ) with hc
  set W : ℝ≥0∞ := ∑' n, ENNReal.ofReal (k11eV n) with hW
  have hWfin : W ≠ ⊤ := by
    rw [hW, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (k11e_V_pos n).le) k11_summable]
    exact ENNReal.ofReal_ne_top
  set Q : ℝ≥0∞ := ENNReal.ofReal (k11eCM p) * ENNReal.ofReal CH ^ p with hQ
  set K0 : ℝ≥0∞ := 2 ^ (p - 1) * (1 + ENNReal.ofReal CΨ ^ p * ENNReal.ofReal (k11eCM p)) *
    ENNReal.ofReal CH ^ p with hK0
  set Kc : ℝ≥0∞ := D ^ p * ENNReal.ofReal CH ^ p with hKc
  set Ktot : ℝ≥0∞ := c ^ p * 2 ^ (p - 1) * Q * (K0 + W ^ (p - 1) * (W * Kc)) with hKtot
  have hKfin : Ktot ≠ ⊤ := by
    have h1 : ∀ z : ℝ≥0∞, z ≠ ⊤ → z ^ p ≠ ⊤ := fun z hz ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le hz
    have h2 : ∀ z : ℝ≥0∞, z ≠ ⊤ → z ^ (p - 1) ≠ ⊤ := fun z hz ↦
      ENNReal.rpow_ne_top_of_nonneg (by linarith) hz
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) ?_
    · exact h1 _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    · exact h2 _ (by simp)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h1 _ ENNReal.ofReal_ne_top)
    · refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top (h2 _ hWfin) (ENNReal.mul_ne_top hWfin ?_)⟩
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (h2 _ (by simp))
          (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (h1 _ ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top⟩)) (h1 _ ENNReal.ofReal_ne_top)
      · exact ENNReal.mul_ne_top (h1 _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top)) (h1 _ ENNReal.ofReal_ne_top)
  refine ⟨Ktot.toReal ^ (1 / p) + 1, by positivity, fun f T K hT ↦ ?_⟩
  -- Schwartz data
  obtain ⟨G0, hG0⟩ := k11e_mult2 f _ (k11e_m0_tg hβ)
  choose S0 hS0 using fun x0 ↦ k11e_slice1 G0 x0
  choose Gc hGc using fun n ↦ k11e_mult2 f (cf n) (hcfp n).1
  choose Sc hSc using fun n x0 ↦ k11e_slice1 (Gc n) x0
  set M0 : Plane → ℝ≥0∞ := fun x ↦ Hunt.maximalE (carleson1 (S0 (x 0))) (x 1) with hM0
  set Mn : ℤ → Plane → ℝ≥0∞ := fun n x ↦ Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1) with hMn
  -- pointwise bound
  have hpt : ∀ x : Plane, (⨆ t ∈ T, ENNReal.ofReal
      ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) * (1 - β (ξ 0 - t)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t ^ 2)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖) ≤
      c * (M0 x + ∑' n, ENNReal.ofReal (k11eV n) * Mn n x) := by
    intro x
    refine iSup₂_le fun t ht ↦ ?_
    obtain ⟨ht1, ht2⟩ := hT t ht
    obtain ⟨hmtm, hmtb⟩ := k07_hs _ hΦc Bβ hBΦ 32 t
    have hηs : ∀ ξ : ℝ, HasSum (fun n : ℤ ↦
        character ((n : ℝ) * 32 * t / (2 * (64 + 2))) * η n (32 * ξ))
        (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ξ -
          highHilbertSymbol (fun v ↦ β (v / 32)) 32 t ξ) := by
      intro ξ
      have h := hηsum 32 t 0 ξ (by norm_num)
        (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
      simp only [sub_zero] at h
      exact h
    refine (k11e_pointwise hβ Bβ hBβ CΦ hCΦ f η (fun n ↦ ((hηsc n).1 0).continuous) C0 hC0 t
      (fun n ↦ character ((n : ℝ) * 32 * t / (2 * (64 + 2)))) (fun n ↦ norm_character _) hηs
      (1 + Bβ) hm0m hm0b hmtm hmtb G0 hG0 S0 hS0 (fun n ↦ (hcfp n).2.1) Gc hGc Sc hSc K x).trans
      (le_of_eq ?_)
    have e : ∀ n : ℤ, ENNReal.ofReal (k11eV n) * (2 * ENNReal.ofReal CΦ *
        Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1)) = 2 * ENNReal.ofReal CΦ *
        (ENNReal.ofReal (k11eV n) * Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1)) := fun n ↦ by ring
    simp_rw [e]
    rw [ENNReal.tsum_mul_left]
    simp only [hM0, hMn, hc]
    ring
  -- integrated bounds
  set I : ℝ≥0∞ := ∫⁻ z, ‖f z‖ₑ ^ p with hI
  set w : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (k11eV n) with hw
  set Z0 : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ y, ‖G0 (point u y)‖ₑ ^ p with hZ0
  set Zn : ℤ → ℝ → ℝ≥0∞ := fun n u ↦ ∫⁻ y, ‖Gc n (point u y)‖ₑ ^ p with hZn
  have hZ0m : Measurable Z0 :=
    ((G0.continuous.comp k11_point_cont).measurable.enorm.pow_const p).lintegral_prod_right'
  have hZnm : ∀ n, Measurable (Zn n) := fun n ↦
    (((Gc n).continuous.comp k11_point_cont).measurable.enorm.pow_const p).lintegral_prod_right'
  have h0 : ∫⁻ u, Z0 u ≤ K0 * I :=
    k11e_plane_mult p f _ hm0m (1 + Bβ) hm0b G0 hG0 K0 fun T' ↦
      (k11e_slice_m0 p hp CH hCH _ CΨ hCΨ T').trans (le_of_eq (by rw [hK0]; ring))
  have hn : ∀ n, ∫⁻ u, Zn n u ≤ Kc * I := fun n ↦
    k11e_plane_mult p f (cf n) (hcfp n).2.1 C0 (hcfb n) (Gc n) (hGc n) Kc fun T' ↦
      (k11e_slice_c p hp CH hCH (cf n) (hcfp n).2.2.1 (hcfp n).2.2.2.1 D (hcfD n) T').trans
        (le_of_eq (by rw [hKc]; ring))
  have hinner : ∀ u : ℝ, ∫⁻ v, (c * (M0 (point u v) + ∑' n, w n * Mn n (point u v))) ^ p ≤
      c ^ p * 2 ^ (p - 1) * Q * (Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) := by
    intro u
    have ha : ∀ v, M0 (point u v) = Hunt.maximalE (carleson1 (S0 u)) v := fun v ↦ by
      simp only [hM0, Maximal.m02_point0, Maximal.m02_point1]
    have hb : ∀ n v, Mn n (point u v) = Hunt.maximalE (carleson1 (Sc n u)) v := fun n v ↦ by
      simp only [hMn, Maximal.m02_point0, Maximal.m02_point1]
    simp only [ha, hb]
    have ham : Measurable (fun v ↦ Hunt.maximalE (carleson1 (S0 u)) v ^ p) :=
      (Maximal.m02_max1_measurable _).pow_const p
    have hbm : ∀ n, Measurable (fun v ↦ Hunt.maximalE (carleson1 (Sc n u)) v ^ p) := fun n ↦
      (Maximal.m02_max1_measurable _).pow_const p
    have hpt2 : ∀ v, (c * (Hunt.maximalE (carleson1 (S0 u)) v +
        ∑' n, w n * Hunt.maximalE (carleson1 (Sc n u)) v)) ^ p ≤
        c ^ p * 2 ^ (p - 1) * (Hunt.maximalE (carleson1 (S0 u)) v ^ p +
          W ^ (p - 1) * ∑' n, w n * Hunt.maximalE (carleson1 (Sc n u)) v ^ p) := by
      intro v
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
      gcongr
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le).trans ?_
      gcongr
      exact k11e_holder_tsum w _ p hp.le
    refine (lintegral_mono hpt2).trans ?_
    have hsm : Measurable (fun v ↦ Hunt.maximalE (carleson1 (S0 u)) v ^ p +
        W ^ (p - 1) * ∑' n, w n * Hunt.maximalE (carleson1 (Sc n u)) v ^ p) :=
      ham.add ((Measurable.tsum fun n ↦ (hbm n).const_mul _).const_mul _)
    rw [lintegral_const_mul _ hsm, lintegral_add_left ham, lintegral_const_mul _
      (Measurable.tsum fun n ↦ (hbm n).const_mul _),
      lintegral_tsum fun n ↦ ((hbm n).const_mul _).aemeasurable]
    simp only [lintegral_const_mul _ (hbm _)]
    have hv0 := k11e_vert_Lp p hp CH hCH (S0 u)
    have hvn := fun n ↦ k11e_vert_Lp p hp CH hCH (Sc n u)
    simp only [hS0, hSc] at hv0 hvn
    calc c ^ p * 2 ^ (p - 1) * ((∫⁻ v, Hunt.maximalE (carleson1 (S0 u)) v ^ p) +
          W ^ (p - 1) * ∑' n, w n * ∫⁻ v, Hunt.maximalE (carleson1 (Sc n u)) v ^ p)
        ≤ c ^ p * 2 ^ (p - 1) * (Q * Z0 u + W ^ (p - 1) * ∑' n, w n * (Q * Zn n u)) := by
          gcongr with n
          · exact hv0.trans (le_of_eq (by rw [hQ]; ring))
          · exact (hvn n).trans (le_of_eq (by rw [hQ]; ring))
      _ = c ^ p * 2 ^ (p - 1) * Q * (Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) := by
          have e : ∀ n, w n * (Q * Zn n u) = Q * (w n * Zn n u) := fun n ↦ by ring
          simp_rw [e]
          rw [ENNReal.tsum_mul_left]
          ring
  have hmain : ∫⁻ x : Plane, (⨆ t ∈ T, ENNReal.ofReal
      ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) * (1 - β (ξ 0 - t)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t ^ 2)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖) ^ p ≤ Ktot * I := by
    calc _ ≤ ∫⁻ x, (c * (M0 x + ∑' n, w n * Mn n x)) ^ p :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp0.le
      _ ≤ ∫⁻ u, ∫⁻ v, (c * (M0 (point u v) + ∑' n, w n * Mn n (point u v))) ^ p :=
          k11e_plane_le _
      _ ≤ ∫⁻ u, c ^ p * 2 ^ (p - 1) * Q * (Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) :=
          lintegral_mono hinner
      _ = c ^ p * 2 ^ (p - 1) * Q * ((∫⁻ u, Z0 u) + W ^ (p - 1) * ∑' n, w n * ∫⁻ u, Zn n u) := by
          have hsm : Measurable (fun u ↦ Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) :=
            hZ0m.add ((Measurable.tsum fun n ↦ (hZnm n).const_mul _).const_mul _)
          rw [lintegral_const_mul _ hsm, lintegral_add_left hZ0m,
            lintegral_const_mul _ (Measurable.tsum fun n ↦ (hZnm n).const_mul _),
            lintegral_tsum fun n ↦ ((hZnm n).const_mul _).aemeasurable]
          simp only [lintegral_const_mul _ (hZnm _)]
      _ ≤ c ^ p * 2 ^ (p - 1) * Q * (K0 * I + W ^ (p - 1) * ∑' n, w n * (Kc * I)) := by
          gcongr with n
          exact hn n
      _ = Ktot * I := by
          rw [ENNReal.tsum_mul_right, hKtot]
          ring
  have hfin := k11e_lp_of_pow volume p hp0 _ f f.continuous.aestronglyMeasurable Ktot.toReal
    ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hKfin]; exact hmain)
  refine hfin.trans ?_
  gcongr
  linarith

/-- At unit band, `t ∈ [1,2)`, vertical annular index `k ≥ 1`, `m = k+12`,
    `h = 2^m`, `Φ̂(v) = β(v/32)`:
    (a) the horizontal sum `1 ≤ j ≤ k+7` telescopes to `-π m^t_{<h} + πi sgn(1-β)`;
    (b) the vertical factor `q_k(ξ₂ - t²)` is the finite sum over grids `a` and lower
        cells `n` of the selector-phase mode expansions (`smooth_three_grid_frequency_partition`,
        `finite_rational_separation_classes`, `selector_cell_fourier_modes`), with phase
        `e^{π i ν h (t² - c(ω))}`, `ω` the standard upper cell of `t²`;
    (c) the corresponding operator, with `t` held fixed, is the sum over modes of the
        packet expansions of `constructed_frequency_local_packet_frame` whose coefficients pair `H^t_{<h} f` with the analysis
        packets;
    (d) only classes with `512 < |c| < 2048` contribute;
    (e) the telescoped bounded term is bounded on `L^p` uniformly in the finite
        parameter set and the upper scale `K`. -/
theorem first_cone_constructed_packet_representation (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ) (hχ : IsK03Partition χ₀)
    (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1)) (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1)
    (b₀ : ℝ → ℂ) (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) :
    let Φ : ℝ → ℂ := fun v ↦ β (v / 32)
    (∀ (k : ℤ) (t ξ₀ : ℝ), 1 ≤ k →
      ∑ j ∈ Finset.Icc (1 : ℤ) (k + 7), qk β j (ξ₀ - t) =
        -(Real.pi : ℂ) * highHilbertSymbol Φ (pow2 (k + 12)) t ξ₀ +
          (Real.pi : ℂ) * Complex.I * (realSign (ξ₀ - t) : ℂ) * (1 - β (ξ₀ - t))) ∧
    (∀ (k : ℤ) (t ξ₁ : ℝ), 1 ≤ k → t ∈ Ico (1 : ℝ) 2 →
      let m := k + 12
      let b : ℤ := ⌊pow2 m * t ^ 2⌋
      HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ Finset.Icc (b - 2100) (b + 2100),
          character ((ν : ℝ) * pow2 m * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) *
            selectorMode β (χ₀ a (decide (Even m))) ρ ((b : ℝ) - n - gridShift a m) ν
              (pow2 m * (ξ₁ - (Cell.mk (-m) n a).center)))
        (qk β k (ξ₁ - t ^ 2))) ∧
    (∀ (k : ℤ) (t : ℝ) (f : SchwartzMap Plane ℂ) (x : Plane), 1 ≤ k → t ∈ Ico (1 : ℝ) 2 →
      let m := k + 12
      let b : ℤ := ⌊pow2 m * t ^ 2⌋
      ∃ S : ℤ → Fin 3 → ℤ → ℂ,
        (∀ (ν : ℤ) (a : Fin 3) (n : ℤ),
          HasSum (fun j : ℤ ↦
              coeff (lowPassInput Φ (pow2 m) t f (x 0))
                (halfFrameAnalysis (pow2 m) (Cell.mk (-m) n a).center b₀ j) *
              halfFrameSynthesis (pow2 m) (Cell.mk (-m) n a).center b₀
                (selectorMode β (χ₀ a (decide (Even m))) ρ ((b : ℝ) - n - gridShift a m) ν) j (x 1))
            (S ν a n)) ∧
        HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ Finset.Icc (b - 2100) (b + 2100),
            character ((ν : ℝ) * pow2 m * (t ^ 2 - (Cell.mk (-m) b 0).center) / 2) * S ν a n)
          (∫ ξ, highHilbertSymbol Φ (pow2 m) t (ξ 0) * qk β k (ξ 1 - t ^ 2) * fourier2 f ξ *
            character (x 0 * ξ 0 + x 1 * ξ 1))) ∧
    (∀ (a : Fin 3) (e : Bool) (c : ℝ) (ν : ℤ) (v : ℝ),
      selectorMode β (χ₀ a e) ρ c ν v ≠ 0 → 512 < |c| ∧ |c| < 2048) ∧
    (∀ p : ℝ, 1 < p → ∃ C > 0, ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℝ) (K : ℤ),
      (∀ t ∈ T, t ∈ Ico (1 : ℝ) 2) →
      nonnegativeLpNorm volume p (fun x : Plane ↦ ⨆ t ∈ T, ENNReal.ofReal
        ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) * (1 - β (ξ 0 - t)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t ^ 2)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) := by
  intro Φ
  obtain ⟨-, hK01⟩ := annular_cutoff_with_grid_margin
  obtain ⟨-, -, -, -, hqk, -, -⟩ := hK01 β hβ
  refine ⟨fun k t ξ₀ hk ↦ k11_tele β k t ξ₀ hk, fun k t ξ₁ _ _ ↦ ?_,
    fun k t f x _ _ ↦ k11_packet β hβ χ₀ hχ ρ hρ hρ1 b₀ hb hreal hb1 k t f x,
    fun a e c ν v h ↦ k11_support β hβ χ₀ hχ ρ a e c ν v h, k11_bounded_term β hβ⟩
  intro m b
  rw [hqk k]
  exact k11_vertical β hβ χ₀ hχ ρ hρ hρ1 m t ξ₁

/-! ### The complete discretization: from continuous parameters to tile models -/

/-- The finite maximum of the four band-corner terms over `T`. -/
def k12_cornerMax (β : ℝ → ℂ) (T : Finset ℚ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ⨆ t ∈ T, ENNReal.ofReal ‖cornerPartial β (t : ℝ) f x‖

/-- The finite maximum over `T` of the error terms of `smooth_and_band_replacement_terms`. -/
def k12_errMax (β : ℝ → ℂ) (T : Finset ℚ) (f : Plane → ℂ) (x : Plane) : ℝ≥0∞ :=
  ⨆ t ∈ T, ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖

lemma k12_realSign_mono : Monotone realSign := by
  intro x y hxy
  unfold realSign
  split_ifs <;> linarith

lemma k12_realSign_abs (x : ℝ) : |realSign x| ≤ 1 := by
  unfold realSign; split_ifs <;> norm_num

lemma k12_beta_bound (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    Continuous β ∧ ∃ M, ∀ u, ‖β u‖ ≤ M := by
  have hc : Continuous β := (hβ.1 0).continuous
  have hcs : HasCompactSupport β :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport β)
      (hβ.2.2.2.2.trans Ioo_subset_Icc_self)
  exact ⟨hc, hc.bounded_above_of_compact_support hcs⟩

lemma k12_bandEdge_meas (β : ℝ → ℂ) (hc : Continuous β) (s τ : ℝ) :
    Measurable (bandEdge β s τ) := by
  unfold bandEdge
  have h1 : Measurable fun ξ : ℝ ↦ (realSign (ξ - τ) : ℂ) :=
    Complex.measurable_ofReal.comp (k12_realSign_mono.measurable.comp (measurable_id.sub_const τ))
  have h2 : Measurable fun ξ : ℝ ↦ β ((ξ - τ) / s) := (hc.comp (by fun_prop)).measurable
  exact (measurable_const.mul h1).mul h2

lemma k12_bandEdge_norm (β : ℝ → ℂ) (M : ℝ) (hM : ∀ u, ‖β u‖ ≤ M) (s τ ξ : ℝ) :
    ‖bandEdge β s τ ξ‖ ≤ Real.pi * M := by
  unfold bandEdge
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h1 := k12_realSign_abs (ξ - τ)
  calc Real.pi * 1 * |realSign (ξ - τ)| * ‖β ((ξ - τ) / s)‖ ≤ Real.pi * 1 * 1 * M := by
        gcongr; exact hM _
    _ = Real.pi * M := by ring

lemma k12_cornerSymbol_meas_bound (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (t : ℝ) :
    Measurable (cornerSymbol β t) ∧ ∃ M, ∀ ξ, ‖cornerSymbol β t ξ‖ ≤ M := by
  obtain ⟨hc, Mb, hMb⟩ := k12_beta_bound β hβ
  refine ⟨?_, ∑ ε₀ ∈ ({1, -1} : Finset ℝ), ∑ ε₁ ∈ ({1, -1} : Finset ℝ),
      ‖((ε₀ * ε₁ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) ^ 2‖ * (Real.pi * Mb) *
        (Real.pi * Mb), fun ξ ↦ ?_⟩
  · unfold cornerSymbol
    refine Finset.measurable_sum _ fun ε₀ _ ↦ Finset.measurable_sum _ fun ε₁ _ ↦ ?_
    have h0 : Measurable fun ξ : Plane ↦ ξ 0 := (by fun_prop : Continuous fun ξ : Plane ↦ ξ 0).measurable
    have h1 : Measurable fun ξ : Plane ↦ ξ 1 := (by fun_prop : Continuous fun ξ : Plane ↦ ξ 1).measurable
    exact (measurable_const.mul ((k12_bandEdge_meas β hc _ _).comp h0)).mul
      ((k12_bandEdge_meas β hc _ _).comp h1)
  · unfold cornerSymbol
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε₀ _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε₁ _ ↦ ?_))
    rw [norm_mul, norm_mul]
    have hpm : 0 ≤ Real.pi * Mb := (norm_nonneg _).trans (k12_bandEdge_norm β Mb hMb 1 0 0)
    gcongr
    · exact k12_bandEdge_norm β Mb hMb _ _ _
    · exact k12_bandEdge_norm β Mb hMb _ _ _

/-- A Fourier integral with a bounded measurable multiplier of a Schwartz function is
    continuous in the output point. -/
lemma k12_multiplier_continuous (m : Plane → ℂ) (hm : Measurable m) (M : ℝ)
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (f : SchwartzMap Plane ℂ) :
    Continuous (fun x : Plane ↦
      ∫ ξ, m ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  rw [d06_fourier2_eq]
  apply continuous_of_dominated (bound := fun ξ ↦ M * ‖(𝓕 f : SchwartzMap Plane ℂ) ξ‖)
  · intro x
    have hc : Continuous fun ξ : Plane ↦ character (x 0 * ξ 0 + x 1 * ξ 1) :=
      continuous_character.comp (by fun_prop)
    exact (hm.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable).mul
      hc.aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_character, mul_one, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
  · exact ((𝓕 f).integrable (μ := volume)).norm.const_mul M
  · exact Eventually.of_forall fun ξ ↦
      continuous_const.mul (continuous_character.comp (by fun_prop))

lemma k12_cornerPartial_continuous (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (t : ℝ)
    (f : SchwartzMap Plane ℂ) : Continuous (cornerPartial β t f) := by
  obtain ⟨hm, M, hM⟩ := k12_cornerSymbol_meas_bound β hβ t
  exact k12_multiplier_continuous _ hm M hM f

lemma k12_cornerMax_measurable (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (T : Finset ℚ)
    (f : SchwartzMap Plane ℂ) : Measurable (k12_cornerMax β T f) := by
  unfold k12_cornerMax
  refine Measurable.iSup fun t ↦ Measurable.iSup fun _ ↦ ?_
  exact ENNReal.measurable_ofReal.comp (k12_cornerPartial_continuous β hβ t f).norm.measurable

lemma k12_errMax_measurable (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (T : Finset ℚ)
    (f : SchwartzMap Plane ℂ) : Measurable (k12_errMax β T f) := by
  unfold k12_errMax
  refine Measurable.iSup fun t ↦ Measurable.iSup fun _ ↦ ?_
  exact ENNReal.measurable_ofReal.comp
    ((d06_continuous_x f t).sub (k12_cornerPartial_continuous β hβ t f)).norm.measurable

lemma k12_cornerMax_ne_top (β : ℝ → ℂ) (T : Finset ℚ) (f : Plane → ℂ) (x : Plane) :
    k12_cornerMax β T f x ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
    (r := ∑ t ∈ T, ‖cornerPartial β (t : ℝ) f x‖)) ?_
  refine iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
  exact Finset.single_le_sum (f := fun t : ℚ ↦ ‖cornerPartial β (t : ℝ) f x‖)
    (fun _ _ ↦ norm_nonneg _) ht

lemma k12_max_le (β : ℝ → ℂ) (T : Finset ℚ) (f : Plane → ℂ) (x : Plane) :
    finiteRationalMaximal T f x ≤ k12_errMax β T f x + k12_cornerMax β T f x := by
  unfold finiteRationalMaximal k12_errMax k12_cornerMax
  refine iSup₂_le fun t ht ↦ ?_
  calc ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x‖
      ≤ ENNReal.ofReal (‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖ +
          ‖cornerPartial β (t : ℝ) f x‖) := by
        apply ENNReal.ofReal_le_ofReal
        have := norm_add_le (parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x)
          (cornerPartial β (t : ℝ) f x)
        rwa [sub_add_cancel] at this
    _ = ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖ +
          ENNReal.ofReal ‖cornerPartial β (t : ℝ) f x‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)

lemma k12_eLpNorm_dominated (f : SchwartzMap Plane ℂ) (F : Set Plane) (hF : MeasurableSet F)
    (hdom : dominated f F) (p : ℝ) (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ (volume F) ^ (1/p) := by
  have h1 : eLpNorm f (ENNReal.ofReal p) volume ≤
      eLpNorm (F.indicator fun _ ↦ (1 : ℝ)) (ENNReal.ofReal p) volume := by
    refine eLpNorm_mono f.continuous.aestronglyMeasurable fun x ↦ ?_
    have := hdom x
    by_cases hx : x ∈ F <;> simpa [hx] using this
  rw [eLpNorm_indicator_const hF.nullMeasurableSet (by simpa using hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le] at h1
  simpa using h1

lemma k12_cheb (E : Plane → ℝ≥0∞) (hE : Measurable E) (p C b : ℝ) (hp : 0 < p) (hb : 0 < b)
    (hC : 0 < C) (f : SchwartzMap Plane ℂ) (F : Set Plane) (hF : MeasurableSet F)
    (hdom : dominated f F)
    (hbd : nonnegativeLpNorm volume p E ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :
    volume {x | ENNReal.ofReal b < E x} ≤ ENNReal.ofReal ((C / b) ^ p) * volume F := by
  have h2 : ∫⁻ x, E x ^ p ≤ ENNReal.ofReal (C ^ p) * volume F := by
    have h := hbd.trans (mul_le_mul_right (k12_eLpNorm_dominated f F hF hdom p hp) _)
    have h' := ENNReal.rpow_le_rpow h hp.le
    unfold nonnegativeLpNorm at h'
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hC.le hp.le] at h'
  have h1 := mul_meas_ge_le_lintegral₀ (μ := volume) (hE.pow_const p).aemeasurable
    (ENNReal.ofReal b ^ p)
  have hsub : {x | ENNReal.ofReal b < E x} ⊆ {x | ENNReal.ofReal b ^ p ≤ E x ^ p} :=
    fun x hx ↦ ENNReal.rpow_le_rpow (le_of_lt hx) hp.le
  have hpos : ENNReal.ofReal b ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hb) ENNReal.ofReal_ne_top).ne'
  have htop : ENNReal.ofReal b ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  calc volume {x | ENNReal.ofReal b < E x} ≤ volume {x | ENNReal.ofReal b ^ p ≤ E x ^ p} :=
        measure_mono hsub
    _ = (ENNReal.ofReal b ^ p)⁻¹ *
          (ENNReal.ofReal b ^ p * volume {x | ENNReal.ofReal b ^ p ≤ E x ^ p}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
    _ ≤ (ENNReal.ofReal b ^ p)⁻¹ * (ENNReal.ofReal (C ^ p) * volume F) := by
        exact mul_le_mul_right (h1.trans h2) _
    _ = ENNReal.ofReal ((C / b) ^ p) * volume F := by
        rw [← mul_assoc]; congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg hb.le hp.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), Real.div_rpow hC.le hb.le, div_eq_inv_mul]

/-- The complementary measure regime: Cauchy–Schwarz, an `L²` bound, and
    `l2_bound_in_complementary_regime`. -/
lemma k12_l2_regime (K : Plane → ℝ≥0∞) (hK : Measurable K) (C p : ℝ)
    (hp1 : 1 < p) (f : SchwartzMap Plane ℂ) (F G : Set Plane) (hF : MeasurableSet F)
    (hFfin : volume F < ∞) (hdom : dominated f F) (hG : finitePositive G)
    (hL2 : nonnegativeLpNorm volume 2 K ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (hreg : (p < 2 ∧ volume G ≤ volume F) ∨ (2 < p ∧ volume F ≤ volume G)) :
    (∫⁻ x in G, K x) ≤ ENNReal.ofReal C * (volume F) ^ (1/p) * (volume G) ^ (1 - 1/p) := by
  have hCS : (∫⁻ x in G, K x) ≤ (∫⁻ x in G, K x ^ (2:ℝ)) ^ (1/(2:ℝ)) *
      (∫⁻ x in G, (1 : ℝ≥0∞) ^ (2:ℝ)) ^ (1/(2:ℝ)) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict G) Real.HolderConjugate.two_two
      hK.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simpa using this
  have hK2 : (∫⁻ x in G, K x ^ (2:ℝ)) ^ (1/(2:ℝ)) ≤ ENNReal.ofReal C * (volume F) ^ (1/(2:ℝ)) := by
    refine le_trans ?_ (hL2.trans ?_)
    · unfold nonnegativeLpNorm
      gcongr
      exact Measure.restrict_le_self
    · gcongr
      have := k12_eLpNorm_dominated f F hF hdom 2 (by norm_num)
      simpa using this
  have hone : (∫⁻ x in G, (1 : ℝ≥0∞) ^ (2:ℝ)) ^ (1/(2:ℝ)) = (volume G) ^ (1/(2:ℝ)) := by
    simp
  rw [hone] at hCS
  refine hCS.trans ((mul_le_mul_left hK2 _).trans ?_)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_right ?_ _
  rcases eq_or_ne (volume F) 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]; exact zero_le
  have hGfin := hG.2.2
  have hG0 := hG.2.1
  set Fr := (volume F).toReal
  set Gr := (volume G).toReal
  have hFF : volume F = ENNReal.ofReal Fr := (ENNReal.ofReal_toReal hFfin.ne).symm
  have hGG : volume G = ENNReal.ofReal Gr := (ENNReal.ofReal_toReal hGfin.ne).symm
  have hFr : 0 < Fr := ENNReal.toReal_pos h0 hFfin.ne
  have hGr : 0 < Gr := ENNReal.toReal_pos hG0.ne' hGfin.ne
  have hreal : (1 < p ∧ p < 2 ∧ Gr ≤ Fr) ∨ (2 < p ∧ Fr ≤ Gr) := by
    rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hp1, h1, ENNReal.toReal_mono hFfin.ne h2⟩
    · exact Or.inr ⟨h1, ENNReal.toReal_mono hGfin.ne h2⟩
  have hA := l2_bound_in_complementary_regime Fr Gr p hFr hGr hreal
  have hq : 0 ≤ 1 - 1/p := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp1.le
  rw [hFF, hGG, ENNReal.ofReal_rpow_of_nonneg hFr.le (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hGr.le (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hFr.le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hGr.le hq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hA

lemma k12l2_mono (F G : Plane → ℝ≥0∞) (h : ∀ x, F x ≤ G x) (p : ℝ) (hp : 0 < p) :
    nonnegativeLpNorm volume p F ≤ nonnegativeLpNorm volume p G := by
  unfold nonnegativeLpNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (h x) hp.le)
    (by positivity)

lemma k12l2_pointwise (β : ℝ → ℂ) (T : Finset ℚ) (f : Plane → ℂ) (x : Plane) :
    k12_cornerMax β T f x ≤ finiteRationalMaximal T f x + k12_errMax β T f x := by
  unfold finiteRationalMaximal k12_errMax k12_cornerMax
  refine iSup₂_le fun t ht ↦ ?_
  calc ENNReal.ofReal ‖cornerPartial β (t : ℝ) f x‖
      ≤ ENNReal.ofReal (‖parabolicPartial (t : ℝ) f x‖ +
          ‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖) := by
        apply ENNReal.ofReal_le_ofReal
        have := norm_sub_le (parabolicPartial (t : ℝ) f x)
          (parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x)
        rwa [sub_sub_cancel] at this
    _ = ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x‖ +
          ENNReal.ofReal ‖parabolicPartial (t : ℝ) f x - cornerPartial β (t : ℝ) f x‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)

lemma k12l2_fin_le (T : Finset ℚ) (hT : ∀ t ∈ T, 0 < t) (f : Plane → ℂ) (x : Plane) :
    finiteRationalMaximal T f x ≤ parabolicMaximal f x := by
  unfold finiteRationalMaximal parabolicMaximal
  exact iSup₂_le fun t ht ↦ le_iSup₂_of_le (t : ℝ) (by exact_mod_cast hT t ht) le_rfl

lemma k12l2_fin_meas (T : Finset ℚ) (f : SchwartzMap Plane ℂ) :
    Measurable (finiteRationalMaximal T f) := by
  unfold finiteRationalMaximal
  refine Measurable.iSup fun t ↦ Measurable.iSup fun _ ↦ ?_
  exact ENNReal.measurable_ofReal.comp (d06_continuous_x f t).norm.measurable

/-- The `L²` bound of the corner maximum (complementary measure regime of
    `major_subset_to_restricted_weak`). Follows from the `L²` parabolic maximal bound
    (`quadrant_split_and_l2_maximal`) and `smooth_and_band_replacement_terms` at `p = 2`, since
    `|corner| ≤ |S_t f| + |S_t f - corner|`. -/
theorem k12_corner_L2 (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ C > 0, ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℚ), (∀ t ∈ T, 0 < t) →
      nonnegativeLpNorm volume 2 (k12_cornerMax β T f) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨C1, hC1, hCarl⟩ := Hunt.carleson_bound_holds 2 (by norm_num)
  obtain ⟨-, C2, hC2, hM⟩ := quadrant_split_and_l2_maximal C1 hC1 hCarl
  obtain ⟨C3, hC3, hK⟩ := smooth_and_band_replacement_terms β hβ 2 (by norm_num)
  refine ⟨C2 + C3, by positivity, fun f T hT ↦ ?_⟩
  have h1 := hM f
  have h2 := hK f T hT
  rw [ENNReal.ofReal_ofNat] at h1 h2
  have hfin : nonnegativeLpNorm volume 2 (finiteRationalMaximal T f) ≤
      nonnegativeLpNorm volume 2 (parabolicMaximal f) :=
    k12l2_mono _ _ (k12l2_fin_le T hT f) 2 (by norm_num)
  calc nonnegativeLpNorm volume 2 (k12_cornerMax β T f)
      ≤ nonnegativeLpNorm volume 2 (finiteRationalMaximal T f + k12_errMax β T f) :=
        k12l2_mono _ _ (k12l2_pointwise β T f) 2 (by norm_num)
    _ ≤ nonnegativeLpNorm volume 2 (finiteRationalMaximal T f) +
          nonnegativeLpNorm volume 2 (k12_errMax β T f) :=
        ENNReal.lintegral_Lp_add_le (k12l2_fin_meas T f).aemeasurable
          (k12_errMax_measurable β hβ T f).aemeasurable (by norm_num)
    _ ≤ ENNReal.ofReal C2 * eLpNorm f 2 volume + ENNReal.ofReal C3 * eLpNorm f 2 volume :=
        add_le_add (hfin.trans h1) h2
    _ = ENNReal.ofReal (C2 + C3) * eLpNorm f 2 volume := by
        rw [ENNReal.ofReal_add hC2.le hC3.le, add_mul]

/-- Hölder on a set: `∫_G E ≤ ‖E‖_r |G|^{1-1/r}`. -/
lemma k12c_holder (E : Plane → ℝ≥0∞) (hE : AEMeasurable E) (r : ℝ) (hr : 1 < r)
    (G : Set Plane) :
    (∫⁻ x in G, E x) ≤ nonnegativeLpNorm volume r E * volume G ^ (1 - 1/r) := by
  have hpq := Real.HolderConjugate.conjExponent hr
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict G) hpq hE.restrict
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at h
  have hq : 1 / Real.conjExponent r = 1 - 1/r := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  rw [hq] at h
  refine h.trans ?_
  unfold nonnegativeLpNorm
  gcongr
  exact Measure.restrict_le_self

/-- Conversion of the right-hand side to reals. -/
lemma k12c_enn (c a b fr gr : ℝ) (hc : 0 ≤ c) (hfr : 0 ≤ fr) (hgr : 0 ≤ gr) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ENNReal.ofReal c * ENNReal.ofReal fr ^ a * ENNReal.ofReal gr ^ b =
      ENNReal.ofReal (c * fr ^ a * gr ^ b) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hfr ha, ENNReal.ofReal_rpow_of_nonneg hgr hb,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity)]

/-- The level-set step of `major_subset_to_restricted_weak` for one class: a major-subset bound on a set where
    `M > a` bounds the measure of that set. -/
lemma k12c_level (M : Plane → ℝ≥0∞) (hM : Measurable M) (F S : Set Plane)
    (hFfin : volume F < ∞) (p C a : ℝ) (hp : 1 < p) (hC : 0 < C) (ha : 0 < a)
    (hS : finitePositive S) (hlev : ∀ x ∈ S, ENNReal.ofReal a < M x)
    (hmaj : ∃ S' : Set Plane, MeasurableSet S' ∧ S' ⊆ S ∧ volume S / 2 ≤ volume S' ∧
      (∫⁻ x in S', M x) ≤ ENNReal.ofReal C * (volume F) ^ (1/p) * (volume S) ^ (1 - 1/p)) :
    volume S ≤ ENNReal.ofReal ((2*C/a)^p) * volume F := by
  have hp0 : 0 < p := by linarith
  obtain ⟨S', hS'm, hS'sub, hS'half, hS'int⟩ := hmaj
  have hlow : ENNReal.ofReal a * (volume S / 2) ≤ ∫⁻ x in S', M x := by
    calc ENNReal.ofReal a * (volume S / 2) ≤ ENNReal.ofReal a * volume S' := by gcongr
      _ = ∫⁻ x in S', ENNReal.ofReal a := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S', M x :=
          setLIntegral_mono hM fun x hx ↦ (hlev x (hS'sub hx)).le
  have hE := hlow.trans hS'int
  set g := (volume S).toReal with hg
  set f := (volume F).toReal with hf
  have hgG : volume S = ENNReal.ofReal g := (ENNReal.ofReal_toReal hS.2.2.ne).symm
  have hfF : volume F = ENNReal.ofReal f := (ENNReal.ofReal_toReal hFfin.ne).symm
  have hg0 : 0 < g := ENNReal.toReal_pos hS.2.1.ne' hS.2.2.ne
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

/-- Real identity for the class threshold `a = 2C(8K f/g)^{1/p}`. -/
lemma k12c_thr (C Kr fr gr p : ℝ) (hC : 0 < C) (hK : 0 < Kr) (hfr : 0 < fr) (hgr : 0 < gr)
    (hp : 0 < p) :
    (2 * C / (2 * C * (8 * Kr * fr / gr) ^ (1/p))) ^ p * fr = gr / (8 * Kr) := by
  have hX : 0 < 8 * Kr * fr / gr := by positivity
  have h1 : 2 * C / (2 * C * (8 * Kr * fr / gr) ^ (1/p)) = ((8 * Kr * fr / gr) ^ (1/p))⁻¹ := by
    field_simp
  rw [h1, Real.inv_rpow (by positivity), one_div, Real.rpow_inv_rpow hX.le hp.ne']
  field_simp

/-- Real identity for the integral of the threshold. -/
lemma k12c_thr_int (Kr fr gr p : ℝ) (hK : 0 < Kr) (hfr : 0 < fr) (hgr : 0 < gr) :
    (8 * Kr * fr / gr) ^ (1/p) * gr = (8 * Kr) ^ (1/p) * fr ^ (1/p) * gr ^ (1 - 1/p) := by
  rw [Real.div_rpow (by positivity) hgr.le, Real.mul_rpow (by positivity) hfr.le,
    Real.rpow_sub hgr, Real.rpow_one]
  have : 0 < gr ^ (1/p) := Real.rpow_pos_of_pos hgr _
  field_simp

/-- Real inequality for the comparable regime `f ≤ g < 8K f`, `p < 2`. -/
lemma k12c_l2_real (C₂ Kr fr gr p : ℝ) (hC₂ : 0 ≤ C₂) (hfr : 0 < fr)
    (hgr : 0 < gr) (hp : 1 < p) (hp2 : p < 2) (hfg : fr ≤ gr) (hgf : gr < 8 * Kr * fr) :
    C₂ * fr ^ (1/2:ℝ) * gr ^ (1/2:ℝ) ≤ 8 * Kr * C₂ * fr ^ (1/p) * gr ^ (1 - 1/p) := by
  set θ := 1/p - 1/2 with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    have : 1/p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hratio : 1 ≤ gr / fr := by rw [le_div_iff₀ hfr]; linarith
  have hr1 : (gr / fr) ^ θ ≤ gr / fr := by
    simpa using Real.rpow_le_rpow_of_exponent_le hratio hθ1
  have hr2 : gr / fr < 8 * Kr := by rw [div_lt_iff₀ hfr]; linarith
  have hgθ : gr ^ θ ≤ 8 * Kr * fr ^ θ := by
    have := hr1.trans hr2.le
    rw [Real.div_rpow hgr.le hfr.le, div_le_iff₀ (Real.rpow_pos_of_pos hfr _)] at this
    exact this
  have e1 : fr ^ (1/2:ℝ) * fr ^ θ = fr ^ (1/p) := by
    rw [← Real.rpow_add hfr]; congr 1; rw [hθ]; ring
  have e2 : gr ^ (1 - 1/p) * gr ^ θ = gr ^ (1/2:ℝ) := by
    rw [← Real.rpow_add hgr]; congr 1; rw [hθ]; ring
  have hfθ : 0 < fr ^ θ := Real.rpow_pos_of_pos hfr _
  have key : (C₂ * fr ^ (1/2:ℝ) * gr ^ (1/2:ℝ)) * fr ^ θ ≤
      (8 * Kr * C₂ * fr ^ (1/p) * gr ^ (1 - 1/p)) * fr ^ θ := by
    calc (C₂ * fr ^ (1/2:ℝ) * gr ^ (1/2:ℝ)) * fr ^ θ
        = C₂ * fr ^ (1/p) * gr ^ (1 - 1/p) * gr ^ θ := by
          rw [← e1, ← e2]; ring
      _ ≤ C₂ * fr ^ (1/p) * gr ^ (1 - 1/p) * (8 * Kr * fr ^ θ) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right key hfθ

/-- **Combination of the classes.** The pointwise splitting of the corner maximum into an
    `L^p`-bounded part and finitely many class parts, each with its own major subset in the
    regular regime (that is all the model bound gives: one `G'` per class), together with the `L²`
    bound used when `|F| ≤ |G| < 8K|F|` (`p < 2`), gives the major-subset estimate.
    The classes are combined through their level sets inside `G` (as in
    `major_subset_to_restricted_weak`). -/
lemma k12c_combine (p : ℝ) (hp : 1 < p) (K : ℕ) (C₀ C₁ C₂ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hC₂ : 0 ≤ C₂) (F G : Set Plane) (hFfin : volume F < ∞) (hF0 : 0 < volume F)
    (hG : finitePositive G)
    (hreg : (p < 2 ∧ volume F ≤ volume G) ∨ (2 < p ∧ volume G ≤ volume F))
    (Mx E : Plane → ℝ≥0∞) (M : Fin K → Plane → ℝ≥0∞) (hM : ∀ k, Measurable (M k))
    (hle : ∀ᵐ x, Mx x ≤ E x + ∑ k, M k x)
    (hE : (∫⁻ x in G, E x) ≤ ENNReal.ofReal C₀ * volume F ^ (1/p) * volume G ^ (1 - 1/p))
    (hL2 : p < 2 → (∫⁻ x in G, Mx x) ≤
      ENNReal.ofReal C₂ * volume F ^ (1/2:ℝ) * volume G ^ (1/2:ℝ))
    (hcls : ∀ k, ∀ G₀ : Set Plane, finitePositive G₀ →
      ((p < 2 ∧ volume F ≤ volume G₀) ∨ (2 < p ∧ volume G₀ ≤ volume F)) →
      ∃ G₀' : Set Plane, MeasurableSet G₀' ∧ G₀' ⊆ G₀ ∧ volume G₀ / 2 ≤ volume G₀' ∧
        (∫⁻ x in G₀', M k x) ≤ ENNReal.ofReal C₁ * volume F ^ (1/p) * volume G₀ ^ (1 - 1/p)) :
    ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G ∧ volume G / 2 ≤ volume G' ∧
      (∫⁻ x in G', Mx x) ≤ ENNReal.ofReal (C₀ + 2 * C₁ * ((K:ℝ) + 1) * (8 * ((K:ℝ) + 1)) ^ (1/p) +
        8 * ((K:ℝ) + 1) * C₂) * volume F ^ (1/p) * volume G ^ (1 - 1/p) := by
  have hp0 : 0 < p := by linarith
  set Kr : ℝ := (K:ℝ) + 1 with hKr
  have hK0 : 0 < Kr := by linarith
  set fr := (volume F).toReal with hfr
  set gr := (volume G).toReal with hgr
  have hfF : volume F = ENNReal.ofReal fr := (ENNReal.ofReal_toReal hFfin.ne).symm
  have hgG : volume G = ENNReal.ofReal gr := (ENNReal.ofReal_toReal hG.2.2.ne).symm
  have hfr0 : 0 < fr := ENNReal.toReal_pos hF0.ne' hFfin.ne
  have hgr0 : 0 < gr := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  have hq : 0 ≤ 1 - 1/p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp.le
  set Ctot := C₀ + 2 * C₁ * Kr * (8 * Kr) ^ (1/p) + 8 * Kr * C₂ with hCtot
  have hX0 : 0 ≤ 2 * C₁ * Kr * (8 * Kr) ^ (1/p) := by positivity
  by_cases hcomp : p < 2 ∧ gr < 8 * Kr * fr
  · -- comparable regime: the `L²` bound on all of `G`
    refine ⟨G, hG.1, subset_rfl, ENNReal.half_le_self, (hL2 hcomp.1).trans ?_⟩
    have hfg : fr ≤ gr := by
      rcases hreg with ⟨-, h⟩ | ⟨h, -⟩
      · exact ENNReal.toReal_mono hG.2.2.ne h
      · exact absurd hcomp.1 (by linarith)
    rw [hfF, hgG, k12c_enn _ _ _ _ _ hC₂ hfr0.le hgr0.le (by norm_num) (by norm_num),
      k12c_enn _ _ _ _ _ (by positivity) hfr0.le hgr0.le (by positivity) hq]
    refine ENNReal.ofReal_le_ofReal ((k12c_l2_real C₂ Kr fr gr p hC₂ hfr0 hgr0 hp hcomp.1
      hfg hcomp.2).trans ?_)
    gcongr
    rw [hCtot]; linarith
  · -- separated regime: remove the level sets of the classes inside `G`
    set a : ℝ := 2 * C₁ * (8 * Kr * fr / gr) ^ (1/p) with ha
    have ha0 : 0 < a := by positivity
    set Ω : Fin K → Set Plane := fun k ↦ G ∩ {x | ENNReal.ofReal a < M k x} with hΩ
    have hΩm : ∀ k, MeasurableSet (Ω k) := fun k ↦
      hG.1.inter (measurableSet_lt measurable_const (hM k))
    have hΩ : ∀ k, volume (Ω k) ≤ ENNReal.ofReal (gr / (8 * Kr)) := by
      intro k
      rcases eq_or_ne (volume (Ω k)) 0 with h0 | h0
      · rw [h0]; exact zero_le
      have hfin : volume (Ω k) < ∞ := (measure_mono inter_subset_left).trans_lt hG.2.2
      have hpos : finitePositive (Ω k) := ⟨hΩm k, pos_iff_ne_zero.2 h0, hfin⟩
      have hlev : ∀ x ∈ Ω k, ENNReal.ofReal a < M k x := fun x hx ↦ hx.2
      have hbound : volume F ≤ volume (Ω k) ∨ (2 < p ∧ volume (Ω k) ≤ volume F) →
          volume (Ω k) ≤ ENNReal.ofReal (gr / (8 * Kr)) := by
        intro hr
        have hr' : (p < 2 ∧ volume F ≤ volume (Ω k)) ∨ (2 < p ∧ volume (Ω k) ≤ volume F) := by
          rcases hr with h | h
          · rcases hreg with ⟨h2, -⟩ | ⟨h2, h3⟩
            · exact Or.inl ⟨h2, h⟩
            · exact Or.inr ⟨h2, (measure_mono inter_subset_left).trans h3⟩
          · exact Or.inr h
        have := k12c_level (M k) (hM k) F (Ω k) hFfin p C₁ a hp hC₁ ha0 hpos hlev
          (hcls k (Ω k) hpos hr')
        rw [hfF, ← ENNReal.ofReal_mul (by positivity), ha,
          k12c_thr C₁ Kr fr gr p hC₁ hK0 hfr0 hgr0 hp0] at this
        exact this
      rcases hreg with ⟨h2, -⟩ | ⟨h2, h3⟩
      · by_cases hFO : volume F ≤ volume (Ω k)
        · exact hbound (Or.inl hFO)
        · push Not at hFO
          have h8 : 8 * Kr * fr ≤ gr := by
            by_contra hc; exact hcomp ⟨h2, by linarith⟩
          refine hFO.le.trans ?_
          rw [hfF]; apply ENNReal.ofReal_le_ofReal
          rw [le_div_iff₀ (by positivity)]; nlinarith
      · exact hbound (Or.inr ⟨h2, (measure_mono inter_subset_left).trans h3⟩)
    set Ωu := ⋃ k, Ω k with hΩu
    have hΩum : MeasurableSet Ωu := MeasurableSet.iUnion hΩm
    have hΩuv : volume Ωu ≤ ENNReal.ofReal (gr / 8) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ hΩ k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (K:ℝ) ≤ Kr := by rw [hKr]; linarith
      nlinarith
    refine ⟨G \ Ωu, hG.1.diff hΩum, sdiff_subset, ?_, ?_⟩
    · refine le_trans ?_ le_measure_sdiff
      have e2 : ENNReal.ofReal gr / 2 = ENNReal.ofReal (gr / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [hgG, e2]
      refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΩuv) ((add_le_add_left hΩuv _).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal; linarith
    · have hsum : Measurable fun x ↦ ∑ k, M k x := Finset.measurable_sum _ fun k _ ↦ hM k
      have h1 : (∫⁻ x in G \ Ωu, Mx x) ≤ ∫⁻ x in G \ Ωu, (E x + ∑ k, M k x) :=
        lintegral_mono_ae (ae_restrict_of_ae hle)
      rw [lintegral_add_right _ hsum, lintegral_finsetSum _ fun k _ ↦ hM k] at h1
      have h2 : (∫⁻ x in G \ Ωu, E x) ≤ ∫⁻ x in G, E x := lintegral_mono_set sdiff_subset
      have h3 : ∀ k, (∫⁻ x in G \ Ωu, M k x) ≤ ENNReal.ofReal a * volume G := by
        intro k
        calc (∫⁻ x in G \ Ωu, M k x) ≤ ∫⁻ x in G \ Ωu, ENNReal.ofReal a := by
              refine setLIntegral_mono measurable_const fun x hx ↦ ?_
              have hxG : x ∈ G := hx.1
              have hxΩ : x ∉ Ω k := fun h ↦ hx.2 (mem_iUnion.2 ⟨k, h⟩)
              by_contra hc
              exact hxΩ ⟨hxG, lt_of_not_ge hc⟩
          _ = ENNReal.ofReal a * volume (G \ Ωu) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal a * volume G := by gcongr; exact sdiff_subset
      have h4 : (∑ k, ∫⁻ x in G \ Ωu, M k x) ≤
          ENNReal.ofReal (2 * C₁ * Kr * (8 * Kr) ^ (1/p)) * volume F ^ (1/p) *
            volume G ^ (1 - 1/p) := by
        refine (Finset.sum_le_sum fun k _ ↦ h3 k).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hfF, hgG,
          k12c_enn _ _ _ _ _ hX0 hfr0.le hgr0.le (by positivity) hq,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have e := k12c_thr_int Kr fr gr p hK0 hfr0 hgr0
        have hK' : (K:ℝ) ≤ Kr := by rw [hKr]; linarith
        calc (K:ℝ) * (a * gr) = K * (2 * C₁) * ((8 * Kr * fr / gr) ^ (1/p) * gr) := by
              rw [ha]; ring
          _ = K * (2 * C₁) * ((8 * Kr) ^ (1/p) * fr ^ (1/p) * gr ^ (1 - 1/p)) := by rw [e]
          _ ≤ Kr * (2 * C₁) * ((8 * Kr) ^ (1/p) * fr ^ (1/p) * gr ^ (1 - 1/p)) := by
              gcongr
          _ = _ := by ring
      refine h1.trans ((add_le_add (h2.trans hE) h4).trans ?_)
      rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hC₀ hX0]
      gcongr
      rw [hCtot]; nlinarith

/-- If `f` is dominated by a null set, the corner maximum vanishes. -/
lemma k12c_null (β : ℝ → ℂ) (F : Set Plane) (f : SchwartzMap Plane ℂ) (hdom : dominated f F)
    (h0 : volume F = 0) (T : Finset ℚ) (x : Plane) : k12_cornerMax β T f x = 0 := by
  have hae : (f : Plane → ℂ) =ᵐ[volume] (fun _ ↦ 0) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with y hy
    have := hdom y
    rw [ite_eq_right hy] at this
    exact norm_le_zero_iff.mp this
  have hz : (f : Plane → ℂ) = fun _ ↦ 0 :=
    (Continuous.ae_eq_iff_eq volume f.continuous continuous_const).mp hae
  have hF2 : ∀ ξ, fourier2 (f : Plane → ℂ) ξ = 0 := by
    intro ξ; unfold fourier2; rw [hz]; simp
  unfold k12_cornerMax cornerPartial
  simp [hF2]

/-- The class major-subset property in the regular regime, for a set `F` of measure `vF`
    (the form required by the hypothesis `hcls` of `k12c_combine`). -/
def k12d_Major (p : ℝ) (vF : ℝ≥0∞) (C : ℝ) (M : Plane → ℝ≥0∞) : Prop :=
  ∀ G₀ : Set Plane, finitePositive G₀ →
    ((p < 2 ∧ vF ≤ volume G₀) ∨ (2 < p ∧ volume G₀ ≤ vF)) →
    ∃ G₀' : Set Plane, MeasurableSet G₀' ∧ G₀' ⊆ G₀ ∧ volume G₀ / 2 ≤ volume G₀' ∧
      (∫⁻ x in G₀', M x) ≤ ENNReal.ofReal C * vF ^ (1/p) * volume G₀ ^ (1 - 1/p)

/-- A parameter family `V t x` (`t ∈ T`) splits into an `L^p`-bounded part `D t` (bounded
    after the supremum over `T`, with `‖f‖_p = nf`) and `K` class parts `Cls k t`; each class
    part, evaluated at any measurable `T`-valued selector, has the major-subset property. -/
def k12d_Split (p : ℝ) (vF nf : ℝ≥0∞) (T : Finset ℚ) (K : ℕ) (C₀ C₁ : ℝ)
    (V : ℚ → Plane → ℝ≥0∞) : Prop :=
  ∃ (D : ℚ → Plane → ℝ≥0∞) (Cls : Fin K → ℚ → Plane → ℝ≥0∞),
    (∀ t, Measurable (D t)) ∧ (∀ k t, Measurable (Cls k t)) ∧
    (∀ t ∈ T, ∀ᵐ x, V t x ≤ D t x + ∑ k, Cls k t x) ∧
    nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, D t x) ≤ ENNReal.ofReal C₀ * nf ∧
    ∀ k (τ : Plane → ℚ), Measurable τ → (∀ x, τ x ∈ T) →
      k12d_Major p vF C₁ (fun x ↦ Cls k (τ x) x)

lemma k12d_major_mono {p : ℝ} {vF : ℝ≥0∞} {C C' : ℝ} {M : Plane → ℝ≥0∞} (hC : C ≤ C')
    (h : k12d_Major p vF C M) : k12d_Major p vF C' M := by
  intro G₀ hG hr
  obtain ⟨G', h1, h2, h3, h4⟩ := h G₀ hG hr
  exact ⟨G', h1, h2, h3, h4.trans (by gcongr)⟩

lemma k12d_major_zero (p : ℝ) (vF : ℝ≥0∞) (C : ℝ) : k12d_Major p vF C (fun _ ↦ 0) := by
  intro G₀ hG _
  exact ⟨G₀, hG.1, subset_rfl, ENNReal.half_le_self, by simp⟩

lemma k12d_meas_sup (T : Finset ℚ) (D : ℚ → Plane → ℝ≥0∞) (hD : ∀ t, Measurable (D t)) :
    Measurable (fun x ↦ ⨆ t ∈ T, D t x) :=
  Measurable.iSup fun t ↦ Measurable.iSup fun _ ↦ hD t

lemma k12d_split_mono {p : ℝ} {vF nf : ℝ≥0∞} {T : Finset ℚ} {K : ℕ} {C₀ C₁ : ℝ}
    {V W : ℚ → Plane → ℝ≥0∞} (hVW : ∀ t ∈ T, ∀ᵐ x, V t x ≤ W t x)
    (h : k12d_Split p vF nf T K C₀ C₁ W) : k12d_Split p vF nf T K C₀ C₁ V := by
  obtain ⟨D, Cl, hD, hCl, hle, hLp, hmaj⟩ := h
  refine ⟨D, Cl, hD, hCl, fun t ht ↦ ?_, hLp, hmaj⟩
  filter_upwards [hVW t ht, hle t ht] with x h1 h2
  exact h1.trans h2

lemma k12d_split_add {p : ℝ} (hp : 1 ≤ p) {vF nf : ℝ≥0∞} {T : Finset ℚ} {K₁ K₂ : ℕ}
    {C₀₁ C₀₂ C₁₁ C₁₂ : ℝ} (h₀₁ : 0 ≤ C₀₁) (h₀₂ : 0 ≤ C₀₂) {V₁ V₂ : ℚ → Plane → ℝ≥0∞}
    (h₁ : k12d_Split p vF nf T K₁ C₀₁ C₁₁ V₁) (h₂ : k12d_Split p vF nf T K₂ C₀₂ C₁₂ V₂) :
    k12d_Split p vF nf T (K₁ + K₂) (C₀₁ + C₀₂) (max C₁₁ C₁₂) (fun t x ↦ V₁ t x + V₂ t x) := by
  obtain ⟨D₁, L₁, hD₁, hL₁, hle₁, hLp₁, hm₁⟩ := h₁
  obtain ⟨D₂, L₂, hD₂, hL₂, hle₂, hLp₂, hm₂⟩ := h₂
  refine ⟨fun t x ↦ D₁ t x + D₂ t x, Fin.append L₁ L₂, fun t ↦ (hD₁ t).add (hD₂ t), ?_, ?_, ?_, ?_⟩
  · intro k t
    induction k using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact hL₁ i t
    | right i => simp only [Fin.append_right]; exact hL₂ i t
  · intro t ht
    filter_upwards [hle₁ t ht, hle₂ t ht] with x h1 h2
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    calc V₁ t x + V₂ t x ≤ (D₁ t x + ∑ k, L₁ k t x) + (D₂ t x + ∑ k, L₂ k t x) :=
          add_le_add h1 h2
      _ = _ := add_add_add_comm _ _ _ _
  · have hs : ∀ x, (⨆ t ∈ T, (D₁ t x + D₂ t x)) ≤
        (fun x ↦ ⨆ t ∈ T, D₁ t x) x + (fun x ↦ ⨆ t ∈ T, D₂ t x) x := fun x ↦
      iSup₂_le fun t ht ↦ add_le_add (le_iSup₂ (f := fun t _ ↦ D₁ t x) t ht)
        (le_iSup₂ (f := fun t _ ↦ D₂ t x) t ht)
    have hp0 : 0 < p := by linarith
    calc nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, (D₁ t x + D₂ t x))
        ≤ (∫⁻ x, ((fun x ↦ ⨆ t ∈ T, D₁ t x) + (fun x ↦ ⨆ t ∈ T, D₂ t x)) x ^ p) ^ (1/p) := by
          unfold nonnegativeLpNorm
          gcongr with x
          exact hs x
      _ ≤ nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, D₁ t x) +
            nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, D₂ t x) :=
          ENNReal.lintegral_Lp_add_le (k12d_meas_sup T D₁ hD₁).aemeasurable
            (k12d_meas_sup T D₂ hD₂).aemeasurable hp
      _ ≤ ENNReal.ofReal C₀₁ * nf + ENNReal.ofReal C₀₂ * nf := add_le_add hLp₁ hLp₂
      _ = ENNReal.ofReal (C₀₁ + C₀₂) * nf := by rw [ENNReal.ofReal_add h₀₁ h₀₂, add_mul]
  · intro k τ hτ hτT
    induction k using Fin.addCases with
    | left i =>
        simp only [Fin.append_left]; exact k12d_major_mono (le_max_left _ _) (hm₁ i τ hτ hτT)
    | right i =>
        simp only [Fin.append_right]; exact k12d_major_mono (le_max_right _ _) (hm₂ i τ hτ hτT)

/-- Transport of a split family by a linear isometry of the plane (measure preserving). -/
lemma k12d_split_transport (L : Plane ≃ₗᵢ[ℝ] Plane) {p : ℝ} {vF nf : ℝ≥0∞} {T : Finset ℚ}
    {K : ℕ} {C₀ C₁ : ℝ} {V : ℚ → Plane → ℝ≥0∞} (h : k12d_Split p vF nf T K C₀ C₁ V) :
    k12d_Split p vF nf T K C₀ C₁ (fun t x ↦ V t (L x)) := by
  obtain ⟨D, Cl, hD, hCl, hle, hLp, hmaj⟩ := h
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hmps : MeasurePreserving L.symm volume volume := L.symm.measurePreserving
  have hLc : Measurable L := L.continuous.measurable
  have hLe : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  refine ⟨fun t x ↦ D t (L x), fun k t x ↦ Cl k t (L x), fun t ↦ (hD t).comp hLc,
    fun k t ↦ (hCl k t).comp hLc, fun t ht ↦ hmp.quasiMeasurePreserving.ae (hle t ht), ?_, ?_⟩
  · unfold nonnegativeLpNorm at hLp ⊢
    rw [hmp.lintegral_comp_emb hLe (fun y ↦ (⨆ t ∈ T, D t y) ^ p)]
    exact hLp
  · intro k τ hτ hτT G₀ hG hr
    have hvol : volume (L.symm ⁻¹' G₀) = volume G₀ := hmps.measure_preimage hG.1.nullMeasurableSet
    have hG1 : finitePositive (L.symm ⁻¹' G₀) :=
      ⟨hG.1.preimage L.symm.continuous.measurable, hvol ▸ hG.2.1, hvol ▸ hG.2.2⟩
    obtain ⟨G₁, hG₁m, hG₁s, hG₁v, hG₁i⟩ := hmaj k (fun y ↦ τ (L.symm y))
      (hτ.comp L.symm.continuous.measurable) (fun y ↦ hτT _) (L.symm ⁻¹' G₀) hG1 (by rwa [hvol])
    refine ⟨L ⁻¹' G₁, hG₁m.preimage hLc, fun x hx ↦ ?_, ?_, ?_⟩
    · have := hG₁s hx
      simpa using this
    · rw [hmp.measure_preimage hG₁m.nullMeasurableSet]; rwa [hvol] at hG₁v
    · have e := hmp.setLIntegral_comp_preimage_emb hLe (fun y ↦ Cl k (τ (L.symm y)) y) G₁
      simp only [LinearIsometryEquiv.symm_apply_apply] at e
      rw [e]; rwa [hvol] at hG₁i

/-- **Selector step** (least maximizing parameter). A split family with measurable
    members gives the pointwise splitting of its finite maximum required by `k12c_combine`. -/
lemma k12d_select {p : ℝ} {vF nf : ℝ≥0∞} {T : Finset ℚ} {K : ℕ} {C₀ C₁ : ℝ}
    {V : ℚ → Plane → ℝ≥0∞} (hV : ∀ t, Measurable (V t)) (h : k12d_Split p vF nf T K C₀ C₁ V) :
    ∃ (E : Plane → ℝ≥0∞) (M : Fin K → Plane → ℝ≥0∞), Measurable E ∧ (∀ k, Measurable (M k)) ∧
      (∀ᵐ x, (⨆ t ∈ T, V t x) ≤ E x + ∑ k, M k x) ∧
      nonnegativeLpNorm volume p E ≤ ENNReal.ofReal C₀ * nf ∧ ∀ k, k12d_Major p vF C₁ (M k) := by
  obtain ⟨D, Cl, hD, hCl, hle, hLp, hmaj⟩ := h
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨fun x ↦ ⨆ t ∈ T, D t x, fun _ _ ↦ 0, k12d_meas_sup T D hD,
      fun _ ↦ measurable_const, ae_of_all _ fun x ↦ ?_, hLp, fun _ ↦ k12d_major_zero _ _ _⟩
    simp [hT]
  set P : Plane → ℚ → Prop := fun x t ↦ ∀ s ∈ T, V s x ≤ V t x with hP
  have hne : ∀ x, (T.filter (P x)).Nonempty := by
    intro x
    obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun t ↦ V t x) hT
    exact ⟨t, Finset.mem_filter.2 ⟨ht, hmax⟩⟩
  set τ : Plane → ℚ := fun x ↦ (T.filter (P x)).min' (hne x) with hτdef
  have hτT : ∀ x, τ x ∈ T := fun x ↦ (Finset.mem_filter.1 (Finset.min'_mem _ (hne x))).1
  have hτP : ∀ x, P x (τ x) := fun x ↦ (Finset.mem_filter.1 (Finset.min'_mem _ (hne x))).2
  have hPm : ∀ s, MeasurableSet {x | P x s} := by
    intro s
    have : {x | P x s} = ⋂ r ∈ T, {x | V r x ≤ V s x} := by
      ext x; simp [hP]
    rw [this]
    exact Finset.measurableSet_biInter T fun r _ ↦ measurableSet_le (hV r) (hV s)
  have hτm : Measurable τ := by
    apply measurable_to_countable'
    intro q
    have e : τ ⁻¹' {q} = {x | q ∈ T} ∩ {x | P x q} ∩
        ⋂ s ∈ T, ({x | P x s}ᶜ ∪ {x | q ≤ s}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_union,
        mem_compl_iff]
      constructor
      · rintro hx
        rw [← hx]
        refine ⟨⟨hτT x, hτP x⟩, fun s hs ↦ ?_⟩
        by_cases hPs : P x s
        · exact Or.inr (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hs, hPs⟩))
        · exact Or.inl hPs
      · rintro ⟨⟨hq, hPq⟩, hmin⟩
        apply le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hq, hPq⟩))
        refine Finset.le_min' _ _ _ fun s hs ↦ ?_
        obtain ⟨hsT, hPs⟩ := Finset.mem_filter.1 hs
        rcases hmin s hsT with h | h
        · exact absurd hPs h
        · exact h
    rw [e]
    refine ((MeasurableSet.const _).inter (hPm q)).inter
      (Finset.measurableSet_biInter T fun s _ ↦ (hPm s).compl.union (MeasurableSet.const _))
  have hMm : ∀ k, Measurable (fun x ↦ Cl k (τ x) x) := by
    intro k
    have h2 : Measurable (fun pr : Plane × ℚ ↦ Cl k pr.2 pr.1) :=
      measurable_from_prod_countable_left fun y ↦ hCl k y
    exact h2.comp (measurable_id.prodMk hτm)
  refine ⟨fun x ↦ ⨆ t ∈ T, D t x, fun k x ↦ Cl k (τ x) x, k12d_meas_sup T D hD, hMm, ?_, hLp,
    fun k ↦ hmaj k τ hτm hτT⟩
  filter_upwards [(eventually_all_finset T).2 hle] with x hx
  calc (⨆ t ∈ T, V t x) ≤ V (τ x) x := iSup₂_le fun t ht ↦ hτP x t ht
    _ ≤ D (τ x) x + ∑ k, Cl k (τ x) x := hx _ (hτT x)
    _ ≤ (⨆ t ∈ T, D t x) + ∑ k, Cl k (τ x) x :=
        add_le_add_left (le_iSup₂ (f := fun t _ ↦ D t x) (τ x) (hτT x)) _

/-! ## The four corners and coordinate reflections -/

/-- The sign `false ↦ 1`, `true ↦ -1`. -/
def k12dSgn (b : Bool) : ℝ := if b then -1 else 1

/-- The single corner symbol `(ε₀, ε₁)` of `cornerSymbol`. -/
def k12dSym (β : ℝ → ℂ) (ε₀ ε₁ t : ℝ) (ξ : Plane) : ℂ :=
  ((ε₀ * ε₁ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 *
    bandEdge β (pow2 (bandIndex t)) (ε₀ * t) (ξ 0) *
    bandEdge β (pow2 (2 * bandIndex t)) (ε₁ * t ^ 2) (ξ 1)

/-- The Fourier integral of one corner term. -/
def k12d_corner (β : ℝ → ℂ) (ε₀ ε₁ t : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ ξ, k12dSym β ε₀ ε₁ t ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

/-- The coordinate reflection `x ↦ (±x₀, ±x₁)` (`true` = reflect). -/
def k12dRefl (b₀ b₁ : Bool) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 ↦
    if (if i = 0 then b₀ else b₁) then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

lemma k12dRefl_apply0 (b₀ b₁ : Bool) (x : Plane) : k12dRefl b₀ b₁ x 0 = k12dSgn b₀ * x 0 := by
  cases b₀ <;> simp [k12dRefl, k12dSgn, LinearIsometryEquiv.piLpCongrRight_apply]

lemma k12dRefl_apply1 (b₀ b₁ : Bool) (x : Plane) : k12dRefl b₀ b₁ x 1 = k12dSgn b₁ * x 1 := by
  cases b₁ <;> simp [k12dRefl, k12dSgn, LinearIsometryEquiv.piLpCongrRight_apply]

lemma k12dRefl_symm0 (b₀ b₁ : Bool) (η : Plane) :
    (k12dRefl b₀ b₁).symm η 0 = k12dSgn b₀ * η 0 := by
  have h := k12dRefl_apply0 b₀ b₁ ((k12dRefl b₀ b₁).symm η)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  cases b₀ <;> simp [k12dSgn] at h ⊢ <;> linarith

lemma k12dRefl_symm1 (b₀ b₁ : Bool) (η : Plane) :
    (k12dRefl b₀ b₁).symm η 1 = k12dSgn b₁ * η 1 := by
  have h := k12dRefl_apply1 b₀ b₁ ((k12dRefl b₀ b₁).symm η)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  cases b₁ <;> simp [k12dSgn] at h ⊢ <;> linarith

lemma k12d_dot (x ξ : Plane) : x 0 * ξ 0 + x 1 * ξ 1 = inner ℝ x ξ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

lemma k12d_dot_map (L : Plane ≃ₗᵢ[ℝ] Plane) (x ξ : Plane) :
    L x 0 * L ξ 0 + L x 1 * L ξ 1 = x 0 * ξ 0 + x 1 * ξ 1 := by
  rw [k12d_dot, k12d_dot, LinearIsometryEquiv.inner_map_map]

lemma k12d_fourier2_comp (L : Plane ≃ₗᵢ[ℝ] Plane) (f : Plane → ℂ) (ξ : Plane) :
    fourier2 (fun z ↦ f (L z)) ξ = fourier2 f (L ξ) := by
  unfold fourier2
  have hmp := L.measurePreserving
  rw [← hmp.integral_comp L.toHomeomorph.measurableEmbedding
    (fun w ↦ f w * character (-(w 0 * (L ξ) 0 + w 1 * (L ξ) 1)))]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [k12d_dot_map]

/-- Change of variables in a Fourier multiplier integral under a linear isometry. -/
lemma k12d_transport_integral (L : Plane ≃ₗᵢ[ℝ] Plane) (m : Plane → ℂ) (f : Plane → ℂ)
    (y : Plane) :
    ∫ ξ, m ξ * fourier2 (fun z ↦ f (L z)) ξ * character (y 0 * ξ 0 + y 1 * ξ 1) =
      ∫ η, m (L.symm η) * fourier2 f η * character (L y 0 * η 0 + L y 1 * η 1) := by
  have hmp := L.measurePreserving
  rw [← hmp.integral_comp L.toHomeomorph.measurableEmbedding
    (fun η ↦ m (L.symm η) * fourier2 f η * character (L y 0 * η 0 + L y 1 * η 1))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [k12d_fourier2_comp, LinearIsometryEquiv.symm_apply_apply, k12d_dot_map]

lemma k12d_bandEdge_neg (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (s τ ξ : ℝ) :
    bandEdge β s τ (-ξ) = -bandEdge β s (-τ) ξ := by
  unfold bandEdge
  have h1 : realSign (-ξ - τ) = -realSign (ξ - -τ) := by
    rw [show -ξ - τ = -(ξ - -τ) by ring]
    unfold realSign
    split_ifs <;> first | rfl | norm_num
    all_goals (exfalso; linarith)
  have h2 : β ((-ξ - τ) / s) = β ((ξ - -τ) / s) := by
    rw [show (-ξ - τ) / s = -((ξ - -τ) / s) by ring, hβ.2.1]
  rw [h1, h2]
  push_cast
  ring

lemma k12d_sym_refl (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (b₀ b₁ : Bool) (t : ℝ) (η : Plane) :
    k12dSym β 1 1 t ((k12dRefl b₀ b₁).symm η) = k12dSym β (k12dSgn b₀) (k12dSgn b₁) t η := by
  unfold k12dSym
  rw [k12dRefl_symm0, k12dRefl_symm1]
  cases b₀ <;> cases b₁ <;>
    simp only [k12dSgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      k12d_bandEdge_neg β hβ] <;> push_cast <;> ring

lemma k12d_corner_refl (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (b₀ b₁ : Bool) (t : ℝ) (f : Plane → ℂ)
    (x : Plane) :
    k12d_corner β 1 1 t (fun z ↦ f (k12dRefl b₀ b₁ z)) ((k12dRefl b₀ b₁).symm x) =
      k12d_corner β (k12dSgn b₀) (k12dSgn b₁) t f x := by
  unfold k12d_corner
  rw [k12d_transport_integral, LinearIsometryEquiv.apply_symm_apply]
  simp only [k12d_sym_refl β hβ]

lemma k12dSym_meas_bound (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (ε₀ ε₁ t : ℝ) :
    Measurable (k12dSym β ε₀ ε₁ t) ∧ ∃ M, ∀ ξ, ‖k12dSym β ε₀ ε₁ t ξ‖ ≤ M := by
  obtain ⟨hc, Mb, hMb⟩ := k12_beta_bound β hβ
  refine ⟨?_, ‖((ε₀ * ε₁ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) ^ 2‖ * (Real.pi * Mb) *
        (Real.pi * Mb), fun ξ ↦ ?_⟩
  · unfold k12dSym
    have h0 : Measurable fun ξ : Plane ↦ ξ 0 :=
      (by fun_prop : Continuous fun ξ : Plane ↦ ξ 0).measurable
    have h1 : Measurable fun ξ : Plane ↦ ξ 1 :=
      (by fun_prop : Continuous fun ξ : Plane ↦ ξ 1).measurable
    exact (measurable_const.mul ((k12_bandEdge_meas β hc _ _).comp h0)).mul
      ((k12_bandEdge_meas β hc _ _).comp h1)
  · unfold k12dSym
    rw [norm_mul, norm_mul]
    have hpm : 0 ≤ Real.pi * Mb := (norm_nonneg _).trans (k12_bandEdge_norm β Mb hMb 1 0 0)
    gcongr
    · exact k12_bandEdge_norm β Mb hMb _ _ _
    · exact k12_bandEdge_norm β Mb hMb _ _ _

lemma k12d_int (m : Plane → ℂ) (hm : Measurable m) (B : ℝ) (hB : ∀ ξ, ‖m ξ‖ ≤ B)
    (f : SchwartzMap Plane ℂ) (x : Plane) :
    Integrable (fun ξ ↦ m ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  rw [d06_fourier2_eq]
  refine Integrable.mono' (((𝓕 f : SchwartzMap Plane ℂ).integrable (μ := volume)).norm.const_mul B)
    ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · have hc : Continuous fun ξ : Plane ↦ character (x 0 * ξ 0 + x 1 * ξ 1) :=
      continuous_character.comp (by fun_prop)
    exact (hm.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable).mul
      hc.aestronglyMeasurable
  · rw [norm_mul, norm_character, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)

lemma k12d_cornerPartial_eq (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (t : ℝ) (f : SchwartzMap Plane ℂ)
    (x : Plane) :
    cornerPartial β t f x =
      (k12d_corner β (k12dSgn false) (k12dSgn false) t f x +
        k12d_corner β (k12dSgn false) (k12dSgn true) t f x) +
      (k12d_corner β (k12dSgn true) (k12dSgn false) t f x +
        k12d_corner β (k12dSgn true) (k12dSgn true) t f x) := by
  have hs : ∀ ξ, cornerSymbol β t ξ = (k12dSym β 1 1 t ξ + k12dSym β 1 (-1) t ξ) +
      (k12dSym β (-1) 1 t ξ + k12dSym β (-1) (-1) t ξ) := by
    intro ξ
    unfold cornerSymbol
    rw [Finset.sum_pair (by norm_num : (1:ℝ) ≠ -1), Finset.sum_pair (by norm_num : (1:ℝ) ≠ -1),
      Finset.sum_pair (by norm_num : (1:ℝ) ≠ -1)]
    rfl
  have hI : ∀ ε₀ ε₁ : ℝ, Integrable (fun ξ ↦ k12dSym β ε₀ ε₁ t ξ * fourier2 f ξ *
      character (x 0 * ξ 0 + x 1 * ξ 1)) := by
    intro ε₀ ε₁
    obtain ⟨hm, M, hM⟩ := k12dSym_meas_bound β hβ ε₀ ε₁ t
    exact k12d_int _ hm M hM f x
  unfold cornerPartial k12d_corner
  simp only [k12dSgn, Bool.false_eq_true, ↓reduceIte]
  simp only [hs, add_mul]
  refine (integral_add ((hI 1 1).add (hI 1 (-1))) ((hI (-1) 1).add (hI (-1) (-1)))).trans ?_
  congr 1
  · exact integral_add (hI 1 1) (hI 1 (-1))
  · exact integral_add (hI (-1) 1) (hI (-1) (-1))

/-- Pull-back of a split family statement by a linear isometry `L` of the plane: if every
    admissible `(F, f)` gives a split family `W f`, then `(F, f)` gives the split family
    `x ↦ W (f ∘ L) t (L⁻¹ x)` (apply the hypothesis to `(L⁻¹ F, f ∘ L)` and transport). -/
lemma k12d_split_iso (L : Plane ≃ₗᵢ[ℝ] Plane) {p : ℝ} {K : ℕ} {C₀ C₁ : ℝ}
    (W : (Plane → ℂ) → ℚ → Plane → ℝ≥0∞)
    (h : ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁ (W f))
    (F : Set Plane) (f : SchwartzMap Plane ℂ) (hF : MeasurableSet F)
    (hFfin : volume F < ∞) (hdom : dominated f F) (hF0 : 0 < volume F) (T : Finset ℚ)
    (hT : ∀ t ∈ T, 0 < t) :
    k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁
      (fun t x ↦ W (fun z ↦ f (L z)) t (L.symm x)) := by
  set f' : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.toContinuousLinearEquiv f with hf'
  have hf'a : (⇑f' : Plane → ℂ) = fun z ↦ f (L z) := rfl
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hvol : volume (L ⁻¹' F) = volume F := hmp.measure_preimage hF.nullMeasurableSet
  have hnf : eLpNorm f' (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume := by
    rw [hf'a]
    exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable hmp
  have hdom' : dominated f' (L ⁻¹' F) := fun z ↦ by
    rw [hf'a]; exact hdom (L z)
  have h' := h (L ⁻¹' F) f' (hF.preimage L.continuous.measurable) (hvol ▸ hFfin) hdom'
    (hvol ▸ hF0) T hT
  rw [hvol, hnf, hf'a] at h'
  exact k12d_split_transport L.symm h'

/-- One corner reduces to the `(1,1)` corner of the reflected input. -/
lemma k12d_corner_split {p : ℝ} (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (K : ℕ) (C₀ C₁ : ℝ)
    (h11 : ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁
        (fun t x ↦ ENNReal.ofReal ‖k12d_corner β 1 1 (t : ℝ) f x‖))
    (b₀ b₁ : Bool) (F : Set Plane) (f : SchwartzMap Plane ℂ) (hF : MeasurableSet F)
    (hFfin : volume F < ∞) (hdom : dominated f F) (hF0 : 0 < volume F) (T : Finset ℚ)
    (hT : ∀ t ∈ T, 0 < t) :
    k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁
      (fun t x ↦ ENNReal.ofReal ‖k12d_corner β (k12dSgn b₀) (k12dSgn b₁) (t : ℝ) f x‖) := by
  have h := k12d_split_iso (k12dRefl b₀ b₁)
    (fun g t x ↦ ENNReal.ofReal ‖k12d_corner β 1 1 (t : ℝ) g x‖) h11 F f hF hFfin hdom hF0 T hT
  refine k12d_split_mono (fun t _ ↦ ae_of_all _ fun x ↦ le_of_eq ?_) h
  simp only [k12d_corner_refl β hβ]

/-! ## The cone split of the `(1,1)` corner (`cone_partition_and_telescoping`) -/

/-- The normalized offset `(u - t^e) / 2^{eℓ}`, `ℓ = bandIndex t`. -/
def k12dV (e : ℕ) (t u : ℝ) : ℝ := (u - t ^ e) / pow2 ((e : ℤ) * bandIndex t)

/-- The `(1,1)`-corner product of annular pieces restricted to the index set `S`
    (indices shifted: `j = jk.1 + 1`, `k = jk.2 + 1`), horizontal edge at `t^{e₀}` on the
    band scale `2^{e₀ℓ}`, vertical edge at `t^{e₁}` on the scale `2^{e₁ℓ}`. -/
def k12d_coneSym (β : ℝ → ℂ) (S : ℕ → ℕ → Prop) (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ∑' jk : ℕ × ℕ,
    if S jk.1 jk.2 then qk β ((jk.1 : ℤ) + 1) (k12dV e₀ t (ξ 0)) *
      qk β ((jk.2 : ℤ) + 1) (k12dV e₁ t (ξ 1)) else 0

/-- The Fourier integral of a cone symbol. -/
def k12d_cone (β : ℝ → ℂ) (S : ℕ → ℕ → Prop) (e₀ e₁ : ℕ) (t : ℝ) (f : Plane → ℂ)
    (x : Plane) : ℂ :=
  ∫ ξ, k12d_coneSym β S e₀ e₁ t ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

/-- First cone `j ≤ k + 7`. -/
def k12dCone1 : ℕ → ℕ → Prop := fun j k ↦ j ≤ k + 7

/-- Second cone `k ≤ j + 7`. -/
def k12dCone2 : ℕ → ℕ → Prop := fun j k ↦ k ≤ j + 7

/-- Comparable scales `|j - k| ≤ 7`. -/
def k12dDiag : ℕ → ℕ → Prop := fun j k ↦ j ≤ k + 7 ∧ k ≤ j + 7

lemma k12e_qk_eq (β : ℝ → ℂ) (j : ℕ) (v : ℝ) :
    qk β ((j : ℤ) + 1) v =
      -(Real.pi : ℂ) * Complex.I * (realSign v : ℂ) * (β ((2:ℝ) ^ j * v) - β ((2:ℝ) ^ (j+1) * v)) := by
  unfold qk pow2
  have h1 : ((j : ℤ) + 1 - 1) = ((j : ℕ) : ℤ) := by ring
  have h2 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, zpow_natCast, zpow_natCast]

/-- Eventual vanishing of `q_{j+1}(v)`. -/
lemma k12e_qk_eventually_zero (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (v : ℝ) :
    ∃ N : ℕ, ∀ j, N ≤ j → qk β ((j : ℤ) + 1) v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, fun j _ ↦ by rw [k12e_qk_eq]; simp [realSign]⟩
  have hv' : 0 < |v| := abs_pos.2 hv
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((7/32) / |v|) (by norm_num : (1:ℝ) < 2)
  refine ⟨N, fun j hj ↦ ?_⟩
  have hNj : (2:ℝ) ^ N ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h7 : 7/32 ≤ (2:ℝ) ^ j * |v| := by
    rw [div_lt_iff₀ hv'] at hN; nlinarith
  have hA : 7/32 ≤ |(2:ℝ) ^ j * v| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ j)]; exact h7
  have hB : 7/32 ≤ |(2:ℝ) ^ (j+1) * v| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (j+1)), pow_succ]; nlinarith
  rw [k12e_qk_eq, k02_beta_zero hβ hA, k02_beta_zero hβ hB]; simp

/-- Telescoping of the annular pieces. -/
lemma k12e_qk_telescope (β : ℝ → ℂ) (v : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, qk β ((j : ℤ) + 1) v =
      -(Real.pi : ℂ) * Complex.I * (realSign v : ℂ) * (β v - β ((2:ℝ) ^ N * v)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, k12e_qk_eq]; ring

/-- `bandEdge` as the finite sum of annular pieces. -/
lemma k12e_bandEdge_sum (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (s τ ξ : ℝ) (hs : 0 < s) (N : ℕ)
    (hN : ∀ j, N ≤ j → qk β ((j : ℤ) + 1) ((ξ - τ) / s) = 0) :
    bandEdge β s τ ξ = ∑ j ∈ Finset.range N, qk β ((j : ℤ) + 1) ((ξ - τ) / s) := by
  set v := (ξ - τ) / s with hvdef
  have hsg : realSign v = realSign (ξ - τ) := by
    rw [hvdef, div_eq_inv_mul, k01_realSign_mul (inv_pos.2 hs)]
  unfold bandEdge
  rw [← hsg]
  rcases eq_or_ne v 0 with h0 | hv
  · rw [h0]
    simp only [realSign, lt_irrefl, ite_false, Complex.ofReal_zero, mul_zero, zero_mul]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [k12e_qk_eq]; simp [realSign]
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((7/32) / |v|) (by norm_num : (1:ℝ) < 2)
  have hv' : 0 < |v| := abs_pos.2 hv
  have hsum : ∑ j ∈ Finset.range (max N M), qk β ((j : ℤ) + 1) v =
      ∑ j ∈ Finset.range N, qk β ((j : ℤ) + 1) v := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _)) ?_).symm
    intro j _ hj
    exact hN j (by simpa using hj)
  have hbig : β ((2:ℝ) ^ (max N M) * v) = 0 := by
    apply k02_beta_zero hβ
    have : (2:ℝ) ^ M ≤ 2 ^ (max N M) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [div_lt_iff₀ hv'] at hM
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (max N M))]; nlinarith
  rw [← hsum, k12e_qk_telescope, hbig, sub_zero]

/-- A nonzero annular piece `q_{j+1}(v)` forces `5/64 < 2^j |v| < 7/32`. -/
lemma k12e_qk_ne_zero (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (j : ℕ) (v : ℝ)
    (h : qk β ((j : ℤ) + 1) v ≠ 0) : 5/64 < (2:ℝ) ^ j * |v| ∧ (2:ℝ) ^ j * |v| < 7/32 := by
  have hp : (0:ℝ) < 2 ^ j := by positivity
  rw [k12e_qk_eq] at h
  constructor
  · by_contra hc
    push Not at hc
    apply h
    rw [k02_beta_one hβ (w := (2:ℝ) ^ j * v), k02_beta_one hβ (w := (2:ℝ) ^ (j+1) * v)]
    · simp
    · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (j+1)), pow_succ]; nlinarith
    · rw [abs_mul, abs_of_pos hp]; nlinarith [abs_nonneg v]
  · by_contra hc
    push Not at hc
    apply h
    rw [k02_beta_zero hβ (w := (2:ℝ) ^ j * v), k02_beta_zero hβ (w := (2:ℝ) ^ (j+1) * v)]
    · simp
    · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (j+1)), pow_succ]; nlinarith [abs_nonneg v]
    · rw [abs_mul, abs_of_pos hp]; exact hc

/-- Two nonzero annular pieces at the same point have adjacent indices. -/
lemma k12e_qk_adjacent (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (j j' : ℕ) (v : ℝ)
    (h : qk β ((j : ℤ) + 1) v ≠ 0) (h' : qk β ((j' : ℤ) + 1) v ≠ 0) : j' ≤ j + 1 := by
  obtain ⟨h1, _⟩ := k12e_qk_ne_zero β hβ j v h
  obtain ⟨_, h2⟩ := k12e_qk_ne_zero β hβ j' v h'
  have hlt : (2:ℝ) ^ j' < 2 ^ (j + 2) := by
    have hv : 0 < |v| := by
      by_contra hc; push Not at hc
      have : |v| = 0 := le_antisymm hc (abs_nonneg v)
      rw [this] at h1; linarith
    have : (2:ℝ) ^ j' * |v| < 2 ^ (j+2) * |v| := by
      rw [pow_add]; nlinarith
    exact lt_of_mul_lt_mul_right this hv.le
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 hlt
  omega

lemma k12e_qk_norm (β : ℝ → ℂ) (Mb : ℝ) (hMb : ∀ u, ‖β u‖ ≤ Mb) (k : ℤ) (v : ℝ) :
    ‖qk β k v‖ ≤ Real.pi * (2 * Mb) := by
  unfold qk
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h1 := k12_realSign_abs v
  have h2 : ‖β (pow2 (k-1) * v) - β (pow2 k * v)‖ ≤ 2 * Mb := by
    calc _ ≤ ‖β (pow2 (k-1) * v)‖ + ‖β (pow2 k * v)‖ := norm_sub_le _ _
      _ ≤ Mb + Mb := add_le_add (hMb _) (hMb _)
      _ = 2 * Mb := by ring
  calc Real.pi * 1 * |realSign v| * ‖β (pow2 (k-1) * v) - β (pow2 k * v)‖
      ≤ Real.pi * 1 * 1 * (2 * Mb) := by gcongr
    _ = Real.pi * (2 * Mb) := by ring

/-- At most two annular pieces contribute: uniform `ℓ¹` bound. -/
lemma k12e_sum_norm_le (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (Mb : ℝ) (hMb : ∀ u, ‖β u‖ ≤ Mb)
    (A : Finset ℕ) (v : ℝ) :
    ∑ j ∈ A, ‖qk β ((j : ℤ) + 1) v‖ ≤ 2 * (Real.pi * (2 * Mb)) := by
  set s := A.filter (fun j : ℕ ↦ qk β ((j : ℤ) + 1) v ≠ 0) with hs
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  have e : ∑ j ∈ A, ‖qk β ((j : ℤ) + 1) v‖ = ∑ j ∈ s, ‖qk β ((j : ℤ) + 1) v‖ := by
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, norm_zero]
  have hcard : s.card ≤ 2 := by
    rcases s.eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp
    have hsub : s ⊆ Finset.Icc (s.min' hne) (s.min' hne + 1) := by
      intro j hj
      rw [Finset.mem_Icc]
      refine ⟨s.min'_le j hj, ?_⟩
      have hm := (Finset.mem_filter.1 (s.min'_mem hne)).2
      exact k12e_qk_adjacent β hβ _ j v hm (Finset.mem_filter.1 hj).2
    calc s.card ≤ (Finset.Icc (s.min' hne) (s.min' hne + 1)).card := Finset.card_le_card hsub
      _ = 2 := by rw [Nat.card_Icc]; omega
  rw [e]
  calc ∑ j ∈ s, ‖qk β ((j : ℤ) + 1) v‖ ≤ s.card • (Real.pi * (2 * Mb)) :=
        Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ k12e_qk_norm β Mb hMb _ v
    _ = (s.card : ℝ) * (Real.pi * (2 * Mb)) := by rw [nsmul_eq_mul]
    _ ≤ 2 * (Real.pi * (2 * Mb)) := by
        have h1 : (s.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        have h2 : 0 ≤ Real.pi * (2 * Mb) := by positivity
        exact mul_le_mul_of_nonneg_right h1 h2

/-- A double series with eventually vanishing factors is a finite sum. -/
lemma k12e_tsum_fin (a b : ℕ → ℂ) (S : ℕ → ℕ → Prop) (N : ℕ) (ha : ∀ j, N ≤ j → a j = 0)
    (hb : ∀ j, N ≤ j → b j = 0) :
    (∑' jk : ℕ × ℕ, if S jk.1 jk.2 then a jk.1 * b jk.2 else 0) =
      ∑ jk ∈ Finset.range N ×ˢ Finset.range N, if S jk.1 jk.2 then a jk.1 * b jk.2 else 0 := by
  refine tsum_eq_sum fun jk hjk ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hjk
  rcases hjk with h | h
  · simp [ha _ h]
  · simp [hb _ h]

lemma k12e_qk_meas (β : ℝ → ℂ) (hc : Continuous β) (k : ℤ) : Measurable (qk β k) := by
  unfold qk
  have h1 : Measurable fun v : ℝ ↦ (realSign v : ℂ) :=
    Complex.measurable_ofReal.comp k12_realSign_mono.measurable
  have h2 : Measurable fun v : ℝ ↦ β (pow2 (k-1) * v) - β (pow2 k * v) :=
    ((hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))).measurable
  exact (measurable_const.mul h1).mul h2

/-- Cone symbols are measurable and uniformly bounded (finite overlap of the annular pieces
    `q_j`: at a fixed point at most three `j` and three `k` contribute, each term bounded by
    `(2π‖β‖_∞)²`).  Elementary (support properties of the cutoff `β`). -/
theorem k12d_coneSym_meas_bound (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ B : ℝ, ∀ (S : ℕ → ℕ → Prop) (e₀ e₁ : ℕ) (t : ℝ),
      Measurable (k12d_coneSym β S e₀ e₁ t) ∧ ∀ ξ, ‖k12d_coneSym β S e₀ e₁ t ξ‖ ≤ B := by
  obtain ⟨hc, Mb, hMb⟩ := k12_beta_bound β hβ
  set c : ℂ := 1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 with hcdef
  set Q : ℝ := 2 * (Real.pi * (2 * Mb)) with hQ
  refine ⟨‖c‖ * (Q * Q), fun S e₀ e₁ t ↦ ?_⟩
  -- pointwise finite truncation
  have hfin : ∀ ξ : Plane, ∃ N : ℕ, ∀ n, N ≤ n → k12d_coneSym β S e₀ e₁ t ξ =
      c * ∑ jk ∈ Finset.range n ×ˢ Finset.range n, if S jk.1 jk.2 then
        qk β ((jk.1 : ℤ) + 1) (k12dV e₀ t (ξ 0)) * qk β ((jk.2 : ℤ) + 1) (k12dV e₁ t (ξ 1))
        else 0 := by
    intro ξ
    obtain ⟨N₁, h₁⟩ := k12e_qk_eventually_zero β hβ (k12dV e₀ t (ξ 0))
    obtain ⟨N₂, h₂⟩ := k12e_qk_eventually_zero β hβ (k12dV e₁ t (ξ 1))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    unfold k12d_coneSym
    rw [k12e_tsum_fin (fun j ↦ qk β ((j : ℤ) + 1) (k12dV e₀ t (ξ 0)))
      (fun j ↦ qk β ((j : ℤ) + 1) (k12dV e₁ t (ξ 1))) S n
      (fun j hj ↦ h₁ j (by omega)) (fun j hj ↦ h₂ j (by omega))]
  refine ⟨?_, fun ξ ↦ ?_⟩
  · have hv : ∀ e : ℕ, ∀ i : Fin 2, Measurable fun ξ : Plane ↦ k12dV e t (ξ i) := by
      intro e i
      unfold k12dV
      exact (by fun_prop : Continuous fun ξ : Plane ↦ (ξ i - t ^ e) / pow2 ((e : ℤ) * bandIndex t)).measurable
    refine measurable_of_tendsto_metrizable (f := fun n ξ ↦ c * ∑ jk ∈ Finset.range n ×ˢ
      Finset.range n, if S jk.1 jk.2 then qk β ((jk.1 : ℤ) + 1) (k12dV e₀ t (ξ 0)) *
        qk β ((jk.2 : ℤ) + 1) (k12dV e₁ t (ξ 1)) else 0) (fun n ↦ ?_) ?_
    · refine measurable_const.mul (Finset.measurable_sum _ fun jk _ ↦ ?_)
      by_cases h : S jk.1 jk.2
      · simp only [h, ite_true]
        exact ((k12e_qk_meas β hc _).comp (hv e₀ 0)).mul ((k12e_qk_meas β hc _).comp (hv e₁ 1))
      · simp only [h, ite_false]; exact measurable_const
    · refine tendsto_pi_nhds.2 fun ξ ↦ ?_
      obtain ⟨N, hN⟩ := hfin ξ
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ (hN n hn).symm
  · obtain ⟨N, hN⟩ := hfin ξ
    rw [hN N le_rfl, norm_mul]
    gcongr
    calc _ ≤ ∑ jk ∈ (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)),
          ‖qk β ((jk.1 : ℤ) + 1) (k12dV e₀ t (ξ 0))‖ * ‖qk β ((jk.2 : ℤ) + 1) (k12dV e₁ t (ξ 1))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun jk _ ↦ ?_)
          split_ifs
          · rw [norm_mul]
          · rw [norm_zero]; positivity
      _ = (∑ j ∈ Finset.range N, ‖qk β ((j : ℤ) + 1) (k12dV e₀ t (ξ 0))‖) *
          (∑ k ∈ Finset.range N, ‖qk β ((k : ℤ) + 1) (k12dV e₁ t (ξ 1))‖) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ Q * Q := by
          have hQ0 : 0 ≤ Q := by rw [hQ]; have := (norm_nonneg _).trans (hMb 0); positivity
          exact mul_le_mul (k12e_sum_norm_le β hβ Mb hMb _ _) (k12e_sum_norm_le β hβ Mb hMb _ _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hQ0

/-- `cone_partition_and_telescoping` at the symbol level: with `v = (ξ-τ)/s`, `bandEdge β s τ ξ = -πi sgn(v) β(v) =
    ∑_{j≥1} q_j(v)` (a finite sum at each point; at `v = 0` both sides vanish), and the
    product of the two series splits by the cone partition
    `1 = [j ≤ k+7] + [k ≤ j+7] - [|j-k| ≤ 7]`.  Elementary. -/
theorem k12d_corner_cone_identity (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (t : ℝ) (ξ : Plane) :
    k12dSym β 1 1 t ξ = k12d_coneSym β k12dCone1 1 2 t ξ + k12d_coneSym β k12dCone2 1 2 t ξ -
      k12d_coneSym β k12dDiag 1 2 t ξ := by
  set v₀ := k12dV 1 t (ξ 0) with hv₀
  set v₁ := k12dV 2 t (ξ 1) with hv₁
  set a : ℕ → ℂ := fun j ↦ qk β ((j : ℤ) + 1) v₀ with ha
  set b : ℕ → ℂ := fun j ↦ qk β ((j : ℤ) + 1) v₁ with hb
  obtain ⟨N₁, h₁⟩ := k12e_qk_eventually_zero β hβ v₀
  obtain ⟨N₂, h₂⟩ := k12e_qk_eventually_zero β hβ v₁
  set N := max N₁ N₂
  have hA : ∀ j, N ≤ j → a j = 0 := fun j hj ↦ h₁ j (by omega)
  have hB : ∀ j, N ≤ j → b j = 0 := fun j hj ↦ h₂ j (by omega)
  have e0 : (ξ 0 - 1 * t) / pow2 (bandIndex t) = v₀ := by
    rw [hv₀]; unfold k12dV; simp
  have e1 : (ξ 1 - 1 * t ^ 2) / pow2 (2 * bandIndex t) = v₁ := by
    rw [hv₁]; unfold k12dV; push_cast; ring_nf
  have hE0 : bandEdge β (pow2 (bandIndex t)) (1 * t) (ξ 0) = ∑ j ∈ Finset.range N, a j := by
    rw [k12e_bandEdge_sum β hβ _ _ _ (by unfold pow2; positivity) N (by rw [e0]; exact hA), e0]
  have hE1 : bandEdge β (pow2 (2 * bandIndex t)) (1 * t ^ 2) (ξ 1) =
      ∑ j ∈ Finset.range N, b j := by
    rw [k12e_bandEdge_sum β hβ _ _ _ (by unfold pow2; positivity) N (by rw [e1]; exact hB), e1]
  have hC : ∀ S : ℕ → ℕ → Prop, k12d_coneSym β S 1 2 t ξ =
      1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 *
        ∑ jk ∈ Finset.range N ×ˢ Finset.range N, if S jk.1 jk.2 then a jk.1 * b jk.2 else 0 := by
    intro S
    unfold k12d_coneSym
    rw [← k12e_tsum_fin a b S N hA hB]
  unfold k12dSym
  rw [hE0, hE1, hC, hC, hC, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hpt : ∀ jk : ℕ × ℕ, ((if k12dCone1 jk.1 jk.2 then a jk.1 * b jk.2 else 0) +
      (if k12dCone2 jk.1 jk.2 then a jk.1 * b jk.2 else 0) -
      (if k12dDiag jk.1 jk.2 then a jk.1 * b jk.2 else 0)) = a jk.1 * b jk.2 := by
    intro jk
    simp only [k12dCone1, k12dCone2, k12dDiag]
    by_cases h1 : jk.1 ≤ jk.2 + 7 <;> by_cases h2 : jk.2 ≤ jk.1 + 7 <;> simp [h1, h2]
    omega
  simp only [hpt]
  rw [Finset.sum_product, ← Finset.sum_mul_sum]
  push_cast
  ring

/-- The annular profile `A₀(z) = -πi sgn z (β(z/2) - β(z))`, so that `q_j(v) = A₀(2^j v)`. -/
def k12g_A (β : ℝ → ℂ) (z : ℝ) : ℂ :=
  -(Real.pi : ℂ) * Complex.I * ((realSign z : ℂ) * (β (z / 2) - β z))

lemma k12g_A_small {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {z : ℝ} (hz : |z| ≤ 5/32) :
    β (z / 2) - β z = 0 := by
  have h1 : |z / 2| ≤ 5/32 := by rw [abs_div, abs_two]; linarith [abs_nonneg z]
  rw [k02_beta_one hβ h1, k02_beta_one hβ hz]; ring

lemma k12g_A_large {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {z : ℝ} (hz : 7/16 ≤ |z|) :
    β (z / 2) - β z = 0 := by
  have h1 : 7/32 ≤ |z / 2| := by rw [abs_div, abs_two]; linarith
  rw [k02_beta_zero hβ h1, k02_beta_zero hβ (by linarith)]; ring

lemma k12g_A_smooth {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (n : ℕ) : ContDiff ℝ n (k12g_A β) := by
  have hf : ContDiff ℝ n (fun z : ℝ ↦ β (z / 2) - β z) :=
    ((hβ.1 n).comp (contDiff_id.div_const 2)).sub (hβ.1 n)
  have h := k01_sign_mul_contDiff hf (δ := 5/32) (by norm_num)
    (fun v hv ↦ k12g_A_small hβ hv.le)
  exact contDiff_const.mul h

lemma k12g_A_hcs {β : ℝ → ℂ} (hβ : IsK01Cutoff β) : HasCompactSupport (k12g_A β) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun v hv ↦ ?_
  have : 7/16 ≤ |v| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv | hv
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  unfold k12g_A; rw [k12g_A_large hβ this]; simp

lemma k12g_A_supp {β : ℝ → ℂ} (hβ : IsK01Cutoff β) :
    tsupport (k12g_A β) ⊆ {ξ : ℝ | 5/32 ≤ |ξ| ∧ |ξ| ≤ 1/2} := by
  refine closure_minimal (fun v hv ↦ ?_) ?_
  · rw [Function.mem_support] at hv
    refine ⟨?_, ?_⟩
    · by_contra h
      apply hv; unfold k12g_A; rw [k12g_A_small hβ (not_le.1 h).le]; simp
    · by_contra h
      apply hv; unfold k12g_A; rw [k12g_A_large hβ (by linarith [not_le.1 h])]; simp
  · exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)

/-- A Schwartz function with `ψ̂ = A₀`; it is annular. -/
lemma k12g_psi (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ ψ : SchwartzMap ℝ ℂ, Annular ψ ∧ ∀ u, fourier1 ψ u = k12g_A β u := by
  set θs : SchwartzMap ℝ ℂ :=
    (k12g_A_hcs hβ).toSchwartzMap (contDiff_infty.mpr (k12g_A_smooth hβ)) with hθ
  have hθs : (θs : ℝ → ℂ) = k12g_A β := rfl
  set ψ : SchwartzMap ℝ ℂ := 𝓕⁻ θs
  have e : ∀ u, fourier1 ψ u = k12g_A β u := by
    intro u
    rw [l03_fourier1_eq, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, hθs]
  refine ⟨ψ, ⟨5/32, 1/2, by norm_num, by norm_num, ?_⟩, e⟩
  have : fourier1 ψ = k12g_A β := funext e
  rw [this]; exact k12g_A_supp hβ

lemma k12g_pow2_nat (j : ℕ) : pow2 (j : ℤ) = (2:ℝ) ^ j := by
  unfold pow2; rw [zpow_natCast]

lemma k12g_A_qk (β : ℝ → ℂ) (j : ℕ) (v : ℝ) :
    k12g_A β ((2:ℝ) ^ (j + 1) * v) = qk β ((j : ℤ) + 1) v := by
  unfold k12g_A qk
  have h1 : pow2 ((j:ℤ) + 1 - 1) = (2:ℝ) ^ j := by
    rw [show (j:ℤ) + 1 - 1 = ((j : ℕ) : ℤ) by ring, k12g_pow2_nat]
  have h2 : pow2 ((j:ℤ) + 1) = (2:ℝ) ^ (j + 1) := by
    rw [show (j:ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, k12g_pow2_nat]
  rw [k01_realSign_mul (by positivity), h1, h2,
    show (2:ℝ) ^ (j + 1) * v / 2 = 2 ^ j * v by rw [pow_succ]; ring]
  ring

lemma k12g_diag_iff (j k : ℕ) : |(j:ℤ) - (k:ℤ)| ≤ 7 ↔ k12dDiag j k := by
  unfold k12dDiag; rw [abs_le]; omega

lemma k12g_d03S (β : ℝ → ℂ) (ψ : SchwartzMap ℝ ℂ) (hψ : ∀ u, fourier1 ψ u = k12g_A β u)
    (p : ℕ × ℕ) (a b : ℝ) :
    d03S ψ p (point a b) =
      if k12dDiag p.1 p.2 then qk β ((p.1:ℤ) + 1) a * qk β ((p.2:ℤ) + 1) b else 0 := by
  unfold d03S
  simp only [hψ, d03_point0, d03_point1, k12g_A_qk]
  by_cases h : k12dDiag p.1 p.2
  · rw [ite_eq_left ((k12g_diag_iff _ _).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h ((k12g_diag_iff _ _).1 h')), ite_eq_right h]

lemma k12g_W {t : ℝ} (ζ : Plane) :
    pow2 (-bandIndex t) * ζ 0 - t / pow2 (bandIndex t) = k12dV 1 t (ζ 0) ∧
      pow2 (2 * -bandIndex t) * ζ 1 - (t / pow2 (bandIndex t)) ^ 2 = k12dV 2 t (ζ 1) := by
  have hL := pow2_pos (bandIndex t)
  have e1 : pow2 (-bandIndex t) = (pow2 (bandIndex t))⁻¹ := (w09_pow2_inv _).symm
  have e2 : pow2 (2 * -bandIndex t) = (pow2 (bandIndex t) ^ 2)⁻¹ := by
    rw [← k02_pow2_two, w09_pow2_inv]; congr 1; ring
  unfold k12dV
  rw [e1, e2]
  refine ⟨?_, ?_⟩
  · simp only [Nat.cast_one, one_mul, pow_one]
    field_simp
  · rw [show ((2:ℕ):ℤ) * bandIndex t = 2 * bandIndex t by norm_num, k02_pow2_two]
    field_simp

lemma k12g_pd0 (ℓ : ℤ) (u : Plane) : (parabolicDilation ℓ u) 0 = pow2 ℓ * u 0 := by
  simp [parabolicDilation]

lemma k12g_pd1 (ℓ : ℤ) (u : Plane) : (parabolicDilation ℓ u) 1 = pow2 (2 * ℓ) * u 1 := by
  simp [parabolicDilation]

lemma k12g_fourierT (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (w : Plane) :
    ∫ y, d03T ψ p y * character (-(y 0 * w 0 + y 1 * w 1)) = d03S ψ p w := by
  rw [← d03_fourier_T, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← d03_char_eq, Diagonal.z01_inner, mul_comm]

lemma k12g_fourier1_cont (ψ : SchwartzMap ℝ ℂ) : Continuous (fourier1 ψ) := by
  have h : fourier1 ψ = 𝓕 (⇑ψ) := funext (l03_fourier1_eq ψ)
  rw [h, ← SchwartzMap.fourier_coe]; exact (𝓕 ψ).continuous

lemma k12g_d03S_cont (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) : Continuous (d03S ψ p) := by
  have hc := k12g_fourier1_cont ψ
  unfold d03S
  split_ifs
  · exact (hc.comp (continuous_const.mul (by fun_prop))).mul
      (hc.comp (continuous_const.mul (by fun_prop)))
  · exact continuous_const

lemma k12g_point_cont {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun ζ ↦ point (f ζ) (g ζ)) := by
  unfold point; exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- One `(j,k)` term: the kernel side equals the multiplier side (Fourier inversion of `G` and
    Fubini; no change of variables is needed since the parabolic dilation is diagonal). -/
lemma k12g_term (ψ : SchwartzMap ℝ ℂ) (p : ℕ × ℕ) (G : SchwartzMap Plane ℂ) (ℓ : ℤ) (s : ℝ)
    (x : Plane) :
    ∫ y, d03T ψ p y * character (s * y 0 + s ^ 2 * y 1) *
        G (parabolicDilation (-ℓ) (parabolicDilation ℓ x - y)) =
      ∫ ζ, d03S ψ p (point (pow2 (-ℓ) * ζ 0 - s) (pow2 (2 * -ℓ) * ζ 1 - s ^ 2)) *
        fourier2 G ζ * character (x 0 * ζ 0 + x 1 * ζ 1) := by
  set H : Plane → Plane → ℂ := fun y ζ ↦ d03T ψ p y *
      character (-(y 0 * (pow2 (-ℓ) * ζ 0 - s) + y 1 * (pow2 (2 * -ℓ) * ζ 1 - s ^ 2))) *
      (fourier2 G ζ * character (x 0 * ζ 0 + x 1 * ζ 1)) with hH
  have h1 : pow2 (-ℓ) * pow2 ℓ = 1 := by rw [w09_pow2_mul]; simp [pow2]
  have h2 : pow2 (2 * -ℓ) * pow2 (2 * ℓ) = 1 := by rw [w09_pow2_mul]; simp [pow2]
  have hL : ∀ y, d03T ψ p y * character (s * y 0 + s ^ 2 * y 1) *
        G (parabolicDilation (-ℓ) (parabolicDilation ℓ x - y)) = ∫ ζ, H y ζ := by
    intro y
    rw [← k02_inv2 G, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [hH]
    rw [k12g_pd0, k12g_pd1, PiLp.sub_apply, PiLp.sub_apply, k12g_pd0, k12g_pd1]
    have key : character (s * y 0 + s ^ 2 * y 1) *
        character (pow2 (-ℓ) * (pow2 ℓ * x 0 - y 0) * ζ 0 +
          pow2 (2 * -ℓ) * (pow2 (2 * ℓ) * x 1 - y 1) * ζ 1) =
        character (-(y 0 * (pow2 (-ℓ) * ζ 0 - s) + y 1 * (pow2 (2 * -ℓ) * ζ 1 - s ^ 2))) *
          character (x 0 * ζ 0 + x 1 * ζ 1) := by
      rw [← character_add, ← character_add]
      congr 1
      linear_combination (x 0 * ζ 0) * h1 + (x 1 * ζ 1) * h2
    linear_combination (d03T ψ p y * fourier2 G ζ) * key
  have hR : ∀ ζ, d03S ψ p (point (pow2 (-ℓ) * ζ 0 - s) (pow2 (2 * -ℓ) * ζ 1 - s ^ 2)) *
      fourier2 G ζ * character (x 0 * ζ 0 + x 1 * ζ 1) = ∫ y, H y ζ := by
    intro ζ
    simp only [hH]
    rw [integral_mul_const, ← k12g_fourierT, mul_assoc]
    simp only [d03_point0, d03_point1]
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine Integrable.mono' ((d03_T_int ψ p).norm.mul_prod (k02_k11_fourier2_int G).norm) ?_
      (ae_of_all _ fun q ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc := continuous_character
      have hT := d03_T_cont ψ p
      have hF := k02_k11_fourier2_cont G
      show Continuous fun q : Plane × Plane ↦ H q.1 q.2
      simp only [hH]
      fun_prop
    · show ‖H q.1 q.2‖ ≤ ‖d03T ψ p q.1‖ * ‖fourier2 G q.2‖
      simp only [hH, norm_mul, norm_character, mul_one]
      exact le_rfl
  rw [integral_congr_ae (ae_of_all _ hL), integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ fun ζ ↦ (hR ζ).symm)

/-- The modulated diagonal operator applied to the parabolically rescaled `G` is the Fourier
    multiplier with the rescaled, translated diagonal symbol. -/
lemma k12g_key (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ) (G : SchwartzMap Plane ℂ) (ℓ : ℤ) (s : ℝ)
    (x : Plane) :
    ∫ y, diagonalKernel ψ y * character (s * y 0 + s ^ 2 * y 1) *
        G (parabolicDilation (-ℓ) (parabolicDilation ℓ x - y)) =
      ∫ ζ, (∑' p, d03S ψ p (point (pow2 (-ℓ) * ζ 0 - s) (pow2 (2 * -ℓ) * ζ 1 - s ^ 2))) *
        fourier2 G ζ * character (x 0 * ζ 0 + x 1 * ζ 1) := by
  set g : Plane → ℂ := fun y ↦ G (parabolicDilation (-ℓ) (parabolicDilation ℓ x - y)) with hg
  have hG' : Integrable (fun u ↦ G (parabolicDilation (-ℓ) u)) := by
    refine ⟨(G.continuous.comp (Diagonal.z04_dil_cont _)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h := Diagonal.z04_cov (-ℓ) (fun v ↦ ‖G v‖ₑ)
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.integrable.2
  have hgi : Integrable g := hG'.comp_sub_left (parabolicDilation ℓ x)
  have hgc : Continuous g :=
    G.continuous.comp ((Diagonal.z04_dil_cont (-ℓ)).comp (continuous_const.sub continuous_id))
  have hc := continuous_character
  obtain ⟨A, hA, hA0, -⟩ := d03_decay01 ψ
  set cT : ℕ × ℕ → ℝ := fun p ↦ A ^ 2 * ((1/2:ℝ) ^ p.1 * (1/2:ℝ) ^ p.2) with hcT
  -- the kernel side
  set F : ℕ × ℕ → Plane → ℂ := fun p y ↦ d03T ψ p y * character (s * y 0 + s ^ 2 * y 1) * g y
    with hF
  have hFb : ∀ p y, ‖F p y‖ ≤ cT p * ‖g y‖ := by
    intro p y
    simp only [hF, norm_mul, norm_character, mul_one]
    exact mul_le_mul_of_nonneg_right (d03_T_unif ψ A hA hA0 p y) (norm_nonneg _)
  have hFint : ∀ p, Integrable (F p) := by
    intro p
    refine (hgi.norm.const_mul (cT p)).mono' ?_ (ae_of_all _ (hFb p))
    have hT := d03_T_cont ψ p
    exact (by fun_prop : Continuous (F p)).aestronglyMeasurable
  have hFsum : Summable (fun p ↦ ∫ y, ‖F p y‖) := by
    refine Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((d03_geom_summable.mul_left (A ^ 2)).mul_right (∫ y, ‖g y‖))
    rw [← integral_const_mul]
    exact integral_mono (hFint p).norm (hgi.norm.const_mul _) (hFb p)
  have hLsum := integral_tsum_of_summable_integral_norm hFint hFsum
  -- the multiplier side
  obtain ⟨Cb, hCb0, hCb⟩ := d03_band_sum ψ hψ
  set W : Plane → Plane := fun ζ ↦ point (pow2 (-ℓ) * ζ 0 - s) (pow2 (2 * -ℓ) * ζ 1 - s ^ 2)
    with hW
  have hWc : Continuous W := k12g_point_cont (by fun_prop) (by fun_prop)
  have hFG := k02_k11_fourier2_cont G
  set E : ℕ × ℕ → Plane → ℂ := fun p ζ ↦ d03S ψ p (W ζ) * fourier2 G ζ *
      character (x 0 * ζ 0 + x 1 * ζ 1) with hE
  have hEc : ∀ p, Continuous (E p) := by
    intro p
    have := (k12g_d03S_cont ψ p).comp hWc
    exact (this.mul hFG).mul (hc.comp (by fun_prop))
  set M := ∫ y, ‖ψ y‖ with hMdef
  have hEb : ∀ p ζ, ‖E p ζ‖ ≤ M ^ 2 * ‖fourier2 G ζ‖ := by
    intro p ζ
    simp only [hE, norm_mul, norm_character, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold d03S
    split_ifs
    · rw [norm_mul, sq]
      exact mul_le_mul (d03_fourier_bound ψ _) (d03_fourier_bound ψ _) (norm_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hEint : ∀ p, Integrable (E p) := fun p ↦
    ((k02_k11_fourier2_int G).norm.const_mul (M ^ 2)).mono' (hEc p).aestronglyMeasurable
      (ae_of_all _ (hEb p))
  have hEsum : Summable (fun p ↦ ∫ ζ, ‖E p ζ‖) := by
    refine summable_of_sum_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (c := Cb ^ 2 * ∫ ζ, ‖fourier2 G ζ‖) fun u ↦ ?_
    rw [← integral_finsetSum _ fun p _ ↦ (hEint p).norm, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun p _ ↦ (hEint p).norm)
      ((k02_k11_fourier2_int G).norm.const_mul _) fun ζ ↦ ?_
    simp only [hE, norm_mul, norm_character, mul_one]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (d03_S_partial ψ Cb hCb (W ζ) u) (norm_nonneg _)
  have hRsum := integral_tsum_of_summable_integral_norm hEint hEsum
  calc ∫ y, diagonalKernel ψ y * character (s * y 0 + s ^ 2 * y 1) * g y
      = ∫ y, ∑' p, F p y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [hF, d03_kernel_eq]
        rw [tsum_mul_right, tsum_mul_right]
    _ = ∑' p, ∫ y, F p y := hLsum.symm
    _ = ∑' p, ∫ ζ, E p ζ := by
        congr 1; funext p
        exact k12g_term ψ p G ℓ s x
    _ = ∫ ζ, ∑' p, E p ζ := hRsum
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
        simp only [hE]
        rw [tsum_mul_right, tsum_mul_right]

lemma k12g_cone_eq (β : ℝ → ℂ) (ψ : SchwartzMap ℝ ℂ) (hψ : Annular ψ)
    (hψA : ∀ u, fourier1 ψ u = k12g_A β u) (G : SchwartzMap Plane ℂ) {t : ℝ} (_ht : 0 < t)
    (x : Plane) :
    k12d_cone β k12dDiag 1 2 t G x = 1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 *
      ∫ y, diagonalKernel ψ y * character ((t / pow2 (bandIndex t)) * y 0 +
        (t / pow2 (bandIndex t)) ^ 2 * y 1) *
        G (parabolicDilation (-bandIndex t) (parabolicDilation (bandIndex t) x - y)) := by
  rw [k12g_key ψ hψ G (bandIndex t) (t / pow2 (bandIndex t)) x, ← integral_const_mul]
  unfold k12d_cone
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  unfold k12d_coneSym
  have e : ∀ q : ℕ × ℕ, d03S ψ q (point (pow2 (-bandIndex t) * ζ 0 - t / pow2 (bandIndex t))
      (pow2 (2 * -bandIndex t) * ζ 1 - (t / pow2 (bandIndex t)) ^ 2)) =
      if k12dDiag q.1 q.2 then qk β ((q.1 : ℤ) + 1) (k12dV 1 t (ζ 0)) *
        qk β ((q.2 : ℤ) + 1) (k12dV 2 t (ζ 1)) else 0 := by
    intro q
    rw [k12g_d03S β ψ hψA, (k12g_W (t := t) ζ).1, (k12g_W (t := t) ζ).2]
  simp only [e]
  ring

lemma k12g_qk_zero {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {v : ℝ} (hv : 7/32 ≤ |v|) (j : ℕ) :
    qk β ((j : ℤ) + 1) v = 0 := by
  unfold qk
  have h1 : pow2 ((j:ℤ) + 1 - 1) = (2:ℝ) ^ j := by
    rw [show (j:ℤ) + 1 - 1 = ((j : ℕ) : ℤ) by ring, k12g_pow2_nat]
  have h2 : pow2 ((j:ℤ) + 1) = (2:ℝ) ^ (j + 1) := by
    rw [show (j:ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, k12g_pow2_nat]
  have a : ∀ m : ℕ, 7/32 ≤ |(2:ℝ) ^ m * v| := fun m ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact hv.trans (le_mul_of_one_le_left (abs_nonneg v) (one_le_pow₀ (by norm_num)))
  rw [h1, h2, k02_beta_zero hβ (a j), k02_beta_zero hβ (a (j + 1))]; ring

lemma k12g_coneSym_zero {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {t : ℝ} {ζ : Plane}
    (h : 7/32 ≤ |k12dV 1 t (ζ 0)| ∨ 7/32 ≤ |k12dV 2 t (ζ 1)|) :
    k12d_coneSym β k12dDiag 1 2 t ζ = 0 := by
  unfold k12d_coneSym
  have e : ∀ q : ℕ × ℕ, (if k12dDiag q.1 q.2 then qk β ((q.1 : ℤ) + 1) (k12dV 1 t (ζ 0)) *
      qk β ((q.2 : ℤ) + 1) (k12dV 2 t (ζ 1)) else 0) = 0 := by
    intro q
    split_ifs
    · rcases h with h | h
      · rw [k12g_qk_zero hβ h, zero_mul]
      · rw [k12g_qk_zero hβ h, mul_zero]
    · rfl
  simp only [e, tsum_zero, mul_zero]

/-- Band localization: the comparable-scale symbol at `t` lives where the band symbol of
    `bandIndex t` equals one. -/
lemma k12g_coneSym_band {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {A Bb : ℝ → ℂ}
    (hab : AdmissibleBandCutoffs A Bb) {t : ℝ} (ht : 0 < t) (ζ : Plane) :
    k12d_coneSym β k12dDiag 1 2 t ζ * bandSymbol A Bb (bandIndex t) (k02R false false ζ) =
      k12d_coneSym β k12dDiag 1 2 t ζ := by
  by_cases h : 7/32 ≤ |k12dV 1 t (ζ 0)| ∨ 7/32 ≤ |k12dV 2 t (ζ 1)|
  · rw [k12g_coneSym_zero hβ h, zero_mul]
  rw [not_or, not_le, not_le] at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨hL, hLt, -⟩ := k02_band_bounds ht
  have e0 : k12dV 1 t (ζ 0) = (ζ 0 - t) / pow2 (bandIndex t) := by
    unfold k12dV; simp
  have e1 : k12dV 2 t (ζ 1) = (ζ 1 - t ^ 2) / pow2 (bandIndex t) ^ 2 := by
    unfold k12dV
    rw [show ((2:ℕ):ℤ) * bandIndex t = 2 * bandIndex t by norm_num, k02_pow2_two]
  have hL2 : 0 < pow2 (bandIndex t) ^ 2 := by positivity
  rw [e0, abs_div, abs_of_pos hL, div_lt_iff₀ hL] at h0
  rw [e1, abs_div, abs_of_pos hL2, div_lt_iff₀ hL2] at h1
  have ht2 : pow2 (bandIndex t) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hL.le hLt 2
  rw [k02_band_one hab ht false false ζ ?_ ?_, mul_one]
  · simp only [k02sg, Bool.false_eq_true, ite_false, one_mul]
    nlinarith
  · simp only [k02sg, Bool.false_eq_true, ite_false, one_mul]
    nlinarith

lemma k12g_cone_band {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {A Bb : ℝ → ℂ}
    (hab : AdmissibleBandCutoffs A Bb) (f G : SchwartzMap Plane ℂ) {t : ℝ} (ht : 0 < t)
    (hG : ∀ ξ, fourier2 G ξ = bandSymbol A Bb (bandIndex t) (k02R false false ξ) * fourier2 f ξ)
    (x : Plane) :
    k12d_cone β k12dDiag 1 2 t G x = k12d_cone β k12dDiag 1 2 t f x := by
  unfold k12d_cone
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only
  rw [hG, ← mul_assoc, k12g_coneSym_band hβ hab ht]

lemma k12g_c_norm : ‖(1:ℂ) / (2 * (Real.pi : ℂ) * Complex.I) ^ 2‖ = 1 / (4 * Real.pi ^ 2) := by
  rw [norm_div, norm_one, norm_pow, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two]
  ring

lemma k12g_sq_eq (p : ℝ) (hp : 0 < p) {n : ℕ} (F : Fin n → SchwartzMap Plane ℂ) :
    eLpNorm (fun x ↦ Real.sqrt (∑ i, ‖F i x‖ ^ 2)) (ENNReal.ofReal p) volume =
      nonnegativeLpNorm volume p (Vector.sqFun fun j x ↦ ENNReal.ofReal ‖F j x‖) := by
  have hc : Continuous (fun x ↦ Real.sqrt (∑ i, ‖F i x‖ ^ 2)) := by
    have : ∀ i, Continuous (F i) := fun i ↦ (F i).continuous
    fun_prop
  unfold nonnegativeLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hc.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  congr 1
  have h := Diagonal.z04_sqrt_conv (fun i ↦ ENNReal.ofReal ‖F i x‖) (fun _ ↦ ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)] at h
  rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), h]
  rfl

/-- **Comparable-scale part**: the maximal function over a finite parameter set of the
    `|j - k| ≤ 7` part is bounded on `L^p`.  Proof: `diagonal_rubio_vector_bound`
    (second conjunct, with the annular profile `A₀(z) = -πi sgn z (β(z/2) - β(z))`, so that
    `q_j(v) = A₀(2^j v)`), applied to the band inputs `P_ℓ f` and combined with
    `parabolic_littlewood_paley_proof`, after the parabolic band rescaling and a modulation by
    `(t, t²)`. -/
theorem k12d_diag_bound (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℚ), (∀ t ∈ T, 0 < t) →
      nonnegativeLpNorm volume p
        (fun x ↦ ⨆ t ∈ T, ENNReal.ofReal ‖k12d_cone β k12dDiag 1 2 (t : ℝ) f x‖) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨ψ, hψ, hψA⟩ := k12g_psi β hβ
  obtain ⟨CZ, hCZ, hZ⟩ := Diagonal.diagonal_rubio_vector_bound ψ hψ p hp
  obtain ⟨A, Bb, hab⟩ := k02_adm
  obtain ⟨CB, hCB, hB⟩ := parabolic_littlewood_paley_proof A Bb hab p hp
  set c : ℝ := 1 / (4 * Real.pi ^ 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c * (CZ * CB) + 1, by positivity, fun f T hT ↦ ?_⟩
  have hGex : ∀ m : ℤ, ∃ G : SchwartzMap Plane ℂ,
      ∀ ξ, fourier2 G ξ = bandSymbol A Bb m (k02R false false ξ) * fourier2 f ξ :=
    fun m ↦ k02_mult_schwartz f _ (k02_q_props hab m false false).1
  choose G hG using hGex
  set Tl : Finset ℤ := T.image (fun t : ℚ ↦ bandIndex (t : ℝ)) with hTl
  set n := Tl.card
  set ℓj : Fin n → ℤ := fun j ↦ (Tl.equivFin.symm j : ℤ) with hℓj
  have hinj : Function.Injective ℓj := fun i j h ↦
    Tl.equivFin.symm.injective (Subtype.ext h)
  set M : Plane → ℝ≥0∞ := fun x ↦ ⨆ i : Fin n, diagonalMaximal ψ
      (fun u ↦ G (ℓj i) (parabolicDilation (-ℓj i) u)) (parabolicDilation (ℓj i) x) with hM
  have hkey : ∀ x, (⨆ t ∈ T, ENNReal.ofReal ‖k12d_cone β k12dDiag 1 2 (t : ℝ) f x‖) ≤
      ENNReal.ofReal c * M x := by
    intro x
    refine iSup₂_le fun t htT ↦ ?_
    have ht : (0 : ℝ) < t := by exact_mod_cast hT t htT
    have hmem : bandIndex (t : ℝ) ∈ Tl := Finset.mem_image_of_mem _ htT
    set j := Tl.equivFin ⟨bandIndex (t : ℝ), hmem⟩
    have hj : ℓj j = bandIndex (t : ℝ) := by simp [hℓj, j]
    rw [← k12g_cone_band hβ hab f (G (bandIndex (t : ℝ))) ht (hG _) x,
      k12g_cone_eq β ψ hψ hψA _ ht x, norm_mul, k12g_c_norm, ← hc,
      ENNReal.ofReal_mul hc0.le]
    gcongr
    refine le_trans ?_ (le_iSup _ j)
    simp only [hj]
    unfold diagonalMaximal
    exact le_iSup (fun s : ℝ ↦ ENNReal.ofReal ‖∫ y, diagonalKernel ψ y *
      character (s * y 0 + s ^ 2 * y 1) * G (bandIndex (t : ℝ))
        (parabolicDilation (-bandIndex (t : ℝ)) (parabolicDilation (bandIndex (t : ℝ)) x - y))‖)
      ((t : ℝ) / pow2 (bandIndex (t : ℝ)))
  set Y := eLpNorm f (ENNReal.ofReal p) volume with hY
  have hZ2 := (hZ n ℓj (fun i ↦ G (ℓj i))).2
  rw [k12g_sq_eq p hp0 (fun i ↦ G (ℓj i))] at hZ2
  have hsq := k02_band_sq hab p hp CB hB f false false ℓj hinj G hG
  calc nonnegativeLpNorm volume p
        (fun x ↦ ⨆ t ∈ T, ENNReal.ofReal ‖k12d_cone β k12dDiag 1 2 (t : ℝ) f x‖)
      ≤ nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal c * M x) :=
        Diagonal.z04_nn_mono p hp0 _ _ hkey
    _ = ENNReal.ofReal c * nonnegativeLpNorm volume p M :=
        k02_nn_const_mul p hp0 _ ENNReal.ofReal_ne_top M
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal CZ * (ENNReal.ofReal CB * Y)) := by
        gcongr
        exact hZ2.trans (by gcongr)
    _ = ENNReal.ofReal (c * (CZ * CB)) * Y := by
        rw [ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_mul hCZ.le]; ring
    _ ≤ ENNReal.ofReal (c * (CZ * CB) + 1) * Y := by gcongr; linarith

/-- An `L^p`-bounded family is a split family with no classes. -/
lemma k12d_split_of_bound {p : ℝ} {vF nf : ℝ≥0∞} {T : Finset ℚ} {C₀ : ℝ} (C₁ : ℝ)
    {D : ℚ → Plane → ℝ≥0∞} (hD : ∀ t, Measurable (D t))
    (hLp : nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, D t x) ≤ ENNReal.ofReal C₀ * nf) :
    k12d_Split p vF nf T 0 C₀ C₁ D :=
  ⟨D, fun k ↦ k.elim0, hD, fun k ↦ k.elim0, fun t _ ↦ ae_of_all _ fun x ↦ by simp, hLp,
    fun k ↦ k.elim0⟩

lemma k12s_qk_succ (β : ℝ → ℂ) (k : ℕ) (v : ℝ) :
    qk β ((k : ℤ) + 1) v = -(Real.pi : ℂ) * Complex.I * (realSign v : ℂ) *
      (β ((2:ℝ) ^ k * v) - β ((2:ℝ) ^ (k+1) * v)) := by
  unfold qk pow2
  rw [show (k:ℤ)+1-1 = ((k:ℕ):ℤ) by ring, zpow_natCast,
    show ((k:ℤ)+1) = ((k+1 : ℕ):ℤ) by push_cast; ring, zpow_natCast]

lemma k12s_beta_one {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {u : ℝ} (hu : |u| ≤ 5/32) : β u = 1 := by
  have := abs_le.1 hu
  exact hβ.2.2.2.1 u ⟨by linarith [this.1], this.2⟩

lemma k12s_beta_zero {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {u : ℝ} (hu : 7/32 ≤ |u|) : β u = 0 := by
  by_contra h
  have := hβ.2.2.2.2 (subset_tsupport _ h)
  rw [mem_Ioo] at this
  have : |u| < 7/32 := abs_lt.2 ⟨by linarith [this.1], this.2⟩
  linarith

/-- A nonzero annular piece `q_{k+1}(v)` forces `5/64 < 2^k |v| < 7/32`. -/
lemma k12s_qk_ne {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {k : ℕ} {v : ℝ}
    (h : qk β ((k : ℤ) + 1) v ≠ 0) : 5/64 < (2:ℝ) ^ k * |v| ∧ (2:ℝ) ^ k * |v| < 7/32 := by
  rw [k12s_qk_succ] at h
  have h2 : (0:ℝ) < 2 ^ k := by positivity
  have ha : |(2:ℝ) ^ k * v| = 2 ^ k * |v| := by rw [abs_mul, abs_of_pos h2]
  have hb : |(2:ℝ) ^ (k+1) * v| = 2 * (2 ^ k * |v|) := by
    rw [abs_mul, abs_of_pos (by positivity), pow_succ]; ring
  constructor
  · by_contra hc
    push Not at hc
    apply h
    rw [k12s_beta_one hβ (by rw [ha]; linarith), k12s_beta_one hβ (by rw [hb]; linarith)]
    ring
  · by_contra hc
    push Not at hc
    apply h
    rw [k12s_beta_zero hβ (by rw [ha]; linarith), k12s_beta_zero hβ (by rw [hb]; linarith)]
    ring

/-- The annular pieces at a fixed point vanish from some index on. -/
lemma k12s_qk_eventually {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (v : ℝ) :
    ∃ n₀ : ℕ, ∀ k, n₀ ≤ k → qk β ((k : ℤ) + 1) v = 0 := by
  rcases eq_or_ne v 0 with hv | hv
  · refine ⟨0, fun k _ ↦ ?_⟩
    rw [k12s_qk_succ, hv]; simp [realSign]
  · have hv0 : 0 < |v| := abs_pos.2 hv
    obtain ⟨n₀, hn⟩ := pow_unbounded_of_one_lt (7/32 / |v|) (by norm_num : (1:ℝ) < 2)
    refine ⟨n₀, fun k hk ↦ ?_⟩
    by_contra h
    have h1 := (k12s_qk_ne hβ h).2
    have h2 : (2:ℝ) ^ n₀ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    rw [div_lt_iff₀ hv0] at hn
    nlinarith

/-- At a fixed point at most two consecutive annular pieces are nonzero. -/
lemma k12s_qk_two {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {v : ℝ} {k k' : ℕ}
    (h : qk β ((k : ℤ) + 1) v ≠ 0) (h' : qk β ((k' : ℤ) + 1) v ≠ 0) :
    k' ≤ k + 1 := by
  obtain ⟨h1, -⟩ := k12s_qk_ne hβ h
  obtain ⟨-, h2⟩ := k12s_qk_ne hβ h'
  by_contra hc
  push Not at hc
  have : (2:ℝ) ^ (k + 2) ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2:ℝ) ^ (k+2) = 4 * 2 ^ k := by rw [pow_add]; ring
  have hv : 0 ≤ |v| := abs_nonneg v
  nlinarith

/-- Telescoping of the vertical annular sum: `∑_{k ≥ 1} q_k(v) = -π i sgn(v) β(v)`. -/
lemma k12s_sum_qk {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (v : ℝ) :
    ∃ N : ℕ, (∀ k, N ≤ k → qk β ((k : ℤ) + 1) v = 0) ∧
      ∑ k ∈ Finset.range N, qk β ((k : ℤ) + 1) v =
        -(Real.pi : ℂ) * Complex.I * (realSign v : ℂ) * β v := by
  rcases eq_or_ne v 0 with hv | hv
  · refine ⟨0, fun k _ ↦ ?_, ?_⟩
    · rw [k12s_qk_succ, hv]; simp [realSign]
    · rw [hv]; simp [realSign]
  · have hv0 : 0 < |v| := abs_pos.2 hv
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (7/32 / |v|) (by norm_num : (1:ℝ) < 2)
    rw [div_lt_iff₀ hv0] at hN
    refine ⟨N, fun k hk ↦ ?_, ?_⟩
    · by_contra h
      have h1 := (k12s_qk_ne hβ h).2
      have h2 : (2:ℝ) ^ N ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      nlinarith
    · simp only [k12s_qk_succ]
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ β ((2:ℝ) ^ k * v))]
      have hz : β ((2:ℝ) ^ N * v) = 0 := k12s_beta_zero hβ (by
        rw [abs_mul, abs_of_pos (by positivity)]; linarith)
      rw [hz]; simp

/-- The horizontal telescoping (part (a) of `first_cone_constructed_packet_representation`)
    in the index form of `k12d_coneSym`. -/
lemma k12s_tele (β : ℝ → ℂ) (k : ℕ) (a : ℝ) :
    ∑ j ∈ Finset.range (k + 8), qk β ((j : ℤ) + 1) a =
      -(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0 a +
        (Real.pi : ℂ) * Complex.I * (realSign a : ℂ) * (1 - β a) := by
  have h := k11_tele β ((k : ℤ) + 1) 0 a (by omega)
  rw [sub_zero, show (k : ℤ) + 1 + 7 = ((k + 8 : ℕ) : ℤ) by push_cast; ring, k11_sum_Icc,
    show (k : ℤ) + 1 + 12 = (k : ℤ) + 13 by ring] at h
  exact h

/-! ## The bounded and main parts of the first cone -/

/-- The `k`-independent (bounded) part of the first-cone symbol: horizontal factor
    `π i sgn(V₀)(1 - β(V₀))` times the full vertical annular sum `-π i sgn(V₁) β(V₁)`. -/
def k12sBsym (β : ℝ → ℂ) (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 *
    (((Real.pi : ℂ) * Complex.I * (realSign (k12dV e₀ t (ξ 0)) : ℂ) * (1 - β (k12dV e₀ t (ξ 0)))) *
      (-(Real.pi : ℂ) * Complex.I * (realSign (k12dV e₁ t (ξ 1)) : ℂ) * β (k12dV e₁ t (ξ 1))))

/-- The main part of the first-cone symbol: `∑_k q_{k+1}(V₁) · (-π m_{<2^{k+13}}(V₀))`. -/
def k12sMsym (β : ℝ → ℂ) (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ∑' k : ℕ,
    qk β ((k : ℤ) + 1) (k12dV e₁ t (ξ 1)) *
      (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
        (k12dV e₀ t (ξ 0)))

/-- **Symbol identity for the first cone** (cone partition and horizontal telescoping):
    the first-cone symbol is the
    main symbol plus the bounded symbol, in either orientation. -/
lemma k12s_coneSym_eq {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) :
    k12d_coneSym β k12dCone1 e₀ e₁ t ξ = k12sMsym β e₀ e₁ t ξ + k12sBsym β e₀ e₁ t ξ := by
  unfold k12d_coneSym k12sMsym k12sBsym
  set a := k12dV e₀ t (ξ 0) with ha
  set b := k12dV e₁ t (ξ 1) with hb
  obtain ⟨N, hN, hsum⟩ := k12s_sum_qk hβ b
  set H : ℕ → ℂ := fun k ↦ -(Real.pi : ℂ) *
    highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0 a with hH
  set E : ℂ := (Real.pi : ℂ) * Complex.I * (realSign a : ℂ) * (1 - β a) with hE
  have h1 : (∑' jk : ℕ × ℕ, if k12dCone1 jk.1 jk.2 then qk β ((jk.1 : ℤ) + 1) a *
      qk β ((jk.2 : ℤ) + 1) b else 0) =
      ∑ k ∈ Finset.range N, qk β ((k : ℤ) + 1) b * (H k + E) := by
    rw [tsum_eq_sum (s := Finset.range (N + 8) ×ˢ Finset.range N)]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < N := Finset.mem_range.1 hk
      rw [← Finset.sum_filter]
      have hf : (Finset.range (N + 8)).filter (fun j ↦ k12dCone1 j k) = Finset.range (k + 8) := by
        ext j; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        show (j < N + 8 ∧ j ≤ k + 7) ↔ j < k + 8; omega
      rw [hf]
      show ∑ j ∈ Finset.range (k + 8), qk β ((j : ℤ) + 1) a * qk β ((k : ℤ) + 1) b = _
      rw [← Finset.sum_mul, k12s_tele, mul_comm]
    · intro jk hjk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hjk
      by_cases hc : k12dCone1 jk.1 jk.2
      · rw [ite_eq_left hc]
        have : N ≤ jk.2 := by
          rcases hjk with h | h
          · simp only [k12dCone1] at hc; omega
          · omega
        rw [hN _ this, mul_zero]
      · exact ite_eq_right hc
  have h2 : (∑' k : ℕ, qk β ((k : ℤ) + 1) b * H k) =
      ∑ k ∈ Finset.range N, qk β ((k : ℤ) + 1) b * H k := by
    rw [tsum_eq_sum (s := Finset.range N)]
    intro k hk
    rw [hN k (by simpa using hk), zero_mul]
  rw [h1, h2, ← hsum, ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ## Measurability and boundedness of the two symbols -/

lemma k12s_sgn_norm (u : ℝ) (z : ℂ) :
    ‖(Real.pi : ℂ) * Complex.I * (realSign u : ℂ) * z‖ ≤ Real.pi * ‖z‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  have h1 : |realSign u| * ‖z‖ ≤ ‖z‖ := by
    simpa using mul_le_mul_of_nonneg_right (k07_realSign_abs u) (norm_nonneg z)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le

lemma k12s_sgn_norm' (u : ℝ) (z : ℂ) :
    ‖-(Real.pi : ℂ) * Complex.I * (realSign u : ℂ) * z‖ ≤ Real.pi * ‖z‖ := by
  have e : -(Real.pi : ℂ) * Complex.I * (realSign u : ℂ) * z =
      -((Real.pi : ℂ) * Complex.I * (realSign u : ℂ) * z) := by ring
  rw [e, norm_neg]; exact k12s_sgn_norm u z

lemma k12s_V_meas (e : ℕ) (t : ℝ) (i : Fin 2) : Measurable (fun ξ : Plane ↦ k12dV e t (ξ i)) := by
  unfold k12dV
  exact (by fun_prop : Continuous fun ξ : Plane ↦ (ξ i - t ^ e) / pow2 ((e : ℤ) * bandIndex t)).measurable

lemma k12s_sgnC_meas {g : Plane → ℝ} (hg : Measurable g) :
    Measurable (fun ξ ↦ ((realSign (g ξ) : ℝ) : ℂ)) :=
  Complex.measurable_ofReal.comp (k07_realSign_meas.comp hg)

lemma k12s_qk_meas {β : ℝ → ℂ} (hc : Continuous β) (k : ℤ) {g : Plane → ℝ} (hg : Measurable g) :
    Measurable (fun ξ ↦ qk β k (g ξ)) := by
  unfold qk
  refine (measurable_const.mul (k12s_sgnC_meas hg)).mul ?_
  exact ((hc.measurable.comp (measurable_const.mul hg)).sub
    (hc.measurable.comp (measurable_const.mul hg)))

lemma k12s_qk_norm (β : ℝ → ℂ) (Bβ : ℝ) (hB : ∀ u, ‖β u‖ ≤ Bβ) (k : ℤ) (v : ℝ) :
    ‖qk β k v‖ ≤ Real.pi * (2 * Bβ) := by
  unfold qk
  refine (k12s_sgn_norm' v _).trans ?_
  gcongr
  refine (norm_sub_le _ _).trans ?_
  linarith [hB (pow2 (k-1) * v), hB (pow2 k * v)]

lemma k12sBsym_meas_bound {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ) (t : ℝ) :
    Measurable (k12sBsym β e₀ e₁ t) ∧ ∃ B, ∀ ξ, ‖k12sBsym β e₀ e₁ t ξ‖ ≤ B := by
  obtain ⟨hc, Bβ, hBβ⟩ := k12_beta_bound β hβ
  have h0 := k12s_V_meas e₀ t 0
  have h1 := k12s_V_meas e₁ t 1
  refine ⟨?_, ‖1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2‖ * ((Real.pi * (1 + Bβ)) *
    (Real.pi * Bβ)), fun ξ ↦ ?_⟩
  · unfold k12sBsym
    refine measurable_const.mul (((measurable_const.mul (k12s_sgnC_meas h0)).mul
      (measurable_const.sub (hc.measurable.comp h0))).mul
      ((measurable_const.mul (k12s_sgnC_meas h1)).mul (hc.measurable.comp h1)))
  · unfold k12sBsym
    rw [norm_mul, norm_mul]
    have hB0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
    gcongr
    · refine (k12s_sgn_norm _ _).trans ?_
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [hBβ (k12dV e₀ t (ξ 0))]
    · refine (k12s_sgn_norm' _ _).trans ?_
      gcongr
      exact hBβ _

/-- A sum in which at most two consecutive terms are nonzero. -/
lemma k12s_two_sum (g : ℕ → ℂ) (B : ℝ) (hB : ∀ k, ‖g k‖ ≤ B)
    (h2 : ∀ k k', g k ≠ 0 → g k' ≠ 0 → k ≤ k' → k' ≤ k + 1) (s : Finset ℕ) :
    ‖∑ k ∈ s, g k‖ ≤ 2 * B := by
  rw [← Finset.sum_filter_ne_zero]
  set S := s.filter (fun k ↦ g k ≠ 0) with hS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]; positivity
  set m := S.min' hne with hm
  have hmS : g m ≠ 0 := (Finset.mem_filter.1 (S.min'_mem hne)).2
  have hsub : S ⊆ {m, m + 1} := by
    intro k hk
    have hk0 : g k ≠ 0 := (Finset.mem_filter.1 hk).2
    have hle : m ≤ k := S.min'_le k hk
    have := h2 m k hmS hk0 hle
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : S.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul S _ B fun k _ ↦ hB k).trans ?_
  rw [nsmul_eq_mul]
  have : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  nlinarith

lemma k12sMsym_term_hasSum {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) :
    ∃ N : ℕ, HasSum (fun k : ℕ ↦ qk β ((k : ℤ) + 1) (k12dV e₁ t (ξ 1)) *
      (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
        (k12dV e₀ t (ξ 0)))) (∑ k ∈ Finset.range N, qk β ((k : ℤ) + 1) (k12dV e₁ t (ξ 1)) *
      (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
        (k12dV e₀ t (ξ 0)))) := by
  obtain ⟨N, hN⟩ := k12s_qk_eventually hβ (k12dV e₁ t (ξ 1))
  refine ⟨N, hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_⟩
  rw [hN k (by simpa using hk), zero_mul]

lemma k12sMsym_meas_bound {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ) (t : ℝ) :
    Measurable (k12sMsym β e₀ e₁ t) ∧ ∃ B, ∀ ξ, ‖k12sMsym β e₀ e₁ t ξ‖ ≤ B := by
  obtain ⟨hc, Bβ, hBβ⟩ := k12_beta_bound β hβ
  have hB0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  have hΦc : Continuous (fun v ↦ β (v / 32)) := hc.comp (continuous_id.div_const 32)
  have hΦb : ∀ u, ‖(fun v ↦ β (v / 32)) u‖ ≤ Bβ := fun u ↦ hBβ _
  have h0 := k12s_V_meas e₀ t 0
  have h1 := k12s_V_meas e₁ t 1
  set g : ℕ → Plane → ℂ := fun k ξ ↦ qk β ((k : ℤ) + 1) (k12dV e₁ t (ξ 1)) *
      (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
        (k12dV e₀ t (ξ 0))) with hg
  have hgm : ∀ k, Measurable (g k) := fun k ↦
    (k12s_qk_meas hc _ h1).mul (measurable_const.mul
      ((k07_hs _ hΦc Bβ hΦb _ 0).1.comp h0))
  have hgb : ∀ k ξ, ‖g k ξ‖ ≤ Real.pi * (2 * Bβ) * (Real.pi * (1 + Bβ)) := by
    intro k ξ
    simp only [hg]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    gcongr
    · exact k12s_qk_norm β Bβ hBβ _ _
    · exact (k07_hs _ hΦc Bβ hΦb _ 0).2 _
  have hlim : ∀ ξ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g k ξ) atTop
      (𝓝 (∑' k, g k ξ)) := by
    intro ξ
    obtain ⟨N, hN⟩ := k12sMsym_term_hasSum hβ e₀ e₁ t ξ
    rw [hN.tsum_eq]
    exact hN.tendsto_sum_nat
  refine ⟨?_, ‖1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2‖ *
    (2 * (Real.pi * (2 * Bβ) * (Real.pi * (1 + Bβ)))), fun ξ ↦ ?_⟩
  · unfold k12sMsym
    refine measurable_const.mul ?_
    exact measurable_of_tendsto_metrizable
      (fun n ↦ Finset.measurable_fun_sum _ fun k _ ↦ hgm k) (tendsto_pi_nhds.2 hlim)
  · unfold k12sMsym
    rw [norm_mul]
    gcongr
    obtain ⟨N, hN⟩ := k12sMsym_term_hasSum hβ e₀ e₁ t ξ
    change ‖∑' k, g k ξ‖ ≤ _
    rw [hN.tsum_eq]
    refine k12s_two_sum (fun k ↦ g k ξ) _ (fun k ↦ hgb k ξ) (fun k k' hk hk' hkk ↦ ?_) _
    have a1 : qk β ((k : ℤ) + 1) (k12dV e₁ t (ξ 1)) ≠ 0 := fun h ↦ hk (by simp [hg, h])
    have a2 : qk β ((k' : ℤ) + 1) (k12dV e₁ t (ξ 1)) ≠ 0 := fun h ↦ hk' (by simp [hg, h])
    exact k12s_qk_two hβ a1 a2

/-! ## The two parts as Fourier integrals -/

/-- The bounded part of the first cone (the `k`-independent term of
    `first_cone_constructed_packet_representation`, all vertical scales). -/
def k12s_bnd (β : ℝ → ℂ) (e₀ e₁ : ℕ) (t : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ ξ, k12sBsym β e₀ e₁ t ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

/-- The main part of the first cone (the packet-model term `-π m^t_{<h}` of
    `first_cone_constructed_packet_representation`). -/
def k12s_main (β : ℝ → ℂ) (e₀ e₁ : ℕ) (t : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ ξ, k12sMsym β e₀ e₁ t ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

lemma k12s_cone_eq {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ) (t : ℝ)
    (f : SchwartzMap Plane ℂ) (x : Plane) :
    k12d_cone β k12dCone1 e₀ e₁ t f x = k12s_main β e₀ e₁ t f x + k12s_bnd β e₀ e₁ t f x := by
  obtain ⟨hMm, BM, hBM⟩ := k12sMsym_meas_bound hβ e₀ e₁ t
  obtain ⟨hBm, BB, hBB⟩ := k12sBsym_meas_bound hβ e₀ e₁ t
  unfold k12d_cone k12s_main k12s_bnd
  rw [← integral_add (k12d_int _ hMm BM hBM f x) (k12d_int _ hBm BB hBB f x)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [k12s_coneSym_eq hβ]
  ring

lemma k12s_bnd_meas {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ) (t : ℝ)
    (f : SchwartzMap Plane ℂ) :
    Measurable (fun x ↦ ENNReal.ofReal ‖k12s_bnd β e₀ e₁ t f x‖) := by
  obtain ⟨hBm, BB, hBB⟩ := k12sBsym_meas_bound hβ e₀ e₁ t
  exact (k12_multiplier_continuous _ hBm BB hBB f).norm.measurable.ennreal_ofReal

/-! ## Packet representations of the first cone in both orientations

`k12sRepBC β χ₀ ρ b₀ e₀ e₁` is parts (b), (c) of `first_cone_constructed_packet_representation`
at unit band with horizontal parameter `τ = t^{e₀}` and vertical parameter `N = t^{e₁}`;
`k12sRepE β e₀ e₁` is part (e). For `(e₀,e₁) = (1,2)` these are the conclusions of
`first_cone_constructed_packet_representation`; for `(2,1)` they are the "second-cone representation"
(vertical parameter `N = t`, horizontal parameter `γ(N) = N²`). -/

/-- Parts (b), (c) of `first_cone_constructed_packet_representation` for the parameter pair
    `(t^{e₀}, t^{e₁})`. -/
def k12sRepBC (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ) (e₀ e₁ : ℕ) : Prop :=
  (∀ (k : ℤ) (t ξ₁ : ℝ), 1 ≤ k → t ∈ Ico (1 : ℝ) 2 →
      let m := k + 12
      let b : ℤ := ⌊pow2 m * t ^ e₁⌋
      HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ Finset.Icc (b - 2100) (b + 2100),
          character ((ν : ℝ) * pow2 m * (t ^ e₁ - (Cell.mk (-m) b 0).center) / 2) *
            selectorMode β (χ₀ a (decide (Even m))) ρ ((b : ℝ) - n - gridShift a m) ν
              (pow2 m * (ξ₁ - (Cell.mk (-m) n a).center)))
        (qk β k (ξ₁ - t ^ e₁))) ∧
    (∀ (k : ℤ) (t : ℝ) (f : SchwartzMap Plane ℂ) (x : Plane), 1 ≤ k → t ∈ Ico (1 : ℝ) 2 →
      let Φ : ℝ → ℂ := fun v ↦ β (v / 32)
      let m := k + 12
      let b : ℤ := ⌊pow2 m * t ^ e₁⌋
      ∃ S : ℤ → Fin 3 → ℤ → ℂ,
        (∀ (ν : ℤ) (a : Fin 3) (n : ℤ),
          HasSum (fun j : ℤ ↦
              coeff (lowPassInput Φ (pow2 m) (t ^ e₀) f (x 0))
                (halfFrameAnalysis (pow2 m) (Cell.mk (-m) n a).center b₀ j) *
              halfFrameSynthesis (pow2 m) (Cell.mk (-m) n a).center b₀
                (selectorMode β (χ₀ a (decide (Even m))) ρ ((b : ℝ) - n - gridShift a m) ν) j (x 1))
            (S ν a n)) ∧
        HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ Finset.Icc (b - 2100) (b + 2100),
            character ((ν : ℝ) * pow2 m * (t ^ e₁ - (Cell.mk (-m) b 0).center) / 2) * S ν a n)
          (∫ ξ, highHilbertSymbol Φ (pow2 m) (t ^ e₀) (ξ 0) * qk β k (ξ 1 - t ^ e₁) *
            fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)))

/-- Part (e) of `first_cone_constructed_packet_representation` for the parameter pair
    `(t^{e₀}, t^{e₁})`. -/
def k12sRepE (β : ℝ → ℂ) (e₀ e₁ : ℕ) : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C > 0, ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℝ) (K : ℤ),
    (∀ t ∈ T, t ∈ Ico (1 : ℝ) 2) →
    nonnegativeLpNorm volume p (fun x : Plane ↦ ⨆ t ∈ T, ENNReal.ofReal
      ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t ^ e₀) : ℂ) * (1 - β (ξ 0 - t ^ e₀)) *
        (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t ^ e₁)) * fourier2 f ξ *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖) ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- The hypotheses on the auxiliary cutoffs of `first_cone_constructed_packet_representation`. -/
def k12sAux (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ) : Prop :=
  IsK03Partition χ₀ ∧ smoothCompact ρ (Ioo (-1) 1) ∧ (∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) ∧
    smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)) ∧ (∀ u, (b₀ u).im = 0) ∧
    (∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1)

/-- The `(1,2)` representation is `first_cone_constructed_packet_representation`. -/
lemma k12s_rep_12 (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    (∀ χ₀ ρ b₀, k12sAux χ₀ ρ b₀ → k12sRepBC β χ₀ ρ b₀ 1 2) ∧ k12sRepE β 1 2 := by
  have hE : k12sRepE β 1 2 := by
    intro p hp
    obtain ⟨C, hC, h⟩ := k11_bounded_term β hβ p hp
    exact ⟨C, hC, fun f T K hT ↦ by simpa only [pow_one] using h f T K hT⟩
  refine ⟨fun χ₀ ρ b₀ ⟨hχ, hρ, hρ1, hb, hreal, hb1⟩ ↦ ?_, hE⟩
  obtain ⟨-, hB, hC, -, -⟩ :=
    first_cone_constructed_packet_representation β hβ χ₀ hχ ρ hρ hρ1 b₀ hb hreal hb1
  refine ⟨fun k t ξ₁ hk ht ↦ hB k t ξ₁ hk ht, fun k t f x hk ht ↦ ?_⟩
  simpa only [pow_one] using hC k t f x hk ht

lemma k12s_packet (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ) (hχ : IsK03Partition χ₀)
    (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1)) (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1)
    (b₀ : ℝ → ℂ) (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1)
    (k : ℤ) (τ N : ℝ) (hN0 : 0 ≤ N) (f : SchwartzMap Plane ℂ) (x : Plane) :
      let Φ : ℝ → ℂ := fun v ↦ β (v / 32)
      let m := k + 12
      let b : ℤ := ⌊pow2 m * N⌋
      ∃ S : ℤ → Fin 3 → ℤ → ℂ,
        (∀ (ν : ℤ) (a : Fin 3) (n : ℤ),
          HasSum (fun j : ℤ ↦
              coeff (lowPassInput Φ (pow2 m) τ f (x 0))
                (halfFrameAnalysis (pow2 m) (Cell.mk (-m) n a).center b₀ j) *
              halfFrameSynthesis (pow2 m) (Cell.mk (-m) n a).center b₀
                (selectorMode β (χ₀ a (decide (Even m))) ρ ((b : ℝ) - n - gridShift a m) ν) j (x 1))
            (S ν a n)) ∧
        HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ Finset.Icc (b - 2100) (b + 2100),
            character ((ν : ℝ) * pow2 m * (N - (Cell.mk (-m) b 0).center) / 2) * S ν a n)
          (∫ ξ, highHilbertSymbol Φ (pow2 m) τ (ξ 0) * qk β k (ξ 1 - N) * fourier2 f ξ *
            character (x 0 * ξ 0 + x 1 * ξ 1)) := by
  intro Φ m b
  obtain ⟨-, hK01⟩ := annular_cutoff_with_grid_margin
  obtain ⟨-, -, hΦ, hΦ1, hqk, hAs, hAsupp⟩ := hK01 β hβ
  obtain ⟨hsm, hdec, -⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  set e := decide (Even m) with he
  set h := pow2 m with hh
  have hh0 : 0 < h := pow2_pos m
  set W := Finset.Icc (b - 2100) (b + 2100) with hW
  set sm : Fin 3 → ℤ → ℤ → ℝ → ℂ := fun a n ν ↦
    selectorMode β (χ₀ a e) ρ ((b : ℝ) - n - gridShift a m) ν with hsmd
  set cn : Fin 3 → ℤ → ℝ := fun a n ↦ (Cell.mk (-m) n a).center with hcn
  set F := lowPassInput Φ h τ f (x 0) with hF
  refine ⟨fun ν a n ↦ multiplier1 (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) F (x 1), ?_, ?_⟩
  · intro ν a n
    have K7 := finite_selector_spatial_packet_tails Φ hΦ b₀ hb hreal hb1 1
      (fun _ ↦ sm a n ν) (fun _ ↦ hsm a e _ ν) {τ} {(m, cn a n)} (|x 0| + |x 1|) f
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := K7 ε hε
    refine ⟨Finset.Icc (-(R:ℤ)) R, fun J hJ ↦ ?_⟩
    rw [dist_eq_norm]
    exact hR J hJ x (by linarith [abs_nonneg (x 1)]) (by linarith [abs_nonneg (x 0)]) τ
      (Finset.mem_singleton_self _) 0 (m, cn a n) (Finset.mem_singleton_self _)
  · -- symbols
    have hΦc : Continuous Φ := (hΦ.1 0).continuous
    obtain ⟨BΦ, hBΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
    obtain ⟨hHm, hHb⟩ := k07_hs Φ hΦc BΦ hBΦ h τ
    have hAc : Continuous (cutoffA β) := (hAs 0).continuous
    have hAcs : HasCompactSupport (cutoffA β) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -1792) (b := 1792)) fun z hz ↦ ?_
      by_contra h0
      obtain ⟨-, h2⟩ := hAsupp z h0
      exact hz (abs_le.1 h2)
    obtain ⟨BA, hBA⟩ := hAc.bounded_above_of_compact_support hAcs
    set q : ℝ → ℂ := fun v ↦ qk β k (v - N) with hq
    have hqc : Continuous q := by
      have : q = fun v ↦ cutoffA β (pow2 (k + 12) * (v - N)) := funext fun v ↦ hqk k _
      rw [this]; exact hAc.comp (by fun_prop)
    have hqb : ∀ v, ‖q v‖ ≤ BA := fun v ↦ by simp only [hq, hqk k]; exact hBA _
    have hid := k11_slice_id f (highHilbertSymbol Φ h τ) q hHm (1 + BΦ) hHb hqc.measurable BA hqb x
    simp only [hq] at hid
    rw [← hid]
    have hFe : F = fun y ↦ multiplier1 (highHilbertSymbol Φ h τ) (fun x' ↦ f (point x' y)) (x 0) :=
      k07_lpi Φ h τ f (x 0)
    rw [← hFe]
    -- the Fourier transform of the input
    set X : ℝ → ℂ := fun ζ ↦ fourier1 F ζ * character (x 1 * ζ) with hX
    obtain ⟨D, hD0, hD⟩ := k07_Fbound f (highHilbertSymbol Φ h τ) (1 + BΦ)
      ((norm_nonneg _).trans (hHb 0)) hHb
    set BF := D * ∫ y : ℝ, ((1 + |y|) ^ 4)⁻¹ with hBF
    have hXb : ∀ ζ, ‖X ζ‖ ≤ BF := by
      intro ζ
      simp only [hX, norm_mul, norm_character, mul_one]
      unfold fourier1
      rw [hBF, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (k07_w4_int.const_mul D) (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, norm_character, mul_one, hFe]
      exact hD (x 0) y
    have hXm : AEStronglyMeasurable X volume := by
      have e1 : X = fun ζ ↦ (∫ ξ0, highHilbertSymbol Φ h τ ξ0 * fourier2 f (point ξ0 ζ) *
          character (x 0 * ξ0)) * character (x 1 * ζ) := by
        funext ζ; simp only [hX]; rw [hFe, k11_fourier_F f _ hHm (1 + BΦ) hHb (x 0) ζ]
      rw [e1]
      refine StronglyMeasurable.aestronglyMeasurable ?_
      refine StronglyMeasurable.mul ?_ (continuous_character.comp (by fun_prop)).stronglyMeasurable
      refine StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦
        highHilbertSymbol Φ h τ p.2 * fourier2 f (point p.2 p.1) * character (x 0 * p.2)) ?_
      refine Measurable.stronglyMeasurable ?_
      refine ((hHm.comp measurable_snd).mul ?_).mul (continuous_character.comp (by fun_prop)).measurable
      exact (k11_fourier2_cont f).measurable.comp
        (k11_point_cont.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) (by fun_prop)).measurable
    -- mode bounds
    obtain ⟨C0, hC0, hC0b⟩ := hdec 0 2
    simp only [iteratedDeriv_zero] at hC0b
    set ind : Fin 3 → ℤ → ℝ → ℝ := fun a n ↦
      Set.indicator (Icc (cn a n - 1 / h) (cn a n + 1 / h)) (fun _ ↦ (1:ℝ)) with hind
    have hindi : ∀ a n, Integrable (ind a n) := fun a n ↦
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (measure_Icc_lt_top (a := cn a n - 1 / h) (b := cn a n + 1 / h)).ne)
    have hind0 : ∀ a n ζ, 0 ≤ ind a n ζ := fun a n ζ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    set w : ℤ → ℝ := fun ν ↦ (1 + |(ν:ℝ)|) ^ (-(2:ℤ)) with hw
    have hw0 : ∀ ν, 0 ≤ w ν := fun ν ↦ by simp only [hw]; positivity
    have hMb : ∀ ν a n ζ, ‖sm a n ν (h * (ζ - cn a n))‖ ≤ C0 * w ν * ind a n ζ := by
      intro ν a n ζ
      by_cases hz : ζ ∈ Icc (cn a n - 1 / h) (cn a n + 1 / h)
      · simp only [hind, Set.indicator_of_mem hz, mul_one]
        exact hC0b a e _ ν _
      · simp only [hind, Set.indicator_of_notMem hz, mul_zero, norm_le_zero_iff]
        refine image_eq_zero_of_notMem_tsupport fun hs ↦ ?_
        have h1 := (hsm a e _ ν).2.2 hs
        rw [mem_Ioo] at h1
        apply hz
        have h2 : |h * (ζ - cn a n)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hh0, ← le_div_iff₀' hh0, abs_le] at h2
        constructor <;> linarith [h2.1, h2.2]
    have hMc : ∀ ν a n, Continuous (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) := fun ν a n ↦
      ((hsm a e _ ν).1 0).continuous.comp (by fun_prop)
    have hMI : ∀ ν a n, Integrable (fun ζ ↦ sm a n ν (h * (ζ - cn a n)) * X ζ) := by
      intro ν a n
      refine (((hindi a n).const_mul (C0 * w ν * BF))).mono'
        ((hMc ν a n).aestronglyMeasurable.mul hXm) (ae_of_all _ fun ζ ↦ ?_)
      rw [norm_mul]
      have := mul_le_mul (hMb ν a n ζ) (hXb ζ) (norm_nonneg _) (mul_nonneg (mul_nonneg hC0.le (hw0 ν)) (hind0 a n ζ))
      linarith [this, show C0 * w ν * ind a n ζ * BF = C0 * w ν * BF * ind a n ζ by ring]
    set G : ℤ → ℝ → ℂ := fun ν ζ ↦ (∑ a : Fin 3, ∑ n ∈ W,
      character ((ν : ℝ) * h * (N - (Cell.mk (-m) b 0).center) / 2) *
        sm a n ν (h * (ζ - cn a n))) * X ζ with hG
    have hfun : (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ W,
        character ((ν : ℝ) * h * (N - (Cell.mk (-m) b 0).center) / 2) *
          multiplier1 (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) F (x 1)) =
        fun ν ↦ ∫ ζ, G ν ζ := by
      funext ν
      simp only [hG, Finset.sum_mul]
      rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun n _ ↦ ?_)]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum _ (fun n _ ↦ ?_)]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [multiplier1, inverse1]
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
          simp only [hX]; ring
        · simp_rw [mul_assoc]; exact (hMI ν a n).const_mul _
      · simp_rw [mul_assoc]; exact (hMI ν a n).const_mul _
    show HasSum (fun ν : ℤ ↦ ∑ a : Fin 3, ∑ n ∈ W,
        character ((ν : ℝ) * h * (N - (Cell.mk (-m) b 0).center) / 2) *
          multiplier1 (fun ζ ↦ sm a n ν (h * (ζ - cn a n))) F (x 1)) _
    rw [hfun]
    set Wd : ℝ → ℝ := fun ζ ↦ ∑ a : Fin 3, ∑ n ∈ W, ind a n ζ with hWd
    have hWdi : Integrable Wd := integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun n _ ↦ hindi a n
    have hvert := fun ζ ↦ k11_vertical β hβ χ₀ hχ ρ hρ hρ1 m (Real.sqrt N) ζ
    simp only [Real.sq_sqrt hN0] at hvert
    have hlim := fun ζ ↦ (hvert ζ).mul_right (X ζ)
    have e2 : ∫ ζ, qk β k (ζ - N) * fourier1 F ζ * character (x 1 * ζ) =
        ∫ ζ, cutoffA β (pow2 m * (ζ - N)) * X ζ := by
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      simp only [hX, hqk k]; ring
    rw [e2]
    refine hasSum_integral_of_dominated_convergence (fun ν ζ ↦ C0 * BF * w ν * Wd ζ) ?_ ?_ ?_ ?_
      (ae_of_all _ hlim)
    · intro ν
      exact (Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
          (aestronglyMeasurable_const.mul (hMc ν a n).aestronglyMeasurable)).mul hXm
    · intro ν
      refine ae_of_all _ fun ζ ↦ ?_
      simp only [hG]
      rw [norm_mul]
      have hs : ‖∑ a : Fin 3, ∑ n ∈ W,
          character ((ν : ℝ) * h * (N - (Cell.mk (-m) b 0).center) / 2) *
            sm a n ν (h * (ζ - cn a n))‖ ≤ C0 * w ν * Wd ζ := by
        refine (norm_sum_le _ _).trans ?_
        simp only [hWd, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_character, one_mul]
        exact hMb ν a n ζ
      have hWd0 : 0 ≤ Wd ζ := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun n _ ↦ hind0 a n ζ
      calc _ ≤ C0 * w ν * Wd ζ * BF := mul_le_mul hs (hXb ζ) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · exact ae_of_all _ fun ζ ↦ ((k11_summable.mul_left (C0 * BF)).mul_right (Wd ζ))
    · have : (fun ζ ↦ ∑' ν, C0 * BF * w ν * Wd ζ) = fun ζ ↦ (∑' ν, C0 * BF * w ν) * Wd ζ :=
        funext fun ζ ↦ tsum_mul_right
      rw [this]; exact hWdi.const_mul _

lemma k12s_coef_props (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-137) 137)) (κ : ℂ) :
    let c : ℝ → ℂ := fun ξ ↦ κ * η (32 * ξ)
    c.HasTemperateGrowth ∧ Measurable c ∧ ContDiff ℝ 1 c ∧ HasCompactSupport c ∧
      (∀ ξ, deriv c ξ = κ * (deriv η (32 * ξ) * 32)) := by
  intro c
  have hsm : ∀ r : ℕ, ContDiff ℝ r c := fun r ↦
    contDiff_const.mul ((hη.1 r).comp (contDiff_const.mul contDiff_id))
  have hcs : HasCompactSupport c := by
    refine k01_hasCompactSupport (R := 5) fun v hv ↦ ?_
    simp only [c]
    have h0 : η (32 * v) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have h1 := hη.2.2 h
      rw [mem_Icc] at h1
      have : |32 * v| ≤ 137 := abs_le.2 h1
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 32)] at this
      linarith
    rw [h0, mul_zero]
  refine ⟨hcs.hasTemperateGrowth (contDiff_infty.2 hsm), (hsm 0).continuous.measurable,
    by exact_mod_cast hsm 1, hcs, fun ξ ↦ ?_⟩
  have hd : HasDerivAt η (deriv η (32 * ξ)) (32 * ξ) :=
    (((hη.1 1).differentiable one_ne_zero) _).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ ↦ 32 * x) 32 ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (32:ℝ)
  have h4 := hd.scomp ξ h2
  have h3 := h4.const_mul κ
  convert h3.deriv using 1
  all_goals first | rfl | (rw [Complex.real_smul]; push_cast; ring)

lemma k12s_coef_deriv_int (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-137) 137)) (κ : ℂ) (B : ℝ)
    (hB : ∀ u, ‖κ * deriv η u‖ ≤ B) :
    ∫⁻ ξ, ‖deriv (fun ξ ↦ κ * η (32 * ξ)) ξ‖ₑ ≤ ENNReal.ofReal (32 * B) * ENNReal.ofReal 10 := by
  obtain ⟨-, -, -, -, hder⟩ := k12s_coef_props η hη κ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hpt : ∀ ξ, ‖deriv (fun ξ ↦ κ * η (32 * ξ)) ξ‖ₑ ≤
      (Icc (-5 : ℝ) 5).indicator (fun _ ↦ ENNReal.ofReal (32 * B)) ξ := by
    intro ξ
    rw [hder ξ]
    by_cases hξ : ξ ∈ Icc (-5 : ℝ) 5
    · rw [indicator_of_mem hξ, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc, norm_mul, Complex.norm_ofNat]
      linarith [hB (32 * ξ)]
    · rw [indicator_of_notMem hξ]
      have : deriv η (32 * ξ) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
        have h1 := hη.2.2 (tsupport_deriv_subset h)
        rw [mem_Icc] at h1
        apply hξ
        constructor <;> linarith [h1.1, h1.2]
      rw [this]; simp
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  norm_num

lemma k12s_pointwise {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (CΦ : ℝ) (hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x)
    (f : SchwartzMap Plane ℂ) (η : ℤ → ℝ → ℂ) (hηc : ∀ n, Continuous (η n))
    (C0 : ℝ) (hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n)
    (t Nv : ℝ) (ph : ℤ → ℂ) (hph : ∀ n, ‖ph n‖ = 1)
    (hηs : ∀ ξ : ℝ, HasSum (fun n : ℤ ↦ ph n * η n (32 * ξ))
      (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ξ - highHilbertSymbol (fun v ↦ β (v / 32)) 32 t ξ))
    (B0 : ℝ) (hm0m : Measurable (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0))
    (hm0b : ∀ ξ, ‖highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ξ‖ ≤ B0)
    (hmtm : Measurable (highHilbertSymbol (fun v ↦ β (v / 32)) 32 t))
    (hmtb : ∀ ξ, ‖highHilbertSymbol (fun v ↦ β (v / 32)) 32 t ξ‖ ≤ B0)
    (G0 : SchwartzMap Plane ℂ)
    (hG0 : ∀ x : Plane, G0 x = ∫ ξ, highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 (ξ 0) *
      fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (S0 : ℝ → SchwartzMap ℝ ℂ) (hS0 : ∀ x0 y, S0 x0 y = G0 (point x0 y))
    (hcm : ∀ n, Measurable (fun ξ ↦ ((k11eV n : ℂ))⁻¹ * η n (32 * ξ)))
    (Gc : ℤ → SchwartzMap Plane ℂ)
    (hGc : ∀ n (x : Plane), Gc n x = ∫ ξ, ((k11eV n : ℂ))⁻¹ * η n (32 * ξ 0) *
      fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (Sc : ℤ → ℝ → SchwartzMap ℝ ℂ) (hSc : ∀ n x0 y, Sc n x0 y = Gc n (point x0 y))
    (K : ℤ) (x : Plane) :
    ENNReal.ofReal ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) * (1 - β (ξ 0 - t)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - Nv)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖ ≤
      ENNReal.ofReal (Real.pi ^ 2) * (2 * ENNReal.ofReal CΦ *
          Hunt.maximalE (carleson1 (S0 (x 0))) (x 1) +
        ∑' n, ENNReal.ofReal (k11eV n) * (2 * ENNReal.ofReal CΦ *
          Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1))) := by
  set Φ : ℝ → ℂ := fun v ↦ β (v / 32) with hΦ
  set s : ℝ := pow2 K.toNat with hs
  have hs0 : 0 < s := pow2_pos _
  set N : ℝ := Nv with hN
  set A : Plane → ℂ := fun ξ ↦ (lowHilbertSymbol β 1 N (ξ 1) - lowHilbertSymbol β s N (ξ 1)) *
    fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1) with hA
  have hc0 : Continuous (fun ξ : Plane ↦ ξ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun ξ : Plane ↦ ξ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  obtain ⟨hl1m, hl1b⟩ := k11e_low_meas_bdd hβ Bβ hBβ 1 N
  obtain ⟨hlsm, hlsb⟩ := k11e_low_meas_bdd hβ Bβ hBβ s N
  have hAm : Measurable A := by
    refine ((((hl1m.comp hc1.measurable).sub (hlsm.comp hc1.measurable)).mul
      (k11_fourier2_cont f).measurable).mul ?_)
    exact (continuous_character.comp (by fun_prop)).measurable
  have hAb : ∀ ξ, ‖A ξ‖ ≤ 2 * Bβ * ‖fourier2 f ξ‖ := by
    intro ξ
    simp only [hA, norm_mul, norm_character, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    linarith [hl1b (ξ 1), hlsb (ξ 1)]
  have hAi : Integrable A :=
    ((k11_fourier2_int f).norm.const_mul (2 * Bβ)).mono' hAm.aestronglyMeasurable
      (ae_of_all _ hAb)
  have hmulint : ∀ h : ℝ → ℂ, Measurable h → ∀ B : ℝ, (∀ ξ, ‖h ξ‖ ≤ B) →
      Integrable (fun ξ : Plane ↦ h (ξ 0) * A ξ) := by
    intro h hm B hb
    refine (hAi.norm.const_mul B).mono' ((hm.comp hc0.measurable).mul hAm).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  -- the integrand
  have hint : ∀ ξ : Plane, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t) : ℂ) *
      (1 - β (ξ 0 - t)) * (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - Nv)) * fourier2 f ξ *
      character (x 0 * ξ 0 + x 1 * ξ 1) =
      -(Real.pi : ℂ) ^ 2 * (highHilbertSymbol Φ 32 0 (ξ 0) * A ξ -
        (highHilbertSymbol Φ 32 0 (ξ 0) - highHilbertSymbol Φ 32 t (ξ 0)) * A ξ) := by
    intro ξ
    rw [k11e_horiz_symbol β t (ξ 0), k11e_tele β K N (ξ 1)]
    simp only [hA]; ring
  -- dominated convergence for the mode expansion
  set F : ℤ → Plane → ℂ := fun n ξ ↦ ph n * η n (32 * ξ 0) * A ξ with hF
  have hsum : HasSum (fun n ↦ ∫ ξ, F n ξ)
      (∫ ξ, (highHilbertSymbol Φ 32 0 (ξ 0) - highHilbertSymbol Φ 32 t (ξ 0)) * A ξ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n ξ ↦ C0 * k11eV n * ‖A ξ‖) (fun n ↦ ?_) (fun n ↦ ae_of_all _ fun ξ ↦ ?_)
      (ae_of_all _ fun ξ ↦ ?_) ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact (aestronglyMeasurable_const.mul
        ((hηc n).comp (continuous_const.mul hc0)).aestronglyMeasurable).mul hAm.aestronglyMeasurable
    · simp only [hF, norm_mul, hph, one_mul]
      exact mul_le_mul_of_nonneg_right (hC0 n _) (norm_nonneg _)
    · exact (k11_summable.mul_left C0).mul_right _
    · have : (fun ξ ↦ ∑' n, C0 * k11eV n * ‖A ξ‖) = fun ξ ↦ (∑' n, C0 * k11eV n) * ‖A ξ‖ :=
        funext fun ξ ↦ tsum_mul_right
      rw [this]; exact hAi.norm.const_mul _
    · simpa [hF, mul_assoc] using (hηs (ξ 0)).mul_right (A ξ)
  have hFn : ∀ n, ∫ ξ, F n ξ = ph n * ((k11eV n : ℂ) *
      ∫ ξ, ((k11eV n : ℂ))⁻¹ * η n (32 * ξ 0) * A ξ) := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hv : (k11eV n : ℂ) ≠ 0 := by exact_mod_cast (k11e_V_pos n).ne'
    simp only [hF]
    field_simp
  -- assemble
  have hm0i := hmulint _ hm0m B0 hm0b
  have hdi : Integrable (fun ξ : Plane ↦
      (highHilbertSymbol Φ 32 0 (ξ 0) - highHilbertSymbol Φ 32 t (ξ 0)) * A ξ) :=
    hmulint _ (hm0m.sub hmtm) (B0 + B0) fun ξ ↦ (norm_sub_le _ _).trans (add_le_add (hm0b _) (hmtb _))
  rw [integral_congr_ae (ae_of_all _ hint), integral_const_mul, integral_sub hm0i hdi,
    ← hsum.tsum_eq, ofReal_norm, enorm_mul]
  have hpi : ‖-(Real.pi : ℂ) ^ 2‖ₑ = ENNReal.ofReal (Real.pi ^ 2) := by
    rw [← ofReal_norm, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hpi]
  gcongr
  refine (enorm_sub_le).trans (add_le_add ?_ ((enorm_tsum_le_tsum_enorm).trans ?_))
  · exact k11e_sym_bound hβ Bβ hBβ CΦ hCΦ f _ hm0m B0 hm0b G0 hG0 S0 hS0 s N hs0 x
  · refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [hFn n, enorm_mul, enorm_mul, ← ofReal_norm (ph n), hph n, ENNReal.ofReal_one, one_mul,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n)]
    gcongr
    have hcb : ∀ ξ, ‖((k11eV n : ℂ))⁻¹ * η n (32 * ξ)‖ ≤ C0 := by
      intro ξ
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n),
        inv_mul_le_iff₀ (k11e_V_pos n)]
      have := hC0 n (32 * ξ)
      linarith [mul_comm C0 (k11eV n)]
    have := k11e_sym_bound hβ Bβ hBβ CΦ hCΦ f _ (hcm n) C0 hcb (Gc n) (hGc n) (Sc n) (hSc n)
      s N hs0 x
    simpa only [hA, mul_assoc] using this

theorem k12s_bt21 (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∀ p : ℝ, 1 < p → ∃ C > 0, ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℝ) (K : ℤ),
      (∀ t ∈ T, t ∈ Ico (1 : ℝ) 2) →
      nonnegativeLpNorm volume p (fun x : Plane ↦ ⨆ t ∈ T, ENNReal.ofReal
        ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t ^ 2) : ℂ) * (1 - β (ξ 0 - t ^ 2)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  intro p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨hH1, hH2⟩ := Hunt.carleson_hilbert_and_smooth_truncation
  obtain ⟨CH, -, hCH⟩ := hH1 p hp
  obtain ⟨Bβ, hBβ0, hBβ⟩ := k11e_beta_bdd hβ
  obtain ⟨CΦ, -, hCΦ'⟩ := hH2 β hβ.1 (k11e_beta_hcs hβ)
  have hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x := fun g s N x hs ↦
    (hCΦ' g s N x hs).1
  obtain ⟨hΦsc, hΦ1⟩ := k11e_Phi hβ
  obtain ⟨CΨ, -, hCΨ'⟩ := hH2 (fun v ↦ β (v / 32)) hΦsc.1 hΦsc.2.1
  have hCΨ : ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      ENNReal.ofReal ‖multiplier1 (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0) g x‖ ≤
        carleson1 g x + ENNReal.ofReal CΨ * Hunt.maximalE (carleson1 g) x := fun g x ↦
    (hCΨ' g 32 0 x (by norm_num)).2
  obtain ⟨η, hηsc0, hηdec, -, hηsum, -⟩ :=
    bounded_shift_smooth_decoupling (fun v ↦ β (v / 32)) hΦsc hΦ1 128 (by norm_num)
  have hηsc : ∀ n, smoothCompact (η n) (Icc (-137) 137) := fun n ↦ by
    have := hηsc0 n; norm_num at this; exact this
  obtain ⟨C0, -, hC0'⟩ := hηdec 0 2
  obtain ⟨C1, -, hC1'⟩ := hηdec 1 2
  have hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n := fun n u ↦ by
    have := hC0' n u; simpa [k11eV] using this
  have hC1 : ∀ n u, ‖deriv (η n) u‖ ≤ C1 * k11eV n := fun n u ↦ by
    have := hC1' n u; simpa [k11eV, iteratedDeriv_one] using this
  have hΦc : Continuous (fun v ↦ β (v / 32)) := (hΦsc.1 0).continuous
  have hBΦ : ∀ u, ‖(fun v ↦ β (v / 32)) u‖ ≤ Bβ := fun u ↦ hBβ _
  obtain ⟨hm0m, hm0b⟩ := k07_hs _ hΦc Bβ hBΦ 32 0
  -- the coefficient symbols
  set cf : ℤ → ℝ → ℂ := fun n ξ ↦ ((k11eV n : ℂ))⁻¹ * η n (32 * ξ) with hcf
  have hcfp := fun n ↦ k12s_coef_props (η n) (hηsc n) ((k11eV n : ℂ))⁻¹
  set D : ℝ≥0∞ := ENNReal.ofReal (32 * C1) * ENNReal.ofReal 10 with hD
  have hcfD : ∀ n, ∫⁻ τ, ‖deriv (cf n) τ‖ₑ ≤ D := by
    intro n
    refine k12s_coef_deriv_int (η n) (hηsc n) _ C1 fun u ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n),
      inv_mul_le_iff₀ (k11e_V_pos n)]
    have := hC1 n u
    linarith [mul_comm C1 (k11eV n)]
  have hcfb : ∀ n ξ, ‖cf n ξ‖ ≤ C0 := by
    intro n ξ
    simp only [hcf]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (k11e_V_pos n),
      inv_mul_le_iff₀ (k11e_V_pos n)]
    have := hC0 n (32 * ξ)
    linarith [mul_comm C0 (k11eV n)]
  -- constants
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ 2) * (2 * ENNReal.ofReal CΦ) with hc
  set W : ℝ≥0∞ := ∑' n, ENNReal.ofReal (k11eV n) with hW
  have hWfin : W ≠ ⊤ := by
    rw [hW, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (k11e_V_pos n).le) k11_summable]
    exact ENNReal.ofReal_ne_top
  set Q : ℝ≥0∞ := ENNReal.ofReal (k11eCM p) * ENNReal.ofReal CH ^ p with hQ
  set K0 : ℝ≥0∞ := 2 ^ (p - 1) * (1 + ENNReal.ofReal CΨ ^ p * ENNReal.ofReal (k11eCM p)) *
    ENNReal.ofReal CH ^ p with hK0
  set Kc : ℝ≥0∞ := D ^ p * ENNReal.ofReal CH ^ p with hKc
  set Ktot : ℝ≥0∞ := c ^ p * 2 ^ (p - 1) * Q * (K0 + W ^ (p - 1) * (W * Kc)) with hKtot
  have hKfin : Ktot ≠ ⊤ := by
    have h1 : ∀ z : ℝ≥0∞, z ≠ ⊤ → z ^ p ≠ ⊤ := fun z hz ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le hz
    have h2 : ∀ z : ℝ≥0∞, z ≠ ⊤ → z ^ (p - 1) ≠ ⊤ := fun z hz ↦
      ENNReal.rpow_ne_top_of_nonneg (by linarith) hz
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) ?_
    · exact h1 _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    · exact h2 _ (by simp)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h1 _ ENNReal.ofReal_ne_top)
    · refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top (h2 _ hWfin) (ENNReal.mul_ne_top hWfin ?_)⟩
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (h2 _ (by simp))
          (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (h1 _ ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top⟩)) (h1 _ ENNReal.ofReal_ne_top)
      · exact ENNReal.mul_ne_top (h1 _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top)) (h1 _ ENNReal.ofReal_ne_top)
  refine ⟨Ktot.toReal ^ (1 / p) + 1, by positivity, fun f T K hT ↦ ?_⟩
  -- Schwartz data
  obtain ⟨G0, hG0⟩ := k11e_mult2 f _ (k11e_m0_tg hβ)
  choose S0 hS0 using fun x0 ↦ k11e_slice1 G0 x0
  choose Gc hGc using fun n ↦ k11e_mult2 f (cf n) (hcfp n).1
  choose Sc hSc using fun n x0 ↦ k11e_slice1 (Gc n) x0
  set M0 : Plane → ℝ≥0∞ := fun x ↦ Hunt.maximalE (carleson1 (S0 (x 0))) (x 1) with hM0
  set Mn : ℤ → Plane → ℝ≥0∞ := fun n x ↦ Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1) with hMn
  -- pointwise bound
  have hpt : ∀ x : Plane, (⨆ t ∈ T, ENNReal.ofReal
      ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t ^ 2) : ℂ) * (1 - β (ξ 0 - t ^ 2)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖) ≤
      c * (M0 x + ∑' n, ENNReal.ofReal (k11eV n) * Mn n x) := by
    intro x
    refine iSup₂_le fun t ht ↦ ?_
    obtain ⟨ht1, ht2⟩ := hT t ht
    obtain ⟨hmtm, hmtb⟩ := k07_hs _ hΦc Bβ hBΦ 32 (t ^ 2)
    have hηs : ∀ ξ : ℝ, HasSum (fun n : ℤ ↦
        character ((n : ℝ) * 32 * t ^ 2 / (2 * (128 + 2))) * η n (32 * ξ))
        (highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ξ -
          highHilbertSymbol (fun v ↦ β (v / 32)) 32 (t ^ 2) ξ) := by
      intro ξ
      have h := hηsum 32 (t ^ 2) 0 ξ (by norm_num)
        (by rw [sub_zero, abs_of_pos (by positivity)]; nlinarith)
      simp only [sub_zero] at h
      exact h
    refine (k12s_pointwise hβ Bβ hBβ CΦ hCΦ f η (fun n ↦ ((hηsc n).1 0).continuous) C0 hC0 (t ^ 2) t
      (fun n ↦ character ((n : ℝ) * 32 * t ^ 2 / (2 * (128 + 2)))) (fun n ↦ norm_character _) hηs
      (1 + Bβ) hm0m hm0b hmtm hmtb G0 hG0 S0 hS0 (fun n ↦ (hcfp n).2.1) Gc hGc Sc hSc K x).trans
      (le_of_eq ?_)
    have e : ∀ n : ℤ, ENNReal.ofReal (k11eV n) * (2 * ENNReal.ofReal CΦ *
        Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1)) = 2 * ENNReal.ofReal CΦ *
        (ENNReal.ofReal (k11eV n) * Hunt.maximalE (carleson1 (Sc n (x 0))) (x 1)) := fun n ↦ by ring
    simp_rw [e]
    rw [ENNReal.tsum_mul_left]
    simp only [hM0, hMn, hc]
    ring
  -- integrated bounds
  set I : ℝ≥0∞ := ∫⁻ z, ‖f z‖ₑ ^ p with hI
  set w : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (k11eV n) with hw
  set Z0 : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ y, ‖G0 (point u y)‖ₑ ^ p with hZ0
  set Zn : ℤ → ℝ → ℝ≥0∞ := fun n u ↦ ∫⁻ y, ‖Gc n (point u y)‖ₑ ^ p with hZn
  have hZ0m : Measurable Z0 :=
    ((G0.continuous.comp k11_point_cont).measurable.enorm.pow_const p).lintegral_prod_right'
  have hZnm : ∀ n, Measurable (Zn n) := fun n ↦
    (((Gc n).continuous.comp k11_point_cont).measurable.enorm.pow_const p).lintegral_prod_right'
  have h0 : ∫⁻ u, Z0 u ≤ K0 * I :=
    k11e_plane_mult p f _ hm0m (1 + Bβ) hm0b G0 hG0 K0 fun T' ↦
      (k11e_slice_m0 p hp CH hCH _ CΨ hCΨ T').trans (le_of_eq (by rw [hK0]; ring))
  have hn : ∀ n, ∫⁻ u, Zn n u ≤ Kc * I := fun n ↦
    k11e_plane_mult p f (cf n) (hcfp n).2.1 C0 (hcfb n) (Gc n) (hGc n) Kc fun T' ↦
      (k11e_slice_c p hp CH hCH (cf n) (hcfp n).2.2.1 (hcfp n).2.2.2.1 D (hcfD n) T').trans
        (le_of_eq (by rw [hKc]; ring))
  have hinner : ∀ u : ℝ, ∫⁻ v, (c * (M0 (point u v) + ∑' n, w n * Mn n (point u v))) ^ p ≤
      c ^ p * 2 ^ (p - 1) * Q * (Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) := by
    intro u
    have ha : ∀ v, M0 (point u v) = Hunt.maximalE (carleson1 (S0 u)) v := fun v ↦ by
      simp only [hM0, Maximal.m02_point0, Maximal.m02_point1]
    have hb : ∀ n v, Mn n (point u v) = Hunt.maximalE (carleson1 (Sc n u)) v := fun n v ↦ by
      simp only [hMn, Maximal.m02_point0, Maximal.m02_point1]
    simp only [ha, hb]
    have ham : Measurable (fun v ↦ Hunt.maximalE (carleson1 (S0 u)) v ^ p) :=
      (Maximal.m02_max1_measurable _).pow_const p
    have hbm : ∀ n, Measurable (fun v ↦ Hunt.maximalE (carleson1 (Sc n u)) v ^ p) := fun n ↦
      (Maximal.m02_max1_measurable _).pow_const p
    have hpt2 : ∀ v, (c * (Hunt.maximalE (carleson1 (S0 u)) v +
        ∑' n, w n * Hunt.maximalE (carleson1 (Sc n u)) v)) ^ p ≤
        c ^ p * 2 ^ (p - 1) * (Hunt.maximalE (carleson1 (S0 u)) v ^ p +
          W ^ (p - 1) * ∑' n, w n * Hunt.maximalE (carleson1 (Sc n u)) v ^ p) := by
      intro v
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
      gcongr
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le).trans ?_
      gcongr
      exact k11e_holder_tsum w _ p hp.le
    refine (lintegral_mono hpt2).trans ?_
    have hsm : Measurable (fun v ↦ Hunt.maximalE (carleson1 (S0 u)) v ^ p +
        W ^ (p - 1) * ∑' n, w n * Hunt.maximalE (carleson1 (Sc n u)) v ^ p) :=
      ham.add ((Measurable.tsum fun n ↦ (hbm n).const_mul _).const_mul _)
    rw [lintegral_const_mul _ hsm, lintegral_add_left ham, lintegral_const_mul _
      (Measurable.tsum fun n ↦ (hbm n).const_mul _),
      lintegral_tsum fun n ↦ ((hbm n).const_mul _).aemeasurable]
    simp only [lintegral_const_mul _ (hbm _)]
    have hv0 := k11e_vert_Lp p hp CH hCH (S0 u)
    have hvn := fun n ↦ k11e_vert_Lp p hp CH hCH (Sc n u)
    simp only [hS0, hSc] at hv0 hvn
    calc c ^ p * 2 ^ (p - 1) * ((∫⁻ v, Hunt.maximalE (carleson1 (S0 u)) v ^ p) +
          W ^ (p - 1) * ∑' n, w n * ∫⁻ v, Hunt.maximalE (carleson1 (Sc n u)) v ^ p)
        ≤ c ^ p * 2 ^ (p - 1) * (Q * Z0 u + W ^ (p - 1) * ∑' n, w n * (Q * Zn n u)) := by
          gcongr with n
          · exact hv0.trans (le_of_eq (by rw [hQ]; ring))
          · exact (hvn n).trans (le_of_eq (by rw [hQ]; ring))
      _ = c ^ p * 2 ^ (p - 1) * Q * (Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) := by
          have e : ∀ n, w n * (Q * Zn n u) = Q * (w n * Zn n u) := fun n ↦ by ring
          simp_rw [e]
          rw [ENNReal.tsum_mul_left]
          ring
  have hmain : ∫⁻ x : Plane, (⨆ t ∈ T, ENNReal.ofReal
      ‖∫ ξ, (Real.pi : ℂ) * Complex.I * (realSign (ξ 0 - t ^ 2) : ℂ) * (1 - β (ξ 0 - t ^ 2)) *
          (∑ k ∈ Finset.Icc (1 : ℤ) K, qk β k (ξ 1 - t)) * fourier2 f ξ *
          character (x 0 * ξ 0 + x 1 * ξ 1)‖) ^ p ≤ Ktot * I := by
    calc _ ≤ ∫⁻ x, (c * (M0 x + ∑' n, w n * Mn n x)) ^ p :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp0.le
      _ ≤ ∫⁻ u, ∫⁻ v, (c * (M0 (point u v) + ∑' n, w n * Mn n (point u v))) ^ p :=
          k11e_plane_le _
      _ ≤ ∫⁻ u, c ^ p * 2 ^ (p - 1) * Q * (Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) :=
          lintegral_mono hinner
      _ = c ^ p * 2 ^ (p - 1) * Q * ((∫⁻ u, Z0 u) + W ^ (p - 1) * ∑' n, w n * ∫⁻ u, Zn n u) := by
          have hsm : Measurable (fun u ↦ Z0 u + W ^ (p - 1) * ∑' n, w n * Zn n u) :=
            hZ0m.add ((Measurable.tsum fun n ↦ (hZnm n).const_mul _).const_mul _)
          rw [lintegral_const_mul _ hsm, lintegral_add_left hZ0m,
            lintegral_const_mul _ (Measurable.tsum fun n ↦ (hZnm n).const_mul _),
            lintegral_tsum fun n ↦ ((hZnm n).const_mul _).aemeasurable]
          simp only [lintegral_const_mul _ (hZnm _)]
      _ ≤ c ^ p * 2 ^ (p - 1) * Q * (K0 * I + W ^ (p - 1) * ∑' n, w n * (Kc * I)) := by
          gcongr with n
          exact hn n
      _ = Ktot * I := by
          rw [ENNReal.tsum_mul_right, hKtot]
          ring
  have hfin := k11e_lp_of_pow volume p hp0 _ f f.continuous.aestronglyMeasurable Ktot.toReal
    ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hKfin]; exact hmain)
  refine hfin.trans ?_
  gcongr
  linarith

/-- **Bounded term for the second cone**: the `k`-independent term with horizontal edge `t²` and
    vertical annular sum at `t`, `t ∈ [1,2)`, is bounded on `L^p` uniformly in `T` and `K`
    (`k12s_bt21`: the proof of `k11_bounded_term` with `k11e_pointwise` generalized to a
    vertical parameter `N` (`k12s_pointwise`) and `bounded_shift_smooth_decoupling` with
    `D = 128`). -/
theorem k12s_second_bounded_term (β : ℝ → ℂ) (hβ : IsK01Cutoff β) : k12sRepE β 2 1 := by
  intro p hp
  obtain ⟨C, hC, h⟩ := k12s_bt21 β hβ p hp
  exact ⟨C, hC, fun f T K hT ↦ by simpa only [pow_one] using h f T K hT⟩

/-- **Second-cone representation** (`first_cone_constructed_packet_representation` with the
    coordinates interchanged): the representation of the first
    cone of the curve `(t², t)` at unit band, vertical parameter `N = t ∈ [1,2)`,
    horizontal parameter `γ(N) = N²`. -/
theorem k12s_second_cone_representation (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    (∀ χ₀ ρ b₀, k12sAux χ₀ ρ b₀ → k12sRepBC β χ₀ ρ b₀ 2 1) ∧ k12sRepE β 2 1 := by
  refine ⟨fun χ₀ ρ b₀ ⟨hχ, hρ, hρ1, hb, hreal, hb1⟩ ↦ ⟨fun k t ξ₁ hk ht ↦ ?_,
    fun k t f x hk ht ↦ ?_⟩, k12s_second_bounded_term β hβ⟩
  · intro m b
    obtain ⟨-, hK01⟩ := annular_cutoff_with_grid_margin
    obtain ⟨-, -, -, -, hqk, -, -⟩ := hK01 β hβ
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hv := k11_vertical β hβ χ₀ hχ ρ hρ hρ1 m (Real.sqrt t) ξ₁
    simp only [Real.sq_sqrt ht0] at hv
    rw [← pow_one t] at hv
    rw [hqk k]
    exact hv
  · have ht0 : 0 ≤ t ^ 1 := by rw [pow_one]; linarith [ht.1]
    exact k12s_packet β hβ χ₀ hχ ρ hρ hρ1 b₀ hb hreal hb1 k (t ^ 2) (t ^ 1) ht0 f x

/-! ## The two analytic steps and the assembly -/

/-- The first-cone bounded symbol is `¼ · H_{≥}(ξ₀) · L(ξ₁)`, a high-pass Hilbert symbol at
    horizontal scale `λ₀ = 2^{e₀ℓ}` times a low-pass Hilbert symbol at vertical scale `λ₁`. -/
lemma k12b_sym {β : ℝ → ℂ} (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) :
    k12sBsym β e₀ e₁ t ξ =
      (1 / 4 : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (32 / pow2 ((e₀ : ℤ) * bandIndex t))
          (t ^ e₀) (ξ 0) *
        lowHilbertSymbol β (1 / pow2 ((e₁ : ℤ) * bandIndex t)) (t ^ e₁) (ξ 1) := by
  have h0 : 0 < pow2 ((e₀ : ℤ) * bandIndex t) := pow2_pos _
  have h1 : 0 < pow2 ((e₁ : ℤ) * bandIndex t) := pow2_pos _
  unfold k12sBsym k12dV highHilbertSymbol lowHilbertSymbol hilbertSymbol
  beta_reduce
  have r0 : realSign ((ξ 0 - t ^ e₀) / pow2 ((e₀ : ℤ) * bandIndex t)) = realSign (ξ 0 - t ^ e₀) := by
    rw [div_eq_inv_mul, k01_realSign_mul (inv_pos.2 h0)]
  have r1 : realSign ((ξ 1 - t ^ e₁) / pow2 ((e₁ : ℤ) * bandIndex t)) = realSign (ξ 1 - t ^ e₁) := by
    rw [div_eq_inv_mul, k01_realSign_mul (inv_pos.2 h1)]
  have b0 : 32 / pow2 ((e₀ : ℤ) * bandIndex t) * (ξ 0 - t ^ e₀) / 32 =
      (ξ 0 - t ^ e₀) / pow2 ((e₀ : ℤ) * bandIndex t) := by field_simp
  have b1 : 1 / pow2 ((e₁ : ℤ) * bandIndex t) * (ξ 1 - t ^ e₁) =
      (ξ 1 - t ^ e₁) / pow2 ((e₁ : ℤ) * bandIndex t) := by field_simp
  rw [r0, r1, b0, b1]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `Hunt.maximalE ∘ carleson1` of the vertical slices is the coordinate composition. -/
lemma k12b_W_eq (G : Plane → ℂ) (x : Plane) (S : ℝ → ℂ) (hS : ∀ y, S y = G (point (x 0) y)) :
    Hunt.maximalE (carleson1 S) (x 1) =
      Vector.q09_cmax 1 (Vector.coordCarleson 1 G) x := by
  have hS' : S = fun y ↦ G (point (x 0) y) := funext hS
  subst hS'
  have e : (fun y ↦ Vector.coordCarleson 1 G (Vector.slice 1 x y)) =
      carleson1 (fun y ↦ G (point (x 0) y)) := by
    funext y
    simp [Vector.coordCarleson, Vector.slice]
  unfold Vector.q09_cmax
  rw [e]
  rfl

/-- One-dimensional convolution form of a horizontal multiplier. -/
lemma k12b_conv1 (k0 σ0 : ℝ → ℂ) (hk0c : Continuous k0) (hk0i : Integrable k0)
    (hσ0 : ∀ η, ∫ u, k0 u * character (-u * η) = σ0 η)
    (h : Plane → ℂ) (hh : Integrable h) (x : Plane) :
    ‖∫ ξ, σ0 (ξ 0) * h ξ * character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ∫⁻ u, ‖k0 u‖ₑ * ‖∫ ξ, h ξ * character ((x 0 - u) * ξ 0 + x 1 * ξ 1)‖ₑ := by
  set P : Plane → ℝ → ℂ := fun ξ u ↦
    h ξ * k0 u * character ((x 0 - u) * ξ 0 + x 1 * ξ 1) with hP
  have hPc : Continuous (fun q : Plane × ℝ ↦ character ((x 0 - q.2) * q.1 0 + x 1 * q.1 1)) := by
    refine continuous_character.comp ?_
    exact ((continuous_const.sub continuous_snd).mul (k02_c0.comp continuous_fst)).add
      (continuous_const.mul (k02_c1.comp continuous_fst))
  have hPi : Integrable (Function.uncurry P) (volume.prod volume) := by
    have m1 : AEStronglyMeasurable (fun q : Plane × ℝ ↦ h q.1) (volume.prod volume) :=
      hh.aestronglyMeasurable.comp_fst
    have m2 : AEStronglyMeasurable (fun q : Plane × ℝ ↦ k0 q.2) (volume.prod volume) :=
      (hk0c.comp continuous_snd).aestronglyMeasurable
    have i1 : Integrable (fun q : Plane × ℝ ↦ ‖h q.1‖ * ‖k0 q.2‖) (volume.prod volume) :=
      hh.norm.mul_prod hk0i.norm
    refine i1.mono' ((m1.mul m2).mul hPc.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    show ‖h q.1 * k0 q.2 * character ((x 0 - q.2) * q.1 0 + x 1 * q.1 1)‖ ≤ ‖h q.1‖ * ‖k0 q.2‖
    rw [norm_mul, norm_mul, norm_character, mul_one]
  have e1 : ∫ ξ, σ0 (ξ 0) * h ξ * character (x 0 * ξ 0 + x 1 * ξ 1) = ∫ ξ, ∫ u, P ξ u := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only
    rw [← hσ0 (ξ 0), ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [hP]
    have hc : character ((x 0 - u) * ξ 0 + x 1 * ξ 1) =
        character (-u * ξ 0) * character (x 0 * ξ 0 + x 1 * ξ 1) := by
      rw [← character_add]; congr 1; ring
    rw [hc]; ring
  rw [e1, integral_integral_swap hPi]
  have e2 : ∀ u, ∫ ξ, P ξ u = k0 u * ∫ ξ, h ξ * character ((x 0 - u) * ξ 0 + x 1 * ξ 1) := by
    intro u
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hP]; ring
  simp_rw [e2]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun u ↦ ?_
  rw [enorm_mul]

/-- A kernel with the majorant `A r (1 + (r u)²)⁻¹` is dominated by the horizontal maximal
    function. -/
lemma k12b_kmax (W : Plane → ℝ≥0∞) (hW : Measurable W) (k : ℝ → ℂ) (A r : ℝ) (hr : 0 < r)
    (hA : 0 ≤ A) (hk : ∀ u, ‖k u‖ ≤ A * (r * (1 + (r * u) ^ 2)⁻¹)) (x : Plane) :
    ∫⁻ u, ‖k u‖ₑ * W (point (x 0 - u) (x 1)) ≤
      ENNReal.ofReal (16 * A) * Vector.q09_cmax 0 W x := by
  set g : ℝ → ℝ≥0∞ := fun y ↦ W (point y (x 1)) with hg
  have hgm : Measurable g := hW.comp (Maximal.m02_point_meas_right _)
  have hM : Vector.q09_cmax 0 W x = Maximal.maximal1E g (x 0) := by
    unfold Vector.q09_cmax
    congr 1
  set I : ℕ → ℝ → ℝ≥0∞ := fun j u ↦
    (Icc (-(2 ^ j / r)) (2 ^ j / r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) u with hI
  set c : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (4 * (1/4 : ℝ) ^ j * r) with hc
  have hmI : ∀ j, Measurable (I j) := fun j ↦ measurable_const.indicator measurableSet_Icc
  have hgs : Measurable (fun u ↦ g (x 0 - u)) := hgm.comp (measurable_const.sub measurable_id)
  have hb : ∀ u, ‖k u‖ₑ ≤ ENNReal.ofReal A * ∑' j, c j * I j u := by
    intro u
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖k u‖ ≤ ENNReal.ofReal (A * (r * (1 + (r * u) ^ 2)⁻¹)) :=
          ENNReal.ofReal_le_ofReal (hk u)
      _ = ENNReal.ofReal A * ENNReal.ofReal (r * (1 + (r * u) ^ 2)⁻¹) := ENNReal.ofReal_mul hA
      _ ≤ _ := by gcongr; exact k02_dyad r u hr
  have hterm : ∀ j, ∫⁻ u, I j u * g (x 0 - u) ≤
      ENNReal.ofReal (2 * (2 ^ j / r)) * Maximal.maximal1E g (x 0) := by
    intro j
    set a : ℝ := 2 ^ j / r with ha
    have ha0 : 0 < a := by positivity
    have e : (fun u ↦ I j u * g (x 0 - u)) =
        fun u ↦ (Icc (x 0 - a) (x 0 + a)).indicator g (x 0 - u) := by
      funext u
      simp only [hI]
      by_cases hu : u ∈ Icc (-a) a
      · have hu' : x 0 - u ∈ Icc (x 0 - a) (x 0 + a) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        rw [indicator_of_mem hu, indicator_of_mem hu', one_mul]
      · have hu' : x 0 - u ∉ Icc (x 0 - a) (x 0 + a) := by
          intro h; apply hu; exact ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [indicator_of_notMem hu, indicator_of_notMem hu', zero_mul]
    rw [e, lintegral_sub_left_eq_self (fun y ↦ (Icc (x 0 - a) (x 0 + a)).indicator g y) (x 0),
      lintegral_indicator measurableSet_Icc]
    refine (Maximal.m02_int_le_max1E g (x 0) _ _ (by linarith) ⟨by linarith, by linarith⟩).trans
      (le_of_eq ?_)
    congr 2; ring
  have hsum : ∑' j : ℕ, c j * ENNReal.ofReal (2 * (2 ^ j / r)) = ENNReal.ofReal 16 := by
    have e : ∀ j : ℕ, c j * ENNReal.ofReal (2 * (2 ^ j / r)) = ENNReal.ofReal (8 * (1/2 : ℝ) ^ j) := by
      intro j
      simp only [hc]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : (1/4 : ℝ) ^ j * 2 ^ j = (1/2) ^ j := by rw [← mul_pow]; norm_num
      field_simp
      calc 4 * (1 / 4 : ℝ) ^ j * 2 * 2 ^ j = 8 * ((1/4 : ℝ) ^ j * 2 ^ j) := by ring
        _ = 8 * (1/2) ^ j := by rw [e1]
        _ = _ := by ring
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
    norm_num
  calc ∫⁻ u, ‖k u‖ₑ * W (point (x 0 - u) (x 1))
      ≤ ∫⁻ u, (ENNReal.ofReal A * ∑' j, c j * I j u) * g (x 0 - u) :=
        lintegral_mono fun u ↦ by gcongr; exact hb u
    _ = ENNReal.ofReal A * ∑' j, c j * ∫⁻ u, I j u * g (x 0 - u) := by
        have : ∀ u, (ENNReal.ofReal A * ∑' j, c j * I j u) * g (x 0 - u) =
            ENNReal.ofReal A * ∑' j, c j * (I j u * g (x 0 - u)) := by
          intro u
          rw [mul_assoc, ← ENNReal.tsum_mul_right]
          congr 1; congr 1; funext j; ring
        simp_rw [this]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum (f := fun j u ↦ c j * (I j u * g (x 0 - u))) (fun j ↦
          (measurable_const.mul ((hmI j).mul hgs)).aemeasurable)]
        congr 1; congr 1; funext j
        exact lintegral_const_mul (c j) ((hmI j).mul hgs)
    _ ≤ ENNReal.ofReal A * ∑' j, c j * (ENNReal.ofReal (2 * (2 ^ j / r)) *
          Maximal.maximal1E g (x 0)) := by
        gcongr with j; exact hterm j
    _ = ENNReal.ofReal (16 * A) * Vector.q09_cmax 0 W x := by
        have : ∀ j, c j * (ENNReal.ofReal (2 * (2 ^ j / r)) * Maximal.maximal1E g (x 0)) =
            c j * ENNReal.ofReal (2 * (2 ^ j / r)) * Maximal.maximal1E g (x 0) := fun j ↦ by ring
        simp_rw [this]
        rw [ENNReal.tsum_mul_right, hsum, hM, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
        ring

lemma k12b_pow2_mul (e : ℕ) (ℓ : ℤ) : pow2 ((e : ℤ) * ℓ) = pow2 ℓ ^ e := by
  unfold pow2
  rw [mul_comm, zpow_mul, zpow_natCast]

lemma k12b_tau {e₀ : ℕ} (he : e₀ ≤ 2) {t : ℝ} (ht : 0 < t) :
    0 ≤ t ^ e₀ ∧ t ^ e₀ < 4 * pow2 ((e₀ : ℤ) * bandIndex t) := by
  obtain ⟨h0, h1, h2⟩ := k02_band_bounds ht
  refine ⟨by positivity, ?_⟩
  rw [k12b_pow2_mul]
  have hlt : t ^ e₀ ≤ (2 * pow2 (bandIndex t)) ^ e₀ :=
    pow_le_pow_left₀ ht.le h2.le e₀
  rw [mul_pow] at hlt
  interval_cases e₀
  · simp at hlt ⊢
  · simp at hlt ⊢; linarith
  · nlinarith [pow_pos h0 2]

/-- `H_{≥λ}(ξ) = m_μ(ξ) - β(ξ/λ) m_μ(ξ)` for `2μ ≤ λ`. -/
lemma k12b_split {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {μ l : ℝ} (hμ : 0 < μ) (hl : 2 * μ ≤ l)
    (ξ : ℝ) :
    highHilbertSymbol (fun v ↦ β (v / 32)) (32 / l) 0 ξ =
      highHilbertSymbol (fun v ↦ β (v / 32)) (32 / μ) 0 ξ -
        β ((ξ - 0) / l) * highHilbertSymbol (fun v ↦ β (v / 32)) (32 / μ) 0 ξ := by
  have hl0 : 0 < l := by linarith
  unfold highHilbertSymbol lowHilbertSymbol
  beta_reduce
  have a1 : 32 / l * (ξ - 0) / 32 = ξ / l := by field_simp; ring
  have a2 : 32 / μ * (ξ - 0) / 32 = ξ / μ := by field_simp; ring
  rw [a1, a2, sub_zero]
  have key : β (ξ / μ) * (1 - β (ξ / l)) = 0 := by
    by_cases h : 7/32 ≤ |ξ / μ|
    · rw [k02_beta_zero hβ h, zero_mul]
    · push Not at h
      have hξ : |ξ| < 7/32 * μ := by
        rw [abs_div, abs_of_pos hμ, div_lt_iff₀ hμ] at h; linarith
      have : |ξ / l| ≤ 5/32 := by
        rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]; nlinarith
      rw [k02_beta_one hβ this]; ring
  linear_combination (hilbertSymbol 0 ξ) * key

lemma k12b_meq (β : ℝ → ℂ) {μ : ℝ} (hμ : 0 < μ) :
    highHilbertSymbol (fun v ↦ β (v / (32 * μ))) 32 0 =
      highHilbertSymbol (fun v ↦ β (v / 32)) (32 / μ) 0 := by
  funext ξ
  unfold highHilbertSymbol lowHilbertSymbol
  beta_reduce
  congr 3
  field_simp

lemma k12b_mtg {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {μ : ℝ} (hμ : 0 < μ) :
    (highHilbertSymbol (fun v ↦ β (v / (32 * μ))) 32 0).HasTemperateGrowth := by
  have h1 := k11e_m0_tg hβ
  have hL : (fun ξ : ℝ ↦ μ⁻¹ * ξ).HasTemperateGrowth :=
    (μ⁻¹ • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  have e : highHilbertSymbol (fun v ↦ β (v / (32 * μ))) 32 0 =
      highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ∘ (fun ξ : ℝ ↦ μ⁻¹ * ξ) := by
    funext ξ
    simp only [Function.comp]
    unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
    rw [sub_zero, sub_zero, k01_realSign_mul (inv_pos.2 hμ)]
    congr 4
    field_simp
  rw [e]
  exact h1.comp hL

/-- The vertical low-pass Hilbert multiplier after a horizontal multiplier `a`. -/
lemma k12b_D1 {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (CΦ : ℝ) (hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x)
    (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (Ba : ℝ) (hBa : ∀ ξ, ‖a ξ‖ ≤ Ba)
    (G : SchwartzMap Plane ℂ)
    (hG : ∀ x : Plane, G x = ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (r N : ℝ) (hr : 0 < r) (x : Plane) :
    ‖∫ ξ, a (ξ 0) * lowHilbertSymbol β r N (ξ 1) * fourier2 f ξ *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal CΦ * Vector.q09_cmax 1 (Vector.coordCarleson 1 G) x := by
  choose S hS using fun u ↦ k11e_slice1 G u
  rw [k11e_low_id hβ Bβ hBβ f a ha Ba hBa G hG S hS r N x, ← ofReal_norm]
  refine (hCΦ _ r N _ hr).trans (le_of_eq ?_)
  rw [k12b_W_eq G x (S (x 0)) (hS (x 0))]

/-- Kernel step: a horizontal low-pass kernel at any scale, composed with the vertical
    low-pass Hilbert multiplier, is dominated by `M⁽⁰⁾ M⁽¹⁾ C⁽¹⁾ G`. -/
lemma k12b_D2 {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (CΦ : ℝ) (hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x)
    (f : SchwartzMap Plane ℂ) (a : ℝ → ℂ) (ha : Measurable a) (Ba : ℝ) (hBa : ∀ ξ, ‖a ξ‖ ≤ Ba)
    (G : SchwartzMap Plane ℂ)
    (hG : ∀ x : Plane, G x = ∫ ξ, a (ξ 0) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (σ k : ℝ → ℂ) (D r : ℝ) (hk : k02KD σ k D r) (hr : 0 < r) (hD : 0 ≤ D)
    (r1 N : ℝ) (hr1 : 0 < r1) (x : Plane) :
    ‖∫ ξ, σ (ξ 0) * (a (ξ 0) * lowHilbertSymbol β r1 N (ξ 1) * fourier2 f ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1)‖ₑ ≤
      ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * D) *
        Vector.q09_cmax 0 (Vector.q09_cmax 1 (Vector.coordCarleson 1 G)) x) := by
  obtain ⟨hkc, hki, hkσ, hkb⟩ := hk
  obtain ⟨hLm, hLb⟩ := k11e_low_meas_bdd hβ Bβ hBβ r1 N
  have hBa0 : 0 ≤ Ba := (norm_nonneg _).trans (hBa 0)
  have hhi : Integrable (fun ξ : Plane ↦ a (ξ 0) * lowHilbertSymbol β r1 N (ξ 1) * fourier2 f ξ) := by
    refine ((k11_fourier2_int f).norm.const_mul (Ba * Bβ)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact (((ha.comp k02_c0.measurable).mul (hLm.comp k02_c1.measurable)).mul
        (k11_fourier2_cont f).measurable).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hBa _) (hLb _) (norm_nonneg _) hBa0)
        (norm_nonneg _)
  set W := Vector.q09_cmax 1 (Vector.coordCarleson 1 G) with hW
  have hWm : Measurable W := Vector.q09_cmax_meas 1 _ (Vector.q09_carl_meas 1 G)
  refine (k12b_conv1 k σ hkc hki hkσ _ hhi x).trans ?_
  calc ∫⁻ u, ‖k u‖ₑ * ‖∫ ξ, a (ξ 0) * lowHilbertSymbol β r1 N (ξ 1) * fourier2 f ξ *
          character ((x 0 - u) * ξ 0 + x 1 * ξ 1)‖ₑ
      ≤ ∫⁻ u, ‖k u‖ₑ * (ENNReal.ofReal CΦ * W (point (x 0 - u) (x 1))) := by
        refine lintegral_mono fun u ↦ ?_
        gcongr
        have h := k12b_D1 hβ Bβ hBβ CΦ hCΦ f a ha Ba hBa G hG r1 N hr1 (point (x 0 - u) (x 1))
        simp only [Maximal.m02_point0, Maximal.m02_point1] at h
        exact h
    _ = ENNReal.ofReal CΦ * ∫⁻ u, ‖k u‖ₑ * W (point (x 0 - u) (x 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun u ↦ ?_
        ring
    _ ≤ _ := by
        gcongr
        exact k12b_kmax W hWm k D r hr hD hkb x

/-- Dominated convergence sums the selector-mode integrals. -/
private lemma bounded_cone_mode_integrals
    (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ) (hηc : ∀ n, Continuous (η n))
    (C0 : ℝ) (hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n)
    (hηs : ∀ s t τ ξ : ℝ, 0 < s → s * |t - τ| ≤ 128 →
      HasSum (fun n : ℤ ↦ character ((n : ℝ) * s * (t - τ) / (2 * (128 + 2))) * η n (s * (ξ - τ)))
        (highHilbertSymbol Φ s τ ξ - highHilbertSymbol Φ s t ξ))
    (s τ : ℝ) (hs0 : 0 < s) (hsτ : s * |τ - 0| ≤ 128)
    (A : Plane → ℂ) (hAm : Measurable A) (hAi : Integrable A) :
    HasSum (fun n : ℤ ↦ ∫ ξ : Plane,
      character ((n : ℝ) * s * (τ - 0) / (2 * (128 + 2))) * η n (s * (ξ 0 - 0)) * A ξ)
      (∫ ξ, (highHilbertSymbol Φ s 0 (ξ 0) - highHilbertSymbol Φ s τ (ξ 0)) * A ξ) := by
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n ξ ↦ C0 * k11eV n * ‖A ξ‖) (fun n ↦ ?_) (fun n ↦ ae_of_all _ fun ξ ↦ ?_)
    (ae_of_all _ fun ξ ↦ ?_) ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (aestronglyMeasurable_const.mul
      ((hηc n).comp (continuous_const.mul (k02_c0.sub continuous_const))).aestronglyMeasurable).mul
        hAm.aestronglyMeasurable
  · simp only [norm_mul, norm_character, one_mul]
    exact mul_le_mul_of_nonneg_right (hC0 n _) (norm_nonneg _)
  · exact (k11_summable.mul_left C0).mul_right _
  · have : (fun ξ ↦ ∑' n, C0 * k11eV n * ‖A ξ‖) = fun ξ ↦ (∑' n, C0 * k11eV n) * ‖A ξ‖ :=
      funext fun ξ ↦ tsum_mul_right
    rw [this]; exact hAi.norm.const_mul _
  · exact (hηs s τ 0 (ξ 0) hs0 hsτ).mul_right (A ξ)

/-- Three coefficient estimates bound a difference of two terms and a mode sum. -/
private lemma bounded_cone_three_term_bound (u v : ℂ) (w : ℤ → ℂ)
    (CΦ Dβ : ℝ) (Dη : ℤ → ℝ) (hDη0 : ∀ n, 0 ≤ Dη n) (hDηs : Summable Dη)
    (W M N : ℝ≥0∞)
    (b1 : ‖u‖ₑ ≤ ENNReal.ofReal CΦ * W)
    (b2 : ‖v‖ₑ ≤ ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * Dβ) * M))
    (b3 : ∀ n, ‖w n‖ₑ ≤ ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * Dη n) * N)) :
    ENNReal.ofReal (1 / 4) * ‖u - v - ∑' n, w n‖ₑ ≤
      ENNReal.ofReal (CΦ / 4) *
        (W + ENNReal.ofReal (16 * Dβ) * M + ENNReal.ofReal (16 * ∑' n, Dη n) * N) := by
  have hT : ∑' n, ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * Dη n) * N) =
      ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * ∑' n, Dη n) * N) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by have := hDη0 n; positivity) (hDηs.mul_left 16)]
  calc ENNReal.ofReal (1 / 4) * ‖u - v - ∑' n, w n‖ₑ
      ≤ ENNReal.ofReal (1 / 4) * (‖u‖ₑ + ‖v‖ₑ + ∑' n, ‖w n‖ₑ) := by
        gcongr
        exact enorm_sub_le.trans (add_le_add enorm_sub_le enorm_tsum_le_tsum_enorm)
    _ ≤ ENNReal.ofReal (1 / 4) * (ENNReal.ofReal CΦ * W +
          ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * Dβ) * M) +
          ∑' n, ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * Dη n) * N)) := by
        exact mul_le_mul_right (add_le_add (add_le_add b1 b2) (ENNReal.tsum_le_tsum b3)) _
    _ = _ := by
        rw [hT, show CΦ / 4 = 1 / 4 * CΦ by ring,
          ENNReal.ofReal_mul (p := 1 / 4) (q := CΦ) (by norm_num)]
        ring

/-- **Pointwise bound, uniform over all bands.** For every `t > 0` (any band), the bounded
    part is dominated by `M⁽¹⁾C⁽¹⁾G_μ`, `M⁽⁰⁾M⁽¹⁾C⁽¹⁾G_μ` and `M⁽⁰⁾M⁽¹⁾C⁽¹⁾G₁`, where
    `G_μ = m_μ(D₀) f` and `G₁ = f`; none of them depends on the band. -/
lemma k12b_pointwise {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (CΦ : ℝ) (_hCΦ0 : 0 ≤ CΦ) (hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x)
    (η : ℤ → ℝ → ℂ) (hηc : ∀ n, Continuous (η n)) (C0 : ℝ) (hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n)
    (hηs : ∀ s t τ ξ : ℝ, 0 < s → s * |t - τ| ≤ 128 →
      HasSum (fun n : ℤ ↦ character ((n : ℝ) * s * (t - τ) / (2 * (128 + 2))) * η n (s * (ξ - τ)))
        (highHilbertSymbol (fun v ↦ β (v / 32)) s τ ξ - highHilbertSymbol (fun v ↦ β (v / 32)) s t ξ))
    (Dβ : ℝ) (hDβ0 : 0 ≤ Dβ) (hkβ : ∀ r : ℝ, 0 < r → ∃ k, k02KD (fun ξ ↦ β ((ξ - 0) / r)) k Dβ r)
    (Dη : ℤ → ℝ) (hDη0 : ∀ n, 0 ≤ Dη n)
    (hkη : ∀ (n : ℤ) (r : ℝ), 0 < r → ∃ k, k02KD (fun ξ ↦ η n ((ξ - 0) / r)) k (Dη n) r)
    (hDηs : Summable Dη)
    (μ : ℝ) (hμ : 0 < μ) (f : SchwartzMap Plane ℂ) (Gμ G1 : SchwartzMap Plane ℂ)
    (hGμ : ∀ x : Plane, Gμ x = ∫ ξ, highHilbertSymbol (fun v ↦ β (v / (32 * μ))) 32 0 (ξ 0) *
      fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1))
    (hG1 : ∀ x : Plane, G1 x = ∫ ξ, (fun _ ↦ (1 : ℂ)) (ξ 0) * fourier2 f ξ *
      character (x 0 * ξ 0 + x 1 * ξ 1))
    (e₀ e₁ : ℕ) (he : e₀ ≤ 2) (t : ℝ) (ht : 0 < t)
    (htμ : 2 * μ ≤ pow2 ((e₀ : ℤ) * bandIndex t)) (x : Plane) :
    ENNReal.ofReal ‖k12s_bnd β e₀ e₁ t f x‖ ≤
      ENNReal.ofReal (CΦ / 4) * (Vector.q09_cmax 1 (Vector.coordCarleson 1 Gμ) x +
        ENNReal.ofReal (16 * Dβ) *
          Vector.q09_cmax 0 (Vector.q09_cmax 1 (Vector.coordCarleson 1 Gμ)) x +
        ENNReal.ofReal (16 * ∑' n, Dη n) *
          Vector.q09_cmax 0 (Vector.q09_cmax 1 (Vector.coordCarleson 1 G1)) x) := by
  set Φ : ℝ → ℂ := fun v ↦ β (v / 32) with hΦ
  set l : ℝ := pow2 ((e₀ : ℤ) * bandIndex t) with hl
  have hl0 : 0 < l := pow2_pos _
  set s : ℝ := 32 / l with hs
  have hs0 : 0 < s := by positivity
  set τ : ℝ := t ^ e₀ with hτ
  set N : ℝ := t ^ e₁ with hN
  set r1 : ℝ := 1 / pow2 ((e₁ : ℤ) * bandIndex t) with hr1
  have hr10 : 0 < r1 := by have := pow2_pos ((e₁ : ℤ) * bandIndex t); positivity
  set m := highHilbertSymbol (fun v ↦ β (v / (32 * μ))) 32 0 with hmdef
  have hm : m = highHilbertSymbol Φ (32 / μ) 0 := k12b_meq β hμ
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  have hβc : Continuous β := (hβ.1 0).continuous
  obtain ⟨hmm, hmb⟩ := k07_hs (fun v ↦ β (v / (32 * μ))) (hβc.comp (by fun_prop)) Bβ
    (fun u ↦ hBβ _) 32 0
  obtain ⟨hH0m, hH0b⟩ := k07_hs Φ (hβc.comp (by fun_prop)) Bβ (fun u ↦ hBβ _) s 0
  obtain ⟨hHτm, hHτb⟩ := k07_hs Φ (hβc.comp (by fun_prop)) Bβ (fun u ↦ hBβ _) s τ
  obtain ⟨hLm, hLb⟩ := k11e_low_meas_bdd hβ Bβ hBβ r1 N
  set L := lowHilbertSymbol β r1 N with hLdef
  set A : Plane → ℂ := fun ξ ↦ L (ξ 1) * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)
    with hA
  have hAm : Measurable A :=
    ((hLm.comp k02_c1.measurable).mul (k11_fourier2_cont f).measurable).mul
      (continuous_character.comp (by fun_prop)).measurable
  have hAb : ∀ ξ, ‖A ξ‖ ≤ Bβ * ‖fourier2 f ξ‖ := by
    intro ξ
    simp only [hA, norm_mul, norm_character, mul_one]
    exact mul_le_mul_of_nonneg_right (hLb _) (norm_nonneg _)
  have hAi : Integrable A :=
    ((k11_fourier2_int f).norm.const_mul Bβ).mono' hAm.aestronglyMeasurable (ae_of_all _ hAb)
  have hmulint : ∀ h : ℝ → ℂ, Measurable h → ∀ B : ℝ, (∀ ξ, ‖h ξ‖ ≤ B) →
      Integrable (fun ξ : Plane ↦ h (ξ 0) * A ξ) := by
    intro h hh B hb
    refine (hAi.norm.const_mul B).mono' ((hh.comp k02_c0.measurable).mul hAm).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  -- the bounded part as an integral of `Hτ A`
  have hbnd : k12s_bnd β e₀ e₁ t f x =
      (1 / 4 : ℂ) * ∫ ξ, highHilbertSymbol Φ s τ (ξ 0) * A ξ := by
    unfold k12s_bnd
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [k12b_sym, hA]
    ring
  -- the splitting of `Hτ`
  have hβl : Measurable (fun ξ : ℝ ↦ β ((ξ - 0) / l)) := (hβc.comp (by fun_prop)).measurable
  have hpt : ∀ ξ0 : ℝ, highHilbertSymbol Φ s τ ξ0 =
      m ξ0 - β ((ξ0 - 0) / l) * m ξ0 -
        (highHilbertSymbol Φ s 0 ξ0 - highHilbertSymbol Φ s τ ξ0) := by
    intro ξ0
    have h := k12b_split hβ hμ htμ ξ0
    rw [hm]
    rw [show s = 32 / l from rfl] at *
    rw [← h]; ring
  have i1 := hmulint m hmm (1 + Bβ) hmb
  have i2 := hmulint (fun ξ0 ↦ β ((ξ0 - 0) / l) * m ξ0) (hβl.mul hmm) (Bβ * (1 + Bβ))
    (fun ξ0 ↦ by rw [norm_mul]; exact mul_le_mul (hBβ _) (hmb _) (norm_nonneg _) hBβ0)
  have i3 := hmulint (fun ξ0 ↦ highHilbertSymbol Φ s 0 ξ0 - highHilbertSymbol Φ s τ ξ0)
    (hH0m.sub hHτm) ((1 + Bβ) + (1 + Bβ))
    (fun ξ0 ↦ (norm_sub_le _ _).trans (add_le_add (hH0b _) (hHτb _)))
  have hexp : ∫ ξ, highHilbertSymbol Φ s τ (ξ 0) * A ξ =
      (∫ ξ, m (ξ 0) * A ξ) - (∫ ξ, (β ((ξ 0 - 0) / l) * m (ξ 0)) * A ξ) -
        ∫ ξ, (highHilbertSymbol Φ s 0 (ξ 0) - highHilbertSymbol Φ s τ (ξ 0)) * A ξ := by
    rw [← integral_sub i1 i2, ← integral_sub (f := fun ξ : Plane ↦ m (ξ 0) * A ξ -
      (β ((ξ 0 - 0) / l) * m (ξ 0)) * A ξ) (i1.sub i2) i3]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have h := hpt (ξ 0)
    linear_combination (A ξ) * h
  -- the mode expansion (dominated convergence)
  obtain ⟨hτ0, hτ4⟩ := k12b_tau he ht
  have hsτ : s * |τ - 0| ≤ 128 := by
    rw [sub_zero, abs_of_nonneg hτ0, hs, div_mul_eq_mul_div, div_le_iff₀ hl0]; linarith
  set ph : ℤ → ℂ := fun n ↦ character ((n : ℝ) * s * (τ - 0) / (2 * (128 + 2))) with hph
  set F : ℤ → Plane → ℂ := fun n ξ ↦ ph n * η n (s * (ξ 0 - 0)) * A ξ with hF
  have hsum : HasSum (fun n ↦ ∫ ξ, F n ξ)
      (∫ ξ, (highHilbertSymbol Φ s 0 (ξ 0) - highHilbertSymbol Φ s τ (ξ 0)) * A ξ) :=
    bounded_cone_mode_integrals Φ η hηc C0 hC0 hηs s τ hs0 hsτ A hAm hAi
  -- the three bounds
  set Wμ := Vector.q09_cmax 1 (Vector.coordCarleson 1 Gμ) with hWμ
  set W1 := Vector.q09_cmax 1 (Vector.coordCarleson 1 G1) with hW1
  have b1 : ‖∫ ξ, m (ξ 0) * A ξ‖ₑ ≤ ENNReal.ofReal CΦ * Wμ x := by
    have h := k12b_D1 hβ Bβ hBβ CΦ hCΦ f m hmm (1 + Bβ) hmb Gμ hGμ r1 N hr10 x
    refine le_of_eq_of_le ?_ h
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hA]; ring
  have b2 : ‖∫ ξ, (β ((ξ 0 - 0) / l) * m (ξ 0)) * A ξ‖ₑ ≤
      ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * Dβ) * Vector.q09_cmax 0 Wμ x) := by
    obtain ⟨k, hk⟩ := hkβ l hl0
    have h := k12b_D2 hβ Bβ hBβ CΦ hCΦ f m hmm (1 + Bβ) hmb Gμ hGμ _ k Dβ l hk hl0 hDβ0
      r1 N hr10 x
    refine le_of_eq_of_le ?_ h
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hA]; ring
  have b3 : ∀ n, ‖∫ ξ, F n ξ‖ₑ ≤
      ENNReal.ofReal CΦ * (ENNReal.ofReal (16 * Dη n) * Vector.q09_cmax 0 W1 x) := by
    intro n
    have hl32 : 0 < l / 32 := by positivity
    obtain ⟨k, hk⟩ := hkη n (l / 32) hl32
    have h := k12b_D2 hβ Bβ hBβ CΦ hCΦ f (fun _ ↦ (1 : ℂ)) measurable_const 1
      (fun _ ↦ by simp) G1 hG1 _ k (Dη n) (l / 32) hk hl32 (hDη0 n) r1 N hr10 x
    have e : ∫ ξ, F n ξ = ph n * ∫ ξ, η n ((ξ 0 - 0) / (l / 32)) *
        ((fun _ ↦ (1 : ℂ)) (ξ 0) * lowHilbertSymbol β r1 N (ξ 1) * fourier2 f ξ) *
        character (x 0 * ξ 0 + x 1 * ξ 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      have : s * (ξ 0 - 0) = (ξ 0 - 0) / (l / 32) := by rw [hs]; field_simp
      simp only [hF, hA, this]; ring
    rw [e, enorm_mul, ← ofReal_norm (ph n), hph, norm_character, ENNReal.ofReal_one, one_mul]
    exact h
  -- assemble
  rw [hbnd, hexp, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (_ - _ - _),
    ← hsum.tsum_eq]
  have hq : ENNReal.ofReal ‖(1 / 4 : ℂ)‖ = ENNReal.ofReal (1 / 4) := by norm_num
  rw [hq]
  exact bounded_cone_three_term_bound _ _ _ CΦ Dβ Dη hDη0 hDηs
    (Wμ x) (Vector.q09_cmax 0 Wμ x) (Vector.q09_cmax 0 W1 x) b1 b2 b3

lemma k12b_GLp (p : ℝ) (hp : 0 < p) (G f : SchwartzMap Plane ℂ) (K : ℝ≥0∞)
    (h : ∫⁻ u, ∫⁻ y, ‖G (point u y)‖ₑ ^ p ≤ K * ∫⁻ z, ‖f z‖ₑ ^ p) :
    nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal ‖G x‖) ≤
      K ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [← k02_nn_eLp p hp f]
  unfold nonnegativeLpNorm
  have hGm : Measurable (fun z ↦ ‖G z‖ₑ ^ p) := G.continuous.measurable.enorm.pow_const p
  simp_rw [ofReal_norm]
  rw [Maximal.m02_plane_int _ hGm, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

lemma k12b_int_le (φ : ℝ → ℂ) (B : ℝ) (hb : ∀ v, ‖φ v‖ ≤ B)
    (hz : ∀ v, v ∉ Icc (-137 : ℝ) 137 → φ v = 0) : ∫ v, ‖φ v‖ ≤ 274 * B := by
  have e : ∫ v, ‖φ v‖ = ∫ v in Icc (-137 : ℝ) 137, ‖φ v‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by rw [hz v hv, norm_zero]).symm
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-137 : ℝ) 137)
    (f := fun v ↦ ‖φ v‖) (C := B) (by simp) (fun v _ ↦ by rw [norm_norm]; exact hb v)
  rw [Real.volume_real_Icc] at h
  have := le_abs_self (∫ v in Icc (-137 : ℝ) 137, ‖φ v‖)
  rw [e]
  norm_num at h
  linarith

lemma k12b_max1 {p Cm : ℝ} (hM : ∀ (i : Fin 2) (n : ℕ) (G : Fin n → Plane → ℝ≥0∞),
      (∀ j, Measurable (G j)) →
      nonnegativeLpNorm volume p (Vector.sqFun fun j => Vector.q09_cmax i (G j)) ≤
        ENNReal.ofReal Cm * nonnegativeLpNorm volume p (Vector.sqFun G))
    (i : Fin 2) (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    nonnegativeLpNorm volume p (Vector.q09_cmax i F) ≤
      ENNReal.ofReal Cm * nonnegativeLpNorm volume p F := by
  have h := hM i 1 (fun _ ↦ F) (fun _ ↦ hF)
  simpa only [k02_sq_one] using h

lemma k12b_carl1 {p Cc : ℝ} (hC : ∀ (i : Fin 2) (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ),
      nonnegativeLpNorm volume p (Vector.sqFun fun j => Vector.coordCarleson i (f j)) ≤
        ENNReal.ofReal Cc *
          nonnegativeLpNorm volume p (Vector.sqFun fun j x => ENNReal.ofReal ‖f j x‖))
    (i : Fin 2) (G : SchwartzMap Plane ℂ) :
    nonnegativeLpNorm volume p (Vector.coordCarleson i G) ≤
      ENNReal.ofReal Cc * nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal ‖G x‖) := by
  have h := hC i 1 (fun _ ↦ G)
  simpa only [k02_sq_one] using h

/-- Kernel bounds and a uniform cone envelope give the finite-supremum Lp estimate. -/
private lemma bounded_cone_lp_from_kernel_data {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (Bβ : ℝ) (hBβ : ∀ u, ‖β u‖ ≤ Bβ)
    (CΦ : ℝ) (hCΦ0 : 0 ≤ CΦ) (hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x)
    (η : ℤ → ℝ → ℂ) (hηc : ∀ n, Continuous (η n)) (C0 : ℝ) (hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n)
    (hηs : ∀ s t τ ξ : ℝ, 0 < s → s * |t - τ| ≤ 128 →
      HasSum (fun n : ℤ ↦ character ((n : ℝ) * s * (t - τ) / (2 * (128 + 2))) * η n (s * (ξ - τ)))
        (highHilbertSymbol (fun v ↦ β (v / 32)) s τ ξ - highHilbertSymbol (fun v ↦ β (v / 32)) s t ξ))
    (Dβ : ℝ) (hDβ0 : 0 ≤ Dβ) (hkβ : ∀ r : ℝ, 0 < r → ∃ k, k02KD (fun ξ ↦ β ((ξ - 0) / r)) k Dβ r)
    (Dη : ℤ → ℝ) (hDη0 : ∀ n, 0 ≤ Dη n)
    (hkη : ∀ (n : ℤ) (r : ℝ), 0 < r → ∃ k, k02KD (fun ξ ↦ η n ((ξ - 0) / r)) k (Dη n) r)
    (hDηs : Summable Dη)
    (e₀ e₁ : ℕ) (he2 : e₀ ≤ 2) (p : ℝ) (hp : 1 < p)
    (CH : ℝ) (hCH : CarlesonBound p CH) (CΨ : ℝ)
    (hCΨ : ∀ (μ : ℝ), 0 < μ → ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      ENNReal.ofReal ‖multiplier1 (highHilbertSymbol (fun v ↦ β (v / (32 * μ))) 32 0) g x‖ ≤
        carleson1 g x + ENNReal.ofReal CΨ * Hunt.maximalE (carleson1 g) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℚ), (∀ t ∈ T, 0 < t) →
      nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, ENNReal.ofReal ‖k12s_bnd β e₀ e₁ (t : ℝ) f x‖) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  -- Lp constants
  obtain ⟨Cm, hCm, hM⟩ := Vector.q09_vec_max p hp
  obtain ⟨Cc, hCc, hC⟩ := Vector.q09_vec_carl p hp
  set Kμ : ℝ≥0∞ := 2 ^ (p - 1) * (1 + ENNReal.ofReal CΨ ^ p * ENNReal.ofReal (k11eCM p)) *
    ENNReal.ofReal CH ^ p with hKμ
  have hKμfin : Kμ ≠ ⊤ := by
    have h1 : ∀ z : ℝ≥0∞, z ≠ ⊤ → z ^ p ≠ ⊤ := fun z hz ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le hz
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) (h1 _ ENNReal.ofReal_ne_top)
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
    · exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (h1 _ ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top⟩
  set Q : ℝ≥0∞ := ENNReal.ofReal Cm * ENNReal.ofReal Cc with hQ
  set X : ℝ≥0∞ := ENNReal.ofReal (CΦ / 4) * (Q * Kμ ^ (1 / p) +
      ENNReal.ofReal (16 * Dβ) * (ENNReal.ofReal Cm * (Q * Kμ ^ (1 / p))) +
      ENNReal.ofReal (16 * ∑' n, Dη n) * (ENNReal.ofReal Cm * (Q * 1 ^ (1 / p)))) with hX
  have hXfin : X ≠ ⊤ := by
    have hK : Kμ ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hKμfin
    simp only [hX, hQ, ENNReal.one_rpow]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (by finiteness) hK, ?_⟩, by finiteness⟩)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by finiteness) hK))
  refine ⟨X.toReal, ENNReal.toReal_nonneg, fun f T hT ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hXfin]
  -- the auxiliary scale `μ`, below every band of `T`
  set m0 : ℤ := -(∑ t ∈ T, |bandIndex (t : ℝ)|) with hm0
  set μ : ℝ := pow2 ((e₀ : ℤ) * m0) / 2 with hμdef
  have hμ : 0 < μ := by have := pow2_pos ((e₀ : ℤ) * m0); positivity
  have hTμ : ∀ t ∈ T, 2 * μ ≤ pow2 ((e₀ : ℤ) * bandIndex (t : ℝ)) := by
    intro t ht
    have h1 : m0 ≤ bandIndex (t : ℝ) := by
      have a := Finset.single_le_sum (f := fun t : ℚ ↦ |bandIndex (t : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) ht
      have b := neg_abs_le (bandIndex (t : ℝ))
      simp only [hm0]; linarith
    have h2 : (e₀ : ℤ) * m0 ≤ (e₀ : ℤ) * bandIndex (t : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : pow2 ((e₀ : ℤ) * m0) ≤ pow2 ((e₀ : ℤ) * bandIndex (t : ℝ)) := by
      unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) h2
    simp only [hμdef]; linarith
  obtain ⟨Gμ, hGμ⟩ := k11e_mult2 f _ (k12b_mtg hβ hμ)
  obtain ⟨G1, hG1⟩ := k11e_mult2 f (fun _ ↦ (1 : ℂ)) (Function.HasTemperateGrowth.const 1)
  set Wμ := Vector.q09_cmax 1 (Vector.coordCarleson 1 Gμ) with hWμ
  set W1 := Vector.q09_cmax 1 (Vector.coordCarleson 1 G1) with hW1
  have hWμm : Measurable Wμ := Vector.q09_cmax_meas 1 _ (Vector.q09_carl_meas 1 Gμ)
  have hW1m : Measurable W1 := Vector.q09_cmax_meas 1 _ (Vector.q09_carl_meas 1 G1)
  have hM0μm : Measurable (Vector.q09_cmax 0 Wμ) := Vector.q09_cmax_meas 0 _ hWμm
  have hM01m : Measurable (Vector.q09_cmax 0 W1) := Vector.q09_cmax_meas 0 _ hW1m
  -- pointwise
  have hpt : ∀ x, (⨆ t ∈ T, ENNReal.ofReal ‖k12s_bnd β e₀ e₁ (t : ℝ) f x‖) ≤
      ENNReal.ofReal (CΦ / 4) * (Wμ x + ENNReal.ofReal (16 * Dβ) * Vector.q09_cmax 0 Wμ x +
        ENNReal.ofReal (16 * ∑' n, Dη n) * Vector.q09_cmax 0 W1 x) := fun x ↦
    iSup₂_le fun t ht ↦ k12b_pointwise hβ Bβ hBβ CΦ hCΦ0 hCΦ η
      hηc C0 hC0 hηs Dβ hDβ0 hkβ Dη hDη0 hkη hDηs μ hμ f
      Gμ G1 hGμ hG1 e₀ e₁ he2 t (by exact_mod_cast hT t ht) (hTμ t ht) x
  -- `L^p` bounds of the inputs
  obtain ⟨hmm, hmb⟩ := k07_hs (fun v ↦ β (v / (32 * μ))) ((hβ.1 0).continuous.comp (by fun_prop))
    Bβ (fun u ↦ hBβ _) 32 0
  have hCΨμ : ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      ENNReal.ofReal ‖multiplier1 (highHilbertSymbol (fun v ↦ β (v / (32 * μ))) 32 0) g x‖ ≤
        carleson1 g x + ENNReal.ofReal CΨ * Hunt.maximalE (carleson1 g) x := hCΨ μ hμ
  have hGμL : nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal ‖Gμ x‖) ≤
      Kμ ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume :=
    k12b_GLp p hp0 Gμ f Kμ (k11e_plane_mult p f _ hmm (1 + Bβ) hmb Gμ hGμ Kμ fun T' ↦
      (k11e_slice_m0 p hp CH hCH _ CΨ hCΨμ T').trans (le_of_eq (by rw [hKμ]; ring)))
  have hG1L : nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal ‖G1 x‖) ≤
      1 ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume :=
    k12b_GLp p hp0 G1 f 1 (k11e_plane_mult p f (fun _ ↦ (1 : ℂ)) measurable_const 1
      (fun _ ↦ by simp) G1 hG1 1 fun T' ↦ by simp [k11e_mult_one])
  have hWμL : nonnegativeLpNorm volume p Wμ ≤
      Q * (Kμ ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := by
    refine (k12b_max1 hM 1 _ (Vector.q09_carl_meas 1 Gμ)).trans ?_
    rw [hQ, mul_assoc]
    gcongr
    exact (k12b_carl1 hC 1 Gμ).trans (by gcongr)
  have hW1L : nonnegativeLpNorm volume p W1 ≤
      Q * (1 ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := by
    refine (k12b_max1 hM 1 _ (Vector.q09_carl_meas 1 G1)).trans ?_
    rw [hQ, mul_assoc]
    gcongr
    exact (k12b_carl1 hC 1 G1).trans (by gcongr)
  -- assemble
  have hcf : ∀ c : ℝ, ENNReal.ofReal c ≠ ⊤ := fun c ↦ ENNReal.ofReal_ne_top
  calc nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, ENNReal.ofReal ‖k12s_bnd β e₀ e₁ (t : ℝ) f x‖)
      ≤ nonnegativeLpNorm volume p (fun x ↦ ENNReal.ofReal (CΦ / 4) *
          (Wμ x + ENNReal.ofReal (16 * Dβ) * Vector.q09_cmax 0 Wμ x +
            ENNReal.ofReal (16 * ∑' n, Dη n) * Vector.q09_cmax 0 W1 x)) :=
        Vector.q09_norm_mono volume hp0 hpt
    _ = ENNReal.ofReal (CΦ / 4) * nonnegativeLpNorm volume p (fun x ↦
          Wμ x + ENNReal.ofReal (16 * Dβ) * Vector.q09_cmax 0 Wμ x +
            ENNReal.ofReal (16 * ∑' n, Dη n) * Vector.q09_cmax 0 W1 x) :=
        k02_nn_const_mul p hp0 _ (hcf _) _
    _ ≤ ENNReal.ofReal (CΦ / 4) * (nonnegativeLpNorm volume p Wμ +
          ENNReal.ofReal (16 * Dβ) * nonnegativeLpNorm volume p (Vector.q09_cmax 0 Wμ) +
          ENNReal.ofReal (16 * ∑' n, Dη n) * nonnegativeLpNorm volume p (Vector.q09_cmax 0 W1)) := by
        gcongr
        refine (k02_mink2 p hp.le _ _ (hWμm.add (hM0μm.const_mul _)).aemeasurable
          (hM01m.const_mul _).aemeasurable).trans ?_
        refine add_le_add ((k02_mink2 p hp.le _ _ hWμm.aemeasurable
          (hM0μm.const_mul _).aemeasurable).trans (add_le_add le_rfl
            (le_of_eq (k02_nn_const_mul p hp0 _ (hcf _) _)))) (le_of_eq (k02_nn_const_mul p hp0 _ (hcf _) _))
    _ ≤ ENNReal.ofReal (CΦ / 4) * (Q * (Kμ ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) +
          ENNReal.ofReal (16 * Dβ) * (ENNReal.ofReal Cm *
            (Q * (Kμ ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume))) +
          ENNReal.ofReal (16 * ∑' n, Dη n) * (ENNReal.ofReal Cm *
            (Q * (1 ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume)))) := by
        gcongr
        · exact (k12b_max1 hM 0 _ hWμm).trans (by gcongr)
        · exact (k12b_max1 hM 0 _ hW1m).trans (by gcongr)
    _ = X * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [hX]; ring

/-- The bounded part of the first cone is bounded on `L^p`, for every `1 < p`:
    the pointwise bound `k12b_pointwise` is uniform over all bands, so the supremum over the
    finite parameter set is dominated by three band-independent operators
    (`M⁽¹⁾C⁽¹⁾`, `M⁽⁰⁾M⁽¹⁾C⁽¹⁾` applied to `m_μ(D₀)f` and to `f`), bounded by
    `vector_carleson_and_strong_maximal`. -/
theorem k12s_bounded_of_rep (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1))
    (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SchwartzMap Plane ℂ) (T : Finset ℚ), (∀ t ∈ T, 0 < t) →
      nonnegativeLpNorm volume p (fun x ↦ ⨆ t ∈ T, ENNReal.ofReal ‖k12s_bnd β e₀ e₁ (t : ℝ) f x‖) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have he2 : e₀ ≤ 2 := by rcases he with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨hH1, hH2⟩ := Hunt.carleson_hilbert_and_smooth_truncation
  obtain ⟨CH, -, hCH⟩ := hH1 p hp
  obtain ⟨Bβ, hBβ0, hBβ⟩ := k11e_beta_bdd hβ
  obtain ⟨CΦ, hCΦpos, hCΦ'⟩ := hH2 β hβ.1 (k11e_beta_hcs hβ)
  have hCΦ : ∀ (g : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
      ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol β s N) g x‖ ≤
        ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) x := fun g s N x hs ↦
    (hCΦ' g s N x hs).1
  obtain ⟨hΦsc, hΦ1⟩ := k11e_Phi hβ
  obtain ⟨CΨ, -, hCΨ'⟩ := hH2 (fun v ↦ β (v / 32)) hΦsc.1 hΦsc.2.1
  obtain ⟨η, hηsc0, hηdec, -, hηsum, -⟩ :=
    bounded_shift_smooth_decoupling (fun v ↦ β (v / 32)) hΦsc hΦ1 128 (by norm_num)
  have hηsc : ∀ n, smoothCompact (η n) (Icc (-137) 137) := fun n ↦ by
    have := hηsc0 n; norm_num at this; exact this
  obtain ⟨C0, -, hC0'⟩ := hηdec 0 2
  obtain ⟨C2, -, hC2'⟩ := hηdec 2 2
  have hC0 : ∀ n u, ‖η n u‖ ≤ C0 * k11eV n := fun n u ↦ by
    have := hC0' n u; simpa [k11eV] using this
  have hC2 : ∀ n u, ‖iteratedDeriv 2 (η n) u‖ ≤ C2 * k11eV n := fun n u ↦ by
    have := hC2' n u; simpa [k11eV] using this
  -- kernel constants
  set Dβ : ℝ := (∫ v, ‖β v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 β v‖ with hDβ
  have hDβ0 : 0 ≤ Dβ := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hkβ : ∀ r : ℝ, 0 < r → ∃ k, k02KD (fun ξ ↦ β ((ξ - 0) / r)) k Dβ r := fun r hr ↦
    k02_KD_mk β hβ.1 (k02_beta_hcs hβ) Dβ le_rfl 0 r hr
  set Dη : ℤ → ℝ := fun n ↦
    (∫ v, ‖η n v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 (η n) v‖ with hDη
  have hDη0 : ∀ n, 0 ≤ Dη n := fun n ↦ add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hkη : ∀ (n : ℤ) (r : ℝ), 0 < r → ∃ k, k02KD (fun ξ ↦ η n ((ξ - 0) / r)) k (Dη n) r :=
    fun n r hr ↦ k02_KD_mk (η n) (hηsc n).1 (hηsc n).2.1 (Dη n) le_rfl 0 r hr
  have hDηle : ∀ n, Dη n ≤ (274 * C0 + (4 * Real.pi ^ 2)⁻¹ * (274 * C2)) * k11eV n := by
    intro n
    have z0 : ∀ v, v ∉ Icc (-137 : ℝ) 137 → η n v = 0 := fun v hv ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hv ((hηsc n).2.2 h)
    have z2 : ∀ v, v ∉ Icc (-137 : ℝ) 137 → iteratedDeriv 2 (η n) v = 0 := fun v hv ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hv ((hηsc n).2.2 (k02_tsupp_iter (η n) 2 h))
    have a0 := k12b_int_le (η n) _ (hC0 n) z0
    have a2 := k12b_int_le (iteratedDeriv 2 (η n)) _ (hC2 n) z2
    have hpi : 0 ≤ (4 * Real.pi ^ 2)⁻¹ := by positivity
    simp only [hDη]
    nlinarith [mul_le_mul_of_nonneg_left a2 hpi]
  have hDηs : Summable Dη :=
    Summable.of_nonneg_of_le hDη0 hDηle (k11_summable.mul_left _)
  refine bounded_cone_lp_from_kernel_data hβ Bβ hBβ CΦ hCΦpos.le hCΦ η
    (fun n ↦ ((hηsc n).1 0).continuous) C0 hC0 hηsum Dβ hDβ0 hkβ Dη hDη0 hkη hDηs
    e₀ e₁ he2 p hp CH hCH CΨ ?_
  intro μ hμ g x
  rw [k12b_meq β hμ]
  exact (hCΨ' g (32 / μ) 0 x (by positivity)).2

/-- If every test function dominated by `G'` pairs with `h` by at most `A`, then
    `∫_{G'} |h| ≤ A` (test function `1_{G'} h/|h|`). -/
lemma k12m_lint_le_of_coeff (h : Plane → ℂ) (hm : Measurable h) (Bh : ℝ) (hB : ∀ x, ‖h x‖ ≤ Bh)
    (G' : Set Plane) (hG'm : MeasurableSet G') (hG'f : volume G' < ∞) (A : ℝ≥0∞)
    (hcoef : ∀ g : Plane → ℂ, Measurable g → dominated g G' → ENNReal.ofReal ‖coeff h g‖ ≤ A) :
    (∫⁻ x in G', ENNReal.ofReal ‖h x‖) ≤ A := by
  set g : Plane → ℂ := G'.indicator (fun x ↦ h x / ((‖h x‖ : ℝ) : ℂ)) with hg
  have hgm : Measurable g :=
    (hm.div (Complex.measurable_ofReal.comp hm.norm)).indicator hG'm
  have hgd : dominated g G' := by
    intro x
    by_cases hx : x ∈ G'
    · rw [ite_eq_left hx, hg, indicator_of_mem hx]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self_le_one _
    · rw [ite_eq_right hx, hg, indicator_of_notMem hx, norm_zero]
  have hprod : ∀ x, h x * conj (g x) = G'.indicator (fun x ↦ ((‖h x‖ : ℝ) : ℂ)) x := by
    intro x
    by_cases hx : x ∈ G'
    · rw [hg, indicator_of_mem hx, indicator_of_mem hx]
      by_cases h0 : h x = 0
      · simp [h0]
      · have hn : (‖h x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 h0
        rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast
        rw [div_eq_mul_inv, pow_two, mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn), mul_one]
    · rw [hg, indicator_of_notMem hx, indicator_of_notMem hx, map_zero, mul_zero]
  have hint : IntegrableOn (fun x ↦ ‖h x‖) G' volume := by
    refine Measure.integrableOn_of_bounded (M := Bh) hG'f.ne hm.norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_norm]; exact hB x
  have hc : coeff h g = ((∫ x in G', ‖h x‖ : ℝ) : ℂ) := by
    unfold coeff
    simp_rw [hprod]
    rw [integral_indicator hG'm, integral_complex_ofReal]
  have hl : (∫⁻ x in G', ENNReal.ofReal ‖h x‖) = ENNReal.ofReal (∫ x in G', ‖h x‖) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ norm_nonneg _)).symm
  have hcg := hcoef g hgm hgd
  rw [hc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (setIntegral_nonneg hG'm fun x _ ↦ norm_nonneg _)] at hcg
  rw [hl]; exact hcg

/-- The class major-subset property from coefficient bounds against the `G'`. -/
lemma k12m_major_of_coeff {p : ℝ} {vF : ℝ≥0∞} {C : ℝ} (h : Plane → ℂ) (hm : Measurable h)
    (Bh : ℝ) (hB : ∀ x, ‖h x‖ ≤ Bh)
    (hcoef : ∀ G₀ : Set Plane, finitePositive G₀ →
      ((p < 2 ∧ vF ≤ volume G₀) ∨ (2 < p ∧ volume G₀ ≤ vF)) →
      ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G₀ ∧ volume G₀ / 2 ≤ volume G' ∧
        ∀ g : Plane → ℂ, Measurable g → dominated g G' →
          ENNReal.ofReal ‖coeff h g‖ ≤ ENNReal.ofReal C * vF ^ (1/p) * volume G₀ ^ (1 - 1/p)) :
    k12d_Major p vF C (fun x ↦ ENNReal.ofReal ‖h x‖) := by
  intro G₀ hG hr
  obtain ⟨G', hG'm, hG's, hG'v, hb⟩ := hcoef G₀ hG hr
  exact ⟨G', hG'm, hG's, hG'v, k12m_lint_le_of_coeff h hm Bh hB G' hG'm
    ((measure_mono hG's).trans_lt hG.2.2) _ hb⟩

/-- **Split from classes.** A family dominated pointwise by finitely many class moduli, each
    bounded, measurable, and satisfying the coefficient bound at every measurable selector,
    splits with no `L^p` part. -/
lemma k12m_split_of_classes {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) {vF nf : ℝ≥0∞}
    {T : Finset ℚ} {C₁ : ℝ} (V : ℚ → Plane → ℝ≥0∞) (Cl : ι → ℚ → Plane → ℂ)
    (hmeas : ∀ i t, Measurable (Cl i t)) (Bd : ℝ) (hbd : ∀ i t x, ‖Cl i t x‖ ≤ Bd)
    (hle : ∀ t ∈ T, ∀ x, V t x ≤ ∑ i, ENNReal.ofReal ‖Cl i t x‖)
    (hcls : ∀ (i : ι) (τ : Plane → ℚ), Measurable τ → (∀ x, τ x ∈ T) →
      ∀ G₀ : Set Plane, finitePositive G₀ →
      ((p < 2 ∧ vF ≤ volume G₀) ∨ (2 < p ∧ volume G₀ ≤ vF)) →
      ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G₀ ∧ volume G₀ / 2 ≤ volume G' ∧
        ∀ g : Plane → ℂ, Measurable g → dominated g G' →
          ENNReal.ofReal ‖coeff (fun x ↦ Cl i (τ x) x) g‖ ≤
            ENNReal.ofReal C₁ * vF ^ (1/p) * volume G₀ ^ (1 - 1/p)) :
    k12d_Split p vF nf T (Fintype.card ι) 0 C₁ V := by
  set e := Fintype.equivFin ι with he
  refine ⟨fun _ _ ↦ 0, fun k t x ↦ ENNReal.ofReal ‖Cl (e.symm k) t x‖,
    fun _ ↦ measurable_const, fun k t ↦ (hmeas _ t).norm.ennreal_ofReal, ?_, ?_, ?_⟩
  · intro t ht
    refine ae_of_all _ fun x ↦ ?_
    rw [zero_add]
    refine (hle t ht x).trans (le_of_eq ?_)
    exact (Equiv.sum_comp e.symm (fun i ↦ ENNReal.ofReal ‖Cl i t x‖)).symm
  · unfold nonnegativeLpNorm
    simp only [ENNReal.iSup_zero, ENNReal.ofReal_zero, zero_mul]
    rw [ENNReal.zero_rpow_of_pos hp, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
  · intro k τ hτ hτT
    have hMm : Measurable (fun x ↦ Cl (e.symm k) (τ x) x) := by
      have h2 : Measurable (fun pr : Plane × ℚ ↦ Cl (e.symm k) pr.2 pr.1) :=
        measurable_from_prod_countable_left fun y ↦ hmeas _ y
      exact h2.comp (measurable_id.prodMk hτ)
    exact k12m_major_of_coeff (fun x ↦ Cl (e.symm k) (τ x) x) hMm Bd (fun x ↦ hbd _ _ _)
      (hcls (e.symm k) τ hτ hτT)

/-! ## Part 2: the rational separation classes of the main symbol -/

/-- The class index: grid `a`, parity of the scale `m`, and the cell offset `d = b - n`
    (`b = ⌊2^m N⌋` the selector cell, `n` the lower cell), `|d| ≤ 2100`
    (`finite_rational_separation_classes`). -/
abbrev k12mIdx : Type := Fin 3 × Bool × (Finset.Icc (-2100 : ℤ) 2100)

/-- The `(a, d)` class piece at scale `m` of the vertical annular multiplier at unit band:
    `A(2^m(ζ - N)) χ_{a, ⌊2^m N⌋ - d, m}(ζ)`. -/
def k12mP (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (a : Fin 3) (d m : ℤ) (N ζ : ℝ) : ℂ :=
  cutoffA β (pow2 m * (ζ - N)) * (gridPartition χ₀ a (⌊pow2 m * N⌋ - d) m ζ : ℂ)

/-- The unit-band vertical selector `N = t^{e₁} / 2^{e₁ ℓ}`, `ℓ = bandIndex t`. -/
def k12mN (e₁ : ℕ) (t : ℝ) : ℝ := t ^ e₁ / pow2 ((e₁ : ℤ) * bandIndex t)

/-- The class symbol: the class-`κ` part of `k12sMsym` (scales `m = k + 13` of the parity
    `κ.2.1`, vertical piece `k12mP`, horizontal factor `-π m_{<2^m}`). -/
def k12mSym (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (e₀ e₁ : ℕ) (κ : k12mIdx) (t : ℝ)
    (ξ : Plane) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ∑' k : ℕ,
    if decide (Even ((k : ℤ) + 13)) = κ.2.1 then
      k12mP β χ₀ κ.1 κ.2.2 ((k : ℤ) + 13) (k12mN e₁ t) (ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t)) *
        (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
          (k12dV e₀ t (ξ 0)))
    else 0

/-- The class part of the main part of the first cone. -/
def k12mCls (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (e₀ e₁ : ℕ) (κ : k12mIdx) (t : ℝ)
    (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ ξ, k12mSym β χ₀ e₀ e₁ κ t ξ * fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)

lemma k12m_V1 (e₁ : ℕ) (t : ℝ) (u : ℝ) :
    k12dV e₁ t u = u / pow2 ((e₁ : ℤ) * bandIndex t) - k12mN e₁ t := by
  unfold k12dV k12mN; ring

/-- The values of the three-grid partition lie in `[0, 1]`. -/
lemma k12m_grid_le_one {χ₀ : Fin 3 → Bool → ℝ → ℝ} (hχ : IsK03Partition χ₀) (a : Fin 3)
    (n m : ℤ) (ξ : ℝ) : 0 ≤ gridPartition χ₀ a n m ξ ∧ gridPartition χ₀ a n m ξ ≤ 1 := by
  have h0 : ∀ an : Fin 3 × ℤ, 0 ≤ gridPartition χ₀ an.1 an.2 m ξ := fun an ↦ by
    unfold gridPartition; exact hχ.2.1 _ _ _
  exact ⟨h0 (a, n), le_hasSum (hχ.2.2.2 m ξ) (a, n) fun j _ ↦ h0 j⟩

/-- `q_{k+1}(v) = A(2^{k+13} v)`. -/
lemma k12m_qk_A {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (k : ℕ) (v : ℝ) :
    qk β ((k : ℤ) + 1) v = cutoffA β (pow2 ((k : ℤ) + 13) * v) := by
  obtain ⟨-, hK01⟩ := annular_cutoff_with_grid_margin
  obtain ⟨-, -, -, -, hqk, -, -⟩ := hK01 β hβ
  rw [hqk, show (k : ℤ) + 1 + 12 = (k : ℤ) + 13 by ring]

/-- **Class split of one annular piece**: `q_{k+1}(ζ - N)` is the sum of its class
    pieces over the grids `a` and offsets `|d| ≤ 2100`. -/
lemma k12m_qk_split {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {χ₀ : Fin 3 → Bool → ℝ → ℝ}
    (hχ : IsK03Partition χ₀) (k : ℕ) (N ζ : ℝ) :
    qk β ((k : ℤ) + 1) (ζ - N) =
      ∑ a : Fin 3, ∑ d : Finset.Icc (-2100 : ℤ) 2100, k12mP β χ₀ a d ((k : ℤ) + 13) N ζ := by
  rw [k12m_qk_A hβ]
  set m : ℤ := (k : ℤ) + 13 with hm
  set A := cutoffA β (pow2 m * (ζ - N)) with hA
  set b := ⌊pow2 m * N⌋ with hb
  set W := Finset.Icc (b - 2100) (b + 2100) with hW
  unfold k12mP
  simp_rw [← hA, ← hb]
  -- reindex the offsets `d ↦ n = b - d`
  have hre : ∀ a : Fin 3, ∑ d : Finset.Icc (-2100 : ℤ) 2100,
      A * (gridPartition χ₀ a (b - d) m ζ : ℂ) = ∑ n ∈ W, A * (gridPartition χ₀ a n m ζ : ℂ) := by
    intro a
    rw [Finset.sum_coe_sort (Finset.Icc (-2100 : ℤ) 2100)
      (fun d ↦ A * (gridPartition χ₀ a (b - d) m ζ : ℂ))]
    refine Finset.sum_nbij' (fun d ↦ b - d) (fun n ↦ b - n) ?_ ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_Icc] at hd; rw [hW, Finset.mem_Icc]; omega
    · intro n hn; rw [hW, Finset.mem_Icc] at hn; rw [Finset.mem_Icc]; omega
    · intro d _; simp
    · intro n _; simp
    · intro d _; rfl
  simp_rw [hre]
  by_cases hA0 : A = 0
  · simp [hA0]
  have hz : ∀ an ∉ (Finset.univ ×ˢ W), gridPartition χ₀ an.1 an.2 m ζ = 0 := by
    rintro ⟨a, n⟩ hn
    by_contra hg
    have hne : cutoffA β (pow2 m * (ζ - N)) * (gridPartition χ₀ a n m ζ : ℂ) ≠ 0 :=
      mul_ne_zero hA0 (by exact_mod_cast hg)
    have h4 := (finite_rational_separation_classes β hβ χ₀ hχ m N ζ a n hne).2.1.2
    have hs := k11_gridShift_abs a m
    apply hn
    rw [Finset.mem_product, hW, Finset.mem_Icc]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h5 : |((b - n : ℤ) : ℝ)| < 1794 := by
      push_cast
      calc |(b:ℝ) - n| = |((b:ℝ) - n - gridShift a m) + gridShift a m| := by ring_nf
        _ ≤ |(b:ℝ) - n - gridShift a m| + |gridShift a m| := abs_add_le _ _
        _ < 1794 := by rw [← hb] at h4; linarith
    have h6 : |b - n| < 1794 := by exact_mod_cast h5
    rw [abs_lt] at h6
    constructor <;> omega
  have h1 := hχ.2.2.2 m ζ
  have h2 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (Fin 3 × ℤ)) hz
  have h3 := h1.unique h2
  rw [Finset.sum_product] at h3
  have : ∑ a : Fin 3, ∑ n ∈ W, A * (gridPartition χ₀ a n m ζ : ℂ) =
      A * ((∑ a : Fin 3, ∑ n ∈ W, gridPartition χ₀ a n m ζ : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  rw [this, ← h3]; simp

/-- The class terms vanish where the annular piece vanishes. -/
lemma k12m_term_ne {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (a : Fin 3)
    (d : ℤ) (k : ℕ) (N ζ : ℝ) (h : k12mP β χ₀ a d ((k : ℤ) + 13) N ζ ≠ 0) :
    qk β ((k : ℤ) + 1) (ζ - N) ≠ 0 := by
  rw [k12m_qk_A hβ]
  intro h0; apply h; unfold k12mP; rw [h0, zero_mul]

/-- The `k`-th term of a class symbol. -/
def k12mTerm (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (e₀ e₁ : ℕ) (κ : k12mIdx) (t : ℝ)
    (ξ : Plane) (k : ℕ) : ℂ :=
  if decide (Even ((k : ℤ) + 13)) = κ.2.1 then
    k12mP β χ₀ κ.1 κ.2.2 ((k : ℤ) + 13) (k12mN e₁ t) (ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t)) *
      (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
        (k12dV e₀ t (ξ 0)))
  else 0

lemma k12m_term_ne' {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (e₀ e₁ : ℕ)
    (κ : k12mIdx) (t : ℝ) (ξ : Plane) (k : ℕ) (h : k12mTerm β χ₀ e₀ e₁ κ t ξ k ≠ 0) :
    qk β ((k : ℤ) + 1) (k12dV e₁ t (ξ 1)) ≠ 0 := by
  rw [k12m_V1]
  refine k12m_term_ne hβ χ₀ κ.1 κ.2.2 k _ _ fun h0 ↦ h ?_
  unfold k12mTerm; split_ifs <;> simp [h0]

lemma k12m_term_eventually {β : ℝ → ℂ} (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) :
    ∃ n₀ : ℕ, ∀ κ k, n₀ ≤ k → k12mTerm β χ₀ e₀ e₁ κ t ξ k = 0 := by
  obtain ⟨n₀, hn⟩ := k12s_qk_eventually hβ (k12dV e₁ t (ξ 1))
  exact ⟨n₀, fun κ k hk ↦ by
    by_contra h; exact k12m_term_ne' hβ χ₀ e₀ e₁ κ t ξ k h (hn k hk)⟩

lemma k12m_sym_eq (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (e₀ e₁ : ℕ) (κ : k12mIdx) (t : ℝ)
    (ξ : Plane) : k12mSym β χ₀ e₀ e₁ κ t ξ =
      1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ∑' k : ℕ, k12mTerm β χ₀ e₀ e₁ κ t ξ k := rfl

/-- **The class symbols sum to the main symbol.** -/
lemma k12m_sym_sum {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {χ₀ : Fin 3 → Bool → ℝ → ℝ}
    (hχ : IsK03Partition χ₀) (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) :
    ∑ κ : k12mIdx, k12mSym β χ₀ e₀ e₁ κ t ξ = k12sMsym β e₀ e₁ t ξ := by
  simp only [k12m_sym_eq]
  obtain ⟨n₀, hn⟩ := k12m_term_eventually hβ χ₀ e₀ e₁ t ξ
  have hsum : ∀ κ ∈ (Finset.univ : Finset k12mIdx), Summable (k12mTerm β χ₀ e₀ e₁ κ t ξ) :=
    fun κ _ ↦ summable_of_ne_finset_zero (s := Finset.range n₀) fun k hk ↦
      hn κ k (by simpa using hk)
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsum]
  unfold k12sMsym
  refine congrArg (fun z ↦ 1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * z) (tsum_congr fun k ↦ ?_)
  rw [k12m_V1, k12m_qk_split hβ hχ k, Finset.sum_mul]
  unfold k12mTerm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul, Fintype.sum_bool]
  cases decide (Even ((k : ℤ) + 13)) <;> simp

/-- Measurability and a uniform bound for the class symbols. -/
lemma k12m_sym_meas_bound {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {χ₀ : Fin 3 → Bool → ℝ → ℝ}
    (hχ : IsK03Partition χ₀) (e₀ e₁ : ℕ) :
    (∀ κ t, Measurable (k12mSym β χ₀ e₀ e₁ κ t)) ∧
      ∃ B, ∀ κ t ξ, ‖k12mSym β χ₀ e₀ e₁ κ t ξ‖ ≤ B := by
  obtain ⟨hc, Bβ, hBβ⟩ := k12_beta_bound β hβ
  have hB0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  have hΦc : Continuous (fun v ↦ β (v / 32)) := hc.comp (continuous_id.div_const 32)
  have hΦb : ∀ u, ‖(fun v ↦ β (v / 32)) u‖ ≤ Bβ := fun u ↦ hBβ _
  have hAm : Measurable (cutoffA β) := by
    unfold cutoffA
    exact (measurable_const.mul (Complex.measurable_ofReal.comp k07_realSign_meas)).mul
      ((hc.measurable.comp (measurable_id.div_const _)).sub
        (hc.measurable.comp (measurable_id.div_const _)))
  have hAb : ∀ z, ‖cutoffA β z‖ ≤ Real.pi * (2 * Bβ) := by
    intro z; unfold cutoffA
    refine (k12s_sgn_norm' z _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans ?_
    linarith [hBβ (z / 8192), hBβ (z / 4096)]
  have hχc : ∀ a e, Continuous (χ₀ a e) := fun a e ↦ (hχ.1 a e 0).continuous
  have htm : ∀ κ t k, Measurable (fun ξ ↦ k12mTerm β χ₀ e₀ e₁ κ t ξ k) := by
    intro κ t k
    unfold k12mTerm
    split_ifs
    · unfold k12mP gridPartition
      have h1 : Measurable (fun ξ : Plane ↦ ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t)) :=
        (by fun_prop : Continuous fun ξ : Plane ↦ ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t)).measurable
      refine ((hAm.comp (measurable_const.mul (h1.sub measurable_const))).mul
        (Complex.measurable_ofReal.comp ((hχc _ _).measurable.comp ?_))).mul
        (measurable_const.mul ((k07_hs _ hΦc Bβ hΦb _ 0).1.comp (k12s_V_meas e₀ t 0)))
      exact (((measurable_const.mul h1).sub measurable_const).sub measurable_const).sub
        measurable_const
    · exact measurable_const
  set Bt : ℝ := Real.pi * (2 * Bβ) * (Real.pi * (1 + Bβ)) with hBt
  have htb : ∀ κ t ξ k, ‖k12mTerm β χ₀ e₀ e₁ κ t ξ k‖ ≤ Bt := by
    intro κ t ξ k
    have hBt0 : 0 ≤ Bt := by positivity
    unfold k12mTerm
    split_ifs
    · unfold k12mP
      obtain ⟨g0, g1⟩ := k12m_grid_le_one hχ κ.1 (⌊pow2 ((k : ℤ) + 13) * k12mN e₁ t⌋ - κ.2.2)
        ((k : ℤ) + 13) (ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t))
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        abs_of_nonneg g0]
      have h1 := hAb (pow2 ((k : ℤ) + 13) *
        (ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t) - k12mN e₁ t))
      have h2 := (k07_hs _ hΦc Bβ hΦb (pow2 ((k : ℤ) + 13)) 0).2 (k12dV e₀ t (ξ 0))
      calc _ ≤ Real.pi * (2 * Bβ) * 1 * (Real.pi * (1 + Bβ)) := by gcongr
        _ = Bt := by ring
    · rw [norm_zero]; exact hBt0
  have hts : ∀ κ t ξ, ∃ n₀ : ℕ, HasSum (fun k ↦ k12mTerm β χ₀ e₀ e₁ κ t ξ k)
      (∑ k ∈ Finset.range n₀, k12mTerm β χ₀ e₀ e₁ κ t ξ k) := by
    intro κ t ξ
    obtain ⟨n₀, hn⟩ := k12m_term_eventually hβ χ₀ e₀ e₁ t ξ
    exact ⟨n₀, hasSum_sum_of_ne_finset_zero fun k hk ↦ hn κ k (by simpa using hk)⟩
  refine ⟨fun κ t ↦ ?_, ‖1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2‖ * (2 * Bt),
    fun κ t ξ ↦ ?_⟩
  · have hlim : ∀ ξ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, k12mTerm β χ₀ e₀ e₁ κ t ξ k) atTop
        (𝓝 (∑' k, k12mTerm β χ₀ e₀ e₁ κ t ξ k)) := by
      intro ξ
      obtain ⟨N, hN⟩ := hts κ t ξ
      rw [hN.tsum_eq]
      exact hN.tendsto_sum_nat
    have : Measurable (fun ξ ↦ ∑' k, k12mTerm β χ₀ e₀ e₁ κ t ξ k) :=
      measurable_of_tendsto_metrizable
        (fun n ↦ Finset.measurable_fun_sum _ fun k _ ↦ htm κ t k) (tendsto_pi_nhds.2 hlim)
    exact measurable_const.mul this
  · rw [k12m_sym_eq, norm_mul]
    gcongr
    obtain ⟨N, hN⟩ := hts κ t ξ
    rw [hN.tsum_eq]
    refine k12s_two_sum (fun k ↦ k12mTerm β χ₀ e₀ e₁ κ t ξ k) _ (fun k ↦ htb κ t ξ k)
      (fun k k' hk hk' _ ↦ ?_) _
    exact k12s_qk_two hβ (k12m_term_ne' hβ χ₀ e₀ e₁ κ t ξ k hk)
      (k12m_term_ne' hβ χ₀ e₀ e₁ κ t ξ k' hk')

/-- The class parts are continuous in `x` and bounded uniformly in the class, `t`, and `x`. -/
lemma k12m_cls_meas_bound {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {χ₀ : Fin 3 → Bool → ℝ → ℝ}
    (hχ : IsK03Partition χ₀) (e₀ e₁ : ℕ) (f : SchwartzMap Plane ℂ) :
    (∀ κ t, Measurable (k12mCls β χ₀ e₀ e₁ κ t f)) ∧
      ∃ B, ∀ κ t x, ‖k12mCls β χ₀ e₀ e₁ κ t f x‖ ≤ B := by
  obtain ⟨hm, B, hB⟩ := k12m_sym_meas_bound hβ hχ e₀ e₁
  refine ⟨fun κ t ↦ (k12_multiplier_continuous _ (hm κ t) B (hB κ t) f).measurable,
    B * ∫ ξ, ‖fourier2 f ξ‖, fun κ t x ↦ ?_⟩
  unfold k12mCls
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((k11_fourier2_int f).norm.const_mul B)
    (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, norm_character, mul_one]
  exact mul_le_mul_of_nonneg_right (hB κ t ξ) (norm_nonneg _)

/-- **The main part is the sum of its class parts.** -/
lemma k12m_main_eq {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {χ₀ : Fin 3 → Bool → ℝ → ℝ}
    (hχ : IsK03Partition χ₀) (e₀ e₁ : ℕ) (t : ℝ) (f : SchwartzMap Plane ℂ) (x : Plane) :
    k12s_main β e₀ e₁ t f x = ∑ κ : k12mIdx, k12mCls β χ₀ e₀ e₁ κ t f x := by
  obtain ⟨hm, B, hB⟩ := k12m_sym_meas_bound hβ hχ e₀ e₁
  unfold k12s_main k12mCls
  rw [← integral_finsetSum _ fun κ _ ↦ k12d_int _ (hm κ t) B (hB κ t) f x]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only
  rw [← k12m_sym_sum hβ hχ e₀ e₁ t ξ, Finset.sum_mul, Finset.sum_mul]

/-! ## Part 3: the class bound (applying the model bound) -/

/-- The vertical band piece relation: `Ĝ(ξ) = b(2^{-eℓ} ξ₁) ĥ(ξ)` (the multiplier
    `Q_ℓ` with symbol `b(2^{-eℓ}ξ₁)`; for Schwartz inputs this is the slice multiplier
    `vlpQ b e ℓ` of VLP). -/
def k12mcBand (b : ℝ → ℂ) (e ℓ : ℤ) (h G : SchwartzMap Plane ℂ) : Prop :=
  ∀ ξ, fourier2 G ξ = b (pow2 (-(e * ℓ)) * ξ 1) * fourier2 h ξ

/-- The vertical band pieces of a Schwartz function are Schwartz. -/
lemma k12mc_band_exists {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ)
    (h : SchwartzMap Plane ℂ) : ∃ G, k12mcBand b e ℓ h G := by
  have hbt : b.HasTemperateGrowth := hb.2.1.hasTemperateGrowth (contDiff_infty.2 hb.1)
  set Lm : Plane →L[ℝ] ℝ := pow2 (-(e * ℓ)) • (EuclideanSpace.proj (1 : Fin 2)) with hLm
  have hq : (fun ξ : Plane ↦ b (pow2 (-(e * ℓ)) * ξ 1)).HasTemperateGrowth := by
    have h2 := hbt.comp Lm.hasTemperateGrowth
    convert h2 using 1
    funext ξ
    simp [hLm]
  exact k02_mult_schwartz h _ hq

lemma k12bl_fourier_eq (f : SchwartzMap Plane ℂ) :
    fourier2 (f : Plane → ℂ) = ⇑(𝓕 f : SchwartzMap Plane ℂ) := by
  funext ξ
  rw [d01_fourier2]
  rfl

lemma k12bl_int (f : SchwartzMap Plane ℂ) :
    Integrable (fun ξ ↦ ‖fourier2 (f : Plane → ℂ) ξ‖ ^ 2) := by
  rw [k12bl_fourier_eq]
  exact ((𝓕 f : SchwartzMap Plane ℂ).memLp 2).integrable_norm_pow (by norm_num)

lemma k12bl_planch (f : SchwartzMap Plane ℂ) :
    l2Sq (f : Plane → ℂ) = ∫ ξ, ‖fourier2 (f : Plane → ℂ) ξ‖ ^ 2 := by
  unfold l2Sq
  rw [k12bl_fourier_eq]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ ↦ by positivity))
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ ↦ by positivity))
      (Continuous.aestronglyMeasurable (by fun_prop))]
  congr 1
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [SchwartzMap.fourier_coe]
  exact (d01_planch2 f).symm

lemma k12bl_close (e a c : ℤ) (he : 1 ≤ e) (t : ℝ)
    (ha1 : 1/2 < pow2 (-(e * a)) * t) (hc2 : pow2 (-(e * c)) * t < 5) :
    a - c ≤ 3 := by
  by_contra hne
  have h4 : (4 : ℤ) ≤ e * a - e * c := by nlinarith
  have hsplit : pow2 (-(e * c)) * t = (2 : ℝ) ^ (e * a - e * c) * (pow2 (-(e * a)) * t) := by
    unfold pow2
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 2; ring
  have h16 : (2 : ℝ) ^ (4 : ℤ) ≤ (2 : ℝ) ^ (e * a - e * c) :=
    zpow_le_zpow_right₀ (by norm_num) h4
  have h16' : (16 : ℝ) ≤ (2 : ℝ) ^ (e * a - e * c) := by norm_num at h16 ⊢; exact h16
  have : (8 : ℝ) ≤ pow2 (-(e * c)) * t := by
    rw [hsplit]; nlinarith
  linarith

lemma k12bl_count (b : ℝ → ℂ) (hb : smoothCompact b (Ioo (1/2 : ℝ) 5)) (e : ℤ) (he : 1 ≤ e)
    {M : ℝ} (hM : ∀ u, ‖b u‖ ≤ M) (n : ℕ) (ell : Fin n → ℤ) (hinj : Function.Injective ell)
    (t : ℝ) : ∑ i, ‖b (pow2 (-(e * ell i)) * t)‖ ^ 2 ≤ 7 * M ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsupp : ∀ u, b u ≠ 0 → 1/2 < u ∧ u < 5 := fun u hu ↦
    hb.2.2 (subset_tsupport _ hu)
  set S := Finset.univ.filter (fun i : Fin n ↦ b (pow2 (-(e * ell i)) * t) ≠ 0) with hS
  have hsum : ∑ i, ‖b (pow2 (-(e * ell i)) * t)‖ ^ 2 =
      ∑ i ∈ S, ‖b (pow2 (-(e * ell i)) * t)‖ ^ 2 := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  have hcard : S.card ≤ 7 := by
    rcases S.eq_empty_or_nonempty with h | ⟨i0, hi0⟩
    · simp [h]
    · have hi0' := hsupp _ (Finset.mem_filter.1 hi0).2
      have hsub : S.image ell ⊆ Finset.Icc (ell i0 - 3) (ell i0 + 3) := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
        have hi' := hsupp _ (Finset.mem_filter.1 hi).2
        have h1 := k12bl_close e (ell i) (ell i0) he t hi'.1 hi0'.2
        have h2 := k12bl_close e (ell i0) (ell i) he t hi0'.1 hi'.2
        rw [Finset.mem_Icc]; constructor <;> omega
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Int.card_Icc] at this
      omega
  rw [hsum]
  calc ∑ i ∈ S, ‖b (pow2 (-(e * ell i)) * t)‖ ^ 2 ≤ ∑ i ∈ S, M ^ 2 :=
        Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM _) 2)
    _ = S.card * M ^ 2 := by simp
    _ ≤ 7 * M ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard

/-- **Band pieces, `L²`** (Plancherel and finite overlap).  For a cutoff `b`
    supported in `(1/2, 5)` and `e ≥ 1`, the supports `2^{eℓ}(1/2,5)` of distinct bands
    overlap at most boundedly often. -/
theorem k12mc_band_l2 (b : ℝ → ℂ) (hb : smoothCompact b (Ioo (1/2 : ℝ) 5)) (e : ℤ)
    (he : 1 ≤ e) : ∃ C > 0, ∀ (n : ℕ) (ell : Fin n → ℤ), Function.Injective ell →
      ∀ (h : SchwartzMap Plane ℂ) (fi : Fin n → SchwartzMap Plane ℂ),
      (∀ i, k12mcBand b e (ell i) h (fi i)) →
      ∑ i, l2Sq (fi i) ≤ C * l2Sq h := by
  obtain ⟨M, hM⟩ := (hb.1 0).continuous.norm.bounded_above_of_compact_support hb.2.1.norm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨7 * M ^ 2 + 1, by positivity, fun n ell hinj h fi hband ↦ ?_⟩
  have hfi : ∀ i, l2Sq (fi i : Plane → ℂ) =
      ∫ ξ, ‖b (pow2 (-(e * ell i)) * ξ 1)‖ ^ 2 * ‖fourier2 (h : Plane → ℂ) ξ‖ ^ 2 := by
    intro i
    rw [k12bl_planch]
    congr 1; funext ξ
    rw [hband i ξ, norm_mul, mul_pow]
  have hint : ∀ i, Integrable
      (fun ξ ↦ ‖b (pow2 (-(e * ell i)) * ξ 1)‖ ^ 2 * ‖fourier2 (h : Plane → ℂ) ξ‖ ^ 2) := by
    intro i
    refine (k12bl_int (fi i)).congr (Eventually.of_forall (fun ξ ↦ ?_))
    simp only
    rw [hband i ξ, norm_mul, mul_pow]
  simp_rw [hfi]
  rw [← integral_finsetSum _ (fun i _ ↦ hint i), k12bl_planch, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun i _ ↦ hint i))
    ((k12bl_int h).const_mul _) (fun ξ ↦ ?_)
  simp only
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have := k12bl_count b hb e he (fun u ↦ by simpa using hM u) n ell hinj (ξ 1)
  linarith

/-- Symbol of one vertical band: `b(2^{-eℓ} v)`. -/
def vlpM (b : ℝ → ℂ) (e ℓ : ℤ) (v : ℝ) : ℂ := b (pow2 (-(e * ℓ)) * v)

/-- Randomized finite vertical band symbol `∑_{ℓ ∈ L} ε_ℓ b(2^{-eℓ} v)`. -/
def vlpSym (b : ℝ → ℂ) (e : ℤ) (L : Finset ℤ) (ε : ℤ → ℂ) (v : ℝ) : ℂ :=
  ∑ ℓ ∈ L, ε ℓ * vlpM b e ℓ v

/-- The vertical band multiplier `Q_ℓ f`, symbol `b(2^{-eℓ} ξ₂)`, acting on the
    vertical slices `y ↦ f(x₁, y)` (mirror of `horizontalMultiplier`). -/
def vlpQ (b : ℝ → ℂ) (e ℓ : ℤ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  multiplier1 (vlpM b e ℓ) (fun y ↦ f (point (x 0) y)) (x 1)

@[simp] lemma vlp_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

@[simp] lemma vlp_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

/-- `multiplier1 m g = inverse1 m ⋆ g` for integrable `m, g`. -/
lemma vlp_conv {m g : ℝ → ℂ} (hm : Integrable m) (hg : Integrable g) (t : ℝ) :
    multiplier1 m g t = ∫ z, inverse1 m (t - z) * g z := by
  unfold multiplier1 inverse1 fourier1
  set F : ℝ × ℝ → ℂ := fun q => m q.1 * g q.2 * character ((t - q.2) * q.1) with hFdef
  have hF : Integrable F (volume.prod volume) := by
    refine (hm.mul_prod hg).mul_bdd ?_ (ae_of_all _ fun q => (norm_character _).le)
    exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  have h1 : ∀ η, m η * (∫ z, g z * character (-z * η)) * character (t * η) =
      ∫ z, F (η, z) := by
    intro η
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1; funext z
    simp only [hFdef]
    rw [show (t - z) * η = -z * η + t * η by ring, character_add]; ring
  have h2 : ∀ z, (∫ η, m η * character ((t - z) * η)) * g z = ∫ η, F (η, z) := by
    intro z
    rw [← integral_mul_const]
    congr 1; funext η; simp only [hFdef]; ring
  simp_rw [h1, h2]
  exact integral_integral_swap (f := fun η z => F (η, z)) hF

lemma vlp_pow2_inv (k : ℤ) : (pow2 (-k))⁻¹ = pow2 k := by
  unfold pow2; rw [zpow_neg, inv_inv]

/-- The kernel of one band. -/
lemma vlp_inv_band {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ) (s : ℝ) :
    inverse1 (vlpM b e ℓ) s = ((pow2 (e * ℓ) : ℝ) : ℂ) * b01h_chk hb (pow2 (e * ℓ) * s) := by
  unfold inverse1 vlpM
  rw [b01h_scale hb _ _ (pow2_pos _), ← Complex.ofReal_inv, vlp_pow2_inv]

lemma vlp_band_int {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ) (s : ℝ) :
    Integrable (fun η => vlpM b e ℓ η * character (s * η)) :=
  b01h_int1 hb _ _ (pow2_pos _).ne'

lemma vlp_M_cont {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ) :
    Continuous (vlpM b e ℓ) := by
  unfold vlpM; exact (hb.1 0).continuous.comp (continuous_const.mul continuous_id)

lemma vlp_M_hcs {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ) :
    HasCompactSupport (vlpM b e ℓ) := by
  unfold vlpM
  have h := hb.2.1.comp_smul (pow2_pos (-(e * ℓ))).ne'
  simpa [smul_eq_mul] using h

lemma vlp_M_int {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ) :
    Integrable (vlpM b e ℓ) :=
  (vlp_M_cont hb e ℓ).integrable_of_hasCompactSupport (vlp_M_hcs hb e ℓ)

lemma vlp_sym_cont {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (L : Finset ℤ)
    (ε : ℤ → ℂ) : Continuous (vlpSym b e L ε) := by
  unfold vlpSym
  exact continuous_finsetSum _ fun ℓ _ => continuous_const.mul (vlp_M_cont hb e ℓ)

lemma vlp_sym_hcs {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (L : Finset ℤ)
    (ε : ℤ → ℂ) : HasCompactSupport (vlpSym b e L ε) := by
  unfold vlpSym
  induction L using Finset.induction_on with
  | empty => exact (HasCompactSupport.zero : HasCompactSupport (0 : ℝ → ℂ))
  | insert a s ha ih =>
    have e1 : (fun v => ∑ ℓ ∈ insert a s, ε ℓ * vlpM b e ℓ v) =
        (fun v => ε a * vlpM b e a v) + fun v => ∑ ℓ ∈ s, ε ℓ * vlpM b e ℓ v := by
      funext v; simp [Finset.sum_insert ha]
    rw [e1]
    exact ((vlp_M_hcs hb e a).mul_left).add ih

/-- The explicit kernel `∑ ε_ℓ 2^{eℓ} b̌(2^{eℓ} s)`. -/
def vlpK {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (L : Finset ℤ)
    (ε : ℤ → ℂ) (s : ℝ) : ℂ :=
  ∑ ℓ ∈ L, ε ℓ * (((pow2 (e * ℓ) : ℝ) : ℂ) * b01h_chk hb (pow2 (e * ℓ) * s))

lemma vlp_inv_sym {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (L : Finset ℤ)
    (ε : ℤ → ℂ) : inverse1 (vlpSym b e L ε) = vlpK hb e L ε := by
  funext s
  unfold inverse1 vlpSym vlpK
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun ℓ _ => (vlp_band_int hb e ℓ s).const_mul (ε ℓ))]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_const_mul]
  congr 1
  exact vlp_inv_band hb e ℓ s

/-! #### Scalar bounds -/

lemma vlp_b_bound {b : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hb : smoothCompact b {v | r ≤ |v|}) :
    ∃ M ≥ (0:ℝ), ∀ v, ‖b v‖ ≤ M * min |v| |v|⁻¹ := by
  obtain ⟨M0, hM0⟩ := (hb.1 0).continuous.bounded_above_of_compact_support hb.2.1
  obtain ⟨R0, hR0⟩ := hb.2.1.isCompact.isBounded.exists_norm_le
  set R := max R0 r with hR
  have hrR : r ≤ R := le_max_right _ _
  have hRpos : 0 < R := lt_of_lt_of_le hr hrR
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  refine ⟨M0 * (r⁻¹ + R), by positivity, fun v => ?_⟩
  by_cases hv : b v = 0
  · rw [hv, norm_zero]; positivity
  have hvt : v ∈ tsupport b := subset_tsupport _ hv
  have h1 : r ≤ |v| := hb.2.2 hvt
  have h2 : |v| ≤ R := by
    have := hR0 v hvt; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hv0 : 0 < |v| := lt_of_lt_of_le hr h1
  rcases le_total |v| |v|⁻¹ with h | h
  · rw [min_eq_left h]
    calc ‖b v‖ ≤ M0 := hM0 v
      _ ≤ M0 * (r⁻¹ * |v|) := by
          refine le_mul_of_one_le_right hM0' ?_
          rw [← div_eq_inv_mul, one_le_div hr]; exact h1
      _ ≤ M0 * ((r⁻¹ + R) * |v|) := by gcongr; linarith
      _ = M0 * (r⁻¹ + R) * |v| := by ring
  · rw [min_eq_right h]
    calc ‖b v‖ ≤ M0 := hM0 v
      _ ≤ M0 * (R * |v|⁻¹) := by
          refine le_mul_of_one_le_right hM0' ?_
          rw [← div_eq_mul_inv, one_le_div hv0]; exact h2
      _ ≤ M0 * ((r⁻¹ + R) * |v|⁻¹) := by gcongr; have := inv_pos.2 hr; linarith
      _ = M0 * (r⁻¹ + R) * |v|⁻¹ := by ring

lemma vlp_dyadic (e : ℤ) (he : 0 < e) : ∃ C0 ≥ (0:ℝ), ∀ ρ : ℝ, 0 < ρ → ∀ L : Finset ℤ,
    ∑ ℓ ∈ L, min (pow2 (e * ℓ) * ρ) (pow2 (e * ℓ) * ρ)⁻¹ ≤ C0 := by
  obtain ⟨C0, hC0, hD⟩ := b01h_dyadic
  refine ⟨C0, hC0, fun ρ hρ L => ?_⟩
  have hinj : Set.InjOn (fun ℓ : ℤ => e * ℓ) L := fun a _ c _ h =>
    mul_left_cancel₀ he.ne' h
  have := hD ρ hρ (L.image fun ℓ => e * ℓ)
  rw [Finset.sum_image hinj] at this
  simpa [pow2] using this

lemma vlp_min_comm (a : ℝ) : min a⁻¹ a = min a a⁻¹ := min_comm _ _

lemma vlp_sym_bound {b : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hb : smoothCompact b {v | r ≤ |v|})
    (e : ℤ) (he : 0 < e) :
    ∃ B > (0:ℝ), ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε → ∀ η, ‖vlpSym b e L ε η‖ ≤ B := by
  obtain ⟨M, hM0, hM⟩ := vlp_b_bound hr hb
  obtain ⟨C0, hC0, hD⟩ := vlp_dyadic e he
  refine ⟨M * C0 + 1, by positivity, fun L ε hε η => ?_⟩
  have hterm : ∀ ℓ, ‖ε ℓ * vlpM b e ℓ η‖ ≤ M * min (pow2 (e * ℓ) * |η|⁻¹)
      (pow2 (e * ℓ) * |η|⁻¹)⁻¹ := by
    intro ℓ
    have hn : ‖ε ℓ‖ = 1 := by rcases hε ℓ with h | h <;> simp [h]
    rw [norm_mul, hn, one_mul, vlpM]
    refine (hM _).trans (le_of_eq ?_)
    congr 1
    have hp := pow2_pos (-(e * ℓ))
    rw [abs_mul, abs_of_pos hp, ← vlp_pow2_inv (e * ℓ), ← mul_inv, inv_inv, vlp_min_comm]
  calc ‖vlpSym b e L ε η‖ ≤ ∑ ℓ ∈ L, ‖ε ℓ * vlpM b e ℓ η‖ := norm_sum_le _ _
    _ ≤ ∑ ℓ ∈ L, M * min (pow2 (e * ℓ) * |η|⁻¹) (pow2 (e * ℓ) * |η|⁻¹)⁻¹ :=
        Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ ≤ M * C0 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hM0
        by_cases h0 : η = 0
        · simp [h0, hC0]
        · exact hD _ (by positivity) L
    _ ≤ M * C0 + 1 := by linarith

lemma vlp_tau1 (τ : ℝ) (hτ : 0 < τ) : τ * ((1 + τ) ^ 2)⁻¹ ≤ min τ τ⁻¹ := by
  rw [← div_eq_mul_inv]
  refine le_min ?_ ?_
  · exact div_le_self hτ.le (by nlinarith)
  · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hτ]; nlinarith

lemma vlp_tau2 (τ : ℝ) (hτ : 0 < τ) : τ ^ 2 * ((1 + τ) ^ 3)⁻¹ ≤ min τ τ⁻¹ := by
  rw [← div_eq_mul_inv]
  refine le_min ?_ ?_
  · rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos hτ 2, pow_pos hτ 3, pow_pos hτ 4]
  · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hτ]
    nlinarith [pow_pos hτ 2, pow_pos hτ 3]

lemma vlp_ineq1 (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) :
    σ * ((1 + σ * ρ) ^ 2)⁻¹ ≤ ρ⁻¹ * min (σ * ρ) (σ * ρ)⁻¹ := by
  have h := vlp_tau1 (σ * ρ) (by positivity)
  have e : σ * ((1 + σ * ρ) ^ 2)⁻¹ = ρ⁻¹ * (σ * ρ * ((1 + σ * ρ) ^ 2)⁻¹) := by
    field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left h (by positivity)

lemma vlp_ineq2 (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) :
    σ * (σ * ((1 + σ * ρ) ^ 3)⁻¹) ≤ (ρ ^ 2)⁻¹ * min (σ * ρ) (σ * ρ)⁻¹ := by
  have h := vlp_tau2 (σ * ρ) (by positivity)
  have e : σ * (σ * ((1 + σ * ρ) ^ 3)⁻¹) = (ρ ^ 2)⁻¹ * ((σ * ρ) ^ 2 * ((1 + σ * ρ) ^ 3)⁻¹) := by
    field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left h (by positivity)

lemma vlp_K_hasDeriv {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (L : Finset ℤ)
    (ε : ℤ → ℂ) (t : ℝ) :
    HasDerivAt (vlpK hb e L ε) (∑ ℓ ∈ L, ε ℓ * (((pow2 (e * ℓ) : ℝ) : ℂ) *
      (((pow2 (e * ℓ) : ℝ) : ℂ) * deriv (b01h_chk hb) (pow2 (e * ℓ) * t)))) t := by
  unfold vlpK
  exact HasDerivAt.fun_sum fun ℓ _ => (b01h_hasDeriv_scale _ _ t).const_mul (ε ℓ)

lemma vlp_K_diff {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (L : Finset ℤ)
    (ε : ℤ → ℂ) : Differentiable ℝ (vlpK hb e L ε) :=
  fun t => (vlp_K_hasDeriv hb e L ε t).differentiableAt

lemma vlp_K_bounds {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (he : 0 < e) :
    ∃ C ≥ (0:ℝ), ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε → ∀ s : ℝ, s ≠ 0 →
      ‖vlpK hb e L ε s‖ ≤ C * |s|⁻¹ ∧ ‖deriv (vlpK hb e L ε) s‖ ≤ C * (s ^ 2)⁻¹ := by
  set A := b01h_chk hb
  obtain ⟨CA, hCA0, hCA⟩ := b01h_decay1 A 2
  obtain ⟨CA', hCA'0, hCA'⟩ := b01h_decay1 (SchwartzMap.derivCLM ℝ ℂ A) 3
  simp only [SchwartzMap.derivCLM_apply] at hCA'
  obtain ⟨C0, hC0, hD⟩ := vlp_dyadic e he
  refine ⟨(CA + CA') * C0, by positivity, fun L ε hε s hs => ?_⟩
  have hρ : 0 < |s| := abs_pos.2 hs
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hn : ∀ ℓ, ‖ε ℓ‖ = 1 := fun ℓ => by rcases hε ℓ with h | h <;> simp [h]
  have hsum := hD |s| hρ L
  set w : ℤ → ℝ := fun ℓ => min (pow2 (e * ℓ) * |s|) (pow2 (e * ℓ) * |s|)⁻¹ with hw
  refine ⟨?_, ?_⟩
  · calc ‖vlpK hb e L ε s‖ ≤ ∑ ℓ ∈ L, ‖ε ℓ * (((pow2 (e * ℓ) : ℝ) : ℂ) *
          A (pow2 (e * ℓ) * s))‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ L, CA * (|s|⁻¹ * w ℓ) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have hσ := pow2_pos (e * ℓ)
          rw [norm_mul, hn, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
          have h1 := b01h_dec_inv hCA (pow2 (e * ℓ)) s hσ
          calc pow2 (e * ℓ) * ‖A (pow2 (e * ℓ) * s)‖
              ≤ pow2 (e * ℓ) * (CA * ((1 + pow2 (e * ℓ) * |s|) ^ 2)⁻¹) := by gcongr
            _ = CA * (pow2 (e * ℓ) * ((1 + pow2 (e * ℓ) * |s|) ^ 2)⁻¹) := by ring
            _ ≤ CA * (|s|⁻¹ * w ℓ) :=
                mul_le_mul_of_nonneg_left (vlp_ineq1 _ _ hσ hρ) hCA0
      _ = CA * |s|⁻¹ * ∑ ℓ ∈ L, w ℓ := by rw [Finset.mul_sum]; ring_nf
      _ ≤ CA * |s|⁻¹ * C0 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (CA + CA') * C0 * |s|⁻¹ := by
          have : 0 ≤ CA' * C0 * |s|⁻¹ := by positivity
          nlinarith
  · rw [(vlp_K_hasDeriv hb e L ε s).deriv]
    calc ‖∑ ℓ ∈ L, ε ℓ * (((pow2 (e * ℓ) : ℝ) : ℂ) *
          (((pow2 (e * ℓ) : ℝ) : ℂ) * deriv A (pow2 (e * ℓ) * s)))‖
        ≤ ∑ ℓ ∈ L, ‖ε ℓ * (((pow2 (e * ℓ) : ℝ) : ℂ) *
          (((pow2 (e * ℓ) : ℝ) : ℂ) * deriv A (pow2 (e * ℓ) * s)))‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ L, CA' * ((|s| ^ 2)⁻¹ * w ℓ) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have hσ := pow2_pos (e * ℓ)
          rw [norm_mul, hn, one_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hσ.le]
          have h1 := b01h_dec_inv hCA' (pow2 (e * ℓ)) s hσ
          calc pow2 (e * ℓ) * (pow2 (e * ℓ) * ‖deriv A (pow2 (e * ℓ) * s)‖)
              ≤ pow2 (e * ℓ) * (pow2 (e * ℓ) * (CA' * ((1 + pow2 (e * ℓ) * |s|) ^ 3)⁻¹)) := by
                gcongr
            _ = CA' * (pow2 (e * ℓ) * (pow2 (e * ℓ) * ((1 + pow2 (e * ℓ) * |s|) ^ 3)⁻¹)) := by
                ring
            _ ≤ CA' * ((|s| ^ 2)⁻¹ * w ℓ) :=
                mul_le_mul_of_nonneg_left (vlp_ineq2 _ _ hσ hρ) hCA'0
      _ = CA' * (|s| ^ 2)⁻¹ * ∑ ℓ ∈ L, w ℓ := by rw [Finset.mul_sum]; ring_nf
      _ ≤ CA' * (|s| ^ 2)⁻¹ * C0 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (CA + CA') * C0 * (s ^ 2)⁻¹ := by
          rw [hs2]
          have : 0 ≤ CA * C0 * (|s| ^ 2)⁻¹ := by positivity
          nlinarith

/-! #### The one-dimensional Hörmander condition -/

lemma vlp_mvt (K₀ : ℝ → ℂ) (hd : Differentiable ℝ K₀) (Cd : ℝ) (hCd : 0 ≤ Cd)
    (hder : ∀ t : ℝ, t ≠ 0 → ‖deriv K₀ t‖ ≤ Cd * (t ^ 2)⁻¹)
    (u h s : ℝ) (hs : 0 < s) (hh : |h| ≤ s / 2) (hu : 2 * s < |u|) :
    ‖K₀ (u + h) - K₀ u‖ ≤ 16 * Cd * s * (|u| ^ 2)⁻¹ := by
  have hu0 : 0 < |u| := by linarith
  have hder' : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => K₀ (u + τ * h)) (deriv K₀ (u + τ * h) * h) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => u + τ * h) h τ := by
      simpa using ((hasDerivAt_id τ).mul_const h).const_add u
    have := (hd (u + τ * h)).hasDerivAt.scomp τ h1
    rw [Complex.real_smul, mul_comm] at this
    exact this
  have hbound : ∀ τ ∈ Ico (0:ℝ) 1, ‖deriv K₀ (u + τ * h) * h‖ ≤ 16 * Cd * s * (|u| ^ 2)⁻¹ := by
    intro τ hτ
    have hτh : |τ * h| ≤ s / 2 := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      calc τ * |h| ≤ 1 * |h| := by gcongr; exact hτ.2.le
        _ ≤ s / 2 := by linarith
    have hq : 3 / 4 * |u| ≤ |u + τ * h| := by
      have := abs_sub_abs_le_abs_sub u (-(τ * h))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    have hq0 : 0 < |u + τ * h| := by linarith
    have hne : u + τ * h ≠ 0 := abs_pos.1 hq0
    have hi : ((u + τ * h) ^ 2)⁻¹ ≤ 16 / 9 * (|u| ^ 2)⁻¹ := by
      rw [← sq_abs (u + τ * h)]
      rw [show 16 / 9 * (|u| ^ 2)⁻¹ = ((3 / 4 * |u|) ^ 2)⁻¹ by field_simp; norm_num]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hq 2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖deriv K₀ (u + τ * h)‖ * |h| ≤ (Cd * (16 / 9 * (|u| ^ 2)⁻¹)) * (s / 2) :=
          mul_le_mul ((hder _ hne).trans (mul_le_mul_of_nonneg_left hi hCd)) hh
            (abs_nonneg _) (by positivity)
      _ ≤ 16 * Cd * s * (|u| ^ 2)⁻¹ := by
          have : 0 ≤ Cd * s * (|u| ^ 2)⁻¹ := by positivity
          nlinarith
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun τ : ℝ => K₀ (u + τ * h)) (fun τ _ => (hder' τ).hasDerivWithinAt) hbound
  simpa using this

lemma vlp_hormander (K₀ : ℝ → ℂ) (hd : Differentiable ℝ K₀) (Cd : ℝ) (hCd : 0 ≤ Cd)
    (hder : ∀ t : ℝ, t ≠ 0 → ‖deriv K₀ t‖ ≤ Cd * (t ^ 2)⁻¹) :
    Maximal.HormanderInput (((1 : ℕ) : ℝ) + 1) (36 * Cd * Hunt.h02_I2)
      (fun x y : X 1 => K₀ ((x - y) 0)) := by
  intro c s hs y hy
  have hy' : |y 0 - c 0| ≤ s / 2 := hy 0
  have hmeas : MeasurableSet {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
      g = fun t => 36 * Cd * s⁻¹ * ((1 + |t - c 0| / s) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg0 : ∀ t, 0 ≤ g t := fun t => by rw [hg]; positivity
  have hgi : Integrable g := by
    rw [hg]; exact (Hunt.h02_integrable_w2_shift (c 0) s hs).const_mul _
  have hpt : ∀ x ∈ {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c},
      ‖K₀ ((x - y) 0) - K₀ ((x - c) 0)‖ₑ ≤ ENNReal.ofReal (g (Maximal.m02E1 x)) := by
    intro x hx
    have hd' : 2 * s < |x 0 - c 0| := by
      have h1 : (((1 : ℕ) : ℝ) + 1) * s < dist x c := hx
      rw [Hunt.h02_dist] at h1; norm_num at h1; exact h1
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (x - y) 0 = (x 0 - c 0) + (c 0 - y 0) := by simp
    have e2 : (x - c) 0 = x 0 - c 0 := by simp
    have hcy : |c 0 - y 0| ≤ s / 2 := by rw [abs_sub_comm]; exact hy'
    rw [e1, e2]
    refine (vlp_mvt K₀ hd Cd hCd hder _ _ s hs hcy hd').trans ?_
    rw [hg]
    have := Hunt.h02_far_ineq Cd s _ hCd hs hd'
    simpa [Maximal.m02E1] using this
  calc ∫⁻ x in {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c},
        ‖K₀ ((x - y) 0) - K₀ ((x - c) 0)‖ₑ
      ≤ ∫⁻ x in {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c},
          ENNReal.ofReal (g (Maximal.m02E1 x)) := setLIntegral_mono' hmeas hpt
    _ ≤ ∫⁻ x, ENNReal.ofReal (g (Maximal.m02E1 x)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t, ENNReal.ofReal (g t) :=
        Maximal.m02_E1_mp.lintegral_comp_emb Maximal.m02E1.measurableEmbedding
          (fun t => ENNReal.ofReal (g t))
    _ = ENNReal.ofReal (∫ t, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)).symm
    _ = ENNReal.ofReal (36 * Cd * Hunt.h02_I2) := by
        congr 1
        rw [hg, integral_const_mul, Hunt.h02_integral_w2 _ _ hs]
        field_simp

/-! #### `L²` multipliers on `X d` (dimension-free versions of the helpers of
`random_parabolic_band_lp_bounds`) -/

lemma vlp_asL2_congr {d : ℕ} {u v : X d → ℂ} (hu : MemLp u 2 volume) (h : u =ᵐ[volume] v) :
    asL2 u = asL2 v := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left (hu.ae_eq h)]
  exact MemLp.toLp_congr hu _ h

lemma vlp_asL2_add {d : ℕ} {u v : X d → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    asL2 (u + v) = asL2 u + asL2 v := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left (hu.add hv)]
  exact MemLp.toLp_add hu hv

lemma vlp_asL2_smul {d : ℕ} (c : ℂ) {u : X d → ℂ} (hu : MemLp u 2 volume) :
    asL2 (c • u) = c • asL2 u := by
  unfold asL2
  rw [dite_eq_left hu, dite_eq_left (hu.const_smul c)]
  exact MemLp.toLp_const_smul c hu

lemma vlp_memLp_mul {d : ℕ} {m : X d → ℂ} (hm : Continuous m) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    (G : Lp ℂ 2 (volume : Measure (X d))) : MemLp (fun ξ => m ξ * G ξ) 2 volume :=
  MemLp.of_le_mul (Lp.memLp G) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G))
    (ae_of_all _ fun ξ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))

lemma vlp_l2 {d : ℕ} {m : X d → ℂ} (hm : Continuous m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) (f : Lp ℂ 2 (volume : Measure (X d))) :
    ‖multiplierL2 m f‖ ≤ C * ‖f‖ := by
  unfold multiplierL2
  rw [LinearIsometryEquiv.norm_map]
  set G := Lp.fourierTransformₗᵢ (X d) ℂ f
  have hG : MemLp (G : X d → ℂ) 2 volume := Lp.memLp G
  have hmG := vlp_memLp_mul hm hC G
  have e : asL2 (fun ξ => m ξ * G ξ) = hmG.toLp _ := by unfold asL2; rw [dite_eq_left hmG]
  rw [e, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmG)]
  have hle : eLpNorm (fun ξ => m ξ * G ξ) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (G : X d → ℂ) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmG.aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)) 2
  have hfG : ‖f‖ = ‖G‖ := (LinearIsometryEquiv.norm_map _ f).symm
  rw [hfG, Lp.norm_def]
  calc (eLpNorm (fun ξ => m ξ * G ξ) 2 volume).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (G : X d → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top) hle
    _ = C * (eLpNorm (G : X d → ℂ) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

lemma vlp_clm {d : ℕ} {m : X d → ℂ} (hm : Continuous m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) :
    ∃ T : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)),
      (∀ g, T g = multiplierL2 m g) ∧ ‖T‖ ≤ C := by
  set F := Lp.fourierTransformₗᵢ (X d) ℂ
  have hadd : ∀ g h, multiplierL2 m (g + h) = multiplierL2 m g + multiplierL2 m h := by
    intro g h
    unfold multiplierL2
    rw [← map_add]
    congr 1
    rw [← vlp_asL2_add (vlp_memLp_mul hm hC _) (vlp_memLp_mul hm hC _)]
    refine vlp_asL2_congr (vlp_memLp_mul hm hC _) ?_
    rw [map_add]
    filter_upwards [Lp.coeFn_add (F g) (F h)] with ξ hξ
    simp only [Pi.add_apply]
    rw [hξ, Pi.add_apply, mul_add]
  have hsmul : ∀ (c : ℂ) g, multiplierL2 m (c • g) = c • multiplierL2 m g := by
    intro c g
    unfold multiplierL2
    rw [← map_smul]
    congr 1
    rw [← vlp_asL2_smul c (vlp_memLp_mul hm hC _)]
    refine vlp_asL2_congr (vlp_memLp_mul hm hC _) ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (F g)] with ξ hξ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hξ, Pi.smul_apply, smul_eq_mul]
    ring
  let T0 : Lp ℂ 2 (volume : Measure (X d)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (X d)) :=
    { toFun := multiplierL2 m, map_add' := hadd, map_smul' := hsmul }
  refine ⟨T0.mkContinuous C (fun g => vlp_l2 hm hC0 hC g), fun g => rfl, ?_⟩
  exact LinearMap.mkContinuous_norm_le _ hC0 _

lemma vlp_adjoint {d : ℕ} {m : X d → ℂ} (hm : Continuous m) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    (T T' : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)))
    (hT : ∀ g, T g = multiplierL2 m g)
    (hT' : ∀ g, T' g = multiplierL2 (fun ξ => conj (m ξ)) g) : ContinuousLinearMap.adjoint T = T' := by
  have hm' : Continuous fun ξ => conj (m ξ) := Complex.continuous_conj.comp hm
  have hC' : ∀ ξ, ‖conj (m ξ)‖ ≤ C := fun ξ => by rw [Complex.norm_conj]; exact hC ξ
  set F := Lp.fourierTransformₗᵢ (X d) ℂ
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g h
  rw [hT', hT]
  unfold multiplierL2
  have e1 : ∀ (u : Lp ℂ 2 (volume : Measure (X d))) v,
      inner ℂ (F.symm u) v = inner ℂ u (F v) := fun u v => by
    rw [← LinearIsometryEquiv.inner_map_map F, LinearIsometryEquiv.apply_symm_apply]
  have e2 : ∀ (u : Lp ℂ 2 (volume : Measure (X d))) v,
      inner ℂ u (F.symm v) = inner ℂ (F u) v := fun u v => by
    rw [← LinearIsometryEquiv.inner_map_map F, LinearIsometryEquiv.apply_symm_apply]
  rw [e1, e2, Maximal.j03_inner, Maximal.j03_inner]
  refine integral_congr_ae ?_
  filter_upwards [Maximal.m03_coe_asL2 (vlp_memLp_mul hm' hC' (F g)),
    Maximal.m03_coe_asL2 (vlp_memLp_mul hm hC (F h))] with ξ h1 h2
  rw [h1, h2, map_mul, Complex.conj_conj]
  ring

lemma vlp_represents {d : ℕ} {m K₀ : X d → ℂ} (hK₀ : Continuous K₀)
    (T : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp ℂ 2 (volume : Measure (X d)))
    (hT : ∀ g, T g = multiplierL2 m g)
    (hid : ∀ f : X d → ℂ, MemLp f 2 volume →
      (multiplierL2 m (asL2 f) : X d → ℂ) =ᵐ[volume] fun x ↦ ∫ y, K₀ (x - y) * f y) :
    Maximal.KernelRepresents T (fun x y ↦ K₀ (x - y)) := by
  intro f hfm ⟨M, hM⟩ hfc
  have hf2 : MemLp f 2 volume :=
    hfc.memLp_of_bound hfm.aestronglyMeasurable M (ae_of_all _ hM)
  have hf1 : Integrable f :=
    (HasCompactSupport.memLp_of_bound (p := 1) hfc hfm.aestronglyMeasurable M (ae_of_all _ hM))
      |> memLp_one_iff_integrable.1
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

/-! #### The kernel representation on `X 1` -/

lemma vlp_inner_X1 (ξ x : X 1) : inner ℝ ξ x = x 0 * ξ 0 := by
  simp [PiLp.inner_apply, mul_comm]

lemma vlp_inv_X1 (h : X 1 → ℂ) (x : X 1) :
    𝓕⁻ h x = ∫ ξ, h ξ * character (x 0 * ξ 0) := by
  rw [Real.fourierInv_eq]
  congr 1; ext ξ
  rw [Circle.smul_def, ← b01h_char_eq, smul_eq_mul, mul_comm, vlp_inner_X1]

lemma vlp_int_X1 (F : ℝ → ℂ) : ∫ ξ : X 1, F (ξ 0) = ∫ t, F t :=
  Maximal.m02_E1_mp.integral_comp' (g := F)

lemma vlp_kernel_rep {m : ℝ → ℂ} (hmc : Continuous m) (hms : HasCompactSupport m)
    (f : X 1 → ℂ) (hf : MemLp f 2 volume) :
    (multiplierL2 (fun ξ : X 1 => m (ξ 0)) (asL2 f) : X 1 → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, inverse1 m ((x - y) 0) * f y := by
  set mt : X 1 → ℂ := fun ξ => m (ξ 0) with hmt_def
  have hmtc : Continuous mt := hmc.comp (by fun_prop)
  obtain ⟨Cm, hCm⟩ := hmc.bounded_above_of_compact_support hms
  have hm1 : Integrable mt :=
    (Maximal.m02_E1_mp.integrable_comp_emb Maximal.m02E1.measurableEmbedding).2
      (hmc.integrable_of_hasCompactSupport hms)
  have hm2 : MemLp mt 2 volume :=
    (hmc.memLp_of_hasCompactSupport hms).comp_measurePreserving Maximal.m02_E1_mp
  set F : X 1 → ℂ := (Lp.fourierTransformₗᵢ (X 1) ℂ (asL2 f) : X 1 → ℂ) with hF_def
  have hF2 : MemLp F 2 volume := Lp.memLp _
  have hmF1 : Integrable (fun ξ => mt ξ * F ξ) := hm2.integrable_mul hF2
  have hmF2 : MemLp (fun ξ => mt ξ * F ξ) 2 volume :=
    MemLp.of_le_mul hF2 (hmtc.aestronglyMeasurable.mul hF2.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCm _) (norm_nonneg _))
  have hrep : multiplierL2 mt (asL2 f) =
      (Lp.fourierTransformₗᵢ (X 1) ℂ).symm (hmF2.toLp _) := by
    unfold multiplierL2; rw [b01h_asL2_of _ hmF2]
  rw [hrep]
  filter_upwards [b01h_L2inv_ae _ hmF1 hmF2] with x hx
  rw [hx, vlp_inv_X1]
  set G : X 1 → ℂ := fun ξ => conj (mt ξ * character (x 0 * ξ 0)) with hG_def
  have hGc : Continuous G := by
    rw [hG_def]
    exact Complex.continuous_conj.comp (hmtc.mul (continuous_character.comp (by fun_prop)))
  have hGn : ∀ ξ, ‖G ξ‖ = ‖mt ξ‖ := fun ξ => by
    simp only [G, Complex.norm_conj, norm_mul, norm_character, mul_one]
  have hG1 : Integrable G :=
    hm1.norm.mono' hGc.aestronglyMeasurable (ae_of_all _ fun ξ => (hGn ξ).le)
  have hG2 : MemLp G 2 volume :=
    hm2.of_le hGc.aestronglyMeasurable (ae_of_all _ fun ξ => (hGn ξ).le)
  set g := (Lp.fourierTransformₗᵢ (X 1) ℂ).symm (hG2.toLp G) with hg_def
  have hpt : ∀ y : X 1, conj (𝓕⁻ G y) = inverse1 m ((x - y) 0) := by
    intro y
    rw [vlp_inv_X1, ← integral_conj, inverse1,
      ← vlp_int_X1 (fun t => m t * character ((x - y) 0 * t))]
    congr 1; ext ξ
    simp only [G, hmt_def, map_mul, Complex.conj_conj, PiLp.sub_apply]
    rw [← b01h_char_neg]
    have : x 0 * ξ 0 = (x 0 - y 0) * ξ 0 + y 0 * ξ 0 := by ring
    rw [this, character_add ((x 0 - y 0) * ξ 0)]
    have h2 : character (-(y 0 * ξ 0)) * character (y 0 * ξ 0) = 1 := by
      rw [← character_add, neg_add_cancel]; simp [character]
    linear_combination (m (ξ 0) * character ((x 0 - y 0) * ξ 0)) * h2
  have hL : inner ℂ g (asL2 f) = ∫ y, inverse1 m ((x - y) 0) * f y := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [b01h_L2inv_ae G hG1 hG2, hf.coeFn_toLp] with y hy1 hy2
    rw [← hg_def] at hy1
    rw [RCLike.inner_apply, hy1, b01h_asL2_of f hf, hy2, hpt, mul_comm]
  have hR : inner ℂ g (asL2 f) = ∫ ξ, mt ξ * F ξ * character (x 0 * ξ 0) := by
    rw [← (Lp.fourierTransformₗᵢ (X 1) ℂ).inner_map_map g (asL2 f), hg_def,
      LinearIsometryEquiv.apply_symm_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG2.coeFn_toLp] with ξ hξ
    rw [RCLike.inner_apply, hξ]
    simp only [G, Complex.conj_conj, ← hF_def]
    ring
  rw [← hR, hL]

/-! #### Calderón–Zygmund interpolation (weak `(1,1)` and strong `(2,2)`) on `X 1` with the
explicit dilation constant `2` -/

set_option maxHeartbeats 400000 in
lemma vlp_j03 (p : ℝ) (hp : 1 < p) :
    ∃ C > (0 : ℝ),
      ∀ (T : Lp ℂ 2 (volume : Measure (X 1)) →L[ℂ] Lp ℂ 2 (volume : Measure (X 1)))
        (K K' : X 1 → X 1 → ℂ) (A B : ℝ),
        ‖T‖ ≤ B → 0 ≤ A →
        StronglyMeasurable (Function.uncurry K) → Maximal.KernelRepresents T K →
        Maximal.HormanderInput (((1 : ℕ) : ℝ) + 1) A K →
        StronglyMeasurable (Function.uncurry K') →
        Maximal.KernelRepresents (ContinuousLinearMap.adjoint T) K' →
        Maximal.HormanderInput (((1 : ℕ) : ℝ) + 1) A K' →
        ∀ f : X 1 → ℂ, MemLp f 2 volume → MemLp f (ENNReal.ofReal p) volume →
          eLpNorm (T (asL2 f) : X 1 → ℂ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * (1 + A + B ^ 2)) * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · obtain ⟨C, hC, hlow⟩ := Maximal.j03_low (d := 1) p hp hp2
    refine ⟨C, hC, ?_⟩
    intro T K K' A B hB hA hK hrep hH _ _ _ f hf2 hfp
    exact hlow T K A B hB hA hK hrep hH f hf2 hfp
  · refine ⟨1, one_pos, fun T K K' A B hB hA hK hrep hH _ _ _ f hf2 hfp => ?_⟩
    have h2 : ENNReal.ofReal 2 = 2 := by simp
    rw [h2]
    have h := Maximal.m03_op_enorm T hB (asL2 f)
    rw [Maximal.m03_enorm_asL2 hf2, Lp.enorm_def] at h
    refine h.trans ?_
    gcongr
    nlinarith only [hA, sq_nonneg (B - 1)]
  · have hp1 : 0 < p - 1 := by linarith
    have hq1 : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ hp1]; linarith
    obtain ⟨Cq, hCq, hlow⟩ := Maximal.j03_low (d := 1) (p / (p - 1)) hq1 hq2
    exact ⟨Cq, hCq, fun T K K' A B hB hA hK hrep hH hK' hrep' hH' f hf2 hfp =>
      Maximal.j03_high p hp2 Cq hlow T K' A B hB hA hK' hrep' hH' f hf2⟩

lemma vlp_horm_mono {K : X 1 → X 1 → ℂ} {A A' : ℝ} (h : A ≤ A')
    (hK : Maximal.HormanderInput (((1 : ℕ) : ℝ) + 1) A K) :
    Maximal.HormanderInput (((1 : ℕ) : ℝ) + 1) A' K :=
  fun c s hs y hy => (hK c s hs y hy).trans (ENNReal.ofReal_le_ofReal h)

/-! #### The data of the one-dimensional CZ operator -/

lemma vlp_data {b : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hb : smoothCompact b {v | r ≤ |v|})
    (e : ℤ) (he : 0 < e) :
    ∃ B > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε →
      (∀ η, ‖vlpSym b e L ε η‖ ≤ B) ∧
      Maximal.HormanderInput (((1 : ℕ) : ℝ) + 1) A
        (fun x y : X 1 => inverse1 (vlpSym b e L ε) ((x - y) 0)) ∧
      Continuous (inverse1 (vlpSym b e L ε)) := by
  obtain ⟨B, hB, hsym⟩ := vlp_sym_bound hr hb e he
  obtain ⟨C, hC, hK⟩ := vlp_K_bounds hb e he
  refine ⟨B, hB, 36 * C * Hunt.h02_I2, by have := Hunt.h02_I2_nonneg; positivity,
    fun L ε hε => ⟨hsym L ε hε, ?_, ?_⟩⟩
  · rw [vlp_inv_sym hb]
    exact vlp_hormander _ (vlp_K_diff hb e L ε) C hC fun t ht => (hK L ε hε t ht).2
  · rw [vlp_inv_sym hb]; exact (vlp_K_diff hb e L ε).continuous

lemma vlp_conj_sc {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) :
    smoothCompact (fun u => conj (b u)) S := by
  refine ⟨fun r => Complex.conjCLE.contDiff.comp (hb.1 r), ?_, ?_⟩
  · exact hb.2.1.comp_left (g := fun z : ℂ => conj z) (by simp)
  · exact (tsupport_comp_subset (g := fun z : ℂ => conj z) (by simp) b).trans hb.2.2

lemma vlp_conj_sym (b : ℝ → ℂ) (e : ℤ) (L : Finset ℤ) {ε : ℤ → ℂ} (hε : IsSigns ε) (η : ℝ) :
    conj (vlpSym b e L ε η) = vlpSym (fun u => conj (b u)) e L ε η := by
  unfold vlpSym vlpM
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have he : conj (ε ℓ) = ε ℓ := by rcases hε ℓ with h | h <;> simp [h]
  rw [map_mul, he]

/-! #### One-dimensional analytic facts -/

lemma vlp_inv_bdd {m : ℝ → ℂ} (s : ℝ) : ‖inverse1 m s‖ ≤ ∫ η, ‖m η‖ := by
  unfold inverse1
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext η; rw [norm_mul, norm_character, mul_one]

lemma vlp_inv_cont {m : ℝ → ℂ} (hm : Integrable m) : Continuous (inverse1 m) := by
  rw [Vector.q09l_inverse1_eq]; exact Vector.q09l_cont hm 1

lemma vlp_conv_cont {k g : ℝ → ℂ} (hk : Continuous k) {Mk : ℝ} (hkb : ∀ s, ‖k s‖ ≤ Mk)
    (hg : Integrable g) : Continuous (fun t => ∫ z, k (t - z) * g z) := by
  refine continuous_of_dominated (bound := fun z => Mk * ‖g z‖) (fun t => ?_) (fun t => ?_)
    (hg.norm.const_mul Mk) (ae_of_all _ fun z => ?_)
  · exact ((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  · exact ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hkb _) (norm_nonneg _)
  · exact (hk.comp (continuous_id.sub continuous_const)).mul continuous_const

lemma vlp_mult_cont {m g : ℝ → ℂ} (hm : Integrable m) (hg : Integrable g) :
    Continuous (multiplier1 m g) := by
  have e : multiplier1 m g = fun t => ∫ z, inverse1 m (t - z) * g z :=
    funext (vlp_conv hm hg)
  rw [e]
  exact vlp_conv_cont (vlp_inv_cont hm) vlp_inv_bdd hg

def vlpW (z : ℝ) : ℝ := ((1 + |z|) ^ 2)⁻¹

lemma vlp_W_pos (z : ℝ) : 0 < vlpW z := by unfold vlpW; positivity

lemma vlp_W_le (z : ℝ) : vlpW z ≤ 1 := by
  unfold vlpW; exact inv_le_one_of_one_le₀ (by nlinarith [abs_nonneg z])

lemma vlp_decay_int {g : ℝ → ℂ} (hgc : Continuous g) {A : ℝ} (hA : ∀ z, ‖g z‖ ≤ A * vlpW z) :
    Integrable g :=
  (Hunt.h02_integrable_w2.const_mul A).mono' hgc.aestronglyMeasurable
    (ae_of_all _ fun z => hA z)

lemma vlp_decay_memLp {g : ℝ → ℂ} (hgc : Continuous g) {A : ℝ} (hA : ∀ z, ‖g z‖ ≤ A * vlpW z)
    {q : ℝ} (hq : 1 ≤ q) : MemLp g (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hA0 : 0 ≤ A := by
    have h := hA 0
    have h1 : vlpW 0 = 1 := by simp [vlpW]
    rw [h1, mul_one] at h; exact (norm_nonneg _).trans h
  rw [← integrable_norm_rpow_iff hgc.aestronglyMeasurable (by simpa using hq0)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
  refine (Hunt.h02_integrable_w2.const_mul (A ^ q)).mono'
    (hgc.norm.rpow_const fun _ => Or.inr hq0.le).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hw := vlp_W_pos z
  calc ‖g z‖ ^ q ≤ (A * vlpW z) ^ q := Real.rpow_le_rpow (norm_nonneg _) (hA z) hq0.le
    _ = A ^ q * vlpW z ^ q := Real.mul_rpow hA0 hw.le
    _ ≤ A ^ q * vlpW z ^ (1:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hw (vlp_W_le z) hq)
          (by positivity)
    _ = A ^ q * ((1 + |z|) ^ 2)⁻¹ := by rw [Real.rpow_one]; rfl

/-! #### The one-dimensional `L^p` bound for the randomized vertical symbols -/

lemma vlp_slice_ae {m g : ℝ → ℂ} (hmc : Continuous m) (hms : HasCompactSupport m)
    (hg1 : Integrable g) (hg2 : MemLp (fun x : X 1 => g (x 0)) 2 volume) :
    (multiplierL2 (fun ξ : X 1 => m (ξ 0)) (asL2 (fun x : X 1 => g (x 0))) : X 1 → ℂ)
      =ᵐ[volume] fun x => multiplier1 m g (x 0) := by
  filter_upwards [vlp_kernel_rep hmc hms _ hg2] with x hx
  rw [hx, vlp_conv (hmc.integrable_of_hasCompactSupport hms) hg1]
  have e : ∀ y : X 1, inverse1 m ((x - y) 0) * g (y 0) =
      (fun t => inverse1 m (x 0 - t) * g t) (y 0) := fun y => by simp
  simp_rw [e]
  exact vlp_int_X1 (fun t => inverse1 m (x 0 - t) * g t)

lemma vlp_rep {m : ℝ → ℂ} (hmc : Continuous m) (hms : HasCompactSupport m)
    (T : Lp ℂ 2 (volume : Measure (X 1)) →L[ℂ] Lp ℂ 2 (volume : Measure (X 1)))
    (hT : ∀ g, T g = multiplierL2 (fun ξ : X 1 => m (ξ 0)) g) :
    Maximal.KernelRepresents T (fun x y : X 1 => inverse1 m ((x - y) 0)) ∧
      StronglyMeasurable (Function.uncurry fun x y : X 1 => inverse1 m ((x - y) 0)) := by
  have hk : Continuous (inverse1 m) := vlp_inv_cont (hmc.integrable_of_hasCompactSupport hms)
  have hK0 : Continuous (fun z : X 1 => inverse1 m (z 0)) := hk.comp (by fun_prop)
  refine ⟨vlp_represents hK0 T hT (fun f hf => vlp_kernel_rep hmc hms f hf), ?_⟩
  exact (hK0.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable

lemma vlp_E1 (x : X 1) : Maximal.m02E1 x = x 0 := rfl

lemma vlp_one_dim {b : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hb : smoothCompact b {v | r ≤ |v|})
    (e : ℤ) (he : 0 < e) (p : ℝ) (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ (L : Finset ℤ) (ε : ℤ → ℂ), IsSigns ε → ∀ g : ℝ → ℂ, Continuous g →
      (∃ A, ∀ z, ‖g z‖ ≤ A * vlpW z) →
      eLpNorm (multiplier1 (vlpSym b e L ε) g) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hb' := vlp_conj_sc hb
  obtain ⟨B1, hB1, A1, hA1, hd1⟩ := vlp_data hr hb e he
  obtain ⟨B2, hB2, A2, hA2, hd2⟩ := vlp_data hr hb' e he
  obtain ⟨Cp, hCp, hJ⟩ := vlp_j03 p hp
  obtain ⟨B, hBd⟩ : ∃ B, B = max B1 B2 := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = max A1 A2 := ⟨_, rfl⟩
  have hB0 : 0 < B := hBd ▸ lt_max_of_lt_left hB1
  have hA0 : 0 ≤ A := hAd ▸ le_max_of_le_left hA1
  refine ⟨Cp * (1 + A + B ^ 2), by positivity, fun L ε hε g hgc ⟨Ag, hAg⟩ => ?_⟩
  obtain ⟨hs1, hH1, hk1⟩ := hd1 L ε hε
  obtain ⟨-, hH2, hk2⟩ := hd2 L ε hε
  have hmc : Continuous (vlpSym b e L ε) := vlp_sym_cont hb e L ε
  have hmc' : Continuous (vlpSym (fun u => conj (b u)) e L ε) := vlp_sym_cont hb' e L ε
  obtain ⟨mt, hmt⟩ : ∃ mt : X 1 → ℂ, mt = fun ξ => vlpSym b e L ε (ξ 0) := ⟨_, rfl⟩
  have hmtc : Continuous mt := by rw [hmt]; exact hmc.comp (by fun_prop)
  have hmtb : ∀ ξ, ‖mt ξ‖ ≤ B := fun ξ => by rw [hmt, hBd]; exact (hs1 _).trans (le_max_left _ _)
  obtain ⟨T, hT, hTn⟩ := vlp_clm hmtc hB0.le hmtb
  have hmtc' : Continuous fun ξ => conj (mt ξ) := Complex.continuous_conj.comp hmtc
  have hmtb' : ∀ ξ, ‖conj (mt ξ)‖ ≤ B := fun ξ => by rw [Complex.norm_conj]; exact hmtb ξ
  obtain ⟨T', hT', -⟩ := vlp_clm hmtc' hB0.le hmtb'
  have hadj : ContinuousLinearMap.adjoint T = T' := vlp_adjoint hmtc hmtb T T' hT hT'
  have hconj : (fun ξ : X 1 => conj (mt ξ)) = fun ξ => vlpSym (fun u => conj (b u)) e L ε (ξ 0) := by
    funext ξ; rw [hmt]; exact vlp_conj_sym b e L hε _
  have hT'' : ∀ g, T' g = multiplierL2 (fun ξ : X 1 => vlpSym (fun u => conj (b u)) e L ε (ξ 0)) g := fun g => by
    rw [hT', hconj]
  have hrep1 := vlp_rep hmc (vlp_sym_hcs hb e L ε) T (fun g => by rw [hT, hmt])
  subst hadj
  have hrep2 := vlp_rep hmc' (vlp_sym_hcs hb' e L ε) _ hT''
  have hg1 : Integrable g := vlp_decay_int hgc hAg
  have hG2 : MemLp (fun x : X 1 => g (x 0)) 2 volume := by
    have := (vlp_decay_memLp hgc hAg (q := 2) (by norm_num)).comp_measurePreserving
      Maximal.m02_E1_mp
    rw [Function.comp_def] at this; simp only [vlp_E1] at this; simpa using this
  have hGp : MemLp (fun x : X 1 => g (x 0)) (ENNReal.ofReal p) volume := by
    have := (vlp_decay_memLp hgc hAg hp.le).comp_measurePreserving Maximal.m02_E1_mp
    rw [Function.comp_def] at this; simp only [vlp_E1] at this; exact this
  have key := hJ T _ _ A B hTn hA0 hrep1.2 hrep1.1 (vlp_horm_mono (hAd ▸ le_max_left _ _) hH1)
    hrep2.2 hrep2.1 (vlp_horm_mono (hAd ▸ le_max_right _ _) hH2) _ hG2 hGp
  rw [hT, hmt] at key
  have hae := vlp_slice_ae hmc (vlp_sym_hcs hb e L ε) hg1 hG2
  rw [eLpNorm_congr_ae hae] at key
  have hmc1 : Continuous (multiplier1 (vlpSym b e L ε) g) :=
    vlp_mult_cont (hmc.integrable_of_hasCompactSupport (vlp_sym_hcs hb e L ε)) hg1
  have e1 := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) (f := Maximal.m02E1)
    hmc1.aestronglyMeasurable Maximal.m02_E1_mp
  have e2 := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) (f := Maximal.m02E1)
    hgc.aestronglyMeasurable Maximal.m02_E1_mp
  rw [Function.comp_def] at e1 e2
  simp only [vlp_E1] at e1 e2
  rw [e1, e2] at key
  exact key

/-! #### Linearity, Khintchine, and the one-dimensional square function -/

lemma vlp_conv_int {k g : ℝ → ℂ} (hk : Continuous k) {Mk : ℝ} (hkb : ∀ s, ‖k s‖ ≤ Mk)
    (hg : Integrable g) (t : ℝ) : Integrable (fun z => k (t - z) * g z) :=
  (hg.norm.const_mul Mk).mono'
    (((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable)
    (ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hkb _) (norm_nonneg _))

lemma vlp_mult_sum {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e : ℤ) (L : Finset ℤ)
    (ε : ℤ → ℂ) {g : ℝ → ℂ} (hg : Integrable g) (t : ℝ) :
    multiplier1 (vlpSym b e L ε) g t = ∑ ℓ ∈ L, ε ℓ * multiplier1 (vlpM b e ℓ) g t := by
  have hsym : Integrable (vlpSym b e L ε) :=
    (vlp_sym_cont hb e L ε).integrable_of_hasCompactSupport (vlp_sym_hcs hb e L ε)
  have hk : ∀ s, inverse1 (vlpSym b e L ε) s = ∑ ℓ ∈ L, ε ℓ * inverse1 (vlpM b e ℓ) s := by
    intro s
    rw [vlp_inv_sym hb, vlpK]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [vlp_inv_band hb]
  rw [vlp_conv hsym hg]
  simp_rw [hk, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun ℓ _ => (vlp_conv_int (vlp_inv_cont (vlp_M_int hb e ℓ))
    vlp_inv_bdd hg t).const_mul (ε ℓ))]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_const_mul, vlp_conv (vlp_M_int hb e ℓ) hg]

lemma vlp_lint_pow {α E : Type*} [MeasureSpace α] [NormedAddCommGroup E] {g : α → E}
    (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖g x‖ₑ ^ p = eLpNorm g (ENNReal.ofReal p) volume ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

lemma vlp_sq_1d {b : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hb : smoothCompact b {v | r ≤ |v|})
    (e : ℤ) (he : 0 < e) (p : ℝ) (hp : 1 < p) :
    ∃ C2 > (0:ℝ), ∀ (L : Finset ℤ) (g : ℝ → ℂ), Continuous g →
      (∃ A, ∀ z, ‖g z‖ ≤ A * vlpW z) →
      ∫⁻ t, (∑ ℓ ∈ L, ‖multiplier1 (vlpM b e ℓ) g t‖ₑ ^ 2) ^ (p / 2) ≤
        ENNReal.ofReal (12 * 2 ^ (p / 2)) *
          (ENNReal.ofReal C2 * eLpNorm g (ENNReal.ofReal p) volume) ^ p := by
  obtain ⟨C2, hC2, hB2⟩ := vlp_one_dim hr hb e he p hp
  refine ⟨C2, hC2, fun L g hgc hdec => ?_⟩
  have hp0 : 0 < p := by linarith
  have hg1 : Integrable g := by obtain ⟨A, hA⟩ := hdec; exact vlp_decay_int hgc hA
  set gS : Finset ℤ → ℝ → ℂ := fun S t => multiplier1 (vlpSym b e L (b03_eps S)) g t with hgS
  have hpt : ∀ t, ∀ S ∈ L.powerset,
      gS S t = ∑ ℓ ∈ L, b03_eps S ℓ * multiplier1 (vlpM b e ℓ) g t :=
    fun t S _ => vlp_mult_sum hb e L _ hg1 t
  have hgm : ∀ S, AEStronglyMeasurable (gS S) volume := fun S =>
    (vlp_mult_cont ((vlp_sym_cont hb e L _).integrable_of_hasCompactSupport
      (vlp_sym_hcs hb e L _)) hg1).aestronglyMeasurable
  set Y := ENNReal.ofReal C2 * eLpNorm g (ENNReal.ofReal p) volume
  have hN : ENNReal.ofReal ((2:ℝ) ^ L.card) = ((L.powerset.card : ℕ) : ℝ≥0∞) := by
    rw [Finset.card_powerset]; push_cast
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  have hN0 : ENNReal.ofReal ((2:ℝ) ^ L.card) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hmain : ENNReal.ofReal ((2:ℝ) ^ L.card) *
      ∫⁻ t, (∑ ℓ ∈ L, ‖multiplier1 (vlpM b e ℓ) g t‖ₑ ^ 2) ^ (p / 2) ≤
      ENNReal.ofReal ((2:ℝ) ^ L.card) * (ENNReal.ofReal (12 * 2 ^ (p / 2)) * Y ^ p) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ t, ENNReal.ofReal ((2:ℝ) ^ L.card) *
          (∑ ℓ ∈ L, ‖multiplier1 (vlpM b e ℓ) g t‖ₑ ^ 2) ^ (p / 2)
        ≤ ∫⁻ t, ENNReal.ofReal (12 * 2 ^ (p / 2)) * ∑ S ∈ L.powerset, ‖gS S t‖ₑ ^ p := by
          refine lintegral_mono fun t => ?_
          have := b03_khin_enn (fun ℓ => multiplier1 (vlpM b e ℓ) g t) L hp0
          refine this.trans_eq ?_
          congr 1
          exact Finset.sum_congr rfl fun S hS => by rw [hpt t S hS]
      _ = ENNReal.ofReal (12 * 2 ^ (p / 2)) * ∑ S ∈ L.powerset, ∫⁻ t, ‖gS S t‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun S _ => ((hgm S).enorm.pow_const p)]
      _ ≤ ENNReal.ofReal (12 * 2 ^ (p / 2)) * ∑ S ∈ L.powerset, Y ^ p := by
          gcongr with S hS
          rw [vlp_lint_pow (hgm S) hp0]
          exact ENNReal.rpow_le_rpow (hB2 L (b03_eps S) (b03_isSigns S) g hgc hdec) hp0.le
      _ = ENNReal.ofReal ((2:ℝ) ^ L.card) * (ENNReal.ofReal (12 * 2 ^ (p / 2)) * Y ^ p) := by
          rw [Finset.sum_const, nsmul_eq_mul, hN]; ring
  exact (ENNReal.mul_le_mul_iff_right hN0 ENNReal.ofReal_ne_top).1 hmain

/-! #### Slices of Schwartz functions -/

lemma vlp_schwartz_decay (f : SchwartzMap Plane ℂ) :
    ∃ A, ∀ u z : ℝ, ‖f (point u z)‖ ≤ A * vlpW z := by
  obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, ∀ x : Plane, ‖f x‖ * (1 + ‖x‖) ^ 2 ≤ C := by
    refine ⟨2 ^ 2 * (Finset.Iic (2, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
      mul_nonneg (by positivity) (apply_nonneg _ _), fun x => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0)
      le_rfl le_rfl f x
    rw [norm_iteratedFDeriv_zero] at this
    have h2 : (2:ℝ) ^ (2, 0).1 = 2 ^ 2 := rfl
    rw [h2] at this
    linarith [mul_comm (‖f x‖) ((1 + ‖x‖) ^ 2)]
  refine ⟨C, fun u z => ?_⟩
  have h1 : |z| ≤ ‖point u z‖ := (k02_k07_point_abs u z).2
  have h2 : (1 + |z|) ^ 2 ≤ (1 + ‖point u z‖) ^ 2 := by gcongr
  have hp : 0 < (1 + |z|) ^ 2 := by positivity
  unfold vlpW
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  calc ‖f (point u z)‖ * (1 + |z|) ^ 2 ≤ ‖f (point u z)‖ * (1 + ‖point u z‖) ^ 2 := by gcongr
    _ ≤ C := hC _

lemma vlp_slice_cont (f : SchwartzMap Plane ℂ) (u : ℝ) : Continuous (fun z => f (point u z)) :=
  f.continuous.comp (k02_k11_point_cont.comp (continuous_const.prodMk continuous_id))

lemma vlp_Q_eq {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ)
    (f : SchwartzMap Plane ℂ) (x : Plane) :
    vlpQ b e ℓ f x = ∫ z, inverse1 (vlpM b e ℓ) (x 1 - z) * f (point (x 0) z) := by
  obtain ⟨A, hA⟩ := vlp_schwartz_decay f
  unfold vlpQ
  exact vlp_conv (vlp_M_int hb e ℓ) (vlp_decay_int (vlp_slice_cont f _) (hA _)) _

lemma vlp_Q_cont {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ)
    (f : SchwartzMap Plane ℂ) : Continuous (vlpQ b e ℓ f) := by
  obtain ⟨A, hA⟩ := vlp_schwartz_decay f
  have hk := vlp_inv_cont (vlp_M_int hb e ℓ)
  set Mk := ∫ η, ‖vlpM b e ℓ η‖
  have hkb : ∀ s, ‖inverse1 (vlpM b e ℓ) s‖ ≤ Mk := vlp_inv_bdd
  have e1 : vlpQ b e ℓ f = fun x => ∫ z, inverse1 (vlpM b e ℓ) (x 1 - z) * f (point (x 0) z) :=
    funext (vlp_Q_eq hb e ℓ f)
  rw [e1]
  have hpc : ∀ z, Continuous fun x : Plane => point (x 0) z := fun z =>
    k02_k11_point_cont.comp ((by fun_prop : Continuous fun x : Plane => x 0).prodMk
      continuous_const)
  refine continuous_of_dominated (bound := fun z => Mk * (A * vlpW z)) (fun x => ?_)
    (fun x => ae_of_all _ fun z => ?_) ((Hunt.h02_integrable_w2.const_mul A).const_mul Mk)
    (ae_of_all _ fun z => ?_)
  · exact ((hk.comp (continuous_const.sub continuous_id)).mul
      (vlp_slice_cont f _)).aestronglyMeasurable
  · rw [norm_mul]; exact mul_le_mul (hkb _) (hA _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hkb 0))
  · exact (hk.comp ((by fun_prop : Continuous fun x : Plane => x 1).sub continuous_const)).mul
      (f.continuous.comp (hpc z))

lemma vlp_sqrt_pow (a : ℤ → ℂ) (L : Finset ℤ) (p : ℝ) :
    ‖Real.sqrt (∑ ℓ ∈ L, ‖a ℓ‖ ^ 2)‖ₑ ^ p = (∑ ℓ ∈ L, ‖a ℓ‖ₑ ^ 2) ^ (p / 2) := by
  set T := ∑ ℓ ∈ L, ‖a ℓ‖ ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have e1 : (∑ ℓ ∈ L, ‖a ℓ‖ₑ ^ 2) = ENNReal.ofReal T := by
    rw [hT, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [e1, Real.enorm_eq_ofReal (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg hT0 (by norm_num), ← ENNReal.rpow_mul]
  congr 1; ring

lemma vlp_hP (q : ℝ × ℝ) : b01hP q = point q.1 q.2 := by
  ext i; fin_cases i <;> simp

lemma vlp_f_lint (f : SchwartzMap Plane ℂ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ u, ∫⁻ y, ‖f (point u y)‖ₑ ^ p = eLpNorm f (ENNReal.ofReal p) volume ^ p := by
  have hm : AEMeasurable (fun q : ℝ × ℝ => ‖f (b01hP q)‖ₑ ^ p) (volume.prod volume) := by
    have hc : Continuous fun q : ℝ × ℝ => f (b01hP q) := by
      simp_rw [vlp_hP]; exact f.continuous.comp k02_k11_point_cont
    exact (hc.measurable.enorm.pow_const p).aemeasurable
  rw [← vlp_lint_pow f.continuous.aestronglyMeasurable hp,
    ← b01hP_mp.lintegral_comp_emb b01hP.measurableEmbedding (fun x => ‖f x‖ₑ ^ p)]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, lintegral_prod _ hm]
  simp only [vlp_hP]

/-- **Vertical Littlewood–Paley** (VLP).  For a smooth compactly supported cutoff `b`
    vanishing on `(-r, r)`, `r > 0`, and band scale `2^{eℓ}` (`e ≥ 1`), the square
    function of the vertical band multipliers `Q_ℓ f = vlpQ b e ℓ f` (symbol
    `b(2^{-eℓ} ξ₂)`, acting on vertical slices) is bounded on `L^p`, `1 < p < ∞`,
    uniformly over finite band sets.  Proof: Calderón–Zygmund interpolation on `X 1` for the
    randomized symbols (Hörmander condition from the kernel bounds), Fubini over vertical
    slices, and Khintchine's inequality (as in `parabolic_littlewood_paley_proof`). -/
theorem vertical_littlewood_paley (b : ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (hb : smoothCompact b {v | r ≤ |v|}) (e : ℤ) (he : 0 < e) (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ (L : Finset ℤ) (f : SchwartzMap Plane ℂ),
      eLpNorm (fun x ↦ Real.sqrt (∑ ℓ ∈ L, ‖vlpQ b e ℓ f x‖ ^ 2)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C2, hC2, hsq⟩ := vlp_sq_1d hr hb e he p hp
  have hp0 : 0 < p := by linarith
  set c : ℝ := 12 * 2 ^ (p / 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c ^ (1 / p) * C2, by positivity, fun L f => ?_⟩
  obtain ⟨A, hA⟩ := vlp_schwartz_decay f
  set Y := eLpNorm f (ENNReal.ofReal p) volume with hY
  have hSqc : Continuous fun x ↦ Real.sqrt (∑ ℓ ∈ L, ‖vlpQ b e ℓ f x‖ ^ 2) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun ℓ _ => (vlp_Q_cont hb e ℓ f).norm.pow 2)
  set F : Plane → ℝ≥0∞ := fun x => (∑ ℓ ∈ L, ‖vlpQ b e ℓ f x‖ₑ ^ 2) ^ (p / 2) with hF
  have hint : ∫⁻ x, ‖Real.sqrt (∑ ℓ ∈ L, ‖vlpQ b e ℓ f x‖ ^ 2)‖ₑ ^ p ≤
      ENNReal.ofReal c * ENNReal.ofReal C2 ^ p * Y ^ p := by
    calc ∫⁻ x, ‖Real.sqrt (∑ ℓ ∈ L, ‖vlpQ b e ℓ f x‖ ^ 2)‖ₑ ^ p = ∫⁻ x, F x :=
          lintegral_congr fun x => vlp_sqrt_pow (fun ℓ => vlpQ b e ℓ f x) L p
      _ = ∫⁻ q : ℝ × ℝ, F (b01hP q) :=
          (b01hP_mp.lintegral_comp_emb b01hP.measurableEmbedding F).symm
      _ ≤ ∫⁻ u, ∫⁻ y, F (b01hP (u, y)) := lintegral_prod_le _
      _ = ∫⁻ u, ∫⁻ y, (∑ ℓ ∈ L, ‖multiplier1 (vlpM b e ℓ) (fun z => f (point u z)) y‖ₑ ^ 2)
            ^ (p / 2) := by simp only [hF, vlpQ, b01hP_0, b01hP_1]
      _ ≤ ∫⁻ u, ENNReal.ofReal c *
            (ENNReal.ofReal C2 * eLpNorm (fun z => f (point u z)) (ENNReal.ofReal p) volume) ^ p :=
          lintegral_mono fun u => hsq L _ (vlp_slice_cont f u) ⟨A, hA u⟩
      _ = ENNReal.ofReal c * ENNReal.ofReal C2 ^ p * ∫⁻ u, ∫⁻ y, ‖f (point u y)‖ₑ ^ p := by
          rw [← lintegral_const_mul' _ _ (by
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))]
          refine lintegral_congr fun u => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ← vlp_lint_pow (vlp_slice_cont f u).aestronglyMeasurable hp0]
          ring
      _ = ENNReal.ofReal c * ENNReal.ofReal C2 ^ p * Y ^ p := by rw [vlp_f_lint f hp0]
  rw [vlp_lint_pow hSqc.aestronglyMeasurable hp0] at hint
  have hfin : (ENNReal.ofReal (c ^ (1 / p) * C2) * Y) ^ p =
      ENNReal.ofReal c * ENNReal.ofReal C2 ^ p * Y ^ p := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul hc0.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [← hfin] at hint
  exact (ENNReal.rpow_le_rpow_iff hp0).1 hint

/-! #### The envelope form needed by `complete_discretization_given_orientation_bound` -/

/-- A vertical band piece is the slice multiplier `vlpQ`. -/
lemma vlp_band_eq {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) (e ℓ : ℤ)
    (h G : SchwartzMap Plane ℂ) (hG : k12mcBand b e ℓ h G) (x : Plane) :
    G x = vlpQ b e ℓ h x := by
  obtain ⟨Mb, hMb⟩ := (vlp_M_cont hb e ℓ).bounded_above_of_compact_support (vlp_M_hcs hb e ℓ)
  have h1 : G x = 𝓕⁻ (fourier2 G) x := by
    have hinv : (𝓕⁻ (𝓕 G : SchwartzMap Plane ℂ) : SchwartzMap Plane ℂ) = G :=
      FourierTransform.fourierInv_fourier_eq G
    have := congrArg (fun F : SchwartzMap Plane ℂ => F x) hinv
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at this
    rw [d07_fourier2_eq, SchwartzMap.fourier_coe]; exact this.symm
  rw [h1, b01h_inv_plane]
  have hG' : ∀ ξ, fourier2 G ξ = b (pow2 (-(e * ℓ)) * ξ 1) * fourier2 h ξ := hG
  simp_rw [hG']
  exact k02_k11e_vert h (vlpM b e ℓ) (vlp_M_cont hb e ℓ).measurable Mb hMb x

/-- **Vertical Littlewood–Paley for the exceptional envelope**: part (b) of
    `vector_countable_and_exceptional_envelope` plus `vertical_littlewood_paley`. -/
theorem k12mc_vertical_lp (p₀ : ℝ) (hp₀ : 1 < p₀) (b : ℝ → ℂ)
    (hb : smoothCompact b (Ioo (1/2 : ℝ) 5)) (e : ℤ) (he : 1 ≤ e) :
    ∃ C > 0, ∀ (n : ℕ) (ell : Fin n → ℤ), Function.Injective ell →
      ∀ (h : SchwartzMap Plane ℂ) (fi : Fin n → SchwartzMap Plane ℂ),
      (∀ i, k12mcBand b e (ell i) h (fi i)) →
      MemLp (exceptionalEnvelope fi) (ENNReal.ofReal p₀) volume ∧
      eLpNorm (exceptionalEnvelope fi) (ENNReal.ofReal p₀) volume ≤
        ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal p₀) volume := by
  have hb' : smoothCompact b {v | (1/2 : ℝ) ≤ |v|} := by
    refine ⟨hb.1, hb.2.1, hb.2.2.trans fun v hv => ?_⟩
    have := hv.1
    show (1/2 : ℝ) ≤ |v|
    rw [abs_of_pos (by linarith)]; exact this.le
  obtain ⟨Cq, hCq, hq⟩ := Vector.vector_countable_and_exceptional_envelope.2.1 p₀ hp₀
  obtain ⟨Cv, hCv, hv⟩ := vertical_littlewood_paley b (by norm_num) hb' e (by linarith) p₀ hp₀
  refine ⟨Cq * Cv, mul_pos hCq hCv, fun n ell hinj h fi hfi => ?_⟩
  obtain ⟨hmem, hle⟩ := hq n fi
  refine ⟨hmem, ?_⟩
  have hsq : (fun x ↦ Real.sqrt (∑ i, ‖fi i x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ ℓ ∈ Finset.univ.image ell, ‖vlpQ b e ℓ h x‖ ^ 2) := by
    funext x
    rw [Finset.sum_image fun i _ j _ hij => hinj hij]
    simp_rw [vlp_band_eq hb e _ h _ (hfi _)]
  rw [hsq] at hle
  calc eLpNorm (exceptionalEnvelope fi) (ENNReal.ofReal p₀) volume
      ≤ eLpNorm (exceptionalEnvelope fi) (ENNReal.ofReal p₀) volume +
          nonnegativeLpNorm volume p₀ (strongMaximal (exceptionalEnvelope fi)) := le_self_add
    _ ≤ _ := hle
    _ ≤ ENNReal.ofReal Cq * (ENNReal.ofReal Cv * eLpNorm h (ENNReal.ofReal p₀) volume) := by
        gcongr; exact hv _ h
    _ = _ := by rw [ENNReal.ofReal_mul hCq.le, mul_assoc]

/-- A class is active if some of its scale pieces `k12mP` (of the right parity) is nonzero. -/
def k12tActive (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (κ : k12mIdx) : Prop :=
  ∃ (k : ℕ) (N ζ : ℝ), decide (Even ((k : ℤ) + 13)) = κ.2.1 ∧
    k12mP β χ₀ κ.1 κ.2.2 ((k : ℤ) + 13) N ζ ≠ 0

/-- A reference scale of the parity of the class. -/
def k12tM0 (κ : k12mIdx) : ℤ := if κ.2.1 then 14 else 13

/-- The signed separation `c = d - δ_{a,m}` of the class (independent of `m` of the
    class parity). -/
def k12tSep (κ : k12mIdx) : ℝ := ((κ.2.2 : ℤ) : ℝ) - gridShift κ.1 (k12tM0 κ)

/-- The orientation (in `orientations`) of the class: `e₀ = 1` gives the `√` orientations, otherwise the
    `(·)²` ones; `pos` is the sign `σ = sgn c`. -/
def k12tOri (e₀ : ℕ) (pos : Bool) : Orientation :=
  if e₀ = 1 then (if pos then ⟨1, Real.sqrt, 1, 2, 4⟩ else ⟨-1, fun N ↦ -Real.sqrt N, 1, 2, 4⟩)
  else (if pos then ⟨1, fun N ↦ N ^ 2, 2, 1, 2⟩ else ⟨-1, fun N ↦ -N ^ 2, 2, 1, 2⟩)

/-- The bump behind the vertical band cutoff. -/
def k12tBump : ContDiffBump (11/4 : ℝ) := ⟨2, 11/5, by norm_num, by norm_num⟩

/-- The vertical band cutoff: `1` on `[3/4, 19/4]`, supported in `[11/20, 99/20]`. -/
def k12tBand (u : ℝ) : ℂ := ((k12tBump : ℝ → ℝ) u : ℂ)

/-- The admissible finite-model coefficients (orientation `o`, packet constant `A`, class
    `(σ, c', a')`) on the inputs `fi`, paired with `g' ∘ L`. -/
def k12tModels (A c' : ℝ) (o : Orientation) (a' : Fin 3) (β : ℝ → ℂ) (rb : Bool) {n : ℕ}
    (fi : Fin n → SchwartzMap Plane ℂ) (g' : Plane → ℂ) (ν : ℤ) : Set ℂ :=
  {z | ∃ (ell' : Fin n → ℤ) (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ)
      (band : Plane → Fin n) (N : Plane → ℝ),
    (∀ i, GenPacketFamily A o.σ c' a' (P i) (φ i) ∧ GenPacketFamily A o.σ c' a' (P i) (ψ i)) ∧
    (∀ i, MeasurableSet {x | band x = i}) ∧ Measurable N ∧
    (∀ x, pow2 (-(o.e₁ * ell' (band x))) * N x ∈ Icc 1 o.Nmax) ∧
    z = coeff (genMultibandModel ν (fun v ↦ β (v / 32)) o.γ o.e₀ o.e₁ ell' P φ ψ fi band N)
            (fun x ↦ g' (k12dRefl rb false x))}

/-! ## Elementary facts -/

lemma k12tOri_mem (e₀ : ℕ) (pos : Bool) : k12tOri e₀ pos ∈ orientations := by
  unfold k12tOri orientations
  split_ifs <;> simp

lemma k12t_band_smooth : smoothCompact k12tBand (Ioo (1/2 : ℝ) 5) := by
  have hc : k12tBand = (fun x : ℝ ↦ (x : ℂ)) ∘ (k12tBump : ℝ → ℝ) := rfl
  refine ⟨fun r ↦ Complex.ofRealCLM.contDiff.comp k12tBump.contDiff, ?_, ?_⟩
  · rw [hc]; exact k12tBump.hasCompactSupport.comp_left Complex.ofReal_zero
  · rw [hc]
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    rw [k12tBump.tsupport_eq, Real.closedBall_eq_Icc]
    show Icc (11/4 - 11/5 : ℝ) (11/4 + 11/5) ⊆ _
    exact Icc_subset_Ioo (by norm_num) (by norm_num)

lemma k12t_shift_parity (a : Fin 3) (m m' : ℤ) (h : decide (Even m) = decide (Even m')) :
    gridShift a m = gridShift a m' := by
  rw [decide_eq_decide] at h
  unfold gridShift
  rcases Int.even_or_odd m with hm | hm
  · rw [Even.neg_one_zpow hm.neg, Even.neg_one_zpow (h.1 hm).neg]
  · have hm' : Odd m' := Int.not_even_iff_odd.1 fun h' ↦ (Int.not_even_iff_odd.2 hm) (h.2 h')
    rw [Odd.neg_one_zpow hm.neg, Odd.neg_one_zpow hm'.neg]

lemma k12t_M0_parity (κ : k12mIdx) : decide (Even (k12tM0 κ)) = κ.2.1 := by
  unfold k12tM0
  cases κ.2.1
  · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not, Int.not_even_iff_odd]
    exact ⟨6, by norm_num⟩
  · simp only [ite_true, decide_eq_true_eq]
    exact ⟨7, by norm_num⟩

/-- The separation of an active class: `639 < |c| < 1793`, `3c ∈ ℤ`
    (`finite_rational_separation_classes`). -/
lemma k12t_sep_bounds {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {χ₀ : Fin 3 → Bool → ℝ → ℝ}
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) (hact : k12tActive β χ₀ κ) :
    639 < |k12tSep κ| ∧ |k12tSep κ| < 1793 ∧ ∃ z : ℤ, 3 * k12tSep κ = z := by
  obtain ⟨k, N, ζ, hk, hne⟩ := hact
  set m : ℤ := (k : ℤ) + 13 with hm
  have H := finite_rational_separation_classes β hβ χ₀ hχ m N ζ κ.1 (⌊pow2 m * N⌋ - κ.2.2) hne
  obtain ⟨-, ⟨h1, h2⟩, ⟨z, hz⟩, -, -⟩ := H
  have key : ((⌊pow2 m * N⌋ : ℤ) : ℝ) - ((⌊pow2 m * N⌋ - κ.2.2 : ℤ) : ℝ) - gridShift κ.1 m =
      k12tSep κ := by
    unfold k12tSep
    rw [k12t_shift_parity κ.1 m (k12tM0 κ) (by rw [k12t_M0_parity]; exact hk)]
    push_cast; ring
  rw [key] at h1 h2 hz
  exact ⟨h1, h2, z, hz⟩

/-- Inactive classes have vanishing symbol. -/
lemma k12t_inactive_sym (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (e₀ e₁ : ℕ) (κ : k12mIdx)
    (h : ¬ k12tActive β χ₀ κ) (t : ℝ) (ξ : Plane) : k12mSym β χ₀ e₀ e₁ κ t ξ = 0 := by
  unfold k12mSym
  have h0 : ∀ k : ℕ, (if decide (Even ((k : ℤ) + 13)) = κ.2.1 then
      k12mP β χ₀ κ.1 κ.2.2 ((k : ℤ) + 13) (k12mN e₁ t) (ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t)) *
        (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
          (k12dV e₀ t (ξ 0)))
      else 0) = 0 := by
    intro k
    split_ifs with hk
    · have hP : k12mP β χ₀ κ.1 κ.2.2 ((k : ℤ) + 13) (k12mN e₁ t)
          (ξ 1 / pow2 ((e₁ : ℤ) * bandIndex t)) = 0 := by
        by_contra hP; exact h ⟨k, _, _, hk, hP⟩
      rw [hP, zero_mul]
    · rfl
  simp only [h0, tsum_zero, mul_zero]

lemma k12t_inactive_cls (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (e₀ e₁ : ℕ) (κ : k12mIdx)
    (h : ¬ k12tActive β χ₀ κ) (t : ℝ) (f : Plane → ℂ) (x : Plane) :
    k12mCls β χ₀ e₀ e₁ κ t f x = 0 := by
  unfold k12mCls
  simp only [k12t_inactive_sym β χ₀ e₀ e₁ κ h, zero_mul, integral_zero]

/-- **Abstract transfer**: a limit of mode sums `∑_ν w_ν ∑_{s<K} d_{R,ν,s}`, where each
    `d_{R,ν,s}` is a limit of model coefficients bounded by `(1+|ν|) X`, is bounded by
    `K ∑ w_ν (1+|ν|) X`. -/
lemma k12t_glue {K : ℕ} (w : ℤ → ℝ) (hw0 : ∀ ν, 0 ≤ w ν)
    (hws : Summable fun ν : ℤ ↦ w ν * (1 + |(ν : ℝ)|))
    (Mset : (Plane → ℂ) → ℤ → Set ℂ) (g : Plane → ℂ) (X : ℝ)
    (hM : ∀ g' : Plane → ℂ, Measurable g' → (∀ x, ‖g' x‖ ≤ ‖g x‖) →
      ∀ ν, ∀ z ∈ Mset g' ν, ‖z‖ ≤ (1 + |(ν : ℝ)|) * X)
    (gR : ℕ → Plane → ℂ) (hgR : ∀ R, Measurable (gR R)) (hgRle : ∀ R x, ‖gR R x‖ ≤ ‖g x‖)
    (d : ℕ → ℤ → Fin K → ℂ) (hd : ∀ R ν s, d R ν s ∈ closure (Mset (gR R) ν))
    (z : ℂ) (hz : Tendsto (fun R ↦ ∑' ν, (w ν : ℂ) * ∑ s, d R ν s) atTop (𝓝 z)) :
    ‖z‖ ≤ ((K : ℝ) * ∑' ν, w ν * (1 + |(ν : ℝ)|)) * X := by
  have hdb : ∀ R ν s, ‖d R ν s‖ ≤ (1 + |(ν : ℝ)|) * X := by
    intro R ν s
    have hcl : closure (Mset (gR R) ν) ⊆ Metric.closedBall 0 ((1 + |(ν : ℝ)|) * X) :=
      closure_minimal (fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hM _ (hgR R) (hgRle R) ν z hz)
        Metric.isClosed_closedBall
    have := hcl (hd R ν s)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hterm : ∀ R ν, ‖(w ν : ℂ) * ∑ s, d R ν s‖ ≤ (K * X) * (w ν * (1 + |(ν : ℝ)|)) := by
    intro R ν
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 ν)]
    have h1 : ‖∑ s, d R ν s‖ ≤ K * ((1 + |(ν : ℝ)|) * X) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s, ‖d R ν s‖ ≤ ∑ _s : Fin K, (1 + |(ν : ℝ)|) * X :=
            Finset.sum_le_sum fun s _ ↦ hdb R ν s
        _ = K * ((1 + |(ν : ℝ)|) * X) := by simp
    calc w ν * ‖∑ s, d R ν s‖ ≤ w ν * (K * ((1 + |(ν : ℝ)|) * X)) :=
          mul_le_mul_of_nonneg_left h1 (hw0 ν)
      _ = _ := by ring
  have hR : ∀ R, ‖∑' ν, (w ν : ℂ) * ∑ s, d R ν s‖ ≤
      ((K : ℝ) * ∑' ν, w ν * (1 + |(ν : ℝ)|)) * X := by
    intro R
    have hs := (hws.mul_left (K * X)).hasSum
    refine (tsum_of_norm_bounded hs (hterm R)).trans (le_of_eq ?_)
    rw [tsum_mul_left]; ring
  exact le_of_tendsto hz.norm (Eventually.of_forall hR)

/-! ## Band pieces leave the class part unchanged -/

/-- The unit-band selector lies in `[1, 2^{e₁})`. -/
lemma k12t_N_bounds (e₁ : ℕ) (he₁ : e₁ ≠ 0) (t : ℝ) (ht : 0 < t) :
    1 ≤ k12mN e₁ t ∧ k12mN e₁ t < 2 ^ e₁ := by
  unfold k12mN bandIndex pow2
  set ℓ := Int.log 2 t with hℓ
  have h1 : (2 : ℝ) ^ ℓ ≤ t := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) ht; exact_mod_cast this
  have h2 : t < (2 : ℝ) ^ (ℓ + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) t; exact_mod_cast this
  have hp : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) _
  rw [zpow_add_one₀ (by norm_num)] at h2
  have hq : 1 ≤ t / 2 ^ ℓ := by rw [le_div_iff₀ hp]; linarith
  have hq2 : t / 2 ^ ℓ < 2 := by rw [div_lt_iff₀ hp]; linarith
  have heq : t ^ e₁ / (2 : ℝ) ^ ((e₁ : ℤ) * ℓ) = (t / 2 ^ ℓ) ^ e₁ := by
    rw [div_pow, mul_comm, zpow_mul, zpow_natCast]
  rw [heq]
  exact ⟨one_le_pow₀ hq, pow_lt_pow_left₀ hq2 (by linarith) he₁⟩

/-! ## Measurability and the limit over boxes -/

lemma k12t_sel_meas {F : ℝ → Plane → ℂ} (hF : ∀ t, Measurable (F t)) (τ : Plane → ℚ)
    (hτ : Measurable τ) : Measurable fun x ↦ F (τ x : ℝ) x := by
  have h2 : Measurable fun p : Plane × ℚ ↦ F (p.2 : ℝ) p.1 :=
    measurable_from_prod_countable_left fun q ↦ hF q
  exact h2.comp (measurable_id.prodMk hτ)

lemma k12t_dom_integrable (g : Plane → ℂ) (hg : Measurable g) (S : Set Plane)
    (hS : volume S < ∞) (hgS : dominated g S) : Integrable g := by
  set S' := toMeasurable volume S
  refine Integrable.mono' (g := S'.indicator (fun _ ↦ (1 : ℝ))) ?_ hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  · refine (integrable_indicator_iff (measurableSet_toMeasurable _ _)).2 (integrableOn_const ?_)
    rw [measure_toMeasurable]; exact hS.ne
  · have := hgS x
    split_ifs at this with hx
    · rw [indicator_of_mem (subset_toMeasurable _ _ hx)]; exact this
    · have h0 : ‖g x‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [h0]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- **Dominated convergence over boxes.** -/
lemma k12t_box_limit (F : Plane → ℂ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (g : Plane → ℂ) (hg : Measurable g) (S : Set Plane) (hS : volume S < ∞)
    (hgS : dominated g S) :
    Tendsto (fun R : ℕ ↦ coeff F ((Metric.ball (0 : Plane) R).indicator g)) atTop
      (𝓝 (coeff F g)) := by
  have hgi := k12t_dom_integrable g hg S hS hgS
  unfold coeff
  refine tendsto_integral_of_dominated_convergence (fun x ↦ B * ‖g x‖) (fun R ↦ ?_)
    (hgi.norm.const_mul B) (fun R ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · exact (hF.mul (Complex.continuous_conj.measurable.comp
      (hg.indicator Metric.isOpen_ball.measurableSet))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hB x) (norm_indicator_le_norm_self _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hB x))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with R hR
    rw [indicator_of_mem]
    rw [mem_ball_zero_iff]
    calc ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _
      _ < R := by exact_mod_cast hR

/-! ## Inside one box: uniform model approximation and the mode sum -/

/-- Admissible model functions (orientation `o`, packet constant `A`, class `(σ,c',a')`)
    on the inputs `fi`, mode `ν`. -/
def k12tAdm (A c' : ℝ) (o : Orientation) (a' : Fin 3) (β : ℝ → ℂ) {n : ℕ}
    (fi : Fin n → SchwartzMap Plane ℂ) (ν : ℤ) (F : Plane → ℂ) : Prop :=
  ∃ (ell' : Fin n → ℤ) (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ)
      (band : Plane → Fin n) (N : Plane → ℝ),
    (∀ i, GenPacketFamily A o.σ c' a' (P i) (φ i) ∧ GenPacketFamily A o.σ c' a' (P i) (ψ i)) ∧
    (∀ i, MeasurableSet {x | band x = i}) ∧ Measurable N ∧
    (∀ x, pow2 (-(o.e₁ * ell' (band x))) * N x ∈ Icc 1 o.Nmax) ∧
    F = genMultibandModel ν (fun v ↦ β (v / 32)) o.γ o.e₀ o.e₁ ell' P φ ψ fi band N

lemma k12t_adm_sub (A c' : ℝ) (o : Orientation) (a' : Fin 3) (β : ℝ → ℂ) (rb : Bool) {n : ℕ}
    (fi : Fin n → SchwartzMap Plane ℂ) (g' : Plane → ℂ) (ν : ℤ) :
    {z | ∃ F, k12tAdm A c' o a' β fi ν F ∧ z = coeff F (fun x ↦ g' (k12dRefl rb false x))} ⊆
      k12tModels A c' o a' β rb fi g' ν := by
  rintro z ⟨F, ⟨ell', P, φ, ψ, band, N, h1, h2, h3, h4, rfl⟩, rfl⟩
  exact ⟨ell', P, φ, ψ, band, N, h1, h2, h3, h4, rfl⟩

lemma k12t_ball_mem {L : Plane ≃ₗᵢ[ℝ] Plane} {R : ℝ} {x : Plane} :
    L x ∈ Metric.ball (0 : Plane) R ↔ x ∈ Metric.ball (0 : Plane) R := by
  simp only [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]

lemma k12t_ball_est (L : Plane ≃ₗᵢ[ℝ] Plane) (F g' : Plane → ℂ) (R C : ℝ)
    (hFb : ∀ x ∈ Metric.ball (0 : Plane) R, ‖F x‖ ≤ C)
    (hgd : ∀ x, ‖g' x‖ ≤ if x ∈ Metric.ball (0 : Plane) R then 1 else 0) (x : Plane) :
    ‖F x * conj (g' (L x))‖ ≤ (Metric.ball (0 : Plane) R).indicator (fun _ ↦ C) x := by
  rw [norm_mul, Complex.norm_conj]
  have hg := hgd (L x)
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · rw [ite_eq_left (k12t_ball_mem.2 hx)] at hg
    rw [indicator_of_mem hx]
    have := hFb x hx
    calc ‖F x‖ * ‖g' (L x)‖ ≤ C * 1 :=
          mul_le_mul this hg (norm_nonneg _) ((norm_nonneg _).trans this)
      _ = C := mul_one C
  · rw [ite_eq_right (fun h ↦ hx (k12t_ball_mem.1 h))] at hg
    rw [indicator_of_notMem hx, le_antisymm hg (norm_nonneg _), mul_zero]

lemma k12t_ball_ind_int (R C : ℝ) :
    Integrable ((Metric.ball (0 : Plane) R).indicator (fun _ ↦ C)) :=
  (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    (integrableOn_const measure_ball_lt_top.ne)

lemma k12t_ball_int (L : Plane ≃ₗᵢ[ℝ] Plane) (F g' : Plane → ℂ) (R C : ℝ)
    (hF : AEStronglyMeasurable F volume) (hFb : ∀ x ∈ Metric.ball (0 : Plane) R, ‖F x‖ ≤ C)
    (hg' : Measurable g')
    (hgd : ∀ x, ‖g' x‖ ≤ if x ∈ Metric.ball (0 : Plane) R then 1 else 0) :
    Integrable (fun x ↦ F x * conj (g' (L x))) :=
  Integrable.mono' (k12t_ball_ind_int R C)
    (hF.mul (Complex.continuous_conj.measurable.comp
      (hg'.comp L.continuous.measurable)).aestronglyMeasurable)
    (ae_of_all _ (k12t_ball_est L F g' R C hFb hgd))

/-- **Abstract box representation**: uniform approximation of the mode functions `M_{ν,s}` by
    admissible model functions on the ball, and the pointwise mode sum on the ball, give
    the coefficient representation for a `g'` supported in the ball. -/
lemma k12t_box_rep {K : ℕ} (L : Plane ≃ₗᵢ[ℝ] Plane) (w : ℤ → ℝ) (hw0 : ∀ ν, 0 ≤ w ν)
    (hws : Summable w) (Adm : ℤ → (Plane → ℂ) → Prop) (Φ g' : Plane → ℂ) (R C : ℝ)
    (hg' : Measurable g') (hgd : ∀ x, ‖g' x‖ ≤ if x ∈ Metric.ball (0 : Plane) R then 1 else 0)
    (M : ℤ → Fin K → Plane → ℂ) (hM : ∀ ν s, AEStronglyMeasurable (M ν s) volume)
    (hMb : ∀ ν s, ∀ x ∈ Metric.ball (0 : Plane) R, ‖M ν s x‖ ≤ C)
    (hsum : ∀ x ∈ Metric.ball (0 : Plane) R,
      HasSum (fun ν ↦ (w ν : ℂ) * ∑ s, M ν s x) (Φ (L x)))
    (happ : ∀ ν s, ∀ ε > 0, ∃ F : Plane → ℂ, Adm ν F ∧ AEStronglyMeasurable F volume ∧
      ∀ x ∈ Metric.ball (0 : Plane) R, ‖F x - M ν s x‖ ≤ ε) :
    ∃ d : ℤ → Fin K → ℂ,
      (∀ ν s, d ν s ∈ closure {z | ∃ F, Adm ν F ∧ z = coeff F (fun x ↦ g' (L x))}) ∧
      HasSum (fun ν ↦ (w ν : ℂ) * ∑ s, d ν s) (coeff Φ g') := by
  have hGm : Measurable fun x ↦ conj (g' (L x)) :=
    Complex.continuous_conj.measurable.comp (hg'.comp L.continuous.measurable)
  set V := volumeR (Metric.ball (0 : Plane) R) with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨fun ν s ↦ ∫ x, M ν s x * conj (g' (L x)), fun ν s ↦ ?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set δ := ε / (2 * (V + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨F, hFa, hFm, hFb⟩ := happ ν s δ hδ0
    refine ⟨coeff F (fun x ↦ g' (L x)), ⟨F, hFa, rfl⟩, ?_⟩
    have hint1 := k12t_ball_int L (M ν s) g' R C (hM ν s) (hMb ν s) hg' hgd
    have hFb' : ∀ x ∈ Metric.ball (0 : Plane) R, ‖F x‖ ≤ C + δ := fun x hx ↦ by
      calc ‖F x‖ = ‖(F x - M ν s x) + M ν s x‖ := by rw [sub_add_cancel]
        _ ≤ ‖F x - M ν s x‖ + ‖M ν s x‖ := norm_add_le _ _
        _ ≤ C + δ := by linarith [hFb x hx, hMb ν s x hx]
    have hint2 := k12t_ball_int L F g' R _ hFm hFb' hg' hgd
    rw [dist_eq_norm]
    show ‖(∫ x, M ν s x * conj (g' (L x))) - ∫ x, F x * conj (g' (L x))‖ < ε
    rw [← integral_sub hint1 hint2]
    have hest : ∀ x, ‖M ν s x * conj (g' (L x)) - F x * conj (g' (L x))‖ ≤
        (Metric.ball (0 : Plane) R).indicator (fun _ ↦ δ) x := by
      intro x
      have := k12t_ball_est L (fun x ↦ M ν s x - F x) g' R δ
        (fun x hx ↦ by rw [norm_sub_rev]; exact hFb x hx) hgd x
      rwa [sub_mul] at this
    calc ‖∫ x, (M ν s x * conj (g' (L x)) - F x * conj (g' (L x)))‖
        ≤ ∫ x, (Metric.ball (0 : Plane) R).indicator (fun _ ↦ δ) x :=
          norm_integral_le_of_norm_le (k12t_ball_ind_int R _) (ae_of_all _ hest)
      _ = V * δ := by
          rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul]; rfl
      _ < ε := by
          rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  · have hwsum : ∀ ν, (w ν : ℂ) * ∑ s, ∫ x, M ν s x * conj (g' (L x)) =
        ∫ x, ((w ν : ℂ) * ∑ s, M ν s x) * conj (g' (L x)) := by
      intro ν
      rw [show (fun x ↦ ((w ν : ℂ) * ∑ s, M ν s x) * conj (g' (L x))) =
          fun x ↦ (w ν : ℂ) * ∑ s, M ν s x * conj (g' (L x)) from
          funext fun x ↦ by rw [mul_assoc, Finset.sum_mul], integral_const_mul,
        integral_finsetSum _ fun s _ ↦ k12t_ball_int L (M ν s) g' R C (hM ν s) (hMb ν s) hg' hgd]
    have hcv : coeff Φ g' = ∫ x, Φ (L x) * conj (g' (L x)) := by
      unfold coeff
      exact (L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
        (fun y ↦ Φ y * conj (g' y))).symm
    rw [show (fun ν ↦ (w ν : ℂ) * ∑ s, ∫ x, M ν s x * conj (g' (L x))) =
      fun ν ↦ ∫ x, ((w ν : ℂ) * ∑ s, M ν s x) * conj (g' (L x)) from funext hwsum, hcv]
    have hSb : ∀ ν, ∀ x ∈ Metric.ball (0 : Plane) R, ‖∑ s, M ν s x‖ ≤ K * C := by
      intro ν x hx
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s, ‖M ν s x‖ ≤ ∑ _s : Fin K, C := Finset.sum_le_sum fun s _ ↦ hMb ν s x hx
        _ = K * C := by simp
    refine hasSum_integral_of_dominated_convergence
      (fun ν x ↦ w ν * (Metric.ball (0 : Plane) R).indicator (fun _ ↦ (K : ℝ) * C) x)
      (fun ν ↦ ?_) (fun ν ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ hws.mul_right _) ?_
      (ae_of_all _ fun x ↦ ?_)
    · exact (aestronglyMeasurable_const.mul
        (Finset.aestronglyMeasurable_fun_sum _ fun s _ ↦ hM ν s)).mul hGm.aestronglyMeasurable
    · calc ‖((w ν : ℂ) * ∑ s, M ν s x) * conj (g' (L x))‖
          = w ν * ‖(∑ s, M ν s x) * conj (g' (L x))‖ := by
            rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 ν)]
        _ ≤ w ν * (Metric.ball (0 : Plane) R).indicator (fun _ ↦ (K : ℝ) * C) x :=
            mul_le_mul_of_nonneg_left
              (k12t_ball_est L (fun x ↦ ∑ s, M ν s x) g' R _ (hSb ν) hgd x) (hw0 ν)
    · rw [show (fun x ↦ ∑' ν, w ν * (Metric.ball (0 : Plane) R).indicator
          (fun _ ↦ (K : ℝ) * C) x) = fun x ↦ (∑' ν, w ν) *
          (Metric.ball (0 : Plane) R).indicator (fun _ ↦ (K : ℝ) * C) x from
          funext fun x ↦ tsum_mul_right]
      exact (k12t_ball_ind_int R _).const_mul _
    · by_cases hx : x ∈ Metric.ball (0 : Plane) R
      · exact (hsum x hx).mul_right _
      · have hg0 : g' (L x) = 0 := by
          have := hgd (L x)
          rw [ite_eq_right (fun h ↦ hx (k12t_ball_mem.1 h))] at this
          exact norm_le_zero_iff.1 this
        simp only [hg0, map_zero, mul_zero]
        exact hasSum_zero

/-- The mode weights `w_ν = (1+|ν|)^{-3}`. -/
def k12rW (ν : ℤ) : ℝ := ((1 + |(ν : ℝ)|) ^ 3)⁻¹

lemma k12r_W_nonneg (ν : ℤ) : 0 ≤ k12rW ν := by unfold k12rW; positivity

lemma k12r_W_summable : Summable (fun ν : ℤ ↦ k12rW ν * (1 + |(ν : ℝ)|)) := by
  have h : ∀ ν : ℤ, k12rW ν * (1 + |(ν : ℝ)|) = 1 / ((|(ν : ℝ)| + 1) ^ 2) := by
    intro ν; unfold k12rW
    have : (0 : ℝ) < 1 + |(ν : ℝ)| := by positivity
    field_simp; ring
  simp_rw [h]
  have hn : Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2)) := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hn.congr fun n ↦ ?_
    simp
  · refine hn.congr fun n ↦ ?_
    simp

/-! ## The explicit data -/

/-- The sign `σ = sgn c` of the class separation. -/
def k12rSig (κ : k12mIdx) : ℝ := if 0 < k12tSep κ then 1 else -1

lemma k12r_ori_sig (e₀ : ℕ) (κ : k12mIdx) :
    (k12tOri e₀ (decide (0 < k12tSep κ))).σ = k12rSig κ := by
  unfold k12tOri k12rSig
  by_cases h : 0 < k12tSep κ <;> by_cases h0 : e₀ = 1 <;> simp [h, h0]

lemma k12r_ori_e (e₀ e₁ : ℕ) (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (pos : Bool) :
    (k12tOri e₀ pos).e₁ = (e₁ : ℤ) ∧ (2 : ℝ) ^ e₁ ≤ (k12tOri e₀ pos).Nmax := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases pos <;> norm_num [k12tOri]

lemma k12r_ori_cont (e₀ : ℕ) (pos : Bool) : Continuous (k12tOri e₀ pos).γ := by
  unfold k12tOri
  split_ifs
  · exact Real.continuous_sqrt
  · exact Real.continuous_sqrt.neg
  · exact continuous_pow 2
  · exact (continuous_pow 2).neg

/-- Admissible coarse cells for the tile of scale `m` and upper cell `b` (signed separation
    `sc`): level `14 - m`, containing `7ω` and the threefold dilate of the lower interval. -/
def k12rCoarseOK (sc : ℝ) (m b : ℤ) (C : Cell) : Prop :=
  C.k = 14 - m ∧ (Cell.mk (-m) b 0).dilate 7 ⊆ C.set ∧
    {ξ | ξ + sc / pow2 m ∈ (Cell.mk (-m) b 0).dilate 3} ⊆ C.set

/-- The chosen coarse cell (it exists by the three-grid lemma: the span is `< 1800·2^{-m}`,
    a third of the coarse length `2^{14-m}` is `> 5000·2^{-m}`). -/
def k12rCoarse (sc : ℝ) (m b : ℤ) : Cell :=
  if h : ∃ C, k12rCoarseOK sc m b C then h.choose else ⟨14 - m, 0, 0⟩

/-- The tile of scale `m`, upper cell `b`, spatial cell `j`. -/
def k12rTile (sc : ℝ) (m b j : ℤ) : Tile :=
  ⟨⟨m, j, 0⟩, ⟨-m, b, 0⟩, k12rCoarse sc m b, 0⟩

/-- Subfamily `s` of the tiles of the class `κ`: scales `m ≥ 13` of the class parity,
    `ω ⊆ [1,4]`, coarse grid `s`. -/
def k12rQ (κ : k12mIdx) (s : Fin 3) : Set Tile :=
  {p | ∃ m b j : ℤ, 13 ≤ m ∧ decide (Even m) = κ.2.1 ∧ pow2 m ≤ b ∧ (b : ℝ) + 1 ≤ 4 * pow2 m ∧
    p = k12rTile (k12tSep κ) m b j ∧ p.coarse.grid = s}

/-- A Schwartz function with the given values (the packets of
    `constructed_frequency_local_packet_frame` are Schwartz). -/
def k12rSch (F : ℝ → ℂ) : SchwartzMap ℝ ℂ :=
  if h : ∃ φ : SchwartzMap ℝ ℂ, ⇑φ = F then h.choose else 0

/-- The analysis packet (`halfFrameAnalysis`) of a tile, centred at the lower center. -/
def k12rPhi (b₀ : ℝ → ℂ) (κ : k12mIdx) (p : Tile) : SchwartzMap ℝ ℂ :=
  k12rSch (halfFrameAnalysis (pow2 p.I.k) (lowerCenterS (k12rSig κ) |k12tSep κ| p) b₀ p.I.index)

/-- Normalization of the synthesis packets: the sign `σ` (Type R reflection), the constant
    `-π/(2πi)^2 = 1/(4π)` of the class symbol, and the inverse weight `(1+|ν|)^3`. -/
def k12rConst (κ : k12mIdx) (ν : ℤ) : ℂ :=
  (k12rSig κ : ℂ) * (((1 + |(ν : ℝ)|) ^ 3 / (4 * Real.pi) : ℝ) : ℂ)

/-- The synthesis packet (`halfFrameSynthesis`) of a tile for the mode `ν` of the class. -/
def k12rPsi (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ) (κ : k12mIdx) (ν : ℤ)
    (p : Tile) : SchwartzMap ℝ ℂ :=
  k12rConst κ ν • k12rSch (halfFrameSynthesis (pow2 p.I.k)
    (lowerCenterS (k12rSig κ) |k12tSep κ| p) b₀
    (selectorMode β (χ₀ κ.1 (decide (Even p.I.k))) ρ (k12tSep κ) ν) p.I.index)

/-- The single-tile model function. -/
def k12rTerm (β : ℝ → ℂ) (e₀ : ℕ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ) (κ : k12mIdx)
    {n : ℕ} (ell : Fin n → ℤ) (fi : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n)
    (N : Plane → ℝ) (ν : ℤ) (p : Tile) (x : Plane) : ℂ :=
  genMultibandModel ν (fun v ↦ β (v / 32)) (k12tOri e₀ (decide (0 < k12tSep κ))).γ
    (k12tOri e₀ (decide (0 < k12tSep κ))).e₀ (k12tOri e₀ (decide (0 < k12tSep κ))).e₁ ell
    (fun _ ↦ {p}) (fun _ ↦ k12rPhi b₀ κ) (fun _ ↦ k12rPsi β χ₀ ρ b₀ κ ν) fi band N x

/-- The mode function `M_{ν,s}`: the infinite subfamily-`s` tile sum. -/
def k12rMode (β : ℝ → ℂ) (e₀ : ℕ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ) (κ : k12mIdx)
    {n : ℕ} (ell : Fin n → ℤ) (fi : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n)
    (N : Plane → ℝ) (ν : ℤ) (s : Fin 3) (x : Plane) : ℂ :=
  ∑' p : k12rQ κ s, k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x

/-- A finite tile model is the sum of its single-tile models. -/
lemma k12r_model_sum {n : ℕ} (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (ell : Fin n → ℤ)
    (P : Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (f : Fin n → SchwartzMap Plane ℂ)
    (band : Plane → Fin n) (N : Plane → ℝ) (x : Plane) :
    genMultibandModel ν Φ γ e₀ e₁ ell (fun _ ↦ P) φ ψ f band N x =
      ∑ p ∈ P, genMultibandModel ν Φ γ e₀ e₁ ell (fun _ ↦ {p}) φ ψ f band N x := by
  simp only [genMultibandModel, genFiniteModelMode, Finset.sum_singleton]

/-- The auxiliary cutoffs `ρ`, `b₀` of `selector_cell_fourier_modes` and
    `constructed_frequency_local_packet_frame` exist. -/
lemma k12r_aux_exists : ∃ ρ b₀ : ℝ → ℂ,
    smoothCompact ρ (Ioo (-1) 1) ∧ (∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) ∧
    smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)) ∧ (∀ u, (b₀ u).im = 0) ∧
    (∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) := by
  let B1 : ContDiffBump (0 : ℝ) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
  let B2 : ContDiffBump (0 : ℝ) := ⟨5/12, 11/24, by norm_num, by norm_num⟩
  have hs : ∀ (B : ContDiffBump (0 : ℝ)) (S : Set ℝ), Icc (-B.rOut) B.rOut ⊆ S →
      smoothCompact (fun u ↦ ((B : ℝ → ℝ) u : ℂ)) S := by
    intro B S hS
    have hc : (fun u ↦ ((B : ℝ → ℝ) u : ℂ)) = (fun x : ℝ ↦ (x : ℂ)) ∘ (B : ℝ → ℝ) := rfl
    refine ⟨fun r ↦ Complex.ofRealCLM.contDiff.comp B.contDiff, ?_, ?_⟩
    · rw [hc]; exact B.hasCompactSupport.comp_left Complex.ofReal_zero
    · rw [hc]
      refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
      rw [B.tsupport_eq, Real.closedBall_eq_Icc]
      simpa using hS
  have h1 : ∀ (B : ContDiffBump (0 : ℝ)) (u : ℝ), u ∈ Icc (-B.rIn) B.rIn →
      ((B : ℝ → ℝ) u : ℂ) = 1 := by
    intro B u hu
    rw [B.one_of_mem_closedBall]
    · simp
    · rw [Real.closedBall_eq_Icc]; simpa using hu
  refine ⟨fun u ↦ ((B1 : ℝ → ℝ) u : ℂ), fun u ↦ ((B2 : ℝ → ℝ) u : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · exact hs B1 _ (Icc_subset_Ioo (by norm_num) (by norm_num))
  · intro u hu
    exact h1 B1 u ⟨by have := hu.1; simp only [B1]; linarith, by have := hu.2; simp only [B1]; linarith⟩
  · exact hs B2 _ (Icc_subset_Ioo (by norm_num) (by norm_num))
  · intro u; simp
  · intro u hu
    exact h1 B2 u ⟨by have := hu.1; simp only [B2]; linarith, by have := hu.2; simp only [B2]; linarith⟩

/-! ## The analytic sub-lemmas -/

lemma k12rf_pow2_neg (m : ℤ) : pow2 (-m) = (pow2 m)⁻¹ := by unfold pow2; rw [zpow_neg]

/-- Three-grid existence of an admissible coarse cell. -/
lemma k12rf_coarse_exists (sc : ℝ) (hsc : |sc| < 1793) (m b : ℤ) :
    ∃ C, k12rCoarseOK sc m b C := by
  set t := pow2 (-m) with ht
  have htpos : 0 < t := pow2_pos _
  have hmt : sc / pow2 m = sc * t := by rw [ht, k12rf_pow2_neg, div_eq_mul_inv]
  have hcen : (Cell.mk (-m) b 0).center = t * (b + 1/2) := by
    simp only [Cell.center, Cell.length, Cell.left_eq]; simp; ring
  have hlen : (Cell.mk (-m) b 0).length = t := rfl
  have h14 : pow2 (14 - m) = 16384 * t := by
    rw [ht]; unfold pow2; rw [show (14:ℤ) - m = 14 + -m by ring, zpow_add₀ (by norm_num)]
    norm_num
  have habs := abs_nonneg sc
  have hu : t * sc ≤ t * |sc| := mul_le_mul_of_nonneg_left (le_abs_self sc) htpos.le
  have hl : t * (-|sc|) ≤ t * sc := mul_le_mul_of_nonneg_left (neg_abs_le sc) htpos.le
  have hta : 0 ≤ t * |sc| := mul_nonneg htpos.le habs
  set a0 := t * (b + 1/2) - t * (|sc| + 4) with ha0
  obtain ⟨J, hJk, hJ⟩ := exists_cell_of_le_third a0 (a0 + t * (2 * |sc| + 8)) (14 - m) (by
    rw [h14]; nlinarith)
  refine ⟨J, hJk, ?_, ?_⟩
  · intro x hx
    simp only [Cell.dilate, hcen, hlen, mem_Ico] at hx
    obtain ⟨h1, h2⟩ := hx
    apply hJ; constructor <;> nlinarith
  · intro x hx
    have hx' : x + sc / pow2 m ∈ (Cell.mk (-m) b 0).dilate 3 := hx
    simp only [Cell.dilate, hcen, hlen, mem_Ico, hmt] at hx'
    obtain ⟨h1, h2⟩ := hx'
    apply hJ; constructor <;> nlinarith

lemma k12rf_coarse_spec (sc : ℝ) (hsc : |sc| < 1793) (m b : ℤ) :
    k12rCoarseOK sc m b (k12rCoarse sc m b) := by
  have h := k12rf_coarse_exists sc hsc m b
  unfold k12rCoarse; simp only [h, ↓reduceDIte]; exact h.choose_spec

lemma k12rf_sig_mul (κ : k12mIdx) : k12rSig κ * |k12tSep κ| = k12tSep κ := by
  unfold k12rSig; split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.1 h)]; ring

lemma k12rf_sep_eq (κ : k12mIdx) (m : ℤ) (hpar : decide (Even m) = κ.2.1) :
    k12tSep κ = ((κ.2.2 : ℤ) : ℝ) - (gridSign (-m) : ℝ) * ((κ.1 : ℕ) : ℝ) / 3 := by
  unfold k12tSep
  rw [← k12t_shift_parity κ.1 m (k12tM0 κ) (by rw [k12t_M0_parity]; exact hpar)]
  unfold gridShift; rw [neg_one_zpow_eq_gridSign]

/-- The lower interval of a class tile is the grid-`κ.1` cell `b - d` (parity). -/
lemma k12rf_lowerS (κ : k12mIdx) (m b j : ℤ) (hpar : decide (Even m) = κ.2.1) :
    (k12rTile (k12tSep κ) m b j).lowerS (k12rSig κ) |k12tSep κ| =
      (Cell.mk (-m) (b - (κ.2.2 : ℤ)) κ.1).set := by
  have hh := pow2_pos m
  ext ξ
  show ξ + k12rSig κ * |k12tSep κ| / pow2 m ∈ (Cell.mk (-m) b 0).set ↔
    ξ ∈ (Cell.mk (-m) (b - (κ.2.2 : ℤ)) κ.1).set
  rw [k12rf_sig_mul, Cell.mem_set_iff, Cell.mem_set_iff, k12rf_pow2_neg, div_inv_eq_mul,
    div_inv_eq_mul, add_mul, div_mul_cancel₀ _ hh.ne', k12rf_sep_eq κ m hpar]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma k12rf_center (κ : k12mIdx) (m b j : ℤ) (hpar : decide (Even m) = κ.2.1) :
    lowerCenterS (k12rSig κ) |k12tSep κ| (k12rTile (k12tSep κ) m b j) =
      (Cell.mk (-m) (b - (κ.2.2 : ℤ)) κ.1).center := by
  have hh := pow2_pos m
  show (Cell.mk (-m) b 0).center - k12rSig κ * |k12tSep κ| / pow2 m = _
  rw [k12rf_sig_mul, k12rf_sep_eq κ m hpar]
  simp only [Cell.center, Cell.length, Cell.left_eq, k12rf_pow2_neg, Fin.val_zero,
    Nat.cast_zero, mul_zero, zero_div, add_zero]
  push_cast
  field_simp
  ring

lemma k12rf_omega_sub (m b : ℤ) (hb1 : pow2 m ≤ b) (hb2 : (b : ℝ) + 1 ≤ 4 * pow2 m) :
    (Cell.mk (-m) b 0).set ⊆ Icc 1 4 := by
  intro x hx
  have hh := pow2_pos m
  rw [Cell.mem_set_iff, k12rf_pow2_neg, div_inv_eq_mul] at hx
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero] at hx
  obtain ⟨h1, h2⟩ := hx
  constructor
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith

lemma k12rf_universe (κ : k12mIdx) (hc1 : 639 < |k12tSep κ|) (hc2 : |k12tSep κ| < 1793)
    (z : ℤ) (hz : 3 * k12tSep κ = z) (s : Fin 3) (P : Finset Tile)
    (hP : (↑P : Set Tile) ⊆ k12rQ κ s) :
    GenUniverse (k12rSig κ) |k12tSep κ| κ.1 P := by
  refine ⟨?_, by linarith, by linarith, ⟨|z|, ?_⟩, fun p hp ↦ ?_, ⟨0, s, fun p hp ↦ ?_⟩,
    fun p hp ↦ ?_⟩
  · unfold k12rSig; split_ifs <;> simp
  · rw [Int.cast_abs, ← hz, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  · obtain ⟨m, b, j, hm, -, hb1, hb2, rfl, -⟩ := hP (Finset.mem_coe.2 hp)
    obtain ⟨hk, h7, h3⟩ := k12rf_coarse_spec (k12tSep κ) hc2 m b
    refine ⟨hm, rfl, rfl, k12rf_omega_sub m b hb1 hb2, hk, h7, ?_⟩
    intro ξ hξ
    apply h3
    show ξ + k12tSep κ / pow2 m ∈ (Cell.mk (-m) b 0).dilate 3
    rw [← k12rf_sig_mul κ]; exact hξ
  · obtain ⟨m, b, j, -, -, -, -, rfl, hs⟩ := hP (Finset.mem_coe.2 hp)
    exact ⟨rfl, hs, rfl⟩
  · obtain ⟨m, b, j, -, hpar, -, -, rfl, -⟩ := hP (Finset.mem_coe.2 hp)
    exact ⟨b - (κ.2.2 : ℤ), k12rf_lowerS κ m b j hpar⟩

lemma k12rf_adapted_mono {A A' : ℝ} {I : Cell} {ξ : ℝ} {φ : ℝ → ℂ} (hA : A ≤ A')
    (h : Adapted1 A I ξ φ) : Adapted1 A' I ξ φ := by
  intro r hr x
  refine (h r hr x).trans ?_
  have hI : 0 < I.length := pow2_pos _
  have h1 : 0 ≤ I.length ^ (-(1/2 : ℝ) - r) := Real.rpow_nonneg hI.le _
  have h2 : 0 ≤ (1 + |x - I.center| / I.length) ^ (-(40 : ℤ)) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA h1) h2

lemma k12rf_adapted_smul {A : ℝ} {I : Cell} {ξ : ℝ} {φ : ℝ → ℂ} (c : ℂ)
    (h : Adapted1 A I ξ φ) : Adapted1 (‖c‖ * A) I ξ (fun x ↦ c * φ x) := by
  intro r hr x
  have he : modulation (-ξ) (fun x ↦ c * φ x) = fun x ↦ c * modulation (-ξ) φ x := by
    funext y; simp only [modulation]; ring
  rw [he, iteratedDeriv_const_mul_field, norm_mul]
  calc ‖c‖ * ‖iteratedDeriv r (modulation (-ξ) φ) x‖
      ≤ ‖c‖ * (A * I.length ^ (-(1/2 : ℝ) - r) * (1 + |x - I.center| / I.length) ^ (-(40 : ℤ))) :=
        mul_le_mul_of_nonneg_left (h r hr x) (norm_nonneg c)
    _ = _ := by ring

lemma k12rf_tsupp_smul (c : ℂ) (f : ℝ → ℂ) :
    tsupport (fourier1 (fun x ↦ c * f x)) ⊆ tsupport (fourier1 f) := by
  have he : fourier1 (fun x ↦ c * f x) = fun ξ ↦ c * fourier1 f ξ := by
    funext ξ; simp only [fourier1, ← integral_const_mul, mul_assoc]
  rw [he]
  exact tsupport_mul_subset_right

lemma k12rf_sch_eq {F : ℝ → ℂ} (h : ∃ φ : SchwartzMap ℝ ℂ, ⇑φ = F) : ⇑(k12rSch F) = F := by
  unfold k12rSch; simp only [h, ↓reduceDIte]; exact h.choose_spec

lemma k12rf_const_bound (κ : k12mIdx) (ν : ℤ) (C : ℝ) (hC : 0 ≤ C) :
    ‖k12rConst κ ν‖ * (C * (1 + |(ν : ℝ)|) ^ (-((3 : ℕ) : ℤ))) ≤ C := by
  have hpos : (0 : ℝ) < 1 + |(ν : ℝ)| := by positivity
  have hsig : ‖(k12rSig κ : ℂ)‖ = 1 := by unfold k12rSig; split_ifs <;> simp
  have hpi : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  unfold k12rConst
  rw [norm_mul, hsig, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    zpow_neg, zpow_natCast]
  rw [show (1 + |(ν:ℝ)|) ^ 3 / (4 * Real.pi) * (C * ((1 + |(ν:ℝ)|) ^ 3)⁻¹) =
    C / (4 * Real.pi) by field_simp]
  exact div_le_self hC hpi

/-- **(ii) Packet families.**  For every finite set of tiles of subfamily `s`, the
    analysis packets and the normalized synthesis packets of every mode `ν` form generalized
    packet families of the class `(σ, |c|, κ.1)` with one constant `A`.  (GenUniverse: the
    tiles are valid (`m ≥ 13`, `ω ⊆ [1,4]`, the coarse cell exists by the three-grid lemma
    as `|c| < 1793`), `I`-grid `0`, coarse grid `s`, band `0`; the lower interval is the
    grid-`κ.1` cell `b - d` since `m` has the class parity; `639 < |c| < 1793`, `3c ∈ ℤ` by
    `k12t_sep_bounds`.  Adaptedness and Fourier support:
    `constructed_frequency_local_packet_frame` with the modes of `selector_cell_fourier_modes`, the
    synthesis constant `C_3 (1+|ν|)^{-3}` compensating `|k12rConst κ ν| = (1+|ν|)^3/(4π)`.) -/
theorem k12r_family (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx) (hact : k12tActive β χ₀ κ) :
    ∃ A > 0, ∀ (s : Fin 3) (ν : ℤ) (P : Finset Tile), (↑P : Set Tile) ⊆ k12rQ κ s →
      GenPacketFamily A (k12rSig κ) |k12tSep κ| κ.1 P (k12rPhi b₀ κ) ∧
      GenPacketFamily A (k12rSig κ) |k12tSep κ| κ.1 P (k12rPsi β χ₀ ρ b₀ κ ν) := by
  obtain ⟨hc1, hc2, z, hz⟩ := k12t_sep_bounds hβ hχ κ hact
  obtain ⟨hsupp, hdecay, -⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  obtain ⟨A₀, hA₀, hpk, hsch, -⟩ := constructed_frequency_local_packet_frame b₀ hb hreal hb1
    (fun ν ↦ selectorMode β (χ₀ κ.1 κ.2.1) ρ (k12tSep κ) ν) (fun ν ↦ hsupp _ _ _ ν)
    (fun r L ↦ by
      obtain ⟨C, hC, h⟩ := hdecay r L
      exact ⟨C, hC, fun ν v ↦ h _ _ _ ν v⟩)
  obtain ⟨C3, hC3, hpk3⟩ := hpk 3
  refine ⟨A₀ + C3, by positivity, fun s ν P hP ↦ ?_⟩
  have hU := k12rf_universe κ hc1 hc2 z hz s P hP
  have key : ∀ p ∈ P,
      (Adapted1 (A₀ + C3) p.I (lowerCenterS (k12rSig κ) |k12tSep κ| p) (k12rPhi b₀ κ p) ∧
        tsupport (fourier1 (k12rPhi b₀ κ p)) ⊆ p.lowerS (k12rSig κ) |k12tSep κ|) ∧
      (Adapted1 (A₀ + C3) p.I (lowerCenterS (k12rSig κ) |k12tSep κ| p)
          (k12rPsi β χ₀ ρ b₀ κ ν p) ∧
        tsupport (fourier1 (k12rPsi β χ₀ ρ b₀ κ ν p)) ⊆ p.lowerS (k12rSig κ) |k12tSep κ|) := by
    intro p hp
    obtain ⟨m, b, j, -, hpar, -, -, rfl, -⟩ := hP (Finset.mem_coe.2 hp)
    obtain ⟨φ, ψ, hφ, hψ⟩ := hsch m (Cell.mk (-m) (b - (κ.2.2 : ℤ)) κ.1).center ν j
    obtain ⟨ha1, ha2, hs1, hs2⟩ := hpk3 m (b - (κ.2.2 : ℤ)) κ.1 ν j
    have hcen := k12rf_center κ m b j hpar
    have hlow := k12rf_lowerS κ m b j hpar
    have hphi : ⇑(k12rPhi b₀ κ (k12rTile (k12tSep κ) m b j)) =
        halfFrameAnalysis (pow2 m) (Cell.mk (-m) (b - (κ.2.2 : ℤ)) κ.1).center b₀ j := by
      show ⇑(k12rSch (halfFrameAnalysis (pow2 m)
        (lowerCenterS (k12rSig κ) |k12tSep κ| (k12rTile (k12tSep κ) m b j)) b₀ j)) = _
      rw [hcen]; exact k12rf_sch_eq ⟨φ, hφ⟩
    have hpsi : ⇑(k12rPsi β χ₀ ρ b₀ κ ν (k12rTile (k12tSep κ) m b j)) = fun x ↦
        k12rConst κ ν * halfFrameSynthesis (pow2 m) (Cell.mk (-m) (b - (κ.2.2 : ℤ)) κ.1).center
          b₀ (selectorMode β (χ₀ κ.1 κ.2.1) ρ (k12tSep κ) ν) j x := by
      funext x
      show k12rConst κ ν • (k12rSch (halfFrameSynthesis (pow2 m)
        (lowerCenterS (k12rSig κ) |k12tSep κ| (k12rTile (k12tSep κ) m b j)) b₀
        (selectorMode β (χ₀ κ.1 (decide (Even m))) ρ (k12tSep κ) ν) j)) x = _
      rw [hcen, hpar, smul_eq_mul, k12rf_sch_eq ⟨ψ, hψ⟩]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hphi, hcen]; exact k12rf_adapted_mono (by linarith) ha1
    · rw [hphi, hlow]; exact hs1
    · rw [hpsi, hcen]
      exact k12rf_adapted_mono ((k12rf_const_bound κ ν C3 hC3.le).trans (by linarith))
        (k12rf_adapted_smul (k12rConst κ ν) ha2)
    · rw [hpsi, hlow]; exact (k12rf_tsupp_smul _ _).trans hs2
  exact ⟨⟨hU, by positivity, fun p hp ↦ (key p hp).1⟩, ⟨hU, by positivity, fun p hp ↦ (key p hp).2⟩⟩

/-- The scales of the class: `m ≥ 13` of the class parity. -/
def k12rxMset (κ : k12mIdx) : Set ℤ := {m | 13 ≤ m ∧ decide (Even m) = κ.2.1}

/-- The row function of the rescaled band piece after the horizontal truncated Hilbert
    multiplier at scale `2^m` and modulation `γ(N₀)`. -/
def k12rxRow (β : ℝ → ℂ) (o : Orientation) (ℓ : ℤ) (h : SchwartzMap Plane ℂ) (N₀ y0 : ℝ)
    (m : ℤ) (y' : ℝ) : ℂ :=
  horizontalMultiplier (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀))
    (fun u ↦ h (anisoDilation o.e₀ o.e₁ (-ℓ) u)) (point y0 y')

/-- The oriented lower center of the tiles of scale `m`, upper cell `b`. -/
def k12rxXi (κ : k12mIdx) (m b : ℤ) : ℝ :=
  lowerCenterS (k12rSig κ) |k12tSep κ| (k12rTile (k12tSep κ) m b 0)

/-- The mode family (`selectorMode`) of the class at the parity of `m`. -/
def k12rxMode (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ : ℝ → ℂ) (κ : k12mIdx) (m ν : ℤ) :
    ℝ → ℂ :=
  selectorMode β (χ₀ κ.1 (decide (Even m))) ρ (k12tSep κ) ν

lemma k12rx_sch {F : ℝ → ℂ} (h : ∃ φ : SchwartzMap ℝ ℂ, ⇑φ = F) : ⇑(k12rSch F) = F := by
  unfold k12rSch; rw [dite_eq_left]; exact h.choose_spec

lemma k12rx_aniso_inv (e₀ e₁ ℓ : ℤ) (x : Plane) :
    anisoDilation e₀ e₁ (-ℓ) (anisoDilation e₀ e₁ ℓ x) = x := by
  exact k15c_aniso_cancel e₀ e₁ ℓ x

lemma k12rx_sig_abs (κ : k12mIdx) : k12rSig κ * |k12tSep κ| = k12tSep κ := by
  unfold k12rSig
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rcases (not_lt.1 h).lt_or_eq with h' | h'
    · rw [abs_of_neg h']; ring
    · rw [h']; simp

lemma k12rx_pow2_mul_neg (m : ℤ) : pow2 m * pow2 (-m) = 1 := by
  unfold pow2; rw [← zpow_add₀ (by norm_num)]; simp

lemma k12rx_xi (κ : k12mIdx) (m b : ℤ) :
    k12rxXi κ m b = pow2 (-m) * ((b : ℝ) + 1/2) - k12tSep κ / pow2 m := by
  unfold k12rxXi lowerCenterS k12rTile Cell.center Cell.left Cell.length
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero]
  rw [k12rx_sig_abs]; ring

lemma k12rx_lc (κ : k12mIdx) (m b j : ℤ) :
    lowerCenterS (k12rSig κ) |k12tSep κ| (k12rTile (k12tSep κ) m b j) = k12rxXi κ m b := rfl

/-- `N₀ ∈ ω_{m,b}` iff `b = ⌊2^m N₀⌋`. -/
lemma k12rx_mem_omega (m b : ℤ) (N₀ : ℝ) :
    N₀ ∈ (Cell.mk (-m) b 0).set ↔ b = ⌊pow2 m * N₀⌋ := by
  have hp := pow2_pos m
  have hq := pow2_pos (-m)
  have hpq := k12rx_pow2_mul_neg m
  unfold Cell.set Cell.left Cell.length
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero, mem_Ico]
  rw [eq_comm, Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hp.le
      rw [← mul_assoc, hpq, one_mul] at this; exact this
    · have := mul_lt_mul_of_pos_left h2 hp
      rw [mul_add, ← mul_assoc, hpq, one_mul] at this; exact this
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hq.le
      rw [← mul_assoc, mul_comm (pow2 (-m)) (pow2 m), hpq, one_mul] at this; exact this
    · have := mul_lt_mul_of_pos_left h2 hq
      rw [← mul_assoc, mul_comm (pow2 (-m)) (pow2 m), hpq, one_mul, mul_add, mul_one] at this
      exact this

/-- The single-tile model at `x` in tile coordinates. -/
lemma k12rx_term (β : ℝ → ℂ) (e₀ : ℕ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ)
    (κ : k12mIdx) {n : ℕ} (ell : Fin n → ℤ) (fi : Fin n → SchwartzMap Plane ℂ)
    (band : Plane → Fin n) (N : Plane → ℝ) (ν m b j : ℤ) (x : Plane)
    (hφ : ∃ φ : SchwartzMap ℝ ℂ, ⇑φ = halfFrameAnalysis (pow2 m) (k12rxXi κ m b) b₀ j)
    (hψ : ∃ ψ : SchwartzMap ℝ ℂ,
      ⇑ψ = halfFrameSynthesis (pow2 m) (k12rxXi κ m b) b₀ (k12rxMode β χ₀ ρ κ m ν) j)
    (o : Orientation) (ho : o = k12tOri e₀ (decide (0 < k12tSep κ))) (N₀ : ℝ)
    (hN₀ : N₀ = pow2 (-(o.e₁ * ell (band x))) * N x) (y : Plane)
    (hy : y = anisoDilation o.e₀ o.e₁ (ell (band x)) x) :
    k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν (k12rTile (k12tSep κ) m b j) x =
      if b = ⌊pow2 m * N₀⌋ then
        character ((ν : ℝ) * (pow2 m * N₀ - b - 1/2) / 2) *
          (coeff (k12rxRow β o (ell (band x)) (fi (band x)) N₀ (y 0) m)
              (halfFrameAnalysis (pow2 m) (k12rxXi κ m b) b₀ j) *
            (k12rConst κ ν *
              halfFrameSynthesis (pow2 m) (k12rxXi κ m b) b₀ (k12rxMode β χ₀ ρ κ m ν) j (y 1)))
      else 0 := by
  subst ho hy
  unfold k12rTerm genMultibandModel genFiniteModelMode genFiniteModel
  simp only [Finset.sum_singleton]
  rw [k12rx_aniso_inv, ← hN₀]
  have hom : (k12rTile (k12tSep κ) m b j).omega = Cell.mk (-m) b 0 := rfl
  have hIl : (k12rTile (k12tSep κ) m b j).I.length = pow2 m := rfl
  rw [hom, hIl]
  by_cases hb : b = ⌊pow2 m * N₀⌋
  · rw [ite_eq_left ((k12rx_mem_omega m b N₀).2 hb), ite_eq_left hb]
    have hc : pow2 m * (N₀ - (Cell.mk (-m) b 0).center) = pow2 m * N₀ - b - 1/2 := by
      unfold Cell.center Cell.left Cell.length
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero]
      have := k12rx_pow2_mul_neg m
      linear_combination (-(b:ℝ) - 1/2) * this
    rw [mul_assoc (ν : ℝ), hc]
    congr 1
    unfold k12rPhi k12rPsi
    have hk : (k12rTile (k12tSep κ) m b j).I.k = m := rfl
    have hj : (k12rTile (k12tSep κ) m b j).I.index = j := rfl
    rw [smul_apply, hk, hj, k12rx_lc, k12rx_sch hφ]
    unfold k12rxMode at hψ
    rw [k12rx_sch hψ, smul_eq_mul]
    rfl
  · rw [ite_eq_right (fun h ↦ hb ((k12rx_mem_omega m b N₀).1 h)), ite_eq_right hb, mul_zero]

/-! ## The rows are Schwartz; the iterated multiplier as a plane Fourier integral -/

lemma k12rx_H_tg (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (s τ : ℝ) (hs : 0 < s) :
    (highHilbertSymbol (fun v ↦ β (v / 32)) s τ).HasTemperateGrowth := by
  have h1 := k11e_m0_tg hβ
  have hL : (fun ξ : ℝ ↦ s / 32 * (ξ - τ)).HasTemperateGrowth := by
    have e : (fun ξ : ℝ ↦ s / 32 * (ξ - τ)) =
        fun ξ ↦ ((s / 32) • ContinuousLinearMap.id ℝ ℝ) ξ + (-(s / 32 * τ)) := by
      funext ξ; simp; ring
    rw [e]
    exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)
  have e : highHilbertSymbol (fun v ↦ β (v / 32)) s τ =
      highHilbertSymbol (fun v ↦ β (v / 32)) 32 0 ∘ (fun ξ : ℝ ↦ s / 32 * (ξ - τ)) := by
    funext ξ
    simp only [Function.comp, highHilbertSymbol, lowHilbertSymbol, hilbertSymbol, sub_zero]
    rw [k01_realSign_mul (by positivity : (0:ℝ) < s / 32),
      show 32 * (s / 32 * (ξ - τ)) / 32 = s * (ξ - τ) / 32 by ring]
  rw [e]
  exact h1.comp hL

lemma k12rx_H_bd (β : ℝ → ℂ) (B : ℝ) (hB : ∀ u, ‖β u‖ ≤ B) (s τ ξ : ℝ) :
    ‖highHilbertSymbol (fun v ↦ β (v / 32)) s τ ξ‖ ≤ 1 + B := by
  unfold highHilbertSymbol lowHilbertSymbol
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h1 := k02_k11e_hilbert_norm τ ξ
  have h2 := hB (s * (ξ - τ) / 32)
  have h3 : ‖hilbertSymbol τ ξ‖ * ‖β (s * (ξ - τ) / 32)‖ ≤ 1 * B :=
    mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  linarith

lemma k12rx_H_meas (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (s τ : ℝ) :
    Measurable (highHilbertSymbol (fun v ↦ β (v / 32)) s τ) := by
  unfold highHilbertSymbol lowHilbertSymbol
  exact (k02_k11e_hilbert_meas τ).sub ((k02_k11e_hilbert_meas τ).mul
    (((hβ.1 0).continuous.comp (by fun_prop : Continuous fun ξ : ℝ ↦ s * (ξ - τ) / 32)).measurable))

/-- The rescaled band piece as a Schwartz function. -/
def k12rxResc (o : Orientation) (ℓ : ℤ) (h : SchwartzMap Plane ℂ) : SchwartzMap Plane ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE o.e₀ o.e₁ (-ℓ)) h

lemma k12rx_resc_apply (o : Orientation) (ℓ : ℤ) (h : SchwartzMap Plane ℂ) (u : Plane) :
    k12rxResc o ℓ h u = h (anisoDilation o.e₀ o.e₁ (-ℓ) u) := by
  simp [k12rxResc, k15uCLE_apply]

lemma k12rx_resc_coe (o : Orientation) (ℓ : ℤ) (h : SchwartzMap Plane ℂ) :
    (⇑(k12rxResc o ℓ h) : Plane → ℂ) = fun u ↦ h (anisoDilation o.e₀ o.e₁ (-ℓ) u) :=
  funext (k12rx_resc_apply o ℓ h)

/-- **Rows of horizontally truncated Hilbert multipliers are Schwartz.** -/
theorem k12rx_row_schwartz (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (o : Orientation) (ℓ : ℤ)
    (h : SchwartzMap Plane ℂ) (N₀ y0 : ℝ) (m : ℤ) :
    ∃ F : SchwartzMap ℝ ℂ, ⇑F = k12rxRow β o ℓ h N₀ y0 m := by
  obtain ⟨B, -, hB⟩ := k11e_beta_bdd hβ
  set a := highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀) with ha
  obtain ⟨G, hG⟩ := k11e_mult2 (k12rxResc o ℓ h) a (k12rx_H_tg β hβ _ _ (pow2_pos m))
  obtain ⟨S, hS⟩ := k02_k11e_slice1 G y0
  refine ⟨S, funext fun y' ↦ ?_⟩
  rw [hS, hG, k02_k11e_horiz (k12rxResc o ℓ h) a (k12rx_H_meas β hβ _ _) (1 + B)
    (k12rx_H_bd β B hB _ _)]
  unfold k12rxRow horizontalMultiplier
  simp only [v07_point0, v07_point1, k12rx_resc_coe]
  rfl

/-- **The iterated (horizontal, then vertical) multiplier** of the rescaled band piece is the
    plane Fourier integral with the product symbol. -/
lemma k12rx_iter (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (o : Orientation) (ℓ : ℤ)
    (h : SchwartzMap Plane ℂ) (N₀ y0 : ℝ) (m : ℤ) (q : ℝ → ℂ) (hq : Measurable q) (Bq : ℝ)
    (hBq : ∀ ξ, ‖q ξ‖ ≤ Bq) (y1 : ℝ) :
    multiplier1 q (k12rxRow β o ℓ h N₀ y0 m) y1 =
      ∫ ξ, highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀) (ξ 0) * q (ξ 1) *
        fourier2 (k12rxResc o ℓ h) ξ * character (y0 * ξ 0 + y1 * ξ 1) := by
  obtain ⟨B, -, hB⟩ := k11e_beta_bdd hβ
  have H := k02_k11_slice_id (k12rxResc o ℓ h)
    (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀)) q (k12rx_H_meas β hβ _ _) (1 + B)
    (k12rx_H_bd β B hB _ _) hq Bq hBq (point y0 y1)
  simp only [v07_point0, v07_point1] at H
  rw [← H]
  simp only [k12rx_resc_apply]
  rfl

/-- Reindexing the subfamily sums by `(m, j)`: only the upper cell `b = bm m` contributes. -/
lemma k12rx_reindex (κ : k12mIdx) (F : Tile → ℂ) (bm : ℤ → ℤ)
    (hF : ∀ m b j, F (k12rTile (k12tSep κ) m b j) ≠ 0 → b = bm m)
    (hbm : ∀ m ∈ k12rxMset κ, pow2 m ≤ (bm m : ℝ) ∧ (bm m : ℝ) + 1 ≤ 4 * pow2 m)
    (hsum : Summable (fun mj : k12rxMset κ × ℤ ↦ F (k12rTile (k12tSep κ) mj.1 (bm mj.1) mj.2))) :
    (∀ s, Summable (fun p : k12rQ κ s ↦ F p)) ∧
    ∑ s : Fin 3, ∑' p : k12rQ κ s, F p =
      ∑' mj : k12rxMset κ × ℤ, F (k12rTile (k12tSep κ) mj.1 (bm mj.1) mj.2) := by
  set e : k12rxMset κ × ℤ → Tile := fun mj ↦ k12rTile (k12tSep κ) mj.1 (bm mj.1) mj.2
    with he_def
  have he : Function.Injective e := by
    rintro ⟨⟨m, hm⟩, j⟩ ⟨⟨m', hm'⟩, j'⟩ h
    simp only [he_def, k12rTile, Tile.mk.injEq, Cell.mk.injEq] at h
    obtain ⟨⟨h1, h2, -⟩, -⟩ := h
    subst h1; subst h2; rfl
  set Qa : Set Tile := ⋃ s, k12rQ κ s with hQa
  have hmem : ∀ mj, e mj ∈ k12rQ κ (e mj).coarse.grid := by
    rintro ⟨⟨m, hm⟩, j⟩
    exact ⟨m, bm m, j, hm.1, hm.2, (hbm m hm).1, (hbm m hm).2, rfl, rfl⟩
  have hmemQ : ∀ mj, e mj ∈ Qa := fun mj ↦ mem_iUnion.2 ⟨_, hmem mj⟩
  set F' := Qa.indicator F with hF'
  have hsupp : Function.support F' ⊆ Set.range e := by
    intro p hp
    rw [Function.mem_support, hF'] at hp
    have hpQ : p ∈ Qa := by
      by_contra h; exact hp (indicator_of_notMem h _)
    rw [indicator_of_mem hpQ] at hp
    obtain ⟨s, hs⟩ := mem_iUnion.1 hpQ
    obtain ⟨m, b, j, hm1, hm2, -, -, rfl, -⟩ := hs
    have := hF m b j hp
    subst this
    exact ⟨(⟨m, hm1, hm2⟩, j), rfl⟩
  have hcomp : F' ∘ e = F ∘ e := funext fun mj ↦ indicator_of_mem (hmemQ mj) _
  have hF'sum : Summable F' := by
    rw [← he.summable_iff (fun p hp ↦ Function.notMem_support.1 (fun h ↦ hp (hsupp h))), hcomp]
    exact hsum
  have hsub : ∀ s, k12rQ κ s ⊆ Qa := fun s ↦ subset_iUnion (fun s ↦ k12rQ κ s) s
  have hind : ∀ s, (k12rQ κ s).indicator F = (k12rQ κ s).indicator F' := by
    intro s; funext p
    by_cases hp : p ∈ k12rQ κ s
    · rw [indicator_of_mem hp, indicator_of_mem hp, hF', indicator_of_mem (hsub s hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  have hsumS : ∀ s, Summable (fun p : k12rQ κ s ↦ F p) := by
    intro s
    have : Summable ((k12rQ κ s).indicator F) := by rw [hind]; exact hF'sum.indicator _
    exact (summable_subtype_iff_indicator (f := F)).2 this
  refine ⟨hsumS, ?_⟩
  have hgrid : ∀ s p, p ∈ k12rQ κ s → p.coarse.grid = s := by
    rintro s p ⟨m, b, j, -, -, -, -, -, h⟩; exact h
  have hsumind : ∀ p, ∑ s : Fin 3, (k12rQ κ s).indicator F' p = F' p := by
    intro p
    by_cases hp : p ∈ Qa
    · obtain ⟨s, hs⟩ := mem_iUnion.1 hp
      rw [Finset.sum_eq_single s]
      · rw [indicator_of_mem hs]
      · intro s' _ hs'
        rw [indicator_of_notMem]
        intro h; exact hs' ((hgrid s' p h).symm.trans (hgrid s p hs))
      · intro h; exact absurd (Finset.mem_univ s) h
    · rw [hF', indicator_of_notMem hp]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [indicator_of_notMem (fun h ↦ hp (hsub s h))]
  calc ∑ s : Fin 3, ∑' p : k12rQ κ s, F p
      = ∑ s : Fin 3, ∑' p, (k12rQ κ s).indicator F' p := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [tsum_subtype (k12rQ κ s) F, hind]
    _ = ∑' p, ∑ s : Fin 3, (k12rQ κ s).indicator F' p :=
        (Summable.tsum_finsetSum fun s _ ↦ hF'sum.indicator _).symm
    _ = ∑' p, F' p := by simp_rw [hsumind]
    _ = ∑' mj, F' (e mj) := (he.tsum_eq hsupp).symm
    _ = _ := by
        refine tsum_congr fun mj ↦ ?_
        exact congrFun hcomp mj

lemma k12rx_gridShift (κ : k12mIdx) (m : ℤ) (hm : decide (Even m) = κ.2.1) :
    gridShift κ.1 m = gridShift κ.1 (k12tM0 κ) := by
  unfold gridShift k12tM0
  have key : ∀ k : ℤ, (-1 : ℝ) ^ (-k) = if Even k then 1 else -1 := by
    intro k
    split_ifs with h
    · exact h.neg.neg_one_zpow
    · exact (Int.not_even_iff_odd.1 h).neg.neg_one_zpow
  by_cases hE : Even m
  · have h1 : κ.2.1 = true := by rw [← hm]; simp [hE]
    have h14 : Even (14:ℤ) := ⟨7, by norm_num⟩
    rw [key, key, h1]; simp [hE, h14]
  · have h1 : κ.2.1 = false := by rw [← hm]; simp [hE]
    have h13 : ¬ Even (13:ℤ) := by rw [Int.not_even_iff_odd]; exact ⟨6, by norm_num⟩
    rw [key, key, h1]; simp [hE, h13]

/-- The product `A χ` at the tile parameters is the class profile `k12mP`. -/
lemma k12rx_P_eq (β : ℝ → ℂ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (κ : k12mIdx) (m : ℤ)
    (hm : decide (Even m) = κ.2.1) (N₀ ζ : ℝ) :
    cutoffA β (pow2 m * (ζ - k12rxXi κ m ⌊pow2 m * N₀⌋) -
        (pow2 m * N₀ - ⌊pow2 m * N₀⌋ - 1/2) - k12tSep κ) *
      (χ₀ κ.1 (decide (Even m)) (pow2 m * (ζ - k12rxXi κ m ⌊pow2 m * N₀⌋)) : ℂ) =
    k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ := by
  unfold k12mP gridPartition
  rw [k12rx_xi]
  have hp := (pow2_pos m).ne'
  have hq : pow2 (-m) = (pow2 m)⁻¹ := by unfold pow2; rw [zpow_neg]
  rw [hq]
  congr 2
  · field_simp; ring
  · congr 1
    rw [k12rx_gridShift κ m hm]
    unfold k12tSep
    push_cast
    field_simp
    ring

lemma k12rx_w2_summable : Summable (fun ν : ℤ ↦ (1 + |(ν : ℝ)|) ^ (-((2 : ℕ) : ℤ))) := by
  refine k12r_W_summable.congr fun ν ↦ ?_
  unfold k12rW
  have h : (0 : ℝ) < 1 + |(ν : ℝ)| := by positivity
  rw [zpow_neg, zpow_natCast]
  field_simp

/-- **Mode expansion in the multiplier**: summing the mode multipliers with the vertical phases gives the
    class profile multiplier. -/
lemma k12rx_modes (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (κ : k12mIdx) (m : ℤ)
    (hm : decide (Even m) = κ.2.1) (N₀ : ℝ) (F : SchwartzMap ℝ ℂ) (z : ℝ) :
    HasSum (fun ν : ℤ ↦ character ((ν : ℝ) * (pow2 m * N₀ - ⌊pow2 m * N₀⌋ - 1/2) / 2) *
        multiplier1 (fun ζ ↦ k12rxMode β χ₀ ρ κ m ν
          (pow2 m * (ζ - k12rxXi κ m ⌊pow2 m * N₀⌋))) F z)
      (multiplier1 (fun ζ ↦ k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ) F z) := by
  obtain ⟨hs, hd, hsum⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  obtain ⟨C, hC, hCb⟩ := hd 0 2
  have hu1 : pow2 m * N₀ - ⌊pow2 m * N₀⌋ - 1/2 ∈ Icc (-1/2 : ℝ) (1/2) := by
    have h1 := Int.floor_le (pow2 m * N₀); have h2 := Int.lt_floor_add_one (pow2 m * N₀)
    constructor <;> linarith
  have hFi : Integrable (fourier1 ⇑F) := by
    rw [k02_k11e_fourier1_schwartz]; exact (𝓕 F).integrable
  have hFc : Continuous (fourier1 ⇑F) := by
    rw [k02_k11e_fourier1_schwartz]; exact (𝓕 F).continuous
  have hW := k12rx_w2_summable
  unfold multiplier1 inverse1
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun ν ζ ↦ C * (1 + |(ν : ℝ)|) ^ (-((2 : ℕ) : ℤ)) * ‖fourier1 F ζ‖) (fun ν ↦ ?_)
    (fun ν ↦ ae_of_all _ fun ζ ↦ ?_) (ae_of_all _ fun ζ ↦ ?_) ?_ (ae_of_all _ fun ζ ↦ ?_)
  · have hc : Continuous (k12rxMode β χ₀ ρ κ m ν) := ((hs κ.1 _ _ ν).1 0).continuous
    exact (continuous_const.mul (((hc.comp (by fun_prop)).mul hFc).mul
      (continuous_character.comp (by fun_prop)))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mul, norm_character, norm_character, one_mul, mul_one]
    have := hCb κ.1 (decide (Even m)) (k12tSep κ) ν
      (pow2 m * (ζ - k12rxXi κ m ⌊pow2 m * N₀⌋))
    rw [iteratedDeriv_zero] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  · exact (hW.mul_left C).mul_right _
  · simp_rw [tsum_mul_right, tsum_mul_left]
    exact hFi.norm.const_mul _
  · have h := (hsum κ.1 (decide (Even m)) (k12tSep κ) _
      (pow2 m * (ζ - k12rxXi κ m ⌊pow2 m * N₀⌋)) hu1).mul_right
      (fourier1 (⇑F) ζ * character (z * ζ))
    rw [k12rx_P_eq β χ₀ κ m hm N₀ ζ] at h
    convert h using 1
    · funext ν; unfold k12rxMode; ring
    · ring

/-! ## Absolute convergence of the mode/scale double sum -/

lemma k12rx_fourier2_decay (g : SchwartzMap Plane ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : Plane, ‖fourier2 g ξ‖ ≤ C * (1 + (ξ 0) ^ 2)⁻¹ := by
  set F := (𝓕 g : SchwartzMap Plane ℂ)
  refine ⟨SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ 2 0 F,
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _), fun ξ ↦ ?_⟩
  rw [d07_fourier2_eq]
  have h0 := SchwartzMap.norm_le_seminorm ℝ F ξ
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ F 2 ξ
  have hx : |ξ 0| ≤ ‖ξ‖ := by
    have := PiLp.dist_apply_le ξ 0 0
    simpa [Real.dist_eq] using this
  have hx2 : (ξ 0) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [← sq_abs (ξ 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h3 := mul_le_mul_of_nonneg_right hx2 (norm_nonneg (F ξ))
  rw [le_mul_inv_iff₀ (by positivity)]
  nlinarith [norm_nonneg (F ξ)]

lemma k12rx_row_fourier_bd (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (o : Orientation) (ℓ : ℤ)
    (h : SchwartzMap Plane ℂ) (N₀ y0 : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ (m : ℤ) (ζ : ℝ), ‖fourier1 (k12rxRow β o ℓ h N₀ y0 m) ζ‖ ≤ M := by
  obtain ⟨B, hB0, hB⟩ := k11e_beta_bdd hβ
  obtain ⟨C, hC0, hC⟩ := k12rx_fourier2_decay (k12rxResc o ℓ h)
  refine ⟨(1 + B) * C * ∫ x : ℝ, (1 + x ^ 2)⁻¹,
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ by positivity), fun m ζ ↦ ?_⟩
  have e : k12rxRow β o ℓ h N₀ y0 m = fun y ↦ multiplier1
      (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀))
      (fun x ↦ (k12rxResc o ℓ h) (point x y)) y0 := by
    funext y; simp only [k12rxRow, horizontalMultiplier, v07_point0, v07_point1, k12rx_resc_apply]
  rw [e, k02_k11_fourier_F (k12rxResc o ℓ h) _ (k12rx_H_meas β hβ _ _) (1 + B)
    (k12rx_H_bd β B hB _ _) y0 ζ, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, norm_character, mul_one]
  have hc := hC (point x ζ)
  simp only [v07_point0] at hc
  calc ‖highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀) x‖ *
        ‖fourier2 (⇑(k12rxResc o ℓ h)) (point x ζ)‖
      ≤ (1 + B) * (C * (1 + x ^ 2)⁻¹) :=
        mul_le_mul (k12rx_H_bd β B hB _ _ _) hc (norm_nonneg _) (by linarith)
    _ = (1 + B) * C * (1 + x ^ 2)⁻¹ := by ring

lemma k12rx_geom (κ : k12mIdx) : Summable (fun m : k12rxMset κ ↦ pow2 (-(m : ℤ))) := by
  have hZ : Summable (fun m : ℤ ↦ (1 / 2 : ℝ) ^ m.natAbs) := by
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hg.congr fun n ↦ ?_; simp
    · refine hg.congr fun n ↦ ?_; simp
  refine (hZ.subtype (k12rxMset κ)).congr fun m ↦ ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_trans (by norm_num : (0:ℤ) ≤ 13) m.2.1)
  show (1 / 2 : ℝ) ^ (m.1).natAbs = pow2 (-m.1)
  rw [hk]
  simp [pow2, zpow_neg, one_div, inv_pow]

/-- **Absolute convergence of the mode/scale double sum.** -/
theorem k12rx_mode_summable (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (κ : k12mIdx)
    (o : Orientation) (ℓ : ℤ) (h : SchwartzMap Plane ℂ) (N₀ y0 y1 : ℝ) :
    Summable (fun νm : ℤ × k12rxMset κ ↦
      ‖multiplier1 (fun ζ ↦ k12rxMode β χ₀ ρ κ νm.2 νm.1
          (pow2 νm.2 * (ζ - k12rxXi κ νm.2 ⌊pow2 νm.2 * N₀⌋)))
        (k12rxRow β o ℓ h N₀ y0 νm.2) y1‖) := by
  obtain ⟨hs5, hd5, -⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  obtain ⟨C, hC, hCb⟩ := hd5 0 2
  obtain ⟨M, hM0, hM⟩ := k12rx_row_fourier_bd β hβ o ℓ h N₀ y0
  have hterm : ∀ (ν m : ℤ) (ξ₀ : ℝ), ‖multiplier1 (fun ζ ↦ k12rxMode β χ₀ ρ κ m ν
      (pow2 m * (ζ - ξ₀))) (k12rxRow β o ℓ h N₀ y0 m) y1‖ ≤
      M * (pow2 (-m) * (2 * (C * (1 + |(ν : ℝ)|) ^ (-((2 : ℕ) : ℤ))))) := by
    intro ν m ξ₀
    set a := k12rxMode β χ₀ ρ κ m ν with ha
    have hac : Continuous a := ((hs5 κ.1 _ _ ν).1 0).continuous
    have hab : ∀ v, ‖a v‖ ≤ C * (1 + |(ν : ℝ)|) ^ (-((2 : ℕ) : ℤ)) := fun v ↦ by
      have := hCb κ.1 (decide (Even m)) (k12tSep κ) ν v
      rwa [iteratedDeriv_zero] at this
    have haz : ∀ v, 1 < |v| → a v = 0 := fun v hv ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have h1 := (hs5 κ.1 _ _ ν).2.2 hmem
        rw [mem_Ioo] at h1
        have : |v| < 1 := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
        linarith
    have hai : Integrable a := hac.integrable_of_hasCompactSupport (hs5 κ.1 _ _ ν).2.1
    have hp := pow2_pos m
    have hqi : Integrable (fun ζ ↦ ‖a (pow2 m * (ζ - ξ₀))‖) :=
      (hai.norm.comp_mul_left' hp.ne').comp_sub_right ξ₀
    have hint : ∫ ζ, ‖a (pow2 m * (ζ - ξ₀))‖ = pow2 (-m) * ∫ v, ‖a v‖ := by
      rw [integral_sub_right_eq_self (fun w ↦ ‖a (pow2 m * w)‖) ξ₀,
        Measure.integral_comp_mul_left (fun w ↦ ‖a w‖) (pow2 m), abs_of_pos (inv_pos.2 hp),
        smul_eq_mul]
      unfold pow2; rw [zpow_neg]
    have hint2 : ∫ v, ‖a v‖ ≤ 2 * (C * (1 + |(ν : ℝ)|) ^ (-((2 : ℕ) : ℤ))) :=
      k02_int_le (fun v ↦ ‖a v‖) _ (fun v ↦ by rw [abs_norm]; exact hab v)
        (fun v hv ↦ by simp [haz v hv])
    unfold multiplier1 inverse1
    calc ‖∫ ζ, a (pow2 m * (ζ - ξ₀)) * fourier1 (k12rxRow β o ℓ h N₀ y0 m) ζ *
          character (y1 * ζ)‖
        ≤ ∫ ζ, M * ‖a (pow2 m * (ζ - ξ₀))‖ := by
          refine norm_integral_le_of_norm_le (hqi.const_mul M) (ae_of_all _ fun ζ ↦ ?_)
          rw [norm_mul, norm_mul, norm_character, mul_one, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM m ζ) (norm_nonneg _)
      _ = M * (pow2 (-m) * ∫ v, ‖a v‖) := by rw [integral_const_mul, hint]
      _ ≤ _ := by
          gcongr
          exact (pow2_pos _).le
  have hW := k12rx_w2_summable
  have hprod := Summable.mul_of_nonneg (hW.mul_left (2 * M * C)) (k12rx_geom κ)
    (fun ν ↦ by positivity) (fun m ↦ (pow2_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun νm ↦ hterm νm.1 νm.2 _) ?_
  refine hprod.congr fun νm ↦ ?_
  ring

/-! ## Absolute convergence of the tile sum -/

/-- `k07_Fbound` with the constant uniform in the multiplier (it only depends on its bound). -/
lemma k12rx_Fbound (f : SchwartzMap Plane ℂ) (B : ℝ) (hB0 : 0 ≤ B) : ∃ D, 0 ≤ D ∧
    ∀ m : ℝ → ℂ, (∀ ξ, ‖m ξ‖ ≤ B) → ∀ x0 y : ℝ,
      ‖multiplier1 m (fun x ↦ f (point x y)) x0‖ ≤ D * ((1 + |y|) ^ 4)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := k07_slice f
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set K1 := C * Iw * (1 + (4 * Real.pi ^ 2)⁻¹) with hK1d
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨B * K1 * Real.pi, by positivity, fun m hB x0 y ↦ ?_⟩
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
    have hgi : Integrable (fun v ↦ C * w * ((1 + |v|) ^ 2)⁻¹) := k07_w2_int.const_mul _
    have hcont : Continuous (iteratedDeriv k fy) :=
      ContDiff.continuous_iteratedDeriv' k (k07_slice_contDiff f y k)
    refine ⟨hgi.mono' hcont.aestronglyMeasurable (ae_of_all _ hb), ?_⟩
    calc ∫ v, ‖iteratedDeriv k fy v‖ ≤ ∫ v, C * w * ((1 + |v|) ^ 2)⁻¹ :=
          integral_mono_of_nonneg (ae_of_all _ fun v ↦ norm_nonneg _) hgi (ae_of_all _ hb)
      _ = C * Iw * w := by rw [integral_const_mul]; ring
  have hF : ∀ u, ‖fourier1 fy u‖ ≤ (1 + u ^ 2)⁻¹ * (K1 * w) := by
    intro u
    have h2 := Real.one_add_sq_mul_norm_fourier_le (k07_slice_contDiff f y 2)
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
  unfold multiplier1 inverse1
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.mul_const (B * (K1 * w)))
    (ae_of_all _ fun ξ ↦ ?_)).trans ?_
  · rw [norm_mul, norm_mul, norm_character, mul_one]
    calc ‖m ξ‖ * ‖fourier1 fy ξ‖ ≤ B * ((1 + ξ ^ 2)⁻¹ * (K1 * w)) :=
          mul_le_mul (hB ξ) (hF ξ) (norm_nonneg _) hB0
      _ = _ := by ring
  · rw [integral_mul_const, integral_univ_inv_one_add_sq]
    exact le_of_eq (by ring)

/-- `k07_coeff_dom` with the explicit constant. -/
lemma k12rx_coeff_dom {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) :
    ∃ E, 0 ≤ E ∧ ∀ (h ξ : ℝ), 0 < h → ∀ (D : ℝ), 0 ≤ D → ∀ F : ℝ → ℂ,
      (∀ y, ‖F y‖ ≤ D * ((1 + |y|) ^ 4)⁻¹) → ∀ j : ℤ,
      ‖coeff F (halfFrameAnalysis h ξ b j)‖ ≤ D * h ^ (-(1/2:ℝ)) * E * (1 + 1/h) ^ 2 *
        (∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹) * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by
  obtain ⟨E, hE0, hE⟩ := k07_G0 hb
  refine ⟨E, hE0, fun h ξ hh D hD0 F hF j ↦ ?_⟩
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set p := h ^ (-(1/2:ℝ))
  have hp : 0 < p := by positivity
  set c := 1 + 1/h
  set s : ℝ := (j:ℝ) + 1/2
  set W := ((1 + |s|) ^ 2)⁻¹
  have hW : 0 ≤ W := by positivity
  have hhalf : ∀ y, ‖halfFrameAnalysis h ξ b j y‖ ≤ p * E * ((1 + |y/h - s|) ^ 4)⁻¹ := by
    intro y
    simp only [halfFrameAnalysis]
    rw [norm_mul, norm_mul, norm_character, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE _) hp.le
  unfold coeff
  refine (norm_integral_le_of_norm_le (k07_w2_int.const_mul (D * p * E * c ^ 2 * W))
    (ae_of_all _ fun y ↦ ?_)).trans ?_
  · rw [norm_mul, RCLike.norm_conj]
    have hw := k07_weight h y s hh
    calc ‖F y‖ * ‖halfFrameAnalysis h ξ b j y‖
        ≤ (D * ((1 + |y|) ^ 4)⁻¹) * (p * E * ((1 + |y/h - s|) ^ 4)⁻¹) :=
          mul_le_mul (hF y) (hhalf y) (norm_nonneg _) (by positivity)
      _ = (D * p * E) * (((1 + |y|) ^ 4)⁻¹ * ((1 + |y/h - s|) ^ 4)⁻¹) := by ring
      _ ≤ (D * p * E) * (c ^ 2 * W * ((1 + |y|) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]
    exact le_of_eq (by ring)

/-- **Absolute convergence of the tile sum for fixed `ν`.**  Per scale, the analysis
    coefficients are `≤ K₀ 2^{-m/2} (1+|j+1/2|)^{-2}` (uniform row decay, `k07_coeff_dom`) and
    the synthesis packets are square-summable with `∑_j |ψ_j|² ≤ 2^{-m} C_ν` (`k07_half_sum`);
    `|c ψ| ≤ (|c|² + |ψ|²)/2` gives a scale sum `O(2^{-m})`. -/
theorem k12rx_tile_summable (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx)
    (o : Orientation) (ℓ : ℤ) (h : SchwartzMap Plane ℂ) (N₀ y0 y1 : ℝ) (ν : ℤ) :
    Summable (fun mj : k12rxMset κ × ℤ ↦
      ‖coeff (k12rxRow β o ℓ h N₀ y0 mj.1)
          (halfFrameAnalysis (pow2 mj.1) (k12rxXi κ mj.1 ⌊pow2 mj.1 * N₀⌋) b₀ mj.2) *
        halfFrameSynthesis (pow2 mj.1) (k12rxXi κ mj.1 ⌊pow2 mj.1 * N₀⌋) b₀
          (k12rxMode β χ₀ ρ κ mj.1 ν) mj.2 y1‖) := by
  obtain ⟨B, hB0, hB⟩ := k11e_beta_bdd hβ
  obtain ⟨D, hD0, hD⟩ := k12rx_Fbound (k12rxResc o ℓ h) (1 + B) (by linarith)
  obtain ⟨E, hE0, hE⟩ := k12rx_coeff_dom hb
  obtain ⟨Cβ, hCβ⟩ := ((hb.1 0).continuous).bounded_above_of_compact_support hb.2.1
  have hCβ0 : 0 ≤ Cβ := (norm_nonneg _).trans (hCβ 0)
  obtain ⟨hs5, hd5, -⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  obtain ⟨C, hC, hCb⟩ := hd5 0 2
  set Bν := C * (1 + |(ν : ℝ)|) ^ (-((2 : ℕ) : ℤ)) with hBν
  have hBν0 : 0 ≤ Bν := by positivity
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set K0 := D * E * 4 * Iw with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hS := k07_sum_w 1
  set S := ∑' j : ℤ, (1 * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) ^ 2
  set Q := (K0 ^ 2 * S + (Bν * Cβ) ^ 2) / 2 with hQ
  -- the per-scale estimates
  have hscale : ∀ m : k12rxMset κ,
      Summable (fun j : ℤ ↦ ‖coeff (k12rxRow β o ℓ h N₀ y0 m)
          (halfFrameAnalysis (pow2 m) (k12rxXi κ m ⌊pow2 m * N₀⌋) b₀ j) *
        halfFrameSynthesis (pow2 m) (k12rxXi κ m ⌊pow2 m * N₀⌋) b₀
          (k12rxMode β χ₀ ρ κ m ν) j y1‖) ∧
      ∑' j : ℤ, ‖coeff (k12rxRow β o ℓ h N₀ y0 m)
          (halfFrameAnalysis (pow2 m) (k12rxXi κ m ⌊pow2 m * N₀⌋) b₀ j) *
        halfFrameSynthesis (pow2 m) (k12rxXi κ m ⌊pow2 m * N₀⌋) b₀
          (k12rxMode β χ₀ ρ κ m ν) j y1‖ ≤ pow2 (-(m : ℤ)) * Q := by
    intro m
    set hh := pow2 (m : ℤ) with hhdef
    have hpos : 0 < hh := pow2_pos _
    have h1 : 1 ≤ hh := by
      have : (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ (m : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (le_trans (by norm_num) m.2.1)
      simpa [hhdef, pow2] using this
    set ξ₀ := k12rxXi κ m ⌊pow2 m * N₀⌋
    set a := k12rxMode β χ₀ ρ κ m ν with ha
    set p := hh ^ (-(1/2:ℝ)) with hp
    have hp0 : 0 < p := by positivity
    have hp2 : p ^ 2 = pow2 (-(m : ℤ)) := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
      rw [Real.rpow_neg_one, hhdef]; unfold pow2; rw [zpow_neg]
    have hc2 : (1 + 1 / hh) ^ 2 ≤ 4 := by
      have : 1 / hh ≤ 1 := by rw [div_le_one hpos]; exact h1
      have : 0 ≤ 1 / hh := by positivity
      nlinarith
    -- coefficients
    have hrow : ∀ y, ‖k12rxRow β o ℓ h N₀ y0 m y‖ ≤ D * ((1 + |y|) ^ 4)⁻¹ := by
      intro y
      have e : k12rxRow β o ℓ h N₀ y0 m y = multiplier1
          (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀))
          (fun x ↦ (k12rxResc o ℓ h) (point x y)) y0 := by
        simp only [k12rxRow, horizontalMultiplier, v07_point0, v07_point1, k12rx_resc_apply]
      rw [e]
      exact hD _ (k12rx_H_bd β B hB _ _) y0 y
    have hcj : ∀ j : ℤ, ‖coeff (k12rxRow β o ℓ h N₀ y0 m) (halfFrameAnalysis hh ξ₀ b₀ j)‖ ≤
        K0 * p * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by
      intro j
      refine (hE hh ξ₀ hpos D hD0 _ hrow j).trans ?_
      have hW : 0 ≤ ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by positivity
      rw [hK0]
      have := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ D * p * E by positivity)
      calc D * p * E * (1 + 1 / hh) ^ 2 * Iw * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹
          ≤ D * p * E * 4 * Iw * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by gcongr
        _ = D * E * 4 * Iw * p * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by ring
    -- synthesis packets
    have hsa : smoothCompact a (Ioo (-1/2 : ℝ) (1/2)) :=
      ⟨(hs5 κ.1 _ _ ν).1, (hs5 κ.1 _ _ ν).2.1,
        (hs5 κ.1 _ _ ν).2.2.trans (Ioo_subset_Ioo (by norm_num) (by norm_num))⟩
    have hab : ∀ u ∈ tsupport a, b₀ u = 1 := fun u hu ↦
      hb1 u (Ioo_subset_Icc_self ((hs5 κ.1 _ _ ν).2.2 hu))
    have haB : ∀ v, ‖a v‖ ≤ Bν := fun v ↦ by
      have := hCb κ.1 (decide (Even (m : ℤ))) (k12tSep κ) ν v
      rwa [iteratedDeriv_zero] at this
    obtain ⟨hψs, hψb, -⟩ := k07_half_sum hh ξ₀ hpos hb hreal hsa hab Bν Cβ hCβ haB
      (fun _ ↦ 0) (integrable_zero _ _ _) y1
    -- the majorant
    have hmaj : ∀ j : ℤ, ‖coeff (k12rxRow β o ℓ h N₀ y0 m) (halfFrameAnalysis hh ξ₀ b₀ j) *
        halfFrameSynthesis hh ξ₀ b₀ a j y1‖ ≤
        ((K0 * p * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) ^ 2 + ‖halfFrameSynthesis hh ξ₀ b₀ a j y1‖ ^ 2) / 2 := by
      intro j
      rw [norm_mul]
      have h1 := hcj j
      have h2 := norm_nonneg (coeff (k12rxRow β o ℓ h N₀ y0 m) (halfFrameAnalysis hh ξ₀ b₀ j))
      have h3 := norm_nonneg (halfFrameSynthesis hh ξ₀ b₀ a j y1)
      nlinarith [sq_nonneg (‖coeff (k12rxRow β o ℓ h N₀ y0 m) (halfFrameAnalysis hh ξ₀ b₀ j)‖ -
        ‖halfFrameSynthesis hh ξ₀ b₀ a j y1‖)]
    have hcs : Summable (fun j : ℤ ↦ (K0 * p * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) ^ 2) := k07_sum_w _
    have hmajs := (hcs.add hψs).div_const 2
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj hmajs, ?_⟩
    refine (Summable.tsum_le_tsum hmaj (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj hmajs)
      hmajs).trans ?_
    rw [tsum_div_const, Summable.tsum_add hcs hψs]
    have e1 : ∑' j : ℤ, (K0 * p * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) ^ 2 = (K0 * p) ^ 2 * S := by
      rw [← tsum_mul_left]; congr 1; funext j; ring
    rw [e1, hQ]
    have := hψb
    rw [show (hh ^ (-(1/2:ℝ))) ^ 2 = p ^ 2 from rfl, hp2] at this
    rw [mul_pow, hp2]
    have hS0 : 0 ≤ S := tsum_nonneg fun j ↦ by positivity
    nlinarith
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun m ↦ (hscale m).1, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (fun m ↦ (hscale m).2) ((k12rx_geom κ).mul_right Q)

/-! ## The Fourier identity of the class part -/

lemma k12rx_P_props (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ (m : ℤ) (N₀ : ℝ),
      Measurable (fun ζ ↦ k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ) ∧
      ∀ ζ, ‖k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ‖ ≤ CP := by
  obtain ⟨B, hB0, hB⟩ := k11e_beta_bdd hβ
  obtain ⟨-, -, -, -, -, hAs, -⟩ := annular_cutoff_with_grid_margin.2 β hβ
  have hgp : ∀ a n m ζ, ‖((gridPartition χ₀ a n m ζ : ℝ) : ℂ)‖ ≤ 1 := by
    intro a n m ζ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold gridPartition; exact hχ.2.1 _ _ _)]
    exact le_hasSum (hχ.2.2.2 m ζ) (a, n) (fun j _ ↦ by unfold gridPartition; exact hχ.2.1 _ _ _)
  refine ⟨Real.pi * (2 * B), by positivity, fun m N₀ ↦ ⟨?_, fun ζ ↦ ?_⟩⟩
  · unfold k12mP gridPartition
    exact (((hAs 0).continuous.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp
      ((hχ.1 _ _ 0).continuous.comp (by fun_prop)))).measurable
  · unfold k12mP
    rw [norm_mul]
    have hA : ‖cutoffA β (pow2 m * (ζ - N₀))‖ ≤ Real.pi * (2 * B) := by
      unfold cutoffA
      simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_one]
      have h1 := k07_realSign_abs (pow2 m * (ζ - N₀))
      have hb1 := hB (pow2 m * (ζ - N₀) / 8192)
      have hb2 := hB (pow2 m * (ζ - N₀) / 4096)
      have h2 : ‖β (pow2 m * (ζ - N₀) / 8192) - β (pow2 m * (ζ - N₀) / 4096)‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith)
      calc Real.pi * |realSign (pow2 m * (ζ - N₀))| *
            ‖β (pow2 m * (ζ - N₀) / 8192) - β (pow2 m * (ζ - N₀) / 4096)‖
          = Real.pi * (|realSign (pow2 m * (ζ - N₀))| *
            ‖β (pow2 m * (ζ - N₀) / 8192) - β (pow2 m * (ζ - N₀) / 4096)‖) := by ring
        _ ≤ Real.pi * (1 * (2 * B)) := by
            gcongr
        _ = Real.pi * (2 * B) := by ring
    calc _ ≤ Real.pi * (2 * B) * 1 := mul_le_mul hA (hgp _ _ _ _) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _

/-- At most one class scale meets a given vertical frequency (the scales of one parity
    differ by a factor `≥ 4 > 1792/640`). -/
lemma k12rx_P_single (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (κ : k12mIdx) (N₀ ζ : ℝ) (m m' : k12rxMset κ)
    (h1 : k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ ≠ 0) (h2 : k12mP β χ₀ κ.1 κ.2.2 m' N₀ ζ ≠ 0) :
    m = m' := by
  have hA1 := k04_cutoff_supp hβ (left_ne_zero_of_mul h1)
  have hA2 := k04_cutoff_supp hβ (left_ne_zero_of_mul h2)
  rw [abs_mul, abs_of_pos (pow2_pos _)] at hA1 hA2
  have hpar : Even ((m : ℤ) - m') := by
    have := m.2.2.trans m'.2.2.symm
    rw [decide_eq_decide] at this
    exact Int.even_sub.2 this
  have key : ∀ a b : ℤ, a + 2 ≤ b → 4 * pow2 a ≤ pow2 b := by
    intro a b hab
    unfold pow2
    calc 4 * (2:ℝ) ^ a = 2 ^ (a + 2) := by rw [zpow_add₀ two_ne_zero]; norm_num; ring
      _ ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) hab
  by_contra hne
  have hne' : (m : ℤ) ≠ m' := fun h ↦ hne (Subtype.ext h)
  obtain ⟨k, hk⟩ := hpar
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have := mul_le_mul_of_nonneg_right (key m m' (by omega)) (abs_nonneg (ζ - N₀))
    linarith
  · have := mul_le_mul_of_nonneg_right (key m' m (by omega)) (abs_nonneg (ζ - N₀))
    linarith

lemma k12rx_single {ι : Type*} (u : ι → ℝ)
    (h : ∀ i j, u i ≠ 0 → u j ≠ 0 → i = j) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ i, u i ≤ C) :
    Summable u ∧ ∑' i, u i ≤ C := by
  by_cases hex : ∃ i, u i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hz : ∀ i ≠ i₀, u i = 0 := fun i hi ↦ by
      by_contra hne; exact hi (h i i₀ hne hi₀)
    exact ⟨(hasSum_single i₀ hz).summable, by rw [tsum_eq_single i₀ hz]; exact hC i₀⟩
  · push Not at hex
    have : u = 0 := funext hex
    rw [this]
    exact ⟨summable_zero, by simp [hC0]⟩

lemma k12rx_tsum_meas {ι : Type*} [Countable ι] (u : ι → Plane → ℝ) (hu : ∀ i, Measurable (u i))
    (h0 : ∀ i ξ, 0 ≤ u i ξ) (hs : ∀ ξ, Summable fun i ↦ u i ξ) :
    Measurable (fun ξ ↦ ∑' i, u i ξ) := by
  have e : (fun ξ ↦ ∑' i, u i ξ) = fun ξ ↦ (∑' i, ENNReal.ofReal (u i ξ)).toReal := by
    funext ξ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ h0 i ξ) (hs ξ),
      ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ h0 i ξ)]
  rw [e]
  exact (Measurable.tsum fun i ↦ (hu i).ennreal_ofReal).ennreal_toReal

/-- Dominated convergence over the class scales. -/
lemma k12rx_dct (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) (γ0 N₀ : ℝ) (G : Plane → ℂ) (hGi : Integrable G)
    (hGc : Continuous G) (y : Plane) (cst : ℂ) :
    HasSum (fun m : k12rxMset κ ↦ cst * ∫ ξ,
        highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
          k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1) * G ξ * character (y 0 * ξ 0 + y 1 * ξ 1))
      (∫ ξ, (∑' m : k12rxMset κ, cst *
        (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
          k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1))) * G ξ * character (y 0 * ξ 0 + y 1 * ξ 1)) := by
  obtain ⟨B, hB0, hB⟩ := k11e_beta_bdd hβ
  obtain ⟨CP, hCP0, hP⟩ := k12rx_P_props β hβ χ₀ hχ κ
  set c := ‖cst‖ * (1 + B) with hc
  have hc0 : 0 ≤ c := by positivity
  have h0c : Continuous fun ξ : Plane ↦ ξ 0 := by fun_prop
  have h1c : Continuous fun ξ : Plane ↦ ξ 1 := by fun_prop
  set bd : k12rxMset κ → Plane → ℝ :=
    fun m ξ ↦ c * ‖k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1)‖ * ‖G ξ‖ with hbd
  have hbd0 : ∀ m ξ, 0 ≤ bd m ξ := fun m ξ ↦ by positivity
  have hsing : ∀ ξ, Summable (fun m ↦ bd m ξ) ∧ ∑' m, bd m ξ ≤ c * CP * ‖G ξ‖ := fun ξ ↦
    k12rx_single (fun m ↦ bd m ξ)
      (fun i j hi hj ↦ k12rx_P_single β hβ χ₀ κ N₀ (ξ 1) i j
        (fun h ↦ hi (by simp [hbd, h])) (fun h ↦ hj (by simp [hbd, h])))
      _ (by positivity) (fun m ↦ by
        simp only [hbd]
        have := (hP m N₀).2 (ξ 1)
        have := norm_nonneg (G ξ)
        have := mul_le_mul_of_nonneg_left ((hP m N₀).2 (ξ 1)) hc0
        nlinarith)
  have hbdm : ∀ m, Measurable (bd m) := fun m ↦
    ((measurable_const.mul ((hP m N₀).1.comp h1c.measurable).norm).mul hGc.measurable.norm)
  have hHP : ∀ (m : k12rxMset κ) (ξ : Plane), ‖cst * (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
      k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1))‖ ≤ c * ‖k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1)‖ := by
    intro m ξ
    rw [norm_mul, norm_mul, hc, mul_assoc]
    gcongr
    exact k12rx_H_bd β B hB _ _ _
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence bd (fun m ↦ ?_) (fun m ↦ ae_of_all _ fun ξ ↦ ?_)
    (ae_of_all _ fun ξ ↦ (hsing ξ).1) ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (measurable_const.mul ((((k12rx_H_meas β hβ _ _).comp h0c.measurable).mul
      ((hP m N₀).1.comp h1c.measurable)).mul hGc.measurable |>.mul
      (continuous_character.comp (by fun_prop)).measurable)).aestronglyMeasurable
  · have := hHP m ξ
    calc ‖cst * (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
          k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1) * G ξ * character (y 0 * ξ 0 + y 1 * ξ 1))‖
        = ‖cst * (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
          k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1))‖ * ‖G ξ‖ := by
          rw [show cst * (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
            k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1) * G ξ * character (y 0 * ξ 0 + y 1 * ξ 1)) =
            cst * (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
            k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1)) * G ξ * character (y 0 * ξ 0 + y 1 * ξ 1) by ring]
          rw [norm_mul, norm_mul, norm_character, mul_one]
      _ ≤ bd m ξ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
  · refine Integrable.mono' ((hGi.norm.const_mul (c * CP))) ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact (k12rx_tsum_meas bd hbdm hbd0 (fun ξ ↦ (hsing ξ).1)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun m ↦ hbd0 m ξ)]
      exact (hsing ξ).2
  · have hs : Summable (fun m : k12rxMset κ ↦ cst *
        (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) γ0 (ξ 0) *
          k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1))) := by
      exact Summable.of_norm_bounded (k12rx_single (fun m : k12rxMset κ ↦ c * ‖k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1)‖)
        (fun i j hi hj ↦ k12rx_P_single β hβ χ₀ κ N₀ (ξ 1) i j
          (fun h ↦ hi (by simp [h])) (fun h ↦ hj (by simp [h]))) (c * CP) (by positivity)
        (fun m ↦ mul_le_mul_of_nonneg_left ((hP m N₀).2 (ξ 1)) hc0)).1 (fun m ↦ hHP m ξ)
    have := hs.hasSum.mul_right (G ξ * character (y 0 * ξ 0 + y 1 * ξ 1))
    convert this using 1
    · funext m; ring
    · ring

lemma k12rx_realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [k01_realSign_pos (neg_pos.2 h), k01_realSign_neg h]; norm_num
  · subst h; simp [realSign]
  · rw [k01_realSign_neg (neg_neg_iff_pos.2 h), k01_realSign_pos h]

/-- The reflected horizontal symbol (`β` even). -/
lemma k12rx_H_refl (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (s σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (T D u : ℝ) :
    highHilbertSymbol (fun v ↦ β (v / 32)) s 0 ((σ * u - T) / D) =
      (σ : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) s (σ * T / D) (u / D) := by
  unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
  beta_reduce
  rcases hσ with rfl | rfl
  · rw [show (1 * u - T) / D - 0 = u / D - 1 * T / D by ring]; push_cast; ring
  · rw [show (-1 * u - T) / D - 0 = -(u / D - -1 * T / D) by ring, k12rx_realSign_neg,
      show s * -(u / D - -1 * T / D) / 32 = -(s * (u / D - -1 * T / D) / 32) by ring, hβ.2.1]
    push_cast; ring

lemma k12rx_sig_cases (κ : k12mIdx) : k12rSig κ = 1 ∨ k12rSig κ = -1 := by
  unfold k12rSig; split_ifs <;> simp

lemma k12rx_sgn (κ : k12mIdx) : k12dSgn (!decide (0 < k12tSep κ)) = k12rSig κ := by
  by_cases hc : 0 < k12tSep κ <;> simp [k12dSgn, k12rSig, hc]

lemma k12rx_ori_e0 (e₀ e₁ : ℕ) (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (pos : Bool) :
    (k12tOri e₀ pos).e₀ = (e₀ : ℤ) := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases pos <;> norm_num [k12tOri]

lemma k12rx_pow2_two (ℓ : ℤ) : pow2 ((2 : ℕ) * ℓ) = pow2 ℓ ^ 2 := by
  unfold pow2
  rw [show ((2 : ℕ) : ℤ) * ℓ = ℓ * 2 by push_cast; ring, zpow_mul]
  norm_cast

/-- The horizontal modulation of the orientation: `γ(N₀) = σ t^{e₀}/2^{e₀ℓ}`. -/
lemma k12rx_gamma (e₀ e₁ : ℕ) (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (κ : k12mIdx)
    (t : ℝ) (ht : 0 < t) :
    (k12tOri e₀ (decide (0 < k12tSep κ))).γ (k12mN e₁ t) =
      k12rSig κ * t ^ e₀ / pow2 ((e₀ : ℤ) * bandIndex t) := by
  have hp := pow2_pos (bandIndex t)
  have hs : Real.sqrt (t ^ 2 / pow2 ((2 : ℕ) * bandIndex t)) = t / pow2 (bandIndex t) := by
    rw [k12rx_pow2_two, ← div_pow]
    exact Real.sqrt_sq (by positivity)
  have hsq : (t / pow2 (1 * bandIndex t)) ^ 2 = t ^ 2 / pow2 ((2 : ℕ) * bandIndex t) := by
    rw [k12rx_pow2_two, one_mul, div_pow]
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hc : 0 < k12tSep κ <;>
    simp only [k12tOri, k12rSig, hc, k12mN, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
  · push_cast at hs ⊢; rw [hs]; simp
  · push_cast at hs ⊢; rw [hs]; ring_nf
  · push_cast at hsq ⊢; rw [pow_one, hsq]; ring
  · push_cast at hsq ⊢; rw [pow_one, hsq]; ring

lemma k12rx_band_one (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (κ : k12mIdx) (m : ℤ) (hm : 13 ≤ m) (N₀ ζ : ℝ) (hN1 : 1 ≤ N₀) (hN4 : N₀ ≤ 4)
    (hP : k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ ≠ 0) : k12tBand ζ = 1 := by
  have hA := (k04_cutoff_supp hβ (left_ne_zero_of_mul hP)).2
  rw [abs_mul, abs_of_pos (pow2_pos _)] at hA
  have hm8 : (8192 : ℝ) ≤ pow2 m := by
    have : (2 : ℝ) ^ (13 : ℤ) ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hm
    unfold pow2; norm_num at this ⊢; exact this
  have h1 : |ζ - N₀| * 8192 ≤ 1792 := by nlinarith [abs_nonneg (ζ - N₀)]
  obtain ⟨hl, hr⟩ := abs_le.1 (show |ζ - N₀| ≤ 1792 / 8192 by
    rw [le_div_iff₀ (by norm_num)]; exact h1)
  unfold k12tBand
  rw [k12tBump.one_of_mem_closedBall]
  · simp
  · rw [Real.closedBall_eq_Icc]
    show ζ ∈ Icc (11/4 - 2 : ℝ) (11/4 + 2)
    constructor <;> linarith

/-- **Symbol identity**: the rescaled tile symbol times the band cutoff is the class symbol
    at the reflected frequency. -/
lemma k12rx_symbol (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (κ : k12mIdx)
    (t : ℝ) (ht : 0 < t) (η : Plane) :
    (∑' m : k12rxMset κ, (k12rSig κ : ℂ) / (4 * Real.pi) *
      (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m)
          ((k12tOri e₀ (decide (0 < k12tSep κ))).γ (k12mN e₁ t))
          (pow2 (-((e₀ : ℤ) * bandIndex t)) * η 0) *
        k12mP β χ₀ κ.1 κ.2.2 m (k12mN e₁ t) (pow2 (-((e₁ : ℤ) * bandIndex t)) * η 1))) *
      k12tBand (pow2 (-((e₁ : ℤ) * bandIndex t)) * η 1) =
    k12mSym β χ₀ e₀ e₁ κ t (k12dRefl (!decide (0 < k12tSep κ)) false η) := by
  have he1 : e₁ ≠ 0 := by rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have h4 : (2 : ℝ) ^ e₁ ≤ 4 := by rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> subst h <;> norm_num
  obtain ⟨hN1, hN2⟩ := k12t_N_bounds e₁ he1 t ht
  rw [← tsum_mul_right]
  unfold k12mSym
  set g : k12rxMset κ → ℕ := fun m ↦ ((m : ℤ) - 13).toNat with hg
  have hginj : Function.Injective g := by
    intro a b h
    simp only [hg] at h
    apply Subtype.ext
    have := a.2.1; have := b.2.1
    omega
  set T : ℕ → ℂ := fun k ↦ if decide (Even ((k : ℤ) + 13)) = κ.2.1 then
      k12mP β χ₀ κ.1 κ.2.2 ((k : ℤ) + 13) (k12mN e₁ t)
        ((k12dRefl (!decide (0 < k12tSep κ)) false η) 1 / pow2 ((e₁ : ℤ) * bandIndex t)) *
      (-(Real.pi : ℂ) * highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 ((k : ℤ) + 13)) 0
        (k12dV e₀ t ((k12dRefl (!decide (0 < k12tSep κ)) false η) 0)))
      else 0 with hT
  have hsupp : Function.support T ⊆ Set.range g := by
    intro k hk
    rw [Function.mem_support] at hk
    by_cases hc : decide (Even ((k : ℤ) + 13)) = κ.2.1
    · refine ⟨⟨(k : ℤ) + 13, by omega, hc⟩, ?_⟩
      simp only [hg]; omega
    · exact absurd (by simp only [hT, hc, ite_false]) hk
  show _ = 1 / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ∑' k, T k
  rw [← hginj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  obtain ⟨m, hm1, hm2⟩ := m
  have hk : (((m - 13).toNat : ℕ) : ℤ) + 13 = m := by omega
  simp only [hT, hg, hk, hm2, ite_true]
  rw [k12dRefl_apply0, k12dRefl_apply1, k12rx_sgn]
  simp only [k12dSgn, Bool.false_eq_true, ite_false, one_mul]
  have hb : η 1 / pow2 ((e₁ : ℤ) * bandIndex t) = pow2 (-((e₁ : ℤ) * bandIndex t)) * η 1 := by
    unfold pow2; rw [zpow_neg]; ring
  rw [hb]
  by_cases hP : k12mP β χ₀ κ.1 κ.2.2 m (k12mN e₁ t) (pow2 (-((e₁ : ℤ) * bandIndex t)) * η 1) = 0
  · rw [hP]; ring
  rw [k12rx_band_one β hβ χ₀ κ m hm1 _ _ hN1 (by linarith) hP]
  unfold k12dV
  rw [k12rx_H_refl β hβ _ _ (k12rx_sig_cases κ), ← k12rx_gamma e₀ e₁ he κ t ht]
  have hη : η 0 / pow2 ((e₀ : ℤ) * bandIndex t) = pow2 (-((e₀ : ℤ) * bandIndex t)) * η 0 := by
    unfold pow2; rw [zpow_neg]; ring
  rw [hη]
  have hI : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hI]
  field_simp

lemma k12rx_dot (e₀ e₁ ℓ : ℤ) (x ξ : Plane) :
    (anisoDilation e₀ e₁ ℓ x) 0 * ξ 0 + (anisoDilation e₀ e₁ ℓ x) 1 * ξ 1 =
      x 0 * (anisoDilation e₀ e₁ ℓ ξ) 0 + x 1 * (anisoDilation e₀ e₁ ℓ ξ) 1 := by
  simp only [anisoDilation, v07_point0, v07_point1]; ring

lemma k12rx_cov (e₀ e₁ ℓ : ℤ) (F : Plane → ℂ) :
    ∫ ξ, F (anisoDilation e₀ e₁ ℓ ξ) = ((k15cJac e₀ e₁ ℓ)⁻¹ : ℝ) • ∫ η, F η := by
  have h := integral_map_equiv (k15cE e₀ e₁ ℓ) F (μ := volume)
  rw [k15c_map, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (k15c_jac_pos _ _ _).le)] at h
  exact h.symm

lemma k12rx_fourier_resc (e₀ e₁ ℓ : ℤ) (h : Plane → ℂ) (ξ : Plane) :
    fourier2 (fun u ↦ h (anisoDilation e₀ e₁ (-ℓ) u)) ξ =
      (k15cJac e₀ e₁ ℓ : ℂ) * fourier2 h (anisoDilation e₀ e₁ ℓ ξ) := by
  unfold fourier2
  have h1 := k12rx_cov e₀ e₁ ℓ
    (fun u ↦ h (anisoDilation e₀ e₁ (-ℓ) u) * character (-(u 0 * ξ 0 + u 1 * ξ 1)))
  have hJ := (k15c_jac_pos e₀ e₁ ℓ).ne'
  calc ∫ u, h (anisoDilation e₀ e₁ (-ℓ) u) * character (-(u 0 * ξ 0 + u 1 * ξ 1))
      = (k15cJac e₀ e₁ ℓ : ℂ) * ∫ w, h (anisoDilation e₀ e₁ (-ℓ) (anisoDilation e₀ e₁ ℓ w)) *
          character (-((anisoDilation e₀ e₁ ℓ w) 0 * ξ 0 + (anisoDilation e₀ e₁ ℓ w) 1 * ξ 1)) := by
        rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hJ,
          Complex.ofReal_one, one_mul]
    _ = _ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        simp only [k15c_aniso_cancel, k12rx_dot]

/-- **The Fourier identity of the class part.** -/
theorem k12rx_fourier (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) (f f' : SchwartzMap Plane ℂ)
    (hf' : ∀ x, f' x = f (k12dRefl (!decide (0 < k12tSep κ)) false x))
    (ℓ : ℤ) (g : SchwartzMap Plane ℂ) (hg : k12mcBand k12tBand (e₁ : ℤ) ℓ f' g)
    (t : ℝ) (ht : 0 < t) (hℓ : ℓ = bandIndex t)
    (o : Orientation) (ho : o = k12tOri e₀ (decide (0 < k12tSep κ)))
    (N₀ : ℝ) (hN₀ : N₀ = pow2 (-(o.e₁ * ℓ)) * t ^ e₁) (x y : Plane)
    (hy : y = anisoDilation o.e₀ o.e₁ ℓ x) :
    HasSum (fun m : k12rxMset κ ↦ ((k12rSig κ : ℂ) / (4 * Real.pi)) *
        multiplier1 (fun ζ ↦ k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ) (k12rxRow β o ℓ g N₀ (y 0) m) (y 1))
      (k12mCls β χ₀ e₀ e₁ κ t f (k12dRefl (!decide (0 < k12tSep κ)) false x)) := by
  obtain ⟨hoe1, -⟩ := k12r_ori_e e₀ e₁ he (decide (0 < k12tSep κ))
  have hoe0 := k12rx_ori_e0 e₀ e₁ he (decide (0 < k12tSep κ))
  have hoe0' : o.e₀ = e₀ := ho ▸ hoe0
  have hoe1' : o.e₁ = e₁ := ho ▸ hoe1
  obtain ⟨CP, -, hP⟩ := k12rx_P_props β hβ χ₀ hχ κ
  have hN₀k : N₀ = k12mN e₁ t := by
    rw [hN₀, ho, hoe1, hℓ]; simp only [k12mN, pow2, zpow_neg]; ring
  -- the iterated multipliers as plane integrals
  have hit : ∀ m : k12rxMset κ, multiplier1 (fun ζ ↦ k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ)
      (k12rxRow β o ℓ g N₀ (y 0) m) (y 1) =
      ∫ ξ, highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀) (ξ 0) *
        k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1) * fourier2 (k12rxResc o ℓ g) ξ *
        character (y 0 * ξ 0 + y 1 * ξ 1) := fun m ↦
    k12rx_iter β hβ o ℓ g N₀ (y 0) m _ (hP m N₀).1 CP (hP m N₀).2 (y 1)
  simp_rw [hit]
  have hD := k12rx_dct β hβ χ₀ hχ κ (o.γ N₀) N₀ (fourier2 (k12rxResc o ℓ g))
    (k02_k11_fourier2_int _) (k02_k11_fourier2_cont _) y ((k12rSig κ : ℂ) / (4 * Real.pi))
  convert hD using 1
  -- the identity of the limit
  set S : Plane → ℂ := fun ξ ↦ ∑' m : k12rxMset κ, (k12rSig κ : ℂ) / (4 * Real.pi) *
    (highHilbertSymbol (fun v ↦ β (v / 32)) (pow2 m) (o.γ N₀) (ξ 0) *
      k12mP β χ₀ κ.1 κ.2.2 m N₀ (ξ 1)) with hS
  set L := k12dRefl (!decide (0 < k12tSep κ)) false with hL
  have hsym : ∀ η, S (anisoDilation o.e₀ o.e₁ (-ℓ) η) * k12tBand (pow2 (-((e₁ : ℤ) * ℓ)) * η 1) =
      k12mSym β χ₀ e₀ e₁ κ t (L η) := by
    intro η
    have := k12rx_symbol β hβ e₀ e₁ he χ₀ κ t ht η
    rw [← hℓ, ← hN₀k, ← ho] at this
    rw [← this, hS]
    simp only [anisoDilation, v07_point0, v07_point1, hoe0', hoe1', mul_neg]
  have hf'L : (⇑f' : Plane → ℂ) = fun z ↦ f (L z) := funext hf'
  have hJ := (k15c_jac_pos o.e₀ o.e₁ ℓ).ne'
  symm
  calc ∫ ξ, S ξ * fourier2 (k12rxResc o ℓ g) ξ * character (y 0 * ξ 0 + y 1 * ξ 1)
      = ∫ ξ, (k15cJac o.e₀ o.e₁ ℓ : ℂ) * (fun η ↦ S (anisoDilation o.e₀ o.e₁ (-ℓ) η) *
          fourier2 g η * character (x 0 * η 0 + x 1 * η 1)) (anisoDilation o.e₀ o.e₁ ℓ ξ) := by
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        simp only [k12rx_resc_coe, k12rx_fourier_resc, k15c_aniso_cancel, hy, k12rx_dot]
        ring
    _ = ∫ η, S (anisoDilation o.e₀ o.e₁ (-ℓ) η) * fourier2 g η *
          character (x 0 * η 0 + x 1 * η 1) := by
        rw [integral_const_mul, k12rx_cov _ _ _ (fun η ↦ S (anisoDilation o.e₀ o.e₁ (-ℓ) η) *
          fourier2 g η * character (x 0 * η 0 + x 1 * η 1)), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hJ, Complex.ofReal_one, one_mul]
    _ = ∫ η, k12mSym β χ₀ e₀ e₁ κ t (L η) * fourier2 (fun z ↦ f (L z)) η *
          character (x 0 * η 0 + x 1 * η 1) := by
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        simp only
        rw [hg η, ← hf'L, ← hsym η]
        ring
    _ = k12mCls β χ₀ e₀ e₁ κ t f (L x) := by
        rw [k12d_transport_integral L (fun η ↦ k12mSym β χ₀ e₀ e₁ κ t (L η)) f x]
        unfold k12mCls
        simp only [LinearIsometryEquiv.apply_symm_apply]

/-- **(i) Pointwise mode/packet expansion.**  With the band selector `band` (so that
    `ell (band x)` is the band of `τ(Lx)`) and the vertical selector `N x = τ(Lx)^{e₁}`, the
    class part of `f` at `τ(Lx)`, evaluated at `Lx`, is `∑_ν w_ν ∑_s M_{ν,s}(x)` (every tile
    sum `M_{ν,s}(x)` absolutely convergent).  Proof: the band piece `fi (band x)` can be
    replaced by `f'`; rescaling by `anisoDilation` reduces to the unit band; the
    class symbol is `1/(4π) ∑_{m} A(2^m(ζ-N)) χ_{a,b-d,m}(ζ) H_{2^m}(γ(N), ·)` (only
    `b = ⌊2^m N⌋` is selected by `N ∈ ω`); `selector_cell_fourier_modes` expands `A χ` in the
    modes `ν` with phase `e(ν(2^m N - b - 1/2)/2)` (the phase of `genFiniteModelMode`), and
    `constructed_frequency_local_packet_frame` expands each mode
    multiplier in the packets `j`; the reflection `L` (for `c < 0`) turns the horizontal
    symbol of `f` into `-1` times that of `γ = -√·` (resp. `-(·)²`) on `f'`; the sums over
    `m`, `j`, `ν` are absolutely convergent (`2^{-m}` per scale, rapid decay in `ν`). -/
theorem k12r_expansion (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx)
    (f f' : SchwartzMap Plane ℂ)
    (hf' : ∀ x, f' x = f (k12dRefl (!decide (0 < k12tSep κ)) false x))
    (T : Finset ℚ) (hT : ∀ t ∈ T, 0 < t) {n : ℕ} (ell : Fin n → ℤ)
    (fi : Fin n → SchwartzMap Plane ℂ) (hfi : ∀ i, k12mcBand k12tBand (e₁ : ℤ) (ell i) f' (fi i))
    (τ : Plane → ℚ) (hτT : ∀ x, τ x ∈ T) (band : Plane → Fin n)
    (hband : ∀ x, ell (band x) = bandIndex (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ))
    (N : Plane → ℝ) (hN : ∀ x, N x = (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ) ^ e₁)
    (x : Plane) :
    HasSum (fun ν ↦ (k12rW ν : ℂ) * ∑ s : Fin 3, k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s x)
      (k12mCls β χ₀ e₀ e₁ κ (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ) f
        (k12dRefl (!decide (0 < k12tSep κ)) false x)) := by
  have he1 : e₁ ≠ 0 := by rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have h4 : (2 : ℝ) ^ e₁ ≤ 4 := by rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> subst h <;> norm_num
  obtain ⟨hoe1, -⟩ := k12r_ori_e e₀ e₁ he (decide (0 < k12tSep κ))
  obtain ⟨t, htdef⟩ : ∃ t : ℝ,
      ((τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℚ) : ℝ) = t := ⟨_, rfl⟩
  have ht : 0 < t := by rw [← htdef]; exact_mod_cast hT _ (hτT _)
  have hbx : ell (band x) = bandIndex t := by rw [hband x, htdef]
  have hNx : N x = t ^ e₁ := by rw [hN x, htdef]
  rw [htdef]
  obtain ⟨o, ho⟩ : ∃ o, o = k12tOri e₀ (decide (0 < k12tSep κ)) := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = pow2 (-(o.e₁ * ell (band x))) * N x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = anisoDilation o.e₀ o.e₁ (ell (band x)) x := ⟨_, rfl⟩
  have hN₀k : N₀ = k12mN e₁ t := by
    rw [hN₀, ho, hoe1, hbx, hNx]; simp only [k12mN, pow2, zpow_neg]; ring
  obtain ⟨hN1, hN2⟩ := k12t_N_bounds e₁ he1 t ht
  rw [← hN₀k] at hN1 hN2
  -- the upper cells
  have hbm : ∀ m ∈ k12rxMset κ, pow2 m ≤ ((⌊pow2 m * N₀⌋ : ℤ) : ℝ) ∧
      ((⌊pow2 m * N₀⌋ : ℤ) : ℝ) + 1 ≤ 4 * pow2 m := by
    intro m hm
    have h0 : 0 ≤ m := by have := hm.1; omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hp : pow2 (k : ℤ) = ((2 ^ k : ℤ) : ℝ) := by unfold pow2; push_cast; rw [zpow_natCast]
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    rw [hp]
    constructor
    · have : (2 ^ k : ℤ) ≤ ⌊((2 ^ k : ℤ) : ℝ) * N₀⌋ :=
        Int.le_floor.2 (by push_cast; nlinarith)
      exact_mod_cast this
    · have : ⌊((2 ^ k : ℤ) : ℝ) * N₀⌋ < 4 * 2 ^ k :=
        Int.floor_lt.2 (by push_cast; nlinarith)
      have := Int.add_one_le_iff.2 this
      exact_mod_cast this
  -- mode expansion and packet frame
  obtain ⟨hs5, hd5, -⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  have hK6 := fun e : Bool ↦ constructed_frequency_local_packet_frame b₀ hb hreal hb1
    (fun ν ↦ selectorMode β (χ₀ κ.1 e) ρ (k12tSep κ) ν) (fun ν ↦ hs5 _ _ _ ν)
    (fun r L ↦ by
      obtain ⟨C, hC, h⟩ := hd5 r L
      exact ⟨C, hC, fun ν v ↦ h _ _ _ ν v⟩)
  have hφ : ∀ (m b j ν : ℤ), ∃ φ : SchwartzMap ℝ ℂ,
      ⇑φ = halfFrameAnalysis (pow2 m) (k12rxXi κ m b) b₀ j := by
    intro m b j ν
    obtain ⟨A, -, -, hex, -⟩ := hK6 (decide (Even m))
    obtain ⟨φ, ψ, h1, -⟩ := hex m (k12rxXi κ m b) ν j
    exact ⟨φ, h1⟩
  have hψ : ∀ (m b j ν : ℤ), ∃ ψ : SchwartzMap ℝ ℂ,
      ⇑ψ = halfFrameSynthesis (pow2 m) (k12rxXi κ m b) b₀ (k12rxMode β χ₀ ρ κ m ν) j := by
    intro m b j ν
    obtain ⟨A, -, -, hex, -⟩ := hK6 (decide (Even m))
    obtain ⟨φ, ψ, -, h2⟩ := hex m (k12rxXi κ m b) ν j
    exact ⟨ψ, h2⟩
  -- the mode/scale terms
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ → k12rxMset κ → ℂ, ∀ ν m, Z ν m =
      character ((ν : ℝ) * (pow2 m * N₀ - ⌊pow2 m * N₀⌋ - 1/2) / 2) *
        multiplier1 (fun ζ ↦ k12rxMode β χ₀ ρ κ m ν
          (pow2 m * (ζ - k12rxXi κ m ⌊pow2 m * N₀⌋)))
          (k12rxRow β o (ell (band x)) (fi (band x)) N₀ (y 0) m) (y 1) :=
    ⟨fun _ _ ↦ _, fun _ _ ↦ rfl⟩
  -- per mode: the subfamily tile sums
  have hred : ∀ ν : ℤ, ∑ s : Fin 3, k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s x =
      ∑' m : k12rxMset κ, k12rConst κ ν * Z ν m := by
    intro ν
    obtain ⟨X, hX⟩ : ∃ X : k12rxMset κ × ℤ → ℂ, ∀ mj, X mj =
        character ((ν : ℝ) * (pow2 mj.1 * N₀ - ⌊pow2 mj.1 * N₀⌋ - 1/2) / 2) *
          (coeff (k12rxRow β o (ell (band x)) (fi (band x)) N₀ (y 0) mj.1)
              (halfFrameAnalysis (pow2 mj.1) (k12rxXi κ mj.1 ⌊pow2 mj.1 * N₀⌋) b₀ mj.2) *
            (k12rConst κ ν * halfFrameSynthesis (pow2 mj.1) (k12rxXi κ mj.1 ⌊pow2 mj.1 * N₀⌋)
              b₀ (k12rxMode β χ₀ ρ κ mj.1 ν) mj.2 (y 1))) := ⟨fun _ ↦ _, fun _ ↦ rfl⟩
    have hterm := fun m b j ↦ k12rx_term β e₀ χ₀ ρ b₀ κ ell fi band N ν m b j x
      (hφ m b j ν) (hψ m b j ν) o ho N₀ hN₀ y hy
    have hXs : Summable X := by
      refine Summable.of_norm_bounded ((k12rx_tile_summable β hβ χ₀ hχ ρ hρ hρ1 b₀ hb hreal hb1
        κ o (ell (band x)) (fi (band x)) N₀ (y 0) (y 1) ν).mul_left ‖k12rConst κ ν‖)
        fun mj ↦ le_of_eq ?_
      rw [hX, norm_mul, norm_mul, norm_mul, norm_mul, norm_character]; ring
    obtain ⟨-, hre⟩ := k12rx_reindex κ (fun p ↦ k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x)
      (fun m ↦ ⌊pow2 m * N₀⌋)
      (fun m b j h ↦ by
        by_contra hb
        rw [hterm, ite_eq_right hb] at h
        exact h rfl) hbm
      (by
        refine hXs.congr fun mj ↦ ?_
        rw [hterm, ite_eq_left rfl, hX])
    unfold k12rMode
    rw [hre]
    have hXe : (fun mj : k12rxMset κ × ℤ ↦ k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν
        (k12rTile (k12tSep κ) mj.1 ⌊pow2 mj.1 * N₀⌋ mj.2) x) = X := by
      funext mj; rw [hterm, ite_eq_left rfl, hX]
    rw [hXe]
    have hfib : ∀ m : k12rxMset κ, HasSum (fun j ↦ X (m, j)) (k12rConst κ ν * Z ν m) := by
      intro m
      obtain ⟨F, hF⟩ := k12rx_row_schwartz β hβ o (ell (band x)) (fi (band x)) N₀ (y 0) m
      obtain ⟨A, -, -, -, hrep⟩ := hK6 (decide (Even (m : ℤ)))
      have h := (hrep m (k12rxXi κ m ⌊pow2 m * N₀⌋) ν F (y 1)).mul_left
        (character ((ν : ℝ) * (pow2 m * N₀ - ⌊pow2 m * N₀⌋ - 1/2) / 2) * k12rConst κ ν)
      rw [hF] at h
      convert h using 1
      · funext j; rw [hX]; unfold k12rxMode; ring
      · rw [hZ]; unfold k12rxMode; ring
    rw [hXs.tsum_prod' (fun m ↦ (hfib m).summable)]
    exact tsum_congr fun m ↦ (hfib m).tsum_eq
  -- the weights cancel the synthesis normalization
  have hw : ∀ ν : ℤ, (k12rW ν : ℂ) * k12rConst κ ν = (k12rSig κ : ℂ) / (4 * Real.pi) := by
    intro ν
    have hr : k12rW ν * ((1 + |(ν : ℝ)|) ^ 3 / (4 * Real.pi)) = 1 / (4 * Real.pi) := by
      unfold k12rW
      have : (0 : ℝ) < 1 + |(ν : ℝ)| := by positivity
      field_simp
    calc (k12rW ν : ℂ) * k12rConst κ ν
        = (k12rSig κ : ℂ) * ((k12rW ν * ((1 + |(ν : ℝ)|) ^ 3 / (4 * Real.pi)) : ℝ) : ℂ) := by
          unfold k12rConst; push_cast; ring
      _ = (k12rSig κ : ℂ) / (4 * Real.pi) := by rw [hr]; push_cast; ring
  have hfun : (fun ν ↦ (k12rW ν : ℂ) * ∑ s : Fin 3, k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s x)
      = fun ν ↦ (k12rSig κ : ℂ) / (4 * Real.pi) * ∑' m : k12rxMset κ, Z ν m := by
    funext ν
    rw [hred ν, tsum_mul_left, ← mul_assoc, hw]
  -- the double sum over modes and scales
  have hZs : Summable (fun νm : ℤ × k12rxMset κ ↦ Z νm.1 νm.2) := by
    refine Summable.of_norm_bounded (k12rx_mode_summable β hβ χ₀ hχ ρ hρ hρ1 κ o (ell (band x))
      (fi (band x)) N₀ (y 0) (y 1)) fun νm ↦ le_of_eq ?_
    rw [hZ, norm_mul, norm_character, one_mul]
  have hmodes : ∀ m : k12rxMset κ, HasSum (fun ν ↦ Z ν m)
      (multiplier1 (fun ζ ↦ k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ)
        (k12rxRow β o (ell (band x)) (fi (band x)) N₀ (y 0) m) (y 1)) := by
    intro m
    obtain ⟨F, hF⟩ := k12rx_row_schwartz β hβ o (ell (band x)) (fi (band x)) N₀ (y 0) m
    have h := k12rx_modes β hβ χ₀ hχ ρ hρ hρ1 κ m m.2.2 N₀ F (y 1)
    rw [hF] at h
    convert h using 1
    funext ν; rw [hZ]
  have hS : HasSum (fun ν ↦ ∑' m : k12rxMset κ, Z ν m)
      (∑' m : k12rxMset κ, multiplier1 (fun ζ ↦ k12mP β χ₀ κ.1 κ.2.2 m N₀ ζ)
        (k12rxRow β o (ell (band x)) (fi (band x)) N₀ (y 0) m) (y 1)) := by
    have h1 := hZs.hasSum.prod_fiberwise (fun ν ↦ (hZs.prod_factor ν).hasSum)
    convert h1 using 1
    rw [hZs.tsum_prod' (fun ν ↦ hZs.prod_factor ν)]
    rw [← Summable.tsum_comm' (f := Z) hZs (fun ν ↦ hZs.prod_factor ν)
      (fun m ↦ by simpa using hZs.prod_symm.prod_factor m)]
    exact tsum_congr fun m ↦ (hmodes m).tsum_eq.symm
  have hF5 := k12rx_fourier β hβ e₀ e₁ he χ₀ hχ κ f f' hf' (ell (band x)) (fi (band x))
    (hfi (band x)) t ht hbx o ho N₀ (by rw [hN₀, hNx]) x y hy
  rw [hfun, ← hF5.tsum_eq, tsum_mul_left]
  exact hS.mul_left _

lemma k12rb_W_summable : Summable (fun j : ℤ ↦ ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) := by
  have hn := k07_sum_nat
  have key : ∀ (n : ℕ) (X : ℝ), ((n:ℝ) + 1) / 2 ≤ X → (X ^ 2)⁻¹ ≤ 4 * (((n:ℝ) + 1) ^ 2)⁻¹ := by
    intro n X hX
    have h0 : 0 < ((n:ℝ) + 1) / 2 := by positivity
    have h1 : (((n:ℝ) + 1) / 2) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h0.le hX 2
    calc (X ^ 2)⁻¹ ≤ ((((n:ℝ) + 1) / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 4 * (((n:ℝ) + 1) ^ 2)⁻¹ := by rw [div_pow, inv_div]; ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (hn.mul_left 4).of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ key n _ ?_)
    push_cast
    have := le_abs_self ((n:ℝ) + 1/2)
    linarith
  · refine (hn.mul_left 4).of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ key n _ ?_)
    push_cast
    have := neg_le_abs (-(n:ℝ) + 1/2)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

lemma k12rb_S_summable : Summable (fun m : ℤ ↦ if 13 ≤ m then (pow2 m)⁻¹ else 0) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
      (fun n ↦ ?_) (fun n ↦ ?_)
    · split_ifs
      · exact inv_nonneg.2 (pow2_pos _).le
      · exact le_rfl
    · split_ifs
      · rw [pow2, zpow_natCast, one_div, inv_pow]
      · positivity
  · refine summable_zero.congr fun n ↦ ?_
    simp only [show ¬ (13 ≤ -(n:ℤ)) by omega, ↓reduceIte]

/-! ### Abstract domination / tail lemma -/

lemma k12rb_tail {ι α : Type*} (F : ι → ℂ) (π : ι → α) (g : α → ℝ) (hg0 : ∀ a, 0 ≤ g a)
    (hg : Summable g) (hinj : ∀ i i', F i ≠ 0 → F i' ≠ 0 → π i = π i' → i = i')
    (hF : ∀ i, ‖F i‖ ≤ g (π i)) (B : Set α) :
    Summable (fun i ↦ ‖if π i ∈ B then 0 else F i‖) ∧
      ∑' i, ‖if π i ∈ B then 0 else F i‖ ≤ ∑' a, (if a ∈ B then 0 else g a) := by
  set gB : α → ℝ := fun a ↦ if a ∈ B then 0 else g a with hgB
  have hgB0 : ∀ a, 0 ≤ gB a := fun a ↦ by
    simp only [hgB]; split_ifs
    · exact le_rfl
    · exact hg0 a
  have hgBs : Summable gB := hg.of_nonneg_of_le hgB0 (fun a ↦ by
    simp only [hgB]; split_ifs
    · exact hg0 a
    · exact le_rfl)
  set G : ι → ℂ := fun i ↦ if π i ∈ B then 0 else F i with hG
  have hGb : ∀ i, ‖G i‖ ≤ gB (π i) := fun i ↦ by
    simp only [hG, hgB]; split_ifs
    · simp
    · exact hF i
  have hGF : ∀ i, G i ≠ 0 → F i ≠ 0 := fun i h h0 ↦ by
    apply h; simp only [hG, h0]; split_ifs <;> rfl
  have hsum : ∀ u : Finset ι, ∑ i ∈ u, ‖G i‖ ≤ ∑' a, gB a := by
    intro u
    have h1 : ∑ i ∈ u.filter (fun i ↦ G i ≠ 0), ‖G i‖ = ∑ i ∈ u, ‖G i‖ :=
      Finset.sum_filter_of_ne (fun i _ hi h0 ↦ hi (by rw [h0, norm_zero]))
    have h2 : ∑ i ∈ u.filter (fun i ↦ G i ≠ 0), ‖G i‖ ≤
        ∑ i ∈ u.filter (fun i ↦ G i ≠ 0), gB (π i) := Finset.sum_le_sum fun i _ ↦ hGb i
    have h3 : ∑ a ∈ (u.filter (fun i ↦ G i ≠ 0)).image π, gB a =
        ∑ i ∈ u.filter (fun i ↦ G i ≠ 0), gB (π i) := by
      rw [Finset.sum_image]
      intro i hi i' hi' he
      exact hinj i i' (hGF i (Finset.mem_filter.1 hi).2) (hGF i' (Finset.mem_filter.1 hi').2) he
    have h4 : ∑ a ∈ (u.filter (fun i ↦ G i ≠ 0)).image π, gB a ≤ ∑' a, gB a :=
      hgBs.sum_le_tsum _ (fun a _ ↦ hgB0 a)
    linarith
  have hs : Summable (fun i ↦ ‖G i‖) := summable_of_sum_le (fun i ↦ norm_nonneg _) hsum
  exact ⟨hs, Real.tsum_le_of_sum_le (fun i ↦ norm_nonneg _) hsum⟩

/-! ### Packet estimates with explicit scale dependence -/

lemma k12rb_sch (F : ℝ → ℂ) : ⇑(k12rSch F) = F ∨ ⇑(k12rSch F) = 0 := by
  unfold k12rSch
  split_ifs with h
  · exact Or.inl h.choose_spec
  · exact Or.inr (by simp)

/-- Synthesis packet sup bound `h^{-1/2} ‖a‖_∞ (5/4) π`. -/
lemma k12rb_synth {b₀ : ℝ → ℂ} (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)))
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) {a : ℝ → ℂ}
    (ha : smoothCompact a (Ioo (-5/12 : ℝ) (5/12))) (Ma : ℝ) (hMa : ∀ v, ‖a v‖ ≤ Ma)
    {h : ℝ} (hh : 0 < h) (ξ : ℝ) (j : ℤ) (x : ℝ) :
    ‖halfFrameSynthesis h ξ b₀ a j x‖ ≤ h ^ (-(1/2 : ℝ)) * (Ma * (5/4) * Real.pi) := by
  have hab : ∀ u ∈ tsupport a, b₀ u = 1 := fun u hu ↦ hb1 u (Ioo_subset_Icc_self (ha.2.2 hu))
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0)
  have hpt : ∀ v, ‖a v‖ ≤ Ma * (5/4) * (1 + v ^ 2)⁻¹ := by
    intro v
    by_cases hv : v ∈ tsupport a
    · have h1 := ha.2.2 hv
      rw [mem_Ioo] at h1
      have hv2 : v ^ 2 ≤ 1/4 := by nlinarith [h1.1, h1.2]
      have h2 : 1 ≤ (5/4) * (1 + v ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      calc ‖a v‖ ≤ Ma := hMa v
        _ = Ma * 1 := (mul_one _).symm
        _ ≤ Ma * ((5/4) * (1 + v ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2 hMa0
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hv, norm_zero]; positivity
  rw [k06_synth_eq h ξ hh hb hab]
  unfold inverse1 k06Q
  have hdom0 : Integrable (fun ζ : ℝ ↦ (1 + (h * (ζ - ξ)) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' hh.ne').comp_sub_right ξ
  have hdom := hdom0.const_mul (h ^ (1/2 : ℝ) * (Ma * (5/4)))
  refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun ζ ↦ ?_)).trans ?_
  · rw [norm_mul, norm_mul, norm_mul, norm_character, norm_character, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc h ^ (1/2 : ℝ) * ‖a (h * (ζ - ξ))‖
        ≤ h ^ (1/2 : ℝ) * (Ma * (5/4) * (1 + (h * (ζ - ξ)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (hpt _) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]
    have hI : ∫ ζ : ℝ, (1 + (h * (ζ - ξ)) ^ 2)⁻¹ = h⁻¹ * Real.pi := by
      have e1 := integral_sub_right_eq_self (μ := volume) (fun t : ℝ ↦ (1 + (h * t) ^ 2)⁻¹) ξ
      have e2 := Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) h
      rw [e1, e2, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 hh), smul_eq_mul]
    rw [hI]
    have hpow : h ^ (1/2 : ℝ) * h⁻¹ = h ^ (-(1/2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hh]; norm_num
    refine le_of_eq ?_
    calc h ^ (1/2 : ℝ) * (Ma * (5/4)) * (h⁻¹ * Real.pi)
        = (h ^ (1/2 : ℝ) * h⁻¹) * (Ma * (5/4) * Real.pi) := by ring
      _ = _ := by rw [hpow]

/-- `k07_coeff_dom` with the scale dependence of the constant made explicit. -/
lemma k12rb_coeff {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) :
    ∃ E, 0 ≤ E ∧ ∀ (h ξ : ℝ), 0 < h → ∀ D : ℝ, 0 ≤ D → ∀ F : ℝ → ℂ,
      (∀ y, ‖F y‖ ≤ D * ((1 + |y|) ^ 4)⁻¹) → ∀ j : ℤ,
      ‖coeff F (halfFrameAnalysis h ξ b j)‖ ≤
        D * h ^ (-(1/2:ℝ)) * E * (1 + 1/h) ^ 2 * (∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹) *
          ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by
  obtain ⟨E, hE0, hE⟩ := k07_G0 hb
  refine ⟨E, hE0, fun h ξ hh D hD0 F hF j ↦ ?_⟩
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set p := h ^ (-(1/2:ℝ))
  have hp : 0 < p := by positivity
  set c := 1 + 1/h
  set s : ℝ := (j:ℝ) + 1/2
  set W := ((1 + |s|) ^ 2)⁻¹
  have hW : 0 ≤ W := by positivity
  have hhalf : ∀ y, ‖halfFrameAnalysis h ξ b j y‖ ≤ p * E * ((1 + |y/h - s|) ^ 4)⁻¹ := by
    intro y
    simp only [halfFrameAnalysis]
    rw [norm_mul, norm_mul, norm_character, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE _) hp.le
  unfold coeff
  refine (norm_integral_le_of_norm_le (k07_w2_int.const_mul (D * p * E * c ^ 2 * W))
    (ae_of_all _ fun y ↦ ?_)).trans ?_
  · rw [norm_mul, RCLike.norm_conj]
    have hw := k07_weight h y s hh
    calc ‖F y‖ * ‖halfFrameAnalysis h ξ b j y‖
        ≤ (D * ((1 + |y|) ^ 4)⁻¹) * (p * E * ((1 + |y/h - s|) ^ 4)⁻¹) :=
          mul_le_mul (hF y) (hhalf y) (norm_nonneg _) (by positivity)
      _ = (D * p * E) * (((1 + |y|) ^ 4)⁻¹ * ((1 + |y/h - s|) ^ 4)⁻¹) := by ring
      _ ≤ (D * p * E) * (c ^ 2 * W * ((1 + |y|) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]
    exact le_of_eq (by ring)

/-- `k07_Fbound` with the constant uniform over all multipliers bounded by `B`. -/
lemma k12rb_Fbound (f : SchwartzMap Plane ℂ) (B : ℝ) (hB0 : 0 ≤ B) : ∃ D, 0 ≤ D ∧
    ∀ m : ℝ → ℂ, (∀ ξ, ‖m ξ‖ ≤ B) → ∀ x0 y : ℝ,
      ‖multiplier1 m (fun x ↦ f (point x y)) x0‖ ≤ D * ((1 + |y|) ^ 4)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := k07_slice f
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set K1 := C * Iw * (1 + (4 * Real.pi ^ 2)⁻¹) with hK1d
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨B * K1 * Real.pi, by positivity, fun m hB x0 y ↦ ?_⟩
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
    have hgi : Integrable (fun v ↦ C * w * ((1 + |v|) ^ 2)⁻¹) := k07_w2_int.const_mul _
    have hcont : Continuous (iteratedDeriv k fy) :=
      ContDiff.continuous_iteratedDeriv' k (k07_slice_contDiff f y k)
    refine ⟨hgi.mono' hcont.aestronglyMeasurable (ae_of_all _ hb), ?_⟩
    calc ∫ v, ‖iteratedDeriv k fy v‖ ≤ ∫ v, C * w * ((1 + |v|) ^ 2)⁻¹ :=
          integral_mono_of_nonneg (ae_of_all _ fun v ↦ norm_nonneg _) hgi (ae_of_all _ hb)
      _ = C * Iw * w := by rw [integral_const_mul]; ring
  have hF : ∀ u, ‖fourier1 fy u‖ ≤ (1 + u ^ 2)⁻¹ * (K1 * w) := by
    intro u
    have h2 := Real.one_add_sq_mul_norm_fourier_le (k07_slice_contDiff f y 2)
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
  unfold multiplier1 inverse1
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.mul_const (B * (K1 * w)))
    (ae_of_all _ fun ξ ↦ ?_)).trans ?_
  · rw [norm_mul, norm_mul, norm_character, mul_one]
    calc ‖m ξ‖ * ‖fourier1 fy ξ‖ ≤ B * ((1 + ξ ^ 2)⁻¹ * (K1 * w)) :=
          mul_le_mul (hB ξ) (hF ξ) (norm_nonneg _) hB0
      _ = _ := by ring
  · rw [integral_mul_const, integral_univ_inv_one_add_sq]
    exact le_of_eq (by ring)

/-! ### Anisotropic dilations of Schwartz functions -/

lemma k12rb_aniso_clm (e₀ e₁ ℓ : ℤ) :
    ∃ L : Plane →L[ℝ] Plane, ∀ u, L u = anisoDilation e₀ e₁ ℓ u := by
  refine ⟨(pow2 (e₀ * ℓ) • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)).smulRight
      (point 1 0) + (pow2 (e₁ * ℓ) • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)).smulRight
      (point 0 1), fun u ↦ ?_⟩
  ext i; fin_cases i <;> simp [anisoDilation, point]

lemma k12rb_aniso_inv (e₀ e₁ ℓ : ℤ) (u : Plane) :
    anisoDilation e₀ e₁ (-ℓ) (anisoDilation e₀ e₁ ℓ u) = u := by
  have h : ∀ e : ℤ, pow2 (-(e * ℓ)) * pow2 (e * ℓ) = 1 := fun e ↦ by
    rw [pow2, pow2, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; simp
  ext i; fin_cases i
  · simp [anisoDilation, point, ← mul_assoc, h]
  · simp [anisoDilation, point, ← mul_assoc, h]

lemma k12rb_aniso_schwartz (g : SchwartzMap Plane ℂ) (e₀ e₁ ℓ : ℤ) :
    ∃ g' : SchwartzMap Plane ℂ, ∀ u, g' u = g (anisoDilation e₀ e₁ ℓ u) := by
  obtain ⟨L, hL⟩ := k12rb_aniso_clm e₀ e₁ ℓ
  obtain ⟨L', hL'⟩ := k12rb_aniso_clm e₀ e₁ (-ℓ)
  have hup : ∃ (k : ℕ) (C : ℝ), ∀ u, ‖u‖ ≤ C * (1 + ‖L u‖) ^ k := by
    refine ⟨1, ‖L'‖, fun u ↦ ?_⟩
    calc ‖u‖ = ‖L' (L u)‖ := by rw [hL', hL, k12rb_aniso_inv]
      _ ≤ ‖L'‖ * ‖L u‖ := L'.le_opNorm _
      _ ≤ ‖L'‖ * (1 + ‖L u‖) ^ 1 :=
          mul_le_mul_of_nonneg_left (by rw [pow_one]; linarith [norm_nonneg (L u)]) (norm_nonneg _)
  exact ⟨SchwartzMap.compCLM ℂ L.hasTemperateGrowth hup g, fun u ↦ by
    rw [SchwartzMap.compCLM_apply, Function.comp_apply, hL]⟩

lemma k12rb_hm (m : ℝ → ℂ) (F : Plane → ℂ) (g : SchwartzMap Plane ℂ) (hg : ∀ u, g u = F u)
    (a y : ℝ) : horizontalMultiplier m F (point a y) = multiplier1 m (fun x ↦ g (point x y)) a := by
  have h0 : (point a y) 0 = a := by simp [point]
  have h1 : (point a y) 1 = y := by simp [point]
  simp only [horizontalMultiplier, h0, h1, hg]

/-! ### Single-tile models -/

lemma k12rb_single_norm (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (p : Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (N' : Plane → ℝ) (f : Plane → ℂ) (x : Plane) :
    ‖genFiniteModelMode ν Φ γ {p} φ ψ N' f x‖ ≤
      (if N' x ∈ p.omega.set then
        ‖coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length (γ (N' x))) f
          (point (x 0) y)) (φ p)‖ * ‖ψ p (x 1)‖ else 0) := by
  simp only [genFiniteModelMode, genFiniteModel, Finset.sum_singleton]
  rw [norm_mul, norm_character, one_mul]
  split_ifs
  · rw [norm_mul]
  · simp

lemma k12rb_single_mem (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (p : Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (N' : Plane → ℝ) (f : Plane → ℂ) (x : Plane)
    (h : genFiniteModelMode ν Φ γ {p} φ ψ N' f x ≠ 0) : N' x ∈ p.omega.set := by
  by_contra hc
  apply h
  simp only [genFiniteModelMode, genFiniteModel, Finset.sum_singleton, ite_eq_right hc, mul_zero]

lemma k12rb_term_eq (β : ℝ → ℂ) (e₀ : ℕ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ)
    (κ : k12mIdx) {n : ℕ} (ell : Fin n → ℤ) (fi : Fin n → SchwartzMap Plane ℂ)
    (band : Plane → Fin n) (N : Plane → ℝ) (ν : ℤ) (p : Tile) (x : Plane) :
    k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x =
      genFiniteModelMode ν (fun v ↦ β (v / 32)) (k12tOri e₀ (decide (0 < k12tSep κ))).γ {p}
        (k12rPhi b₀ κ) (k12rPsi β χ₀ ρ b₀ κ ν)
        (fun u ↦ pow2 (-((k12tOri e₀ (decide (0 < k12tSep κ))).e₁ * ell (band x))) *
          N (anisoDilation (k12tOri e₀ (decide (0 < k12tSep κ))).e₀
            (k12tOri e₀ (decide (0 < k12tSep κ))).e₁ (-ell (band x)) u))
        (fun u ↦ fi (band x) (anisoDilation (k12tOri e₀ (decide (0 < k12tSep κ))).e₀
            (k12tOri e₀ (decide (0 < k12tSep κ))).e₁ (-ell (band x)) u))
        (anisoDilation (k12tOri e₀ (decide (0 < k12tSep κ))).e₀
            (k12tOri e₀ (decide (0 < k12tSep κ))).e₁ (ell (band x)) x) := rfl

lemma k12rb_cell_unique {V : ℝ} {m b b' : ℤ} (h : V ∈ (Cell.mk (-m) b 0).set)
    (h' : V ∈ (Cell.mk (-m) b' 0).set) : b = b' := by
  have hp := pow2_pos (-m)
  simp only [Cell.set, Cell.left, Cell.length, mem_Ico, Fin.val_zero, Nat.cast_zero, mul_zero,
    zero_div, add_zero] at h h'
  have h1 : (b:ℝ) < b' + 1 := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hp.le
    nlinarith [h.1, h'.2]
  have h2 : (b':ℝ) < b + 1 := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hp.le
    nlinarith [h'.1, h.2]
  have : b < b' + 1 := by exact_mod_cast h1
  have : b' < b + 1 := by exact_mod_cast h2
  omega

lemma k12rb_term_unique (β : ℝ → ℂ) (e₀ : ℕ) (χ₀ : Fin 3 → Bool → ℝ → ℝ) (ρ b₀ : ℝ → ℂ)
    (κ : k12mIdx) {n : ℕ} (ell : Fin n → ℤ) (fi : Fin n → SchwartzMap Plane ℂ)
    (band : Plane → Fin n) (N : Plane → ℝ) (ν : ℤ) (x : Plane) {m b b' j : ℤ}
    (h : k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν (k12rTile (k12tSep κ) m b j) x ≠ 0)
    (h' : k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν (k12rTile (k12tSep κ) m b' j) x ≠ 0) :
    b = b' := by
  rw [k12rb_term_eq] at h h'
  exact k12rb_cell_unique (k12rb_single_mem _ _ _ _ _ _ _ _ _ h)
    (k12rb_single_mem _ _ _ _ _ _ _ _ _ h')

/-- The normalized synthesis packets are `O(|I|^{-1/2})` uniformly in the mode `ν`. -/
lemma k12rb_psi (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)))
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx) :
    ∃ Cψ, 0 ≤ Cψ ∧ ∀ (ν : ℤ) (p : Tile) (y : ℝ),
      ‖k12rPsi β χ₀ ρ b₀ κ ν p y‖ ≤ Cψ * (pow2 p.I.k) ^ (-(1/2:ℝ)) := by
  obtain ⟨hsc, hdec, -⟩ := selector_cell_fourier_modes β hβ χ₀ hχ ρ hρ hρ1
  obtain ⟨C3, hC3, hC3b⟩ := hdec 0 3
  refine ⟨C3 * (5/16), by positivity, fun ν p y ↦ ?_⟩
  have hν : 0 < 1 + |(ν:ℝ)| := by positivity
  have hMa : ∀ v, ‖selectorMode β (χ₀ κ.1 (decide (Even p.I.k))) ρ (k12tSep κ) ν v‖ ≤
      C3 * ((1 + |(ν:ℝ)|) ^ 3)⁻¹ := fun v ↦ by
    have := hC3b κ.1 (decide (Even p.I.k)) (k12tSep κ) ν v
    rw [iteratedDeriv_zero] at this
    calc _ ≤ _ := this
      _ = _ := by rw [zpow_neg, zpow_natCast]
  have hh := pow2_pos p.I.k
  have hS := k12rb_synth hb hb1 (hsc κ.1 (decide (Even p.I.k)) (k12tSep κ) ν) _ hMa hh
    (lowerCenterS (k12rSig κ) |k12tSep κ| p) p.I.index y
  have hsch : ‖k12rSch (halfFrameSynthesis (pow2 p.I.k) (lowerCenterS (k12rSig κ) |k12tSep κ| p)
      b₀ (selectorMode β (χ₀ κ.1 (decide (Even p.I.k))) ρ (k12tSep κ) ν) p.I.index) y‖ ≤
      (pow2 p.I.k) ^ (-(1/2:ℝ)) * (C3 * ((1 + |(ν:ℝ)|) ^ 3)⁻¹ * (5/4) * Real.pi) := by
    rcases k12rb_sch (halfFrameSynthesis (pow2 p.I.k) (lowerCenterS (k12rSig κ) |k12tSep κ| p)
      b₀ (selectorMode β (χ₀ κ.1 (decide (Even p.I.k))) ρ (k12tSep κ) ν) p.I.index) with he | he
    · rw [he]; exact hS
    · rw [he, Pi.zero_apply, norm_zero]; positivity
  have hconst : ‖k12rConst κ ν‖ = (1 + |(ν:ℝ)|) ^ 3 / (4 * Real.pi) := by
    unfold k12rConst k12rSig
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < (1 + |(ν:ℝ)|) ^ 3 / (4 * Real.pi))]
    split_ifs <;> norm_num
  unfold k12rPsi
  rw [smul_apply, norm_smul, hconst]
  refine (mul_le_mul_of_nonneg_left hsch (by positivity)).trans (le_of_eq ?_)
  field_simp
  norm_num

/-- Per-tile bound: `O(2^{-m} (1+|j+1/2|)^{-2})`, uniformly in `ν` and `x`. -/
lemma k12rb_term_bound (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ : ℕ) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)))
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx) {n : ℕ} (ell : Fin n → ℤ)
    (fi : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n) (N : Plane → ℝ) :
    ∃ K0, 0 ≤ K0 ∧ ∀ (ν : ℤ) (x : Plane) (m b j : ℤ), 13 ≤ m →
      ‖k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν (k12rTile (k12tSep κ) m b j) x‖ ≤
        K0 * ((pow2 m)⁻¹ * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) := by
  have hβc : Continuous β := (hβ.1 0).continuous
  have hβs : HasCompactSupport β := IsCompact.of_isClosed_subset isCompact_Icc
    (isClosed_tsupport β) (hβ.2.2.2.2.trans Ioo_subset_Icc_self)
  obtain ⟨Bβ, hBβ⟩ := hβc.bounded_above_of_compact_support hβs
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  have hΦc : Continuous (fun v : ℝ ↦ β (v / 32)) := hβc.comp (continuous_id.div_const 32)
  have hsym : ∀ h τ ξ, ‖highHilbertSymbol (fun v : ℝ ↦ β (v / 32)) h τ ξ‖ ≤ 1 + Bβ :=
    fun h τ ↦ (k07_hs _ hΦc Bβ (fun u ↦ hBβ _) h τ).2
  choose g' hg' using fun i ↦ k12rb_aniso_schwartz (fi i)
    (k12tOri e₀ (decide (0 < k12tSep κ))).e₀ (k12tOri e₀ (decide (0 < k12tSep κ))).e₁ (-ell i)
  choose Di hDi0 hDi using fun i ↦ k12rb_Fbound (g' i) (1 + Bβ) (by linarith)
  set D := ∑ i, Di i
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ hDi0 i
  have hDle : ∀ i, Di i ≤ D := fun i ↦ Finset.single_le_sum (fun i _ ↦ hDi0 i) (Finset.mem_univ i)
  obtain ⟨E, hE0, hE⟩ := k12rb_coeff hb
  obtain ⟨Cψ, hCψ0, hCψ⟩ := k12rb_psi β hβ χ₀ hχ ρ hρ hρ1 b₀ hb hb1 κ
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  refine ⟨D * E * 4 * Iw * Cψ, by positivity, fun ν x m b j hm ↦ ?_⟩
  set p := k12rTile (k12tSep κ) m b j with hp
  set h := pow2 m with hhd
  have hh : 0 < h := pow2_pos m
  have hh1 : 1 ≤ h := one_le_zpow₀ (by norm_num) (by omega)
  have hcoef : ∀ (H : ℝ → ℂ), (∀ ξ, ‖H ξ‖ ≤ 1 + Bβ) → ∀ (i : Fin n) (a : ℝ),
      ‖coeff (fun y ↦ horizontalMultiplier H (fun u ↦ fi i (anisoDilation
          (k12tOri e₀ (decide (0 < k12tSep κ))).e₀ (k12tOri e₀ (decide (0 < k12tSep κ))).e₁
          (-ell i) u)) (point a y)) (k12rPhi b₀ κ p)‖ ≤
        D * h ^ (-(1/2:ℝ)) * E * (1 + 1/h) ^ 2 * Iw * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by
    intro H hH i a
    have hF : ∀ y, ‖horizontalMultiplier H (fun u ↦ fi i (anisoDilation
          (k12tOri e₀ (decide (0 < k12tSep κ))).e₀ (k12tOri e₀ (decide (0 < k12tSep κ))).e₁
          (-ell i) u)) (point a y)‖ ≤ D * ((1 + |y|) ^ 4)⁻¹ := fun y ↦ by
      rw [k12rb_hm H _ (g' i) (hg' i) a y]
      exact (hDi i H hH a y).trans (mul_le_mul_of_nonneg_right (hDle i) (by positivity))
    unfold k12rPhi
    rcases k12rb_sch (halfFrameAnalysis (pow2 p.I.k) (lowerCenterS (k12rSig κ) |k12tSep κ| p) b₀
      p.I.index) with he | he
    · rw [he]; exact hE h _ hh D hD0 _ hF j
    · rw [he]; simp only [coeff, Pi.zero_apply, map_zero, mul_zero, integral_zero, norm_zero]
      positivity
  have hψ : ∀ y, ‖k12rPsi β χ₀ ρ b₀ κ ν p y‖ ≤ Cψ * h ^ (-(1/2:ℝ)) := fun y ↦ hCψ ν p y
  rw [k12rb_term_eq]
  refine (k12rb_single_norm _ _ _ _ _ _ _ _ _).trans ?_
  split_ifs with hmem
  · refine le_trans (mul_le_mul (hcoef _ (hsym _ _) _ _) (hψ _) (norm_nonneg _) (by positivity)) ?_
    have hhh : h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ)) = h⁻¹ := by
      rw [← Real.rpow_add hh]; norm_num
      exact Real.rpow_neg_one h
    have hc4 : (1 + 1/h) ^ 2 ≤ 4 := by
      have h1 : 1/h ≤ 1 := by rw [div_le_one hh]; exact hh1
      have h2 : 0 ≤ 1/h := by positivity
      nlinarith
    calc D * h ^ (-(1/2:ℝ)) * E * (1 + 1/h) ^ 2 * Iw * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ *
          (Cψ * h ^ (-(1/2:ℝ)))
        = (D * E * Iw * Cψ * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) *
            (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * (1 + 1/h) ^ 2 := by ring
      _ ≤ (D * E * Iw * Cψ * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) *
            (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * 4 :=
          mul_le_mul_of_nonneg_left hc4 (by positivity)
      _ = _ := by rw [hhh]; ring
  · positivity

/-! ### Domination of the tile sum -/

lemma k12rb_core (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ : ℕ) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)))
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx) {n : ℕ} (ell : Fin n → ℤ)
    (fi : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n) (N : Plane → ℝ) :
    ∃ g : ℤ × ℤ → ℝ, (∀ a, 0 ≤ g a) ∧ Summable g ∧
      ∀ (ν : ℤ) (s : Fin 3) (x : Plane) (B : Set (ℤ × ℤ)),
        Summable (fun p : Tile ↦ ‖if (p.I.k, p.I.index) ∈ B then 0 else
          (k12rQ κ s).indicator (fun p ↦ k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x) p‖) ∧
        ∑' p : Tile, ‖if (p.I.k, p.I.index) ∈ B then 0 else
          (k12rQ κ s).indicator (fun p ↦ k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x) p‖ ≤
          ∑' a, (if a ∈ B then 0 else g a) := by
  obtain ⟨K0, hK0, hK⟩ := k12rb_term_bound β hβ e₀ χ₀ hχ ρ hρ hρ1 b₀ hb hb1 κ ell fi band N
  have hsc0 : 0 ≤ (fun m : ℤ ↦ if 13 ≤ m then (pow2 m)⁻¹ else 0) := fun m ↦ by
    dsimp only; split_ifs
    · exact inv_nonneg.2 (pow2_pos m).le
    · exact le_rfl
  have hw0 : 0 ≤ (fun j : ℤ ↦ ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) := fun j ↦ by dsimp only; positivity
  refine ⟨fun a ↦ K0 * ((if 13 ≤ a.1 then (pow2 a.1)⁻¹ else 0) *
      ((1 + |(a.2:ℝ) + 1/2|) ^ 2)⁻¹),
    fun a ↦ mul_nonneg hK0 (mul_nonneg (hsc0 a.1) (hw0 a.2)),
    (k12rb_S_summable.mul_of_nonneg k12rb_W_summable hsc0 hw0).mul_left K0, ?_⟩
  intro ν s x B
  refine k12rb_tail _ (fun p : Tile ↦ (p.I.k, p.I.index)) _
    (fun a ↦ mul_nonneg hK0 (mul_nonneg (hsc0 a.1) (hw0 a.2)))
    ((k12rb_S_summable.mul_of_nonneg k12rb_W_summable hsc0 hw0).mul_left K0) ?_ ?_ B
  · intro p p' hp hp' he
    have hq : p ∈ k12rQ κ s := by
      by_contra hc; exact hp (indicator_of_notMem hc _)
    have hq' : p' ∈ k12rQ κ s := by
      by_contra hc; exact hp' (indicator_of_notMem hc _)
    rw [indicator_of_mem hq] at hp
    rw [indicator_of_mem hq'] at hp'
    obtain ⟨m, b, j, -, -, -, -, rfl, -⟩ := hq
    obtain ⟨m', b', j', -, -, -, -, rfl, -⟩ := hq'
    simp only [k12rTile, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [k12rb_term_unique β e₀ χ₀ ρ b₀ κ ell fi band N ν x hp hp']
  · intro p
    by_cases hq : p ∈ k12rQ κ s
    · rw [indicator_of_mem hq]
      obtain ⟨m, b, j, hm, -, -, -, rfl, -⟩ := hq
      refine (hK ν x m b j hm).trans (le_of_eq ?_)
      simp [k12rTile, hm]
    · rw [indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hK0 (mul_nonneg (hsc0 _) (hw0 _))

/-- **Uniform bound of the mode functions on a ball** (uniform in `ν` and `s`).  The tile
    sum is dominated by the summable majorant of `k12rb_core` (packet adaptedness, the normalized
    synthesis constant being `O(1)` in `ν`), uniformly in `x`. -/
theorem k12r_bound (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ _e₁ : ℕ)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)))
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx)
    (_f _f' : SchwartzMap Plane ℂ) (_T : Finset ℚ) {n : ℕ} (ell : Fin n → ℤ)
    (fi : Fin n → SchwartzMap Plane ℂ) (_τ : Plane → ℚ) (band : Plane → Fin n) (N : Plane → ℝ)
    (R : ℝ) :
    ∃ C : ℝ, ∀ (ν : ℤ) (s : Fin 3), ∀ x ∈ Metric.ball (0 : Plane) R,
      ‖k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s x‖ ≤ C := by
  obtain ⟨g, -, -, hcore⟩ := k12rb_core β hβ e₀ χ₀ hχ ρ hρ hρ1 b₀ hb hb1 κ ell fi band N
  refine ⟨∑' a, g a, fun ν s x _ ↦ ?_⟩
  obtain ⟨hs, hle⟩ := hcore ν s x ∅
  simp only [Set.mem_empty_iff_false, ↓reduceIte] at hs hle
  unfold k12rMode
  rw [tsum_subtype (k12rQ κ s) (fun p ↦ k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x)]
  exact (norm_tsum_le_tsum_norm hs).trans hle

/-- **(iv) Uniform approximation on a ball by finite tile sums** (cf.
    `finite_selector_spatial_packet_tails`).  For fixed `ν`, `s`,
    the tile sum `M_{ν,s}` converges uniformly on the ball (Weierstrass test with the summable
    majorant of `k12rb_core`). -/
theorem k12r_uniform (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ _e₁ : ℕ)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1))
    (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2)))
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1) (κ : k12mIdx)
    (_f _f' : SchwartzMap Plane ℂ) (_T : Finset ℚ) {n : ℕ} (ell : Fin n → ℤ)
    (fi : Fin n → SchwartzMap Plane ℂ) (_τ : Plane → ℚ) (band : Plane → Fin n) (N : Plane → ℝ)
    (R : ℝ) (ν : ℤ) (s : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Finset Tile, (↑P : Set Tile) ⊆ k12rQ κ s ∧ ∀ x ∈ Metric.ball (0 : Plane) R,
      ‖(∑ p ∈ P, k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x) -
        k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s x‖ ≤ ε := by
  obtain ⟨g, hg0, hgs, hcore⟩ := k12rb_core β hβ e₀ χ₀ hχ ρ hρ hρ1 b₀ hb hb1 κ ell fi band N
  obtain ⟨B0, hB0⟩ := summable_iff_vanishing_norm.1 hgs ε hε
  set Pset : Set Tile := {p | p ∈ k12rQ κ s ∧ (p.I.k, p.I.index) ∈ B0} with hPset
  have hfin : Pset.Finite := by
    set Mb : ℤ := ∑ a ∈ B0, ((⌈4 * pow2 a.1⌉₊ : ℕ) : ℤ) with hMb
    refine ((B0 ×ˢ Finset.Icc (0:ℤ) Mb).image
      (fun q : (ℤ × ℤ) × ℤ ↦ k12rTile (k12tSep κ) q.1.1 q.2 q.1.2)).finite_toSet.subset ?_
    rintro p ⟨⟨m, b, j, -, -, hb1', hb2', rfl, -⟩, hmem⟩
    have hmem' : (m, j) ∈ B0 := hmem
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc]
    refine ⟨((m, j), b), ⟨hmem', ?_, ?_⟩, rfl⟩
    · have := pow2_pos m
      have h0 : (0:ℝ) ≤ b := by linarith
      exact_mod_cast h0
    · have h1 : (b:ℝ) ≤ ((⌈4 * pow2 m⌉₊ : ℕ) : ℝ) := by
        linarith [Nat.le_ceil (4 * pow2 m)]
      have h2 : b ≤ ((⌈4 * pow2 m⌉₊ : ℕ) : ℤ) := by exact_mod_cast h1
      have h3 : ((⌈4 * pow2 m⌉₊ : ℕ) : ℤ) ≤ Mb :=
        Finset.single_le_sum (f := fun a : ℤ × ℤ ↦ ((⌈4 * pow2 a.1⌉₊ : ℕ) : ℤ))
          (fun a _ ↦ by positivity) hmem'
      omega
  refine ⟨hfin.toFinset, fun p hp ↦ ?_, fun x _ ↦ ?_⟩
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
    exact hp.1
  obtain ⟨hs, hle⟩ := hcore ν s x ↑B0
  set F : Tile → ℂ := (k12rQ κ s).indicator
    (fun p ↦ k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x) with hF
  set G : Tile → ℂ := fun p ↦ @ite ℂ ((p.I.k, p.I.index) ∈ (↑B0 : Set (ℤ × ℤ)))
    (Classical.propDecidable _) 0 (F p)
    with hG
  have hsplit : ∀ p, (if p ∈ hfin.toFinset then F p else 0) + G p = F p := by
    intro p
    by_cases hq : p ∈ k12rQ κ s
    · have hPq : p ∈ hfin.toFinset ↔ (p.I.k, p.I.index) ∈ B0 := by
        rw [Set.Finite.mem_toFinset]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩
      by_cases hB : (p.I.k, p.I.index) ∈ B0
      · simp [hG, hPq.2 hB, hB]
      · simp [hG, mt hPq.1 hB, hB]
    · have : F p = 0 := indicator_of_notMem hq _
      simp [hG, this]
  have hsumP : ∑ p ∈ hfin.toFinset, k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x =
      ∑ p ∈ hfin.toFinset, F p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hF, indicator_of_mem ((Set.Finite.mem_toFinset _).1 hp).1]
  have hH1 : HasSum (fun p ↦ if p ∈ hfin.toFinset then F p else 0)
      (∑ p ∈ hfin.toFinset, F p) := by
    have : HasSum (fun p ↦ if p ∈ hfin.toFinset then F p else 0)
        (∑ p ∈ hfin.toFinset, (if p ∈ hfin.toFinset then F p else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun p hp ↦ ite_eq_right hp)
    rwa [Finset.sum_congr rfl (fun p hp ↦ ite_eq_left hp)] at this
  have hGs : Summable G := Summable.of_norm (f := G) hs
  have htot : ∑' p, F p = ∑ p ∈ hfin.toFinset, F p + ∑' p, G p := by
    rw [← (hH1.add hGs.hasSum).tsum_eq]
    exact (tsum_congr hsplit).symm
  have hmode : k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s x = ∑' p, F p :=
    by unfold k12rMode; exact tsum_subtype (k12rQ κ s) (fun p ↦ k12rTerm β e₀ χ₀ ρ b₀ κ ell fi band N ν p x)
  rw [hmode, htot, hsumP, show ∀ A T : ℂ, A - (A + T) = -T from fun A T ↦ by ring, norm_neg]
  refine (norm_tsum_le_tsum_norm (f := G) hs).trans (hle.trans ?_)
  refine Real.tsum_le_of_sum_le (fun a ↦ by dsimp only; split_ifs; exacts [le_rfl, hg0 a])
    fun u ↦ ?_
  have e : ∑ a ∈ u, @ite ℝ (a ∈ (↑B0 : Set (ℤ × ℤ))) (Classical.propDecidable _) 0 (g a) =
      ∑ a ∈ u.filter (· ∉ B0), g a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : a ∈ B0 <;> simp [h]
  rw [e]
  have hd : Disjoint (u.filter (· ∉ B0)) B0 :=
    Finset.disjoint_left.2 fun a ha hb ↦ (Finset.mem_filter.1 ha).2 hb
  have := hB0 _ hd
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self (∑ a ∈ u.filter (· ∉ B0), g a)]

lemma k12rmm_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

lemma k12rmm_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

lemma k12rmm_point_cont : Continuous (fun q : ℝ × ℝ ↦ point q.1 q.2) := by
  unfold point
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp <;> fun_prop

lemma k12rmm_point_meas : Measurable (fun q : ℝ × ℝ ↦ point q.1 q.2) :=
  k12rmm_point_cont.measurable

lemma k12rmm_realSign_meas : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma k12rmm_coord_meas (i : Fin 2) : Measurable (fun x : Plane ↦ x i) :=
  (measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable

lemma k12rmm_aniso_meas (e₀ e₁ ell : ℤ) : Measurable (anisoDilation e₀ e₁ ell) := by
  unfold anisoDilation
  exact k12rmm_point_meas.comp (f := fun x : Plane ↦
    (pow2 (e₀ * ell) * x 0, pow2 (e₁ * ell) * x 1))
    ((measurable_const.mul (k12rmm_coord_meas 0)).prodMk
      (measurable_const.mul (k12rmm_coord_meas 1)))

lemma k12rmm_symbol_meas (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (L : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ highHilbertSymbol Φ L q.1 q.2) := by
  have hs : Measurable (fun q : ℝ × ℝ ↦ ((realSign (q.2 - q.1) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (k12rmm_realSign_meas.comp (by fun_prop))
  have hp : Measurable (fun q : ℝ × ℝ ↦ Φ (L * (q.2 - q.1))) := hΦ.comp (by fun_prop)
  unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
  exact (measurable_const.mul hs).sub ((measurable_const.mul hs).mul hp)

lemma k12rmm_A_meas (fr : Plane → ℂ) (hfr : Measurable fr) :
    Measurable (fun q : ℝ × ℝ ↦ ∫ z, fr (point z q.1) * character (-z * q.2)) := by
  have hF : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦
      fr (point r.2 r.1.1) * character (-r.2 * r.1.2)) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ (r.2, r.1.1)) := by fun_prop
    have h2 : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ -r.2 * r.1.2) := by fun_prop
    exact (hfr.comp (k12rmm_point_meas.comp h1)).mul (continuous_character.measurable.comp h2)
  exact (hF.integral_prod_right' (ν := volume)).measurable

lemma k12rmm_B_meas (m A : ℝ × ℝ → ℂ) (hm : Measurable m) (hA : Measurable A) :
    Measurable (fun w : (ℝ × ℝ) × ℝ ↦
      ∫ ξ, (m (w.1.2, ξ) * A (w.2, ξ)) * character (w.1.1 * ξ)) := by
  have hF : StronglyMeasurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦
      (m (r.1.1.2, r.2) * A (r.1.2, r.2)) * character (r.1.1.1 * r.2)) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ (r.1.1.2, r.2)) := by fun_prop
    have h2 : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ (r.1.2, r.2)) := by fun_prop
    have h3 : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ r.1.1.1 * r.2) := by fun_prop
    exact ((hm.comp h1).mul (hA.comp h2)).mul (continuous_character.measurable.comp h3)
  exact (hF.integral_prod_right' (ν := volume)).measurable

lemma k12rmm_C_meas (B : (ℝ × ℝ) × ℝ → ℂ) (hB : Measurable B) (φ : ℝ → ℂ) (hφ : Measurable φ) :
    Measurable (fun q : ℝ × ℝ ↦ ∫ y, B (q, y) * conj (φ y)) := by
  have hF : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦ B r * conj (φ r.2)) := by
    refine Measurable.stronglyMeasurable ?_
    exact hB.mul ((Complex.continuous_conj.measurable.comp hφ).comp measurable_snd)
  exact (hF.integral_prod_right' (ν := volume)).measurable

/-- The packet coefficient of the horizontally multiplied input is jointly measurable in the
output slice and the frozen frequency. -/
lemma k12rmm_coeff_meas (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (L : ℝ) (fr : Plane → ℂ)
    (hfr : Measurable fr) (φ : ℝ → ℂ) (hφ : Measurable φ) :
    Measurable (fun q : ℝ × ℝ ↦
      coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ L q.2) fr (point q.1 y)) φ) := by
  have hB := k12rmm_B_meas (fun q ↦ highHilbertSymbol Φ L q.1 q.2)
    (fun q ↦ ∫ z, fr (point z q.1) * character (-z * q.2)) (k12rmm_symbol_meas Φ hΦ L)
    (k12rmm_A_meas fr hfr)
  have hC := k12rmm_C_meas _ hB φ hφ
  convert hC using 1
  funext q
  simp only [coeff, horizontalMultiplier, multiplier1, inverse1, fourier1, k12rmm_point0,
    k12rmm_point1]

/-- The single-band model is measurable. -/
lemma k12rmm_band_meas (ν : ℤ) (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (γ : ℝ → ℝ)
    (hγ : Measurable γ) (P : Finset Tile) (φ ψ : Tile → SchwartzMap ℝ ℂ) (Nr : Plane → ℝ)
    (hNr : Measurable Nr) (fr : Plane → ℂ) (hfr : Measurable fr) (D : Plane → Plane)
    (hD : Measurable D) :
    Measurable (fun x ↦ genFiniteModelMode ν Φ γ P φ ψ Nr fr (D x)) := by
  unfold genFiniteModelMode
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  have hD0 : Measurable (fun x ↦ (D x) 0) := (k12rmm_coord_meas 0).comp hD
  have hD1 : Measurable (fun x ↦ (D x) 1) := (k12rmm_coord_meas 1).comp hD
  have hS : Measurable (fun x ↦ Nr (D x)) := hNr.comp hD
  refine Measurable.mul ?_ ?_
  · have h3 : Measurable (fun x ↦ (ν : ℝ) * p.I.length * (Nr (D x) - p.omega.center) / 2) :=
      ((measurable_const.mul (hS.sub measurable_const)).div_const _)
    exact continuous_character.measurable.comp h3
  simp only [genFiniteModel, Finset.sum_singleton]
  refine Measurable.ite (measurableSet_Ico.preimage hS) ?_ measurable_const
  refine Measurable.mul ?_ (((ψ p).continuous.measurable).comp hD1)
  have hc := k12rmm_coeff_meas Φ hΦ p.I.length fr hfr (φ p) (φ p).continuous.measurable
  exact hc.comp (f := fun x ↦ ((D x) 0, γ (Nr (D x)))) (hD0.prodMk (hγ.comp hS))

/-- **Measurability of finite generalized models** (measurable band sets and selector,
    continuous `Φ`, `γ`): the coefficient `(x₀, τ) ↦ ⟨H^{τ}_{|I|} f(x₀,·), φ⟩` is a parametric
    integral of a jointly measurable integrand. -/
theorem k12r_model_meas {n : ℕ} (ν : ℤ) (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (γ : ℝ → ℝ)
    (hγ : Continuous γ) (e₀ e₁ : ℤ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile)
    (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (f : Fin n → SchwartzMap Plane ℂ)
    (band : Plane → Fin n) (hband : ∀ i, MeasurableSet {x | band x = i}) (N : Plane → ℝ)
    (hN : Measurable N) :
    AEStronglyMeasurable (genMultibandModel ν Φ γ e₀ e₁ ell P φ ψ f band N) volume := by
  have hT : ∀ i, Measurable (fun x ↦ genFiniteModelMode ν Φ γ (P i) (φ i) (ψ i)
      (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
      (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (anisoDilation e₀ e₁ (ell i) x)) :=
    fun i ↦ k12rmm_band_meas ν Φ hΦ.measurable γ hγ.measurable _ _ _ _
      (measurable_const.mul (hN.comp (k12rmm_aniso_meas _ _ _))) _
      ((f i).continuous.measurable.comp (k12rmm_aniso_meas _ _ _)) _ (k12rmm_aniso_meas _ _ _)
  have heq : genMultibandModel ν Φ γ e₀ e₁ ell P φ ψ f band N =
      fun x ↦ ∑ i, if band x = i then genFiniteModelMode ν Φ γ (P i) (φ i) (ψ i)
        (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
        (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (anisoDilation e₀ e₁ (ell i) x)
        else 0 := by
    funext x
    rw [Finset.sum_ite_eq Finset.univ (band x)]
    simp [genMultibandModel]
  rw [heq]
  exact (Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (hband i) (hT i) measurable_const).aestronglyMeasurable

/-! ## Glue -/

/-- Measurability of a function uniformly approximable on a ball, after cutting it off. -/
lemma k12r_ind_meas (R : ℝ) (M : Plane → ℂ)
    (h : ∀ ε > 0, ∃ F : Plane → ℂ, AEStronglyMeasurable F volume ∧
      ∀ x ∈ Metric.ball (0 : Plane) R, ‖F x - M x‖ ≤ ε) :
    AEStronglyMeasurable ((Metric.ball (0 : Plane) R).indicator M) volume := by
  choose F hFm hFa using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k ↦ (Metric.ball (0 : Plane) R).indicator (F k))
    (fun k ↦ (hFm k).indicator Metric.isOpen_ball.measurableSet) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · simp only [indicator_of_mem hx]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hFa k x hx)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · simp only [indicator_of_notMem hx]
    exact tendsto_const_nhds

/-- **Pointwise packet representation of an active class on one ball** (the
    analytic core of `complete_discretization_given_orientation_bound`).  Part (c) of
    `first_cone_constructed_packet_representation` via `k12s_packet` at the band
    `ℓ = bandIndex (τ x)`, rescaled to the unit band; the modes `ν` of
    `selector_cell_fourier_modes` with the phases of `genFiniteModelMode`, synthesis
    packets normalized by the mode decay (weights `w_ν`, `∑ w_ν (1+|ν|) < ∞`); the band
    pieces `fi` leave the class part unchanged; the tiles split into `K`
    subfamilies by the coarse grid so that each is a `GenUniverse`; `M_{ν,s}` is the full
    (infinite) mode-`ν`, subfamily-`s` packet sum, with a uniform approximation
    on the ball by finite admissible models.

    Explicit parameters: separation `c' = |k12tSep κ|`, orientation `k12tOri e₀ (c > 0)`,
    lower grid `κ.1`, band cutoff `k12tBand`, reflection `L = k12dRefl (c < 0) false`
    (Type R).  On the ball `B(0,R)`: `M_{ν,s}` bounded by `C`, the mode sum
    `∑_ν w_ν ∑_s M_{ν,s}(x)` is the class part at `L x`, and every `M_{ν,s}` is a uniform
    limit on the ball of admissible (a.e.-strongly measurable) model functions. -/
theorem k12t_rep_pw (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) (hact : k12tActive β χ₀ κ) :
    ∃ (A : ℝ) (K : ℕ) (w : ℤ → ℝ), 0 < A ∧ (∀ ν, 0 ≤ w ν) ∧
      Summable (fun ν : ℤ ↦ w ν * (1 + |(ν : ℝ)|)) ∧
      ∀ (f f' : SchwartzMap Plane ℂ),
        (∀ x, f' x = f (k12dRefl (!decide (0 < k12tSep κ)) false x)) →
      ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      ∃ (n : ℕ) (ell : Fin n → ℤ), Function.Injective ell ∧
      ∀ fi : Fin n → SchwartzMap Plane ℂ, (∀ i, k12mcBand k12tBand (e₁ : ℤ) (ell i) f' (fi i)) →
      ∀ τ : Plane → ℚ, Measurable τ → (∀ x, τ x ∈ T) →
      ∀ R : ℝ, ∃ (M : ℤ → Fin K → Plane → ℂ) (C : ℝ),
        (∀ ν s, AEStronglyMeasurable (M ν s) volume) ∧
        (∀ ν s, ∀ x ∈ Metric.ball (0 : Plane) R, ‖M ν s x‖ ≤ C) ∧
        (∀ x ∈ Metric.ball (0 : Plane) R,
          HasSum (fun ν ↦ (w ν : ℂ) * ∑ s, M ν s x)
            (k12mCls β χ₀ e₀ e₁ κ (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ) f
              (k12dRefl (!decide (0 < k12tSep κ)) false x))) ∧
        (∀ ν s, ∀ ε > 0, ∃ F : Plane → ℂ,
          k12tAdm A |k12tSep κ| (k12tOri e₀ (decide (0 < k12tSep κ))) κ.1 β fi ν F ∧
          AEStronglyMeasurable F volume ∧
          ∀ x ∈ Metric.ball (0 : Plane) R, ‖F x - M ν s x‖ ≤ ε) := by
  obtain ⟨ρ, b₀, hρ, hρ1, hb, hreal, hb1⟩ := k12r_aux_exists
  obtain ⟨A, hA, hfam⟩ := k12r_family β hβ χ₀ hχ ρ hρ hρ1 b₀ hb hreal hb1 κ hact
  refine ⟨A, 3, k12rW, hA, k12r_W_nonneg, k12r_W_summable, fun f f' hf' T hT ↦ ?_⟩
  set S : Finset ℤ := T.image (fun t : ℚ ↦ bandIndex (t : ℝ)) with hS
  set ell : Fin S.card → ℤ := fun i ↦ S.orderEmbOfFin rfl i with hell
  refine ⟨S.card, ell, fun i j h ↦ (S.orderEmbOfFin rfl).injective h,
    fun fi hfi τ hτ hτT R ↦ ?_⟩
  have hex : ∀ q ∈ T, ∃ i, ell i = bandIndex (q : ℝ) := by
    intro q hq
    have : bandIndex (q : ℝ) ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hq)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩
  obtain ⟨i0, -⟩ := hex _ (hτT 0)
  let g : ℚ → Fin S.card := fun q ↦
    if h : ∃ i, ell i = bandIndex (q : ℝ) then h.choose else i0
  let band : Plane → Fin S.card := fun x ↦ g (τ (k12dRefl (!decide (0 < k12tSep κ)) false x))
  have hband : ∀ x, ell (band x) =
      bandIndex (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ) := by
    intro x
    have h := hex _ (hτT (k12dRefl (!decide (0 < k12tSep κ)) false x))
    simp only [band, g, h, ↓reduceDIte]
    exact h.choose_spec
  have hτL : Measurable (fun x ↦ τ (k12dRefl (!decide (0 < k12tSep κ)) false x)) :=
    hτ.comp (k12dRefl _ false).continuous.measurable
  have hbandm : ∀ i, MeasurableSet {x | band x = i} := fun i ↦
    hτL (Set.to_countable {q | g q = i}).measurableSet
  let N : Plane → ℝ := fun x ↦ (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ) ^ e₁
  have hNm : Measurable N := (measurable_of_countable (fun q : ℚ ↦ (q : ℝ) ^ e₁)).comp hτL
  obtain ⟨he1, hNmax⟩ := k12r_ori_e e₀ e₁ he (decide (0 < k12tSep κ))
  have he0 : e₁ ≠ 0 := by rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hrange : ∀ x, pow2 (-((k12tOri e₀ (decide (0 < k12tSep κ))).e₁ * ell (band x))) * N x ∈
      Icc 1 (k12tOri e₀ (decide (0 < k12tSep κ))).Nmax := by
    intro x
    have ht : (0 : ℝ) < (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ) := by
      exact_mod_cast hT _ (hτT _)
    obtain ⟨h1, h2⟩ := k12t_N_bounds e₁ he0 _ ht
    have heq : pow2 (-((k12tOri e₀ (decide (0 < k12tSep κ))).e₁ * ell (band x))) * N x =
        k12mN e₁ (τ (k12dRefl (!decide (0 < k12tSep κ)) false x) : ℝ) := by
      rw [he1, hband x]
      simp only [N, k12mN, pow2, zpow_neg]
      ring
    rw [heq]
    exact ⟨h1, h2.le.trans hNmax⟩
  have hΦ : Continuous (fun v : ℝ ↦ β (v / 32)) :=
    (hβ.1 0).continuous.comp (continuous_id.div_const 32)
  obtain ⟨C, hC⟩ := k12r_bound β hβ e₀ e₁ χ₀ hχ ρ hρ hρ1 b₀ hb hb1 κ f f' T
    ell fi τ band N R
  have happ0 : ∀ ν s, ∀ ε > 0, ∃ F : Plane → ℂ,
      k12tAdm A |k12tSep κ| (k12tOri e₀ (decide (0 < k12tSep κ))) κ.1 β fi ν F ∧
      AEStronglyMeasurable F volume ∧ ∀ x ∈ Metric.ball (0 : Plane) R,
        ‖F x - k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s x‖ ≤ ε := by
    intro ν s ε hε
    obtain ⟨P, hPs, hPa⟩ := k12r_uniform β hβ e₀ e₁ χ₀ hχ ρ hρ hρ1 b₀ hb hb1 κ
      f f' T ell fi τ band N R ν s ε hε
    refine ⟨genMultibandModel ν (fun v ↦ β (v / 32)) (k12tOri e₀ (decide (0 < k12tSep κ))).γ
      (k12tOri e₀ (decide (0 < k12tSep κ))).e₀ (k12tOri e₀ (decide (0 < k12tSep κ))).e₁ ell
      (fun _ ↦ P) (fun _ ↦ k12rPhi b₀ κ) (fun _ ↦ k12rPsi β χ₀ ρ b₀ κ ν) fi band N,
      ⟨ell, fun _ ↦ P, fun _ ↦ k12rPhi b₀ κ, fun _ ↦ k12rPsi β χ₀ ρ b₀ κ ν, band, N,
        fun i ↦ ?_, hbandm, hNm, hrange, rfl⟩,
      k12r_model_meas ν _ hΦ _ (k12r_ori_cont e₀ _) _ _ ell _ _ _ fi band hbandm N hNm,
      fun x hx ↦ ?_⟩
    · rw [k12r_ori_sig]; exact hfam s ν P hPs
    · rw [k12r_model_sum]; exact hPa x hx
  refine ⟨fun ν s ↦ (Metric.ball (0 : Plane) R).indicator
      (k12rMode β e₀ χ₀ ρ b₀ κ ell fi band N ν s), C,
    fun ν s ↦ k12r_ind_meas R _ (fun ε hε ↦ ?_), fun ν s x hx ↦ ?_, fun x hx ↦ ?_,
    fun ν s ε hε ↦ ?_⟩
  · obtain ⟨F, -, hFm, hFa⟩ := happ0 ν s ε hε
    exact ⟨F, hFm, hFa⟩
  · simp only [indicator_of_mem hx]
    exact hC ν s x hx
  · simp only [indicator_of_mem hx]
    exact k12r_expansion β hβ e₀ e₁ he χ₀ hχ ρ hρ hρ1 b₀ hb hreal hb1 κ f f' hf' T hT
      ell fi hfi τ hτT band hband N (fun x ↦ rfl) x
  · obtain ⟨F, hF, hFm, hFa⟩ := happ0 ν s ε hε
    exact ⟨F, hF, hFm, fun x hx ↦ by simp only [indicator_of_mem hx]; exact hFa x hx⟩

/-! ## The representation (the analytic core) -/

/-- **Packet representation of an active class on one box** (from the pointwise core
    `k12t_rep_pw` via `k12t_box_rep`).  Part (c) of `first_cone_constructed_packet_representation`
    via `k12s_packet` at the band `ℓ = bandIndex (τ x)`, rescaled to the unit band;
    the modes `ν` with the phases of `genFiniteModelMode`, synthesis packets normalized by
    the mode decay, which gives the weights `w_ν`; the band pieces `fi` leave the class part
    unchanged; the tiles split into `K` subfamilies by the coarse grid so
    that each is a `GenUniverse`; exhaustion (uniform on the ball of radius `R`) of the
    packets and scales gives each `d_{ν,s}` as a limit of admissible model coefficients.

    The explicit parameters: separation `c' = |k12tSep κ|`, orientation
    `k12tOri e₀ (c > 0)`, lower grid `κ.1`, band cutoff `k12tBand`, reflection
    `rb = (c < 0)` (Type R).  For `g'` supported in a ball and bounded by `1`, the class
    coefficient is `∑_ν w_ν ∑_{s<K} d_{ν,s}` with each `d_{ν,s}` in the closure of the
    admissible model coefficients against `g' ∘ L`. -/
theorem k12t_rep_box (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) (hact : k12tActive β χ₀ κ) :
    ∃ (A : ℝ) (K : ℕ) (w : ℤ → ℝ), 0 < A ∧ (∀ ν, 0 ≤ w ν) ∧
      Summable (fun ν : ℤ ↦ w ν * (1 + |(ν : ℝ)|)) ∧
      ∀ (f f' : SchwartzMap Plane ℂ),
        (∀ x, f' x = f (k12dRefl (!decide (0 < k12tSep κ)) false x)) →
      ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      ∃ (n : ℕ) (ell : Fin n → ℤ), Function.Injective ell ∧
      ∀ fi : Fin n → SchwartzMap Plane ℂ, (∀ i, k12mcBand k12tBand (e₁ : ℤ) (ell i) f' (fi i)) →
      ∀ τ : Plane → ℚ, Measurable τ → (∀ x, τ x ∈ T) →
      ∀ (g' : Plane → ℂ) (R : ℝ), Measurable g' →
        (∀ x, ‖g' x‖ ≤ if x ∈ Metric.ball (0 : Plane) R then 1 else 0) →
      ∃ d : ℤ → Fin K → ℂ,
        (∀ ν s, d ν s ∈ closure (k12tModels A |k12tSep κ| (k12tOri e₀ (decide (0 < k12tSep κ)))
          κ.1 β (!decide (0 < k12tSep κ)) fi g' ν)) ∧
        HasSum (fun ν ↦ (w ν : ℂ) * ∑ s, d ν s)
          (coeff (fun x ↦ k12mCls β χ₀ e₀ e₁ κ (τ x : ℝ) f x) g') := by
  obtain ⟨A, K, w, hA, hw0, hws, hrep⟩ := k12t_rep_pw β hβ e₀ e₁ he χ₀ hχ κ hact
  have hws' : Summable w := Summable.of_nonneg_of_le hw0
    (fun ν ↦ le_mul_of_one_le_right (hw0 ν) (by linarith [abs_nonneg (ν : ℝ)])) hws
  refine ⟨A, K, w, hA, hw0, hws, fun f f' hf' T hT ↦ ?_⟩
  obtain ⟨n, ell, hell, hrest⟩ := hrep f f' hf' T hT
  refine ⟨n, ell, hell, fun fi hfi τ hτ hτT g' R hg' hgd ↦ ?_⟩
  obtain ⟨M, C, hM, hMb, hsum, happ⟩ := hrest fi hfi τ hτ hτT R
  obtain ⟨d, hd, hds⟩ := k12t_box_rep (k12dRefl (!decide (0 < k12tSep κ)) false) w hw0 hws'
    (k12tAdm A |k12tSep κ| (k12tOri e₀ (decide (0 < k12tSep κ))) κ.1 β fi)
    (fun y ↦ k12mCls β χ₀ e₀ e₁ κ (τ y : ℝ) f y) g' R C hg' hgd M hM hMb hsum happ
  exact ⟨d, fun ν s ↦ closure_mono (k12t_adm_sub _ _ _ _ _ _ fi g' ν) (hd ν s), hds⟩

/-- The representation of an active class: the per-box representation plus dominated
    convergence over the boxes `gR R = g · 1_{B(0,R)}`. -/
theorem k12t_rep_core (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) (hact : k12tActive β χ₀ κ) :
    ∃ (A : ℝ) (K : ℕ) (w : ℤ → ℝ), 0 < A ∧ (∀ ν, 0 ≤ w ν) ∧
      Summable (fun ν : ℤ ↦ w ν * (1 + |(ν : ℝ)|)) ∧
      ∀ (f f' : SchwartzMap Plane ℂ),
        (∀ x, f' x = f (k12dRefl (!decide (0 < k12tSep κ)) false x)) →
      ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      ∃ (n : ℕ) (ell : Fin n → ℤ), Function.Injective ell ∧
      ∀ fi : Fin n → SchwartzMap Plane ℂ, (∀ i, k12mcBand k12tBand (e₁ : ℤ) (ell i) f' (fi i)) →
      ∀ τ : Plane → ℚ, Measurable τ → (∀ x, τ x ∈ T) →
      ∀ (g : Plane → ℂ) (S : Set Plane), Measurable g → volume S < ∞ → dominated g S →
      ∃ (gR : ℕ → Plane → ℂ) (d : ℕ → ℤ → Fin K → ℂ),
        (∀ R, Measurable (gR R)) ∧ (∀ R x, ‖gR R x‖ ≤ ‖g x‖) ∧
        (∀ R ν s, d R ν s ∈ closure (k12tModels A |k12tSep κ| (k12tOri e₀ (decide (0 < k12tSep κ)))
          κ.1 β (!decide (0 < k12tSep κ)) fi (gR R) ν)) ∧
        Tendsto (fun R ↦ ∑' ν, (w ν : ℂ) * ∑ s, d R ν s) atTop
          (𝓝 (coeff (fun x ↦ k12mCls β χ₀ e₀ e₁ κ (τ x : ℝ) f x) g)) := by
  obtain ⟨A, K, w, hA, hw0, hws, hrep⟩ := k12t_rep_box β hβ e₀ e₁ he χ₀ hχ κ hact
  refine ⟨A, K, w, hA, hw0, hws, fun f f' hf' T hT ↦ ?_⟩
  obtain ⟨n, ell, hell, hrest⟩ := hrep f f' hf' T hT
  refine ⟨n, ell, hell, fun fi hfi τ hτ hτT g S hg hS hgS ↦ ?_⟩
  set gR : ℕ → Plane → ℂ := fun R ↦ (Metric.ball (0 : Plane) R).indicator g with hgR
  have hgRm : ∀ R, Measurable (gR R) := fun R ↦ hg.indicator Metric.isOpen_ball.measurableSet
  have hgRd : ∀ (R : ℕ) x, ‖gR R x‖ ≤ if x ∈ Metric.ball (0 : Plane) (R : ℝ) then 1 else 0 := by
    intro R x
    by_cases hx : x ∈ Metric.ball (0 : Plane) (R : ℝ)
    · rw [ite_eq_left hx]; simp only [hgR, indicator_of_mem hx]
      have := hgS x
      split_ifs at this <;> linarith [norm_nonneg (g x)]
    · rw [ite_eq_right hx]; simp [hgR, indicator_of_notMem hx]
  choose d hd hsum using fun R : ℕ ↦ hrest fi hfi τ hτ hτT (gR R) R (hgRm R) (hgRd R)
  refine ⟨gR, d, hgRm, fun R x ↦ ?_, hd, ?_⟩
  · by_cases hx : x ∈ Metric.ball (0 : Plane) (R : ℝ)
    · simp [hgR, indicator_of_mem hx]
    · simp [hgR, indicator_of_notMem hx]
  · simp_rw [fun R ↦ (hsum R).tsum_eq]
    obtain ⟨hm, B, hB⟩ := k12m_cls_meas_bound hβ hχ e₀ e₁ f
    exact k12t_box_limit _ (k12t_sel_meas (fun t ↦ hm κ t) τ hτ) B (fun x ↦ hB κ _ x) g hg S
      hS hgS

/-! ## The theorem -/

/-- **Transfer of the model bound to one class part** (the packet
    representation).  For the class `κ` there are an orientation `o` in `orientations`, a packet
    constant `A`, a normalized separation `c' ∈ [512, 2048)` (`c' = |d - gridShift a m|`
    for an active class; arbitrary for an inactive one), a grid `a'`, a vertical band
    cutoff `b`, a reflection flag `rb` (`true` for Type R: `x₀ ↦ -x₀`) and a mode weight
    `W = ∑_ν w_ν (1+|ν|)` (from the mode decay `(1+|ν|)^{-3}` of the synthesis seminorms),
    such that: for every Schwartz `f`, with reflected input `f' = f ∘ L`, and every finite
    positive `T`, with its bands `ell` (`n` of them), and the band pieces `fi` of `f'`, for every
    selector `τ` into `T`, every integrable `g` and every `X ≥ 0`: if every finite model of
    the orientation `o` built on the inputs `fi` has coefficient against `g' ∘ L` at most
    `(1+|ν|) X`, for every measurable `|g'| ≤ |g|` (this is applied to `g · 1_box`), then
    the class part at `τ` has coefficient against `g` at most `W X`.

    Proof outline: part (c) of `first_cone_constructed_packet_representation` (`k12s_packet`)
    at band `ℓ`, rescaled, restricted to the class; mode expansion with the phases of
    `genFiniteModelMode`; the synthesis
    packets normalized by their mode decay; band pieces leave the class part unchanged
    (`b = 1` on `2^{e₁ℓ}[3/4, 2^{e₁}+1/4]`); exhaustion of packets, then modes, then
    scales on a bounded box; dominated convergence over boxes. -/
theorem k12mc_transfer (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) :
    ∃ o ∈ orientations, ∃ (A c' W : ℝ) (a' : Fin 3) (b : ℝ → ℂ) (rb : Bool),
      0 < A ∧ 512 ≤ c' ∧ c' < 2048 ∧ 0 ≤ W ∧ smoothCompact b (Ioo (1/2 : ℝ) 5) ∧
      ∀ (f f' : SchwartzMap Plane ℂ), (∀ x, f' x = f (k12dRefl rb false x)) →
      ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      ∃ (n : ℕ) (ell : Fin n → ℤ), Function.Injective ell ∧
      ∀ fi : Fin n → SchwartzMap Plane ℂ, (∀ i, k12mcBand b (e₁ : ℤ) (ell i) f' (fi i)) →
      ∀ τ : Plane → ℚ, Measurable τ → (∀ x, τ x ∈ T) →
      ∀ (g : Plane → ℂ) (S : Set Plane), Measurable g → volume S < ∞ → dominated g S →
      ∀ X : ℝ, 0 ≤ X →
      (∀ g' : Plane → ℂ, Measurable g' → (∀ x, ‖g' x‖ ≤ ‖g x‖) →
        ∀ (ν : ℤ) (ell' : Fin n → ℤ) (P : Fin n → Finset Tile)
          (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (band : Plane → Fin n) (N : Plane → ℝ),
        (∀ i, GenPacketFamily A o.σ c' a' (P i) (φ i) ∧
          GenPacketFamily A o.σ c' a' (P i) (ψ i)) →
        (∀ i, MeasurableSet {x | band x = i}) → Measurable N →
        (∀ x, pow2 (-(o.e₁ * ell' (band x))) * N x ∈ Icc 1 o.Nmax) →
        ‖coeff (genMultibandModel ν (fun v ↦ β (v / 32)) o.γ o.e₀ o.e₁ ell' P φ ψ fi band N)
            (fun x ↦ g' (k12dRefl rb false x))‖ ≤ (1 + |(ν : ℝ)|) * X) →
      ‖coeff (fun x ↦ k12mCls β χ₀ e₀ e₁ κ (τ x : ℝ) f x) g‖ ≤ W * X := by
  by_cases hact : k12tActive β χ₀ κ
  · obtain ⟨A, K, w, hA, hw0, hws, hrep⟩ := k12t_rep_core β hβ e₀ e₁ he χ₀ hχ κ hact
    obtain ⟨hc1, hc2, -⟩ := k12t_sep_bounds hβ hχ κ hact
    refine ⟨k12tOri e₀ (decide (0 < k12tSep κ)), k12tOri_mem _ _, A, |k12tSep κ|,
      (K : ℝ) * ∑' ν, w ν * (1 + |(ν : ℝ)|), κ.1, k12tBand, !decide (0 < k12tSep κ), hA,
      by linarith, by linarith,
      mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun ν ↦ mul_nonneg (hw0 ν) (by positivity)),
      k12t_band_smooth, ?_⟩
    intro f f' hf' T hT
    obtain ⟨n, ell, hell, hrest⟩ := hrep f f' hf' T hT
    refine ⟨n, ell, hell, fun fi hfi τ hτ hτT g S hg hS hgS X hX hmod ↦ ?_⟩
    obtain ⟨gR, d, hgR, hgRle, hd, hlim⟩ := hrest fi hfi τ hτ hτT g S hg hS hgS
    refine k12t_glue w hw0 hws _ g X ?_ gR hgR hgRle d hd _ hlim
    rintro g' hg' hle ν z ⟨ell', P, φ, ψ, band, N, hP, hb, hN, hNr, rfl⟩
    exact hmod g' hg' hle ν ell' P φ ψ band N hP hb hN hNr
  · refine ⟨k12tOri e₀ true, k12tOri_mem _ _, 1, 512, 0, 0, k12tBand, false, one_pos,
      le_rfl, by norm_num, le_rfl, k12t_band_smooth, ?_⟩
    intro f f' _ T _
    refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun fi _ τ _ _ g S _ _ _ X _ _ ↦ ?_⟩
    have h0 : (fun x ↦ k12mCls β χ₀ e₀ e₁ κ (τ x : ℝ) f x) = fun _ ↦ 0 :=
      funext fun x ↦ k12t_inactive_cls β χ₀ e₀ e₁ κ hact _ _ x
    rw [h0]
    simp [coeff]

/-! ## Elementary facts -/

lemma k12mc_l2_dom (h : Plane → ℂ) (S : Set Plane) (hS : MeasurableSet S)
    (hSf : volume S < ∞) (hd : dominated h S) : l2Sq h ≤ volumeR S := by
  unfold l2Sq
  have hle : ∀ x, ‖h x‖ ^ 2 ≤ S.indicator (1 : Plane → ℝ) x := by
    intro x
    have := hd x
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx] at this
      rw [indicator_of_mem hx, Pi.one_apply]
      have h0 := norm_nonneg (h x)
      nlinarith
    · rw [ite_eq_right hx] at this
      rw [indicator_of_notMem hx]
      have h0 : ‖h x‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [h0]; norm_num
  have hint : Integrable (S.indicator (1 : Plane → ℝ)) volume :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSf.ne)
  calc ∫ x, ‖h x‖ ^ 2 ≤ ∫ x, S.indicator (1 : Plane → ℝ) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) hint (ae_of_all _ hle)
    _ = volumeR S := by rw [integral_indicator_one hS]; rfl

lemma k12mc_eLp_dom (h : Plane → ℂ) (hm : AEStronglyMeasurable h volume) (S : Set Plane)
    (hS : MeasurableSet S) (hd : dominated h S) (q : ℝ)
    (hq : 0 ≤ q) : eLpNorm h (ENNReal.ofReal q) volume ≤ volume S ^ (1 / q) := by
  have hmono : eLpNorm h (ENNReal.ofReal q) volume ≤
      eLpNorm (S.indicator fun _ ↦ (1 : ℝ)) (ENNReal.ofReal q) volume := by
    refine eLpNorm_mono hm fun x ↦ ?_
    have := hd x
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx] at this; simpa [hx] using this
    · rw [ite_eq_right hx] at this; simpa [hx] using this
  refine hmono.trans ((eLpNorm_indicator_const_le (1 : ℝ) _ hS.nullMeasurableSet).trans ?_)
  simp [ENNReal.toReal_ofReal hq]

/-- **Class bound** (applying the model bound).  For a fixed class `κ = (a, parity, d)`
    the class part `k12mCls κ`, evaluated at any measurable selector `τ` with values in the
    finite parameter set `T`, has the restricted weak-type bound with the major subset `G'`
    of `GenRestrictedModelBound`:

    * separation `c = d - gridShift a m` (fixed by the class; `639 < |c| < 1793` wherever the
      class is nonzero, `finite_rational_separation_classes`); orientation by the sign of `c`
      (Type L: `σ = 1`, Type R: `σ = -1` after the horizontal reflection), curve `γ = √` resp.
      `(·)²` for `(e₀,e₁) = (1,2)` resp. `(2,1)`; `Φ = β(·/32)`;
    * inputs: the vertical band pieces of `f` for the finitely many bands of `T` (vertical
      frequencies `2^{e₁ℓ}[3/4, 2^{e₁}+1/4]`), which leave the class parts unchanged; the
      `B` hypotheses of the model bound from Plancherel and finite overlap (`l2Sq`) and from
      part (b) of `vector_countable_and_exceptional_envelope` plus a
      vertical Littlewood–Paley square-function bound in `L^{p₀}` (envelope);
    * selector `N = k12mN e₁ (τ x)` in `[1, 2^{e₁}) ⊆ [1, Nmax]`, `band x = bandIndex (τ x)`;
    * mode expansion (`selector_cell_fourier_modes`) with decay `(1+|ν|)^{-3}` against the
      factor `C (1+|ν|)` of the model bound; packet expansion (`k12sRepBC` (c)), exhaustion of
      packets, modes and scales, Fatou on boxes; parabolic rescaling of the bands.

    The constant may depend on the class but not on `F, f, T, τ, G₀`. -/
theorem k12m_class_bound (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (χ₀ : Fin 3 → Bool → ℝ → ℝ)
    (hχ : IsK03Partition χ₀) (κ : k12mIdx) :
    ∃ C > 0, ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      ∀ τ : Plane → ℚ, Measurable τ → (∀ x, τ x ∈ T) →
      ∀ G₀ : Set Plane, finitePositive G₀ →
      ((p < 2 ∧ volume F ≤ volume G₀) ∨ (2 < p ∧ volume G₀ ≤ volume F)) →
      ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G₀ ∧ volume G₀ / 2 ≤ volume G' ∧
        ∀ g : Plane → ℂ, Measurable g → dominated g G' →
          ENNReal.ofReal ‖coeff (fun x ↦ k12mCls β χ₀ e₀ e₁ κ (τ x : ℝ) f x) g‖ ≤
            ENNReal.ofReal C * volume F ^ (1/p) * volume G₀ ^ (1 - 1/p) := by
  have hp₀ : 1 < p₀ := by rcases hexp with ⟨h1, -, -⟩ | ⟨h1, h2⟩ <;> linarith
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  have he1 : (1 : ℤ) ≤ (e₁ : ℤ) := by rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  obtain ⟨o, ho, A, c', W, a', b, rb, hA, hc1, hc2, hW, hb, htr⟩ :=
    k12mc_transfer β hβ e₀ e₁ he χ₀ hχ κ
  obtain ⟨Cl, hCl, hl2⟩ := k12mc_band_l2 b hb (e₁ : ℤ) he1
  obtain ⟨Cv, hCv, hvlp⟩ := k12mc_vertical_lp p₀ hp₀ b hb (e₁ : ℤ) he1
  set B : ℝ := max Cl Cv with hBdef
  have hB : 0 < B := lt_max_of_lt_left hCl
  obtain ⟨hΦ, hΦ1⟩ := k11e_Phi hβ
  obtain ⟨CK, hCK, hK⟩ := hmodel o ho A B c' a' (fun v ↦ β (v / 32)) hA hB hc1 hc2 hΦ hΦ1
  refine ⟨W * CK + 1, by positivity, ?_⟩
  intro F f hF hFfin hdom hF0 T hT τ hτ hτT G₀ hG hr
  set L := k12dRefl rb false with hL
  set f' : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.toContinuousLinearEquiv f with hf'def
  have hf' : ∀ x, f' x = f (L x) := fun x ↦ rfl
  obtain ⟨n, ell, hinj, htr2⟩ := htr f f' hf' T hT
  choose fi hfi using fun i : Fin n ↦ k12mc_band_exists hb (e₁ : ℤ) (ell i) f'
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hmps : MeasurePreserving L.symm volume volume := L.symm.measurePreserving
  have hLm : Measurable L := L.continuous.measurable
  have hLsm : Measurable L.symm := L.symm.continuous.measurable
  set F' := L ⁻¹' F with hF'def
  set G := L ⁻¹' G₀ with hGdef
  have hvF : volume F' = volume F := hmp.measure_preimage hF.nullMeasurableSet
  have hvG : volume G = volume G₀ := hmp.measure_preimage hG.1.nullMeasurableSet
  have hdom' : dominated f' F' := fun x ↦ by
    rw [hf']; exact hdom (L x)
  have hF'p : finitePositive F' := ⟨hLm hF, hvF ▸ hF0, hvF ▸ hFfin⟩
  have hGp : finitePositive G := ⟨hLm hG.1, hvG ▸ hG.2.1, hvG ▸ hG.2.2⟩
  have hr' : (p < 2 ∧ volume F' ≤ volume G) ∨ (2 < p ∧ volume G ≤ volume F') := by
    rw [hvF, hvG]; exact hr
  have hl2' : ∑ i, l2Sq (fi i) ≤ B * volumeR F' := by
    refine (hl2 n ell hinj f' fi hfi).trans ?_
    have h1 := k12mc_l2_dom f' F' hF'p.1 hF'p.2.2 hdom'
    have h2 : 0 ≤ l2Sq f' := integral_nonneg fun x ↦ by positivity
    calc Cl * l2Sq f' ≤ B * l2Sq f' := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
      _ ≤ B * volumeR F' := mul_le_mul_of_nonneg_left h1 hB.le
  obtain ⟨hmem, hnorm⟩ := hvlp n ell hinj f' fi hfi
  have hnorm' : eLpNorm (exceptionalEnvelope fi) (ENNReal.ofReal p₀) volume ≤
      ENNReal.ofReal B * volume F' ^ (1 / p₀) := by
    refine hnorm.trans ?_
    gcongr
    · exact le_max_right _ _
    · exact k12mc_eLp_dom f' f'.continuous.aestronglyMeasurable F' hF'p.1 hdom' p₀ (by linarith)
  obtain ⟨G'', hG''m, hG''s, hG''v, hG''b⟩ := hK n fi F' G hF'p hGp hr' hl2' hmem hnorm'
  have hmemG : ∀ x, L x ∈ L.symm ⁻¹' G'' ↔ x ∈ G'' := fun x ↦ by
    simp [Set.mem_preimage]
  refine ⟨L.symm ⁻¹' G'', hLsm hG''m, ?_, ?_, fun g hg hgd ↦ ?_⟩
  · intro y hy
    have h1 : L.symm y ∈ G := hG''s hy
    have h2 : L (L.symm y) ∈ G₀ := h1
    simpa using h2
  · rw [hmps.measure_preimage hG''m.nullMeasurableSet, ← hvG]; exact hG''v
  set X : ℝ := CK * volumeR F ^ (1 / p) * volumeR G₀ ^ (1 - 1 / p) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    have h1 : 0 ≤ volumeR F ^ (1 / p) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have h2 : 0 ≤ volumeR G₀ ^ (1 - 1 / p) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    positivity
  have hG'fin : volume (L.symm ⁻¹' G'') < ∞ := by
    rw [hmps.measure_preimage hG''m.nullMeasurableSet]
    exact (measure_mono hG''s).trans_lt hGp.2.2
  have key := htr2 fi hfi τ hτ hτT g _ hg hG'fin hgd X hX0 (by
    intro g' hg' hle ν ell' P φ ψ band N hP hband hN hsel
    have hgd' : dominated (fun x ↦ g' (L x)) G'' := by
      intro x
      have h1 := hgd (L x)
      have h2 := hle (L x)
      by_cases hx : x ∈ G''
      · have hx' : L x ∈ L.symm ⁻¹' G'' := (hmemG x).2 hx
        rw [ite_eq_left hx' ] at h1; rw [ite_eq_left hx]; exact h2.trans h1
      · have hx' : L x ∉ L.symm ⁻¹' G'' := fun h ↦ hx ((hmemG x).1 h)
        rw [ite_eq_right hx'] at h1; rw [ite_eq_right hx]; exact h2.trans h1
    have hb := hG''b ν ell' P φ ψ band N (fun x ↦ g' (L x)) hP hband hN hsel (hg'.comp hLm)
      hgd'
    have hvRF : volumeR F' = volumeR F := by unfold volumeR; rw [hvF]
    have hvRG : volumeR G = volumeR G₀ := by unfold volumeR; rw [hvG]
    rw [hvRF, hvRG] at hb
    refine hb.trans (le_of_eq ?_)
    rw [hX]; ring)
  -- convert to `ℝ≥0∞`
  have hFt : volume F ≠ ∞ := hFfin.ne
  have hGt : volume G₀ ≠ ∞ := hG.2.2.ne
  have hq1 : 0 ≤ 1 / p := by positivity
  have hq2 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp.le
  have hvF0 : 0 ≤ volumeR F := ENNReal.toReal_nonneg
  have hvG0 : 0 ≤ volumeR G₀ := ENNReal.toReal_nonneg
  calc ENNReal.ofReal ‖coeff (fun x ↦ k12mCls β χ₀ e₀ e₁ κ (τ x : ℝ) f x) g‖
      ≤ ENNReal.ofReal (W * X) := ENNReal.ofReal_le_ofReal key
    _ ≤ ENNReal.ofReal ((W * CK + 1) * volumeR F ^ (1 / p) * volumeR G₀ ^ (1 - 1 / p)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hX]
        have h3 : 0 ≤ volumeR F ^ (1 / p) * volumeR G₀ ^ (1 - 1 / p) := by positivity
        nlinarith
    _ = ENNReal.ofReal (W * CK + 1) * volume F ^ (1/p) * volume G₀ ^ (1 - 1/p) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hvF0 hq1, ← ENNReal.ofReal_rpow_of_nonneg hvG0 hq2]
        unfold volumeR
        rw [ENNReal.ofReal_toReal hFt, ENNReal.ofReal_toReal hGt]

/-! ## Assembly -/

/-- **Main part** (applying the model bound). -/
theorem k12s_main_of_rep (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1))
    (_hBC : ∀ χ₀ ρ b₀, k12sAux χ₀ ρ b₀ → k12sRepBC β χ₀ ρ b₀ e₀ e₁) :
    ∃ (K : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 < C₁ ∧
      ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁
        (fun t x ↦ ENNReal.ofReal ‖k12s_main β e₀ e₁ (t : ℝ) f x‖) := by
  have hp : 0 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  obtain ⟨χ₀, hχ⟩ := smooth_three_grid_frequency_partition.1
  have hcb := fun κ ↦ k12m_class_bound p p₀ hexp hmodel β hβ e₀ e₁ he χ₀ hχ κ
  choose C hC0 hC using hcb
  set C₁ : ℝ := 1 + ∑ κ, C κ with hC₁
  have hCle : ∀ κ, C κ ≤ C₁ := fun κ ↦ by
    have := Finset.single_le_sum (f := C) (fun κ _ ↦ (hC0 κ).le) (Finset.mem_univ κ)
    linarith
  refine ⟨Fintype.card k12mIdx, 0, C₁, le_rfl,
    by have := Finset.sum_nonneg (fun κ (_ : κ ∈ Finset.univ) ↦ (hC0 κ).le); linarith, fun F f hF hFfin hdom hF0 T hT ↦ ?_⟩
  obtain ⟨hm, B, hB⟩ := k12m_cls_meas_bound hβ hχ e₀ e₁ f
  refine k12m_split_of_classes hp _ (fun κ t x ↦ k12mCls β χ₀ e₀ e₁ κ (t : ℝ) f x)
    (fun κ t ↦ hm κ t) B (fun κ t x ↦ hB κ t x) ?_ ?_
  · intro t _ x
    rw [k12m_main_eq hβ hχ e₀ e₁ (t : ℝ) f x]
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans (le_of_eq ?_)
    exact ENNReal.ofReal_sum_of_nonneg fun κ _ ↦ norm_nonneg _
  · intro κ τ hτ hτT G₀ hG hr
    obtain ⟨G', h1, h2, h3, h4⟩ := hC κ F f hF hFfin hdom hF0 T hT τ hτ hτT G₀ hG hr
    refine ⟨G', h1, h2, h3, fun g hg hgd ↦ (h4 g hg hgd).trans ?_⟩
    gcongr
    exact hCle κ

/-- The first cone splits, given its representation in the orientation `(e₀, e₁)`. -/
lemma k12s_cone_split_of_rep (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1))
    (hrep : (∀ χ₀ ρ b₀, k12sAux χ₀ ρ b₀ → k12sRepBC β χ₀ ρ b₀ e₀ e₁) ∧ k12sRepE β e₀ e₁) :
    ∃ (K : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 < C₁ ∧
      ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁
        (fun t x ↦ ENNReal.ofReal ‖k12d_cone β k12dCone1 e₀ e₁ (t : ℝ) f x‖) := by
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  obtain ⟨Cb, hCb, hb⟩ := k12s_bounded_of_rep β hβ e₀ e₁ he p hp
  obtain ⟨K, C₀, C₁, hC₀, hC₁, hm⟩ := k12s_main_of_rep p p₀ hexp hmodel β hβ e₀ e₁ he hrep.1
  refine ⟨0 + K, Cb + C₀, max C₁ C₁, by positivity, lt_max_of_lt_left hC₁,
    fun F f hF hFfin hdom hF0 T hT ↦ ?_⟩
  have s1 : k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T 0 Cb C₁
      (fun t x ↦ ENNReal.ofReal ‖k12s_bnd β e₀ e₁ (t : ℝ) f x‖) :=
    k12d_split_of_bound C₁ (fun t ↦ k12s_bnd_meas hβ e₀ e₁ t f) (hb f T hT)
  have hs := k12d_split_add hp.le hCb hC₀ s1 (hm F f hF hFfin hdom hF0 T hT)
  refine k12d_split_mono (fun t _ ↦ ae_of_all _ fun x ↦ ?_) hs
  rw [k12s_cone_eq hβ, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), add_comm]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

/-- **First cone in either coordinate orientation** (the analytic core of
    `complete_discretization_given_orientation_bound`): the cone partition and the horizontal
    telescoping split the cone into the bounded part (`k12s_bounded_of_rep`) and the main part
    (`k12s_main_of_rep`); the representation is `first_cone_constructed_packet_representation`
    for `(1,2)` and
    `k12s_second_cone_representation` for `(2,1)`. -/
theorem k12d_cone_split (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) (e₀ e₁ : ℕ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) :
    ∃ (K : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 < C₁ ∧
      ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁
        (fun t x ↦ ENNReal.ofReal ‖k12d_cone β k12dCone1 e₀ e₁ (t : ℝ) f x‖) := by
  refine k12s_cone_split_of_rep p p₀ hexp hmodel β hβ e₀ e₁ he ?_
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact k12s_rep_12 β hβ
  · exact k12s_second_cone_representation β hβ

lemma k12d_swap_symm (η : Plane) : k11eSwap.symm η = k11eSwap η := by
  have h0 := k11e_swap0 (k11eSwap.symm η)
  have h1 := k11e_swap1 (k11eSwap.symm η)
  rw [LinearIsometryEquiv.apply_symm_apply] at h0 h1
  ext i; fin_cases i
  · simp [k11e_swap0, ← h1]
  · simp [k11e_swap1, ← h0]

/-- Coordinate interchange exchanges the roles of the two indices and exponents. -/
lemma k12d_coneSym_swap (β : ℝ → ℂ) (S : ℕ → ℕ → Prop) (e₀ e₁ : ℕ) (t : ℝ) (ξ : Plane) :
    k12d_coneSym β S e₀ e₁ t ξ = k12d_coneSym β (fun j k ↦ S k j) e₁ e₀ t (k11eSwap ξ) := by
  unfold k12d_coneSym
  rw [k11e_swap0, k11e_swap1]
  congr 1
  refine (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) _).symm.trans (tsum_congr fun jk ↦ ?_)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  by_cases h : S jk.2 jk.1 <;> simp [h, mul_comm]

/-- The second cone is the first cone of the interchanged curve, for the swapped input. -/
lemma k12d_cone2_eq (β : ℝ → ℂ) (t : ℝ) (f : Plane → ℂ) (x : Plane) :
    k12d_cone β k12dCone1 2 1 t (fun z ↦ f (k11eSwap z)) (k11eSwap.symm x) =
      k12d_cone β k12dCone2 1 2 t f x := by
  unfold k12d_cone
  rw [k12d_transport_integral, LinearIsometryEquiv.apply_symm_apply]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  simp only [k12d_swap_symm]
  rw [k12d_coneSym_swap β k12dCone2 1 2 t η]
  rfl

/-- **The `(1,1)` band corner splits**: cone split, the second cone by coordinate
    interchange, the comparable scales by `k12d_diag_bound`. -/
theorem k12d_corner11_split (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ (K : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 < C₁ ∧
      ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K C₀ C₁
        (fun t x ↦ ENNReal.ofReal ‖k12d_corner β 1 1 (t : ℝ) f x‖) := by
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  obtain ⟨B, hB⟩ := k12d_coneSym_meas_bound β hβ
  obtain ⟨K₁, C₀₁, C₁₁, h01, h11, hc1⟩ :=
    k12d_cone_split p p₀ hexp hmodel β hβ 1 2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨K₂, C₀₂, C₁₂, h02, h12, hc2⟩ :=
    k12d_cone_split p p₀ hexp hmodel β hβ 2 1 (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨Cd, hCd, hd⟩ := k12d_diag_bound β hβ p hp
  refine ⟨K₁ + K₂ + 0, C₀₁ + C₀₂ + Cd, max (max C₁₁ C₁₂) C₁₁, by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left h11), fun F f hF hFfin hdom hF0 T hT ↦ ?_⟩
  have s1 := hc1 F f hF hFfin hdom hF0 T hT
  have s2 : k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T K₂ C₀₂ C₁₂
      (fun t x ↦ ENNReal.ofReal ‖k12d_cone β k12dCone2 1 2 (t : ℝ) f x‖) := by
    have h := k12d_split_iso k11eSwap
      (fun g t x ↦ ENNReal.ofReal ‖k12d_cone β k12dCone1 2 1 (t : ℝ) g x‖) hc2
      F f hF hFfin hdom hF0 T hT
    refine k12d_split_mono (fun t _ ↦ ae_of_all _ fun x ↦ le_of_eq ?_) h
    simp only [k12d_cone2_eq]
  have s3 : k12d_Split p (volume F) (eLpNorm f (ENNReal.ofReal p) volume) T 0 Cd C₁₁
      (fun t x ↦ ENNReal.ofReal ‖k12d_cone β k12dDiag 1 2 (t : ℝ) f x‖) := by
    refine k12d_split_of_bound C₁₁ (fun t ↦ ?_) (hd f T hT)
    exact (k12_multiplier_continuous _ (hB k12dDiag 1 2 t).1 B (hB k12dDiag 1 2 t).2
      f).norm.measurable.ennreal_ofReal
  have hs := k12d_split_add hp.le (by positivity) hCd.le (k12d_split_add hp.le h01 h02 s1 s2) s3
  refine k12d_split_mono (fun t _ ↦ ae_of_all _ fun x ↦ ?_) hs
  have hI : ∀ S : ℕ → ℕ → Prop, Integrable (fun ξ ↦ k12d_coneSym β S 1 2 (t : ℝ) ξ *
      fourier2 f ξ * character (x 0 * ξ 0 + x 1 * ξ 1)) := fun S ↦
    k12d_int _ (hB S 1 2 t).1 B (hB S 1 2 t).2 f x
  have e : k12d_corner β 1 1 (t : ℝ) f x = k12d_cone β k12dCone1 1 2 (t : ℝ) f x +
      k12d_cone β k12dCone2 1 2 (t : ℝ) f x - k12d_cone β k12dDiag 1 2 (t : ℝ) f x := by
    unfold k12d_corner k12d_cone
    simp only [k12d_corner_cone_identity β hβ, add_mul, sub_mul]
    refine (integral_sub ((hI k12dCone1).add (hI k12dCone2)) (hI k12dDiag)).trans ?_
    congr 1
    exact integral_add (hI k12dCone1) (hI k12dCone2)
  rw [e]
  refine (ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _))).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Core analytic decomposition** (reduced to the four corners, the cone split and the
    selector step). -/
theorem k12c_decomposition (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ (K : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 < C₁ ∧
      ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → 0 < volume F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) →
      ∃ (E : Plane → ℝ≥0∞) (M : Fin K → Plane → ℝ≥0∞),
        Measurable E ∧ (∀ k, Measurable (M k)) ∧
        (∀ᵐ x, k12_cornerMax β T f x ≤ E x + ∑ k, M k x) ∧
        nonnegativeLpNorm volume p E ≤ ENNReal.ofReal C₀ * eLpNorm f (ENNReal.ofReal p) volume ∧
        ∀ k, ∀ G₀ : Set Plane, finitePositive G₀ →
          ((p < 2 ∧ volume F ≤ volume G₀) ∨ (2 < p ∧ volume G₀ ≤ volume F)) →
          ∃ G₀' : Set Plane, MeasurableSet G₀' ∧ G₀' ⊆ G₀ ∧ volume G₀ / 2 ≤ volume G₀' ∧
            (∫⁻ x in G₀', M k x) ≤
              ENNReal.ofReal C₁ * volume F ^ (1/p) * volume G₀ ^ (1 - 1/p) := by
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  obtain ⟨K, C₀, C₁, hC₀, hC₁, h11⟩ := k12d_corner11_split p p₀ hexp hmodel β hβ
  refine ⟨K + K + (K + K), C₀ + C₀ + (C₀ + C₀), C₁, by positivity, hC₁,
    fun F f hF hFfin hdom hF0 T hT ↦ ?_⟩
  have hc := fun b₀ b₁ ↦ k12d_corner_split β hβ K C₀ C₁ h11 b₀ b₁ F f hF hFfin hdom hF0 T hT
  have hsum := k12d_split_add hp.le (by positivity) (by positivity)
    (k12d_split_add hp.le hC₀ hC₀ (hc false false) (hc false true))
    (k12d_split_add hp.le hC₀ hC₀ (hc true false) (hc true true))
  simp only [max_self] at hsum
  have hmono := k12d_split_mono (V := fun t x ↦ ENNReal.ofReal ‖cornerPartial β (t : ℝ) f x‖)
    (fun t _ ↦ ae_of_all _ fun x ↦ ?_) hsum
  · obtain ⟨E, M, hEm, hMm, hle, hEp, hMaj⟩ := k12d_select
      (fun t ↦ (k12_cornerPartial_continuous β hβ t f).norm.measurable.ennreal_ofReal) hmono
    exact ⟨E, M, hEm, hMm, hle, hEp, hMaj⟩
  · rw [k12d_cornerPartial_eq β hβ]
    refine (ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _)))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Core of the discretization (the limit/exhaustion argument).  In the nontrivial measure
    regime the finite maximum of the band-corner terms satisfies the major-subset estimate.
    Proof: fix `T`; least maximizing selector; cone split with finite rectangular sums; the
    comparable-scale part by `diagonal_rubio_vector_bound`; the first cone by
    `first_cone_constructed_packet_representation`, Type R by a horizontal reflection, the
    second cone by coordinate interchange, each class bounded by the hypothesis `hmodel`;
    sum modes using the mode decay; exhaust packet centers, modes, scales; dominated
    convergence and Fatou; parabolic rescaling. -/
theorem k12_corner_major_regular (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ C > 0, ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) → ∀ G : Set Plane, finitePositive G →
      ((p < 2 ∧ volume F ≤ volume G) ∨ (2 < p ∧ volume G ≤ volume F)) →
      ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G ∧ volume G / 2 ≤ volume G' ∧
        (∫⁻ x in G', k12_cornerMax β T f x) ≤
          ENNReal.ofReal C * (volume F) ^ (1/p) * (volume G) ^ (1 - 1/p) := by
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨K, C₀, C₁, hC₀, hC₁, hdec⟩ := k12c_decomposition p p₀ hexp hmodel β hβ
  obtain ⟨C₂, hC₂, hL2⟩ := k12_corner_L2 β hβ
  refine ⟨C₀ + 2 * C₁ * ((K:ℝ) + 1) * (8 * ((K:ℝ) + 1)) ^ (1/p) + 8 * ((K:ℝ) + 1) * C₂,
    by positivity, fun F f hF hFfin hdom T hT G hG hreg ↦ ?_⟩
  rcases eq_or_ne (volume F) 0 with h0 | h0
  · refine ⟨G, hG.1, subset_rfl, ENNReal.half_le_self, ?_⟩
    simp only [k12c_null β F f hdom h0 T, lintegral_zero]
    exact zero_le
  obtain ⟨E, M, hEm, hMm, hle, hEp, hcls⟩ :=
    hdec F f hF hFfin hdom (pos_iff_ne_zero.2 h0) T hT
  have hE : (∫⁻ x in G, E x) ≤ ENNReal.ofReal C₀ * volume F ^ (1/p) * volume G ^ (1 - 1/p) := by
    refine (k12c_holder E hEm.aemeasurable p hp G).trans ?_
    gcongr
    exact hEp.trans (by gcongr; exact k12_eLpNorm_dominated f F hF hdom p hp0)
  have hL2' : p < 2 → (∫⁻ x in G, k12_cornerMax β T f x) ≤
      ENNReal.ofReal C₂ * volume F ^ (1/2:ℝ) * volume G ^ (1/2:ℝ) := by
    intro _
    have h := k12c_holder _ (k12_cornerMax_measurable β hβ T f).aemeasurable 2
      (by norm_num) G
    have h2 : (1:ℝ) - 1/2 = 1/2 := by norm_num
    rw [h2] at h
    refine h.trans ?_
    gcongr
    refine (hL2 f T hT).trans ?_
    gcongr
    have := k12_eLpNorm_dominated f F hF hdom 2 (by norm_num)
    simpa using this
  exact k12c_combine p hp K C₀ C₁ C₂ hC₀ hC₁ hC₂.le F G hFfin (pos_iff_ne_zero.2 h0) hG hreg
    _ E M hMm hle hE hL2' hcls

/-- The major-subset estimate for the corner maximum in every measure regime. -/
theorem k12_corner_major (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ C > 0, ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) → ∀ G : Set Plane, finitePositive G →
      ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G ∧ volume G / 2 ≤ volume G' ∧
        (∫⁻ x in G', k12_cornerMax β T f x) ≤
          ENNReal.ofReal C * (volume F) ^ (1/p) * (volume G) ^ (1 - 1/p) := by
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  obtain ⟨C₁, hC₁, h₁⟩ := k12_corner_major_regular p p₀ hexp hmodel β hβ
  obtain ⟨C₂, hC₂, h₂⟩ := k12_corner_L2 β hβ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun F f hF hFfin hdom T hT G hG ↦ ?_⟩
  by_cases hreg : (p < 2 ∧ volume F ≤ volume G) ∨ (2 < p ∧ volume G ≤ volume F)
  · obtain ⟨G', a, b, c, d⟩ := h₁ F f hF hFfin hdom T hT G hG hreg
    refine ⟨G', a, b, c, d.trans ?_⟩
    gcongr; exact le_max_left _ _
  · refine ⟨G, hG.1, subset_rfl, ENNReal.half_le_self, ?_⟩
    have hreg' : (p < 2 ∧ volume G ≤ volume F) ∨ (2 < p ∧ volume F ≤ volume G) := by
      push Not at hreg
      rcases hexp with ⟨-, -, h2⟩ | ⟨h2, -⟩
      · exact Or.inl ⟨h2, (hreg.1 h2).le⟩
      · exact Or.inr ⟨h2, (hreg.2 h2).le⟩
    refine (k12_l2_regime _ (k12_cornerMax_measurable β hβ T f) C₂ p hp f F G hF hFfin
      hdom hG (h₂ f T hT) hreg').trans ?_
    gcongr; exact le_max_right _ _

/-- Restricted weak type of the corner maximum, by `major_subset_to_restricted_weak`. -/
theorem k12_corner_restricted (p p₀ : ℝ)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hmodel : AllGenFiniteModelBounds p p₀) (β : ℝ → ℂ) (hβ : IsK01Cutoff β) :
    ∃ C > 0, ∀ (F : Set Plane) (f : SchwartzMap Plane ℂ), MeasurableSet F → volume F < ∞ →
      dominated f F → ∀ T : Finset ℚ, (∀ t ∈ T, 0 < t) → ∀ a > 0,
        volume {x | ENNReal.ofReal a < k12_cornerMax β T f x} ≤
          ENNReal.ofReal ((C / a) ^ p) * volume F := by
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  obtain ⟨C, hC, hmaj⟩ := k12_corner_major p p₀ hexp hmodel β hβ
  refine ⟨2 * C, by positivity, fun F f hF hFfin hdom T hT a ha ↦ ?_⟩
  have hfin := k12_cornerMax_ne_top β T f
  have hM : Measurable fun x ↦ (k12_cornerMax β T f x).toReal :=
    (k12_cornerMax_measurable β hβ T f).ennreal_toReal
  have hmajor : ∀ G : Set Plane, finitePositive G →
      ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G ∧ volume G / 2 ≤ volume G' ∧
        (∫⁻ x in G', ENNReal.ofReal ((k12_cornerMax β T f x).toReal)) ≤
          ENNReal.ofReal C * (volume F) ^ (1/p) * (volume G) ^ (1 - 1/p) := by
    intro G hG
    obtain ⟨G', h1, h2, h3, h4⟩ := hmaj F f hF hFfin hdom T hT G hG
    refine ⟨G', h1, h2, h3, ?_⟩
    simp_rw [ENNReal.ofReal_toReal (hfin _)]
    exact h4
  have hD := major_subset_to_restricted_weak (fun x ↦ (k12_cornerMax β T f x).toReal) F p C hM
    hFfin hp hC hmajor a ha
  have hset : {x | ENNReal.ofReal a < k12_cornerMax β T f x} =
      {x | a < (k12_cornerMax β T f x).toReal} := by
    ext x; exact ENNReal.ofReal_lt_iff_lt_toReal ha.le (hfin x)
  rw [hset]
  convert hD using 4

lemma k12_real_ineq (C₁ C₂ a p : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (ha : 0 < a) (hp : 1 ≤ p) :
    (C₁ / (a/2)) ^ p + (C₂ / (a/2)) ^ p ≤ (8 * (C₁ + C₂) / a) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  set y := 2 * (C₁ + C₂) / a with hy
  have hy0 : 0 ≤ y := by positivity
  have e1 : (C₁ / (a/2)) ^ p ≤ y ^ p := by
    apply Real.rpow_le_rpow (by positivity) _ hp0
    rw [hy, div_div_eq_mul_div, div_le_div_iff_of_pos_right ha]; linarith
  have e2 : (C₂ / (a/2)) ^ p ≤ y ^ p := by
    apply Real.rpow_le_rpow (by positivity) _ hp0
    rw [hy, div_div_eq_mul_div, div_le_div_iff_of_pos_right ha]; linarith
  have e3 : (2:ℝ) ≤ 2 ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
  have e4 : (8 * (C₁ + C₂) / a) ^ p ≥ (2 * y) ^ p := by
    apply Real.rpow_le_rpow (by positivity) _ hp0
    rw [hy]; field_simp; nlinarith
  rw [Real.mul_rpow (by norm_num) hy0] at e4
  nlinarith [Real.rpow_nonneg hy0 p]

/-- Given the four-orientation model bound `AllGenFiniteModelBounds` (with its uniform
    constants), the packet representation, the replacement terms and the comparable-scale
    bound, together with the limiting arguments, give the restricted bound for the actual
    finite rational parabolic maximum. -/
theorem complete_discretization_given_orientation_bound : ∀ p p₀ : ℝ,
    (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀) →
    AllGenFiniteModelBounds p p₀ → ∃ C > 0, FiniteRationalRestricted p C := by
  intro p p₀ hexp hmodel
  have hp : 1 < p := by rcases hexp with ⟨h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨β, hβ⟩ := annular_cutoff_with_grid_margin.1
  obtain ⟨C₁, hC₁, h₁⟩ := smooth_and_band_replacement_terms β hβ p hp
  obtain ⟨C₂, hC₂, h₂⟩ := k12_corner_restricted p p₀ hexp hmodel β hβ
  refine ⟨8 * (C₁ + C₂), by positivity, fun F f hF hFfin hdom T hT a ha ↦ ?_⟩
  have ha2 : 0 < a / 2 := by positivity
  have hsub : {x | ENNReal.ofReal a < finiteRationalMaximal T f x} ⊆
      {x | ENNReal.ofReal (a/2) < k12_errMax β T f x} ∪
        {x | ENNReal.ofReal (a/2) < k12_cornerMax β T f x} := by
    intro x hx
    by_contra hc
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    refine (not_lt.2 ?_) (show ENNReal.ofReal a < finiteRationalMaximal T f x from hx)
    calc finiteRationalMaximal T f x ≤ k12_errMax β T f x + k12_cornerMax β T f x :=
          k12_max_le β T f x
      _ ≤ ENNReal.ofReal (a/2) + ENNReal.ofReal (a/2) := add_le_add hc.1 hc.2
      _ = ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_add ha2.le ha2.le]; congr 1; ring
  have hE := k12_cheb (k12_errMax β T f) (k12_errMax_measurable β hβ T f) p C₁ (a/2) hp0 ha2
    hC₁ f F hF hdom (h₁ f T hT)
  have hK := h₂ F f hF hFfin hdom T hT (a/2) ha2
  calc volume {x | ENNReal.ofReal a < finiteRationalMaximal T f x}
      ≤ volume ({x | ENNReal.ofReal (a/2) < k12_errMax β T f x} ∪
          {x | ENNReal.ofReal (a/2) < k12_cornerMax β T f x}) := measure_mono hsub
    _ ≤ volume {x | ENNReal.ofReal (a/2) < k12_errMax β T f x} +
          volume {x | ENNReal.ofReal (a/2) < k12_cornerMax β T f x} := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((C₁ / (a/2)) ^ p) * volume F +
          ENNReal.ofReal ((C₂ / (a/2)) ^ p) * volume F := add_le_add hE hK
    _ = ENNReal.ofReal ((C₁ / (a/2)) ^ p + (C₂ / (a/2)) ^ p) * volume F := by
          rw [← add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((8 * (C₁ + C₂) / a) ^ p) * volume F := by
          gcongr; exact k12_real_ineq C₁ C₂ a p hC₁ hC₂ ha hp.le

end RectangleFourierSum.Internal.Discretization
