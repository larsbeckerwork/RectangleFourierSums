module

public import RectangleFourierSum.Discretization.GenModelTreeCore

@[expose] public section

/-! # Generalized model bounds from fiberwise removal

Uniform coefficient bounds, frequency freezing, local moments, greedy removal,
the glued filtration, slice-mass decomposition and layer estimates prove
`oriented_monotone_graph_model_proof` and `four_orientation_finite_model_bound`. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform

namespace RectangleFourierSum.Internal.Discretization
open RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ## Uniform bounds for remainder and mode coefficients -/

/-- Pointwise uniform bounds for the remainder and decoupling-mode coefficients of a
generalized packet family, at every frequency `ξ ∈ 3ω_p` (not only `ξ ∈ 3ω_p ∩ [1,4]`):
`|c_p^{γ(ξ)}(x)|² ≤ Cu ‖F‖²` and `|c_{p,m}^{γ(ξ)}(x)|² ≤ Cu (1+|m|)^{-20} ‖F‖²`.
Proof: from the envelopes `k15e2_env4x`, `k15e2_env5x` and `k14g_toB`: take `S = {(I,p)}` in
the summed bound, so `B I p ≤ C‖F‖²/|I|`, and `|I| ≥ 2^13 ≥ 1`. For the modes apply
`k15e2_env5x` to `η_m (1+|m|)^{10} / C₁₀` (bounded derivatives up to order 10 by `k15uDec`,
part 2 with `L = 10`; support in `[-29,29]` by part 1). -/
theorem k15e2_unif (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ)
    (hγ : OrientedCurve σ γ) (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (hη : k15uDec Φ η) :
    ∃ Cu > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (F : SchwartzMap Plane ℂ),
    GenPacketFamily A σ c a P φ → ∀ p ∈ P, ∀ x ξ : ℝ, ξ ∈ p.omega.dilate 3 →
      ‖remainderCoeff Φ φ F (γ ξ) p x‖ ^ 2 ≤ Cu * l2Sq (F : Plane → ℂ) ∧
      ∀ m : ℤ, ‖modeCoeff η φ F m (γ ξ) p x‖ ^ 2 ≤
        Cu * ((1 + |m| : ℝ) ^ (-10:ℤ)) ^ 2 * l2Sq (F : Plane → ℂ) := by
  obtain ⟨C4, hC4, hE4⟩ := k15e2_env4x A Φ hΦ
  choose Cd hCd hCdb using fun k : ℕ ↦ hη.2.1 k 10
  set Cm : ℝ := ∑ k ∈ Finset.range 11, Cd k with hCm
  have hCm0 : 0 < Cm := Finset.sum_pos (fun k _ ↦ hCd k) ⟨0, by simp⟩
  have hCdle : ∀ k ≤ 10, Cd k ≤ Cm := fun k hk ↦
    Finset.single_le_sum (f := Cd) (fun j _ ↦ (hCd j).le) (Finset.mem_range.2 (by omega))
  obtain ⟨C5, hC5, hE5⟩ := k15e2_env5x A 1
  refine ⟨C4 + C5 * Cm ^ 2, by positivity, fun P φ F hP p hp x ξ hξ ↦ ⟨?_, fun m ↦ ?_⟩⟩
  · have hL0 : 0 ≤ l2Sq (F : Plane → ℂ) := integral_nonneg (fun _ ↦ by positivity)
    obtain ⟨G, hG0, hGi, hGpt, hGsum⟩ := hE4 σ c a γ P φ F hγ hP
    calc _ ≤ _ := hGpt p hp x ξ hξ
      _ ≤ C4 * l2Sq (F : Plane → ℂ) := k15e2_Gpt hG0 hGi hGsum hp (k15e2_len hP p hp) x
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg Cm]) hL0
  · rw [Int.cast_abs]
    have hL0 : 0 ≤ l2Sq (F : Plane → ℂ) := integral_nonneg (fun _ ↦ by positivity)
    have hu1 : (1:ℝ) ≤ 1 + |(m:ℝ)| := by have := abs_nonneg (m:ℝ); linarith
    have hu0 : (0:ℝ) < 1 + |(m:ℝ)| := by linarith
    set cc : ℝ := (1 + |(m:ℝ)|) ^ 10 / Cm with hcc
    have hcc0 : 0 < cc := by positivity
    set ηt : ℝ → ℂ := fun v ↦ (cc : ℂ) * η m v with hηt
    have hsc : smoothCompact ηt (Icc (-29) 29) := by
      refine ⟨fun k ↦ contDiff_const.mul ((hη.1 m).1 k), (hη.1 m).2.1.mul_left, ?_⟩
      have h2 := (hη.1 m).2.2
      norm_num at h2
      exact (tsupport_mul_subset_right (f := fun _ : ℝ ↦ (cc : ℂ)) (g := η m)).trans h2
    have hder : ∀ k ≤ 10, ∀ v, ‖iteratedDeriv k ηt v‖ ≤ 1 := by
      intro k hk v
      rw [hηt, iteratedDeriv_const_mul _ (((hη.1 m).1 k).contDiffAt), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hcc0.le]
      have hb := hCdb k m v
      calc cc * ‖iteratedDeriv k (η m) v‖
          ≤ cc * (Cd k * (1 + |(m:ℝ)|) ^ (-((10:ℕ):ℤ))) :=
            mul_le_mul_of_nonneg_left hb hcc0.le
        _ = Cd k / Cm := by
            rw [hcc, zpow_neg, zpow_natCast]; field_simp
        _ ≤ 1 := (div_le_one hCm0).2 (hCdle k hk)
    obtain ⟨G, hG0, hGi, hGpt, hGsum⟩ := hE5 σ c a γ P φ F ηt hγ hP hsc hder
    have hb := (hGpt p hp x ξ hξ).trans (k15e2_Gpt hG0 hGi hGsum hp (k15e2_len hP p hp) x)
    have hrel : coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ ηt (p.I.length * (ζ - γ ξ))) F
        (point x y)) (φ p) = (cc : ℂ) * modeCoeff η φ F m (γ ξ) p x := by
      unfold modeCoeff
      simp only [hηt]
      simp_rw [k15e2_hm_smul]
      exact k15e2_coeff_smul _ _ _
    rw [hrel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcc0.le, mul_pow] at hb
    have hinv : (cc ^ 2)⁻¹ = Cm ^ 2 * ((1 + |(m:ℝ)|) ^ (-10:ℤ)) ^ 2 := by
      rw [hcc, zpow_neg]; field_simp
    calc ‖modeCoeff η φ F m (γ ξ) p x‖ ^ 2
        = (cc ^ 2)⁻¹ * (cc ^ 2 * ‖modeCoeff η φ F m (γ ξ) p x‖ ^ 2) := by field_simp
      _ ≤ (cc ^ 2)⁻¹ * (C5 * l2Sq (F : Plane → ℂ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C5 * Cm ^ 2 * ((1 + |(m:ℝ)|) ^ (-10:ℤ)) ^ 2 * l2Sq (F : Plane → ℂ) := by
          rw [hinv]; ring
      _ ≤ (C4 + C5 * Cm ^ 2) * ((1 + |(m:ℝ)|) ^ (-10:ℤ)) ^ 2 * l2Sq (F : Plane → ℂ) := by
          gcongr; linarith

/-- Uniform bound for a horizontal multiplier with a symbol bounded by `B`. -/
lemma k15rg_hm_bound (F : SchwartzMap Plane ℂ) (M : ℝ)
    (hdec : ∀ c ξ, ‖fourier1 (fun y => F (point y c)) ξ‖ ≤ M * (1 + ξ ^ 2)⁻¹)
    (m : ℝ → ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ ξ, ‖m ξ‖ ≤ B) (x y : ℝ) :
    ‖horizontalMultiplier m F (point x y)‖ ≤ B * M * Real.pi := by
  rw [r07_hm_eq]
  calc _ ≤ ∫ ξ, B * M * (1 + ξ ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
          (ae_of_all _ fun ξ => by
            rw [norm_mul, norm_mul, norm_character, mul_one, mul_assoc]
            exact mul_le_mul (hB ξ) (hdec y ξ) (norm_nonneg _) hB0)
    _ = B * M * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- Joint continuity (in frozen frequency and output slice) of the horizontal multiplier at a
fixed vertical coordinate, for a bounded measurable symbol family that is a.e. continuous in
the frozen frequency. -/
lemma k15rg_inner_contAt (F : SchwartzMap Plane ℂ) (m : ℝ → ℝ → ℂ) (B : ℝ)
    (hmeas : ∀ τ, Measurable (m τ)) (hB : ∀ τ ξ, ‖m τ ξ‖ ≤ B)
    (hc : ∀ τ₀, ∀ᵐ ξ, ContinuousAt (fun τ ↦ m τ ξ) τ₀) (y : ℝ) (q₀ : ℝ × ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ horizontalMultiplier (m q.1) F (point q.2 y)) q₀ := by
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay F
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  simp only [r07_hm_eq]
  refine continuousAt_of_dominated (bound := fun ξ => B * M * (1 + ξ ^ 2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul _) ?_
  · exact Eventually.of_forall fun q =>
      (r07_hm_integrable F (m q.1) (hmeas q.1) B (hB q.1) q.2 y).aestronglyMeasurable
  · exact Eventually.of_forall fun q => ae_of_all _ fun ξ => by
      rw [norm_mul, norm_mul, norm_character, mul_one, mul_assoc]
      exact mul_le_mul (hB _ ξ) (hdec y ξ) (norm_nonneg _) hB0
  · filter_upwards [hc q₀.1] with ξ hξ
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ m q.1 ξ) q₀ :=
      ContinuousAt.comp (f := Prod.fst) hξ continuousAt_fst
    exact (h1.mul continuousAt_const).mul
      (continuous_character.comp (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 * ξ)).continuousAt

/-- Joint continuity of the packet coefficient of the horizontally multiplied Schwartz input. -/
lemma k15rg_coeff_cont (F : SchwartzMap Plane ℂ) (m : ℝ → ℝ → ℂ) (B : ℝ)
    (hmeas : ∀ τ, Measurable (m τ)) (hB : ∀ τ ξ, ‖m τ ξ‖ ≤ B)
    (hc : ∀ τ₀, ∀ᵐ ξ, ContinuousAt (fun τ ↦ m τ ξ) τ₀) (φ : SchwartzMap ℝ ℂ) :
    Continuous (fun q : ℝ × ℝ ↦
      coeff (fun y ↦ horizontalMultiplier (m q.1) F (point q.2 y)) φ) := by
  obtain ⟨M, hM, hdec⟩ := v07_slice_fourier_decay F
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  unfold coeff
  refine continuousAt_of_dominated (bound := fun y => B * M * Real.pi * ‖φ y‖) ?_ ?_
    (φ.integrable.norm.const_mul _) ?_
  · exact Eventually.of_forall fun q =>
      ((r07_hm_cont F (m q.1) (hmeas q.1) B (hB q.1) q.2).mul
        (Complex.continuous_conj.comp φ.continuous)).aestronglyMeasurable
  · exact Eventually.of_forall fun q => ae_of_all _ fun y => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (k15rg_hm_bound F M hdec _ B hB0 (hB q.1) _ _)
        (norm_nonneg _)
  · exact ae_of_all _ fun y => (k15rg_inner_contAt F m B hmeas hB hc y q₀).mul continuousAt_const

/-- From joint continuity to the two regularity claims. -/
lemma k15rg_split (G : ℝ × ℝ → ℂ) (hG : Continuous G) :
    (∀ x, Continuous (fun τ ↦ G (τ, x))) ∧ ∀ τ, Measurable (fun x ↦ G (τ, x)) :=
  ⟨fun _ => hG.comp (continuous_id.prodMk continuous_const),
    fun _ => (hG.comp (continuous_const.prodMk continuous_id)).measurable⟩

/-- The sign is locally constant away from zero. -/
lemma k15rg_sign_contAt (ξ τ₀ : ℝ) (h : ξ ≠ τ₀) :
    ContinuousAt (fun τ ↦ ((realSign (ξ - τ) : ℝ) : ℂ)) τ₀ := by
  rcases lt_or_gt_of_ne h with h | h
  · have hev : ∀ᶠ τ in 𝓝 τ₀, ξ < τ := lt_mem_nhds h
    refine (continuousAt_const (y := ((-1 : ℝ) : ℂ))).congr ?_
    filter_upwards [hev] with τ hτ
    have h1 : ¬ (0 < ξ - τ) := by linarith
    have h2 : ξ - τ < 0 := by linarith
    simp [realSign, h1, h2]
  · have hev : ∀ᶠ τ in 𝓝 τ₀, τ < ξ := gt_mem_nhds h
    refine (continuousAt_const (y := ((1 : ℝ) : ℂ))).congr ?_
    filter_upwards [hev] with τ hτ
    have h1 : 0 < ξ - τ := by linarith
    simp [realSign, h1]

lemma k15e2_U_open (e₀ e₁ ell : ℤ) {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (lam : ℝ) :
    IsOpen (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) := by
  have h1 : IsOpen (exceptionalSet (exceptionalEnvelope f) lam) :=
    v07_strong_open _ _
  have h2 : Continuous (anisoDilation e₀ e₁ (-ell)) := by
    have : (anisoDilation e₀ e₁ (-ell)) = fun u ↦ k15uCLE e₀ e₁ (-ell) u := by
      funext u; rw [k15uCLE_apply]
    rw [this]; exact (k15uCLE e₀ e₁ (-ell)).continuous
  exact h1.preimage h2

/-- Regularity of the remainder coefficient: continuous in the frozen horizontal
frequency `τ` (each slice `x`) and measurable in `x` (each `τ`), for Schwartz input (in fact
jointly continuous). True by dominated convergence:
`remainderCoeff = ∫_y (∫_ζ i·sgn(ζ-τ) Φ(|I|(ζ-τ)) ĝ_y(ζ) e(xζ) dζ) conj φ_p(y) dy` with
`ĝ_y = fourier1 (F(·,y))`; the inner integrand is continuous in `(x,τ)` for `ζ ≠ τ₀` (a.e.)
and dominated by `sup|Φ| |ĝ_y(ζ)|`; the inner integral is bounded uniformly in `y` (Schwartz
decay of `F` in the first variable), and `φ_p` is integrable. Sources: the measurability
lemmas `k15m_coeff_meas` / `o02_H_int`, `r07_hm_cont` (continuity of the multiplier output). -/
theorem k15e2_rem_reg (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (φ : Tile → SchwartzMap ℝ ℂ) (F : SchwartzMap Plane ℂ) (p : Tile) :
    (∀ x, Continuous (fun τ ↦ remainderCoeff Φ φ F τ p x)) ∧
      ∀ τ, Measurable (fun x ↦ remainderCoeff Φ φ F τ p x) := by
  have hΦc : Continuous Φ := (hΦ.1 0).continuous
  obtain ⟨B, hB⟩ := hΦ.2.1.exists_bound_of_continuous hΦc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine k15rg_split (fun q : ℝ × ℝ ↦ remainderCoeff Φ φ F q.1 p q.2)
    (k15rg_coeff_cont F (fun τ ↦ lowHilbertSymbol Φ p.I.length τ) B ?_ ?_ ?_ (φ p))
  · intro τ
    have hs : Measurable (fun ξ : ℝ ↦ ((realSign (ξ - τ) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (k15m_realSign_meas.comp (by fun_prop))
    unfold lowHilbertSymbol hilbertSymbol
    exact (measurable_const.mul hs).mul (hΦc.measurable.comp (by fun_prop))
  · intro τ ξ
    unfold lowHilbertSymbol hilbertSymbol
    have hsg : ‖((realSign (ξ - τ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]; unfold realSign; split_ifs <;> simp
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ 1 * B := mul_le_mul hsg (hB _) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  · intro τ₀
    have hne : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ τ₀ := by
      have : (volume : Measure ℝ) {τ₀} = 0 := Real.volume_singleton
      exact measure_eq_zero_iff_ae_notMem.1 this
    filter_upwards [hne] with ξ hξ
    unfold lowHilbertSymbol hilbertSymbol
    exact (continuousAt_const.mul (k15rg_sign_contAt ξ τ₀ hξ)).mul
      ((hΦc.comp (by fun_prop : Continuous fun τ : ℝ ↦ p.I.length * (ξ - τ))).continuousAt)

/-- Continuity in `τ` and measurability in `x` of the decoupling-mode
coefficient (jointly continuous in `(x, τ)`; smooth
compactly supported symbol `η_m(|I|(ζ-τ))`, `k15uDec` part 1); dominated convergence as in
`k15e2_rem_reg` (here the symbol is even continuous in `(τ, ζ)`). -/
theorem k15e2_mode_reg (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ) (hη : k15uDec Φ η)
    (φ : Tile → SchwartzMap ℝ ℂ) (F : SchwartzMap Plane ℂ) (p : Tile) (m : ℤ) :
    (∀ x, Continuous (fun τ ↦ modeCoeff η φ F m τ p x)) ∧
      ∀ τ, Measurable (fun x ↦ modeCoeff η φ F m τ p x) := by
  have hc : Continuous (η m) := ((hη.1 m).1 0).continuous
  obtain ⟨B, hB⟩ := (hη.1 m).2.1.exists_bound_of_continuous hc
  refine k15rg_split (fun q : ℝ × ℝ ↦ modeCoeff η φ F m q.1 p q.2)
    (k15rg_coeff_cont F (fun τ ξ ↦ η m (p.I.length * (ξ - τ))) B ?_ ?_ ?_ (φ p))
  · intro τ; exact hc.measurable.comp (by fun_prop)
  · intro τ ξ; exact hB _
  · intro τ₀
    exact ae_of_all _ fun ξ ↦
      (hc.comp (by fun_prop : Continuous fun τ : ℝ ↦ p.I.length * (ξ - τ))).continuousAt

/-- The local frozen-frequency moment of the class `r10_acl P p₁ s` for an abstract
coefficient `cf τ p` (at a fixed output slice `x`), frozen at `τ₁`. -/
def k15rc_G (cf : ℝ → Tile → ℂ) (U : Set Plane) (P : Finset Tile) (x τ₁ : ℝ) (p₁ : Tile)
    (s : ℤ) (m : ℕ) : ℝ :=
  ∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ s, if Active U x p then
    ‖cf τ₁ p‖^2/p.I.length*ind p.I.set y else 0)^(m-1)

/-- The inner integral of the local moment, for an abstract coefficient and an arbitrary freezing frequency `τ₁`. -/
lemma k15rc_inner (cf : ℝ → Tile → ℂ)
    (U : Set Plane) (P : Finset Tile) (x τ τ₁ : ℝ) (p₁ : Tile) (D : Finset Tile)
    (hDP : D ⊆ P) (hact : ∀ p ∈ D, Active U x p) (hsub : ∀ p ∈ D, p.I.set ⊆ p₁.I.set)
    (hsig : ∀ p ∈ D, p.omega.index - (cellAt 0 p.omega.k p₁.omega.center).index ∈
      Finset.Icc (-1:ℤ) 1)
    (m : ℕ) (hm : 2 ≤ m) (K7 : ℝ)
    (h7 : ∀ σ ∈ Finset.Icc (-1:ℤ) 1, (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ, if Active U x p then
        ‖cf τ p-cf τ₁ p‖^2/p.I.length*ind p.I.set y
          else 0)^(m-1)) ≤ K7 * p₁.I.length) :
    (∫ y in p₁.I.set, (∑ p ∈ D, ‖cf τ p‖^2/p.I.length*ind p.I.set y)^(m-1))
      ≤ 12^(m-1) * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (K7 * p₁.I.length + k15rc_G cf U P x τ₁ p₁ σ m) := by
  obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
  set n := m - 1 with hn
  set sig : Tile → ℤ := fun p => p.omega.index - (cellAt 0 p.omega.k p₁.omega.center).index
    with hsigdef
  set wD : ℤ → Tile → ℝ := fun σ p => if Active U x p then
    ‖cf τ p-cf τ₁ p‖^2/p.I.length else 0 with hwD
  set wE : ℤ → Tile → ℝ := fun σ p => if Active U x p then
    ‖cf τ₁ p‖^2/p.I.length else 0 with hwE
  set Dσ : ℤ → ℝ → ℝ := fun σ y => r07_sum (r10_acl P p₁ σ) (wD σ) y with hDσ
  set Eσ : ℤ → ℝ → ℝ := fun σ y => r07_sum (r10_acl P p₁ σ) (wE σ) y with hEσ
  have hlen : ∀ p : Tile, 0 < p.I.length := fun p => pow2_pos _
  have hwD0 : ∀ σ p, 0 ≤ wD σ p := fun σ p => by
    simp only [hwD]; split_ifs
    · exact div_nonneg (sq_nonneg _) (hlen p).le
    · exact le_rfl
  have hwE0 : ∀ σ p, 0 ≤ wE σ p := fun σ p => by
    simp only [hwE]; split_ifs
    · exact div_nonneg (sq_nonneg _) (hlen p).le
    · exact le_rfl
  have hsum0 : ∀ (T : Finset Tile) (w : Tile → ℝ), (∀ p, 0 ≤ w p) → ∀ y, 0 ≤ r07_sum T w y :=
    fun T w hw y => Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (r10_ind_nonneg _ _)
  have hD0 : ∀ σ y, 0 ≤ Dσ σ y := fun σ y => hsum0 _ _ (hwD0 σ) y
  have hE0 : ∀ σ y, 0 ≤ Eσ σ y := fun σ y => hsum0 _ _ (hwE0 σ) y
  set w0 : Tile → ℝ := fun p => ‖cf τ p‖^2/p.I.length with hw0
  have hw00 : ∀ p, 0 ≤ w0 p := fun p => div_nonneg (sq_nonneg _) (hlen p).le
  have hL : ∀ y, (∑ p ∈ D, ‖cf τ p‖^2/p.I.length*ind p.I.set y) =
      r07_sum D w0 y := fun y => rfl
  have hterm : ∀ σ, ∀ p ∈ D, ∀ y, w0 p * ind p.I.set y ≤
      2 * (wD σ p * ind p.I.set y) + 2 * (wE σ p * ind p.I.set y) := by
    intro σ p hp y
    have ha := hact p hp
    simp only [hw0, hwD, hwE, ha, ite_true]
    have hi := r10_ind_nonneg p.I.set y
    have hn := norm_add_le (cf τ p - cf τ₁ p)
      (cf τ₁ p)
    rw [sub_add_cancel] at hn
    have key : ‖cf τ p‖^2 ≤
        2*‖cf τ p - cf τ₁ p‖^2 +
          2*‖cf τ₁ p‖^2 := by
      nlinarith [norm_nonneg (cf τ p),
        norm_nonneg (cf τ p - cf τ₁ p),
        norm_nonneg (cf τ₁ p),
        sq_nonneg (‖cf τ p - cf τ₁ p‖ -
          ‖cf τ₁ p‖)]
    have key2 : ‖cf τ p‖^2 / p.I.length ≤
        2 * (‖cf τ p - cf τ₁ p‖^2 / p.I.length) +
          2 * (‖cf τ₁ p‖^2 / p.I.length) := by
      have := div_le_div_of_nonneg_right key (hlen p).le
      rw [add_div, mul_div_assoc, mul_div_assoc] at this; exact this
    nlinarith
  have hpt : ∀ y, r07_sum D w0 y ≤ 2 * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y) := by
    intro y
    unfold r07_sum
    rw [← Finset.sum_fiberwise_of_maps_to (g := sig) (t := Finset.Icc (-1:ℤ) 1) hsig,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    calc ∑ p ∈ D with sig p = σ, w0 p * ind p.I.set y
        ≤ ∑ p ∈ D with sig p = σ,
            (2 * (wD σ p * ind p.I.set y) + 2 * (wE σ p * ind p.I.set y)) :=
          Finset.sum_le_sum fun p hp => hterm σ p (Finset.mem_filter.mp hp).1 y
      _ ≤ ∑ p ∈ r10_acl P p₁ σ,
            (2 * (wD σ p * ind p.I.set y) + 2 * (wE σ p * ind p.I.set y)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => ?_)
          · obtain ⟨hpD, hps⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨hDP hpD, hsub p hpD, hps⟩
          · have := r10_ind_nonneg p.I.set y
            have := hwD0 σ p
            have := hwE0 σ p
            positivity
      _ = 2 * (Dσ σ y + Eσ σ y) := by
          simp only [hDσ, hEσ, r07_sum]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hpow : ∀ y, (r07_sum D w0 y)^n ≤
      12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) := by
    intro y
    have hX0 : ∀ σ, 0 ≤ Dσ σ y + Eσ σ y := fun σ => add_nonneg (hD0 σ y) (hE0 σ y)
    have h1 : (r07_sum D w0 y)^n ≤ (2 * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y))^n :=
      pow_le_pow_left₀ (hsum0 D w0 hw00 y) (hpt y) n
    have h2 : (∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y))^n ≤
        3^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y)^n := by
      have := r10_pow_sum (Finset.Icc (-1:ℤ) 1) ⟨0, by decide⟩ (fun σ => Dσ σ y + Eσ σ y)
        (fun σ _ => hX0 σ) n
      rwa [r10_card3, Nat.cast_ofNat] at this
    have h4 : ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y)^n ≤
        2^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun σ _ => r07_pow_add _ _ (hD0 σ y) (hE0 σ y) n
    have hY0 : 0 ≤ ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) :=
      Finset.sum_nonneg fun σ _ => add_nonneg (pow_nonneg (hD0 σ y) n) (pow_nonneg (hE0 σ y) n)
    have h12 : (12:ℝ)^n = 2^n * 3^n * 2^n := by
      rw [show (12:ℝ) = 2 * 3 * 2 by norm_num, mul_pow, mul_pow]
    calc (r07_sum D w0 y)^n
        ≤ 2^n * (∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y))^n := by rw [← mul_pow]; exact h1
      _ ≤ 2^n * (3^n * (2^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n))) := by
          gcongr; exact h2.trans (by gcongr)
      _ = _ := by rw [h12]; ring
  have hfin : volume p₁.I.set < ∞ := by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top
  have hiD : ∀ σ, IntegrableOn (fun y => (Dσ σ y)^n) p₁.I.set := fun σ => r07_int_on _ _ n _ hfin
  have hiE : ∀ σ, IntegrableOn (fun y => (Eσ σ y)^n) p₁.I.set := fun σ => r07_int_on _ _ n _ hfin
  have hiR : IntegrableOn
      (fun y => 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n)) p₁.I.set :=
    (integrable_finsetSum _ fun σ _ => (hiD σ).add (hiE σ)).const_mul _
  show ∫ y in p₁.I.set, (r07_sum D w0 y)^n ≤ _
  calc ∫ y in p₁.I.set, (r07_sum D w0 y)^n
      ≤ ∫ y in p₁.I.set, 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) :=
        integral_mono_of_nonneg (ae_of_all _ fun y => pow_nonneg (hsum0 D w0 hw00 y) n) hiR
          (ae_of_all _ hpow)
    _ = 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
          ((∫ y in p₁.I.set, (Dσ σ y)^n) + ∫ y in p₁.I.set, (Eσ σ y)^n) := by
        rw [integral_const_mul, integral_finsetSum _ fun σ _ =>
          show Integrable (fun y => (Dσ σ y)^n + (Eσ σ y)^n) (volume.restrict p₁.I.set) from (hiD σ).add (hiE σ)]
        congr 1
        exact Finset.sum_congr rfl fun σ _ => integral_add (hiD σ) (hiE σ)
    _ ≤ 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (K7 * p₁.I.length + k15rc_G cf U P x τ₁ p₁ σ m) := by
        gcongr with σ hσ
        · refine le_of_eq_of_le ?_ (h7 σ hσ)
          congr 1; funext y; rw [r10_ite_sum]
        · refine le_of_eq ?_
          unfold k15rc_G
          congr 1; funext y; rw [r10_ite_sum]

lemma k15rc_G_nonneg (cf : ℝ → Tile → ℂ)
    (U : Set Plane) (P : Finset Tile) (x τ₁ : ℝ) (p₁ : Tile) (σ : ℤ) (m : ℕ) :
    0 ≤ k15rc_G cf U P x τ₁ p₁ σ m := by
  unfold k15rc_G
  refine integral_nonneg fun y => pow_nonneg (Finset.sum_nonneg fun p _ => ?_) _
  split_ifs
  · exact mul_nonneg (div_nonneg (sq_nonneg _) (pow2_pos _).le) (r10_ind_nonneg _ _)
  · exact le_rfl

/-- The freezing frequencies of the top `p₁`: a `3/(2|I_{p₁}|)`-net of the window
`|I_{p₁}| |τ - γ(c(ω_{p₁}))| ≤ 15` (`k14g_tau_close`). -/
def k15rc_nu (γ : ℝ → ℝ) (p : Tile) (j : ℤ) : ℝ :=
  γ p.omega.center + 3 / 2 * j / p.I.length

/-- Every frequency in the window `s |τ - τ₀| ≤ 15` is within `3/(4s)` of one of the
21 net points `τ₀ + 3j/(2s)`, `|j| ≤ 10`. -/
lemma k15rc_round (s τ τ₀ : ℝ) (hs : 0 < s) (h : s * |τ - τ₀| ≤ 15) :
    ∃ j ∈ Finset.Icc (-10:ℤ) 10, |τ - (τ₀ + 3 / 2 * j / s)| ≤ 3 / (4 * s) := by
  set x : ℝ := (τ - τ₀) * s / (3/2) with hx
  have hx10 : |x| ≤ 10 := by
    rw [hx, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by norm_num : (0:ℝ) < 3/2),
      div_le_iff₀ (by norm_num)]
    nlinarith [abs_nonneg (τ - τ₀)]
  have hr := abs_sub_round x
  refine ⟨round x, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    have h1 := abs_le.mp hx10
    have h2 := abs_le.mp hr
    constructor
    · have : (-11 : ℝ) < (round x : ℝ) := by linarith
      have h3 : (-11 : ℤ) < round x := by exact_mod_cast this
      omega
    · have : (round x : ℝ) < 11 := by linarith
      have h3 : round x < (11 : ℤ) := by exact_mod_cast this
      omega
  · have e : τ - (τ₀ + 3 / 2 * (round x : ℝ) / s) = (3 / 2 / s) * (x - round x) := by
      rw [hx]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc 3 / 2 / s * |x - round x| ≤ 3 / 2 / s * (1/2) := by gcongr
      _ = 3 / (4 * s) := by field_simp; norm_num

/-- The per-tree freezing step of the remainder count for the generalized class: tops of
two-trees anywhere in `3ω_p` (no `[1,4]` condition), horizontal frequency `γ(ξ)`; the
frequency `γ(ξ)` lies in the window `|I_p| |τ - γ(c(ω_p))| ≤ 15` of every tile
(`k14g_tau_close`), hence within `3/(4|I_{p₁}|)` of a net point `k15rc_nu γ p₁ j`,
where the coefficients are frozen (one freezing per net point). -/
lemma k15rc_tree (sg c : ℝ) (γ : ℝ → ℝ) (hγ : OrientedCurve sg γ) (P : Finset Tile)
    (hV : ∀ p ∈ P, ValidTileS sg c p) (hgr : ∃ r, ∀ p ∈ P, p.I.grid = r)
    (cf : ℝ → Tile → ℂ) (U : Set Plane) (x e : ℝ)
    (he : 0 < e) (B : Cell → Tile → ℝ) (hB0 : ∀ I p, 0 ≤ B I p)
    (hB : ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3, ‖cf (γ ξ) p‖^2 ≤ B (cellAt 0 p.I.k x) p)
    (m : ℕ) (hm : 2 ≤ m) (K7 : ℝ)
    (h7 : ∀ p₁ ∈ P, ∀ σ ∈ Finset.Icc (-1:ℤ) 1, ∀ j ∈ Finset.Icc (-10:ℤ) 10, ∀ τ : ℝ,
      |τ - k15rc_nu γ p₁ j| ≤ 3 / (4 * p₁.I.length) →
      (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ, if Active U x p then
        ‖cf τ p - cf (k15rc_nu γ p₁ j) p‖^2/p.I.length*ind p.I.set y
          else 0)^(m-1)) ≤ K7 * p₁.I.length)
    (t : Top × Finset Tile)
    (ht : t.2 ⊆ P ∧ IsTwoTree t.2 t.1 ∧ (∀ p ∈ t.2, Active U x p) ∧
      (e/2)^2*t.1.I.length < ∑ p ∈ t.2, ‖cf (γ t.1.freq) p‖^2) :
    t.1.I.length ≤ ∑ p₁ ∈ t.2, (4/e^2)^m * 3^m * m * 12^(m-1) *
      (B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 + (1/p₁.I.length) *
        ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
          k15rc_G cf U P x (k15rc_nu γ p₁ j) p₁ σ m)) := by
  obtain ⟨hsubP, ⟨htree, htwo⟩, hact, hE⟩ := ht
  set ξ := t.1.freq with hξ
  set Pt := t.2 with hPt
  set cc : Tile → ℂ := fun p => cf (γ ξ) p with hcc
  obtain ⟨r, hrs⟩ := hgr
  set dl : Tile → ℤ := fun p => p.omega.index - ⌊ξ / p.omega.length⌋ with hdl
  have hdl3 : ∀ p ∈ Pt, dl p ∈ Finset.Icc (-1:ℤ) 1 := fun p hp =>
    r10_delta p.omega (hV p (hsubP hp)).2.2.1 ξ (htwo p hp)
  have hen := r10_energy Pt t.1.I (fun p => ‖cc p‖^2) (fun p => sq_nonneg _)
    (fun p hp => (htree p hp).1) dl hdl3 m hm e he hE
  set Ψ : Tile → ℝ := fun p₁ => B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 + (1/p₁.I.length) *
    ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
      k15rc_G cf U P x (k15rc_nu γ p₁ j) p₁ σ m) with hΨ
  have hδ : ∀ δ ∈ Finset.Icc (-1:ℤ) 1,
      ∫ y, (r07_sum (Pt.filter (fun p => dl p = δ)) (fun p => ‖cc p‖^2 / p.I.length) y)^m ≤
        m * 12^(m-1) * ∑ p₁ ∈ Pt.filter (fun p => dl p = δ), Ψ p₁ := by
    intro δ _
    set D := Pt.filter (fun p => dl p = δ) with hD
    have h9 := largest_interval_moment_expansion D (fun p => ‖cc p‖) m hm
      ⟨r, fun p hp => hrs p (hsubP (Finset.mem_filter.mp hp).1)⟩
    refine h9.trans ?_
    rw [mul_assoc, Finset.mul_sum D Ψ ((12:ℝ)^(m-1))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ hp₁ => ?_) (Nat.cast_nonneg _)
    obtain ⟨hp₁t, hp₁δ⟩ := Finset.mem_filter.mp hp₁
    have hp₁P := hsubP hp₁t
    have hv1 := hV p₁ hp₁P
    have hl1 : 0 < p₁.I.length := pow2_pos _
    obtain ⟨j, hj, hjτ⟩ := k15rc_round p₁.I.length (γ ξ) (γ p₁.omega.center) hl1
      (k14g_tau_close sg c γ p₁ hγ hv1 ξ (htwo p₁ hp₁t))
    have hin := k15rc_inner cf U P x (γ ξ) (k15rc_nu γ p₁ j) p₁
      (D.filter (fun p => p.I.set ⊆ p₁.I.set))
      (fun p hp => hsubP (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hact p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => by
        obtain ⟨hpD, hps⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpt, hpδ⟩ := Finset.mem_filter.mp hpD
        have hvp := hV p (hsubP hpt)
        have hk : p₁.omega.k ≤ p.omega.k := by
          rw [hvp.2.1, hv1.2.1]; have := r07_k_le _ _ (r07_len_le _ _ hps); omega
        exact r10_sigma p.omega p₁.omega hvp.2.2.1 hv1.2.2.1 hk ξ (htwo p hpt)
          (hpδ.trans hp₁δ.symm))
      m hm K7 (fun σ hσ => h7 p₁ hp₁P σ hσ j hj _ hjτ)
    have hb : ‖cc p₁‖^2 ≤ B (cellAt 0 p₁.I.k x) p₁ := hB p₁ hp₁P ξ (htwo p₁ hp₁t)
    have hI0 : 0 ≤ ∫ y in p₁.I.set, (∑ p ∈ D.filter (fun p ↦ p.I.set ⊆ p₁.I.set),
        ‖cc p‖^2/p.I.length*ind p.I.set y)^(m-1) :=
      integral_nonneg fun y => pow_nonneg (Finset.sum_nonneg fun p _ =>
        mul_nonneg (div_nonneg (sq_nonneg _) (pow2_pos _).le) (r10_ind_nonneg _ _)) _
    have hsum3 : ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
        (K7 * p₁.I.length + k15rc_G cf U P x (k15rc_nu γ p₁ j) p₁ σ m) =
        3 * K7 * p₁.I.length +
          ∑ σ ∈ Finset.Icc (-1:ℤ) 1, k15rc_G cf U P x (k15rc_nu γ p₁ j) p₁ σ m := by
      rw [Finset.sum_add_distrib, Finset.sum_const, r10_card3, nsmul_eq_mul]; push_cast; ring
    have hjle : ∑ σ ∈ Finset.Icc (-1:ℤ) 1, k15rc_G cf U P x (k15rc_nu γ p₁ j) p₁ σ m ≤
        ∑ j' ∈ Finset.Icc (-10:ℤ) 10, ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
          k15rc_G cf U P x (k15rc_nu γ p₁ j') p₁ σ m :=
      Finset.single_le_sum (f := fun j' => ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
          k15rc_G cf U P x (k15rc_nu γ p₁ j') p₁ σ m)
        (fun j' _ => Finset.sum_nonneg fun σ _ => k15rc_G_nonneg _ _ _ _ _ _ _ _) hj
    have hB1 : 0 ≤ B (cellAt 0 p₁.I.k x) p₁ / p₁.I.length := div_nonneg (hB0 _ _) hl1.le
    calc (‖cc p₁‖)^2/p₁.I.length * ∫ y in p₁.I.set, (∑ p ∈ D.filter (fun p ↦ p.I.set ⊆ p₁.I.set),
          (‖cc p‖)^2/p.I.length*ind p.I.set y)^(m-1)
        ≤ B (cellAt 0 p₁.I.k x) p₁ / p₁.I.length * (12^(m-1) *
            ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
              (K7 * p₁.I.length + k15rc_G cf U P x (k15rc_nu γ p₁ j) p₁ σ m)) :=
          mul_le_mul (div_le_div_of_nonneg_right hb hl1.le) hin hI0 hB1
      _ ≤ B (cellAt 0 p₁.I.k x) p₁ / p₁.I.length * (12^(m-1) *
            (3 * K7 * p₁.I.length + ∑ j' ∈ Finset.Icc (-10:ℤ) 10, ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
              k15rc_G cf U P x (k15rc_nu γ p₁ j') p₁ σ m)) := by
          rw [hsum3]; gcongr
      _ = 12^(m-1) * Ψ p₁ := by
          simp only [hΨ]; field_simp
  calc t.1.I.length
      ≤ (4/e^2)^m * 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1,
          ∫ y, (r07_sum (Pt.filter (fun p => dl p = δ)) (fun p => ‖cc p‖^2 / p.I.length) y)^m := hen
    _ ≤ (4/e^2)^m * 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1,
          m * 12^(m-1) * ∑ p₁ ∈ Pt.filter (fun p => dl p = δ), Ψ p₁ := by
        gcongr with δ hδ'; exact hδ δ hδ'
    _ = (4/e^2)^m * 3^m * (m * 12^(m-1) * ∑ p₁ ∈ Pt, Ψ p₁) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hdl3 Ψ]
    _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring

/-- The remainder envelope at every frequency of `3ω_p` (`k15e2_env4x`), in the cellwise form
used by the remainder count:
a majorant `B` constant on the grid-`0` cells of length `|I_p|`, with summed budget `C‖f‖²`. -/
lemma k15rc_envB (A : ℝ) (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) : ∃ C8 > 0,
    ∀ (σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
      (f : SchwartzMap Plane ℂ),
    OrientedCurve σ γ → GenPacketFamily A σ c a P φ → ∃ B : Cell → Tile → ℝ,
      (∀ I p, 0 ≤ B I p) ∧
      (∀ x, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
        ‖remainderCoeff Φ φ f (γ ξ) p x‖^2 ≤ B (cellAt 0 p.I.k x) p) ∧
      ∑ p ∈ P, ∑' n : ℤ, ENNReal.ofReal ((⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p) ≤
        ENNReal.ofReal (C8 * l2Sq (f : Plane → ℂ)) := by
  obtain ⟨C4, hC4, hE4⟩ := k15e2_env4x A Φ hΦ
  set KB : ℝ := 2^10 * (4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2) * C4 with hKB
  have hKB0 : 0 ≤ KB := by
    have : 0 ≤ ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2 := tsum_nonneg fun _ => by positivity
    positivity
  refine ⟨KB + 1, by linarith, fun σ c a γ P φ f hγ hP => ?_⟩
  obtain ⟨G, hG0, hGi, hGpt, hGsum⟩ := hE4 σ c a γ P φ f hγ hP
  set V : Tile → ℝ → ℝ → ℝ := fun p x _ ↦
    sSup ((fun ζ ↦ ‖remainderCoeff Φ φ f (γ ζ) p x‖^2) '' p.omega.dilate 3) with hV
  have hne : ∀ p : Tile, (p.omega.dilate 3).Nonempty := fun p =>
    ⟨_, s01_center_mem_dilate _ _ (by norm_num)⟩
  obtain ⟨B, hB0, hBpt, hBS⟩ := k14g_toB P G C4 (l2Sq (f : Plane → ℂ)) 0 V hG0 hGi
    (fun p hp x ξ _ => csSup_le ((hne p).image _) (by
      rintro _ ⟨ζ, hζ, rfl⟩; exact hGpt p hp x ζ hζ)) hGsum
  refine ⟨B, hB0, fun x p hp ξ hξ => ?_, ?_⟩
  · have hbdd : BddAbove ((fun ζ ↦ ‖remainderCoeff Φ φ f (γ ζ) p x‖^2) '' p.omega.dilate 3) :=
      ⟨_, by rintro _ ⟨ζ, hζ, rfl⟩; exact hGpt p hp x ζ hζ⟩
    have hvp : ValidTileS σ c p := hP.1.2.2.2.2.1 p hp
    have hc14 : p.omega.center ∈ p.omega.dilate 3 ∩ Icc 1 4 :=
      ⟨s01_center_mem_dilate _ _ (by norm_num), hvp.2.2.2.1 (s01_center_mem _)⟩
    calc ‖remainderCoeff Φ φ f (γ ξ) p x‖^2 ≤ V p x p.omega.center :=
          le_csSup hbdd ⟨ξ, hξ, rfl⟩
      _ ≤ B (cellAt 0 p.I.k x) p :=
          hBpt p hp (cellAt 0 p.I.k x) rfl rfl x (f01_mem_cellAt 0 p.I.k x) _ hc14
  · have hL0 : 0 ≤ l2Sq (f : Plane → ℂ) := integral_nonneg (fun _ ↦ by positivity)
    refine (r10_sum_bound P B hB0 _ (fun S hS => hBS S hS)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

lemma k15rc_freq_mem (sg c : ℝ) (P : Finset Tile) (p₁ : Tile) (sh : ℤ)
    (hU : ∀ p ∈ P, ValidTileS sg c p) (hanc : ancestorClass P p₁ sh) (p : Tile) (hp : p ∈ P) :
    p₁.omega.center ∈ p.omega.dilate 3 := by
  have hgrid : p.omega.grid = 0 := (hU p hp).2.2.1
  have hidx := (hanc.2 p hp).2
  have hσ := Finset.mem_Icc.mp hanc.1
  have hi : p.omega.index = ⌊p₁.omega.center / pow2 p.omega.k⌋ + sh := by
    rw [hidx]; simp [cellAt]
  exact r07_freq_num _ _ sh hgrid hi (by exact_mod_cast hσ.1) (by exact_mod_cast hσ.2)

lemma k15rc_twotree (sg c : ℝ) (P : Finset Tile) (p₁ : Tile) (sh : ℤ)
    (hU : ∀ p ∈ P, ValidTileS sg c p) (hanc : ancestorClass P p₁ sh) :
    IsTwoTree P ⟨p₁.I, p₁.omega.center⟩ := by
  refine ⟨fun p hp => ⟨(hanc.2 p hp).1, ?_⟩, fun p hp => k15rc_freq_mem sg c P p₁ sh hU hanc p hp⟩
  exact (hU p hp).2.2.2.2.2.1 (r07_dilate_mono _ 3 7 (by norm_num)
    (k15rc_freq_mem sg c P p₁ sh hU hanc p hp))

lemma k15rc_scale_sum (sg c : ℝ) (a : Fin 3) (P : Finset Tile) (p₁ : Tile) (σ : ℤ)
    (hU : GenUniverse sg c a (insert p₁ P)) (hanc : ancestorClass P p₁ σ) (y : ℝ) :
    ∑ p ∈ P, (p.I.length / p₁.I.length) ^ 2 * ind p.I.set y ≤ 2 := by
  have hV : ∀ p ∈ P, ValidTileS sg c p := fun p hp => hU.2.2.2.2.1 p (Finset.mem_insert_of_mem hp)
  obtain ⟨r, s, hrs⟩ := hU.2.2.2.2.2.1
  have hrsP : ∀ p ∈ P, p.I.grid = r ∧ p.coarse.grid = s ∧ p.band = 0 :=
    fun p hp => hrs p (Finset.mem_insert_of_mem hp)
  have hk : ∀ p ∈ P, p.I.k ≤ p₁.I.k := fun p hp =>
    r07_k_le _ _ (r07_len_le _ _ (hanc.2 p hp).1)
  set Py := P.filter (fun p => y ∈ p.I.set) with hPy
  set g : Tile → ℕ := fun p => (p₁.I.k - p.I.k).toNat with hg
  have hterm : ∀ p ∈ P, (p.I.length / p₁.I.length) ^ 2 = (1/4 : ℝ) ^ (g p) := by
    intro p hp
    have hn : p₁.I.k - p.I.k = ((g p : ℕ) : ℤ) := (Int.toNat_of_nonneg (sub_nonneg.mpr (hk p hp))).symm
    have h1 : p.I.length / p₁.I.length = ((2:ℝ) ^ (g p))⁻¹ := by
      unfold Cell.length pow2
      rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), show p.I.k - p₁.I.k = -(p₁.I.k - p.I.k) by ring,
        hn, zpow_neg, zpow_natCast]
    rw [h1, inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num
  have hinj : Set.InjOn g Py := by
    intro p hp q hq hpq
    obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hqy⟩ := Finset.mem_filter.mp hq
    have hkk : p.I.k = q.I.k := by
      have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (hk p hpP))
      have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (hk q hqP))
      have : ((p₁.I.k - p.I.k).toNat : ℤ) = ((p₁.I.k - q.I.k).toNat : ℤ) := by
        simp only [hg] at hpq; rw [hpq]
      omega
    have hI : p.I = q.I := r07_cell_eq _ _ hkk (by rw [(hrsP p hpP).1, (hrsP q hqP).1]) y hpy hqy
    have hok : p.omega.k = q.omega.k := by rw [(hV p hpP).2.1, (hV q hqP).2.1, hkk]
    have hom : p.omega = q.omega := by
      refine r07_cell_ext _ _ hok ?_ (by rw [(hV p hpP).2.2.1, (hV q hqP).2.2.1])
      rw [(hanc.2 p hpP).2, (hanc.2 q hqP).2, hok]
    have hco : p.coarse = q.coarse := by
      refine r07_cell_eq _ _ (by rw [(hV p hpP).2.2.2.2.1, (hV q hqP).2.2.2.2.1, hkk])
        (by rw [(hrsP p hpP).2.1, (hrsP q hqP).2.1]) p.omega.center ?_ ?_
      · exact (hV p hpP).2.2.2.2.2.1 (r07_center_mem_dilate _ 7 (by norm_num))
      · rw [hom]; exact (hV q hqP).2.2.2.2.2.1 (r07_center_mem_dilate _ 7 (by norm_num))
    exact r07_tile_ext p q hI hom hco (by rw [(hrsP p hpP).2.2, (hrsP q hqP).2.2])
  have hsum : Summable (fun n : ℕ => (1/4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc ∑ p ∈ P, (p.I.length / p₁.I.length) ^ 2 * ind p.I.set y
      = ∑ p ∈ Py, (p.I.length / p₁.I.length) ^ 2 := by
        rw [hPy, Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
        unfold ind; split_ifs <;> simp
    _ = ∑ p ∈ Py, (1/4 : ℝ) ^ (g p) :=
        Finset.sum_congr rfl fun p hp => hterm p (Finset.mem_filter.mp hp).1
    _ = ∑ n ∈ Py.image g, (1/4 : ℝ) ^ n := (Finset.sum_image hinj).symm
    _ ≤ ∑' n : ℕ, (1/4 : ℝ) ^ n := hsum.sum_le_tsum _ (fun _ _ => by positivity)
    _ = (1 - 1/4)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    _ ≤ 2 := by norm_num

/-! ### Frequency freezing: the smooth convolution kernel -/

/-- Remainder frequency freezing along a general curve, for `GenPacketFamily`, with an
arbitrary frozen frequency `τ₁` (window `|τ - τ₁| ≤ 3/(4|I_{p₁}|)`, exceptional null set
uniform in `τ, τ₁`). The parabolic argument never uses `τ₁ = p₁.tau` (`r07_smooth` is stated
for arbitrary `τ, τ₁`); the active packet size bound comes from `k13_v17`. -/
theorem k15rc_freeze (A σ c : ℝ) (a : Fin 3) (Φ : ℝ → ℂ)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1) :
    ∃ C > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ)
      (U : Set Plane) (lam : ℝ) (p₁ : Tile) (s : ℤ) (m : ℕ),
    GenPacketFamily A σ c a (insert p₁ P) φ → RemainderEnvironment f U lam →
    ancestorClass P p₁ s → 2 ≤ m →
    ∀ᵐ x ∂volume, ∀ τ τ₁ : ℝ, |τ - τ₁| ≤ 3 / (4 * p₁.I.length) →
      (∫ y in p₁.I.set, (∑ p ∈ P, if Active U x p then
        ‖remainderCoeff Φ φ f τ p x - remainderCoeff Φ φ f τ₁ p x‖^2 /
          p.I.length * ind p.I.set y else 0)^(m-1)) ≤
          (C*m*lam)^(2*(m-1))*p₁.I.length := by
  obtain ⟨C₀, hC₀, hO1⟩ := k13_v17 A σ c a
  obtain ⟨Cb, hCb, hSm⟩ := r07_smooth A Φ hΦ
  set CA := 4 * C₀ ^ 2 with hCA
  set CB := 2 * Cb with hCB
  have hCApos : 0 < CA := by positivity
  have hCBpos : 0 < CB := by positivity
  refine ⟨2 * Real.sqrt (CA + CB), by positivity, ?_⟩
  intro P φ f U lam p₁ sh m hPF hEnv hanc hm
  obtain ⟨hlam, -, -, -, -, hlev, -, hae⟩ := hEnv
  filter_upwards [hae] with x hx
  intro τ τ₁ hτ
  obtain ⟨hVli, hbad⟩ := hx
  obtain ⟨n, hn⟩ : ∃ n, m - 1 = n := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  have hmn : (m : ℝ) = n + 1 := by
    have : m = n + 1 := by omega
    rw [this]; push_cast; ring
  have h2n : 2 * (m - 1) = 2 * n := by omega
  rw [hn]
  set s₁ := p₁.I.length with hs₁def
  have hs₁ : 0 < s₁ := pow2_pos _
  have hsP : ∀ p ∈ P, p.I.length ≤ s₁ := fun p hp => r07_len_le _ _ (hanc.2 p hp).1
  have hUniv := hPF.1
  have hApos : 0 < A := hPF.2.1
  have hφ : ∀ p ∈ P, Adapted1 A p.I (lowerCenterS σ c p) (φ p) :=
    fun p hp => (hPF.2.2 p (Finset.mem_insert_of_mem hp)).1
  have hV : ∀ p ∈ P, ValidTileS σ c p := fun p hp => hUniv.2.2.2.2.1 p (Finset.mem_insert_of_mem hp)
  obtain ⟨r, s, hrs⟩ := hUniv.2.2.2.2.2.1
  have hgr : ∀ p ∈ insert p₁ P, p.I.grid = r := fun p hp => (hrs p hp).1
  set P' := P.filter (fun p => Active U x p) with hP'
  have hP'P : P' ⊆ P := Finset.filter_subset _ _
  -- the two coefficient families
  set ac : Tile → ℂ := fun p => coeff (fun y ↦ horizontalMultiplier
    (fun ξ ↦ hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ) f (point x y)) (φ p) with hac
  set b : Tile → ℂ := fun p => coeff (fun y ↦ horizontalMultiplier (fun ξ ↦ hilbertSymbol τ ξ *
    (Φ (p.I.length * (ξ - τ)) - Φ (p.I.length * (ξ - τ₁)))) f (point x y)) (φ p) with hb
  have hdec : ∀ p ∈ P, remainderCoeff Φ φ f τ p x - remainderCoeff Φ φ f τ₁ p x = ac p + b p :=
    fun p hp => r07_decomp Φ hΦ h1 φ f τ τ₁ s₁ p x (hsP p hp) hτ
  -- Part A: the Hilbert difference, via the active packet size bound and the factorial
  -- moment bound
  set V : ℝ → ℝ := fun y => horizontalCarleson f (point x y) with hVdef
  set h : ℝ → ℂ := fun y => (1/2 : ℂ) * horizontalMultiplier
    (fun ξ ↦ hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ) f (point x y) with hhdef
  have hVm : Measurable V := (v07_hc_reg f).2.measurable.comp (v07_point_meas_left x)
  obtain ⟨Kd, hKd0, hKd⟩ := r07_hc_decay f
  have mH : Measurable (fun ξ => hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ) :=
    (v07_hilbert_meas τ).sub (v07_hilbert_meas τ₁)
  have bH : ∀ ξ, ‖hilbertSymbol τ ξ - hilbertSymbol τ₁ ξ‖ ≤ 2 := fun ξ =>
    (norm_sub_le _ _).trans (by linarith [v07_hilbert_norm τ ξ, v07_hilbert_norm τ₁ ξ])
  have hhb : ∀ y, ‖h y‖ ≤ V y := by
    intro y
    simp only [hhdef, hVdef]
    rw [norm_mul, r07_hm_sub f _ _ (v07_hilbert_meas τ) (v07_hilbert_meas τ₁) 1 1
      (v07_hilbert_norm τ) (v07_hilbert_norm τ₁) x y]
    have e1 := r07_hm_le_hc f τ (point x y)
    have e2 := r07_hm_le_hc f τ₁ (point x y)
    have e3 := norm_sub_le (horizontalMultiplier (hilbertSymbol τ) f (point x y))
      (horizontalMultiplier (hilbertSymbol τ₁) f (point x y))
    have e4 : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    rw [e4]; linarith
  have hhc : Continuous h := continuous_const.mul (r07_hm_cont f _ mH 2 bH x)
  have hVd : ∀ y, V y ≤ Kd * (1 + y ^ 2)⁻¹ := fun y => hKd x y
  have hhmem : MemLp h 2 volume := by
    have hg : MemLp (fun y : ℝ => Kd * (1 + y ^ 2)⁻¹) 2 volume := by
      have hgm : AEStronglyMeasurable (fun y : ℝ => Kd * (1 + y ^ 2)⁻¹) volume :=
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => by positivity))).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hgm).mpr ?_
      refine (integrable_inv_one_add_sq.const_mul (Kd ^ 2)).mono'
        (hgm.pow 2) (ae_of_all _ fun y => ?_)
      have h3 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h5 : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (Kd * (1 + y ^ 2)⁻¹) ^ 2 = Kd ^ 2 * (1 + y ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ := by ring
        _ ≤ Kd ^ 2 * (1 + y ^ 2)⁻¹ * 1 := by gcongr
        _ = _ := by ring
    refine hg.of_le hhc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hhb y).trans (hVd y)
  have hlevel := r07_level_finite V hVm Kd
    (fun y => by rw [abs_of_nonneg (v07_hc_nonneg _ _)]; exact hVd y) lam hlam
  have hPF' : GenPacketFamily A σ c a P' φ :=
    k13e07_family_mono A σ c a _ P' φ hPF (hP'P.trans (Finset.subset_insert _ _))
  have hanc' : ancestorClass P' p₁ sh := ⟨hanc.1, fun p hp => hanc.2 p (hP'P hp)⟩
  have htwo := k15rc_twotree σ c P' p₁ sh (fun p hp => hV p (hP'P hp)) hanc'
  have hgrid : ∀ p ∈ P', p.I.grid = (⟨p₁.I, p₁.omega.center⟩ : Top).I.grid := by
    intro p hp
    show p.I.grid = p₁.I.grid
    rw [hgr p (Finset.mem_insert_of_mem (hP'P hp)), hgr p₁ (Finset.mem_insert_self _ _)]
  have hact : ∀ p ∈ P', ¬ p.I.set ⊆ {y | point x y ∈ U} :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hTE := hO1 P' φ ⟨p₁.I, p₁.omega.center⟩ h V {y | point x y ∈ U} lam hPF' htwo hgrid
    hhmem hVli (ae_of_all _ hhb) hlam hlevel (hbad _) hact
  have hah : ∀ p, ac p = 2 * coeff h (φ p) := by
    intro p
    simp only [hac, hhdef, coeff, mul_assoc]
    rw [integral_const_mul]; ring
  set wa : Tile → ℝ := fun p => ‖ac p‖ ^ 2 / p.I.length with hwa
  have hwa0 : ∀ p, 0 ≤ wa p := fun p => by
    simp only [hwa]; exact div_nonneg (by positivity) (pow2_pos _).le
  have hpack : ∀ J : Cell, J.set ⊆ p₁.I.set →
      ∑ p ∈ P'.filter (fun p => p.I.set ⊆ J.set), wa p * p.I.length ≤ (CA * lam ^ 2) * J.length := by
    intro J hJ
    have := hTE J hJ
    calc ∑ p ∈ P'.filter (fun p => p.I.set ⊆ J.set), wa p * p.I.length
        = ∑ p ∈ P'.filter (fun p => p.I.set ⊆ J.set), 4 * ‖coeff h (φ p)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hwa]
          rw [div_mul_cancel₀ _ (show p.I.length ≠ 0 from (pow2_pos _).ne'), hah p, norm_mul]; norm_num; ring
      _ = 4 * ∑ p ∈ P'.filter (fun p => p.I.set ⊆ J.set), ‖coeff h (φ p)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 4 * ((C₀ * lam) ^ 2 * J.length) := by gcongr
      _ = (CA * lam ^ 2) * J.length := by rw [hCA]; ring
  have hfilt : P'.filter (fun p => p.I.set ⊆ p₁.I.set) = P' :=
    Finset.filter_true_of_mem fun p hp => (hanc.2 p (hP'P hp)).1
  have hmomA := r07_moment P' wa (fun p _ => hwa0 p) r
    (fun p hp => hgr p (Finset.mem_insert_of_mem (hP'P hp))) (CA * lam ^ 2) (by positivity)
    p₁.I hpack n p₁.I subset_rfl
  rw [hfilt] at hmomA
  -- Part B: the smooth part, pointwise
  have hbB : ∀ p ∈ P', ‖b p‖ ^ 2 / p.I.length ≤ Cb * (p.I.length / s₁) ^ 2 * lam ^ 2 := by
    intro p hp
    have hpP := hP'P hp
    obtain ⟨y₀, hy₀I, hy₀U⟩ := Set.not_subset.mp (hact p hp)
    have hmax : cubeMaximal (horizontalCarleson f) (point x y₀) ≤ ENNReal.ofReal lam := by
      by_contra hc
      exact hy₀U (hlev (not_le.mp hc))
    exact hSm (φ p) f p.I.length p.I.center lam τ τ₁ s₁ x y₀ hApos (pow2_pos _) (hsP p hpP) hτ
      (r07_center p.I hy₀I) hlam.le (r07_psi_bound A hApos p.I _ (φ p) (hφ p hpP)) hmax
  -- the integrand as a positive sum
  set wc : Tile → ℝ := fun p => if Active U x p then
    ‖remainderCoeff Φ φ f τ p x - remainderCoeff Φ φ f τ₁ p x‖ ^ 2 / p.I.length else 0 with hwc
  have hwc0 : ∀ p, 0 ≤ wc p := fun p => by
    simp only [hwc]; split_ifs
    · exact div_nonneg (by positivity) (pow2_pos _).le
    · exact le_rfl
  have hLHS : ∀ y, (∑ p ∈ P, if Active U x p then
      ‖remainderCoeff Φ φ f τ p x - remainderCoeff Φ φ f τ₁ p x‖ ^ 2 / p.I.length *
        ind p.I.set y else 0) = r07_sum P wc y := by
    intro y; unfold r07_sum
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hwc]; split_ifs <;> simp
  simp_rw [hLHS]
  have hind0 : ∀ (I : Cell) y, 0 ≤ ind I.set y := fun I y => by unfold ind; split_ifs <;> norm_num
  have hsum0 : ∀ (T : Finset Tile) (w : Tile → ℝ), (∀ p, 0 ≤ w p) → ∀ y, 0 ≤ r07_sum T w y :=
    fun T w hw y => Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (hind0 _ _)
  have hsplit : ∀ y, r07_sum P wc y ≤ 2 * (r07_sum P' wa y + CB * lam ^ 2) := by
    intro y
    have hscale := k15rc_scale_sum σ c a P p₁ sh hUniv hanc y
    calc r07_sum P wc y = ∑ p ∈ P', ‖remainderCoeff Φ φ f τ p x -
          remainderCoeff Φ φ f τ₁ p x‖ ^ 2 / p.I.length * ind p.I.set y := by
          unfold r07_sum; rw [hP', Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hwc]; split_ifs <;> simp
      _ ≤ ∑ p ∈ P', (2 * (wa p * ind p.I.set y) +
            2 * (Cb * lam ^ 2 * ((p.I.length / s₁) ^ 2 * ind p.I.set y))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP := hP'P hp
          have hsp : 0 < p.I.length := pow2_pos _
          rw [hdec p hpP]
          have hab : ‖ac p + b p‖ ^ 2 ≤ 2 * ‖ac p‖ ^ 2 + 2 * ‖b p‖ ^ 2 := by
            have := norm_add_le (ac p) (b p)
            nlinarith [norm_nonneg (ac p), norm_nonneg (b p), norm_nonneg (ac p + b p),
              sq_nonneg (‖ac p‖ - ‖b p‖)]
          have hbp := hbB p hp
          have hi := hind0 p.I y
          have key : ‖ac p + b p‖ ^ 2 / p.I.length ≤
              2 * wa p + 2 * (Cb * lam ^ 2 * (p.I.length / s₁) ^ 2) := by
            simp only [hwa]
            calc ‖ac p + b p‖ ^ 2 / p.I.length ≤ (2 * ‖ac p‖ ^ 2 + 2 * ‖b p‖ ^ 2) / p.I.length := by
                  gcongr
              _ = 2 * (‖ac p‖ ^ 2 / p.I.length) + 2 * (‖b p‖ ^ 2 / p.I.length) := by ring
              _ ≤ _ := by
                  have : ‖b p‖ ^ 2 / p.I.length ≤ Cb * lam ^ 2 * (p.I.length / s₁) ^ 2 := by
                    linarith
                  linarith
          calc ‖ac p + b p‖ ^ 2 / p.I.length * ind p.I.set y
              ≤ (2 * wa p + 2 * (Cb * lam ^ 2 * (p.I.length / s₁) ^ 2)) * ind p.I.set y :=
                mul_le_mul_of_nonneg_right key hi
            _ = _ := by ring
      _ = 2 * r07_sum P' wa y + 2 * (Cb * lam ^ 2) *
            ∑ p ∈ P', (p.I.length / s₁) ^ 2 * ind p.I.set y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          unfold r07_sum; ring
      _ ≤ 2 * r07_sum P' wa y + 2 * (Cb * lam ^ 2) *
            ∑ p ∈ P, (p.I.length / s₁) ^ 2 * ind p.I.set y := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg hP'P
            (f := fun p => (p.I.length / s₁) ^ 2 * ind p.I.set y)
            (fun p _ _ => mul_nonneg (by positivity) (hind0 _ _))
          linarith [mul_le_mul_of_nonneg_left hsub (show (0:ℝ) ≤ 2 * (Cb * lam ^ 2) by positivity)]
      _ ≤ 2 * r07_sum P' wa y + 2 * (Cb * lam ^ 2) * 2 := by gcongr
      _ = 2 * (r07_sum P' wa y + CB * lam ^ 2) := by rw [hCB]; ring
  have hfin : volume p₁.I.set < ∞ := by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top
  have hptw : ∀ y, (r07_sum P wc y) ^ n ≤
      4 ^ n * ((r07_sum P' wa y) ^ n + (CB * lam ^ 2) ^ n) := by
    intro y
    have hS := hsum0 P' wa hwa0 y
    calc (r07_sum P wc y) ^ n ≤ (2 * (r07_sum P' wa y + CB * lam ^ 2)) ^ n :=
          pow_le_pow_left₀ (hsum0 P wc hwc0 y) (hsplit y) n
      _ = 2 ^ n * (r07_sum P' wa y + CB * lam ^ 2) ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (2 ^ n * ((r07_sum P' wa y) ^ n + (CB * lam ^ 2) ^ n)) := by
          gcongr; exact r07_pow_add _ _ hS (by positivity) n
      _ = 4 ^ n * ((r07_sum P' wa y) ^ n + (CB * lam ^ 2) ^ n) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have hintA : IntegrableOn (fun y => (r07_sum P' wa y) ^ n) p₁.I.set :=
    r07_int_on P' wa n _ hfin
  have hintC : IntegrableOn (fun _ : ℝ => (CB * lam ^ 2) ^ n) p₁.I.set :=
    integrableOn_const hfin.ne
  have hvol : (volume.restrict p₁.I.set).real univ = s₁ := by
    rw [Measure.real, Measure.restrict_apply_univ, r07_cell_vol]
    exact ENNReal.toReal_ofReal (le_of_lt (pow2_pos _))
  have hsq : (2 * Real.sqrt (CA + CB)) ^ 2 = 4 * (CA + CB) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hfact : (Nat.factorial n : ℝ) ≤ (m : ℝ) ^ (2 * n) := by
    have h1' : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h2' : (n : ℝ) ^ n ≤ (m : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by rw [hmn]; linarith) n
    have h3' : (m : ℝ) ^ n ≤ (m : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ (by rw [hmn]; linarith) (by omega)
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (2 * n) := one_le_pow₀ (by rw [hmn]; linarith)
  calc ∫ y in p₁.I.set, (r07_sum P wc y) ^ n
      ≤ ∫ y in p₁.I.set, 4 ^ n * ((r07_sum P' wa y) ^ n + (CB * lam ^ 2) ^ n) :=
        integral_mono (r07_int_on P wc n _ hfin) ((hintA.add hintC).const_mul _) hptw
    _ = 4 ^ n * ((∫ y in p₁.I.set, (r07_sum P' wa y) ^ n) + (CB * lam ^ 2) ^ n * s₁) := by
        rw [integral_const_mul, integral_add hintA hintC, integral_const, smul_eq_mul, hvol,
          mul_comm s₁]
    _ ≤ 4 ^ n * ((Nat.factorial n : ℝ) * (CA * lam ^ 2) ^ n * s₁ + (CB * lam ^ 2) ^ n * s₁) := by
        gcongr
    _ = 4 ^ n * ((Nat.factorial n : ℝ) * CA ^ n + CB ^ n) * (lam ^ 2) ^ n * s₁ := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ 4 ^ n * ((m : ℝ) ^ (2 * n) * (CA + CB) ^ n) * (lam ^ 2) ^ n * s₁ := by
        gcongr
        calc (Nat.factorial n : ℝ) * CA ^ n + CB ^ n
            ≤ (m : ℝ) ^ (2 * n) * CA ^ n + (m : ℝ) ^ (2 * n) * CB ^ n := by
              gcongr
              nlinarith [pow_pos hCBpos n]
          _ = (m : ℝ) ^ (2 * n) * (CA ^ n + CB ^ n) := by ring
          _ ≤ (m : ℝ) ^ (2 * n) * (CA + CB) ^ n := by
              gcongr; exact pow_add_pow_le hCApos.le hCBpos.le (by omega)
    _ = (2 * Real.sqrt (CA + CB) * m * lam) ^ (2 * n) * s₁ := by
        have e1 : (2 * Real.sqrt (CA + CB) * m * lam) ^ (2 * n) =
            (4 * (CA + CB)) ^ n * ((m:ℝ) ^ 2) ^ n * (lam ^ 2) ^ n := by
          rw [pow_mul, show (2 * Real.sqrt (CA + CB) * m * lam) ^ 2 = 4 * (CA + CB) * (m:ℝ) ^ 2 * lam ^ 2 by
            rw [mul_pow, mul_pow, hsq], mul_pow, mul_pow]
        have e2 : (m:ℝ) ^ (2 * n) = ((m:ℝ) ^ 2) ^ n := pow_mul _ _ _
        rw [e1, e2, mul_pow (4:ℝ) (CA + CB)]; ring

/-- A fixed Schwartz function has uniformly bounded seminorms up to any order. -/
lemma k15ro_seminorm_bound (Φ : SchwartzMap ℝ ℂ) (N : ℕ) :
    ∃ M : ℝ, ∀ k n : ℕ, k ≤ N → n ≤ N → SchwartzMap.seminorm ℝ k n Φ ≤ M := by
  refine ⟨∑ k ∈ Finset.range (N+1), ∑ n ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ k n Φ,
    fun k n hk hn => ?_⟩
  have h1 : SchwartzMap.seminorm ℝ k n Φ ≤ ∑ n' ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ k n' Φ :=
    Finset.single_le_sum (f := fun n' => SchwartzMap.seminorm ℝ k n' Φ)
      (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
  have h2 : ∑ n' ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ k n' Φ ≤
      ∑ k' ∈ Finset.range (N+1), ∑ n' ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ k' n' Φ :=
    Finset.single_le_sum (f := fun k' => ∑ n' ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ k' n' Φ)
      (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
  exact h1.trans h2

/-- For `GenPacketFamily`: in an ancestor class a tile is determined by `I`. -/
lemma k15ro_tile_inj {A sg c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    {p₁ : Tile} {σ : ℤ} (hPF : GenPacketFamily A sg c a (insert p₁ P) φ)
    (hAnc : ancestorClass P p₁ σ)
    {p p' : Tile} (hp : p ∈ P) (hp' : p' ∈ P) (hI : p.I = p'.I) : p = p' := by
  obtain ⟨⟨_, _, _, _, hV, ⟨r, s, hrs⟩, _⟩, _, _⟩ := hPF
  have hpm : p ∈ insert p₁ P := Finset.mem_insert_of_mem hp
  have hpm' : p' ∈ insert p₁ P := Finset.mem_insert_of_mem hp'
  obtain ⟨_, hok, hog, _, hck, hcd, _⟩ := hV p hpm
  obtain ⟨_, hok', hog', _, hck', hcd', _⟩ := hV p' hpm'
  obtain ⟨_, hcg, hb⟩ := hrs p hpm
  obtain ⟨_, hcg', hb'⟩ := hrs p' hpm'
  have hoi := (hAnc.2 p hp).2
  have hoi' := (hAnc.2 p' hp').2
  have hk : p.omega.k = p'.omega.k := by rw [hok, hok', hI]
  have homega : p.omega = p'.omega := by
    exact o02_cell_ext hk (by rw [hoi, hoi', hk]) (by rw [hog, hog'])
  have hx : p.omega.center ∈ p.coarse.set := hcd (o02_center_mem_dilate _ 7 (by norm_num))
  have hx' : p.omega.center ∈ p'.coarse.set := by
    rw [homega]; exact hcd' (o02_center_mem_dilate _ 7 (by norm_num))
  have hcoarse : p.coarse = p'.coarse :=
    o02_cell_eq_of_mem (by rw [hck, hck', hI]) (by rw [hcg, hcg']) hx hx'
  have key : p.I = p'.I ∧ p.omega = p'.omega ∧ p.coarse = p'.coarse ∧ p.band = p'.band :=
    ⟨hI, homega, hcoarse, hb.trans hb'.symm⟩
  cases p; cases p'; simp only [Tile.mk.injEq]; exact key

/-- For `GenPacketFamily`: the packets demodulated at `c(ω_{p₁})` have Fourier
support in the reflected window `reflSupport σ c |I_p|`. -/
lemma k15ro_freq {A sg c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    {p₁ : Tile} {σ : ℤ} (hPF : GenPacketFamily A sg c a (insert p₁ P) φ)
    (hAnc : ancestorClass P p₁ σ) {p : Tile} (hp : p ∈ P) :
    |lowerCenterS sg c p - p₁.omega.center| * p.I.length ≤ c + 2 ∧
    ∀ ξ, ξ + p₁.omega.center ∈ p.lowerS sg c → ξ ∈ reflSupport sg c p.I.length := by
  obtain ⟨⟨hsg, hc, _, _, hV, _⟩, _, _⟩ := hPF
  obtain ⟨_, hok, hog, _⟩ := hV p (Finset.mem_insert_of_mem hp)
  have hoi := (hAnc.2 p hp).2
  obtain ⟨hσ1, hσ2⟩ := Finset.mem_Icc.mp hAnc.1
  have hσ1' : (-1:ℝ) ≤ σ := by exact_mod_cast hσ1
  have hσ2' : (σ:ℝ) ≤ 1 := by exact_mod_cast hσ2
  set ω := p₁.omega.center with hω
  set s := p.I.length with hs
  set L := p.omega.length with hL
  have hs0 : 0 < s := pow2_pos _
  have hL0 : 0 < L := pow2_pos _
  have hLs : L * s = 1 := by
    simp only [hL, hs, Cell.length, pow2, hok, zpow_neg]
    exact inv_mul_cancel₀ (by positivity)
  have hdiv : ∀ t : ℝ, t / s = t * L := fun t => by
    rw [div_eq_iff hs0.ne', mul_assoc, hLs, mul_one]
  set J0 := cellAt 0 p.omega.k ω with hJ0
  have hmem : ω ∈ J0.set := f01_mem_cellAt 0 p.omega.k ω
  have hJ0l : J0.left = L * J0.index := o02_left_grid0 J0 rfl
  rw [Cell.set_eq, mem_Ico, hJ0l] at hmem
  have hJ0len : pow2 J0.k = L := rfl
  rw [hJ0len] at hmem
  have hol : p.omega.left = L * ((J0.index : ℝ) + σ) := by
    rw [o02_left_grid0 _ hog, hoi]; push_cast; ring
  have hLσ1 : -L ≤ L * σ := by nlinarith
  have hLσ2 : L * σ ≤ L := by nlinarith
  have hcL : 0 ≤ c * L := by nlinarith
  constructor
  · have hx : |lowerCenterS sg c p - ω| ≤ (c + 2) * L := by
      unfold lowerCenterS Cell.center
      rw [hol, ← hs, hdiv]
      rw [abs_le]
      rcases hsg with rfl | rfl <;> constructor <;> nlinarith
    calc |lowerCenterS sg c p - ω| * s ≤ (c + 2) * L * s := mul_le_mul_of_nonneg_right hx hs0.le
      _ = c + 2 := by rw [mul_assoc, hLs, mul_one]
  · intro ξ hξ
    simp only [Tile.lowerS, mem_ofPred_eq] at hξ
    rw [Cell.set_eq, mem_Ico, hol, ← hs, hdiv] at hξ
    have hlen : pow2 p.omega.k = L := rfl
    rw [hlen] at hξ
    show (c - 4) / s ≤ -(sg * ξ) ∧ -(sg * ξ) ≤ (c + 4) / s
    rw [hdiv, hdiv]
    rcases hsg with rfl | rfl <;> constructor <;> nlinarith

def localMomentSquare (r : Fin 3) (q : Tile × ℤ) : Cube 2 :=
  (SquareTile.mk ⟨q.1.I.k, q.2, r⟩ q.1).square

def localMomentRegion (I : Cell) (p₁ : Tile) : Cube 2 :=
  ⟨p₁.I.k, ![I.index, p₁.I.index], ![I.grid, p₁.I.grid]⟩

def localMomentSquares (P : Finset Tile) (U : Set Plane) (I : Cell) (p₁ : Tile) :
    Finset (Cube 2) :=
  let B : ℕ := ⌈|I.left| + I.length⌉₊ + 2
  ((P ×ˢ Finset.Icc (-(B : ℤ)) B).image (localMomentSquare I.grid)).filter
    (fun Q ↦ Q.set ⊆ (localMomentRegion I p₁).set ∧ ∃ z ∈ Q.set, z ∉ U)

lemma localMomentRegion_mem (I : Cell) (p₁ : Tile) (hIk : I.k = p₁.I.k) (z : Plane) :
    z ∈ (localMomentRegion I p₁).set ↔ z 0 ∈ I.set ∧ z 1 ∈ p₁.I.set := by
  have hR0 : (localMomentRegion I p₁).axis 0 = I := by
    show (⟨p₁.I.k, I.index, I.grid⟩ : Cell) = I
    rw [← hIk]
  show (∀ i, z i ∈ ((localMomentRegion I p₁).axis i).set) ↔ _
  rw [Fin.forall_fin_two, hR0]
  rfl

lemma kernel_realCoeff_sq_ge (K : KernelFamily 2) (Q : Cube 2) (v : Plane → ℂ)
    (b : ℝ → ℂ) (s : ℝ) (hs : 0 < s)
    (hkerval : ∀ z : Plane, ‖∫ y, K.kernel Q z y * v y‖ =
      s ^ (-(1/2 : ℝ)) * ‖b (z 0)‖)
    (hbound : ∃ B, ∀ x, ‖b x‖ ≤ B) (x y : ℝ) (hz : point x y ∈ K.eligible Q) :
    ‖b x‖ ^ 2 / s ≤ (K.realCoeff Q v) ^ 2 := by
  obtain ⟨B, hB⟩ := hbound
  have hreal := o02_realCoeff_ge K Q v (s ^ (-(1/2 : ℝ)) * B)
    (fun z _ ↦ by
      rw [hkerval]
      exact mul_le_mul_of_nonneg_left (hB _) (Real.rpow_nonneg hs.le _))
    (point x y) hz
  rw [hkerval, w08_point0] at hreal
  have hsq : (s ^ (-(1/2 : ℝ))) ^ 2 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
    exact Real.rpow_neg_one _
  calc ‖b x‖ ^ 2 / s = (s ^ (-(1/2 : ℝ)) * ‖b x‖) ^ 2 := by
        rw [mul_pow, hsq]
        ring
    _ ≤ (K.realCoeff Q v) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hs.le _) (norm_nonneg _)) hreal 2

lemma active_packet_sum_le_positive_sum (P : Finset Tile) (U : Set Plane)
    (I : Cell) (p₁ : Tile) (hIk : I.k = p₁.I.k)
    (hsub : ∀ p ∈ P, p.I.set ⊆ p₁.I.set) (h13 : ∀ p ∈ P, 13 ≤ p.I.k)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, p.I = p'.I → p = p')
    (tileOf : Cell → Tile) (htileOf : ∀ p ∈ P, tileOf p.I = p)
    (K : KernelFamily 2) (v : Plane → ℂ) (b : Tile → ℝ → ℂ)
    (hE : ∀ Q, K.eligible Q = {z | z ∈ Q.set ∧ Active U (z 0) (tileOf (Q.axis 1))})
    (hkerval : ∀ p ∈ P, ∀ n : ℤ, ∀ z : Plane,
      ‖∫ y, K.kernel (localMomentSquare I.grid (p, n)) z y * v y‖ =
        p.I.length ^ (-(1/2 : ℝ)) * ‖b p (z 0)‖)
    (hbound : ∀ p ∈ P, ∃ B, ∀ x, ‖b p x‖ ≤ B) :
    ∀ x ∈ I.set, ∀ y ∈ p₁.I.set,
      (∑ p ∈ P, if Active U x p then ‖b p x‖^2 / p.I.length * ind p.I.set y else 0) ≤
        positiveSum ((localMomentSquares P U I p₁).filter
          (fun Q ↦ Q.set ⊆ (localMomentRegion I p₁).set))
          (fun Q ↦ (K.realCoeff Q v)^2) (point x y) := by
  intro x hx y _hy
  set Pa := P.filter (fun p ↦ Active U x p ∧ y ∈ p.I.set) with hPa
  let G : Tile → Cube 2 := fun p ↦
    localMomentSquare I.grid (p, (cellAt I.grid p.I.k x).index)
  have hS : (∑ p ∈ P, if Active U x p then
      ‖b p x‖^2 / p.I.length * ind p.I.set y else 0) =
      ∑ p ∈ Pa, ‖b p x‖^2 / p.I.length := by
    rw [hPa, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold ind
    by_cases ha : Active U x p <;> by_cases hyp : y ∈ p.I.set <;> simp [ha, hyp]
  have hGset : ∀ p (z : Plane), z ∈ (G p).set ↔
      z 0 ∈ (cellAt I.grid p.I.k x).set ∧ z 1 ∈ p.I.set := by
    intro p z
    show (∀ i, z i ∈ ((G p).axis i).set) ↔ _
    rw [Fin.forall_fin_two]
    rfl
  let B : ℕ := ⌈|I.left| + I.length⌉₊ + 2
  have hxB : |x| + 2 ≤ (B : ℝ) := by
    rw [Cell.set_eq, mem_Ico] at hx
    have hl := pow2_pos I.k
    have h1 : |x| ≤ |I.left| + I.length := by
      rw [abs_le]
      constructor <;>
        · have := neg_abs_le I.left
          have := le_abs_self I.left
          unfold Cell.length
          linarith
    have h2 := Nat.le_ceil (|I.left| + I.length)
    dsimp only [B]
    push_cast
    linarith
  have hfacts : ∀ p ∈ Pa,
      G p ∈ (localMomentSquares P U I p₁).filter
        (fun Q ↦ Q.set ⊆ (localMomentRegion I p₁).set) ∧
      ‖b p x‖^2 / p.I.length ≤
        (if point x y ∈ (G p).set then (K.realCoeff (G p) v)^2 else 0) := by
    intro p hpa
    obtain ⟨hp, hact, hyp⟩ := Finset.mem_filter.mp hpa
    have hk : p.I.k ≤ I.k := by
      rw [hIk]
      exact o02_k_le (hsub p hp)
    have hcell := o02_cellAt_sub I p.I.k hk x hx
    have hGR : (G p).set ⊆ (localMomentRegion I p₁).set := by
      intro z hz
      rw [hGset] at hz
      rw [localMomentRegion_mem I p₁ hIk]
      exact ⟨hcell hz.1, hsub p hp hz.2⟩
    have hGP' : G p ∈ localMomentSquares P U I p₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(p, (cellAt I.grid p.I.k x).index),
          Finset.mem_product.mpr ⟨hp, Finset.mem_Icc.mpr ?_⟩, rfl⟩, hGR, ?_⟩
      · have hib := o02_index_bound I.grid p.I.k (by linarith [h13 p hp]) x
        obtain ⟨hl, hr⟩ := abs_le.mp (hib.trans hxB)
        constructor
        · exact_mod_cast (by linarith : -(B : ℝ) ≤ ((cellAt I.grid p.I.k x).index : ℝ))
        · exact_mod_cast (by linarith : ((cellAt I.grid p.I.k x).index : ℝ) ≤ (B : ℝ))
      · obtain ⟨y', hy'I, hy'U⟩ := Set.not_subset.mp hact
        refine ⟨point x y', ?_, hy'U⟩
        rw [hGset, w08_point0, w08_point1]
        exact ⟨f01_mem_cellAt _ _ _, hy'I⟩
    have hzQ : point x y ∈ (G p).set := by
      rw [hGset, w08_point0, w08_point1]
      exact ⟨f01_mem_cellAt _ _ _, hyp⟩
    have hzE : point x y ∈ K.eligible (G p) := by
      rw [hE]
      refine ⟨hzQ, ?_⟩
      change Active U ((point x y) 0) (tileOf p.I)
      rw [w08_point0, htileOf p hp]
      exact hact
    refine ⟨Finset.mem_filter.mpr ⟨hGP', hGR⟩, ?_⟩
    rw [ite_eq_left hzQ]
    exact kernel_realCoeff_sq_ge K (G p) v (b p) p.I.length (pow2_pos _)
      (hkerval p hp _) (hbound p hp) x y hzE
  have hGinj : ∀ p ∈ Pa, ∀ p' ∈ Pa, G p = G p' → p = p' := by
    intro p hp p' hp' h
    have h' := congrArg (fun Q : Cube 2 ↦ Q.axis 1) h
    exact hinj p (Finset.mem_filter.mp hp).1 p' (Finset.mem_filter.mp hp').1 h'
  rw [hS]
  calc ∑ p ∈ Pa, ‖b p x‖^2 / p.I.length
      ≤ ∑ p ∈ Pa, (if point x y ∈ (G p).set then (K.realCoeff (G p) v)^2 else 0) :=
        Finset.sum_le_sum fun p hp ↦ (hfacts p hp).2
    _ = ∑ Q ∈ Pa.image G, (if point x y ∈ Q.set then (K.realCoeff Q v)^2 else 0) :=
        (Finset.sum_image (f := fun Q ↦ if point x y ∈ Q.set then
          (K.realCoeff Q v)^2 else 0) hGinj).symm
    _ ≤ ∑ Q ∈ (localMomentSquares P U I p₁).filter
        (fun Q ↦ Q.set ⊆ (localMomentRegion I p₁).set),
        (if point x y ∈ Q.set then (K.realCoeff Q v)^2 else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun Q _ _ ↦ by
        split_ifs <;> positivity
      intro Q hQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
      exact (hfacts p hp).1
    _ = _ := rfl

lemma bounded_slice_majorant (I J : Cell) (R : Cube 2)
    (hRmem : ∀ x y, point x y ∈ R.set ↔ x ∈ I.set ∧ y ∈ J.set)
    (S : ℝ → ℝ → ℝ) (T : Plane → ℝ)
    (hS0 : ∀ x y, 0 ≤ S x y) (hTm : Measurable T) (hT0 : ∀ z, 0 ≤ T z)
    (M : ℝ) (hTb : ∀ z, |T z| ≤ M) (m : ℕ)
    (hptw : ∀ x ∈ I.set, ∀ y ∈ J.set, S x y ≤ T (point x y)) :
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∃ B, ∀ x, G x ≤ B) ∧
      (∀ x ∈ I.set, (∫ y in J.set, S x y ^ m) ≤ G x) ∧
      (∫ x in I.set, G x) ≤ ∫ z in R.set, T z ^ m := by
  have hJfin : volume J.set < ∞ := by
    rw [Cell.set_eq, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hJm : MeasurableSet J.set := by rw [Cell.set_eq]; exact measurableSet_Ico
  have hgm : Measurable (fun q : ℝ × ℝ ↦ T (point q.1 q.2) ^ m) :=
    (hTm.comp w08P.measurable).pow_const _
  have hTpow : ∀ z, T z ^ m ≤ M ^ m := fun z ↦
    pow_le_pow_left₀ (hT0 z) ((le_abs_self _).trans (hTb z)) _
  have hnorm : ∀ x y, ‖T (point x y) ^ m‖ ≤ M ^ m := fun x y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hT0 _) _)]
    exact hTpow _
  have hintJ : ∀ x, IntegrableOn (fun y ↦ T (point x y) ^ m) J.set := fun x ↦
    Measure.integrableOn_of_bounded (M := M ^ m) hJfin.ne
      (hgm.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun y ↦ hnorm x y)
  refine ⟨fun x ↦ ∫ y in J.set, T (point x y) ^ m, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hgm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict J.set)).measurable
  · exact fun x ↦ integral_nonneg fun y ↦ pow_nonneg (hT0 _) _
  · refine ⟨M ^ m * (volume J.set).toReal, fun x ↦ ?_⟩
    have := norm_setIntegral_le_of_norm_le_const hJfin (fun y _ ↦ hnorm x y)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ this)
  · intro x hx
    refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ pow_nonneg (hS0 x y) _) (hintJ x) ?_
    refine (ae_restrict_iff' hJm).mpr (ae_of_all _ fun y hy ↦ ?_)
    exact pow_le_pow_left₀ (hS0 x y) (hptw x hx y hy) _
  · exact o02_compare I J R hRmem (fun x y ↦ T (point x y)) T (fun x y ↦ hT0 _)
      (fun x _ y _ ↦ le_rfl) hTm M hTb m

/-- The norm of a demodulated packet kernel is the corresponding convolution coefficient. -/
lemma packet_kernel_norm (P : Finset (Cube 2)) (E : Cube 2 → Set Plane)
    (Ψ : SchwartzMap ℝ ℂ) (φV : Cell → SchwartzMap ℝ ℂ) (p : Tile)
    (r : Fin 3) (n : ℤ) (φ : SchwartzMap ℝ ℂ) (ω τ : ℝ)
    (u : Plane → ℂ) (hu : MemLp u 2 volume)
    (hφV : φV p.I = o02Mod (-ω) φ) (z : Plane) :
    ‖∫ y, (packetKernel2 P E Ψ φV).kernel (localMomentSquare r (p, n)) z y *
      (character (-(τ * y 0 + ω * y 1)) * u y)‖ =
      p.I.length ^ (-(1/2 : ℝ)) *
        ‖coeff (fun y ↦ horizontalConvolution (modulation τ (dilation p.I.length Ψ))
          u (point (z 0) y)) φ‖ := by
  have hs : 0 < p.I.length := pow2_pos _
  change ‖∫ y, (((p.I.length ^ (-(1/2 : ℝ)) : ℝ) : ℂ) *
    dilation p.I.length Ψ (z 0 - y 0) * conj (φV p.I (y 1))) *
    (character (-(τ * y 0 + ω * y 1)) * u y)‖ = _
  rw [hφV, o02_kernel u hu τ ω p.I.length hs Ψ φ (o02Mod (-ω) φ)
    (fun y ↦ o02Mod_apply _ _ y) z]
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), norm_character, mul_one]

/-- Transfer the packet moment estimate to a bounded measurable majorant on a slice. -/
lemma local_packet_moment_majorant (P : Finset Tile) (U : Set Plane)
    (I : Cell) (p₁ : Tile) (hIk : I.k = p₁.I.k)
    (hsub : ∀ p ∈ P, p.I.set ⊆ p₁.I.set) (h13 : ∀ p ∈ P, 13 ≤ p.I.k)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, p.I = p'.I → p = p')
    (tileOf : Cell → Tile) (htileOf : ∀ p ∈ P, tileOf p.I = p)
    (K : KernelFamily 2) (v : Plane → ℂ) (b : Tile → ℝ → ℂ)
    (hE : ∀ Q, K.eligible Q = {z | z ∈ Q.set ∧ Active U (z 0) (tileOf (Q.axis 1))})
    (hkerval : ∀ p ∈ P, ∀ n : ℤ, ∀ z : Plane,
      ‖∫ y, K.kernel (localMomentSquare I.grid (p, n)) z y * v y‖ =
        p.I.length ^ (-(1/2 : ℝ)) * ‖b p (z 0)‖)
    (hbound : ∀ p ∈ P, ∃ B, ∀ x, ‖b p x‖ ≤ B)
    (C lam : ℝ) (hC : 0 < C) (m : ℕ) (hm : 2 ≤ m)
    (hmain : (∫ z in (localMomentRegion I p₁).set,
      (positiveSum ((localMomentSquares P U I p₁).filter
        (fun Q ↦ Q.set ⊆ (localMomentRegion I p₁).set))
        (fun Q ↦ (K.realCoeff Q v)^2) z)^(m-1)) ≤
      ((m-1).factorial : ℝ) * (C * lam^2)^(m-1) * (localMomentRegion I p₁).vol) :
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∃ M, ∀ x, G x ≤ M) ∧
      (∀ x ∈ I.set, (∫ y in p₁.I.set,
        (∑ p ∈ P, if Active U x p then ‖b p x‖^2 / p.I.length * ind p.I.set y
          else 0)^(m-1)) ≤ G x) ∧
      (∫ x in I.set, G x) ≤ ((C+1)*m*lam)^(2*(m-1))*I.length*p₁.I.length := by
  let R := localMomentRegion I p₁
  let S := (localMomentSquares P U I p₁).filter (fun Q ↦ Q.set ⊆ R.set)
  let T : Plane → ℝ := positiveSum S (fun Q ↦ (K.realCoeff Q v)^2)
  have hRmem : ∀ x y, point x y ∈ R.set ↔ x ∈ I.set ∧ y ∈ p₁.I.set := by
    intro x y
    rw [localMomentRegion_mem I p₁ hIk, w08_point0, w08_point1]
  have hTm : Measurable T := by
    unfold T positiveSum
    exact Finset.measurable_sum _ fun Q _ ↦
      Measurable.ite (Cube.measurableSet Q) measurable_const measurable_const
  have hT0 : ∀ z, 0 ≤ T z := fun z ↦ Finset.sum_nonneg fun Q _ ↦ by
    split_ifs <;> positivity
  have hTb : ∀ z, |T z| ≤ ∑ Q ∈ S, (K.realCoeff Q v)^2 := by
    intro z
    rw [abs_of_nonneg (hT0 z)]
    exact Finset.sum_le_sum fun Q _ ↦ by split_ifs; exacts [le_rfl, by positivity]
  have hS0 : ∀ x y, 0 ≤ ∑ p ∈ P,
      (if Active U x p then ‖b p x‖^2 / p.I.length * ind p.I.set y else 0) := by
    intro x y
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have := pow2_pos p.I.k
    have hind : 0 ≤ ind p.I.set y := by unfold ind; split_ifs <;> norm_num
    split_ifs
    · exact mul_nonneg (div_nonneg (sq_nonneg _) this.le) hind
    · exact le_rfl
  have hptw := active_packet_sum_le_positive_sum P U I p₁ hIk hsub h13 hinj
    tileOf htileOf K v b hE hkerval hbound
  obtain ⟨G, hGm, hG0, hGb, hGdom, hGint⟩ :=
    bounded_slice_majorant I p₁.I R hRmem
      (fun x y ↦ ∑ p ∈ P, if Active U x p then ‖b p x‖^2 / p.I.length * ind p.I.set y else 0)
      T hS0 hTm hT0 _ hTb (m - 1) hptw
  refine ⟨G, hGm, hG0, hGb, hGdom, hGint.trans ?_⟩
  have hvol : R.vol = I.length * p₁.I.length := by
    show pow2 p₁.I.k ^ 2 = pow2 I.k * pow2 p₁.I.k
    rw [hIk]
    ring
  calc (∫ z in R.set, T z ^ (m - 1))
      ≤ ((m-1).factorial : ℝ) * (C * lam^2)^(m-1) * R.vol := hmain
    _ ≤ ((C+1)*m*lam)^(2*(m-1)) * R.vol :=
      o02_final_arith C lam R.vol m hC hm
        (by rw [hvol]; exact mul_nonneg (pow2_pos _).le (pow2_pos _).le)
    _ = _ := by rw [hvol]; ring

/-- The fixed-frequency local remainder moment along a general curve, with a measurable
bounded majorant, for `GenPacketFamily`, frozen at any `τ₁` in the window
`|I_{p₁}| |τ₁ - γ(c(ω_{p₁}))| ≤ 15` (where the frozen symbol lies in the Whitney strip);
from the generalized local moment bound `k13_v18`. -/
theorem k15rc_o02 (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (Φ : ℝ → ℂ) (hA : 0 < A)
    (hc : 512 ≤ c) (hc' : c < 2048)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ)
      (U : Set Plane) (lam τ₁ : ℝ) (p₁ : Tile) (s : ℤ) (I : Cell) (m : ℕ),
    GenPacketFamily A σ c a (insert p₁ P) φ → RemainderEnvironment f U lam →
    ancestorClass P p₁ s → I.k = p₁.I.k → 2 ≤ m →
    p₁.I.length * |τ₁ - γ p₁.omega.center| ≤ 15 →
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∃ M, ∀ x, G x ≤ M) ∧
      (∀ x ∈ I.set, (∫ y in p₁.I.set,
        (∑ p ∈ P, if Active U x p then
          ‖remainderCoeff Φ φ f τ₁ p x‖^2/p.I.length*ind p.I.set y
          else 0)^(m-1)) ≤ G x) ∧
      (∫ x in I.set, G x) ≤ (C*m*lam)^(2*(m-1))*I.length*p₁.I.length := by
  by_cases hσ : σ = 1 ∨ σ = -1
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro P φ f U lam τ₁ p₁ s I m hPF
    exact absurd hPF.1.1 hσ
  set ΦV : SchwartzMap ℝ ℂ := 𝓕⁻ (hΦ.2.1.toSchwartzMap (contDiff_infty.mpr hΦ.1)) with hΦVdef
  have hΦV : ∀ t, fourier1 ΦV t = Φ t := o02_fourier_PhiV hΦ
  set A' := A * (1 + 2 * Real.pi * (c + 2)) ^ 40 with hA'
  have hc0 : 0 < c := (show (0 : ℝ) < 512 by norm_num).trans_le hc
  have hA'0 : 0 < A' := mul_pos hA (pow_pos (by positivity) _)
  obtain ⟨N₀, hN₀⟩ := k13_v18 A' σ c hA'0 hσ hc hc'
  obtain ⟨M, hM⟩ := k15ro_seminorm_bound ΦV N₀
  obtain ⟨C₁, hC₁, hV18M⟩ := hN₀ M
  have hV18 := hV18M ΦV hM
  refine ⟨C₁ + 1, add_pos hC₁ zero_lt_one, ?_⟩
  intro P φ f U lam τ₁ p₁ s I m hPF hEnv hAnc hIk hm _hwin
  obtain ⟨hlam, _, hUfin, _, hVloc, hsub, hbadU, _⟩ := hEnv
  have hrs := hPF.1.2.2.2.2.2.1
  obtain ⟨rr, ss, hrs⟩ := hrs
  have hgrid : ∀ p ∈ P, p.I.grid = p₁.I.grid := fun p hp => by
    rw [(hrs p (Finset.mem_insert_of_mem hp)).1, (hrs p₁ (Finset.mem_insert_self _ _)).1]
  have h13 : ∀ p ∈ P, 13 ≤ p.I.k := fun p hp =>
    (hPF.1.2.2.2.2.1 p (Finset.mem_insert_of_mem hp)).1
  set τ := τ₁ with hτ
  set ω := p₁.omega.center with hω
  set uL := multiplierL2 (fun ξ : Plane ↦ hilbertSymbol τ (ξ 0)) (asL2 (f : Plane → ℂ)) with huL
  set u : Plane → ℂ := (uL : Plane → ℂ) with hu
  set u2 : Plane → ℂ := fun y => character (-(τ * y 0 + ω * y 1)) * u y with hu2
  set r0 := I.grid with hr0
  set rv := p₁.I.grid with hrv
  set rg : Fin 2 → Fin 3 := ![r0, rv] with hrg
  let tileOf : Cell → Tile := fun J => if h : ∃ p ∈ P, p.I = J then h.choose else p₁
  have htileOf : ∀ p ∈ P, tileOf p.I = p := by
    intro p hp
    have h : ∃ p' ∈ P, p'.I = p.I := ⟨p, hp, rfl⟩
    simp only [tileOf, dite_eq_left_of_eq_true (eq_true h)]
    exact k15ro_tile_inj hPF hAnc h.choose_spec.1 hp h.choose_spec.2
  let ψ : Tile → SchwartzMap ℝ ℂ := fun p => o02Mod (-ω) (φ p)
  let φV : Cell → SchwartzMap ℝ ℂ := fun J => ψ (tileOf J)
  have hφVp : ∀ p ∈ P, φV p.I = ψ p := fun p hp => by simp only [φV, htileOf p hp]
  let E : Cube 2 → Set Plane := fun Q => {z | z ∈ Q.set ∧ Active U (z 0) (tileOf (Q.axis 1))}
  set B : ℕ := ⌈|I.left| + I.length⌉₊ + 2 with hB
  let sq : Tile × ℤ → Cube 2 := fun q => (SquareTile.mk ⟨q.1.I.k, q.2, r0⟩ q.1).square
  let R : Cube 2 := ⟨p₁.I.k, ![I.index, p₁.I.index], ![r0, rv]⟩
  have hR0 : R.axis 0 = I := by
    show (⟨p₁.I.k, I.index, I.grid⟩ : Cell) = I
    rw [← hIk]
  have hR1 : R.axis 1 = p₁.I := rfl
  have hRset : ∀ z : Plane, z ∈ R.set ↔ z 0 ∈ I.set ∧ z 1 ∈ p₁.I.set := by
    intro z
    show (∀ i, z i ∈ (R.axis i).set) ↔ _
    rw [Fin.forall_fin_two, hR0, hR1]
  have hRmem : ∀ x y, point x y ∈ R.set ↔ x ∈ I.set ∧ y ∈ p₁.I.set := by
    intro x y; rw [hRset, w08_point0, w08_point1]
  let P' : Finset (Cube 2) := ((P ×ˢ Finset.Icc (-(B:ℤ)) B).image sq).filter
    (fun Q => Q.set ⊆ R.set ∧ ∃ z ∈ Q.set, z ∉ U)
  have hP'mem : ∀ Q ∈ P', ∃ p ∈ P, ∃ n : ℤ, Q = sq (p, n) ∧ Q.set ⊆ R.set ∧
      ∃ z ∈ Q.set, z ∉ U := by
    intro Q hQ
    obtain ⟨hQi, hQR, hQU⟩ := Finset.mem_filter.mp hQ
    obtain ⟨⟨p, n⟩, hpn, rfl⟩ := Finset.mem_image.mp hQi
    exact ⟨p, (Finset.mem_product.mp hpn).1, n, rfl, hQR, hQU⟩
  set K := packetKernel2 P' E ΦV φV with hK
  -- hypotheses of `k13_v18`
  have h1 : ∀ Q ∈ P', Q.grid = rg ∧ E Q ⊆ Q.set := by
    intro Q hQ
    obtain ⟨p, hp, n, rfl, _⟩ := hP'mem Q hQ
    refine ⟨?_, fun z hz => hz.1⟩
    show ![r0, p.I.grid] = ![r0, rv]
    rw [hgrid p hp]
  have h2 : ∀ Q ∈ P', Adapted1 A' (Q.axis 1) 0 (φV (Q.axis 1)) ∧
      tsupport (fourier1 (φV (Q.axis 1))) ⊆ reflSupport σ c Q.side := by
    intro Q hQ
    obtain ⟨p, hp, n, rfl, _⟩ := hP'mem Q hQ
    show Adapted1 A' p.I 0 (φV p.I) ∧
      tsupport (fourier1 (φV p.I)) ⊆ reflSupport σ c p.I.length
    rw [hφVp p hp]
    obtain ⟨hfa, hfb⟩ := k15ro_freq hPF hAnc hp
    have hφp := hPF.2.2 p (Finset.mem_insert_of_mem hp)
    refine ⟨o02_adapted_mod A (c + 2) p.I (lowerCenterS σ c p) ω (φ p) (ψ p) hφp.1
      (fun y => o02Mod_apply _ _ y) hfa hA.le, ?_⟩
    have hF : fourier1 (ψ p : ℝ → ℂ) = fourier1 (φ p : ℝ → ℂ) ∘ (Homeomorph.addRight ω) := by
      funext ξ
      rw [o02_fourier_mod (-ω) (φ p) (ψ p) (fun y => o02Mod_apply _ _ y) ξ]
      simp [sub_neg_eq_add]
    rw [hF, tsupport_comp_eq_preimage]
    intro ξ hξ
    exact hfb ξ (hφp.2 hξ)
  have huL2 : MemLp u 2 volume := Lp.memLp uL
  have hu2m : MemLp u2 2 volume := by
    refine huL2.of_le ((continuous_character.comp (by fun_prop)).aestronglyMeasurable.mul
      huL2.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    simp only [u2, norm_mul, norm_character, one_mul, le_refl]
  have hdom : ∀ᵐ y ∂volume, ‖u2 y‖ ≤ horizontalCarleson f y := by
    filter_upwards [o02_u_ae f τ] with y hy
    simp only [u2, norm_mul, norm_character, one_mul]
    rw [show u y = _ from hy]
    exact o02_hc_ge f τ y
  have hfin : volume {x | ENNReal.ofReal lam < cubeMaximal (horizontalCarleson f) x} < ∞ :=
    (measure_mono hsub).trans_lt hUfin
  have hbad : ∀ Q ∈ P', ∀ B' ∈ maximalBadCubes rg
      {x | ENNReal.ofReal lam < cubeMaximal (horizontalCarleson f) x}, ¬ Q.set ⊆ B'.dilate 5 := by
    intro Q hQ B' hB' hsub'
    obtain ⟨_, _, _, _, _, z, hzQ, hzU⟩ := hP'mem Q hQ
    exact hzU (hbadU rg B' hB' (hsub' hzQ))
  have hmain := hV18 K P' E φV u2 (horizontalCarleson f) rg lam rfl h1 h2 hu2m hVloc hdom hlam
    hfin hbad R m hm
  have hkerval : ∀ p ∈ P, ∀ n : ℤ, ∀ z' : Plane,
      ‖∫ y', K.kernel (sq (p, n)) z' y' * u2 y'‖ =
        p.I.length ^ (-(1/2 : ℝ)) * ‖remainderCoeff Φ φ f τ p (z' 0)‖ := by
    intro p hp n z'
    have hnorm := packet_kernel_norm P' E ΦV φV p r0 n (φ p) ω τ u huL2 (hφVp p hp) z'
    have hrc : remainderCoeff Φ φ f τ p (z' 0) = coeff (fun y ↦ horizontalConvolution
        (modulation τ (dilation p.I.length ΦV)) u (point (z' 0) y)) (φ p) :=
      o02_rc_eq Φ hΦ ΦV hΦV f (φ p) p.I.length τ (pow2_pos _) (z' 0)
    rw [← hrc] at hnorm
    exact hnorm
  have hbound : ∀ p ∈ P, ∃ Bp, ∀ x, ‖remainderCoeff Φ φ f τ p x‖ ≤ Bp :=
    fun p _ ↦ o02_rc_bound Φ hΦ f (φ p) p.I.length τ
  exact local_packet_moment_majorant P U I p₁ hIk (fun p hp ↦ (hAnc.2 p hp).1) h13
    (fun p hp p' hp' h ↦ k15ro_tile_inj hPF hAnc hp hp' h) tileOf htileOf K u2 (fun p x ↦ remainderCoeff Φ φ f τ p x)
    (fun _ ↦ rfl) hkerval hbound C₁ lam hC₁ m hm hmain

/-- Cube averages are rectangle averages (`z04_cube_le_strong`, Diagonal, re-proved here). -/
lemma k15rc_cube_le_strong (v : Plane → ℝ) (y : Plane) : cubeMaximal v y ≤ strongMaximal v y := by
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
      simp only [Fin.forall_fin_two, abs_le, mem_Icc, v07_point0, v07_point1]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hset]; congr 2; simp; ring

/-- The horizontal Carleson function commutes with the anisotropic dilation. -/
lemma k15rc_hc_eq (e₀ e₁ ell : ℤ) (g : SchwartzMap Plane ℂ) (u : Plane) :
    horizontalCarleson
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) g) u =
      horizontalCarleson g (anisoDilation e₀ e₁ (-ell) u) := by
  set FS := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) g with hFS
  set a := pow2 (e₀ * -ell) with ha
  have hapos : 0 < a := pow2_pos _
  set c := pow2 (e₁ * -ell) * u 1 with hc
  have hslice : (fun t => FS (point t (u 1))) = fun t => (fun w => g (point w c)) (a * t) := by
    funext t
    simp [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, k15uCLE_apply, anisoDilation,
      ha, hc]
  have h1 := k15v_carleson1_slice FS (u 0) (u 1)
  rw [hslice, k15v_carleson1_dil (fun w => g (point w c)) a hapos (u 0),
    k15v_carleson1_slice g, w05_point_eta] at h1
  have hD : anisoDilation e₀ e₁ (-ell) u = point (a * u 0) c := rfl
  rw [hD]
  exact ((ENNReal.ofReal_eq_ofReal_iff (v07_hc_nonneg _ _) (v07_hc_nonneg _ _)).mp h1).symm

/-- (d) The remainder environment of the rescaled input `f_i ∘ D_{-ℓ}` and the rescaled
exceptional set `D_ℓ U` (box and slice parts of the exceptional set, transported by `D_ℓ`
via `k15v_strong_comp`). -/
theorem k15rc_env (e₀ e₁ : ℤ) (n : ℕ)
    (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hfin : volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞) :
    RemainderEnvironment (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i))
      (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) lam := by
  set FS := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFSdef
  set E := exceptionalSet (exceptionalEnvelope f) lam with hE
  set U := k15cResU e₀ e₁ ell E with hU
  set D := anisoDilation e₀ e₁ (-ell) with hD
  set H := exceptionalEnvelope f with hH
  have hDc : Continuous D := k15v_aniso_cont _ _ _
  have hUo : IsOpen U := k15e2_U_open e₀ e₁ ell f lam
  obtain ⟨⟨K, hK⟩, hlsc⟩ := v07_hc_reg FS
  have hfun : horizontalCarleson FS = fun u => horizontalCarleson (f i) (D u) :=
    funext (k15rc_hc_eq e₀ e₁ ell (f i))
  obtain ⟨Ki, hKi⟩ := v07_hc_bound (f i)
  have hHl := v07_env_lsc f
  have hH0 := v07_env_nonneg f
  set HD : Plane → ℝ := fun z => H (D z) with hHD
  have hHDl : LowerSemicontinuous HD := hHl.comp hDc
  have hHD0 : ∀ z, 0 ≤ HD z := fun z => hH0 _
  have hkey : ∀ u, ENNReal.ofReal lam < strongMaximal (horizontalCarleson FS) u →
      lam < HD u := by
    intro u hu
    have h2 : ENNReal.ofReal lam < strongMaximal (horizontalCarleson (f i)) (D u) := by
      rw [hfun] at hu; exact lt_of_lt_of_le hu (k15v_strong_comp e₀ e₁ (-ell) _ u)
    have hfin' : strongMaximal (horizontalCarleson (f i)) (D u) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v07_strong_le_const _ Ki hKi _)
    have h3 : lam < realStrong (horizontalCarleson (f i)) (D u) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hlam.le hfin').mp h2
    exact lt_of_lt_of_le h3 (v07_rs_le_env f i _)
  have hHDU : ∀ w, ENNReal.ofReal (lam/25) < strongMaximal HD w → w ∈ U := fun w hw =>
    lt_of_lt_of_le hw (k15v_strong_comp e₀ e₁ (-ell) H w)
  have hloc : ∀ g : Plane → ℝ, Measurable g → (∀ z, |g z| ≤ K) → LocallyIntegrable g volume :=
    fun g hg hb => (locallyIntegrable_const K).mono hg.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hb z).trans (le_abs_self K))
  have hKabs : ∀ z, |horizontalCarleson FS z| ≤ K := fun z => by
    rw [abs_of_nonneg (v07_hc_nonneg _ _)]; exact hK z
  refine ⟨hlam, hUo.measurableSet, ?_, fun x => hUo.preimage (v07_point_cont_left x),
    hloc _ hlsc.measurable hKabs, ?_, ?_, ?_⟩
  · rw [hU, k15cResU, k15c_vol_resc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · intro u hu
    refine hHDU u (lt_of_lt_of_le ?_ (v07_le_strong HD hHDl u))
    have := hkey u (lt_of_lt_of_le hu (k15rc_cube_le_strong _ u))
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam this)).mpr (by linarith)
  · intro r B hB w hw
    obtain ⟨_, hBsub, _⟩ := hB
    have hbig : ∀ y ∈ B.set, lam < HD y := fun y hy =>
      hkey y (lt_of_lt_of_le (hBsub hy) (k15rc_cube_le_strong _ y))
    set L := B.side with hL
    have hLpos : 0 < L := pow2_pos _
    set c0 := (B.axis 0).center
    set c1 := (B.axis 1).center
    set a' : Plane := point (c0 - 5 * L / 2) (c1 - 5 * L / 2) with ha'
    set b' : Plane := point (c0 + 5 * L / 2) (c1 + 5 * L / 2) with hb'
    have hab' : ∀ j, a' j < b' j := by
      rw [Fin.forall_fin_two]; simp only [ha', hb', v07_point0, v07_point1]
      constructor <;> linarith
    have hax : ∀ j : Fin 2, (B.axis j).length = L := fun j => rfl
    have hcen : ∀ j : Fin 2, (B.axis j).center = (B.axis j).left + L / 2 := fun j => rfl
    have hwbox : w ∈ box a' b' := by
      have hw0 : w 0 ∈ (B.axis 0).dilate 5 := hw 0
      have hw1 : w 1 ∈ (B.axis 1).dilate 5 := hw 1
      simp only [Cell.dilate, mem_Ico, hax] at hw0 hw1
      show ∀ j, w j ∈ Icc (a' j) (b' j)
      rw [Fin.forall_fin_two]; simp only [ha', hb', v07_point0, v07_point1, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hw0.1, hw0.2, hw1.1, hw1.2]
    have hsub : B.set ⊆ box a' b' := by
      intro y hy
      have hy0 : y 0 ∈ Ico (B.axis 0).left ((B.axis 0).left + L) := hy 0
      have hy1 : y 1 ∈ Ico (B.axis 1).left ((B.axis 1).left + L) := hy 1
      rw [mem_Ico] at hy0 hy1
      show ∀ j, y j ∈ Icc (a' j) (b' j)
      rw [Fin.forall_fin_two]; simp only [ha', hb', v07_point0, v07_point1, mem_Icc, c0, c1, hcen]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hy0.1, hy0.2, hy1.1, hy1.2]
    have hvolB : volume B.set = ENNReal.ofReal (L ^ 2) := ecp_v02_volume B
    have hmB : MeasurableSet B.set := Cube.measurableSet B
    have hden : (b' 0 - a' 0) * (b' 1 - a' 1) = 25 * L ^ 2 := by
      simp only [ha', hb', v07_point0, v07_point1]; ring
    have hmeasHD : Measurable fun y => ENNReal.ofReal (HD y) :=
      ENNReal.measurable_ofReal.comp hHDl.measurable
    have hkey2 : ENNReal.ofReal (lam * L ^ 2) < ∫⁻ y in box a' b', ENNReal.ofReal |HD y| := by
      calc ENNReal.ofReal (lam * L ^ 2) = ∫⁻ _ in B.set, ENNReal.ofReal lam := by
            rw [setLIntegral_const, hvolB, ENNReal.ofReal_mul hlam.le, mul_comm]
        _ < ∫⁻ y in B.set, ENNReal.ofReal (HD y) := by
            refine setLIntegral_strict_mono hmB (by rw [hvolB]; simp [hLpos.ne']) hmeasHD
              (by rw [setLIntegral_const, hvolB]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ae_of_all _ fun y hy => ?_)
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam (hbig y hy))).mpr (hbig y hy)
        _ = ∫⁻ y in B.set, ENNReal.ofReal |HD y| := by
            refine lintegral_congr fun y => ?_; rw [abs_of_nonneg (hHD0 y)]
        _ ≤ ∫⁻ y in box a' b', ENNReal.ofReal |HD y| := lintegral_mono_set hsub
    refine hHDU w (lt_of_lt_of_le ?_ (v07_avg_le HD a' b' hab' w hwbox))
    rw [hden]
    have hd0 : ENNReal.ofReal (25 * L ^ 2) ≠ 0 := by simp; positivity
    have := ENNReal.div_lt_div_right hd0 ENNReal.ofReal_ne_top hkey2
    rw [← ENNReal.ofReal_div_of_pos (by positivity)] at this
    have heq : lam * L ^ 2 / (25 * L ^ 2) = lam / 25 := by field_simp
    rwa [heq] at this
  · refine ae_of_all _ fun x => ⟨(locallyIntegrable_const K).mono
      (hlsc.measurable.comp (v07_point_meas_left x)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hKabs _).trans (le_abs_self K)),
      fun r I hI y hy => ?_⟩
    obtain ⟨_, hsubI, _⟩ := hI
    have hbig : ∀ t ∈ I.set, lam < HD (point x t) := by
      intro t ht
      have h1 : ENNReal.ofReal lam <
          maximal1 (fun y ↦ (horizontalCarleson FS (point x y) : ℂ)) t := hsubI ht
      exact hkey _ (lt_of_lt_of_le h1 (v07_slice_le_strong _ hlsc (v07_hc_nonneg _) x t))
    have hL : 0 < I.length := by unfold Cell.length pow2; positivity
    have hy' : y ∈ Ico (I.center - 5 * I.length / 2) (I.center + 5 * I.length / 2) := hy
    show point x y ∈ U
    refine hHDU _ (lt_of_lt_of_le ?_ (v07_slice_le_strong HD hHDl hHD0 x y))
    set α := I.center - 5 * I.length / 2 with hα
    set β := I.center + 5 * I.length / 2 with hβ
    have hαβ : α < β := by rw [hα, hβ]; linarith
    have hyαβ : y ∈ Icc α β := ⟨hy'.1, hy'.2.le⟩
    refine lt_of_lt_of_le ?_ (le_iSup_of_le α (le_iSup_of_le β (le_iSup_of_le hαβ
      (le_iSup_of_le hyαβ le_rfl))))
    have hnorm : ∀ t, ENNReal.ofReal ‖(HD (point x t) : ℂ)‖ = ENNReal.ofReal (HD (point x t)) := by
      intro t; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hHD0 _)]
    simp only [hnorm]
    have hIset : I.set ⊆ Icc α β := by
      intro t ht
      have ht' : t ∈ Ico I.left (I.left + I.length) := ht
      have hc : I.center = I.left + I.length / 2 := rfl
      rw [hα, hβ, hc]; constructor <;> linarith [ht'.1, ht'.2]
    have hvolI : volume I.set = ENNReal.ofReal I.length := by
      show volume (Ico I.left (I.left + I.length)) = _
      rw [Real.volume_Ico]; ring_nf
    have hmeasH : Measurable fun t => ENNReal.ofReal (HD (point x t)) :=
      ENNReal.measurable_ofReal.comp (hHDl.measurable.comp (v07_point_meas_left x))
    have hkey3 : ENNReal.ofReal (lam * I.length) <
        ∫⁻ t in Icc α β, ENNReal.ofReal (HD (point x t)) := by
      calc ENNReal.ofReal (lam * I.length) = ∫⁻ _ in I.set, ENNReal.ofReal lam := by
            rw [setLIntegral_const, hvolI, ENNReal.ofReal_mul hlam.le]
        _ < ∫⁻ t in I.set, ENNReal.ofReal (HD (point x t)) := by
            refine setLIntegral_strict_mono (show MeasurableSet I.set from measurableSet_Ico)
              (by rw [hvolI]; simp [hL]) hmeasH
              (by rw [setLIntegral_const, hvolI]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ae_of_all _ fun t ht => ?_)
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam (hbig t ht))).mpr (hbig t ht)
        _ ≤ _ := lintegral_mono_set hIset
    have hlen : β - α = 5 * I.length := by rw [hα, hβ]; ring
    rw [hlen]
    have hd0 : ENNReal.ofReal (5 * I.length) ≠ 0 := by simp; positivity
    have h1 := ENNReal.div_lt_div_right hd0 ENNReal.ofReal_ne_top hkey3
    rw [← ENNReal.ofReal_div_of_pos (by positivity)] at h1
    have heq : lam * I.length / (5 * I.length) = lam / 5 := by field_simp
    rw [heq] at h1
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) h1
    linarith

/-- The remainder polynomial count for one band in band coordinates
(`F = f_i ∘ D_{-ℓ}`, activity against `D_ℓ U`): tile-disjoint selected active
two-trees of remainder energy `> (e/2)²|I_q|` (at horizontal frequency `γ(ξ_q)`) have integrated
top count `≤ C e^{-2}‖F‖²` and `≤ Cr e^{-2}‖F‖²(λ/e)^{2(r-1)}`.
The proof follows the parabolic remainder count (fixed-frequency envelope, frequency freezing,
local moments, `largest_interval_moment_expansion`), with
(a) frequency freezing along the curve (`k15rc_freeze`), with the freezing window
    `|I||γ ξ - γ c| ≤ 15` of `k14g_tau_close`;
(b) the local remainder moment along the curve (`k15rc_o02`, from `k13_v18`);
(c) the general-curve envelope at every `ξ ∈ 3ω_p` (`k15e2_env4x`; the top frequency
    of a nonempty two-tree lies in `3ω_p`, so no `[1,4]` condition is needed);
(d) `RemainderEnvironment` of the rescaled input `F`, `D_ℓ U` (`k15rc_env`;
    `exceptionalSet` contains the strong-maximal level sets of
    `horizontalCarleson (f_i)` and `|f_i|`). -/
theorem k15e2_rem_count (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (hA : 0 < A) (hγ : OrientedCurve σ γ) (hc : 512 ≤ c) (hc' : c < 2048)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1)
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ C Cr : ℝ, 0 < C ∧ 0 < Cr ∧
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (e : ℝ) (T : ℝ → List (Top × Finset Tile)),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A σ c a P φ → 0 < e →
    Measurable (fun x ↦ coverCost (T x)) →
    (∀ x, (T x).Pairwise (fun a b ↦ Disjoint a.2 b.2)) →
    (∀ᵐ x ∂volume, ∀ t ∈ T x, t.2 ⊆ P.filter (fun p ↦ Active
        (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p) ∧
      IsTwoTree t.2 t.1 ∧
      (e / 2) ^ 2 * t.1.I.length < ∑ p ∈ t.2,
        ‖remainderCoeff Φ φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) (γ t.1.freq) p x‖ ^ 2) →
    (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal
        (C * e ^ (-2:ℤ) * l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u))) ∧
      (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal
        (Cr * e ^ (-2:ℤ) * l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) *
          (lam / e) ^ (2 * (r - 1))) := by
  obtain ⟨C8, hC8, h8⟩ := k15rc_envB A Φ hΦ
  obtain ⟨C7, hC7, h7⟩ := k15rc_freeze A σ c a Φ hΦ h1
  obtain ⟨C2, hC2, h2⟩ := k15rc_o02 A σ c a γ Φ hA hc hc' hΦ
  refine ⟨4 * C8, 4^r * 3^r * r * 12^(r-1) * 63 * ((C7*r)^(2*(r-1)) + (C2*r)^(2*(r-1))) * C8,
    by positivity, by positivity, ?_⟩
  intro n f i ell lam P φ e T hlam hfinU hPF hep _hTm hdisj hT
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFSdef
  have hFS : (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) = (FS : Plane → ℂ) := by
    funext u
    simp [hFSdef, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, k15uCLE_apply]
  set U := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU
  have hEnv : RemainderEnvironment FS U lam := k15rc_env e₀ e₁ n f i ell lam hlam hfinU
  rw [hFS] at hT ⊢
  set N := ∫⁻ x, ENNReal.ofReal (coverCost (T x)) with hN
  obtain ⟨B, hB0, hBx, hsumB⟩ := h8 σ c a γ P φ FS hγ hPF
  have he2 : 0 < 4/e^2 := by positivity
  have hTP : ∀ x, (∀ t ∈ T x, t.2 ⊆ P.filter (fun p ↦ Active U x p) ∧ IsTwoTree t.2 t.1 ∧
      (e / 2) ^ 2 * t.1.I.length < ∑ p ∈ t.2, ‖remainderCoeff Φ φ FS (γ t.1.freq) p x‖ ^ 2) →
      ∀ t ∈ T x, t.2 ⊆ P := fun x hx t ht => (hx t ht).1.trans (Finset.filter_subset _ _)
  constructor
  · -- low-energy count
    have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (coverCost (T x)) ≤
        ∑ p ∈ P, ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p) := by
      filter_upwards [hT] with x hx
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg he2.le (hB0 _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold coverCost
      refine r10_list_sum (T x) P _ (fun p => mul_nonneg he2.le (hB0 _ _)) (hdisj x)
        (hTP x hx) _ (fun t ht => ?_)
      obtain ⟨hsub, ⟨_, htwo⟩, hE⟩ := hx t ht
      have hlt : t.1.I.length <
          4/e^2 * ∑ p ∈ t.2, ‖remainderCoeff Φ φ FS (γ t.1.freq) p x‖^2 := by
        have : (4/e^2) * ((e/2)^2 * t.1.I.length) = t.1.I.length := by field_simp; ring
        rw [← this]; exact mul_lt_mul_of_pos_left hE he2
      refine hlt.le.trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (hBx x p (Finset.mem_filter.mp (hsub hp)).1 _ (htwo p hp))
          he2.le
    have hmeas : ∀ p ∈ P, Measurable (fun x => ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p)) :=
      fun p _ => r10_meas_idx p.I.k (fun n _ => ENNReal.ofReal (4/e^2 * B ⟨p.I.k, n, 0⟩ p))
        (fun n => measurable_const)
    calc N ≤ ∫⁻ x, ∑ p ∈ P, ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p) :=
          lintegral_mono_ae hpt
      _ = ∑ p ∈ P, ∫⁻ x, ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p) :=
          lintegral_finsetSum _ hmeas
      _ = ∑ p ∈ P, ENNReal.ofReal (4/e^2) * ∑' n : ℤ,
            ENNReal.ofReal ((⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          refine Eq.trans (r10_cells p.I.k (fun n _ => ENNReal.ofReal (4/e^2 * B ⟨p.I.k, n, 0⟩ p)))
            ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [setLIntegral_const, r07_cell_vol, ← ENNReal.ofReal_mul (mul_nonneg he2.le (hB0 _ _)),
            ← ENNReal.ofReal_mul he2.le]
          congr 1; ring
      _ = ENNReal.ofReal (4/e^2) * ∑ p ∈ P, ∑' n : ℤ,
            ENNReal.ofReal ((⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (4/e^2) * ENNReal.ofReal (C8 * l2Sq (FS : Plane → ℂ)) := by gcongr
      _ = ENNReal.ofReal (4 * C8 * e^(-2:ℤ) * l2Sq (FS : Plane → ℂ)) := by
          rw [← ENNReal.ofReal_mul he2.le]; congr 1; rw [zpow_neg, zpow_ofNat]; field_simp
  · -- polynomial high-energy count
    set m := r with hmr
    set K7 := (C7*m*lam)^(2*(m-1)) with hK7
    set K2 := (C2*m*lam)^(2*(m-1)) with hK2
    set Kc := (4/e^2)^m * 3^m * m * 12^(m-1) with hKc
    have hKc0 : 0 ≤ Kc := by positivity
    have hK70 : 0 ≤ K7 := by positivity
    have hK20 : 0 ≤ K2 := by positivity
    have hacl : ∀ p₁ ∈ P, ∀ s, GenPacketFamily A σ c a (insert p₁ (r10_acl P p₁ s)) φ :=
      fun p₁ hp₁ s => k13e07_family_mono A σ c a P _ φ hPF
        (Finset.insert_subset hp₁ (Finset.filter_subset _ _))
    have h7ae : ∀ᵐ x ∂volume, ∀ p₁ ∈ P, ∀ s ∈ Finset.Icc (-1:ℤ) 1,
        ∀ j ∈ Finset.Icc (-10:ℤ) 10, ∀ τ : ℝ,
        |τ - k15rc_nu γ p₁ j| ≤ 3 / (4 * p₁.I.length) →
        (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ s, if Active U x p then
          ‖remainderCoeff Φ φ FS τ p x - remainderCoeff Φ φ FS (k15rc_nu γ p₁ j) p x‖^2 /
            p.I.length * ind p.I.set y else 0)^(m-1)) ≤ K7 * p₁.I.length := by
      rw [eventually_all_finset]
      intro p₁ hp₁
      rw [eventually_all_finset]
      intro s hs
      filter_upwards [h7 (r10_acl P p₁ s) φ FS U lam p₁ s m (hacl p₁ hp₁ s) hEnv
        (r10_acl_anc P p₁ s hs) hr] with x hx j _ τ hτ
      exact hx τ _ hτ
    have hwin : ∀ (p₁ : Tile) (j : ℤ), j ∈ Finset.Icc (-10:ℤ) 10 →
        p₁.I.length * |k15rc_nu γ p₁ j - γ p₁.omega.center| ≤ 15 := by
      intro p₁ j hj
      have hl : 0 < p₁.I.length := pow2_pos _
      have e : k15rc_nu γ p₁ j - γ p₁.omega.center = 3 / 2 * j / p₁.I.length := by
        simp only [k15rc_nu]; ring
      rw [e, abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0:ℝ) < 3/2),
        mul_div_cancel₀ _ hl.ne']
      have hj' := Finset.mem_Icc.mp hj
      have : |(j:ℝ)| ≤ 10 := by
        rw [abs_le]; constructor <;> [exact_mod_cast hj'.1; exact_mod_cast hj'.2]
      linarith
    have hGex : ∀ (p₁ : Tile) (s n j : ℤ), ∃ G : ℝ → ℝ, p₁ ∈ P → s ∈ Finset.Icc (-1:ℤ) 1 →
        j ∈ Finset.Icc (-10:ℤ) 10 →
        Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∃ M, ∀ x, G x ≤ M) ∧
        (∀ x ∈ (⟨p₁.I.k, n, 0⟩ : Cell).set,
          k15rc_G (fun τ p => remainderCoeff Φ φ FS τ p x) U P x (k15rc_nu γ p₁ j) p₁ s m
            ≤ G x) ∧
        (∫ x in (⟨p₁.I.k, n, 0⟩ : Cell).set, G x) ≤
          K2 * (⟨p₁.I.k, n, 0⟩ : Cell).length * p₁.I.length := by
      intro p₁ s n j
      by_cases h : p₁ ∈ P ∧ s ∈ Finset.Icc (-1:ℤ) 1 ∧ j ∈ Finset.Icc (-10:ℤ) 10
      · obtain ⟨G, a1, a2, a3, a4, a5⟩ := h2 (r10_acl P p₁ s) φ FS U lam (k15rc_nu γ p₁ j) p₁ s
          ⟨p₁.I.k, n, 0⟩ m (hacl p₁ h.1 s) hEnv (r10_acl_anc P p₁ s h.2.1) rfl hr
          (hwin p₁ j h.2.2)
        exact ⟨G, fun _ _ _ => ⟨a1, a2, a3, fun x hx => a4 x hx, a5⟩⟩
      · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    choose G hG using hGex
    set hf : Tile → ℤ → ℝ → ℝ := fun p₁ n x => Kc * (B ⟨p₁.I.k, n, 0⟩ p₁ * (3 * K7 +
      (1/p₁.I.length) * ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1, G p₁ s n j x))
      with hhf
    have hinv : ∀ p₁ : Tile, 0 ≤ 1/p₁.I.length := fun p₁ => div_nonneg zero_le_one (pow2_pos _).le
    have hf0 : ∀ p₁ ∈ P, ∀ n x, 0 ≤ hf p₁ n x := by
      intro p₁ hp₁ n x
      simp only [hhf]
      exact mul_nonneg hKc0 (mul_nonneg (hB0 _ _) (add_nonneg (by positivity)
        (mul_nonneg (hinv p₁) (Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun s hs =>
          (hG p₁ s n j hp₁ hs hj).2.1 x))))
    obtain ⟨rr, ss, hrs⟩ := hPF.1.2.2.2.2.2.1
    have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (coverCost (T x)) ≤
        ∑ p₁ ∈ P, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) := by
      filter_upwards [hT, h7ae] with x hx h7x
      have hcov : coverCost (T x) ≤ ∑ p₁ ∈ P, Kc * (B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 +
          (1/p₁.I.length) * ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1,
            k15rc_G (fun τ p => remainderCoeff Φ φ FS τ p x) U P x (k15rc_nu γ p₁ j) p₁ s m)) := by
        unfold coverCost
        refine r10_list_sum (T x) P _ (fun p₁ => ?_) (hdisj x) (hTP x hx) _
          (fun t ht => ?_)
        · exact mul_nonneg hKc0 (mul_nonneg (hB0 _ _) (add_nonneg (by positivity)
            (mul_nonneg (hinv p₁) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
              k15rc_G_nonneg _ _ _ _ _ _ _ _))))
        · obtain ⟨hsub, htt, hE⟩ := hx t ht
          exact k15rc_tree σ c γ hγ P (fun p hp => hPF.1.2.2.2.2.1 p hp)
            ⟨rr, fun p hp => (hrs p hp).1⟩ (fun τ p => remainderCoeff Φ φ FS τ p x) U x e hep
            B hB0 (fun p hp ξ hξ => hBx x p hp ξ hξ) m hr K7 h7x t
            ⟨hsub.trans (Finset.filter_subset _ _), htt,
              fun p hp => (Finset.mem_filter.mp (hsub hp)).2, hE⟩
      have hle : ∀ p₁ ∈ P, Kc * (B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 + (1/p₁.I.length) *
          ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1,
            k15rc_G (fun τ p => remainderCoeff Φ φ FS τ p x) U P x (k15rc_nu γ p₁ j) p₁ s m)) ≤
          hf p₁ (cellAt 0 p₁.I.k x).index x := by
        intro p₁ hp₁
        have hxJ : x ∈ (⟨p₁.I.k, (cellAt 0 p₁.I.k x).index, 0⟩ : Cell).set := by
          rw [r10_cellAt_mk]; exact f01_mem_cellAt _ _ _
        simp only [hhf]
        rw [r10_cellAt_mk]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => Finset.sum_le_sum
            fun s hs => ?_) (hinv p₁))) (hB0 _ _)) hKc0
        exact (hG p₁ s _ j hp₁ hs hj).2.2.2.1 x hxJ
      calc ENNReal.ofReal (coverCost (T x))
          ≤ ENNReal.ofReal (∑ p₁ ∈ P, hf p₁ (cellAt 0 p₁.I.k x).index x) :=
            ENNReal.ofReal_le_ofReal (hcov.trans (Finset.sum_le_sum hle))
        _ = ∑ p₁ ∈ P, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) :=
            ENNReal.ofReal_sum_of_nonneg fun p₁ hp₁ => hf0 p₁ hp₁ _ _
    have hGm : ∀ p₁ ∈ P, ∀ n, Measurable (fun x => ENNReal.ofReal (hf p₁ n x)) := by
      intro p₁ hp₁ n
      refine ENNReal.measurable_ofReal.comp ?_
      simp only [hhf]
      exact measurable_const.mul (measurable_const.mul (measurable_const.add (measurable_const.mul
        (Finset.measurable_sum _ fun j hj => Finset.measurable_sum _ fun s hs =>
          (hG p₁ s n j hp₁ hs hj).1))))
    have hcell : ∀ p₁ ∈ P, ∀ n : ℤ,
        ∫⁻ x in (⟨p₁.I.k, n, 0⟩ : Cell).set, ENNReal.ofReal (hf p₁ n x) ≤
        ENNReal.ofReal (Kc * (63*K7 + 63*K2)) *
          ENNReal.ofReal ((⟨p₁.I.k, n, 0⟩ : Cell).length * B ⟨p₁.I.k, n, 0⟩ p₁) := by
      intro p₁ hp₁ n
      set J : Cell := ⟨p₁.I.k, n, 0⟩ with hJ
      have hJfin : volume J.set < ∞ := by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (volume.restrict J.set) := isFiniteMeasure_restrict.mpr hJfin.ne
      have hl1 : 0 < p₁.I.length := pow2_pos _
      have hiG : ∀ j ∈ Finset.Icc (-10:ℤ) 10, ∀ s ∈ Finset.Icc (-1:ℤ) 1,
          Integrable (G p₁ s n j) (volume.restrict J.set) := by
        intro j hj s hs
        obtain ⟨hm1, h0, ⟨M, hM⟩, -, -⟩ := hG p₁ s n j hp₁ hs hj
        exact Measure.integrableOn_of_bounded (M := M) hJfin.ne hm1.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hM x)
      have hiS1 : ∀ j ∈ Finset.Icc (-10:ℤ) 10,
          Integrable (fun x => ∑ s ∈ Finset.Icc (-1:ℤ) 1, G p₁ s n j x)
          (volume.restrict J.set) := fun j hj => integrable_finsetSum _ (hiG j hj)
      have hiS : Integrable (fun x => ∑ j ∈ Finset.Icc (-10:ℤ) 10,
          ∑ s ∈ Finset.Icc (-1:ℤ) 1, G p₁ s n j x) (volume.restrict J.set) :=
        integrable_finsetSum _ hiS1
      have hiF : Integrable (hf p₁ n) (volume.restrict J.set) := by
        simp only [hhf]
        exact (((integrable_const _).add (hiS.const_mul _)).const_mul _).const_mul _
      have hvol : (volume.restrict J.set).real univ = J.length := by
        rw [Measure.real, Measure.restrict_apply_univ, r07_cell_vol]
        exact ENNReal.toReal_ofReal (pow2_pos _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hiF (ae_of_all _ fun x => hf0 p₁ hp₁ n x),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hint : ∫ x in J.set, hf p₁ n x = Kc * (B J p₁ * (3 * K7 * J.length + (1/p₁.I.length) *
          ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1,
            ∫ x in J.set, G p₁ s n j x)) := by
        simp only [hhf]
        rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _)
          (hiS.const_mul _), integral_const, integral_const_mul, integral_finsetSum _ hiS1, hvol,
          smul_eq_mul]
        rw [Finset.sum_congr rfl fun j hj => integral_finsetSum _ (hiG j hj)]
        ring
      rw [hint]
      have hsG : ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1,
          ∫ x in J.set, G p₁ s n j x ≤ 63 * (K2 * J.length * p₁.I.length) := by
        calc _ ≤ ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1,
              K2 * J.length * p₁.I.length :=
              Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun s hs =>
                (hG p₁ s n j hp₁ hs hj).2.2.2.2
          _ = _ := by
              rw [Finset.sum_const, Finset.sum_const, r10_card3,
                show (Finset.Icc (-10:ℤ) 10).card = 21 by decide, nsmul_eq_mul, nsmul_eq_mul]
              push_cast; ring
      have h3 : (1/p₁.I.length) * ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1,
          ∫ x in J.set, G p₁ s n j x ≤ 63 * K2 * J.length := by
        calc _ ≤ (1/p₁.I.length) * (63 * (K2 * J.length * p₁.I.length)) :=
              mul_le_mul_of_nonneg_left hsG (hinv p₁)
          _ = _ := by field_simp
      have hJ0 : 0 ≤ J.length := (pow2_pos _).le
      calc Kc * (B J p₁ * (3 * K7 * J.length + (1/p₁.I.length) *
            ∑ j ∈ Finset.Icc (-10:ℤ) 10, ∑ s ∈ Finset.Icc (-1:ℤ) 1, ∫ x in J.set, G p₁ s n j x))
          ≤ Kc * (B J p₁ * (63 * K7 * J.length + 63 * K2 * J.length)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hB0 _ _)) hKc0
            nlinarith
        _ = Kc * (63*K7 + 63*K2) * (J.length * B J p₁) := by ring
    calc N ≤ ∫⁻ x, ∑ p₁ ∈ P, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) :=
          lintegral_mono_ae hpt
      _ = ∑ p₁ ∈ P, ∫⁻ x, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) :=
          lintegral_finsetSum _ fun p₁ hp₁ =>
            r10_meas_idx p₁.I.k (fun n x => ENNReal.ofReal (hf p₁ n x)) (hGm p₁ hp₁)
      _ = ∑ p₁ ∈ P, ∑' n : ℤ, ∫⁻ x in (⟨p₁.I.k, n, 0⟩ : Cell).set, ENNReal.ofReal (hf p₁ n x) :=
          Finset.sum_congr rfl fun p₁ _ => r10_cells p₁.I.k (fun n x => ENNReal.ofReal (hf p₁ n x))
      _ ≤ ∑ p₁ ∈ P, ∑' n : ℤ, ENNReal.ofReal (Kc * (63*K7 + 63*K2)) *
            ENNReal.ofReal ((⟨p₁.I.k, n, 0⟩ : Cell).length * B ⟨p₁.I.k, n, 0⟩ p₁) :=
          Finset.sum_le_sum fun p₁ hp₁ => ENNReal.tsum_le_tsum fun n => hcell p₁ hp₁ n
      _ = ENNReal.ofReal (Kc * (63*K7 + 63*K2)) * ∑ p₁ ∈ P, ∑' n : ℤ,
            ENNReal.ofReal ((⟨p₁.I.k, n, 0⟩ : Cell).length * B ⟨p₁.I.k, n, 0⟩ p₁) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p₁ _ => ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Kc * (63*K7 + 63*K2)) * ENNReal.ofReal (C8 * l2Sq (FS : Plane → ℂ)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (e^2)^m = e^2 * e^(2*(m-1)) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [hK7, hK2, hKc, mul_pow (C7*m), mul_pow (C2*m), div_pow, div_pow, hpow, zpow_neg,
            zpow_ofNat]
          field_simp

/-- The generalized frozen local moment (for an abstract coefficient family `b x τ p`,
frozen at the frequency `τ₁`). -/
def k15mc_G (b : ℝ → ℝ → Tile → ℂ) (U : Set Plane) (P : Finset Tile) (x : ℝ) (p₁ : Tile)
    (τ₁ : ℝ) (σ : ℤ) (m : ℕ) : ℝ :=
  ∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ, if Active U x p then
    ‖b x τ₁ p‖^2/p.I.length*ind p.I.set y else 0)^(m-1)

lemma k15mc_G_nonneg (b : ℝ → ℝ → Tile → ℂ) (U : Set Plane) (P : Finset Tile) (x : ℝ)
    (p₁ : Tile) (τ₁ : ℝ) (σ : ℤ) (m : ℕ) : 0 ≤ k15mc_G b U P x p₁ τ₁ σ m := by
  unfold k15mc_G
  refine integral_nonneg fun y => pow_nonneg (Finset.sum_nonneg fun p _ => ?_) _
  split_ifs
  · exact mul_nonneg (div_nonneg (sq_nonneg _) (pow2_pos _).le) (r10_ind_nonneg _ _)
  · exact le_rfl

/-- The mode coefficient for a single symbol `η` (`modeCoeff` with `η n` replaced by `η`),
as a function of `(x, τ, p)`. -/
def k15mc_coef (η : ℝ → ℂ) (φ : Tile → SchwartzMap ℝ ℂ) (F : Plane → ℂ) (x τ : ℝ)
    (p : Tile) : ℂ :=
  coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (p.I.length * (ζ - τ))) F (point x y)) (φ p)

lemma k15mc_inner (b : ℝ → ℝ → Tile → ℂ)
    (U : Set Plane) (P : Finset Tile) (x τ τ₁ : ℝ) (p₁ : Tile) (D : Finset Tile)
    (hDP : D ⊆ P) (hact : ∀ p ∈ D, Active U x p) (hsub : ∀ p ∈ D, p.I.set ⊆ p₁.I.set)
    (hsig : ∀ p ∈ D, p.omega.index - (cellAt 0 p.omega.k p₁.omega.center).index ∈
      Finset.Icc (-1:ℤ) 1)
    (m : ℕ) (hm : 2 ≤ m) (K7 : ℝ)
    (h7 : ∀ σ ∈ Finset.Icc (-1:ℤ) 1, (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ, if Active U x p then
        ‖b x τ p-b x τ₁ p‖^2/p.I.length*ind p.I.set y
          else 0)^(m-1)) ≤ K7 * p₁.I.length) :
    (∫ y in p₁.I.set, (∑ p ∈ D, ‖b x τ p‖^2/p.I.length*ind p.I.set y)^(m-1))
      ≤ 12^(m-1) * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (K7 * p₁.I.length + k15mc_G b U P x p₁ τ₁ σ m) := by
  obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
  set n := m - 1 with hn
  set sig : Tile → ℤ := fun p => p.omega.index - (cellAt 0 p.omega.k p₁.omega.center).index
    with hsigdef
  set wD : ℤ → Tile → ℝ := fun σ p => if Active U x p then
    ‖b x τ p-b x τ₁ p‖^2/p.I.length else 0 with hwD
  set wE : ℤ → Tile → ℝ := fun σ p => if Active U x p then
    ‖b x τ₁ p‖^2/p.I.length else 0 with hwE
  set Dσ : ℤ → ℝ → ℝ := fun σ y => r07_sum (r10_acl P p₁ σ) (wD σ) y with hDσ
  set Eσ : ℤ → ℝ → ℝ := fun σ y => r07_sum (r10_acl P p₁ σ) (wE σ) y with hEσ
  have hlen : ∀ p : Tile, 0 < p.I.length := fun p => pow2_pos _
  have hwD0 : ∀ σ p, 0 ≤ wD σ p := fun σ p => by
    simp only [hwD]; split_ifs
    · exact div_nonneg (sq_nonneg _) (hlen p).le
    · exact le_rfl
  have hwE0 : ∀ σ p, 0 ≤ wE σ p := fun σ p => by
    simp only [hwE]; split_ifs
    · exact div_nonneg (sq_nonneg _) (hlen p).le
    · exact le_rfl
  have hsum0 : ∀ (T : Finset Tile) (w : Tile → ℝ), (∀ p, 0 ≤ w p) → ∀ y, 0 ≤ r07_sum T w y :=
    fun T w hw y => Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (r10_ind_nonneg _ _)
  have hD0 : ∀ σ y, 0 ≤ Dσ σ y := fun σ y => hsum0 _ _ (hwD0 σ) y
  have hE0 : ∀ σ y, 0 ≤ Eσ σ y := fun σ y => hsum0 _ _ (hwE0 σ) y
  set w0 : Tile → ℝ := fun p => ‖b x τ p‖^2/p.I.length with hw0
  have hw00 : ∀ p, 0 ≤ w0 p := fun p => div_nonneg (sq_nonneg _) (hlen p).le
  have hL : ∀ y, (∑ p ∈ D, ‖b x τ p‖^2/p.I.length*ind p.I.set y) =
      r07_sum D w0 y := fun y => rfl
  have hterm : ∀ σ, ∀ p ∈ D, ∀ y, w0 p * ind p.I.set y ≤
      2 * (wD σ p * ind p.I.set y) + 2 * (wE σ p * ind p.I.set y) := by
    intro σ p hp y
    have ha := hact p hp
    simp only [hw0, hwD, hwE, ha, ite_true]
    have hi := r10_ind_nonneg p.I.set y
    have hn := norm_add_le (b x τ p - b x τ₁ p)
      (b x τ₁ p)
    rw [sub_add_cancel] at hn
    have key : ‖b x τ p‖^2 ≤
        2*‖b x τ p - b x τ₁ p‖^2 +
          2*‖b x τ₁ p‖^2 := by
      nlinarith [norm_nonneg (b x τ p),
        norm_nonneg (b x τ p - b x τ₁ p),
        norm_nonneg (b x τ₁ p),
        sq_nonneg (‖b x τ p - b x τ₁ p‖ -
          ‖b x τ₁ p‖)]
    have key2 : ‖b x τ p‖^2 / p.I.length ≤
        2 * (‖b x τ p - b x τ₁ p‖^2 / p.I.length) +
          2 * (‖b x τ₁ p‖^2 / p.I.length) := by
      have := div_le_div_of_nonneg_right key (hlen p).le
      rw [add_div, mul_div_assoc, mul_div_assoc] at this; exact this
    nlinarith
  have hpt : ∀ y, r07_sum D w0 y ≤ 2 * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y) := by
    intro y
    unfold r07_sum
    rw [← Finset.sum_fiberwise_of_maps_to (g := sig) (t := Finset.Icc (-1:ℤ) 1) hsig,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    calc ∑ p ∈ D with sig p = σ, w0 p * ind p.I.set y
        ≤ ∑ p ∈ D with sig p = σ,
            (2 * (wD σ p * ind p.I.set y) + 2 * (wE σ p * ind p.I.set y)) :=
          Finset.sum_le_sum fun p hp => hterm σ p (Finset.mem_filter.mp hp).1 y
      _ ≤ ∑ p ∈ r10_acl P p₁ σ,
            (2 * (wD σ p * ind p.I.set y) + 2 * (wE σ p * ind p.I.set y)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => ?_)
          · obtain ⟨hpD, hps⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨hDP hpD, hsub p hpD, hps⟩
          · have := r10_ind_nonneg p.I.set y
            have := hwD0 σ p
            have := hwE0 σ p
            positivity
      _ = 2 * (Dσ σ y + Eσ σ y) := by
          simp only [hDσ, hEσ, r07_sum]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hpow : ∀ y, (r07_sum D w0 y)^n ≤
      12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) := by
    intro y
    have hX0 : ∀ σ, 0 ≤ Dσ σ y + Eσ σ y := fun σ => add_nonneg (hD0 σ y) (hE0 σ y)
    have h1 : (r07_sum D w0 y)^n ≤ (2 * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y))^n :=
      pow_le_pow_left₀ (hsum0 D w0 hw00 y) (hpt y) n
    have h2 : (∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y))^n ≤
        3^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y)^n := by
      have := r10_pow_sum (Finset.Icc (-1:ℤ) 1) ⟨0, by decide⟩ (fun σ => Dσ σ y + Eσ σ y)
        (fun σ _ => hX0 σ) n
      rwa [r10_card3, Nat.cast_ofNat] at this
    have h4 : ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y)^n ≤
        2^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun σ _ => r07_pow_add _ _ (hD0 σ y) (hE0 σ y) n
    have hY0 : 0 ≤ ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) :=
      Finset.sum_nonneg fun σ _ => add_nonneg (pow_nonneg (hD0 σ y) n) (pow_nonneg (hE0 σ y) n)
    have h12 : (12:ℝ)^n = 2^n * 3^n * 2^n := by
      rw [show (12:ℝ) = 2 * 3 * 2 by norm_num, mul_pow, mul_pow]
    calc (r07_sum D w0 y)^n
        ≤ 2^n * (∑ σ ∈ Finset.Icc (-1:ℤ) 1, (Dσ σ y + Eσ σ y))^n := by rw [← mul_pow]; exact h1
      _ ≤ 2^n * (3^n * (2^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n))) := by
          gcongr; exact h2.trans (by gcongr)
      _ = _ := by rw [h12]; ring
  have hfin : volume p₁.I.set < ∞ := by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top
  have hiD : ∀ σ, IntegrableOn (fun y => (Dσ σ y)^n) p₁.I.set := fun σ => r07_int_on _ _ n _ hfin
  have hiE : ∀ σ, IntegrableOn (fun y => (Eσ σ y)^n) p₁.I.set := fun σ => r07_int_on _ _ n _ hfin
  have hiR : IntegrableOn
      (fun y => 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n)) p₁.I.set :=
    (integrable_finsetSum _ fun σ _ => (hiD σ).add (hiE σ)).const_mul _
  show ∫ y in p₁.I.set, (r07_sum D w0 y)^n ≤ _
  calc ∫ y in p₁.I.set, (r07_sum D w0 y)^n
      ≤ ∫ y in p₁.I.set, 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ((Dσ σ y)^n + (Eσ σ y)^n) :=
        integral_mono_of_nonneg (ae_of_all _ fun y => pow_nonneg (hsum0 D w0 hw00 y) n) hiR
          (ae_of_all _ hpow)
    _ = 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1,
          ((∫ y in p₁.I.set, (Dσ σ y)^n) + ∫ y in p₁.I.set, (Eσ σ y)^n) := by
        rw [integral_const_mul, integral_finsetSum _ fun σ _ =>
          show Integrable (fun y => (Dσ σ y)^n + (Eσ σ y)^n) (volume.restrict p₁.I.set) from (hiD σ).add (hiE σ)]
        congr 1
        exact Finset.sum_congr rfl fun σ _ => integral_add (hiD σ) (hiE σ)
    _ ≤ 12^n * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (K7 * p₁.I.length + k15mc_G b U P x p₁ τ₁ σ m) := by
        gcongr with σ hσ
        · refine le_of_eq_of_le ?_ (h7 σ hσ)
          congr 1; funext y; rw [r10_ite_sum]
        · refine le_of_eq ?_
          unfold k15mc_G
          congr 1; funext y; rw [r10_ite_sum]

/-- One selected tree: its top length is bounded by the per-tile
majorants of its tiles, for an abstract coefficient family along the curve `γ`. -/
lemma k15mc_tree (sg c : ℝ) (γ : ℝ → ℝ) (hγ : OrientedCurve sg γ) (P : Finset Tile)
    (hV : ∀ p ∈ P, ValidTileS sg c p) (r : Fin 3) (hr : ∀ p ∈ P, p.I.grid = r)
    (b : ℝ → ℝ → Tile → ℂ) (U : Set Plane) (x e : ℝ)
    (he : 0 < e) (B : Cell → Tile → ℝ) (hB0 : ∀ I p, 0 ≤ B I p)
    (hB : ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3, ‖b x (γ ξ) p‖^2 ≤ B (cellAt 0 p.I.k x) p)
    (m : ℕ) (hm : 2 ≤ m) (K7 : ℝ)
    (h7 : ∀ p₁ ∈ P, ∀ σ ∈ Finset.Icc (-1:ℤ) 1, ∀ τ : ℝ,
      p₁.I.length * |τ - γ p₁.omega.center| ≤ 15 →
      (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ, if Active U x p then
        ‖b x τ p-b x (γ p₁.omega.center) p‖^2/p.I.length*ind p.I.set y
          else 0)^(m-1)) ≤ K7 * p₁.I.length)
    (t : Top × Finset Tile)
    (ht : t.2 ⊆ P ∧ IsTwoTree t.2 t.1 ∧ (∀ p ∈ t.2, Active U x p) ∧
      (e/2)^2*t.1.I.length < ∑ p ∈ t.2, ‖b x (γ t.1.freq) p‖^2) :
    t.1.I.length ≤ ∑ p₁ ∈ t.2, (4/e^2)^m * 3^m * m * 12^(m-1) *
      (B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 + (1/p₁.I.length) *
        ∑ σ ∈ Finset.Icc (-1:ℤ) 1, k15mc_G b U P x p₁ (γ p₁.omega.center) σ m)) := by
  obtain ⟨hsubP, ⟨htree, htwo⟩, hact, hE⟩ := ht
  set ξ := t.1.freq with hξ
  set Pt := t.2 with hPt
  set cc : Tile → ℂ := fun p => b x (γ ξ) p with hcc
  set dl : Tile → ℤ := fun p => p.omega.index - ⌊ξ / p.omega.length⌋ with hdl
  have hdl3 : ∀ p ∈ Pt, dl p ∈ Finset.Icc (-1:ℤ) 1 := fun p hp =>
    r10_delta p.omega (hV p (hsubP hp)).2.2.1 ξ (htwo p hp)
  have hen := r10_energy Pt t.1.I (fun p => ‖cc p‖^2) (fun p => sq_nonneg _)
    (fun p hp => (htree p hp).1) dl hdl3 m hm e he hE
  set Ψ : Tile → ℝ := fun p₁ => B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 + (1/p₁.I.length) *
    ∑ σ ∈ Finset.Icc (-1:ℤ) 1, k15mc_G b U P x p₁ (γ p₁.omega.center) σ m) with hΨ
  have hδ : ∀ δ ∈ Finset.Icc (-1:ℤ) 1,
      ∫ y, (r07_sum (Pt.filter (fun p => dl p = δ)) (fun p => ‖cc p‖^2 / p.I.length) y)^m ≤
        m * 12^(m-1) * ∑ p₁ ∈ Pt.filter (fun p => dl p = δ), Ψ p₁ := by
    intro δ _
    set D := Pt.filter (fun p => dl p = δ) with hD
    have h9 := largest_interval_moment_expansion D (fun p => ‖cc p‖) m hm
      ⟨r, fun p hp => hr p (hsubP (Finset.mem_filter.mp hp).1)⟩
    refine h9.trans ?_
    rw [mul_assoc, Finset.mul_sum D Ψ ((12:ℝ)^(m-1))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ hp₁ => ?_) (Nat.cast_nonneg _)
    obtain ⟨hp₁t, hp₁δ⟩ := Finset.mem_filter.mp hp₁
    have hp₁P := hsubP hp₁t
    have hv1 := hV p₁ hp₁P
    have hin := k15mc_inner b U P x (γ ξ) (γ p₁.omega.center) p₁ (D.filter (fun p => p.I.set ⊆ p₁.I.set))
      (fun p hp => hsubP (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hact p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => by
        obtain ⟨hpD, hps⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpt, hpδ⟩ := Finset.mem_filter.mp hpD
        have hvp := hV p (hsubP hpt)
        have hk : p₁.omega.k ≤ p.omega.k := by
          rw [hvp.2.1, hv1.2.1]; have := r07_k_le _ _ (r07_len_le _ _ hps); omega
        exact r10_sigma p.omega p₁.omega hvp.2.2.1 hv1.2.2.1 hk ξ (htwo p hpt)
          (hpδ.trans hp₁δ.symm))
      m hm K7 (fun σ hσ => h7 p₁ hp₁P σ hσ _
        (k14g_tau_close sg c γ p₁ hγ hv1 ξ (htwo p₁ hp₁t)))
    have hb : ‖cc p₁‖^2 ≤ B (cellAt 0 p₁.I.k x) p₁ := hB p₁ hp₁P ξ (htwo p₁ hp₁t)
    have hl1 : 0 < p₁.I.length := pow2_pos _
    have hG0 : ∀ σ, 0 ≤ k15mc_G b U P x p₁ (γ p₁.omega.center) σ m := fun σ => k15mc_G_nonneg _ _ _ _ _ _ _ _
    have hI0 : 0 ≤ ∫ y in p₁.I.set, (∑ p ∈ D.filter (fun p ↦ p.I.set ⊆ p₁.I.set),
        ‖cc p‖^2/p.I.length*ind p.I.set y)^(m-1) :=
      integral_nonneg fun y => pow_nonneg (Finset.sum_nonneg fun p _ =>
        mul_nonneg (div_nonneg (sq_nonneg _) (pow2_pos _).le) (r10_ind_nonneg _ _)) _
    have hsum3 : ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (K7 * p₁.I.length + k15mc_G b U P x p₁ (γ p₁.omega.center) σ m) =
        3 * K7 * p₁.I.length + ∑ σ ∈ Finset.Icc (-1:ℤ) 1, k15mc_G b U P x p₁ (γ p₁.omega.center) σ m := by
      rw [Finset.sum_add_distrib, Finset.sum_const, r10_card3, nsmul_eq_mul]; push_cast; ring
    calc (‖cc p₁‖)^2/p₁.I.length * ∫ y in p₁.I.set, (∑ p ∈ D.filter (fun p ↦ p.I.set ⊆ p₁.I.set),
          (‖cc p‖)^2/p.I.length*ind p.I.set y)^(m-1)
        ≤ B (cellAt 0 p₁.I.k x) p₁ / p₁.I.length * (12^(m-1) *
            ∑ σ ∈ Finset.Icc (-1:ℤ) 1, (K7 * p₁.I.length + k15mc_G b U P x p₁ (γ p₁.omega.center) σ m)) :=
          mul_le_mul (div_le_div_of_nonneg_right hb hl1.le) hin hI0
            (div_nonneg (hB0 _ _) hl1.le)
      _ = 12^(m-1) * Ψ p₁ := by
          rw [hsum3]; simp only [hΨ]; field_simp
  calc t.1.I.length
      ≤ (4/e^2)^m * 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1,
          ∫ y, (r07_sum (Pt.filter (fun p => dl p = δ)) (fun p => ‖cc p‖^2 / p.I.length) y)^m := hen
    _ ≤ (4/e^2)^m * 3^m * ∑ δ ∈ Finset.Icc (-1:ℤ) 1,
          m * 12^(m-1) * ∑ p₁ ∈ Pt.filter (fun p => dl p = δ), Ψ p₁ := by
        gcongr with δ hδ'; exact hδ δ hδ'
    _ = (4/e^2)^m * 3^m * (m * 12^(m-1) * ∑ p₁ ∈ Pt, Ψ p₁) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hdl3 Ψ]
    _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring

/-- The remainder counting argument for an abstract coefficient family `b x τ p` along a
curve `γ`: an envelope `B`, a frequency-freezing bound and frozen local moment majorants
imply both tree counts. -/
theorem k15mc_machine (sg c : ℝ) (γ : ℝ → ℝ) (hγ : OrientedCurve sg γ) (P : Finset Tile)
    (hV : ∀ p ∈ P, ValidTileS sg c p) (rg : Fin 3) (hrg : ∀ p ∈ P, p.I.grid = rg)
    (b : ℝ → ℝ → Tile → ℂ) (U : Set Plane) (L C8 C7 C2 lam e : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (hC7 : 0 < C7) (hC2 : 0 < C2) (hlam : 0 < lam) (he : 0 < e)
    (B : Cell → Tile → ℝ) (hB0 : ∀ I p, 0 ≤ B I p)
    (hBx : ∀ x, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3, ‖b x (γ ξ) p‖^2 ≤ B (cellAt 0 p.I.k x) p)
    (hBsum : ∀ S : Finset (Cell × Tile), (∀ z ∈ S, z.2 ∈ P ∧ z.1.k = z.2.I.k ∧ z.1.grid = 0) →
      (∑ z ∈ S, z.1.length * B z.1 z.2) ≤ C8 * L)
    (h7 : ∀ p₁ ∈ P, ∀ σ ∈ Finset.Icc (-1:ℤ) 1, ∀ᵐ x ∂volume, ∀ τ : ℝ,
      p₁.I.length * |τ - γ p₁.omega.center| ≤ 15 →
      (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ, if Active U x p then
        ‖b x τ p-b x (γ p₁.omega.center) p‖^2/p.I.length*ind p.I.set y
          else 0)^(r-1)) ≤ (C7*r*lam)^(2*(r-1)) * p₁.I.length)
    (h2 : ∀ p₁ ∈ P, ∀ σ ∈ Finset.Icc (-1:ℤ) 1, ∀ n : ℤ, ∃ G : ℝ → ℝ,
      Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∃ M, ∀ x, G x ≤ M) ∧
      (∀ x ∈ (⟨p₁.I.k, n, 0⟩ : Cell).set, k15mc_G b U P x p₁ (γ p₁.omega.center) σ r ≤ G x) ∧
      (∫ x in (⟨p₁.I.k, n, 0⟩ : Cell).set, G x) ≤
        (C2*r*lam)^(2*(r-1)) * (⟨p₁.I.k, n, 0⟩ : Cell).length * p₁.I.length)
    (T : ℝ → List (Top × Finset Tile))
    (hdisj : ∀ x, (T x).Pairwise (fun a b ↦ Disjoint a.2 b.2))
    (hT : ∀ᵐ x ∂volume, ∀ t ∈ T x, t.2 ⊆ P ∧ IsTwoTree t.2 t.1 ∧ (∀ p ∈ t.2, Active U x p) ∧
      (e/2)^2*t.1.I.length < ∑ p ∈ t.2, ‖b x (γ t.1.freq) p‖^2) :
    (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal (4 * C8 * e^(-2:ℤ) * L) ∧
      (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal
        (4^r * 3^r * r * 12^(r-1) * 3 * ((C7*r)^(2*(r-1)) + (C2*r)^(2*(r-1))) * C8 *
          e^(-2:ℤ) * L * (lam/e)^(2*(r-1))) := by
  set N := ∫⁻ x, ENNReal.ofReal (coverCost (T x)) with hN
  have hsumB := r10_sum_bound P B hB0 (C8 * L) hBsum
  have he2 : 0 < 4/e^2 := by positivity
  constructor
  · -- low-energy count
    have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (coverCost (T x)) ≤
        ∑ p ∈ P, ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p) := by
      filter_upwards [hT] with x hx
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg he2.le (hB0 _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold coverCost
      refine r10_list_sum (T x) P _ (fun p => mul_nonneg he2.le (hB0 _ _)) (hdisj x)
        (fun t ht => (hx t ht).1) _ (fun t ht => ?_)
      obtain ⟨hsub, ⟨_, htwo⟩, -, hE⟩ := hx t ht
      have hlt : t.1.I.length <
          4/e^2 * ∑ p ∈ t.2, ‖b x (γ t.1.freq) p‖^2 := by
        have : (4/e^2) * ((e/2)^2 * t.1.I.length) = t.1.I.length := by field_simp; ring
        rw [← this]; exact mul_lt_mul_of_pos_left hE he2
      refine hlt.le.trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (hBx x p (hsub hp) _ (htwo p hp)) he2.le
    have hmeas : ∀ p ∈ P, Measurable (fun x => ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p)) :=
      fun p _ => r10_meas_idx p.I.k (fun n _ => ENNReal.ofReal (4/e^2 * B ⟨p.I.k, n, 0⟩ p))
        (fun n => measurable_const)
    calc N ≤ ∫⁻ x, ∑ p ∈ P, ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p) :=
          lintegral_mono_ae hpt
      _ = ∑ p ∈ P, ∫⁻ x, ENNReal.ofReal (4/e^2 * B (cellAt 0 p.I.k x) p) :=
          lintegral_finsetSum _ hmeas
      _ = ∑ p ∈ P, ENNReal.ofReal (4/e^2) * ∑' n : ℤ,
            ENNReal.ofReal ((⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          refine Eq.trans (r10_cells p.I.k (fun n _ => ENNReal.ofReal (4/e^2 * B ⟨p.I.k, n, 0⟩ p)))
            ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [setLIntegral_const, r07_cell_vol, ← ENNReal.ofReal_mul (mul_nonneg he2.le (hB0 _ _)),
            ← ENNReal.ofReal_mul he2.le]
          congr 1; ring
      _ = ENNReal.ofReal (4/e^2) * ∑ p ∈ P, ∑' n : ℤ,
            ENNReal.ofReal ((⟨p.I.k, n, 0⟩ : Cell).length * B ⟨p.I.k, n, 0⟩ p) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (4/e^2) * ENNReal.ofReal (C8 * L) := by gcongr
      _ = ENNReal.ofReal (4 * C8 * e^(-2:ℤ) * L) := by
          rw [← ENNReal.ofReal_mul he2.le]; congr 1; rw [zpow_neg, zpow_ofNat]; field_simp
  · -- polynomial high-energy count
    set m := r with hmr
    set K7 := (C7*m*lam)^(2*(m-1)) with hK7
    set K2 := (C2*m*lam)^(2*(m-1)) with hK2
    set Kc := (4/e^2)^m * 3^m * m * 12^(m-1) with hKc
    have hKc0 : 0 ≤ Kc := by positivity
    have hK70 : 0 ≤ K7 := by positivity
    have hK20 : 0 ≤ K2 := by positivity
    have h7ae : ∀ᵐ x ∂volume, ∀ p₁ ∈ P, ∀ σ ∈ Finset.Icc (-1:ℤ) 1, ∀ τ : ℝ,
        p₁.I.length * |τ - γ p₁.omega.center| ≤ 15 →
        (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ, if Active U x p then
          ‖b x τ p-b x (γ p₁.omega.center) p‖^2/p.I.length*ind p.I.set y
            else 0)^(m-1)) ≤ K7 * p₁.I.length := by
      rw [eventually_all_finset]
      intro p₁ hp₁
      rw [eventually_all_finset]
      intro σ hσ
      exact h7 p₁ hp₁ σ hσ
    have hGex : ∀ (p₁ : Tile) (σ n : ℤ), ∃ G : ℝ → ℝ, p₁ ∈ P → σ ∈ Finset.Icc (-1:ℤ) 1 →
        Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∃ M, ∀ x, G x ≤ M) ∧
        (∀ x ∈ (⟨p₁.I.k, n, 0⟩ : Cell).set, k15mc_G b U P x p₁ (γ p₁.omega.center) σ m ≤ G x) ∧
        (∫ x in (⟨p₁.I.k, n, 0⟩ : Cell).set, G x) ≤
          K2 * (⟨p₁.I.k, n, 0⟩ : Cell).length * p₁.I.length := by
      intro p₁ σ n
      by_cases h : p₁ ∈ P ∧ σ ∈ Finset.Icc (-1:ℤ) 1
      · obtain ⟨G, a1, a2, a3, a4, a5⟩ := h2 p₁ h.1 σ h.2 n
        exact ⟨G, fun _ _ => ⟨a1, a2, a3, fun x hx => a4 x hx, a5⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose G hG using hGex
    set hf : Tile → ℤ → ℝ → ℝ := fun p₁ n x => Kc * (B ⟨p₁.I.k, n, 0⟩ p₁ * (3 * K7 +
      (1/p₁.I.length) * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, G p₁ σ n x)) with hhf
    have hinv : ∀ p₁ : Tile, 0 ≤ 1/p₁.I.length := fun p₁ => div_nonneg zero_le_one (pow2_pos _).le
    have hf0 : ∀ p₁ ∈ P, ∀ n x, 0 ≤ hf p₁ n x := by
      intro p₁ hp₁ n x
      simp only [hhf]
      exact mul_nonneg hKc0 (mul_nonneg (hB0 _ _) (add_nonneg (by positivity)
        (mul_nonneg (hinv p₁) (Finset.sum_nonneg fun σ hσ => (hG p₁ σ n hp₁ hσ).2.1 x))))
    have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (coverCost (T x)) ≤
        ∑ p₁ ∈ P, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) := by
      filter_upwards [hT, h7ae] with x hx h7x
      have hcov : coverCost (T x) ≤ ∑ p₁ ∈ P, Kc * (B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 +
          (1/p₁.I.length) * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, k15mc_G b U P x p₁ (γ p₁.omega.center) σ m)) := by
        unfold coverCost
        refine r10_list_sum (T x) P _ (fun p₁ => ?_) (hdisj x) (fun t ht => (hx t ht).1) _
          (fun t ht => ?_)
        · exact mul_nonneg hKc0 (mul_nonneg (hB0 _ _) (add_nonneg (by positivity)
            (mul_nonneg (hinv p₁) (Finset.sum_nonneg fun σ _ => k15mc_G_nonneg _ _ _ _ _ _ _ _))))
        · exact k15mc_tree sg c γ hγ P hV rg hrg b U x e he B hB0 (hBx x) m hr K7 h7x t (hx t ht)
      have hle : ∀ p₁ ∈ P, Kc * (B (cellAt 0 p₁.I.k x) p₁ * (3 * K7 + (1/p₁.I.length) *
          ∑ σ ∈ Finset.Icc (-1:ℤ) 1, k15mc_G b U P x p₁ (γ p₁.omega.center) σ m)) ≤
          hf p₁ (cellAt 0 p₁.I.k x).index x := by
        intro p₁ hp₁
        have hxJ : x ∈ (⟨p₁.I.k, (cellAt 0 p₁.I.k x).index, 0⟩ : Cell).set := by
          rw [r10_cellAt_mk]; exact f01_mem_cellAt _ _ _
        simp only [hhf]
        rw [r10_cellAt_mk]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ hσ => ?_) (hinv p₁))) (hB0 _ _)) hKc0
        exact (hG p₁ σ _ hp₁ hσ).2.2.2.1 x hxJ
      calc ENNReal.ofReal (coverCost (T x))
          ≤ ENNReal.ofReal (∑ p₁ ∈ P, hf p₁ (cellAt 0 p₁.I.k x).index x) :=
            ENNReal.ofReal_le_ofReal (hcov.trans (Finset.sum_le_sum hle))
        _ = ∑ p₁ ∈ P, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) :=
            ENNReal.ofReal_sum_of_nonneg fun p₁ hp₁ => hf0 p₁ hp₁ _ _
    have hGm : ∀ p₁ ∈ P, ∀ n, Measurable (fun x => ENNReal.ofReal (hf p₁ n x)) := by
      intro p₁ hp₁ n
      refine ENNReal.measurable_ofReal.comp ?_
      simp only [hhf]
      exact measurable_const.mul (measurable_const.mul (measurable_const.add (measurable_const.mul
        (Finset.measurable_sum _ fun σ hσ => (hG p₁ σ n hp₁ hσ).1))))
    have hcell : ∀ p₁ ∈ P, ∀ n : ℤ,
        ∫⁻ x in (⟨p₁.I.k, n, 0⟩ : Cell).set, ENNReal.ofReal (hf p₁ n x) ≤
        ENNReal.ofReal (Kc * (3*K7 + 3*K2)) *
          ENNReal.ofReal ((⟨p₁.I.k, n, 0⟩ : Cell).length * B ⟨p₁.I.k, n, 0⟩ p₁) := by
      intro p₁ hp₁ n
      set J : Cell := ⟨p₁.I.k, n, 0⟩ with hJ
      have hJfin : volume J.set < ∞ := by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (volume.restrict J.set) := isFiniteMeasure_restrict.mpr hJfin.ne
      have hl1 : 0 < p₁.I.length := pow2_pos _
      have hJl : J.length = p₁.I.length := rfl
      have hiG : ∀ σ ∈ Finset.Icc (-1:ℤ) 1, Integrable (G p₁ σ n) (volume.restrict J.set) := by
        intro σ hσ
        obtain ⟨hm1, h0, ⟨M, hM⟩, -, -⟩ := hG p₁ σ n hp₁ hσ
        exact Measure.integrableOn_of_bounded (M := M) hJfin.ne hm1.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hM x)
      have hiS : Integrable (fun x => ∑ σ ∈ Finset.Icc (-1:ℤ) 1, G p₁ σ n x)
          (volume.restrict J.set) := integrable_finsetSum _ hiG
      have hiF : Integrable (hf p₁ n) (volume.restrict J.set) := by
        simp only [hhf]
        exact (((integrable_const _).add (hiS.const_mul _)).const_mul _).const_mul _
      have hvol : (volume.restrict J.set).real univ = J.length := by
        rw [Measure.real, Measure.restrict_apply_univ, r07_cell_vol]
        exact ENNReal.toReal_ofReal (pow2_pos _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hiF (ae_of_all _ fun x => hf0 p₁ hp₁ n x),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hint : ∫ x in J.set, hf p₁ n x = Kc * (B J p₁ * (3 * K7 * J.length + (1/p₁.I.length) *
          ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ∫ x in J.set, G p₁ σ n x)) := by
        simp only [hhf]
        rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _)
          (hiS.const_mul _), integral_const, integral_const_mul, integral_finsetSum _ hiG, hvol,
          smul_eq_mul]
        ring
      rw [hint]
      have hsG : ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ∫ x in J.set, G p₁ σ n x ≤
          3 * (K2 * J.length * p₁.I.length) := by
        calc _ ≤ ∑ σ ∈ Finset.Icc (-1:ℤ) 1, K2 * J.length * p₁.I.length :=
              Finset.sum_le_sum fun σ hσ => (hG p₁ σ n hp₁ hσ).2.2.2.2
          _ = _ := by rw [Finset.sum_const, r10_card3, nsmul_eq_mul]; push_cast; ring
      have h3 : (1/p₁.I.length) * ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ∫ x in J.set, G p₁ σ n x ≤
          3 * K2 * J.length := by
        calc _ ≤ (1/p₁.I.length) * (3 * (K2 * J.length * p₁.I.length)) :=
              mul_le_mul_of_nonneg_left hsG (hinv p₁)
          _ = _ := by field_simp
      calc Kc * (B J p₁ * (3 * K7 * J.length + (1/p₁.I.length) *
            ∑ σ ∈ Finset.Icc (-1:ℤ) 1, ∫ x in J.set, G p₁ σ n x))
          ≤ Kc * (B J p₁ * (3 * K7 * J.length + 3 * K2 * J.length)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hB0 _ _)) hKc0
            linarith
        _ = Kc * (3*K7 + 3*K2) * (J.length * B J p₁) := by ring
    calc N ≤ ∫⁻ x, ∑ p₁ ∈ P, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) :=
          lintegral_mono_ae hpt
      _ = ∑ p₁ ∈ P, ∫⁻ x, ENNReal.ofReal (hf p₁ (cellAt 0 p₁.I.k x).index x) :=
          lintegral_finsetSum _ fun p₁ hp₁ =>
            r10_meas_idx p₁.I.k (fun n x => ENNReal.ofReal (hf p₁ n x)) (hGm p₁ hp₁)
      _ = ∑ p₁ ∈ P, ∑' n : ℤ, ∫⁻ x in (⟨p₁.I.k, n, 0⟩ : Cell).set, ENNReal.ofReal (hf p₁ n x) :=
          Finset.sum_congr rfl fun p₁ _ => r10_cells p₁.I.k (fun n x => ENNReal.ofReal (hf p₁ n x))
      _ ≤ ∑ p₁ ∈ P, ∑' n : ℤ, ENNReal.ofReal (Kc * (3*K7 + 3*K2)) *
            ENNReal.ofReal ((⟨p₁.I.k, n, 0⟩ : Cell).length * B ⟨p₁.I.k, n, 0⟩ p₁) :=
          Finset.sum_le_sum fun p₁ hp₁ => ENNReal.tsum_le_tsum fun n => hcell p₁ hp₁ n
      _ = ENNReal.ofReal (Kc * (3*K7 + 3*K2)) * ∑ p₁ ∈ P, ∑' n : ℤ,
            ENNReal.ofReal ((⟨p₁.I.k, n, 0⟩ : Cell).length * B ⟨p₁.I.k, n, 0⟩ p₁) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p₁ _ => ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Kc * (3*K7 + 3*K2)) * ENNReal.ofReal (C8 * L) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (e^2)^m = e^2 * e^(2*(m-1)) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [hK7, hK2, hKc, mul_pow (C7*m), mul_pow (C2*m), div_pow, div_pow, hpow, zpow_neg,
            zpow_ofNat]
          field_simp

/-! ## Analytic estimates for a normalized mode symbol -/

/-- Off the rescaled exceptional set, the cube maximal function of the rescaled input is
`≤ λ/25`. -/
lemma k15fz_max {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (e₀ e₁ ell : ℤ)
    (lam x y₀ : ℝ)
    (h : point x y₀ ∉ k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) :
    cubeMaximal (fun z => ‖f i (anisoDilation e₀ e₁ (-ell) z)‖) (point x y₀) ≤
      ENNReal.ofReal (lam / 25) := by
  have hE : strongMaximal (exceptionalEnvelope f) (anisoDilation e₀ e₁ (-ell) (point x y₀)) ≤
      ENNReal.ofReal (lam / 25) := le_of_not_gt fun hlt => h hlt
  have hpt : ∀ w, ‖f i w‖ ≤ exceptionalEnvelope f w := by
    intro w
    obtain ⟨K, hK⟩ := v07_schwartz_bound (f i)
    have hl : LowerSemicontinuous (fun y => ‖f i y‖) :=
      (f i).continuous.norm.lowerSemicontinuous
    have h1 := v07_le_strong _ hl w
    have h2 : ‖f i w‖ ≤ realStrong (fun y => ‖f i y‖) w := by
      unfold realStrong
      exact (ENNReal.ofReal_le_iff_le_toReal
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v07_strong_le_const _ K hK w))).mp h1
    exact h2.trans ((le_add_of_nonneg_left (v07_realStrong_nonneg _ _)).trans
      (v07_term_le_env f i w))
  calc cubeMaximal (fun z => ‖f i (anisoDilation e₀ e₁ (-ell) z)‖) (point x y₀)
      ≤ strongMaximal (fun z => ‖f i (anisoDilation e₀ e₁ (-ell) z)‖) (point x y₀) :=
        RectangleFourierSum.Internal.Diagonal.z04_cube_le_strong _ _
    _ ≤ strongMaximal (fun w => ‖f i w‖) (anisoDilation e₀ e₁ (-ell) (point x y₀)) :=
        k15v_strong_comp e₀ e₁ (-ell) (fun w => ‖f i w‖) _
    _ ≤ strongMaximal (exceptionalEnvelope f) (anisoDilation e₀ e₁ (-ell) (point x y₀)) :=
        k15v_strong_mono _ _ (fun w => by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (v07_env_nonneg f w)]
          exact hpt w) _
    _ ≤ _ := hE

/-- The convolution kernel of a normalized mode symbol, with uniform decay. -/
lemma k15fz_kernel (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-29) 29))
    (hM : ∀ k ≤ 10, ∀ u, ‖iteratedDeriv k η u‖ ≤ 1) :
    ∃ ψS : SchwartzMap ℝ ℂ, (∀ t, ∫ u, ψS u * character (-u * t) = η t) ∧
      ∀ v : ℝ, |v| * ‖ψS v‖ ≤ (2 ^ 10 * 116) * ((1 + v ^ 2) ^ 2)⁻¹ := by
  have hηc : Continuous η := by simpa using (hη.1 0).continuous
  set ηS : SchwartzMap ℝ ℂ := hη.2.1.toSchwartzMap (contDiff_infty.mpr hη.1)
  set ψS : SchwartzMap ℝ ℂ := 𝓕⁻ ηS
  have hψ : (ψS : ℝ → ℂ) = 𝓕⁻ η := SchwartzMap.fourierInv_coe ηS
  refine ⟨ψS, ?_, ?_⟩
  · intro t
    have hi : Integrable (𝓕 η) := by
      have : ((𝓕 ηS : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 (ηS : ℝ → ℂ) := SchwartzMap.fourier_coe ηS
      rw [show (ηS : ℝ → ℂ) = η from rfl] at this
      rw [← this]; exact (𝓕 ηS).integrable
    have h := congrFun (hηc.fourier_fourierInv_eq ηS.integrable hi) t
    rw [← hψ, ← l10_fourier1_eq] at h
    exact h
  · intro v
    have hd := k14g_psi_dec 1 η hη hM v
    rw [← hψ] at hd
    set a := |v| with ha
    have ha0 : 0 ≤ a := abs_nonneg v
    have hv2 : v ^ 2 = a ^ 2 := (sq_abs v).symm
    have hpos : 0 < (1 + v ^ 2) ^ 2 := by positivity
    have hpos' : 0 < (1 + a) ^ 10 := by positivity
    have key : a * (1 + v ^ 2) ^ 2 ≤ (1 + a) ^ 10 := by
      rw [hv2]
      have h1 : 1 + a ^ 2 ≤ (1 + a) ^ 2 := by nlinarith
      have h2 : (1 + a ^ 2) ^ 2 ≤ ((1 + a) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : a * (1 + a ^ 2) ^ 2 ≤ (1 + a) * ((1 + a) ^ 2) ^ 2 :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      have h4 : (1 + a) * ((1 + a) ^ 2) ^ 2 = (1 + a) ^ 5 := by ring
      have h5 : (1 + a) ^ 5 ≤ (1 + a) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hn := norm_nonneg (ψS v)
    calc a * ‖ψS v‖ * (1 + v ^ 2) ^ 2 = ‖ψS v‖ * (a * (1 + v ^ 2) ^ 2) := by ring
      _ ≤ ((2 ^ 10 * 116 * 1) * (1 / (1 + a) ^ 10)) * (1 + a) ^ 10 :=
          mul_le_mul hd key (by positivity) (by positivity)
      _ = 2 ^ 10 * 116 := by field_simp

/-- Pointwise frozen-frequency bound for a normalized smooth mode symbol (mode analogue of
`r07_smooth`, with the cube maximal function of `|f|` in place of that of `C_H f`). -/
lemma k15fz_smooth (A : ℝ) : ∃ Cb > 0, ∀ (η : ℝ → ℂ) (ψ : SchwartzMap ℝ ℂ)
    (f : SchwartzMap Plane ℂ) (s c lam τ τ₁ s₁ x y₀ : ℝ),
    smoothCompact η (Icc (-29) 29) → (∀ k ≤ 10, ∀ u, ‖iteratedDeriv k η u‖ ≤ 1) →
    0 < A → 0 < s → s ≤ s₁ → |τ - τ₁| ≤ 15 / s₁ → |y₀ - c| ≤ s / 2 → 0 ≤ lam →
    (∀ y, ‖ψ y‖ ≤ A * s ^ (-(1/2:ℝ)) * r07W ((y - c) / s)) →
    cubeMaximal (fun z => ‖f z‖) (point x y₀) ≤ ENNReal.ofReal lam →
    ‖coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ))) f (point x y)) ψ -
      coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ₁))) f (point x y)) ψ‖ ^ 2 / s ≤
      Cb * (s / s₁) ^ 2 * lam ^ 2 := by
  set Cκ : ℝ := 2 ^ 10 * 116 with hCκ
  set Ck := 30 * Real.pi * Cκ with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  refine ⟨(Ck * A * 2048) ^ 2 + 1, by positivity, ?_⟩
  intro η ψ f s c lam τ τ₁ s₁ x y₀ hη hM hA hs hss hτ hyc hlam hψb hmax
  have hs₁ : 0 < s₁ := lt_of_lt_of_le hs hss
  obtain ⟨κ, hK1, hCκd⟩ := k15fz_kernel η hη hM
  have hηc : Continuous η := by simpa using (hη.1 0).continuous
  have hη1 : ∀ u, ‖η u‖ ≤ 1 := fun u => by simpa using hM 0 (by norm_num) u
  set K : ℝ → ℝ → ℂ := fun σ u => ((s⁻¹ : ℝ) : ℂ) * character (σ * u) * κ (u / s) with hKdef
  have hKc : ∀ σ, Continuous (K σ) := fun σ => by
    simp only [hKdef]
    exact (continuous_const.mul (continuous_character.comp (continuous_const.mul continuous_id))).mul
      (κ.continuous.comp (continuous_id.div_const s))
  have hKi : ∀ σ, Integrable (K σ) := by
    intro σ
    refine Integrable.mono' ((κ.integrable.comp_div hs.ne').norm.const_mul s⁻¹)
      (hKc σ).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    simp only [hKdef, norm_mul, norm_character, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), mul_one]
    exact le_rfl
  set Kd : ℝ → ℂ := fun u => K τ u - K τ₁ u with hKd
  have hKdb : ∀ u, ‖Kd u‖ ≤ Ck / s₁ * r07W (u / s) := by
    intro u
    have he : Kd u = ((s⁻¹ : ℝ) : ℂ) * κ (u / s) * (character (τ * u) - character (τ₁ * u)) := by
      simp only [hKd, hKdef]; ring
    rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    have hc := r07_char_sub (τ * u) (τ₁ * u)
    rw [← sub_mul, abs_mul] at hc
    have hk := hCκd (u / s)
    rw [abs_div, abs_of_pos hs] at hk
    calc s⁻¹ * ‖κ (u / s)‖ * ‖character (τ * u) - character (τ₁ * u)‖
        ≤ s⁻¹ * ‖κ (u / s)‖ * (2 * Real.pi * (|τ - τ₁| * |u|)) := by gcongr
      _ = 2 * Real.pi * |τ - τ₁| * (|u| / s * ‖κ (u / s)‖) := by ring
      _ ≤ 2 * Real.pi * (15 / s₁) * (Cκ * ((1 + (u / s) ^ 2) ^ 2)⁻¹) := by gcongr
      _ = Ck / s₁ * r07W (u / s) := by rw [hCk]; unfold r07W; ring
  obtain ⟨Kf, hKf⟩ := v07_schwartz_bound f
  have hfc : ∀ y, Continuous (fun t : ℝ => f (point t y)) := fun y =>
    o03_slice_cont f y
  have hconv : ∀ σ y, horizontalMultiplier (fun ζ ↦ η (s * (ζ - σ))) f (point x y) =
      ∫ t, K σ (x - t) * f (point t y) := by
    intro σ y
    have e1 : horizontalMultiplier (fun ζ ↦ η (s * (ζ - σ))) f (point x y) =
        multiplier1 (fun ζ ↦ η (s * (ζ - σ))) (k14eSlice f y) x := by
      show multiplier1 _ (fun t => f (point t ((point x y) 1))) ((point x y) 0) = _
      simp only [v07_point0, v07_point1]
      congr 1; funext t; rw [k14e_slice_apply]
    rw [e1, k14g_conv_eq (k14eSlice f y) η κ κ.continuous κ.integrable hK1 s σ x hs]
    rw [← integral_sub_left_eq_self (fun t => K σ (x - t) * f (point t y)) volume x]
    congr 1; funext t
    simp only [hKdef, k14e_slice_apply, sub_sub_cancel]
  have hintK : ∀ σ y, Integrable (fun t => K σ (x - t) * f (point t y)) := by
    intro σ y
    refine ((hKi σ).comp_sub_left x).mul_bdd (c := Kf) (hfc y).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    have := hKf (point t y)
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  set T : ℝ → ℂ := fun y =>
    horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ))) f (point x y) -
      horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ₁))) f (point x y) with hT
  have hmain : ∀ y, T y = ∫ t, Kd (x - t) * f (point t y) := by
    intro y
    simp only [hT]
    rw [hconv τ y, hconv τ₁ y, ← integral_sub (hintK τ y) (hintK τ₁ y)]
    congr 1; funext t; simp only [hKd]; ring
  -- the coefficient difference
  have hmm : ∀ σ, Measurable (fun ζ ↦ η (s * (ζ - σ))) := fun σ =>
    (hηc.comp (by fun_prop)).measurable
  have hconj : Integrable (fun y => conj (ψ y)) :=
    ψ.integrable.norm.mono' ((Complex.continuous_conj.comp ψ.continuous).aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [RCLike.norm_conj])
  have hint : ∀ σ, Integrable (fun y =>
      horizontalMultiplier (fun ζ ↦ η (s * (ζ - σ))) f (point x y) * conj (ψ y)) := by
    intro σ
    obtain ⟨Kb, hKb⟩ := r07_hm_bound f (fun ζ ↦ η (s * (ζ - σ))) 1 zero_le_one
      (fun ζ => hη1 _)
    exact hconj.bdd_mul (r07_hm_cont f _ (hmm σ) 1 (fun ζ => hη1 _) x).aestronglyMeasurable
      (ae_of_all _ fun y => hKb x y)
  have hcd : coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ))) f (point x y)) ψ -
      coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ₁))) f (point x y)) ψ =
      coeff T ψ := by
    unfold coeff
    rw [← integral_sub (hint τ) (hint τ₁)]
    congr 1; funext y; simp only [hT]; ring
  rw [hcd]
  -- the maximal bound
  set Fn : Plane → ℝ := fun z => ‖f z‖ with hFn
  have hFm : Measurable Fn := f.continuous.norm.measurable
  have hF0 : ∀ z, 0 ≤ Fn z := fun z => norm_nonneg _
  set e := s ^ (-(1/2:ℝ)) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hs _
  set K0 := Ck / s₁ * (A * e) with hK0
  have hK0nn : 0 ≤ K0 := by positivity
  have hpt : ∀ y, ‖T y‖ₑ * ‖ψ y‖ₑ ≤ ∫⁻ t, ENNReal.ofReal K0 *
      ENNReal.ofReal (r07W ((x - t) / s) * r07W ((y - c) / s) * Fn (point t y)) := by
    intro y
    rw [show T y = _ from hmain y]
    calc ‖∫ t, Kd (x - t) * f (point t y)‖ₑ * ‖ψ y‖ₑ
        ≤ (∫⁻ t, ‖Kd (x - t) * f (point t y)‖ₑ) * ‖ψ y‖ₑ := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t, ‖Kd (x - t) * f (point t y)‖ₑ * ‖ψ y‖ₑ :=
          (lintegral_mul_const' _ _ enorm_ne_top).symm
      _ ≤ _ := lintegral_mono fun t => ?_
    rw [enorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK0nn]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hKdb (x - t)
    have h3 := hψb y
    have hW1 := r07W_pos ((x - t) / s)
    have hW2 := r07W_pos ((y - c) / s)
    have hHC := hF0 (point t y)
    calc ‖Kd (x - t)‖ * ‖f (point t y)‖ * ‖ψ y‖
        ≤ (Ck / s₁ * r07W ((x - t) / s)) * Fn (point t y) *
            (A * e * r07W ((y - c) / s)) := by gcongr
      _ = K0 * (r07W ((x - t) / s) * r07W ((y - c) / s) * Fn (point t y)) := by
          rw [hK0]; ring
  have hcoeff : ‖coeff T ψ‖ₑ ≤ ∫⁻ y, ‖T y‖ₑ * ‖ψ y‖ₑ := by
    unfold coeff
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1; ext y; rw [enorm_mul, RCLike.enorm_conj]
  have hchain : ‖coeff T ψ‖ₑ ≤ ENNReal.ofReal (K0 * (2048 * s ^ 2) * lam) := by
    calc ‖coeff T ψ‖ₑ ≤ ∫⁻ y, ‖T y‖ₑ * ‖ψ y‖ₑ := hcoeff
      _ ≤ ∫⁻ y, ∫⁻ t, ENNReal.ofReal K0 * ENNReal.ofReal (r07W ((x - t) / s) *
            r07W ((y - c) / s) * Fn (point t y)) := lintegral_mono hpt
      _ = ENNReal.ofReal K0 * ∫⁻ y, ∫⁻ t, ENNReal.ofReal (r07W ((x - t) / s) *
            r07W ((y - c) / s) * Fn (point t y)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; ext y; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal K0 * (ENNReal.ofReal (2048 * s ^ 2) * ENNReal.ofReal lam) := by
          gcongr
          exact (r07_max2 _ hFm hF0 s hs x c y₀ hyc).trans (mul_le_mul_right hmax _)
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

/-- Scale sum for an ancestor class of a generalized universe (at most `2` at every point). -/
lemma k15fz_scale_sum (sg c : ℝ) (a : Fin 3) (P : Finset Tile) (hU : GenUniverse sg c a P)
    (p₁ : Tile) (σ : ℤ) (hσ : σ ∈ Finset.Icc (-1:ℤ) 1) (y : ℝ) :
    ∑ p ∈ r10_acl P p₁ σ, (p.I.length / p₁.I.length) ^ 2 * ind p.I.set y ≤ 2 := by
  set Q := r10_acl P p₁ σ with hQ
  have hanc : ancestorClass Q p₁ σ := r10_acl_anc P p₁ σ hσ
  have hQP : ∀ p ∈ Q, p ∈ P := fun p hp => (Finset.mem_filter.mp hp).1
  have hV : ∀ p ∈ Q, ValidTileS sg c p := fun p hp => hU.2.2.2.2.1 p (hQP p hp)
  obtain ⟨r, s, hrs⟩ := hU.2.2.2.2.2.1
  have hrsP : ∀ p ∈ Q, p.I.grid = r ∧ p.coarse.grid = s ∧ p.band = 0 :=
    fun p hp => hrs p (hQP p hp)
  have hk : ∀ p ∈ Q, p.I.k ≤ p₁.I.k := fun p hp =>
    r07_k_le _ _ (r07_len_le _ _ (hanc.2 p hp).1)
  set Py := Q.filter (fun p => y ∈ p.I.set) with hPy
  set g : Tile → ℕ := fun p => (p₁.I.k - p.I.k).toNat with hg
  have hterm : ∀ p ∈ Q, (p.I.length / p₁.I.length) ^ 2 = (1/4 : ℝ) ^ (g p) := by
    intro p hp
    have hn : p₁.I.k - p.I.k = ((g p : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (sub_nonneg.mpr (hk p hp))).symm
    have h1 : p.I.length / p₁.I.length = ((2:ℝ) ^ (g p))⁻¹ := by
      unfold Cell.length pow2
      rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), show p.I.k - p₁.I.k = -(p₁.I.k - p.I.k) by ring,
        hn, zpow_neg, zpow_natCast]
    rw [h1, inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num
  have hinj : Set.InjOn g Py := by
    intro p hp q hq hpq
    obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hqy⟩ := Finset.mem_filter.mp hq
    have hkk : p.I.k = q.I.k := by
      have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (hk p hpP))
      have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (hk q hqP))
      have : ((p₁.I.k - p.I.k).toNat : ℤ) = ((p₁.I.k - q.I.k).toNat : ℤ) := by
        simp only [hg] at hpq; rw [hpq]
      omega
    have hI : p.I = q.I := r07_cell_eq _ _ hkk (by rw [(hrsP p hpP).1, (hrsP q hqP).1]) y hpy hqy
    have hok : p.omega.k = q.omega.k := by rw [(hV p hpP).2.1, (hV q hqP).2.1, hkk]
    have hom : p.omega = q.omega := by
      refine r07_cell_ext _ _ hok ?_ (by rw [(hV p hpP).2.2.1, (hV q hqP).2.2.1])
      rw [(hanc.2 p hpP).2, (hanc.2 q hqP).2, hok]
    have hco : p.coarse = q.coarse := by
      refine r07_cell_eq _ _ (by rw [(hV p hpP).2.2.2.2.1, (hV q hqP).2.2.2.2.1, hkk])
        (by rw [(hrsP p hpP).2.1, (hrsP q hqP).2.1]) p.omega.center ?_ ?_
      · exact (hV p hpP).2.2.2.2.2.1 (r07_center_mem_dilate _ 7 (by norm_num))
      · rw [hom]; exact (hV q hqP).2.2.2.2.2.1 (r07_center_mem_dilate _ 7 (by norm_num))
    exact r07_tile_ext p q hI hom hco (by rw [(hrsP p hpP).2.2, (hrsP q hqP).2.2])
  have hsum : Summable (fun n : ℕ => (1/4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc ∑ p ∈ Q, (p.I.length / p₁.I.length) ^ 2 * ind p.I.set y
      = ∑ p ∈ Py, (p.I.length / p₁.I.length) ^ 2 := by
        rw [hPy, Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
        unfold ind; split_ifs <;> simp
    _ = ∑ p ∈ Py, (1/4 : ℝ) ^ (g p) :=
        Finset.sum_congr rfl fun p hp => hterm p (Finset.mem_filter.mp hp).1
    _ = ∑ n ∈ Py.image g, (1/4 : ℝ) ^ n := (Finset.sum_image hinj).symm
    _ ≤ ∑' n : ℕ, (1/4 : ℝ) ^ n := hsum.sum_le_tsum _ (fun _ _ => by positivity)
    _ = (1 - 1/4)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    _ ≤ 2 := by norm_num

/-- (Frequency freezing for modes.) For a normalized mode symbol `η` (support in
`[-29,29]`, derivatives up to order 20 bounded by 1) the frozen-frequency error of the mode
coefficient over an ancestor class `r10_acl P p₁ σ` of a generalized packet family has local
`(m-1)`-st moments `≤ (C m λ)^{2(m-1)} |I_{p₁}|`, uniformly in the frozen frequency `τ` in the
window `|I_{p₁}| |τ - γ(c(ω_{p₁}))| ≤ 15`, for a.e. `x`; activity is against the
rescaled exceptional set `D_ℓ U`, `U = exceptionalSet (exceptionalEnvelope f) λ`, and the input is
the band-rescaled `F = f_i ∘ D_{-ℓ}`. Proof: as `k15rc_freeze`, applying the active packet size
bound (`k13_v17`) to the derivative modes `∂_τ η(|I|(ζ-τ)) = -|I| η'(|I|(ζ-τ))`, whose symbols
again satisfy the normalization, with the exceptional set transported by `D_ℓ`. -/
theorem k15mc_freeze (A sg c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (hA : 0 < A) :
    ∃ C > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (η : ℝ → ℂ) (p₁ : Tile) (σ : ℤ) (m : ℕ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A sg c a P φ → smoothCompact η (Icc (-29) 29) →
    (∀ k ≤ 20, ∀ u, ‖iteratedDeriv k η u‖ ≤ 1) → p₁ ∈ P → σ ∈ Finset.Icc (-1:ℤ) 1 → 2 ≤ m →
    ∀ᵐ x ∂volume, ∀ τ : ℝ, p₁.I.length * |τ - γ p₁.omega.center| ≤ 15 →
      (∫ y in p₁.I.set, (∑ p ∈ r10_acl P p₁ σ,
        if Active (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p then
          ‖k15mc_coef η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) x τ p -
            k15mc_coef η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) x (γ p₁.omega.center) p‖^2
            / p.I.length * ind p.I.set y
        else 0)^(m-1)) ≤ (C*m*lam)^(2*(m-1)) * p₁.I.length := by
  obtain ⟨Cb, hCb, hSm⟩ := k15fz_smooth A
  refine ⟨Real.sqrt (2 * Cb) + 1, by positivity, ?_⟩
  intro n f i ell lam P φ η p₁ σ m hlam _hUf hP hη hder _hp₁ hσ hm
  refine ae_of_all _ fun x τ hτ => ?_
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  rw [← hFSeq]
  set s₁ := p₁.I.length with hs₁def
  have hs₁ : 0 < s₁ := pow2_pos _
  set τ₁ := γ p₁.omega.center with hτ₁
  have hττ : |τ - τ₁| ≤ 15 / s₁ := by
    rw [le_div_iff₀ hs₁, mul_comm]; exact hτ
  set Q := r10_acl P p₁ σ with hQ
  set Λ := lam / 25 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set w : Tile → ℝ := fun p => if Active U' x p then
    ‖k15mc_coef η φ FS x τ p - k15mc_coef η φ FS x τ₁ p‖ ^ 2 / p.I.length else 0 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    simp only [hw]; split_ifs
    · exact div_nonneg (sq_nonneg _) (pow2_pos _).le
    · exact le_rfl
  have hwb : ∀ p ∈ Q, w p ≤ Cb * Λ ^ 2 * (p.I.length / s₁) ^ 2 := by
    intro p hp
    obtain ⟨hpP, hpsub, -⟩ := Finset.mem_filter.mp hp
    simp only [hw]
    split_ifs with hact
    · obtain ⟨y₀, hy₀I, hy₀U⟩ := Set.not_subset.mp hact
      have hmax : cubeMaximal (fun z => ‖FS z‖) (point x y₀) ≤ ENNReal.ofReal Λ := by
        rw [hFSeq]; exact k15fz_max f i e₀ e₁ ell lam x y₀ hy₀U
      have h := hSm η (φ p) FS p.I.length p.I.center Λ τ τ₁ s₁ x y₀ hη
        (fun k hk => hder k (by omega)) hA (pow2_pos _) (r07_len_le _ _ hpsub) hττ
        (r07_center p.I hy₀I) hΛ0 (r07_psi_bound A hA p.I _ (φ p) (hP.2.2 p hpP).1) hmax
      unfold k15mc_coef
      linarith
    · positivity
  set Kc : ℝ := 2 * (Cb * Λ ^ 2) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hle : ∀ y, r07_sum Q w y ≤ Kc := by
    intro y
    unfold r07_sum
    calc ∑ p ∈ Q, w p * ind p.I.set y
        ≤ ∑ p ∈ Q, Cb * Λ ^ 2 * ((p.I.length / s₁) ^ 2 * ind p.I.set y) :=
          Finset.sum_le_sum fun p hp => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hwb p hp) (r10_ind_nonneg _ _)
      _ = Cb * Λ ^ 2 * ∑ p ∈ Q, (p.I.length / s₁) ^ 2 * ind p.I.set y := by
          rw [Finset.mul_sum]
      _ ≤ Cb * Λ ^ 2 * 2 := by
          gcongr; exact k15fz_scale_sum sg c a P hP.1 p₁ σ hσ y
      _ = Kc := by rw [hKc]; ring
  have hfin : volume p₁.I.set < ∞ := by rw [r07_cell_vol]; exact ENNReal.ofReal_lt_top
  have hvol : (volume.restrict p₁.I.set).real univ = s₁ := by
    rw [Measure.real, Measure.restrict_apply_univ, r07_cell_vol]
    exact ENNReal.toReal_ofReal (le_of_lt (pow2_pos _))
  have hsum0 : ∀ y, 0 ≤ r07_sum Q w y := fun y =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (r10_ind_nonneg _ _)
  have hCsq : 2 * Cb ≤ (Real.sqrt (2 * Cb) + 1) ^ 2 := by
    have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 2 * Cb by positivity)
    have h2 := Real.sqrt_nonneg (2 * Cb)
    nlinarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hKle : Kc ≤ (Real.sqrt (2 * Cb) + 1) ^ 2 * (m:ℝ) ^ 2 * lam ^ 2 := by
    have hΛle : Λ ^ 2 ≤ lam ^ 2 := by
      rw [hΛ]; exact pow_le_pow_left₀ hΛ0 (by linarith) 2
    have hm2 : (1:ℝ) ≤ (m:ℝ) ^ 2 := one_le_pow₀ hm1
    calc Kc = 2 * Cb * Λ ^ 2 := by rw [hKc]; ring
      _ ≤ (Real.sqrt (2 * Cb) + 1) ^ 2 * 1 * lam ^ 2 := by
          rw [mul_one]; exact mul_le_mul hCsq hΛle (sq_nonneg _) (sq_nonneg _)
      _ ≤ _ := by gcongr
  calc _ = ∫ y in p₁.I.set, (r07_sum Q w y) ^ (m - 1) := by
        congr 1; funext y; rw [r10_ite_sum]
    _ ≤ ∫ y in p₁.I.set, Kc ^ (m - 1) :=
        integral_mono (r07_int_on Q w (m - 1) _ hfin) (integrableOn_const hfin.ne)
          (fun y => pow_le_pow_left₀ (hsum0 y) (hle y) _)
    _ = Kc ^ (m - 1) * s₁ := by
        rw [integral_const, smul_eq_mul, hvol, mul_comm]
    _ ≤ ((Real.sqrt (2 * Cb) + 1) * m * lam) ^ (2 * (m - 1)) * s₁ := by
        gcongr
        rw [pow_mul, show ((Real.sqrt (2 * Cb) + 1) * m * lam) ^ 2 =
          (Real.sqrt (2 * Cb) + 1) ^ 2 * (m:ℝ) ^ 2 * lam ^ 2 by ring]
        exact pow_le_pow_left₀ hKc0 hKle _

lemma k15oz_pow (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by
  rcases le_total t 1 with h | h
  · have h1 : (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have : 0 ≤ t ^ n := by positivity
    have : (0:ℝ) ≤ 2 ^ n := by positivity
    nlinarith
  · have h1 : (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have : (2 * t) ^ n = 2 ^ n * t ^ n := mul_pow _ _ _
    have : (0:ℝ) ≤ 2 ^ n := by positivity
    nlinarith

lemma k15oz_int_bd (g : ℝ → ℝ) (M : ℝ) (hg0 : ∀ u, 0 ≤ g u) (hM : ∀ u, g u ≤ M)
    (hs : ∀ u, g u ≠ 0 → u ∈ Icc (-29:ℝ) 29) : ∫ v, g v ≤ 58 * M := by
  have hpt : ∀ v, g v ≤ (Icc (-29:ℝ) 29).indicator (fun _ => M) v := by
    intro v
    by_cases hv : v ∈ Icc (-29:ℝ) 29
    · rw [indicator_of_mem hv]; exact hM v
    · rw [indicator_of_notMem hv]
      have : g v = 0 := by by_contra h; exact hv (hs v h)
      simp [this]
  have hint : Integrable ((Icc (-29:ℝ) 29).indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  calc ∫ v, g v ≤ ∫ v, (Icc (-29:ℝ) 29).indicator (fun _ => M) v :=
        integral_mono_of_nonneg (ae_of_all _ hg0) hint (ae_of_all _ hpt)
    _ = 58 * M := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const]
        simp; norm_num

/-- The uniform constant of the kernel decay. -/
def k15ozBc : ℝ := 8 * 4 ^ 36 * 74 * (58 * 29)

lemma k15oz_fourier_bd (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-29) 29))
    (hM : ∀ k ≤ 36, ∀ u, ‖iteratedDeriv k η u‖ ≤ 1) (k n : ℕ) (hk : k ≤ 1) (hn : n ≤ 36)
    (w : ℝ) : |w| ^ n * ‖iteratedFDeriv ℝ k (𝓕 η) w‖ ≤ k15ozBc := by
  obtain ⟨hd, hc, hts⟩ := hη
  have hsupp : ∀ (j : ℕ) v, iteratedFDeriv ℝ j η v ≠ 0 → v ∈ Icc (-29:ℝ) 29 := by
    intro j v hv
    exact hts (support_iteratedFDeriv_subset j hv)
  have hcont : ∀ j : ℕ, Continuous (iteratedFDeriv ℝ j η) := fun j =>
    (hd j).continuous_iteratedFDeriv le_rfl
  have hint : ∀ (k n : ℕ), k ≤ (1:ℕ∞) → n ≤ (36:ℕ∞) →
      Integrable (fun v : ℝ ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n η v‖) := by
    intro k n _ _
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact ((hc.iteratedFDeriv n).norm).mul_left
  have key := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 1) (N := 36) (hd 36) hint
    (k := k) (n := n) (by exact_mod_cast hk) (by exact_mod_cast hn) w
  rw [Real.norm_eq_abs] at key
  refine key.trans ?_
  have hterm : ∀ p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 η v‖ ≤ 58 * 29 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hp1' : p.1 ≤ 1 := by have := Finset.mem_range.mp hp1; omega
    have hp2' : p.2 ≤ 36 := by have := Finset.mem_range.mp hp2; omega
    refine k15oz_int_bd _ 29 (fun u => by positivity) (fun u => ?_) (fun u hu => ?_)
    · by_cases hu : u ∈ Icc (-29:ℝ) 29
      · have h1 : ‖u‖ ^ p.1 ≤ 29 := by
          rw [Real.norm_eq_abs]
          have hab : |u| ≤ 29 := abs_le.mpr hu
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1' with h | h <;> rw [h] <;> norm_num
          exact hab
        have h2 : ‖iteratedFDeriv ℝ p.2 η u‖ ≤ 1 := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hM p.2 hp2' u
        calc ‖u‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 η u‖ ≤ 29 * 1 :=
              mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
          _ = 29 := by ring
      · have : iteratedFDeriv ℝ p.2 η u = 0 := by
          by_contra h; exact hu (hsupp _ u h)
        simp [this]
    · by_contra hu'
      apply hu
      have : iteratedFDeriv ℝ p.2 η u = 0 := by
        by_contra h; exact hu' (hsupp _ u h)
      simp [this]
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul, Finset.card_product, Finset.card_range, Finset.card_range] at hsum
  have hcard : (((k + 1) * (n + 1) : ℕ) : ℝ) ≤ 74 := by
    have : (k + 1) * (n + 1) ≤ 74 := by nlinarith
    exact_mod_cast this
  have hpi : (2 * Real.pi) ^ k ≤ 8 := by
    have h1 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have h0 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    (rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h | h <;> rw [h] <;> simp); linarith
  have h4 : (2 * (k:ℝ) + 2) ^ n ≤ 4 ^ 36 := by
    have hk' : (k:ℝ) ≤ 1 := by exact_mod_cast hk
    calc (2 * (k:ℝ) + 2) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ 4 ^ 36 := pow_le_pow_right₀ (by norm_num) hn
  have hS0 : 0 ≤ ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 η v‖ :=
    Finset.sum_nonneg fun p _ => integral_nonneg fun v => by positivity
  have hS : ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 η v‖ ≤ 74 * (58 * 29) := by
    refine hsum.trans ?_
    push_cast at hcard ⊢
    nlinarith
  unfold k15ozBc
  calc (2 * Real.pi) ^ k * (2 * (k:ℝ) + 2) ^ n * _ ≤ 8 * 4 ^ 36 * (74 * (58 * 29)) := by
        gcongr
    _ = _ := by ring

/-- Decay of the kernel of a normalized mode symbol and of its derivative. -/
lemma k15oz_decay (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-29) 29))
    (hM : ∀ k ≤ 36, ∀ u, ‖iteratedDeriv k η u‖ ≤ 1) (t : ℝ) :
    ‖𝓕⁻ η t‖ ≤ (2 ^ 36 * (2 * k15ozBc)) * (1 + |t|) ^ (-36:ℤ) ∧
    ‖𝓕⁻ η t‖ ≤ (2 ^ 36 * (2 * k15ozBc)) * (1 + |t|) ^ (-20:ℤ) ∧
    ‖deriv (𝓕⁻ η) t‖ ≤ (2 ^ 36 * (2 * k15ozBc)) * (1 + |t|) ^ (-20:ℤ) := by
  have hB : 0 < k15ozBc := by unfold k15ozBc; norm_num
  have hinv : (𝓕⁻ η : ℝ → ℂ) = fun t => 𝓕 η (-t) := funext fun t => Real.fourierInv_eq_fourier_neg η t
  have h0 : ∀ s : ℝ, ‖𝓕 η s‖ = ‖iteratedFDeriv ℝ 0 (𝓕 η) s‖ := fun s => by
    rw [norm_iteratedFDeriv_zero]
  have h1 : ∀ s : ℝ, ‖deriv (𝓕 η) s‖ = ‖iteratedFDeriv ℝ 1 (𝓕 η) s‖ := fun s => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one]
  have hpos : ∀ n : ℕ, 0 < (1 + |t|) ^ n := fun n => by positivity
  -- generic: (1 + |t|^n) * X ≤ 2 Bc  ⇒  X ≤ 2^n * 2Bc * (1+|t|)^(-n)
  have gen : ∀ (n : ℕ) (X : ℝ), 0 ≤ X → X ≤ k15ozBc → |t| ^ n * X ≤ k15ozBc →
      X ≤ (2 ^ n * (2 * k15ozBc)) * (1 + |t|) ^ (-(n:ℤ)) := by
    intro n X hX0 hX hXn
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (hpos n)]
    have hp := k15oz_pow n |t| (abs_nonneg t)
    calc X * (1 + |t|) ^ n ≤ X * (2 ^ n * (1 + |t| ^ n)) := mul_le_mul_of_nonneg_left hp hX0
      _ = 2 ^ n * (X + |t| ^ n * X) := by ring
      _ ≤ 2 ^ n * (2 * k15ozBc) := by gcongr; linarith
  have hb0 : ∀ n ≤ 36, |(-t)| ^ n * ‖𝓕 η (-t)‖ ≤ k15ozBc := fun n hn => by
    rw [h0]; exact k15oz_fourier_bd η hη hM 0 n (by norm_num) hn (-t)
  have hb1 : ∀ n ≤ 36, |(-t)| ^ n * ‖deriv (𝓕 η) (-t)‖ ≤ k15ozBc := fun n hn => by
    rw [h1]; exact k15oz_fourier_bd η hη hM 1 n le_rfl hn (-t)
  rw [abs_neg] at hb0 hb1
  have e0 := hb0 0 (by norm_num); have e1 := hb1 0 (by norm_num)
  simp only [pow_zero, one_mul] at e0 e1
  have A36 := gen 36 _ (norm_nonneg _) e0 (hb0 36 le_rfl)
  have A20 := gen 20 _ (norm_nonneg _) e0 (hb0 20 (by norm_num))
  have D20 := gen 20 _ (norm_nonneg _) e1 (hb1 20 (by norm_num))
  have hmono : (2 ^ 20 * (2 * k15ozBc)) ≤ 2 ^ 36 * (2 * k15ozBc) := by
    gcongr <;> norm_num
  have hz : 0 ≤ (1 + |t|) ^ (-(20:ℕ):ℤ) := by positivity
  rw [hinv]
  refine ⟨by simpa using A36, ?_, ?_⟩
  · have := A20.trans (mul_le_mul_of_nonneg_right hmono hz)
    simpa using this
  · rw [deriv_comp_neg, norm_neg]
    have := D20.trans (mul_le_mul_of_nonneg_right hmono hz)
    simpa using this

lemma k15oz_strong_resc (e₀ e₁ ell : ℤ) (h : Plane → ℝ) (z : Plane) :
    strongMaximal (fun y ↦ h (anisoDilation e₀ e₁ ell y)) z ≤
      strongMaximal h (anisoDilation e₀ e₁ ell z) := by
  set D := anisoDilation e₀ e₁ ell with hD
  have hD0 : ∀ y, D y 0 = pow2 (e₀ * ell) * y 0 := fun y => by simp [hD, anisoDilation]
  have hD1 : ∀ y, D y 1 = pow2 (e₁ * ell) * y 1 := fun y => by simp [hD, anisoDilation]
  set d0 := pow2 (e₀ * ell)
  set d1 := pow2 (e₁ * ell)
  have hd0 : 0 < d0 := pow2_pos _
  have hd1 : 0 < d1 := pow2_pos _
  unfold strongMaximal
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hz => ?_
  have hab' : ∀ i, D a i < D b i := by
    rw [Fin.forall_fin_two, hD0, hD0, hD1, hD1]
    exact ⟨mul_lt_mul_of_pos_left (hab 0) hd0, mul_lt_mul_of_pos_left (hab 1) hd1⟩
  have hmem : ∀ y, (∀ i, y i ∈ Icc (a i) (b i)) ↔ (∀ i, D y i ∈ Icc (D a i) (D b i)) := by
    intro y
    rw [Fin.forall_fin_two, Fin.forall_fin_two, hD0, hD0, hD0, hD1, hD1, hD1]
    simp only [mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨le_of_mul_le_mul_left h1 hd0, le_of_mul_le_mul_left h2 hd0⟩,
        le_of_mul_le_mul_left h3 hd1, le_of_mul_le_mul_left h4 hd1⟩
  have hzD : ∀ i, D z i ∈ Icc (D a i) (D b i) := (hmem z).mp hz
  refine le_iSup_of_le (D a) (le_iSup_of_le (D b) (le_iSup_of_le hab'
    (le_iSup_of_le hzD (le_of_eq ?_))))
  set S := {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)}
  set S' := {y : Plane | ∀ i, y i ∈ Icc (D a i) (D b i)}
  have hSm : MeasurableSet S := v07_box_meas a b
  have hS'm : MeasurableSet S' := v07_box_meas (D a) (D b)
  have hint : ∫⁻ y in S, ENNReal.ofReal |h (D y)| =
      ENNReal.ofReal (k15cJac e₀ e₁ ell)⁻¹ * ∫⁻ u in S', ENNReal.ofReal |h u| := by
    rw [← lintegral_indicator hSm, ← lintegral_indicator hS'm, ← k15c_lintegral_comp]
    congr 1; funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem (show D y ∈ S' from (hmem y).mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show D y ∉ S' from fun h' => hy ((hmem y).mpr h'))]
  have harea : (D b 0 - D a 0) * (D b 1 - D a 1) =
      k15cJac e₀ e₁ ell * ((b 0 - a 0) * (b 1 - a 1)) := by
    rw [hD0, hD0, hD1, hD1]; unfold k15cJac; ring
  have hJ := k15c_jac_pos e₀ e₁ ell
  have hA : 0 < (b 0 - a 0) * (b 1 - a 1) := mul_pos (by linarith [hab 0]) (by linarith [hab 1])
  rw [hint, harea, ENNReal.ofReal_mul hJ.le, ENNReal.ofReal_inv_of_pos hJ, div_eq_mul_inv,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp [hJ])) (Or.inl ENNReal.ofReal_ne_top)]
  ring

lemma k15oz_strong_mono (h h' : Plane → ℝ) (hh : ∀ y, |h y| ≤ |h' y|) (z : Plane) :
    strongMaximal h z ≤ strongMaximal h' z := by
  unfold strongMaximal
  refine iSup_mono fun a => iSup_mono fun b => iSup_mono fun _ => iSup_mono fun _ => ?_
  exact ENNReal.div_le_div_right (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hh y)) _

lemma k15oz_cube_vol (B : Cube 2) :
    volume B.set = ENNReal.ofReal (B.side * B.side) := by
  have hset : B.set = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹'
      (Set.pi univ fun i => (B.axis i).set) := by
    ext y; simp only [Cube.set, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => by rw [Cell.set_eq]; exact measurableSet_Ico).nullMeasurableSet,
    volume_pi_pi]
  simp only [Cell.set_eq, Real.volume_Ico, Fin.prod_univ_two, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul (pow2_pos _).le]
  rfl

lemma k15oz_cube_meas (B : Cube 2) : MeasurableSet B.set := by
  have hset : B.set = ⋂ i, (fun x : Plane ↦ x i) ⁻¹' (B.axis i).set := by
    ext x; simp only [Cube.set, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hset]
  exact MeasurableSet.iInter fun i => (by rw [Cell.set_eq]; exact measurableSet_Ico : MeasurableSet
    (B.axis i).set).preimage (by fun_prop)

/-- The exceptional-set facts for the rescaled input `F = f_i ∘ D_{-ℓ}` with majorant `|F|`:
its cube-maximal level set and the fivefold dilates of its maximal bad cubes lie in `D_ℓ U`. -/
lemma k15oz_env {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (e₀ e₁ ell : ℤ)
    (lam : ℝ) (hlam : 0 < lam) :
    {x | ENNReal.ofReal lam < cubeMaximal (fun z ↦ ‖f i (anisoDilation e₀ e₁ (-ell) z)‖) x} ⊆
      k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) ∧
    ∀ (B : Cube 2), B.set ⊆
      {x | ENNReal.ofReal lam < cubeMaximal (fun z ↦ ‖f i (anisoDilation e₀ e₁ (-ell) z)‖) x} →
      B.dilate 5 ⊆ k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) := by
  set H := exceptionalEnvelope f with hH
  set g : Plane → ℝ := fun y ↦ ‖f i y‖ with hg
  set D := anisoDilation e₀ e₁ (-ell) with hD
  obtain ⟨K, hK⟩ := v07_schwartz_bound (f i)
  have hgc : Continuous g := (f i).continuous.norm
  have hgfin : ∀ y, strongMaximal g y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v07_strong_le_const g K hK y)
  have hrs_env : ∀ y, realStrong g y ≤ H y := fun y =>
    le_trans (le_add_of_nonneg_left (v07_realStrong_nonneg _ _)) (v07_term_le_env f i y)
  have hg_rs : ∀ y, g y ≤ realStrong g y := fun y => by
    have h1 := v07_le_strong g hgc.lowerSemicontinuous y
    exact (ENNReal.ofReal_le_iff_le_toReal (hgfin y)).mp h1
  have hVH : ∀ y, |g (D y)| ≤ |H (D y)| := fun y => by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (v07_env_nonneg f _)]
    exact (hg_rs _).trans (hrs_env _)
  have hmemU : ∀ z, ENNReal.ofReal (lam / 25) < strongMaximal (fun y ↦ H (D y)) z →
      z ∈ k15cResU e₀ e₁ ell (exceptionalSet H lam) := fun z hz =>
    lt_of_lt_of_le hz (k15oz_strong_resc e₀ e₁ (-ell) H z)
  have hlev : ∀ y, ENNReal.ofReal lam < cubeMaximal (fun z ↦ g (D z)) y →
      lam < realStrong g (D y) := by
    intro y hy
    have h1 := lt_of_lt_of_le hy ((Diagonal.z04_cube_le_strong _ y).trans
      (k15oz_strong_resc e₀ e₁ (-ell) g y))
    exact (ENNReal.ofReal_lt_iff_lt_toReal hlam.le (hgfin _)).mp h1
  refine ⟨fun y hy => hmemU y ?_, fun B hB z hz => hmemU z ?_⟩
  · have h1 : ENNReal.ofReal lam < strongMaximal (fun y ↦ H (D y)) y :=
      lt_of_lt_of_le hy ((Diagonal.z04_cube_le_strong _ y).trans (k15oz_strong_mono _ _ hVH y))
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) h1
  · set s := B.side with hs
    have hs0 : 0 < s := pow2_pos _
    set a' : Plane := point ((B.axis 0).center - 5 * s / 2) ((B.axis 1).center - 5 * s / 2)
    set b' : Plane := point ((B.axis 0).center + 5 * s / 2) ((B.axis 1).center + 5 * s / 2)
    have hab' : ∀ j, a' j < b' j := by
      rw [Fin.forall_fin_two]; simp only [a', b', v07_point0, v07_point1]
      constructor <;> linarith
    have hlen : ∀ j, (B.axis j).length = s := fun j => rfl
    have hcen : ∀ j, (B.axis j).center = (B.axis j).left + s / 2 := fun j => by
      rw [Cell.center, hlen]
    have hBsub : B.set ⊆ box a' b' := by
      intro y hy
      have hy' : ∀ j, y j ∈ (B.axis j).set := hy
      show ∀ j, y j ∈ Icc (a' j) (b' j)
      rw [Fin.forall_fin_two]; simp only [a', b', v07_point0, v07_point1, mem_Icc]
      have h0 := hy' 0; have h1 := hy' 1
      simp only [Cell.set, mem_Ico, hlen] at h0 h1
      rw [hcen 0, hcen 1]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]
    have hzbox : z ∈ box a' b' := by
      have hz' : ∀ j, z j ∈ (B.axis j).dilate 5 := hz
      show ∀ j, z j ∈ Icc (a' j) (b' j)
      rw [Fin.forall_fin_two]; simp only [a', b', v07_point0, v07_point1, mem_Icc]
      have h0 := hz' 0; have h1 := hz' 1
      simp only [Cell.dilate, mem_Ico, hlen] at h0 h1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]
    have hden : (b' 0 - a' 0) * (b' 1 - a' 1) = 25 * (s * s) := by
      simp only [a', b', v07_point0, v07_point1]; ring
    have hvol : volume B.set = ENNReal.ofReal (s * s) := k15oz_cube_vol B
    have hfin : ∫⁻ _ in B.set, ENNReal.ofReal lam ≠ ⊤ := by
      rw [setLIntegral_const, hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hBm := k15oz_cube_meas B
    have hw : 0 < s * s := mul_pos hs0 hs0
    have hkey : ENNReal.ofReal (lam * (s * s)) <
        ∫⁻ y in box a' b', ENNReal.ofReal |H (D y)| := by
      calc ENNReal.ofReal (lam * (s * s)) = ∫⁻ _ in B.set, ENNReal.ofReal lam := by
            rw [setLIntegral_const, hvol, ENNReal.ofReal_mul hlam.le]
        _ < ∫⁻ y in B.set, ENNReal.ofReal (realStrong g (D y)) := by
            refine setLIntegral_strict_mono hBm (by rw [hvol]; simp [hw])
              (ENNReal.measurable_ofReal.comp ((v07_realStrong_meas g).comp
                (k15c_aniso_meas _ _ _))) hfin (ae_of_all _ fun y hy => ?_)
            have h2 := hlev y (hB hy)
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam h2)).mpr h2
        _ ≤ ∫⁻ y in B.set, ENNReal.ofReal |H (D y)| := by
            refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
            rw [abs_of_nonneg (v07_env_nonneg f _)]
            exact hrs_env _
        _ ≤ ∫⁻ y in box a' b', ENNReal.ofReal |H (D y)| := lintegral_mono_set hBsub
    refine lt_of_lt_of_le ?_ (v07_avg_le (fun y ↦ H (D y)) a' b' hab' z hzbox)
    rw [hden]
    have hd0 : ENNReal.ofReal (25 * (s * s)) ≠ 0 := by simp; positivity
    have := ENNReal.div_lt_div_right hd0 ENNReal.ofReal_ne_top hkey
    rw [← ENNReal.ofReal_div_of_pos (by positivity)] at this
    have heq : lam * (s * s) / (25 * (s * s)) = lam / 25 := by field_simp
    rwa [heq] at this

lemma k15oz_coef_eq (FS : SchwartzMap Plane ℂ) (η : ℝ → ℂ) {S : Set ℝ} (hη : smoothCompact η S)
    (φ0 : SchwartzMap ℝ ℂ) (s τ : ℝ) (hs : 0 < s) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ))) FS (point x y)) φ0 =
      coeff (fun y ↦ horizontalConvolution
        (modulation τ (dilation s (𝓕⁻ (hη.2.1.toSchwartzMap (contDiff_infty.mpr hη.1)) :
          SchwartzMap ℝ ℂ)))
        (multiplierL2 (fun _ : Plane ↦ (1:ℂ)) (asL2 (FS : Plane → ℂ)) : Plane → ℂ) (point x y))
        φ0 := by
  have hηc : Continuous η := by simpa using (hη.1 0).continuous
  obtain ⟨BΦ, hBΦ⟩ := hηc.bounded_above_of_compact_support hη.2.1
  have hmm : Measurable (fun ζ ↦ η (s * (ζ - τ))) :=
    hηc.measurable.comp (measurable_const.mul (measurable_id.sub_const τ))
  rw [o02_coeff_hm FS φ0 _ hmm BΦ (fun ζ => hBΦ _) x,
    w08_T3 FS φ0 (fun _ ↦ (1:ℂ)) measurable_const (fun _ => by simp) _ (w08_K_int _ s hs τ) x]
  unfold w08T
  congr 1; funext q
  dsimp only
  rw [w08_fourier_K _ s hs, o02_fourier_PhiV hη]
  ring

lemma k15oz_coef_bd (FS : SchwartzMap Plane ℂ) (η : ℝ → ℂ) {S : Set ℝ} (hη : smoothCompact η S)
    (φ0 : SchwartzMap ℝ ℂ) (s τ : ℝ) :
    ∃ B, ∀ x, ‖coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ))) FS (point x y)) φ0‖
      ≤ B := by
  have hηc : Continuous η := by simpa using (hη.1 0).continuous
  obtain ⟨BΦ, hBΦ⟩ := hηc.bounded_above_of_compact_support hη.2.1
  have hmm : Measurable (fun ζ ↦ η (s * (ζ - τ))) :=
    hηc.measurable.comp (measurable_const.mul (measurable_id.sub_const τ))
  exact ⟨_, fun x => by
    rw [o02_coeff_hm FS φ0 _ hmm BΦ (fun ζ => hBΦ _) x]
    exact o02_w08T_bound φ0 _ (o02_H_int FS _ hmm BΦ (fun ζ => hBΦ _)) x⟩

lemma k15oz_mult_one (g : Lp ℂ 2 (volume : Measure Plane)) :
    multiplierL2 (fun _ : Plane ↦ (1:ℂ)) g = g := by
  unfold multiplierL2
  have e : (fun ξ ↦ (1:ℂ) * (Lp.fourierTransformₗᵢ Plane ℂ g) ξ) =
      ⇑(Lp.fourierTransformₗᵢ Plane ℂ g) := funext fun ξ => one_mul _
  rw [e]
  unfold asL2
  rw [dite_eq_left (Lp.memLp _), Lp.toLp_coeFn]
  simp

lemma k15oz_u_ae (FS : SchwartzMap Plane ℂ) :
    (multiplierL2 (fun _ : Plane ↦ (1:ℂ)) (asL2 (FS : Plane → ℂ)) : Plane → ℂ) =ᵐ[volume] FS := by
  rw [k15oz_mult_one]
  have hm : MemLp (FS : Plane → ℂ) 2 volume := FS.memLp 2
  unfold asL2
  rw [dite_eq_left hm]
  exact MemLp.coeFn_toLp _

lemma k15oz_freq {A sg c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    {p₁ : Tile} {σ : ℤ} (hP : GenPacketFamily A sg c a P φ) (hσ : σ ∈ Finset.Icc (-1:ℤ) 1)
    {p : Tile} (hp : p ∈ r10_acl P p₁ σ) :
    |lowerCenterS sg c p - p₁.omega.center| * p.I.length ≤ c + 2 ∧
    ∀ ξ, ξ + p₁.omega.center ∈ p.lowerS sg c → ξ ∈ reflSupport sg c p.I.length := by
  obtain ⟨⟨hsg, hc, _, _, hV, _⟩, _, _⟩ := hP
  obtain ⟨hpP, -, hoi⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hok, hog, _⟩ := hV p hpP
  obtain ⟨hσ1, hσ2⟩ := Finset.mem_Icc.mp hσ
  have hσ1' : (-1:ℝ) ≤ σ := by exact_mod_cast hσ1
  have hσ2' : (σ:ℝ) ≤ 1 := by exact_mod_cast hσ2
  set ω := p₁.omega.center with hω
  set s := p.I.length with hs
  set L := p.omega.length with hL
  have hs0 : 0 < s := pow2_pos _
  have hL0 : 0 < L := pow2_pos _
  have hLs : L * s = 1 := by
    simp only [hL, hs, Cell.length, pow2, hok, zpow_neg]
    exact inv_mul_cancel₀ (by positivity)
  have hdiv : ∀ t : ℝ, t / s = t * L := fun t => by
    rw [div_eq_iff hs0.ne', mul_assoc, hLs, mul_one]
  set J0 := cellAt 0 p.omega.k ω with hJ0
  have hmem : ω ∈ J0.set := f01_mem_cellAt 0 p.omega.k ω
  have hJ0l : J0.left = L * J0.index := o02_left_grid0 J0 rfl
  rw [Cell.set_eq, mem_Ico, hJ0l] at hmem
  have hJ0len : pow2 J0.k = L := rfl
  rw [hJ0len] at hmem
  have hidx : p.omega.index = J0.index + σ := by omega
  have hol : p.omega.left = L * ((J0.index : ℝ) + σ) := by
    rw [o02_left_grid0 _ hog, hidx]; push_cast; ring
  have hLσ1 : -L ≤ L * σ := by nlinarith
  have hLσ2 : L * σ ≤ L := by nlinarith
  have hcL : 0 ≤ c * L := by nlinarith
  constructor
  · have hx : |lowerCenterS sg c p - ω| ≤ (c + 2) * L := by
      unfold lowerCenterS Cell.center
      rw [hol, ← hs, hdiv]
      rcases hsg with h | h <;> subst h <;> rw [abs_le] <;> constructor <;> nlinarith
    calc |lowerCenterS sg c p - ω| * s ≤ (c + 2) * L * s := mul_le_mul_of_nonneg_right hx hs0.le
      _ = c + 2 := by rw [mul_assoc, hLs, mul_one]
  · intro ξ hξ
    simp only [Tile.lowerS, mem_ofPred_eq] at hξ
    rw [Cell.set_eq, mem_Ico, hol, ← hs, hdiv] at hξ
    have hlen : pow2 p.omega.k = L := rfl
    rw [hlen] at hξ
    show (c - 4) / s ≤ -(sg * ξ) ∧ -(sg * ξ) ≤ (c + 4) / s
    rw [hdiv, hdiv]
    rcases hsg with h | h <;> subst h <;> constructor <;> nlinarith

lemma k15oz_tile_inj {A sg c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    {p₁ : Tile} {σ : ℤ} (hP : GenPacketFamily A sg c a P φ)
    {p p' : Tile} (hp : p ∈ r10_acl P p₁ σ) (hp' : p' ∈ r10_acl P p₁ σ) (hI : p.I = p'.I) :
    p = p' := by
  obtain ⟨⟨_, _, _, _, hV, ⟨r, s, hrs⟩, _⟩, _, _⟩ := hP
  obtain ⟨hpm, -, hoi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpm', -, hoi'⟩ := Finset.mem_filter.mp hp'
  obtain ⟨_, hok, hog, _, hck, hcd, _⟩ := hV p hpm
  obtain ⟨_, hok', hog', _, hck', hcd', _⟩ := hV p' hpm'
  obtain ⟨_, hcg, hb⟩ := hrs p hpm
  obtain ⟨_, hcg', hb'⟩ := hrs p' hpm'
  have hk : p.omega.k = p'.omega.k := by rw [hok, hok', hI]
  have homega : p.omega = p'.omega := by
    refine o02_cell_ext hk ?_ (by rw [hog, hog'])
    rw [hk] at hoi; omega
  have hx : p.omega.center ∈ p.coarse.set := hcd (o02_center_mem_dilate _ 7 (by norm_num))
  have hx' : p.omega.center ∈ p'.coarse.set := by
    rw [homega]; exact hcd' (o02_center_mem_dilate _ 7 (by norm_num))
  have hcoarse : p.coarse = p'.coarse :=
    o02_cell_eq_of_mem (by rw [hck, hck', hI]) (by rw [hcg, hcg']) hx hx'
  have key : p.I = p'.I ∧ p.omega = p'.omega ∧ p.coarse = p'.coarse ∧ p.band = p'.band :=
    ⟨hI, homega, hcoarse, hb.trans hb'.symm⟩
  cases p; cases p'; simp only [Tile.mk.injEq]; exact key

/-- (Local moment for modes.) For a normalized mode symbol `η` the frozen local
`(m-1)`-st moment of the mode coefficient (frozen at `γ(c(ω_{p₁}))`) over an ancestor class has,
on every cell `J` of the scale of `I_{p₁}` (grid 0), a measurable bounded majorant with
`∫_J G ≤ (C m λ)^{2(m-1)} |J| |I_{p₁}|`. Proof: as `k15rc_o02`, with the generalized local
moment bound `k13_v18`; for the smooth mode multiplier the relevant local maximal function is
the strong maximal function of `|f_i|`, part of `exceptionalEnvelope f`. -/
theorem k15mc_o02 (A sg c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (hA : 0 < A)
    (hc : 512 ≤ c) :
    ∃ C > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (η : ℝ → ℂ) (p₁ : Tile) (σ : ℤ) (J : Cell)
      (m : ℕ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A sg c a P φ → smoothCompact η (Icc (-29) 29) →
    (∀ k ≤ 36, ∀ u, ‖iteratedDeriv k η u‖ ≤ 1) → p₁ ∈ P → σ ∈ Finset.Icc (-1:ℤ) 1 →
    J.k = p₁.I.k → J.grid = 0 → 2 ≤ m →
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∃ M, ∀ x, G x ≤ M) ∧
      (∀ x ∈ J.set, k15mc_G (k15mc_coef η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)))
        (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) P x p₁
        (γ p₁.omega.center) σ m ≤ G x) ∧
      (∫ x in J.set, G x) ≤ (C*m*lam)^(2*(m-1)) * J.length * p₁.I.length := by
  by_cases hsg : sg = 1 ∨ sg = -1
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro n f i ell lam P φ η p₁ σ J m _ _ hP
    exact absurd hP.1.1 hsg
  set A' := A * (1 + 2 * Real.pi * (c + 2)) ^ 40 with hA'
  have hc0 : 0 < c := (show (0 : ℝ) < 512 by norm_num).trans_le hc
  have hA'0 : 0 < A' := mul_pos hA (pow_pos (by positivity) _)
  set Mη : ℝ := 2 ^ 36 * (2 * k15ozBc) with hMη
  have hMη0 : 0 < Mη := by rw [hMη]; unfold k15ozBc; norm_num
  obtain ⟨Bb, hBb, hBes⟩ := k13v16_bessel2 A' sg c Mη hA'0 hc hMη0
  obtain ⟨C₁, hC₁, h15⟩ := local_packet_packing_and_moments (d := 2) (Or.inr rfl)
    (2 * A' * Mη) Bb (by positivity) hBb
  refine ⟨C₁ + 1, add_pos hC₁ zero_lt_one, ?_⟩
  intro n f i ell lam P φ η p₁ σ J m hlam hUf hP hη hder hp₁ hσ hJk hJg hm
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set F : Plane → ℂ := fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) with hF
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = F := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  set Pc := r10_acl P p₁ σ with hPc
  have hPcP : ∀ p ∈ Pc, p ∈ P := fun p hp => (Finset.mem_filter.mp hp).1
  have hPcsub : ∀ p ∈ Pc, p.I.set ⊆ p₁.I.set := fun p hp => (Finset.mem_filter.mp hp).2.1
  obtain ⟨rr, ss, hrs⟩ := hP.1.2.2.2.2.2.1
  have hgrid : ∀ p ∈ Pc, p.I.grid = p₁.I.grid := fun p hp => by
    rw [(hrs p (hPcP p hp)).1, (hrs p₁ hp₁).1]
  have h13 : ∀ p ∈ Pc, 13 ≤ p.I.k := fun p hp => (hP.1.2.2.2.2.1 p (hPcP p hp)).1
  -- the kernel of the mode symbol
  set ηS : SchwartzMap ℝ ℂ := hη.2.1.toSchwartzMap (contDiff_infty.mpr hη.1) with hηS
  set ηV : SchwartzMap ℝ ℂ := 𝓕⁻ ηS with hηV
  have hηVc : (ηV : ℝ → ℂ) = 𝓕⁻ η := SchwartzMap.fourierInv_coe ηS
  have hdec : ∀ t, ‖ηV t‖ ≤ Mη * (1 + |t|) ^ (-36:ℤ) ∧ ‖ηV t‖ ≤ Mη * (1 + |t|) ^ (-20:ℤ) ∧
      ‖deriv ηV t‖ ≤ Mη * (1 + |t|) ^ (-20:ℤ) := by
    intro t; rw [hηVc]; exact k15oz_decay η hη hder t
  set τ := γ p₁.omega.center with hτ
  set ω := p₁.omega.center with hω
  set u : Plane → ℂ := (multiplierL2 (fun _ : Plane ↦ (1:ℂ)) (asL2 (FS : Plane → ℂ)) :
    Plane → ℂ) with hu
  set u2 : Plane → ℂ := fun y => character (-(τ * y 0 + ω * y 1)) * u y with hu2
  set r0 := J.grid with hr0
  set rv := p₁.I.grid with hrv
  set rg : Fin 2 → Fin 3 := ![r0, rv] with hrg
  let tileOf : Cell → Tile := fun J' => if h : ∃ p ∈ Pc, p.I = J' then h.choose else p₁
  have htileOf : ∀ p ∈ Pc, tileOf p.I = p := by
    intro p hp
    have h : ∃ p' ∈ Pc, p'.I = p.I := ⟨p, hp, rfl⟩
    simp only [tileOf, dite_eq_left_of_eq_true (eq_true h)]
    exact k15oz_tile_inj hP h.choose_spec.1 hp h.choose_spec.2
  let ψ : Tile → SchwartzMap ℝ ℂ := fun p => o02Mod (-ω) (φ p)
  let φV : Cell → SchwartzMap ℝ ℂ := fun J' => ψ (tileOf J')
  have hφVp : ∀ p ∈ Pc, φV p.I = ψ p := fun p hp => by simp only [φV, htileOf p hp]
  let E : Cube 2 → Set Plane := fun Q => {z | z ∈ Q.set ∧ Active U' (z 0) (tileOf (Q.axis 1))}
  set B : ℕ := ⌈|J.left| + J.length⌉₊ + 2 with hB
  let sq : Tile × ℤ → Cube 2 := fun q => (SquareTile.mk ⟨q.1.I.k, q.2, r0⟩ q.1).square
  let R : Cube 2 := ⟨p₁.I.k, ![J.index, p₁.I.index], ![r0, rv]⟩
  have hR0 : R.axis 0 = J := by
    show (⟨p₁.I.k, J.index, J.grid⟩ : Cell) = J
    rw [← hJk]
  have hR1 : R.axis 1 = p₁.I := rfl
  have hRset : ∀ z : Plane, z ∈ R.set ↔ z 0 ∈ J.set ∧ z 1 ∈ p₁.I.set := by
    intro z
    show (∀ i, z i ∈ (R.axis i).set) ↔ _
    rw [Fin.forall_fin_two, hR0, hR1]
  have hRmem : ∀ x y, point x y ∈ R.set ↔ x ∈ J.set ∧ y ∈ p₁.I.set := by
    intro x y; rw [hRset, w08_point0, w08_point1]
  let P' : Finset (Cube 2) := ((Pc ×ˢ Finset.Icc (-(B:ℤ)) B).image sq).filter
    (fun Q => Q.set ⊆ R.set ∧ ∃ z ∈ Q.set, z ∉ U')
  have hP'mem : ∀ Q ∈ P', ∃ p ∈ Pc, ∃ n : ℤ, Q = sq (p, n) ∧ Q.set ⊆ R.set ∧
      ∃ z ∈ Q.set, z ∉ U' := by
    intro Q hQ
    obtain ⟨hQi, hQR, hQU⟩ := Finset.mem_filter.mp hQ
    obtain ⟨⟨p, n⟩, hpn, rfl⟩ := Finset.mem_image.mp hQi
    exact ⟨p, (Finset.mem_product.mp hpn).1, n, rfl, hQR, hQU⟩
  set K := packetKernel2 P' E ηV φV with hK
  -- hypotheses of the packing machine
  have h1 : ∀ Q ∈ P', Q.grid = rg ∧ E Q ⊆ Q.set := by
    intro Q hQ
    obtain ⟨p, hp, n, rfl, _⟩ := hP'mem Q hQ
    refine ⟨?_, fun z hz => hz.1⟩
    show ![r0, p.I.grid] = ![r0, rv]
    rw [hgrid p hp]
  have h2 : ∀ Q ∈ P', Adapted1 A' (Q.axis 1) 0 (φV (Q.axis 1)) ∧
      tsupport (fourier1 (φV (Q.axis 1))) ⊆ reflSupport sg c Q.side := by
    intro Q hQ
    obtain ⟨p, hp, n, rfl, _⟩ := hP'mem Q hQ
    show Adapted1 A' p.I 0 (φV p.I) ∧
      tsupport (fourier1 (φV p.I)) ⊆ reflSupport sg c p.I.length
    rw [hφVp p hp]
    obtain ⟨hfa, hfb⟩ := k15oz_freq hP hσ hp
    have hφp := hP.2.2 p (hPcP p hp)
    refine ⟨o02_adapted_mod A (c + 2) p.I (lowerCenterS sg c p) ω (φ p) (ψ p) hφp.1
      (fun y => o02Mod_apply _ _ y) hfa hA.le, ?_⟩
    have hF' : fourier1 (ψ p : ℝ → ℂ) = fourier1 (φ p : ℝ → ℂ) ∘ (Homeomorph.addRight ω) := by
      funext ξ
      rw [o02_fourier_mod (-ω) (φ p) (ψ p) (fun y => o02Mod_apply _ _ y) ξ]
      simp [sub_neg_eq_add]
    rw [hF', tsupport_comp_eq_preimage]
    intro ξ hξ
    exact hfb ξ (hφp.2 hξ)
  have hOG : OneGrid P' := ⟨rg, fun Q hQ => (h1 Q hQ).1⟩
  have hKb : KernelBounds K (2 * A' * Mη) := by
    refine ⟨hOG, fun Q hQ z hz => ?_⟩
    exact v16_kernel_bounds A' Mη hA'0 hMη0 ηV (fun t => ⟨(hdec t).2.1, (hdec t).2.2⟩) Q
      (φV (Q.axis 1)) (h2 Q hQ).1 z ((h1 Q hQ).2 hz)
  have hKB : KernelBessel K Bb := hBes ηV (fun t => (hdec t).1) P' E φV hOG
    (fun Q hQ => (h1 Q hQ).2) h2
  have huae := k15oz_u_ae FS
  have huL2 : MemLp u 2 volume := (FS.memLp 2).ae_eq huae.symm
  have hu2m : MemLp u2 2 volume := by
    refine huL2.of_le ((continuous_character.comp (by fun_prop)).aestronglyMeasurable.mul
      huL2.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    simp only [u2, norm_mul, norm_character, one_mul, le_refl]
  set V : Plane → ℝ := fun z ↦ ‖f i (anisoDilation e₀ e₁ (-ell) z)‖ with hV
  have hVloc : LocallyIntegrable V volume := by
    have : Continuous V := by
      rw [hV]
      have := FS.continuous.norm
      rwa [hFSeq] at this
    exact this.locallyIntegrable
  have hdom : ∀ᵐ y ∂volume, ‖u2 y‖ ≤ V y := by
    filter_upwards [huae] with y hy
    simp only [u2, norm_mul, norm_character, one_mul, hV]
    rw [show u y = FS y from hy, hFSeq]
  obtain ⟨hlevU, hbadU⟩ := k15oz_env f i e₀ e₁ ell lam hlam
  have hfin : volume {x | ENNReal.ofReal lam < cubeMaximal V x} < ∞ := by
    refine (measure_mono hlevU).trans_lt ?_
    show volume {u | anisoDilation e₀ e₁ (-ell) u ∈ exceptionalSet (exceptionalEnvelope f) lam} < ∞
    rw [k15c_vol_resc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUf
  have hbad : ∀ Q ∈ P', ∀ B' ∈ maximalBadCubes rg
      {x | ENNReal.ofReal lam < cubeMaximal V x}, ¬ Q.set ⊆ B'.dilate 5 := by
    intro Q hQ B' hB' hsub'
    obtain ⟨_, _, _, _, _, z, hzQ, hzU⟩ := hP'mem Q hQ
    exact hzU (hbadU B' hB'.2.1 (hsub' hzQ))
  have hmain := (h15 K rg u2 V lam hKb hKB (fun Q hQ => (h1 Q hQ).1) hu2m hVloc hdom hlam
    hfin hbad).2 R (m - 1)
  have hkerval : ∀ p ∈ Pc, ∀ n : ℤ, ∀ z' : Plane,
      ‖∫ y', K.kernel (sq (p, n)) z' y' * u2 y'‖ =
        p.I.length ^ (-(1/2 : ℝ)) * ‖k15mc_coef η φ F (z' 0) τ p‖ := by
    intro p hp n z'
    have hnorm := packet_kernel_norm P' E ηV φV p r0 n (φ p) ω τ u huL2 (hφVp p hp) z'
    have hrc : k15mc_coef η φ F (z' 0) τ p = coeff (fun y ↦ horizontalConvolution
        (modulation τ (dilation p.I.length ηV)) u (point (z' 0) y)) (φ p) := by
      unfold k15mc_coef
      rw [← hFSeq]
      exact k15oz_coef_eq FS η hη (φ p) p.I.length τ (pow2_pos _) (z' 0)
    rw [← hrc] at hnorm
    exact hnorm
  have hbound : ∀ p ∈ Pc, ∃ Bp, ∀ x, ‖k15mc_coef η φ F x τ p‖ ≤ Bp := by
    intro p _
    obtain ⟨Bp, hBp⟩ := k15oz_coef_bd FS η hη (φ p) p.I.length τ
    refine ⟨Bp, fun x ↦ ?_⟩
    unfold k15mc_coef
    rw [← hFSeq]
    exact hBp x
  exact local_packet_moment_majorant Pc U' J p₁ hJk hPcsub h13
    (fun p hp p' hp' h ↦ k15oz_tile_inj hP hp hp' h) tileOf htileOf K u2 (fun p x ↦ k15mc_coef η φ F x τ p)
    (fun _ ↦ rfl) hkerval hbound C₁ lam hC₁ m hm hmain

/-- The remainder polynomial count for the decoupling mode `m`, after normalization by
`d_m = (1+|m|)^{-10}`, uniformly in `m`:
tile-disjoint selected active two-trees of mode-`m` energy `> (t d_m / 2)²|I_q|` have integrated
top count `≤ C t^{-2}‖F‖²` and `≤ Cr t^{-2}‖F‖²(λ/t)^{2(r-1)}`.
Same proof as `k15e2_rem_count` for the normalized multiplier `η̃_m = η_m (1+|m|)^{10}/C₁₀`
(supported in `[-29,29]`, derivatives up to order 10 bounded by 1 by `k15uDec`), with the mode
envelope `k15e2_env5x` in place of `k15e2_env4x`; the local moment for a smooth
mode multiplier is controlled by the strong maximal function of `|f_i|`, which is part of
`exceptionalEnvelope`. Constants depend only on these bounds, hence not on `m`. -/
theorem k15e2_mode_count (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (η : ℤ → ℝ → ℂ) (hA : 0 < A) (hγ : OrientedCurve σ γ)
    (_he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (_hc' : c < 2048)
    (hη : k15uDec Φ η) (r : ℕ) (hr : 2 ≤ r) :
    ∃ C Cr : ℝ, 0 < C ∧ 0 < Cr ∧
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (m : ℤ) (t : ℝ)
      (T : ℝ → List (Top × Finset Tile)),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A σ c a P φ → 0 < t →
    Measurable (fun x ↦ coverCost (T x)) →
    (∀ x, (T x).Pairwise (fun a b ↦ Disjoint a.2 b.2)) →
    (∀ᵐ x ∂volume, ∀ q ∈ T x, q.2 ⊆ P.filter (fun p ↦ Active
        (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p) ∧
      IsTwoTree q.2 q.1 ∧
      ((t * (1 + |m| : ℝ) ^ (-10:ℤ)) / 2) ^ 2 * q.1.I.length < ∑ p ∈ q.2,
        ‖modeCoeff η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) m (γ q.1.freq) p x‖ ^ 2) →
    (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal
        (C * t ^ (-2:ℤ) * l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u))) ∧
      (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal
        (Cr * t ^ (-2:ℤ) * l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) *
          (lam / t) ^ (2 * (r - 1))) := by
  obtain ⟨C5, hC5, hE5⟩ := k15e2_env5x A 1
  obtain ⟨C7, hC7, h7⟩ := k15mc_freeze A σ c a γ e₀ e₁ hA
  obtain ⟨C2, hC2, h2⟩ := k15mc_o02 A σ c a γ e₀ e₁ hA hc
  choose Cd hCd hCdb using fun k : ℕ ↦ hη.2.1 k 10
  set Cm : ℝ := ∑ k ∈ Finset.range 37, Cd k with hCm
  have hCm0 : 0 < Cm := Finset.sum_pos (fun k _ ↦ hCd k) ⟨0, by simp⟩
  have hCdle : ∀ k ≤ 36, Cd k ≤ Cm := fun k hk ↦
    Finset.single_le_sum (f := Cd) (fun j _ ↦ (hCd j).le) (Finset.mem_range.2 (by omega))
  have hKpos : 0 < (4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2) :=
    mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / (|((0:ℤ):ℝ)| + 1)^2)
      (w04c_b09_summable_int.le_tsum 0 (fun _ _ ↦ by positivity)))
  set KB : ℝ := 2^10 * (4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2) * C5 with hKB
  have hKB0 : 0 < KB := by positivity
  set Crm : ℝ := 4^r * 3^r * r * 12^(r-1) * 3 * ((C7*r)^(2*(r-1)) + (C2*r)^(2*(r-1))) * KB
    with hCrm
  have hCrm0 : 0 < Crm := by positivity
  refine ⟨4 * KB * Cm ^ 2, Crm * Cm ^ 2 * Cm ^ (2 * (r - 1)), by positivity, by positivity, ?_⟩
  intro n f i ell lam P φ m t T hlam hUf hP ht _hTm hdisj hT
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set F : Plane → ℂ := fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) with hF
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = F := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  -- the normalized symbol
  have hu1 : (1:ℝ) ≤ 1 + |(m:ℝ)| := by have := abs_nonneg (m:ℝ); linarith
  have hu0 : (0:ℝ) < 1 + |(m:ℝ)| := by linarith
  set cc : ℝ := (1 + |(m:ℝ)|) ^ 10 / Cm with hcc
  have hcc0 : 0 < cc := by positivity
  set ηt : ℝ → ℂ := fun v ↦ (cc : ℂ) * η m v with hηt
  have hsc : smoothCompact ηt (Icc (-29) 29) := by
    refine ⟨fun k ↦ contDiff_const.mul ((hη.1 m).1 k), (hη.1 m).2.1.mul_left, ?_⟩
    have h2 := (hη.1 m).2.2
    norm_num at h2
    exact (tsupport_mul_subset_right (f := fun _ : ℝ ↦ (cc : ℂ)) (g := η m)).trans h2
  have hder : ∀ k ≤ 36, ∀ v, ‖iteratedDeriv k ηt v‖ ≤ 1 := by
    intro k hk v
    rw [hηt, iteratedDeriv_const_mul _ (((hη.1 m).1 k).contDiffAt), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hcc0.le]
    have hb := hCdb k m v
    calc cc * ‖iteratedDeriv k (η m) v‖
        ≤ cc * (Cd k * (1 + |(m:ℝ)|) ^ (-((10:ℕ):ℤ))) :=
          mul_le_mul_of_nonneg_left hb hcc0.le
      _ = Cd k / Cm := by
          rw [hcc, zpow_neg, zpow_natCast]; field_simp
      _ ≤ 1 := (div_le_one hCm0).2 (hCdle k hk)
  have hder10 : ∀ k ≤ 10, ∀ v, ‖iteratedDeriv k ηt v‖ ≤ 1 := fun k hk ↦ hder k (by omega)
  set b : ℝ → ℝ → Tile → ℂ := fun x τ p ↦ k15mc_coef ηt φ F x τ p with hb
  have hrel : ∀ x τ p, b x τ p = (cc : ℂ) * modeCoeff η φ F m τ p x := by
    intro x τ p
    simp only [hb, k15mc_coef]
    unfold modeCoeff
    simp only [hηt]
    simp_rw [k15e2_hm_smul]
    exact k15e2_coeff_smul _ _ _
  -- the envelope (`k15e2_env5x` at every frequency of `3ω_p`, cell form)
  obtain ⟨G, hG0, hGi, hGpt, hGsum⟩ := hE5 σ c a γ P φ FS ηt hγ hP hsc hder10
  obtain ⟨B, hB0, hBpt, hBS⟩ := k14g_toB P G C5 (l2Sq FS) 0
    (fun p x _ ↦ ∫ y, G p y * (1 / (p.I.length * (1 + |x - y| / p.I.length)^10)))
    hG0 hGi (fun p _ x ξ _ ↦ le_rfl) hGsum
  have hBx : ∀ x, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
      ‖b x (γ ξ) p‖^2 ≤ B (cellAt 0 p.I.k x) p := by
    intro x p hp ξ hξ
    have hv := hP.1.2.2.2.2.1 p hp
    have hL : 0 < p.omega.length := pow2_pos _
    have hcs : p.omega.center ∈ p.omega.set := by
      show p.omega.left + p.omega.length / 2 ∈ Ico p.omega.left (p.omega.left + p.omega.length)
      exact ⟨by linarith, by linarith⟩
    have hcm : p.omega.center ∈ p.omega.dilate 3 ∩ Icc 1 4 :=
      ⟨k14g_center_dilate3 _, hv.2.2.2.1 hcs⟩
    have h1 := hGpt p hp x ξ hξ
    rw [hFSeq] at h1
    exact h1.trans (hBpt p hp (cellAt 0 p.I.k x) rfl rfl x (f01_mem_cellAt 0 p.I.k x) _ hcm)
  have hBsum : ∀ S : Finset (Cell × Tile), (∀ z ∈ S, z.2 ∈ P ∧ z.1.k = z.2.I.k ∧ z.1.grid = 0) →
      (∑ z ∈ S, z.1.length * B z.1 z.2) ≤ KB * l2Sq F := by
    intro S hS
    have := hBS S hS
    rwa [hFSeq] at this
  -- the selected trees in machine form
  have hu : (1 + |m| : ℝ) = 1 + |(m:ℝ)| := by push_cast; ring
  have hkey : (t / Cm / 2) ^ 2 = cc ^ 2 * ((t * (1 + |m| : ℝ) ^ (-10:ℤ)) / 2) ^ 2 := by
    rw [hu, hcc, zpow_neg]; field_simp
  have hTb : ∀ᵐ x ∂volume, ∀ q ∈ T x, q.2 ⊆ P ∧ IsTwoTree q.2 q.1 ∧
      (∀ p ∈ q.2, Active U' x p) ∧
      (t / Cm / 2) ^ 2 * q.1.I.length < ∑ p ∈ q.2, ‖b x (γ q.1.freq) p‖^2 := by
    filter_upwards [hT] with x hx q hq
    obtain ⟨hq1, hq2, hq3⟩ := hx q hq
    refine ⟨fun p hp ↦ (Finset.mem_filter.1 (hq1 hp)).1, hq2,
      fun p hp ↦ (Finset.mem_filter.1 (hq1 hp)).2, ?_⟩
    simp_rw [hrel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcc0.le, mul_pow]
    rw [← Finset.mul_sum, hkey, mul_assoc]
    exact mul_lt_mul_of_pos_left hq3 (by positivity)
  obtain ⟨rg, s, hrs⟩ := hP.1.2.2.2.2.2.1
  have hM := k15mc_machine σ c γ hγ P hP.1.2.2.2.2.1 rg (fun p hp ↦ (hrs p hp).1) b U'
    (l2Sq F) KB C7 C2 lam (t / Cm) r hr hC7 hC2 hlam (by positivity) B hB0 hBx hBsum
    (fun p₁ hp₁ σ' hσ' ↦ h7 n f i ell lam P φ ηt p₁ σ' r hlam hUf hP hsc (fun k hk ↦ hder k (by omega)) hp₁ hσ' hr)
    (fun p₁ hp₁ σ' hσ' nn ↦ h2 n f i ell lam P φ ηt p₁ σ' ⟨p₁.I.k, nn, 0⟩ r hlam hUf hP hsc
      hder hp₁ hσ' rfl rfl hr)
    T hdisj hTb
  have he2 : (t / Cm) ^ (-2:ℤ) = Cm ^ 2 * t ^ (-2:ℤ) := by
    rw [zpow_neg, zpow_neg, zpow_two, zpow_two]; field_simp
  have hle : lam / (t / Cm) = Cm * (lam / t) := by field_simp
  rw [he2, hle, mul_pow] at hM
  refine ⟨hM.1.trans (le_of_eq ?_), hM.2.trans (le_of_eq ?_)⟩
  · congr 1; ring
  · congr 1; ring

/-! ## 2. Cover algebra -/

lemma k15e2_cover_nil : k15eCover (fun _ ↦ ([] : List (Top × Finset Tile))) 0 := by
  have hr : removedBy ([] : List (Top × Finset Tile)) = ∅ := rfl
  have hc : coverCost ([] : List (Top × Finset Tile)) = 0 := rfl
  refine ⟨fun x ↦ ⟨fun t ht ↦ by simp at ht, fun p hp ↦ ?_⟩, fun p ↦ ?_, ?_, ?_, ?_⟩
  · rw [hr] at hp; simp at hp
  · simp only [hr, Finset.notMem_empty]; exact MeasurableSet.const _
  · simp only [hc]; exact measurable_const
  · simp only [hc]; exact integrable_zero _ _ _
  · simp only [hc, integral_zero, le_refl]

lemma k15e2_cover_mono {t : ℝ → List (Top × Finset Tile)} {B B' : ℝ} (h : k15eCover t B)
    (hB : B ≤ B') : k15eCover t B' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hB⟩

lemma k15e2_mem_append {L1 L2 : List (Top × Finset Tile)} {p : Tile} :
    p ∈ removedBy (L1 ++ L2) ↔ p ∈ removedBy L1 ∨ p ∈ removedBy L2 := by
  simp only [f08_mem_removedBy, List.mem_append]
  constructor
  · rintro ⟨t, (ht | ht), hp⟩
    · exact Or.inl ⟨t, ht, hp⟩
    · exact Or.inr ⟨t, ht, hp⟩
  · rintro (⟨t, ht, hp⟩ | ⟨t, ht, hp⟩)
    · exact ⟨t, Or.inl ht, hp⟩
    · exact ⟨t, Or.inr ht, hp⟩

lemma k15e2_mem_flat {g : ℤ → List (Top × Finset Tile)} {ns : List ℤ} {p : Tile} :
    p ∈ removedBy (ns.flatMap g) ↔ ∃ m ∈ ns, p ∈ removedBy (g m) := by
  simp only [f08_mem_removedBy, List.mem_flatMap]
  constructor
  · rintro ⟨t, ⟨m, hm, ht⟩, hp⟩; exact ⟨m, hm, t, ht, hp⟩
  · rintro ⟨m, hm, t, ht, hp⟩; exact ⟨t, ⟨m, hm, ht⟩, hp⟩

lemma k15e2_cover_append {t1 t2 : ℝ → List (Top × Finset Tile)} {B1 B2 B1' B2' : ℝ}
    (h1 : k15eCover t1 B1) (h1' : (∫ x, coverCost (t1 x)) ≤ B1')
    (h2 : k15eCover t2 B2) (h2' : (∫ x, coverCost (t2 x)) ≤ B2') :
    k15eCover (fun x ↦ t1 x ++ t2 x) (B1 + B2) ∧
      (∫ x, coverCost (t1 x ++ t2 x)) ≤ B1' + B2' := by
  obtain ⟨c1, m1, cm1, ci1, cb1⟩ := h1
  obtain ⟨c2, m2, cm2, ci2, cb2⟩ := h2
  have hcost : (fun x ↦ coverCost (t1 x ++ t2 x)) =
      fun x ↦ coverCost (t1 x) + coverCost (t2 x) := by
    funext x; exact f08_coverCost_append _ _
  refine ⟨⟨fun x ↦ ⟨fun t ht ↦ ?_, fun p hp ↦ (f08_mem_removedBy p _).1 hp⟩, fun p ↦ ?_,
    ?_, ?_, ?_⟩, ?_⟩
  · rcases List.mem_append.1 ht with ht | ht
    · exact (c1 x).1 t ht
    · exact (c2 x).1 t ht
  · have : {x | p ∈ removedBy (t1 x ++ t2 x)} =
        {x | p ∈ removedBy (t1 x)} ∪ {x | p ∈ removedBy (t2 x)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact k15e2_mem_append
    rw [this]; exact (m1 p).union (m2 p)
  · rw [hcost]; exact cm1.add cm2
  · rw [hcost]; exact ci1.add ci2
  · rw [hcost, integral_add ci1 ci2]; exact add_le_add cb1 cb2
  · rw [hcost, integral_add ci1 ci2]; exact add_le_add h1' h2'

lemma k15e2_cover_flat (T : ℤ → ℝ → List (Top × Finset Tile)) (B B' : ℤ → ℝ) :
    ∀ ns : List ℤ, (∀ m ∈ ns, k15eCover (T m) (B m) ∧ (∫ x, coverCost (T m x)) ≤ B' m) →
    k15eCover (fun x ↦ ns.flatMap (fun m ↦ T m x)) (ns.map B).sum ∧
      (∫ x, coverCost (ns.flatMap (fun m ↦ T m x))) ≤ (ns.map B').sum
  | [], _ => by
    refine ⟨?_, ?_⟩
    · simpa using k15e2_cover_nil
    · simp [coverCost]
  | m :: ns, h => by
    have ih := k15e2_cover_flat T B B' ns (fun m' hm' ↦ h m' (List.mem_cons_of_mem _ hm'))
    have hm := h m List.mem_cons_self
    have := k15e2_cover_append hm.1 hm.2 ih.1 ih.2
    simpa only [List.flatMap_cons, List.map_cons, List.sum_cons] using this

/-! ## 3. Energy algebra -/

lemma k15e2_energy_mono {S S' : Finset Tile} {b : ℝ → Tile → ℂ} {e : ℝ} (h : S' ⊆ S)
    (hS : k15eEnergy S b e) : k15eEnergy S' b e := by
  intro J ξ
  refine le_trans ?_ (hS J ξ)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
    (fun _ _ _ ↦ by positivity)

lemma k15e2_energy_of_unif {S : Finset Tile} {b : ℝ → Tile → ℂ} {K e : ℝ}
    (hS1 : ∀ p ∈ S, 1 ≤ p.I.length)
    (hb : ∀ p ∈ S, ∀ ξ, ξ ∈ p.omega.dilate 3 → ‖b ξ p‖ ^ 2 ≤ K)
    (he : S.card * K ≤ e ^ 2) : k15eEnergy S b e := by
  intro J ξ
  set T := S.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3) with hT
  rcases T.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, Finset.sum_empty]
    exact mul_nonneg (sq_nonneg e) (pow2_pos J.k).le
  · obtain ⟨hpS, hpJ, hξ⟩ := Finset.mem_filter.1 hp
    have hJ : 1 ≤ J.length := (hS1 p hpS).trans (r07_len_le _ _ hpJ)
    have hK : 0 ≤ K := (sq_nonneg _).trans (hb p hpS ξ hξ)
    calc ∑ q ∈ T, ‖b ξ q‖ ^ 2 ≤ ∑ q ∈ T, K := by
          refine Finset.sum_le_sum (fun q hq ↦ ?_)
          obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hq
          exact hb q h1 ξ h3
      _ = T.card * K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S.card * K := by
          refine mul_le_mul_of_nonneg_right ?_ hK
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ e ^ 2 := he
      _ ≤ e ^ 2 * J.length := le_mul_of_one_le_right (sq_nonneg e) hJ

lemma k15e2_one_le (m : ℤ) : (1:ℝ) ≤ 1 + |m| := by
  have : (0:ℝ) ≤ ((|m| : ℤ) : ℝ) := by positivity
  push_cast at this ⊢; linarith

/-- The arithmetic behind the mode tails: `A u^{-20} ≤ E u^{-6}` when `A ≤ E u`, `u ≥ 1`. -/
lemma k15e2_pow_ineq (A E u : ℝ) (hA : 0 ≤ A) (hu : 1 ≤ u) (h : A ≤ E * u) :
    A * (u ^ (-10:ℤ)) ^ 2 ≤ E * (u ^ (-3:ℤ)) ^ 2 := by
  have hu0 : 0 < u := by linarith
  set v := u⁻¹ with hv
  have hv0 : 0 < v := inv_pos.2 hu0
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ hu
  have e10 : u ^ (-10:ℤ) = v ^ 10 := by rw [hv, zpow_neg, inv_pow, zpow_ofNat]
  have e3 : u ^ (-3:ℤ) = v ^ 3 := by rw [hv, zpow_neg, inv_pow, zpow_ofNat]
  rw [e10, e3]
  have hAv : A * v ≤ E := by
    have : A * v ≤ E * u * v := mul_le_mul_of_nonneg_right h hv0.le
    rwa [mul_assoc, hv, mul_inv_cancel₀ hu0.ne', mul_one] at this
  have hE : 0 ≤ E := (mul_nonneg hA hv0.le).trans hAv
  have h19 : v ^ 19 ≤ v ^ 6 := pow_le_pow_of_le_one hv0.le hv1 (by norm_num)
  calc A * (v ^ 10) ^ 2 = (A * v) * v ^ 19 := by ring
    _ ≤ E * v ^ 19 := mul_le_mul_of_nonneg_right hAv (by positivity)
    _ ≤ E * v ^ 6 := mul_le_mul_of_nonneg_left h19 hE
    _ = E * (v ^ 3) ^ 2 := by ring

lemma k15e2_mode_en {S : Finset Tile} {b : ℝ → Tile → ℂ} {Cu L e : ℝ} {m : ℤ}
    (hS1 : ∀ p ∈ S, 1 ≤ p.I.length)
    (hb : ∀ p ∈ S, ∀ ξ, ξ ∈ p.omega.dilate 3 →
      ‖b ξ p‖ ^ 2 ≤ Cu * ((1 + |m| : ℝ) ^ (-10:ℤ)) ^ 2 * L)
    (hCL : 0 ≤ Cu * L) (h : S.card * (Cu * L) ≤ e ^ 2 * (1 + |m| : ℝ)) :
    k15eEnergy S b (e * (1 + |m| : ℝ) ^ (-3:ℤ)) := by
  refine k15e2_energy_of_unif hS1 hb ?_
  have := k15e2_pow_ineq (S.card * (Cu * L)) (e ^ 2) (1 + |m| : ℝ) (by positivity)
    (k15e2_one_le m) h
  calc (S.card : ℝ) * (Cu * ((1 + |m| : ℝ) ^ (-10:ℤ)) ^ 2 * L)
      = S.card * (Cu * L) * ((1 + |m| : ℝ) ^ (-10:ℤ)) ^ 2 := by ring
    _ ≤ e ^ 2 * ((1 + |m| : ℝ) ^ (-3:ℤ)) ^ 2 := this
    _ = (e * (1 + |m| : ℝ) ^ (-3:ℤ)) ^ 2 := by ring

lemma k15e2_pow2_big (A : ℝ) : ∃ K : ℤ, ∀ k, K ≤ k → A ≤ (pow2 k) ^ 2 := by
  refine ⟨(⌈A⌉₊ : ℤ), fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
  have hn : ⌈A⌉₊ ≤ n := by exact_mod_cast hk
  have h1 : pow2 (n : ℤ) = (2:ℝ) ^ n := by unfold pow2; exact zpow_natCast _ _
  have h2 : (n : ℝ) ≤ (2:ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (1:ℝ) ≤ (2:ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [h1]
  calc A ≤ ⌈A⌉₊ := Nat.le_ceil A
    _ ≤ n := by exact_mod_cast hn
    _ ≤ (2:ℝ) ^ n := h2
    _ ≤ ((2:ℝ) ^ n) ^ 2 := by nlinarith

/-- `(2+|n|)(1+|n|)^{-3} ≤ 2(1+|n|)^{-2}`. -/
lemma k15e2_weight (n : ℤ) :
    (2 + |n| : ℝ) * (1 + |n| : ℝ) ^ (-3:ℤ) ≤ 2 * (1 + |n| : ℝ) ^ (-2:ℤ) := by
  have hu := k15e2_one_le n
  have hu0 : (0:ℝ) < 1 + |n| := by linarith
  have e : (1 + |n| : ℝ) * (1 + |n| : ℝ) ^ (-3:ℤ) = (1 + |n| : ℝ) ^ (-2:ℤ) := by
    rw [← zpow_one_add₀ hu0.ne']; norm_num
  have h2 : (2 + |n| : ℝ) ≤ 2 * (1 + |n| : ℝ) := by push_cast at hu ⊢; linarith
  calc (2 + |n| : ℝ) * (1 + |n| : ℝ) ^ (-3:ℤ) ≤ 2 * (1 + |n| : ℝ) * (1 + |n| : ℝ) ^ (-3:ℤ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * (1 + |n| : ℝ) ^ (-2:ℤ) := by rw [mul_assoc, e]

/-- The normalized mode threshold `t = 2^j (1+|m|)^7`: count factors. -/
lemma k15e2_tcount (s u lam : ℝ) (k : ℕ) (hs : 0 < s) (hu : 1 ≤ u) (hlam : 0 ≤ lam) :
    (s * u ^ (7:ℤ)) ^ (-2:ℤ) ≤ s ^ (-2:ℤ) * u ^ (-2:ℤ) ∧
      (lam / (s * u ^ (7:ℤ))) ^ k ≤ (lam / s) ^ k := by
  have hu0 : 0 < u := by linarith
  have h7 : 1 ≤ u ^ (7:ℤ) := one_le_zpow₀ hu (by norm_num)
  constructor
  · rw [mul_zpow, ← zpow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact zpow_le_zpow_right₀ hu (by norm_num)
  · refine pow_le_pow_left₀ (by positivity) ?_ k
    refine div_le_div_of_nonneg_left hlam hs ?_
    nlinarith

/-! ## Greedy selection (one threshold, measurable output): least violating rational candidate -/

/-- The candidate tree of top `(J, q)` inside `R`. -/
def k15e2Tree (R : Finset Tile) (c : Cell × ℚ) : Finset Tile :=
  R.filter (fun p ↦ p.I.set ⊆ c.1.set ∧ ((c.2 : ℚ) : ℝ) ∈ p.omega.dilate 3)

/-- The candidate `(J, q)` violates the energy threshold `e` in `R`. -/
def k15e2Viol (b : ℝ → Tile → ℂ) (e : ℝ) (R : Finset Tile) (c : Cell × ℚ) : Prop :=
  e ^ 2 * c.1.length < ∑ p ∈ k15e2Tree R c, ‖b ((c.2 : ℚ) : ℝ) p‖ ^ 2

/-- Removing the tree of candidate `g n` and recording its top. -/
def k15e2Res (g : ℕ → Cell × ℚ) (w : Finset Tile × List (Top × Finset Tile)) (n : ℕ) :
    Finset Tile × List (Top × Finset Tile) :=
  (w.1 \ k15e2Tree w.1 (g n),
    w.2 ++ [(⟨(g n).1, (((g n).2 : ℚ) : ℝ)⟩, k15e2Tree w.1 (g n))])

/-- One greedy step: remove the tree of the least violating candidate, if any. -/
def k15e2Step (g : ℕ → Cell × ℚ) (b : ℝ → Tile → ℂ) (e : ℝ)
    (w : Finset Tile × List (Top × Finset Tile)) : Finset Tile × List (Top × Finset Tile) :=
  if h : ∃ n, k15e2Viol b e w.1 (g n) then k15e2Res g w (Nat.find h) else w

/-- The greedy state after `k` steps. -/
def k15e2St (g : ℕ → Cell × ℚ) (b : ℝ → Tile → ℂ) (e : ℝ) (R0 : Finset Tile) :
    ℕ → Finset Tile × List (Top × Finset Tile)
  | 0 => (R0, [])
  | k + 1 => k15e2Step g b e (k15e2St g b e R0 k)

/-- The greedy invariant. -/
def k15e2Inv (b : ℝ → Tile → ℂ) (e : ℝ) (R0 : Finset Tile)
    (w : Finset Tile × List (Top × Finset Tile)) : Prop :=
  (∀ p, p ∈ w.1 ↔ p ∈ R0 ∧ p ∉ removedBy w.2) ∧
  (∀ t ∈ w.2, t.2 ⊆ R0 ∧ (∀ p ∈ t.2, p.I.set ⊆ t.1.I.set ∧ t.1.freq ∈ p.omega.dilate 3) ∧
    e ^ 2 * t.1.I.length < ∑ p ∈ t.2, ‖b t.1.freq p‖ ^ 2) ∧
  w.2.Pairwise (fun a b ↦ Disjoint a.2 b.2)

lemma k15e2_mem_single {t : Top × Finset Tile} {p : Tile} :
    p ∈ removedBy [t] ↔ p ∈ t.2 := by
  rw [f08_mem_removedBy]; simp

lemma k15e2_inv_res (g : ℕ → Cell × ℚ) (b : ℝ → Tile → ℂ) (e : ℝ) (R0 : Finset Tile)
    (w : Finset Tile × List (Top × Finset Tile)) (n : ℕ) (hw : k15e2Inv b e R0 w)
    (hv : k15e2Viol b e w.1 (g n)) : k15e2Inv b e R0 (k15e2Res g w n) := by
  obtain ⟨h1, h2, h3⟩ := hw
  set T := k15e2Tree w.1 (g n) with hT
  have hTw : T ⊆ w.1 := Finset.filter_subset _ _
  refine ⟨fun p ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [k15e2Res, Finset.mem_sdiff, k15e2_mem_append, k15e2_mem_single]
    rw [h1 p]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      exact ⟨hp1, fun h ↦ h.elim hp2 hp3⟩
    · rintro ⟨hp1, hp2⟩
      exact ⟨⟨hp1, fun h ↦ hp2 (Or.inl h)⟩, fun h ↦ hp2 (Or.inr h)⟩
  · simp only [k15e2Res, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact h2 t ht
    · refine ⟨fun p hp ↦ ((h1 p).1 (hTw hp)).1, fun p hp ↦ ?_, hv⟩
      obtain ⟨-, hpJ, hpq⟩ := Finset.mem_filter.1 hp
      exact ⟨hpJ, hpq⟩
  · simp only [k15e2Res]
    refine List.pairwise_append.2 ⟨h3, List.pairwise_singleton _ _, fun a ha c hc ↦ ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    refine Finset.disjoint_left.2 (fun p hpa hpT ↦ ?_)
    have hrem : p ∈ removedBy w.2 := (f08_mem_removedBy p _).2 ⟨a, ha, hpa⟩
    exact ((h1 p).1 (hTw hpT)).2 hrem

lemma k15e2_inv_st (g : ℕ → Cell × ℚ) (b : ℝ → Tile → ℂ) (e : ℝ) (R0 : Finset Tile) :
    ∀ k, k15e2Inv b e R0 (k15e2St g b e R0 k)
  | 0 => by
    refine ⟨fun p ↦ ?_, fun t ht ↦ by simp [k15e2St] at ht, by simp [k15e2St]⟩
    have : removedBy ([] : List (Top × Finset Tile)) = ∅ := rfl
    simp [k15e2St, this]
  | k + 1 => by
    have ih := k15e2_inv_st g b e R0 k
    simp only [k15e2St, k15e2Step]
    split_ifs with h
    · exact k15e2_inv_res g b e R0 _ _ ih (Nat.find_spec h)
    · exact ih

lemma k15e2_tree_ne {b : ℝ → Tile → ℂ} {e : ℝ} {R : Finset Tile} {c : Cell × ℚ}
    (hv : k15e2Viol b e R c) : (k15e2Tree R c).Nonempty := by
  rcases (k15e2Tree R c).eq_empty_or_nonempty with h | h
  · exfalso
    unfold k15e2Viol at hv
    rw [h, Finset.sum_empty] at hv
    have : 0 ≤ e ^ 2 * c.1.length := mul_nonneg (sq_nonneg e) (pow2_pos c.1.k).le
    linarith
  · exact h

lemma k15e2_pot (g : ℕ → Cell × ℚ) (b : ℝ → Tile → ℂ) (e : ℝ) (R0 : Finset Tile) :
    ∀ k, (¬ ∃ n, k15e2Viol b e (k15e2St g b e R0 k).1 (g n)) ∨
      (k15e2St g b e R0 k).1.card + k ≤ R0.card
  | 0 => Or.inr (by simp [k15e2St])
  | k + 1 => by
    have ih := k15e2_pot g b e R0 k
    by_cases h : ∃ n, k15e2Viol b e (k15e2St g b e R0 k).1 (g n)
    · right
      have hc := ih.resolve_left (not_not.2 h)
      have hst : k15e2St g b e R0 (k + 1) = k15e2Res g (k15e2St g b e R0 k) (Nat.find h) := by
        simp only [k15e2St, k15e2Step, dite_eq_left h]
      rw [hst]
      have hne := k15e2_tree_ne (Nat.find_spec h)
      have hlt : ((k15e2St g b e R0 k).1 \
          k15e2Tree (k15e2St g b e R0 k).1 (g (Nat.find h))).card <
          (k15e2St g b e R0 k).1.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) hne)
      show ((k15e2St g b e R0 k).1 \
          k15e2Tree (k15e2St g b e R0 k).1 (g (Nat.find h))).card + (k + 1) ≤ R0.card
      omega
    · left
      have hst : k15e2St g b e R0 (k + 1) = k15e2St g b e R0 k := by
        simp only [k15e2St, k15e2Step, dite_eq_right h]
      rw [hst]; exact h

lemma k15e2_final (g : ℕ → Cell × ℚ) (b : ℝ → Tile → ℂ) (e : ℝ) (R0 P : Finset Tile)
    (hR0 : R0 ⊆ P) : ¬ ∃ n, k15e2Viol b e (k15e2St g b e R0 P.card).1 (g n) := by
  rcases k15e2_pot g b e R0 P.card with h | h
  · exact h
  · rintro ⟨n, hn⟩
    have hc := Finset.card_le_card hR0
    have h0 : (k15e2St g b e R0 P.card).1.card = 0 := by omega
    rw [Finset.card_eq_zero] at h0
    obtain ⟨p, hp⟩ := k15e2_tree_ne hn
    have := (Finset.mem_filter.1 hp).1
    rw [h0] at this
    simp at this

lemma k15e2_st_empty (g : ℕ → Cell × ℚ) (b : ℝ → Tile → ℂ) (e : ℝ) (R0 : Finset Tile)
    (hE : k15eEnergy R0 b e) : ∀ k, k15e2St g b e R0 k = (R0, [])
  | 0 => rfl
  | k + 1 => by
    have ih := k15e2_st_empty g b e R0 hE k
    have hno : ¬ ∃ n, k15e2Viol b e (k15e2St g b e R0 k).1 (g n) := by
      rintro ⟨n, hn⟩
      rw [ih] at hn
      have hn' : e ^ 2 * (g n).1.length < ∑ p ∈ R0.filter (fun p ↦ p.I.set ⊆ (g n).1.set ∧
          (((g n).2 : ℚ) : ℝ) ∈ p.omega.dilate 3), ‖b (((g n).2 : ℚ) : ℝ) p‖ ^ 2 := hn
      exact absurd hn' (not_lt.2 (hE _ _))
    simp only [k15e2St, k15e2Step, dite_eq_right hno]
    exact ih

lemma k15e2_ico_right (a b ξ : ℝ) : ∀ᶠ ξ' in 𝓝[>] ξ, (ξ' ∈ Ico a b ↔ ξ ∈ Ico a b) := by
  have hgt : ∀ᶠ ξ' in 𝓝[>] ξ, ξ < ξ' := self_mem_nhdsWithin
  by_cases h : ξ ∈ Ico a b
  · have hb : ∀ᶠ ξ' in 𝓝[>] ξ, ξ' < b := nhdsWithin_le_nhds (Iio_mem_nhds h.2)
    filter_upwards [hgt, hb] with ξ' h1 h2
    exact iff_of_true ⟨h.1.trans h1.le, h2⟩ h
  · by_cases ha : ξ < a
    · have ha' : ∀ᶠ ξ' in 𝓝[>] ξ, ξ' < a := nhdsWithin_le_nhds (Iio_mem_nhds ha)
      filter_upwards [ha'] with ξ' h1
      exact iff_of_false (fun h' ↦ absurd h'.1 (not_le.2 h1)) h
    · have hb : b ≤ ξ := by
        by_contra hb
        exact h ⟨not_lt.1 ha, not_le.1 hb⟩
      filter_upwards [hgt] with ξ' h1
      exact iff_of_false (fun h' ↦ absurd h'.2 (not_lt.2 (hb.trans h1.le))) h

lemma k15e2_energy_noviol (g : ℕ → Cell × ℚ) (hg : Function.Surjective g)
    (b : ℝ → Tile → ℂ) (e : ℝ) (R : Finset Tile)
    (hreg : ∀ p ∈ R, ∀ ξ ∈ p.omega.dilate 3, Tendsto (fun ξ' ↦ b ξ' p) (𝓝[>] ξ) (𝓝 (b ξ p)))
    (hno : ∀ n, ¬ k15e2Viol b e R (g n)) : k15eEnergy R b e := by
  intro J ξ
  by_contra hlt
  rw [not_le] at hlt
  set T := R.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3) with hT
  have h1 : ∀ᶠ ξ' in 𝓝[>] ξ, e ^ 2 * J.length < ∑ p ∈ T, ‖b ξ' p‖ ^ 2 := by
    have ht : Tendsto (fun ξ' ↦ ∑ p ∈ T, ‖b ξ' p‖ ^ 2) (𝓝[>] ξ)
        (𝓝 (∑ p ∈ T, ‖b ξ p‖ ^ 2)) := by
      refine tendsto_finsetSum _ (fun p hp ↦ ?_)
      obtain ⟨hpR, -, hξp⟩ := Finset.mem_filter.1 hp
      exact ((hreg p hpR ξ hξp).norm).pow 2
    exact ht.eventually (lt_mem_nhds hlt)
  have h2 : ∀ᶠ ξ' in 𝓝[>] ξ, ∀ p ∈ R, (ξ' ∈ p.omega.dilate 3 ↔ ξ ∈ p.omega.dilate 3) := by
    rw [Filter.eventually_all_finset]
    intro p _
    exact k15e2_ico_right _ _ ξ
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h2)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ξ < u from hu)
  have hq : e ^ 2 * J.length < ∑ p ∈ T, ‖b (q : ℝ) p‖ ^ 2 ∧
      ∀ p ∈ R, ((q : ℝ) ∈ p.omega.dilate 3 ↔ ξ ∈ p.omega.dilate 3) := hsub ⟨hq1, hq2⟩
  obtain ⟨n, hn⟩ := hg (J, q)
  apply hno n
  rw [hn]
  unfold k15e2Viol k15e2Tree
  have hTe : R.filter (fun p ↦ p.I.set ⊆ (J, q).1.set ∧ (((J, q).2 : ℚ) : ℝ) ∈ p.omega.dilate 3)
      = T := by
    ext p
    simp only [Finset.mem_filter, hT]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hq.2 p h1).1 h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hq.2 p h1).2 h3⟩
  rw [hTe]
  exact hq.1

/-! ### Measurability of the greedy output -/

lemma k15e2_meas_of_countable {β : Type*} (Ψ : ℝ → β) (Rg : Set β) (hRg : Rg.Countable)
    (hmem : ∀ x, Ψ x ∈ Rg) (hfib : ∀ v, MeasurableSet {x | Ψ x = v}) (Q : β → Prop) :
    MeasurableSet {x | Q (Ψ x)} := by
  have : {x | Q (Ψ x)} = ⋃ v ∈ Rg ∩ {v | Q v}, {x | Ψ x = v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · intro h; exact ⟨Ψ x, ⟨hmem x, h⟩, rfl⟩
    · rintro ⟨v, ⟨-, hv⟩, rfl⟩; exact hv
  rw [this]
  exact MeasurableSet.biUnion (hRg.mono Set.inter_subset_left) (fun v _ ↦ hfib v)

lemma k15e2_step_meas (g : ℕ → Cell × ℚ) (b : ℝ → ℝ → Tile → ℂ) (e : ℝ)
    (hbm : ∀ p ξ, Measurable (fun x ↦ b x ξ p))
    (w v : Finset Tile × List (Top × Finset Tile)) :
    MeasurableSet {x | k15e2Step g (b x) e w = v} := by
  set V : ℕ → Set ℝ := fun n ↦ {x | k15e2Viol (b x) e w.1 (g n)} with hVdef
  have hV : ∀ n, MeasurableSet (V n) := by
    intro n
    exact measurableSet_lt measurable_const
      (Finset.measurable_sum _ (fun p _ ↦ ((hbm p _).norm).pow_const 2))
  have heq : {x | k15e2Step g (b x) e w = v} =
      ((⋂ n, (V n)ᶜ) ∩ {_x | w = v}) ∪
        ⋃ n, ((V n ∩ ⋂ m, ⋂ (_ : m < n), (V m)ᶜ) ∩ {_x | k15e2Res g w n = v}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_iUnion, hVdef]
    unfold k15e2Step
    split_ifs with h
    · constructor
      · intro hx
        exact Or.inr ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩, hx⟩
      · rintro (⟨hx, -⟩ | ⟨n, ⟨hn, hmin⟩, hx⟩)
        · exact absurd (Nat.find_spec h) (hx _)
        · have : Nat.find h = n := by
            refine le_antisymm (Nat.find_min' h hn) ?_
            by_contra hlt
            exact hmin _ (not_le.1 hlt) (Nat.find_spec h)
          rw [this]; exact hx
    · push Not at h
      constructor
      · intro hx; exact Or.inl ⟨h, hx⟩
      · rintro (⟨-, hx⟩ | ⟨n, ⟨hn, -⟩, -⟩)
        · exact hx
        · exact absurd hn (h n)
  rw [heq]
  refine ((MeasurableSet.iInter fun n ↦ (hV n).compl).inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun n ↦ ((hV n).inter (MeasurableSet.iInter fun m ↦
      MeasurableSet.iInter fun _ ↦ (hV m).compl)).inter (MeasurableSet.const _))

lemma k15e2_S_meas (P : Finset Tile) (S : ℝ → Finset Tile) (hSP : ∀ x, S x ⊆ P)
    (hSm : ∀ p, MeasurableSet {x | p ∈ S x}) (R : Finset Tile) :
    MeasurableSet {x | S x = R} := by
  have heq : {x | S x = R} = ⋂ p ∈ (P ∪ R), {x | (p ∈ S x ↔ p ∈ R)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro rfl p _; exact Iff.rfl
    · intro h
      ext p
      by_cases hp : p ∈ P ∪ R
      · exact h p hp
      · have h1 : p ∉ S x := fun h' ↦ hp (Finset.mem_union_left _ (hSP x h'))
        have h2 : p ∉ R := fun h' ↦ hp (Finset.mem_union_right _ h')
        exact iff_of_false h1 h2
  rw [heq]
  refine Finset.measurableSet_biInter _ (fun p _ ↦ ?_)
  by_cases hp : p ∈ R
  · simp only [hp, iff_true]; exact hSm p
  · simp only [hp, iff_false]; exact (hSm p).compl

lemma k15e2_st_meas (g : ℕ → Cell × ℚ) (b : ℝ → ℝ → Tile → ℂ) (e : ℝ) (P : Finset Tile)
    (S : ℝ → Finset Tile) (hSP : ∀ x, S x ⊆ P) (hSm : ∀ p, MeasurableSet {x | p ∈ S x})
    (hbm : ∀ p ξ, Measurable (fun x ↦ b x ξ p)) :
    ∀ k, ∃ Rg : Set (Finset Tile × List (Top × Finset Tile)), Rg.Countable ∧
      (∀ x, k15e2St g (b x) e (S x) k ∈ Rg) ∧
      ∀ v, MeasurableSet {x | k15e2St g (b x) e (S x) k = v}
  | 0 => by
    refine ⟨(fun R ↦ (R, ([] : List (Top × Finset Tile)))) '' (↑P.powerset : Set (Finset Tile)),
      (P.powerset.finite_toSet.image _).countable, fun x ↦ ⟨S x, ?_, rfl⟩, fun v ↦ ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_powerset.2 (hSP x))
    · obtain ⟨v1, v2⟩ := v
      have : {x | k15e2St g (b x) e (S x) 0 = (v1, v2)} =
          {x | S x = v1} ∩ {_x | ([] : List (Top × Finset Tile)) = v2} := by
        ext x
        simp only [k15e2St, Set.mem_ofPred_eq, Set.mem_inter_iff, Prod.mk.injEq]
      rw [this]
      exact (k15e2_S_meas P S hSP hSm v1).inter (MeasurableSet.const _)
  | k + 1 => by
    obtain ⟨Rg, hRg, hmem, hfib⟩ := k15e2_st_meas g b e P S hSP hSm hbm k
    refine ⟨⋃ w ∈ Rg, insert w (Set.range (k15e2Res g w)),
      hRg.biUnion (fun w _ ↦ (Set.countable_range _).insert w), fun x ↦ ?_, fun v ↦ ?_⟩
    · refine Set.mem_biUnion (hmem x) ?_
      show k15e2Step g (b x) e (k15e2St g (b x) e (S x) k) ∈ _
      unfold k15e2Step
      split_ifs with h
      · exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
      · exact Set.mem_insert _ _
    · have heq : {x | k15e2St g (b x) e (S x) (k + 1) = v} =
          ⋃ w ∈ Rg, ({x | k15e2St g (b x) e (S x) k = w} ∩ {x | k15e2Step g (b x) e w = v}) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        constructor
        · intro hx; exact ⟨_, hmem x, rfl, hx⟩
        · rintro ⟨w, -, hw, hx⟩
          show k15e2Step g (b x) e (k15e2St g (b x) e (S x) k) = v
          rw [hw]; exact hx
      rw [heq]
      exact MeasurableSet.biUnion hRg (fun w _ ↦ (hfib w).inter (k15e2_step_meas g b e hbm w v))

/-- The greedy selection at threshold `e` (one threshold, measurable output):
measurable, tile-disjoint two-trees of energy `> e²|J|`, leaving energy `≤ e` at every
frequency, and selecting nothing where the energy is already `≤ e`. Requires measurability
of the coefficients in `x` and right-continuity in the frequency on `3ω_p`. -/
theorem k15e2_greedy (P : Finset Tile) (S : ℝ → Finset Tile) (b : ℝ → ℝ → Tile → ℂ) (e : ℝ)
    (hSP : ∀ x, S x ⊆ P) (hSm : ∀ p, MeasurableSet {x | p ∈ S x})
    (hbm : ∀ p ξ, Measurable (fun x ↦ b x ξ p))
    (hreg : ∀ x, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
      Tendsto (fun ξ' ↦ b x ξ' p) (𝓝[>] ξ) (𝓝 (b x ξ p)))
    (hco : ∀ p ∈ P, p.omega.dilate 3 ⊆ p.coarse.set) :
    ∃ tops : ℝ → List (Top × Finset Tile),
      (∀ x, (tops x).Pairwise (fun a b ↦ Disjoint a.2 b.2)) ∧
      (∀ x, ∀ t ∈ tops x, t.2 ⊆ S x ∧ IsTwoTree t.2 t.1 ∧
        e ^ 2 * t.1.I.length < ∑ p ∈ t.2, ‖b x t.1.freq p‖ ^ 2) ∧
      (∀ x, TreeCover (removedBy (tops x)) (tops x)) ∧
      (∀ p, MeasurableSet {x | p ∈ removedBy (tops x)}) ∧
      Measurable (fun x ↦ coverCost (tops x)) ∧
      (∀ x, k15eEnergy (S x \ removedBy (tops x)) (b x) e) ∧
      (∀ x, k15eEnergy (S x) (b x) e → tops x = []) := by
  have : Nonempty Cell := ⟨⟨0, 0, 0⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (Cell × ℚ)
  obtain ⟨Rg, hRg, hmem, hfib⟩ := k15e2_st_meas g b e P S hSP hSm hbm P.card
  set tops : ℝ → List (Top × Finset Tile) := fun x ↦ (k15e2St g (b x) e (S x) P.card).2
    with htops
  have hinv : ∀ x, k15e2Inv (b x) e (S x) (k15e2St g (b x) e (S x) P.card) :=
    fun x ↦ k15e2_inv_st g (b x) e (S x) P.card
  have htree : ∀ x, ∀ t ∈ tops x, t.2 ⊆ S x ∧ IsTwoTree t.2 t.1 ∧
      e ^ 2 * t.1.I.length < ∑ p ∈ t.2, ‖b x t.1.freq p‖ ^ 2 := by
    intro x t ht
    obtain ⟨hsub, hpt, hen⟩ := (hinv x).2.1 t ht
    refine ⟨hsub, ⟨fun p hp ↦ ⟨(hpt p hp).1, hco p (hSP x (hsub hp)) (hpt p hp).2⟩,
      fun p hp ↦ (hpt p hp).2⟩, hen⟩
  refine ⟨tops, fun x ↦ (hinv x).2.2, htree, fun x ↦ ⟨fun t ht ↦ (htree x t ht).2.1.1,
    fun p hp ↦ (f08_mem_removedBy p _).1 hp⟩, fun p ↦ ?_, ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact k15e2_meas_of_countable _ Rg hRg hmem hfib (fun v ↦ p ∈ removedBy v.2)
  · intro B _
    exact k15e2_meas_of_countable _ Rg hRg hmem hfib (fun v ↦ coverCost v.2 ∈ B)
  · have heq : S x \ removedBy (tops x) = (k15e2St g (b x) e (S x) P.card).1 := by
      ext p
      rw [Finset.mem_sdiff, (hinv x).1 p]
    rw [heq]
    refine k15e2_energy_noviol g hg (b x) e _ (fun p hp ξ hξ ↦ ?_) (fun n hn ↦
      k15e2_final g (b x) e (S x) P (hSP x) ⟨n, hn⟩)
    have hpS : p ∈ S x := (((hinv x).1 p).1 hp).1
    exact hreg x p (hSP x hpS) ξ hξ
  · show (k15e2St g (b x) e (S x) P.card).2 = []
    rw [k15e2_st_empty g (b x) e (S x) hx P.card]

/-! ## Level lemmas from greedy selection + counts -/

lemma k15e2_cost_nonneg (L : List (Top × Finset Tile)) : 0 ≤ coverCost L := by
  unfold coverCost
  exact List.sum_nonneg (fun a ha ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
    exact (pow2_pos t.1.I.k).le)

/-- Turning the `lintegral` count of the remainder count into the `k15eCover` integral bounds. -/
lemma k15e2_int_of_lint {T : ℝ → List (Top × Finset Tile)} {B : ℝ} (hB : 0 ≤ B)
    (hm : Measurable (fun x ↦ coverCost (T x)))
    (hN : (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal B) :
    Integrable (fun x ↦ coverCost (T x)) ∧ (∫ x, coverCost (T x)) ≤ B := by
  have h0 : ∀ x, 0 ≤ coverCost (T x) := fun x ↦ k15e2_cost_nonneg _
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    exact lt_of_le_of_lt hN ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hN

/-- One threshold level from the greedy selection and a remainder-type tree count. -/
theorem k15e2_level_of (P : Finset Tile) (S : ℝ → Finset Tile) (b : ℝ → ℝ → Tile → ℂ)
    (e B1 B2 : ℝ) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hSP : ∀ x, S x ⊆ P) (hSm : ∀ p, MeasurableSet {x | p ∈ S x})
    (hbm : ∀ p ξ, Measurable (fun x ↦ b x ξ p))
    (hreg : ∀ x, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
      Tendsto (fun ξ' ↦ b x ξ' p) (𝓝[>] ξ) (𝓝 (b x ξ p)))
    (hco : ∀ p ∈ P, p.omega.dilate 3 ⊆ p.coarse.set)
    (hcount : ∀ T : ℝ → List (Top × Finset Tile), Measurable (fun x ↦ coverCost (T x)) →
      (∀ x, (T x).Pairwise (fun a b ↦ Disjoint a.2 b.2)) →
      (∀ᵐ x ∂volume, ∀ t ∈ T x, t.2 ⊆ S x ∧ IsTwoTree t.2 t.1 ∧
        (e / 2) ^ 2 * t.1.I.length < ∑ p ∈ t.2, ‖b x t.1.freq p‖ ^ 2) →
      (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal B1 ∧
        (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal B2) :
    ∃ tops : ℝ → List (Top × Finset Tile),
      k15eCover tops B1 ∧ (∫ x, coverCost (tops x)) ≤ B2 ∧
      (∀ᵐ x ∂volume, k15eEnergy (S x \ removedBy (tops x)) (b x) e) ∧
      ∀ x, k15eEnergy (S x) (b x) e → tops x = [] := by
  obtain ⟨tops, hdisj, htree, hcov, hmem, hmeas, hen, hemp⟩ :=
    k15e2_greedy P S b e hSP hSm hbm hreg hco
  have hc := hcount tops hmeas hdisj (Eventually.of_forall fun x t ht ↦ by
    obtain ⟨h1, h2, h3⟩ := htree x t ht
    refine ⟨h1, h2, lt_of_le_of_lt ?_ h3⟩
    have hl : 0 ≤ t.1.I.length := (pow2_pos _).le
    have : (e / 2) ^ 2 ≤ e ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hl)
  obtain ⟨hi1, hb1⟩ := k15e2_int_of_lint hB1 hmeas hc.1
  obtain ⟨-, hb2⟩ := k15e2_int_of_lint hB2 hmeas hc.2
  exact ⟨tops, ⟨hcov, hmem, hmeas, hi1, hb1⟩, hb2, Eventually.of_forall hen, hemp⟩

/-- `3ω_p ⊆ (1/2, 5)` for valid generalized tiles. -/
lemma k15e2_tile3 (σ c : ℝ) (p : Tile) (hσ : σ = 1 ∨ σ = -1) (hp : ValidTileS σ c p)
    (hc : 512 ≤ c) (hc' : c < 2048) : p.omega.dilate 3 ⊆ Ioo (1/2 : ℝ) 5 := by
  obtain ⟨hLpos, hLsmall, -, -, hl1, hl4, -, -⟩ := k08_tile σ c p hσ hp hc hc'
  intro ξ hξ
  simp only [Cell.dilate, Cell.center, mem_Ico] at hξ
  constructor <;> linarith [hξ.1, hξ.2]

/-- Right limits along the curve: `ξ' ↦ C(x, γ ξ')` at `ξ ∈ 3ω_p`. -/
lemma k15e2_curve_lim {σ c : ℝ} {a : Fin 3} {γ : ℝ → ℝ} {A : ℝ} {P : Finset Tile}
    {φ : Tile → SchwartzMap ℝ ℂ} (hγ : OrientedCurve σ γ) (hP : GenPacketFamily A σ c a P φ)
    (G : ℝ → ℂ) (hG : Continuous G) {p : Tile} (hp : p ∈ P) {ξ : ℝ}
    (hξ : ξ ∈ p.omega.dilate 3) :
    Tendsto (fun ξ' ↦ G (γ ξ')) (𝓝[>] ξ) (𝓝 (G (γ ξ))) := by
  have hvp : ValidTileS σ c p := hP.1.2.2.2.2.1 p hp
  have hI := k15e2_tile3 σ c p hP.1.1 hvp hP.1.2.1 hP.1.2.2.1 hξ
  have hγc : ContinuousAt γ ξ :=
    (hγ.2.1.continuousOn ξ ⟨hI.1.le, hI.2.le⟩).continuousAt (Icc_mem_nhds hI.1 hI.2)
  exact ((hG.tendsto _).comp hγc.tendsto).mono_left nhdsWithin_le_nhds

lemma k15e2_hco {σ c A : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) : ∀ p ∈ P, p.omega.dilate 3 ⊆ p.coarse.set := by
  intro p hp
  have hvp : ValidTileS σ c p := hP.1.2.2.2.2.1 p hp
  exact (r07_dilate_mono p.omega 3 7 (by norm_num)).trans hvp.2.2.2.2.2.1

lemma k15e2_S_meas_act (P : Finset Tile) (U : Set Plane) (hU : IsOpen U) (p : Tile) :
    MeasurableSet {x | p ∈ P.filter (fun p ↦ Active U x p)} := by
  by_cases hp : p ∈ P
  · have : {x | p ∈ P.filter (fun p ↦ Active U x p)} = {x | Active U x p} := by
      ext x; simp [hp]
    rw [this]; exact k15m_active_meas U hU p
  · have : {x | p ∈ P.filter (fun p ↦ Active U x p)} = ∅ := by
      ext x; simp [hp]
    rw [this]; exact MeasurableSet.empty

/-- One threshold level of the generalized remainder removal (frequency freezing, local
moments, the general-curve envelope, `largest_interval_moment_expansion`, the remainder count
and the greedy selection), for one band in band coordinates
(`F = f_i ∘ D_{-ℓ}`, activity against `D_ℓ U`): for every threshold `e > 0` a measurable fiber
tree removal with low count `C e^{-2}‖F‖²` and high count `Cr e^{-2}‖F‖²(λ/e)^{2(r-1)}`, after
which the active remainder energy (every frequency) is `≤ e` for a.e. slice; and nothing is
removed on a slice where the active energy is already `≤ e` (greedy selection).
Proof: the greedy selection `k15e2_greedy` (least violating rational candidate; energy is
right-continuous in `ξ` because the `3ω_p` are half-open) with the remainder count
`k15e2_rem_count`, via `k15e2_level_of`; regularity from `k15e2_rem_reg`. -/
theorem k15e2_rem_level (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (hA : 0 < A) (hγ : OrientedCurve σ γ)
    (_he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (hc' : c < 2048)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1)
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ C Cr : ℝ, 0 < C ∧ 0 < Cr ∧
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (e : ℝ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A σ c a P φ → 0 < e →
    ∃ tops : ℝ → List (Top × Finset Tile),
      k15eCover tops (C * e ^ (-2:ℤ) * l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u))) ∧
      (∫ x, coverCost (tops x)) ≤ Cr * e ^ (-2:ℤ) *
          l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) * (lam / e) ^ (2 * (r - 1)) ∧
      (∀ᵐ x ∂volume, k15eEnergy ((P.filter (fun p ↦ Active
          (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p)) \
            removedBy (tops x))
        (fun ξ p ↦ remainderCoeff Φ φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) (γ ξ) p x)
        e) ∧
      ∀ x, k15eEnergy (P.filter (fun p ↦ Active
          (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p))
        (fun ξ p ↦ remainderCoeff Φ φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) (γ ξ) p x)
        e → tops x = [] := by
  obtain ⟨C, Cr, hC, hCr, hcnt⟩ :=
    k15e2_rem_count A σ c a γ e₀ e₁ Φ hA hγ hc hc' hΦ h1 r hr
  refine ⟨C, Cr, hC, hCr, fun n f i ell lam P φ e hlam hUf hP he0 ↦ ?_⟩
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set F : Plane → ℂ := fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) with hF
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = F := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  have hL0 : 0 ≤ l2Sq F := integral_nonneg (fun x ↦ by positivity)
  have hcont : ∀ p, (∀ x, Continuous (fun τ ↦ remainderCoeff Φ φ F τ p x)) ∧
      ∀ τ, Measurable (fun x ↦ remainderCoeff Φ φ F τ p x) := by
    intro p
    have := k15e2_rem_reg Φ hΦ φ FS p
    rwa [hFSeq] at this
  have hB1 : 0 ≤ C * e ^ (-2:ℤ) * l2Sq F :=
    mul_nonneg (mul_nonneg hC.le (zpow_pos he0 _).le) hL0
  have hB2 : 0 ≤ Cr * e ^ (-2:ℤ) * l2Sq F * (lam / e) ^ (2 * (r - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCr.le (zpow_pos he0 _).le) hL0)
      (pow_nonneg (div_nonneg hlam.le he0.le) _)
  have hSP : ∀ x, P.filter (fun p ↦ Active U' x p) ⊆ P := fun x ↦ Finset.filter_subset _ _
  have hSm : ∀ p, MeasurableSet {x | p ∈ P.filter (fun p ↦ Active U' x p)} :=
    k15e2_S_meas_act P U' (k15e2_U_open e₀ e₁ ell f lam)
  have hbm : ∀ p ξ, Measurable (fun x ↦ remainderCoeff Φ φ F (γ ξ) p x) := fun p ξ ↦
    (hcont p).2 (γ ξ)
  have hreg : ∀ x, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
      Tendsto (fun ξ' ↦ remainderCoeff Φ φ F (γ ξ') p x) (𝓝[>] ξ)
        (𝓝 (remainderCoeff Φ φ F (γ ξ) p x)) := fun x p hp ξ hξ ↦
    k15e2_curve_lim hγ hP (fun τ ↦ remainderCoeff Φ φ F τ p x)
      ((hcont p).1 x) hp hξ
  have hcount : ∀ T : ℝ → List (Top × Finset Tile), Measurable (fun x ↦ coverCost (T x)) →
      (∀ x, (T x).Pairwise (fun a b ↦ Disjoint a.2 b.2)) →
      (∀ᵐ x ∂volume, ∀ t ∈ T x, t.2 ⊆ P.filter (fun p ↦ Active U' x p) ∧ IsTwoTree t.2 t.1 ∧
        (e / 2) ^ 2 * t.1.I.length < ∑ p ∈ t.2, ‖remainderCoeff Φ φ F (γ t.1.freq) p x‖ ^ 2) →
      (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal (C * e ^ (-2:ℤ) * l2Sq F) ∧
        (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤
          ENNReal.ofReal (Cr * e ^ (-2:ℤ) * l2Sq F * (lam / e) ^ (2 * (r - 1))) :=
    fun T hT hd htr ↦ hcnt n f i ell lam P φ e T hlam hUf hP he0 hT hd htr
  exact k15e2_level_of P (fun x ↦ P.filter (fun p ↦ Active U' x p))
    (fun x ξ p ↦ remainderCoeff Φ φ F (γ ξ) p x) e _ _ hB1 hB2 hSP hSm hbm hreg (k15e2_hco hP)
    hcount

/-- One threshold level of the removal for the decoupling mode `m`, uniformly in `m`
(mode `n` obeys the remainder count after division by `d_n = (1+|n|)^{-10}`): for every normalized
threshold `t > 0` a measurable fiber tree removal with low count `C t^{-2}‖F‖²` and high count
`Cr t^{-2}‖F‖²(λ/t)^{2(r-1)}`, after which the active mode-`m` energy is `≤ t (1+|m|)^{-10}`
for a.e. slice; nothing is removed where that energy already holds.
Proof: as `k15e2_rem_level`, with `k15e2_mode_count` and `k15e2_mode_reg`. -/
theorem k15e2_mode_level (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (η : ℤ → ℝ → ℂ) (hA : 0 < A) (hγ : OrientedCurve σ γ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (hc' : c < 2048)
    (_hΦ : smoothCompact Φ (Ioo (-8) 8)) (_h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1)
    (hη : k15uDec Φ η) (r : ℕ) (hr : 2 ≤ r) :
    ∃ C Cr : ℝ, 0 < C ∧ 0 < Cr ∧
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (m : ℤ) (t : ℝ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A σ c a P φ → 0 < t →
    ∃ tops : ℝ → List (Top × Finset Tile),
      k15eCover tops (C * t ^ (-2:ℤ) * l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u))) ∧
      (∫ x, coverCost (tops x)) ≤ Cr * t ^ (-2:ℤ) *
          l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) * (lam / t) ^ (2 * (r - 1)) ∧
      (∀ᵐ x ∂volume, k15eEnergy ((P.filter (fun p ↦ Active
          (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p)) \
            removedBy (tops x))
        (fun ξ p ↦ modeCoeff η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) m (γ ξ) p x)
        (t * (1 + |m| : ℝ) ^ (-10:ℤ))) ∧
      ∀ x, k15eEnergy (P.filter (fun p ↦ Active
          (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p))
        (fun ξ p ↦ modeCoeff η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) m (γ ξ) p x)
        (t * (1 + |m| : ℝ) ^ (-10:ℤ)) → tops x = [] := by
  obtain ⟨C, Cr, hC, hCr, hcnt⟩ :=
    k15e2_mode_count A σ c a γ e₀ e₁ Φ η hA hγ he hc hc' hη r hr
  refine ⟨C, Cr, hC, hCr, fun n f i ell lam P φ m t hlam hUf hP ht0 ↦ ?_⟩
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set F : Plane → ℂ := fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) with hF
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = F := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  have hL0 : 0 ≤ l2Sq F := integral_nonneg (fun x ↦ by positivity)
  have hcont : ∀ p, (∀ x, Continuous (fun τ ↦ modeCoeff η φ F m τ p x)) ∧
      ∀ τ, Measurable (fun x ↦ modeCoeff η φ F m τ p x) := by
    intro p
    have := k15e2_mode_reg Φ η hη φ FS p m
    rwa [hFSeq] at this
  have hu0 : (0:ℝ) < 1 + |m| := by have := k15e2_one_le m; linarith
  set e := t * (1 + |m| : ℝ) ^ (-10:ℤ) with he_def
  have he0 : 0 < e := mul_pos ht0 (zpow_pos hu0 _)
  have hB1 : 0 ≤ C * t ^ (-2:ℤ) * l2Sq F :=
    mul_nonneg (mul_nonneg hC.le (zpow_pos ht0 _).le) hL0
  have hB2 : 0 ≤ Cr * t ^ (-2:ℤ) * l2Sq F * (lam / t) ^ (2 * (r - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCr.le (zpow_pos ht0 _).le) hL0)
      (pow_nonneg (div_nonneg hlam.le ht0.le) _)
  have hSP : ∀ x, P.filter (fun p ↦ Active U' x p) ⊆ P := fun x ↦ Finset.filter_subset _ _
  have hSm : ∀ p, MeasurableSet {x | p ∈ P.filter (fun p ↦ Active U' x p)} :=
    k15e2_S_meas_act P U' (k15e2_U_open e₀ e₁ ell f lam)
  have hbm : ∀ p ξ, Measurable (fun x ↦ modeCoeff η φ F m (γ ξ) p x) := fun p ξ ↦
    (hcont p).2 (γ ξ)
  have hreg : ∀ x, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
      Tendsto (fun ξ' ↦ modeCoeff η φ F m (γ ξ') p x) (𝓝[>] ξ)
        (𝓝 (modeCoeff η φ F m (γ ξ) p x)) := fun x p hp ξ hξ ↦
    k15e2_curve_lim hγ hP (fun τ ↦ modeCoeff η φ F m τ p x)
      ((hcont p).1 x) hp hξ
  have hcount : ∀ T : ℝ → List (Top × Finset Tile), Measurable (fun x ↦ coverCost (T x)) →
      (∀ x, (T x).Pairwise (fun a b ↦ Disjoint a.2 b.2)) →
      (∀ᵐ x ∂volume, ∀ q ∈ T x, q.2 ⊆ P.filter (fun p ↦ Active U' x p) ∧ IsTwoTree q.2 q.1 ∧
        (e / 2) ^ 2 * q.1.I.length < ∑ p ∈ q.2, ‖modeCoeff η φ F m (γ q.1.freq) p x‖ ^ 2) →
      (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤ ENNReal.ofReal (C * t ^ (-2:ℤ) * l2Sq F) ∧
        (∫⁻ x, ENNReal.ofReal (coverCost (T x))) ≤
          ENNReal.ofReal (Cr * t ^ (-2:ℤ) * l2Sq F * (lam / t) ^ (2 * (r - 1))) :=
    fun T hT hd htr ↦ hcnt n f i ell lam P φ m t T hlam hUf hP ht0 hT hd htr
  exact k15e2_level_of P (fun x ↦ P.filter (fun p ↦ Active U' x p))
    (fun x ξ p ↦ modeCoeff η φ F m (γ ξ) p x) e _ _ hB1 hB2 hSP hSm hbm hreg (k15e2_hco hP)
    hcount

/-! ## 4. The removal -/

/-- Remainder and mode removal for one band in band coordinates: a family of
measurable remainder/mode removals, one per level `2^j`, with low count `Cl 2^{-2j}‖F‖²` and
high count `Ch 2^{-2j}‖F‖² (λ/2^j)^{2(r-1)}`, after which the active tiles have combined
remainder+mode energy `≤ CB 2^j`; and for a.e. slice the removals are eventually empty
(the greedy selections select nothing once the threshold exceeds the finite energy of the
finitely many active tiles of that slice). `F = f_i ∘ D_{-ℓ}`, activity against `D_ℓ U`.
Proof: the per-level removals `k15e2_rem_level` and `k15e2_mode_level` (remainder counts
built from the decoupling of `bounded_shift_smooth_decoupling`, the generalized local-packing
bounds and the general-curve envelopes `k15e2_env4x`, `k15e2_env5x`, for horizontal parameter
`γ(ξ)` and `GenPacketFamily`, so no envelope hypothesis is needed), with
`RemainderEnvironment` of the rescaled input (`k15rc_env`); finitely many modes are handled
directly, large modes via the decay in `k15uDec`. Every top frequency in `3ω_p` (up to
`4 + 2^{-13}`, not only `ξ ∈ [1,4]`) is needed. -/
theorem k15e_remainder_removal (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (η : ℤ → ℝ → ℂ) (hA : 0 < A) (hγ : OrientedCurve σ γ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (hc' : c < 2048)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1)
    (hη : k15uDec Φ η) (r : ℕ) (hr : 2 ≤ r) :
    ∃ CB Cl Ch : ℝ, 0 < CB ∧ 0 < Cl ∧ 0 < Ch ∧
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A σ c a P φ →
    ∃ tops : ℤ → ℝ → List (Top × Finset Tile),
      (∀ j, k15eCover (tops j) (Cl * (pow2 j) ^ (-2:ℤ) *
          l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u))) ∧
        (∫ x, coverCost (tops j x)) ≤ Ch * (pow2 j) ^ (-2:ℤ) *
          l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) * (lam / pow2 j) ^ (2 * (r - 1)) ∧
        ∀ᵐ x ∂volume, k15eREnergy Φ γ η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) x
          ((P.filter (fun p ↦ Active
            (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p)) \
            removedBy (tops j x)) (CB * pow2 j)) ∧
      ∀ᵐ x ∂volume, ∃ K : ℤ, ∀ k, K ≤ k → removedBy (tops k x) = ∅ := by
  obtain ⟨C₀, Cr₀, hC₀, hCr₀, hR⟩ :=
    k15e2_rem_level A σ c a γ e₀ e₁ Φ hA hγ he hc hc' hΦ h1 r hr
  obtain ⟨C₁, Cr₁, hC₁, hCr₁, hM⟩ :=
    k15e2_mode_level A σ c a γ e₀ e₁ Φ η hA hγ he hc hc' hΦ h1 hη r hr
  obtain ⟨Cu, hCu, hU⟩ := k15e2_unif A σ c a γ Φ η hγ hΦ hη
  set K := ∑' n : ℤ, (1 + |n| : ℝ) ^ (-2:ℤ) with hKdef
  have hKnn : ∀ n : ℤ, 0 ≤ (1 + |n| : ℝ) ^ (-2:ℤ) := fun n ↦ by
    have := k15e2_one_le n; positivity
  have hK0 : 0 ≤ K := tsum_nonneg hKnn
  have hSK : ∀ S : Finset ℤ, ∑ n ∈ S, (1 + |n| : ℝ) ^ (-2:ℤ) ≤ K := fun S ↦
    r11_summable.sum_le_tsum S (fun n _ ↦ hKnn n)
  refine ⟨1 + 2 * K, C₀ + C₁ * K, Cr₀ + Cr₁ * K, by positivity, by positivity, by positivity, ?_⟩
  intro n f i ell lam P φ hlam hUf hP
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set F : Plane → ℂ := fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) with hF
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = F := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  set L := l2Sq F with hL
  have hL0 : 0 ≤ L := integral_nonneg (fun x ↦ by positivity)
  have hCL : 0 ≤ Cu * L := mul_nonneg hCu.le hL0
  have hUF := hU P φ FS hP
  rw [hFSeq] at hUF
  have hP1 := k15e2_len hP
  set Pa : ℝ → Finset Tile := fun x ↦ P.filter (fun p ↦ Active U' x p) with hPa
  have hPaP : ∀ x, Pa x ⊆ P := fun x ↦ Finset.filter_subset _ _
  have hPa1 : ∀ x S, S ⊆ Pa x → ∀ p ∈ S, 1 ≤ p.I.length := fun x S hS p hp ↦
    hP1 p (hPaP x (hS hp))
  have hcard : ∀ x S, S ⊆ Pa x → (S.card : ℝ) ≤ P.card := fun x S hS ↦ by
    exact_mod_cast Finset.card_le_card (hS.trans (hPaP x))
  -- the levels
  have hRj : ∀ j : ℤ, ∃ tops : ℝ → List (Top × Finset Tile),
      k15eCover tops (C₀ * (pow2 j) ^ (-2:ℤ) * L) ∧
      (∫ x, coverCost (tops x)) ≤ Cr₀ * (pow2 j) ^ (-2:ℤ) * L * (lam / pow2 j) ^ (2 * (r - 1)) ∧
      (∀ᵐ x ∂volume, k15eEnergy (Pa x \ removedBy (tops x))
        (fun ξ p ↦ remainderCoeff Φ φ F (γ ξ) p x) (pow2 j)) ∧
      ∀ x, k15eEnergy (Pa x) (fun ξ p ↦ remainderCoeff Φ φ F (γ ξ) p x) (pow2 j) →
        tops x = [] :=
    fun j ↦ hR n f i ell lam P φ (pow2 j) hlam hUf hP (pow2_pos j)
  choose Rt hRc hRh hRe hR0 using hRj
  set tt : ℤ → ℤ → ℝ := fun j m ↦ pow2 j * (1 + |m| : ℝ) ^ (7:ℤ) with htt
  have htt0 : ∀ j m, 0 < tt j m := fun j m ↦ by
    have := k15e2_one_le m; have := pow2_pos j; simp only [htt]; positivity
  have httE : ∀ j m, tt j m * (1 + |m| : ℝ) ^ (-10:ℤ) = pow2 j * (1 + |m| : ℝ) ^ (-3:ℤ) := by
    intro j m
    have hu0 : (0:ℝ) < 1 + |m| := by have := k15e2_one_le m; linarith
    simp only [htt]
    rw [mul_assoc, ← zpow_add₀ hu0.ne']; norm_num
  have hMj : ∀ j m : ℤ, ∃ tops : ℝ → List (Top × Finset Tile),
      k15eCover tops (C₁ * (tt j m) ^ (-2:ℤ) * L) ∧
      (∫ x, coverCost (tops x)) ≤ Cr₁ * (tt j m) ^ (-2:ℤ) * L * (lam / tt j m) ^ (2 * (r - 1)) ∧
      (∀ᵐ x ∂volume, k15eEnergy (Pa x \ removedBy (tops x))
        (fun ξ p ↦ modeCoeff η φ F m (γ ξ) p x) (tt j m * (1 + |m| : ℝ) ^ (-10:ℤ))) ∧
      ∀ x, k15eEnergy (Pa x) (fun ξ p ↦ modeCoeff η φ F m (γ ξ) p x)
        (tt j m * (1 + |m| : ℝ) ^ (-10:ℤ)) → tops x = [] :=
    fun j m ↦ hM n f i ell lam P φ m (tt j m) hlam hUf hP (htt0 j m)
  choose Mt hMc hMh hMe hM0 using hMj
  -- the finite mode range
  set N : ℤ → ℕ := fun j ↦ ⌈(P.card * (Cu * L)) / (pow2 j) ^ 2⌉₊ with hN
  set ns : ℤ → List ℤ := fun j ↦ (Finset.Icc (-(N j : ℤ)) (N j)).toList with hns
  refine ⟨fun j x ↦ Rt j x ++ (ns j).flatMap (fun m ↦ Mt j m x), fun j ↦ ?_, ?_⟩
  · -- counts
    have hflat := k15e2_cover_flat (Mt j) (fun m ↦ C₁ * (tt j m) ^ (-2:ℤ) * L)
      (fun m ↦ Cr₁ * (tt j m) ^ (-2:ℤ) * L * (lam / tt j m) ^ (2 * (r - 1))) (ns j)
      (fun m _ ↦ ⟨hMc j m, hMh j m⟩)
    obtain ⟨hcov, hint⟩ := k15e2_cover_append (hRc j) (hRh j) hflat.1 hflat.2
    have hpj := pow2_pos j
    have hlow : ((ns j).map (fun m ↦ C₁ * (tt j m) ^ (-2:ℤ) * L)).sum ≤
        C₁ * K * (pow2 j) ^ (-2:ℤ) * L := by
      rw [hns, Finset.sum_map_toList]
      calc ∑ m ∈ Finset.Icc (-(N j : ℤ)) (N j), C₁ * (tt j m) ^ (-2:ℤ) * L
          ≤ ∑ m ∈ Finset.Icc (-(N j : ℤ)) (N j),
              C₁ * ((pow2 j) ^ (-2:ℤ) * (1 + |m| : ℝ) ^ (-2:ℤ)) * L := by
            refine Finset.sum_le_sum (fun m _ ↦ ?_)
            have := (k15e2_tcount (pow2 j) (1 + |m| : ℝ) lam 0 hpj (k15e2_one_le m)
              hlam.le).1
            gcongr
        _ = C₁ * (pow2 j) ^ (-2:ℤ) * L *
              ∑ m ∈ Finset.Icc (-(N j : ℤ)) (N j), (1 + |m| : ℝ) ^ (-2:ℤ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ ↦ ?_); ring
        _ ≤ C₁ * (pow2 j) ^ (-2:ℤ) * L * K := by
            gcongr
            exact hSK _
        _ = C₁ * K * (pow2 j) ^ (-2:ℤ) * L := by ring
    have hhigh : ((ns j).map (fun m ↦ Cr₁ * (tt j m) ^ (-2:ℤ) * L *
          (lam / tt j m) ^ (2 * (r - 1)))).sum ≤
        Cr₁ * K * (pow2 j) ^ (-2:ℤ) * L * (lam / pow2 j) ^ (2 * (r - 1)) := by
      rw [hns, Finset.sum_map_toList]
      calc ∑ m ∈ Finset.Icc (-(N j : ℤ)) (N j),
            Cr₁ * (tt j m) ^ (-2:ℤ) * L * (lam / tt j m) ^ (2 * (r - 1))
          ≤ ∑ m ∈ Finset.Icc (-(N j : ℤ)) (N j),
              Cr₁ * ((pow2 j) ^ (-2:ℤ) * (1 + |m| : ℝ) ^ (-2:ℤ)) * L *
                (lam / pow2 j) ^ (2 * (r - 1)) := by
            refine Finset.sum_le_sum (fun m _ ↦ ?_)
            have h := k15e2_tcount (pow2 j) (1 + |m| : ℝ) lam (2 * (r - 1)) hpj
              (k15e2_one_le m) hlam.le
            have hm0 : 0 ≤ (tt j m) ^ (-2:ℤ) := (zpow_pos (htt0 j m) _).le
            have hq0 : 0 ≤ (lam / tt j m) ^ (2 * (r - 1)) :=
              pow_nonneg (div_nonneg hlam.le (htt0 j m).le) _
            calc Cr₁ * (tt j m) ^ (-2:ℤ) * L * (lam / tt j m) ^ (2 * (r - 1))
                ≤ Cr₁ * ((pow2 j) ^ (-2:ℤ) * (1 + |m| : ℝ) ^ (-2:ℤ)) * L *
                    (lam / tt j m) ^ (2 * (r - 1)) := by gcongr; exact h.1
              _ ≤ _ := by
                  have : 0 ≤ Cr₁ * ((pow2 j) ^ (-2:ℤ) * (1 + |m| : ℝ) ^ (-2:ℤ)) * L := by
                    have := hKnn m; positivity
                  exact mul_le_mul_of_nonneg_left h.2 this
        _ = Cr₁ * (pow2 j) ^ (-2:ℤ) * L * (lam / pow2 j) ^ (2 * (r - 1)) *
              ∑ m ∈ Finset.Icc (-(N j : ℤ)) (N j), (1 + |m| : ℝ) ^ (-2:ℤ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ ↦ ?_); ring
        _ ≤ Cr₁ * (pow2 j) ^ (-2:ℤ) * L * (lam / pow2 j) ^ (2 * (r - 1)) * K := by
            have : 0 ≤ Cr₁ * (pow2 j) ^ (-2:ℤ) * L * (lam / pow2 j) ^ (2 * (r - 1)) := by
              have := hlam.le; positivity
            exact mul_le_mul_of_nonneg_left (hSK _) this
        _ = _ := by ring
    refine ⟨k15e2_cover_mono hcov ?_, hint.trans ?_, ?_⟩
    · linarith
    · linarith
    · -- energy
      filter_upwards [hRe j, ae_all_iff.2 (fun m ↦ hMe j m)] with x hx hxm
      have hsubR : Pa x \ removedBy (Rt j x ++ (ns j).flatMap (fun m ↦ Mt j m x)) ⊆
          Pa x \ removedBy (Rt j x) := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
        exact Finset.mem_sdiff.2 ⟨hp1, fun h ↦ hp2 (k15e2_mem_append.2 (Or.inl h))⟩
      have hsubM : ∀ m ∈ ns j, Pa x \ removedBy (Rt j x ++ (ns j).flatMap (fun m ↦ Mt j m x)) ⊆
          Pa x \ removedBy (Mt j m x) := by
        intro m hm p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
        exact Finset.mem_sdiff.2 ⟨hp1, fun h ↦ hp2 (k15e2_mem_append.2
          (Or.inr (k15e2_mem_flat.2 ⟨m, hm, h⟩)))⟩
      set en : ℤ → ℝ := fun m ↦ pow2 j * (1 + |m| : ℝ) ^ (-3:ℤ) with hen
      have hen0 : ∀ m, 0 ≤ en m := fun m ↦ by
        have := k15e2_one_le m; simp only [hen]; positivity
      have hbound : ∀ m : ℤ, (2 + |m| : ℝ) * en m ≤ 2 * pow2 j * (1 + |m| : ℝ) ^ (-2:ℤ) := by
        intro m
        have := k15e2_weight m
        calc (2 + |m| : ℝ) * en m = pow2 j * ((2 + |m| : ℝ) * (1 + |m| : ℝ) ^ (-3:ℤ)) := by
              simp only [hen]; ring
          _ ≤ pow2 j * (2 * (1 + |m| : ℝ) ^ (-2:ℤ)) :=
              mul_le_mul_of_nonneg_left this hpj.le
          _ = _ := by ring
      have hsum2 : Summable (fun m : ℤ ↦ 2 * pow2 j * (1 + |m| : ℝ) ^ (-2:ℤ)) :=
        r11_summable.mul_left _
      have hnn : ∀ m : ℤ, 0 ≤ (2 + |m| : ℝ) * en m := fun m ↦ by
        have := hen0 m
        have : (0:ℝ) ≤ ((|m| : ℤ) : ℝ) := by positivity
        push_cast at *; positivity
      have hsum : Summable (fun m : ℤ ↦ (2 + |m| : ℝ) * en m) :=
        Summable.of_nonneg_of_le hnn hbound hsum2
      refine ⟨pow2 j, en, hpj.le, hen0, hsum, ?_, k15e2_energy_mono hsubR hx, fun m ↦ ?_⟩
      · have h1 : (∑' m : ℤ, (2 + |m| : ℝ) * en m) ≤
            ∑' m : ℤ, 2 * pow2 j * (1 + |m| : ℝ) ^ (-2:ℤ) :=
          Summable.tsum_le_tsum hbound hsum hsum2
        rw [tsum_mul_left] at h1
        nlinarith
      · by_cases hm : m ∈ ns j
        · have := k15e2_energy_mono (hsubM m hm) (hxm m)
          rwa [httE] at this
        · -- tail mode: no removal needed
          have hmN : (N j : ℤ) < |m| := by
            simp only [hns, Finset.mem_toList, Finset.mem_Icc] at hm
            by_contra hcon
            push Not at hcon
            exact hm ⟨by rcases abs_le.1 hcon with ⟨h1, h2⟩; exact h1,
              (abs_le.1 hcon).2⟩
          set S := Pa x \ removedBy (Rt j x ++ (ns j).flatMap (fun m ↦ Mt j m x)) with hS
          have hSPa : S ⊆ Pa x := Finset.sdiff_subset
          refine k15e2_mode_en (hPa1 x S hSPa) (fun p hp ξ hξ ↦
            (hUF p (hPaP x (hSPa hp)) x ξ hξ).2 m) hCL ?_
          have hc1 := hcard x S hSPa
          have hpj2 : 0 < (pow2 j) ^ 2 := by positivity
          have hceil : (P.card * (Cu * L)) / (pow2 j) ^ 2 ≤ N j := Nat.le_ceil _
          have hNm : (N j : ℝ) ≤ 1 + |m| := by
            have : ((N j : ℤ) : ℝ) < ((|m| : ℤ) : ℝ) := by exact_mod_cast hmN
            push_cast at this ⊢; linarith
          calc (S.card : ℝ) * (Cu * L) ≤ P.card * (Cu * L) :=
                mul_le_mul_of_nonneg_right hc1 hCL
            _ = (pow2 j) ^ 2 * ((P.card * (Cu * L)) / (pow2 j) ^ 2) := by
                field_simp
            _ ≤ (pow2 j) ^ 2 * (1 + |m| : ℝ) :=
                mul_le_mul_of_nonneg_left (hceil.trans hNm) hpj2.le
  · -- eventual emptiness (for every slice)
    obtain ⟨K₀, hK₀⟩ := k15e2_pow2_big (P.card * (Cu * L))
    refine Eventually.of_forall (fun x ↦ ⟨K₀, fun k hk ↦ ?_⟩)
    have hbig := hK₀ k hk
    have hRk : Rt k x = [] := by
      refine hR0 k x (k15e2_energy_of_unif (hPa1 x (Pa x) subset_rfl)
        (fun p hp ξ hξ ↦ (hUF p (hPaP x hp) x ξ hξ).1) ?_)
      calc (↑(Pa x).card : ℝ) * (Cu * L) ≤ P.card * (Cu * L) :=
            mul_le_mul_of_nonneg_right (hcard x (Pa x) subset_rfl) hCL
        _ ≤ (pow2 k) ^ 2 := hbig
    have hMk : ∀ m, Mt k m x = [] := by
      intro m
      refine hM0 k m x ?_
      rw [httE]
      refine k15e2_mode_en (hPa1 x (Pa x) subset_rfl)
        (fun p hp ξ hξ ↦ (hUF p (hPaP x hp) x ξ hξ).2 m) hCL ?_
      calc (↑(Pa x).card : ℝ) * (Cu * L) ≤ P.card * (Cu * L) :=
            mul_le_mul_of_nonneg_right (hcard x (Pa x) subset_rfl) hCL
        _ ≤ (pow2 k) ^ 2 := hbig
        _ ≤ (pow2 k) ^ 2 * (1 + |m| : ℝ) :=
            le_mul_of_one_le_right (sq_nonneg _) (k15e2_one_le m)
    have : Rt k x ++ (ns k).flatMap (fun m ↦ Mt k m x) = [] := by
      rw [hRk, List.nil_append, List.flatMap_eq_nil_iff]
      exact fun m _ ↦ hMk m
    show removedBy (Rt k x ++ (ns k).flatMap (fun m ↦ Mt k m x)) = ∅
    rw [this]; rfl

/-- Dilation invariance of the horizontal Carleson operator (one inequality). -/
lemma k15e3_hc_dil (f : SchwartzMap Plane ℂ) (e₀ e₁ m : ℤ) (FS : SchwartzMap Plane ℂ)
    (hFS : ∀ u, FS u = f (anisoDilation e₀ e₁ m u)) (z : Plane) :
    horizontalCarleson FS z ≤ horizontalCarleson f (anisoDilation e₀ e₁ m z) := by
  set a := pow2 (e₀ * m) with ha
  set c := pow2 (e₁ * m) * z 1 with hc
  have hapos : 0 < a := pow2_pos _
  have hslice : (fun t => FS (point t (z 1))) = fun t => f (point (a * t) c) := by
    funext t
    rw [hFS]
    simp only [anisoDilation, v07_point0, v07_point1, ha, hc]
  have e1 := k15v_carleson1_slice FS (z 0) (z 1)
  rw [hslice, w05_point_eta] at e1
  have e2 := k15v_carleson1_dil (fun w => f (point w c)) a hapos (z 0)
  beta_reduce at e2
  rw [e2, k15v_carleson1_slice] at e1
  have hD : point (a * z 0) c = anisoDilation e₀ e₁ m z := by
    simp only [anisoDilation, ha, hc]
  rw [hD] at e1
  exact le_of_eq (((ENNReal.ofReal_eq_ofReal_iff (v07_hc_nonneg _ _) (v07_hc_nonneg _ _)).mp
    e1.symm))

/-- The averaging step of the slice part of the exceptional set, for an arbitrary nonnegative
lsc function. -/
lemma k15e3_slice_avg (H : Plane → ℝ) (hHl : LowerSemicontinuous H) (hH0 : ∀ z, 0 ≤ H z)
    (lam : ℝ) (hlam : 0 < lam) (x : ℝ) (I : Cell)
    (hbig : ∀ t ∈ I.set, lam < H (point x t)) :
    ∀ y ∈ I.dilate 5, ENNReal.ofReal (lam / 25) < strongMaximal H (point x y) := by
  have hL : 0 < I.length := by unfold Cell.length pow2; positivity
  intro y hy
  have hy' : y ∈ Ico (I.center - 5 * I.length / 2) (I.center + 5 * I.length / 2) := hy
  refine lt_of_lt_of_le ?_ (v07_slice_le_strong H hHl hH0 x y)
  set α := I.center - 5 * I.length / 2 with hα
  set β := I.center + 5 * I.length / 2 with hβ
  have hαβ : α < β := by rw [hα, hβ]; linarith
  have hyαβ : y ∈ Icc α β := ⟨hy'.1, hy'.2.le⟩
  refine lt_of_lt_of_le ?_ (le_iSup_of_le α (le_iSup_of_le β (le_iSup_of_le hαβ
    (le_iSup_of_le hyαβ le_rfl))))
  have hnorm : ∀ t, ENNReal.ofReal ‖(H (point x t) : ℂ)‖ = ENNReal.ofReal (H (point x t)) := by
    intro t; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hH0 _)]
  simp only [hnorm]
  have hIset : I.set ⊆ Icc α β := by
    intro t ht
    have ht' : t ∈ Ico I.left (I.left + I.length) := ht
    have hc : I.center = I.left + I.length / 2 := rfl
    rw [hα, hβ, hc]; constructor <;> linarith [ht'.1, ht'.2]
  have hvolI : volume I.set = ENNReal.ofReal I.length := by
    show volume (Ico I.left (I.left + I.length)) = _
    rw [Real.volume_Ico]; ring_nf
  have hmeasH : Measurable fun t => ENNReal.ofReal (H (point x t)) :=
    ENNReal.measurable_ofReal.comp (hHl.measurable.comp (v07_point_meas_left x))
  have hkey : ENNReal.ofReal (lam * I.length) <
      ∫⁻ t in Icc α β, ENNReal.ofReal (H (point x t)) := by
    calc ENNReal.ofReal (lam * I.length) = ∫⁻ _ in I.set, ENNReal.ofReal lam := by
          rw [setLIntegral_const, hvolI, ENNReal.ofReal_mul hlam.le]
      _ < ∫⁻ t in I.set, ENNReal.ofReal (H (point x t)) := by
          refine setLIntegral_strict_mono (show MeasurableSet I.set from measurableSet_Ico)
            (by rw [hvolI]; simp [hL]) hmeasH
            (by rw [setLIntegral_const, hvolI]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ae_of_all _ fun t ht => ?_)
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam (hbig t ht))).mpr (hbig t ht)
      _ ≤ _ := lintegral_mono_set hIset
  have hlen : β - α = 5 * I.length := by rw [hα, hβ]; ring
  rw [hlen]
  have hd0 : ENNReal.ofReal (5 * I.length) ≠ 0 := by simp; positivity
  have h1 := ENNReal.div_lt_div_right hd0 ENNReal.ofReal_ne_top hkey
  rw [← ENNReal.ofReal_div_of_pos (by positivity)] at h1
  have heq : lam * I.length / (5 * I.length) = lam / 5 := by field_simp
  rw [heq] at h1
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) h1
  linarith

/-- Slice part of the exceptional set, transported by `D_ℓ`: bad cells of the horizontal Carleson operator of the
rescaled input lie (dilated by 5) in the slice of the rescaled exceptional set. -/
lemma k15e3_bad {n : ℕ} (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (e₀ e₁ ell : ℤ)
    (lam : ℝ) (hlam : 0 < lam) (FS : SchwartzMap Plane ℂ)
    (hFS : ∀ u, FS u = f i (anisoDilation e₀ e₁ (-ell) u)) (x : ℝ) (r : Fin 3) (I : Cell)
    (hI : I ∈ badCells r (fun y ↦ horizontalCarleson FS (point x y)) lam) :
    I.dilate 5 ⊆ {y | point x y ∈
      k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)} := by
  obtain ⟨_, hsubI, _⟩ := hI
  set D := anisoDilation e₀ e₁ (-ell) with hD
  have hDc : Continuous D := k15v_aniso_cont _ _ _
  set g := horizontalCarleson (f i) with hg
  obtain ⟨K, hK⟩ := v07_hc_bound (f i)
  have hgF : LowerSemicontinuous (horizontalCarleson FS) := (v07_hc_reg FS).2
  set H' : Plane → ℝ := fun z => exceptionalEnvelope f (D z) with hH'
  have hH'l : LowerSemicontinuous H' := (v07_env_lsc f).comp hDc
  have hH'0 : ∀ z, 0 ≤ H' z := fun z => v07_env_nonneg f _
  have hbig : ∀ t ∈ I.set, lam < H' (point x t) := by
    intro t ht
    have h1 : ENNReal.ofReal lam <
        maximal1 (fun y ↦ (horizontalCarleson FS (point x y) : ℂ)) t := hsubI ht
    have h2 := lt_of_lt_of_le h1
      (v07_slice_le_strong _ hgF (v07_hc_nonneg _) x t)
    have h3 : strongMaximal (horizontalCarleson FS) (point x t) ≤
        strongMaximal (fun z => g (D z)) (point x t) := by
      refine k15v_strong_mono _ _ (fun z => ?_) _
      rw [abs_of_nonneg (v07_hc_nonneg _ _), abs_of_nonneg (v07_hc_nonneg _ _)]
      exact k15e3_hc_dil (f i) e₀ e₁ (-ell) FS hFS z
    have h4 := lt_of_lt_of_le h2 (h3.trans (k15v_strong_comp e₀ e₁ (-ell) g (point x t)))
    have hfin : strongMaximal g (D (point x t)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v07_strong_le_const g K hK _)
    have h5 : lam < realStrong g (D (point x t)) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hlam.le hfin).mp h4
    exact lt_of_lt_of_le h5 (v07_rs_le_env f i _)
  intro y hy
  have h6 := k15e3_slice_avg H' hH'l hH'0 lam hlam x I hbig y hy
  show ENNReal.ofReal (lam / 25) < strongMaximal (exceptionalEnvelope f) (D (point x y))
  exact lt_of_lt_of_le h6 (k15v_strong_comp e₀ e₁ (-ell) (exceptionalEnvelope f) (point x y))

/-- A cell `J` is covered by two cells of the grid `r` at the same scale; every grid-`r` cell
inside `J` lies in one of them. -/
lemma k15e3_split (r : Fin 3) (J I : Cell) (hg : I.grid = r) (hI : I.set ⊆ J.set) :
    I.set ⊆ (Cell.mk J.k (cellAt r J.k J.left).index r).set ∨
      I.set ⊆ (Cell.mk J.k ((cellAt r J.k J.left).index + 1) r).set := by
  set m := (cellAt r J.k J.left).index with hm
  have hK1 : cellAt r J.k J.left = Cell.mk J.k m r := rfl
  have hmem : J.left ∈ (Cell.mk J.k m r).set := by
    rw [← hK1]
    exact f01_mem_cellAt r J.k J.left
  have hp := pow2_pos J.k
  have hl1 := Cell.left_eq J.k m r
  have hl2 := Cell.left_eq J.k (m + 1) r
  rw [Cell.set_eq] at hmem
  simp only at hmem
  have hk : I.k ≤ J.k := by
    have hlen := r07_len_le I J hI
    unfold Cell.length pow2 at hlen
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hlen
  have hJcov : J.set ⊆ (Cell.mk J.k m r).set ∪ (Cell.mk J.k (m + 1) r).set := by
    intro y hy
    rw [Cell.set_eq] at hy
    have hJl : J.length = pow2 J.k := rfl
    rw [Cell.set_eq, Cell.set_eq]
    simp only [mem_union, mem_Ico]
    simp only [mem_Ico] at hy hmem
    have e2 : (Cell.mk J.k (m + 1) r).left = (Cell.mk J.k m r).left + pow2 J.k := by
      rw [hl1, hl2]; push_cast; ring
    rw [e2]
    by_cases hy2 : y < (Cell.mk J.k m r).left + pow2 J.k
    · left; exact ⟨by linarith, hy2⟩
    · right; push Not at hy2; exact ⟨hy2, by linarith⟩
  rcases Cell.nested_aux I (Cell.mk J.k m r) hg hk with h1 | h1
  · rcases Cell.nested_aux I (Cell.mk J.k (m + 1) r) hg hk with h2 | h2
    · exfalso
      have hIl : I.left ∈ I.set := by
        rw [Cell.set_eq]; exact ⟨le_rfl, by linarith [pow2_pos I.k]⟩
      rcases hJcov (hI hIl) with h | h
      · exact Set.disjoint_left.1 h1 hIl h
      · exact Set.disjoint_left.1 h2 hIl h
    · exact Or.inr h2
  · exact Or.inl h1

lemma k15e3_gpf_mono {A σ c : ℝ} {a : Fin 3} {P Q : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hQ : Q ⊆ P) (h : GenPacketFamily A σ c a P φ) : GenPacketFamily A σ c a Q φ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, ⟨r, s, h6⟩, h7⟩, hA, h8⟩ := h
  exact ⟨⟨h1, h2, h3, h4, fun p hp => h5 p (hQ hp), ⟨r, s, fun p hp => h6 p (hQ hp)⟩,
    fun p hp => h7 p (hQ hp)⟩, hA, fun p hp => h8 p (hQ hp)⟩

/-- Active packet size bound: the active tiles of one band (band coordinates) have untruncated
energy `≤ Cλ` at every frequency, for a.e. slice. Proof: the active two-tree packet energy
bound `k13_v17`: on the slice `x`,
`h = H_{γ(ξ)} F(x,·)` is dominated by `V = horizontalCarleson F (x,·)`, whose bad cells
(dilated by 5) lie in the slice of `D_ℓ U` (`k15e3_bad`, using the
dilation invariance of the horizontal Carleson operator); a cell `J` of another grid is
split into two cells of the tiles' grid. -/
theorem k15e_active_energy (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) :
    ∃ C > 0,
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    GenPacketFamily A σ c a P φ →
    ∀ᵐ x ∂volume, k15eEnergy (P.filter (fun p ↦ Active
        (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p))
      (fun ξ p ↦ untruncatedCoeff φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) (γ ξ) p x)
      (C * lam) := by
  obtain ⟨C₀, hC₀, hV17⟩ := k13_v17 A σ c a
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro n f i ell lam P φ hlam _ hP
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (k15uCLE e₀ e₁ (-ell)) (f i) with hFSdef
  have hFS : ∀ u, FS u = f i (anisoDilation e₀ e₁ (-ell) u) := by
    intro u
    rw [hFSdef, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  have hFSeq : (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) = (⇑FS : Plane → ℂ) :=
    funext fun u => (hFS u).symm
  rw [hFSeq]
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  obtain ⟨r, s, hrs⟩ := hP.1.2.2.2.2.2.1
  refine Filter.Eventually.of_forall fun x => ?_
  intro J ξ
  set τ := γ ξ with hτ
  set V : ℝ → ℝ := fun y => horizontalCarleson FS (point x y) with hVdef
  set h : ℝ → ℂ := fun y => horizontalMultiplier (hilbertSymbol τ) FS (point x y) with hhdef
  have hhb : ∀ y, ‖h y‖ ≤ V y := fun y => r07_hm_le_hc FS τ (point x y)
  have hVm : Measurable V := (v07_hc_reg FS).2.measurable.comp (v07_point_meas_left x)
  obtain ⟨Kd, hKd0, hKd⟩ := r07_hc_decay FS
  have hVd : ∀ y, V y ≤ Kd * (1 + y ^ 2)⁻¹ := fun y => hKd x y
  have hhc : Continuous h :=
    r07_hm_cont FS _ (v07_hilbert_meas τ) 1 (v07_hilbert_norm τ) x
  have hgm : AEStronglyMeasurable (fun y : ℝ => Kd * (1 + y ^ 2)⁻¹) volume :=
    (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => by positivity))).aestronglyMeasurable
  have hhmem : MemLp h 2 volume := by
    have hg : MemLp (fun y : ℝ => Kd * (1 + y ^ 2)⁻¹) 2 volume := by
      refine (memLp_two_iff_integrable_sq hgm).mpr ?_
      refine (integrable_inv_one_add_sq.const_mul (Kd ^ 2)).mono'
        (hgm.pow 2) (ae_of_all _ fun y => ?_)
      have h3 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h5 : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (Kd * (1 + y ^ 2)⁻¹) ^ 2 = Kd ^ 2 * (1 + y ^ 2)⁻¹ * (1 + y ^ 2)⁻¹ := by ring
        _ ≤ Kd ^ 2 * (1 + y ^ 2)⁻¹ * 1 := by gcongr
        _ = _ := by ring
    refine hg.of_le hhc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hhb y).trans (hVd y)
  have hVli : LocallyIntegrable V volume := by
    refine Integrable.locallyIntegrable ?_
    refine (integrable_inv_one_add_sq.const_mul Kd).mono' hVm.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (v07_hc_nonneg _ _)]
    exact hVd y
  have hlevel := r07_level_finite V hVm Kd
    (fun y => by rw [abs_of_nonneg (v07_hc_nonneg _ _)]; exact hVd y) lam hlam
  set S := (P.filter (fun p ↦ Active U' x p)).filter
    (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3) with hS
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hSmem : ∀ p ∈ S, p ∈ P ∧ Active U' x p ∧ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3 := by
    intro p hp
    simp only [hS, Finset.mem_filter] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hcoef : ∀ p, untruncatedCoeff φ FS τ p x = coeff h (φ p) := fun p => rfl
  -- energy of the part of `S` inside a grid-`r` cell `K` of the scale of `J`
  have hpart : ∀ K : Cell, K.grid = r → K.k = J.k →
      (∑ p ∈ S.filter (fun p ↦ p.I.set ⊆ K.set), ‖coeff h (φ p)‖ ^ 2) ≤
        (C₀ * lam) ^ 2 * J.length := by
    intro K hKg hKk
    set PK := S.filter (fun p ↦ p.I.set ⊆ K.set) with hPK
    have hPKS : PK ⊆ S := Finset.filter_subset _ _
    have hPKmem : ∀ p ∈ PK, p ∈ S ∧ p.I.set ⊆ K.set := fun p hp => Finset.mem_filter.1 hp
    set q : Top := ⟨K, ξ⟩ with hq
    have htwo : IsTwoTree PK q := by
      refine ⟨fun p hp => ⟨(hPKmem p hp).2, ?_⟩, fun p hp => (hSmem p (hPKmem p hp).1).2.2.2⟩
      have hpP := (hSmem p (hPKmem p hp).1).1
      have hval := hP.1.2.2.2.2.1 p hpP
      exact hval.2.2.2.2.2.1 (v17_dilate_mono p.omega (by norm_num)
        (hSmem p (hPKmem p hp).1).2.2.2)
    have hgrid : ∀ p ∈ PK, p.I.grid = q.I.grid := by
      intro p hp
      show p.I.grid = K.grid
      rw [hKg]; exact (hrs p (hSP (hPKS hp))).1
    have hbad : ∀ I ∈ badCells q.I.grid V lam, I.dilate 5 ⊆ {y | point x y ∈ U'} :=
      fun I hI => k15e3_bad f i e₀ e₁ ell lam hlam FS hFS x _ I hI
    have hact : ∀ p ∈ PK, ¬ p.I.set ⊆ {y | point x y ∈ U'} :=
      fun p hp => (hSmem p (hPKmem p hp).1).2.1
    have hTE := hV17 PK φ q h V {y | point x y ∈ U'} lam
      (k15e3_gpf_mono (hPKS.trans hSP) hP) htwo hgrid hhmem hVli (ae_of_all _ hhb) hlam
      hlevel hbad hact K subset_rfl
    have hfilt : PK.filter (fun p ↦ p.I.set ⊆ K.set) = PK :=
      Finset.filter_true_of_mem fun p hp => (hPKmem p hp).2
    rw [hfilt] at hTE
    have hKl : K.length = J.length := by unfold Cell.length; rw [hKk]
    rw [← hKl]; exact hTE
  set K1 : Cell := Cell.mk J.k (cellAt r J.k J.left).index r with hK1
  set K2 : Cell := Cell.mk J.k ((cellAt r J.k J.left).index + 1) r with hK2
  have hsplit : ∀ p ∈ S, p.I.set ⊆ K1.set ∨ p.I.set ⊆ K2.set := fun p hp =>
    k15e3_split r J p.I (hrs p (hSP hp)).1 (hSmem p hp).2.2.1
  have hsum : (∑ p ∈ S, ‖coeff h (φ p)‖ ^ 2) ≤
      (∑ p ∈ S.filter (fun p ↦ p.I.set ⊆ K1.set), ‖coeff h (φ p)‖ ^ 2) +
      (∑ p ∈ S.filter (fun p ↦ p.I.set ⊆ K2.set), ‖coeff h (φ p)‖ ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.I.set ⊆ K1.set)]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, (hsplit p hp.1).resolve_left hp.2⟩
  have h1 := hpart K1 rfl rfl
  have h2 := hpart K2 rfl rfl
  have hJ : 0 ≤ J.length := (pow2_pos J.k).le
  show (∑ p ∈ S, ‖untruncatedCoeff φ FS τ p x‖ ^ 2) ≤ (2 * C₀ * lam) ^ 2 * J.length
  simp only [hcoef]
  have h3 : 0 ≤ (C₀ * lam) ^ 2 * J.length := by positivity
  calc (∑ p ∈ S, ‖coeff h (φ p)‖ ^ 2) ≤ 2 * ((C₀ * lam) ^ 2 * J.length) := by linarith
    _ ≤ (2 * C₀ * lam) ^ 2 * J.length := by nlinarith

/-! ## 3. Energy algebra -/

lemma k15e_energy_mono {S S' : Finset Tile} {b : ℝ → Tile → ℂ} {e : ℝ} (h : S' ⊆ S)
    (hS : k15eEnergy S b e) : k15eEnergy S' b e := by
  intro J ξ
  refine le_trans ?_ (hS J ξ)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
    (fun _ _ _ ↦ by positivity)

lemma k15e_energy_mono_e {S : Finset Tile} {b : ℝ → Tile → ℂ} {e e' : ℝ} (he : 0 ≤ e)
    (hee : e ≤ e') (hS : k15eEnergy S b e) : k15eEnergy S b e' := by
  intro J ξ
  refine (hS J ξ).trans ?_
  have hJ : 0 ≤ J.length := (pow2_pos J.k).le
  have : e ^ 2 ≤ e' ^ 2 := pow_le_pow_left₀ he hee 2
  exact mul_le_mul_of_nonneg_right this hJ

lemma k15e_renergy_mono {Φ : ℝ → ℂ} {γ : ℝ → ℝ} {η : ℤ → ℝ → ℂ} {φ : Tile → SchwartzMap ℝ ℂ}
    {F : Plane → ℂ} {x : ℝ} {S S' : Finset Tile} {e : ℝ} (h : S' ⊆ S)
    (hS : k15eREnergy Φ γ η φ F x S e) : k15eREnergy Φ γ η φ F x S' e := by
  obtain ⟨er, en, h0, hn, hs, hle, hr, hm⟩ := hS
  exact ⟨er, en, h0, hn, hs, hle, k15e_energy_mono h hr, fun n ↦ k15e_energy_mono h (hm n)⟩

lemma k15e_small (s L C : ℝ) (K : ℤ) (h : ∀ j ≤ K, s ≤ (C * pow2 j) ^ 2 * L) : s ≤ 0 := by
  have e1 : ∀ m : ℕ, pow2 (K - m) = pow2 K * (2⁻¹ : ℝ) ^ m := by
    intro m; unfold pow2
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv, inv_pow]
  have ht : Tendsto (fun m : ℕ ↦ (C * pow2 (K - m)) ^ 2 * L) atTop
      (𝓝 ((C * (pow2 K * 0)) ^ 2 * L)) := by
    simp_rw [e1]
    exact ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      (pow2 K)).const_mul C).pow 2).mul_const L
  have h0 : (C * (pow2 K * 0)) ^ 2 * L = 0 := by ring
  rw [h0] at ht
  exact ge_of_tendsto' ht (fun m ↦ h _ (by omega))

lemma k15e_energy_zero {S : Finset Tile} {b : ℝ → Tile → ℂ} {C : ℝ} (K : ℤ)
    (h : ∀ j ≤ K, ∃ e, 0 ≤ e ∧ e ≤ C * pow2 j ∧ k15eEnergy S b e) : k15eEnergy S b 0 := by
  intro J ξ
  have := k15e_small _ J.length C K (fun j hj ↦ by
    obtain ⟨e, he0, he, hS⟩ := h j hj
    exact k15e_energy_mono_e he0 he hS J ξ)
  exact this.trans (by simp)

lemma k15e_renergy_zero {Φ : ℝ → ℂ} {γ : ℝ → ℝ} {η : ℤ → ℝ → ℂ} {φ : Tile → SchwartzMap ℝ ℂ}
    {F : Plane → ℂ} {x : ℝ} {S : Finset Tile} {C : ℝ} (K : ℤ)
    (h : ∀ j ≤ K, k15eREnergy Φ γ η φ F x S (C * pow2 j)) : k15eREnergy Φ γ η φ F x S 0 := by
  refine ⟨0, fun _ ↦ 0, le_rfl, fun _ ↦ le_rfl, ?_, ?_, ?_, fun n ↦ ?_⟩
  · simp only [mul_zero]; exact summable_zero
  · simp
  · refine k15e_energy_zero (C := C) K (fun j hj ↦ ?_)
    obtain ⟨er, en, h0, hn, hs, hle, hr, hm⟩ := h j hj
    have : 0 ≤ ∑' n : ℤ, (2+|n|:ℝ) * en n :=
      tsum_nonneg (fun n ↦ mul_nonneg (by positivity) (hn n))
    exact ⟨er, h0, by linarith, hr⟩
  · refine k15e_energy_zero (C := C) K (fun j hj ↦ ?_)
    obtain ⟨er, en, h0, hn, hs, hle, hr, hm⟩ := h j hj
    have h2 : (2+|n|:ℝ) * en n ≤ ∑' n : ℤ, (2+|n|:ℝ) * en n :=
      hs.le_tsum n (fun m _ ↦ mul_nonneg (by positivity) (hn m))
    have h3 : en n ≤ (2+|n|:ℝ) * en n := by
      have := hn n
      have h5 : (0:ℝ) ≤ ((|n| : ℤ) : ℝ) := by positivity
      have h6 : (1:ℝ) ≤ 2 + ((|n| : ℤ) : ℝ) := by linarith
      nlinarith
    exact ⟨en n, hn n, by linarith, hm n⟩

lemma k15e_center_mem (I : Cell) : I.center ∈ I.dilate 3 := by
  have := pow2_pos I.k
  simp only [Cell.dilate, Set.mem_Ico, Cell.length]
  constructor <;> linarith

lemma k15e_single {S : Finset Tile} {b : ℝ → Tile → ℂ} {e : ℝ} (he : 0 ≤ e)
    (hS : k15eEnergy S b e) {p : Tile} (hp : p ∈ S) :
    ‖b p.omega.center p‖ ≤ e * Real.sqrt p.I.length := by
  have h := hS p.I p.omega.center
  have hmem : p ∈ S.filter (fun p' ↦ p'.I.set ⊆ p.I.set ∧ p.omega.center ∈ p'.omega.dilate 3) :=
    Finset.mem_filter.2 ⟨hp, subset_rfl, k15e_center_mem _⟩
  have h1 : ‖b p.omega.center p‖ ^ 2 ≤ e ^ 2 * p.I.length :=
    (Finset.single_le_sum (f := fun p' ↦ ‖b p.omega.center p'‖ ^ 2)
      (fun _ _ ↦ by positivity) hmem).trans h
  calc ‖b p.omega.center p‖ = Real.sqrt (‖b p.omega.center p‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (e ^ 2 * p.I.length) := Real.sqrt_le_sqrt h1
    _ = e * Real.sqrt p.I.length := by rw [Real.sqrt_mul (sq_nonneg e), Real.sqrt_sq he]

lemma k15e_two {S T : Finset Tile} {b : ℝ → Tile → ℂ} {e : ℝ} (hS : k15eEnergy S b e)
    (hT : T ⊆ S) (q : Top) : TopEnergyBound (twoPart T q) q (fun p ↦ b q.freq p) e := by
  intro J _
  refine le_trans ?_ (hS J q.freq)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro p hp
  simp only [twoPart, Finset.mem_filter] at hp ⊢
  exact ⟨hT hp.1.1, hp.2, hp.1.2⟩

/-- The two energies give the generalized tree coefficient energy of every subtree. -/
lemma k15e_tree (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (η : ℤ → ℝ → ℂ) (φ : Tile → SchwartzMap ℝ ℂ)
    (F : Plane → ℂ) (x : ℝ) {S T : Finset Tile} {eA eB : ℝ} (heA : 0 ≤ eA)
    (hA : k15eEnergy S (fun ξ p ↦ untruncatedCoeff φ F (γ ξ) p x) eA)
    (hB : k15eREnergy Φ γ η φ F x S eB) (hT : T ⊆ S) (q : Top) :
    k15uTreeEnergy Φ γ η φ F T q x (eA + eB) := by
  obtain ⟨er, en, h0, hn, hs, hle, hr, hm⟩ := hB
  have hw : ∀ n : ℤ, (1+|n|:ℝ) * en n ≤ (2+|n|:ℝ) * en n :=
    fun n ↦ mul_le_mul_of_nonneg_right (by linarith) (hn n)
  have hs1 : Summable (fun n : ℤ ↦ (1+|n|:ℝ) * en n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hn n)) hw hs
  have hle1 : (∑' n : ℤ, (1+|n|:ℝ) * en n) ≤ ∑' n : ℤ, (2+|n|:ℝ) * en n :=
    Summable.tsum_le_tsum hw hs1 hs
  refine ⟨eA, er, en, heA, h0, hn, hs1, by linarith, k15e_two hA hT q, k15e_two hr hT q,
    fun n ↦ k15e_two (hm n) hT q, ?_⟩
  intro p hp
  have hpS : p ∈ S := hT (Finset.mem_filter.1 hp).1
  set L := Real.sqrt p.I.length with hLdef
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hmode : ∀ n, ‖modeCoeff η φ F n (γ p.omega.center) p x‖ ≤ en n * L :=
    fun n ↦ k15e_single (hn n) (hm n) hpS
  have hb : ∀ n : ℤ, (2+|n|:ℝ) * ‖modeCoeff η φ F n (γ p.omega.center) p x‖ ≤
      (2+|n|:ℝ) * en n * L := fun n ↦
    (mul_le_mul_of_nonneg_left (hmode n) (by positivity)).trans_eq (by ring)
  have hsum2 : Summable (fun n : ℤ ↦ (2+|n|:ℝ) * ‖modeCoeff η φ F n (γ p.omega.center) p x‖) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hb (hs.mul_right L)
  have ht : (∑' n : ℤ, (2+|n|:ℝ) * ‖modeCoeff η φ F n (γ p.omega.center) p x‖) ≤
      (∑' n : ℤ, (2+|n|:ℝ) * en n) * L := by
    rw [← tsum_mul_right]
    exact Summable.tsum_le_tsum hb hsum2 (hs.mul_right L)
  refine ⟨hsum2, ?_⟩
  have hu : ‖untruncatedCoeff φ F (γ p.omega.center) p x‖ ≤ eA * L := k15e_single heA hA hpS
  have hrr : ‖remainderCoeff Φ φ F (γ p.omega.center) p x‖ ≤ er * L := k15e_single h0 hr hpS
  have h4 : er * L + (∑' n : ℤ, (2+|n|:ℝ) * en n) * L ≤ eB * L := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hle hL
  rw [add_mul]
  linarith

/-! ## 4. Cover algebra -/

lemma k15e_cover_append {t1 t2 : ℝ → List (Top × Finset Tile)} {B1 B2 : ℝ}
    (h1 : k15eCover t1 B1) (h2 : k15eCover t2 B2) :
    k15eCover (fun x ↦ t1 x ++ t2 x) (B1 + B2) := by
  obtain ⟨c1, m1, cm1, ci1, cb1⟩ := h1
  obtain ⟨c2, m2, cm2, ci2, cb2⟩ := h2
  have hcost : (fun x ↦ coverCost (t1 x ++ t2 x)) =
      fun x ↦ coverCost (t1 x) + coverCost (t2 x) := by
    funext x; exact f08_coverCost_append _ _
  have hmem : ∀ x p, p ∈ removedBy (t1 x ++ t2 x) ↔
      p ∈ removedBy (t1 x) ∨ p ∈ removedBy (t2 x) := by
    intro x p
    simp only [f08_mem_removedBy, List.mem_append]
    constructor
    · rintro ⟨t, (ht | ht), hp⟩
      · exact Or.inl ⟨t, ht, hp⟩
      · exact Or.inr ⟨t, ht, hp⟩
    · rintro (⟨t, ht, hp⟩ | ⟨t, ht, hp⟩)
      · exact ⟨t, Or.inl ht, hp⟩
      · exact ⟨t, Or.inr ht, hp⟩
  refine ⟨fun x ↦ ⟨fun t ht ↦ ?_, fun p hp ↦ (f08_mem_removedBy p _).1 hp⟩, fun p ↦ ?_,
    ?_, ?_, ?_⟩
  · rcases List.mem_append.1 ht with ht | ht
    · exact (c1 x).1 t ht
    · exact (c2 x).1 t ht
  · have : {x | p ∈ removedBy (t1 x ++ t2 x)} =
        {x | p ∈ removedBy (t1 x)} ∪ {x | p ∈ removedBy (t2 x)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact hmem x p
    rw [this]; exact (m1 p).union (m2 p)
  · rw [hcost]; exact cm1.add cm2
  · rw [hcost]; exact ci1.add ci2
  · rw [hcost, integral_add ci1 ci2]; exact add_le_add cb1 cb2

lemma k15e_mem_append {L1 L2 : List (Top × Finset Tile)} {p : Tile} :
    p ∈ removedBy (L1 ++ L2) ↔ p ∈ removedBy L1 ∨ p ∈ removedBy L2 := by
  simp only [f08_mem_removedBy, List.mem_append]
  constructor
  · rintro ⟨t, (ht | ht), hp⟩
    · exact Or.inl ⟨t, ht, hp⟩
    · exact Or.inr ⟨t, ht, hp⟩
  · rintro (⟨t, ht, hp⟩ | ⟨t, ht, hp⟩)
    · exact ⟨t, Or.inl ht, hp⟩
    · exact ⟨t, Or.inr ht, hp⟩

/-! ## 5. The glued filtration (fiberwise threshold closure and gluing) -/

/-- The glued energy filtration, fiberwise, for one band in
band coordinates (input `f_i ∘ D_{-ℓ}`, activity against `D_ℓ U`). For each slice `x`, the
active tiles are split into energy layers `E j x` (`= P_{2^j} = S_{2^{j+1}} \ S_{2^j}`)
and a residual of zero energy (`⋂_j S_{2^j}`; residual zero-energy tiles contribute zero).
Layer `j` has tree energy `≤ Ee 2^j` (every subtree, every top), and admits a measurable fiber
tree cover with integrated cost `Ne j`: low count `Ce 2^{-2j} ‖f‖²` for `j ≤ J` and high count
`Cr 2^{-2j} ‖f‖² (λ/2^j)^{2(r-1)}` for `j > J` (`a₀ λ ≤ 2^J`).
Ingredients: the untruncated four-family removal `k15e_untrunc_removal`; the remainder and
mode removal with the high count, `k15e_remainder_removal`, using `RemainderEnvironment` of the
rescaled input; the active untruncated energy bound `≤ Cλ`, `k15e_active_energy`; then
monotone threshold closure and gluing of the energy filtrations, fiberwise with measurable
choices. -/
theorem k15u_energy_layers (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (η : ℤ → ℝ → ℂ) (hA : 0 < A) (hγ : OrientedCurve σ γ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (hc' : c < 2048)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1)
    (hη : k15uDec Φ η) (r : ℕ) (hr : 2 ≤ r) :
    ∃ a₀ Ce Cr Ee : ℝ, 0 < a₀ ∧ 0 < Ce ∧ 0 < Cr ∧ 0 < Ee ∧
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ) (J : ℤ)
      (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ → a₀ * lam ≤ pow2 J →
    GenPacketFamily A σ c a P φ →
    ∃ (E : ℤ → ℝ → Finset Tile) (Ne : ℤ → ℝ),
      (∀ j, FiberCoverFor (E j) (Ne j)) ∧ (∀ j, 0 ≤ Ne j) ∧
      (∀ j, j ≤ J → Ne j ≤ Ce * (pow2 j) ^ (-2:ℤ) *
        l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u))) ∧
      (∀ j, J < j → Ne j ≤ Cr * (pow2 j) ^ (-2:ℤ) *
        l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) * (lam / pow2 j) ^ (2 * (r - 1))) ∧
      ∀ᵐ x ∂volume,
        (∀ j, E j x ⊆ P.filter (fun p ↦ Active
          (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p)) ∧
        (∀ j (T : Finset Tile) (q : Top), T ⊆ E j x → IsTree T q →
          k15uTreeEnergy Φ γ η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) T q x
            (Ee * pow2 j)) ∧
        (∀ (T : Finset Tile) (q : Top), T ⊆ P.filter (fun p ↦ Active
            (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) x p) →
          (∀ j, Disjoint T (E j x)) → IsTree T q →
          k15uTreeEnergy Φ γ η φ (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) T q x 0) := by
  obtain ⟨CA, hCA, hE1⟩ := k15e_untrunc_removal A σ c a γ hγ
  obtain ⟨C3, hC3, hE3⟩ := k15e_active_energy A σ c a γ e₀ e₁
  obtain ⟨CB, Cl, Ch, hCB, hCl, hCh, hE2⟩ :=
    k15e_remainder_removal A σ c a γ e₀ e₁ Φ η hA hγ he hc hc' hΦ h1 hη r hr
  refine ⟨C3 / CA, CA + Cl, Ch, 2 * (CA + CB), by positivity, by positivity, hCh,
    by positivity, ?_⟩
  intro n f i ell lam J P φ hlam hUf hJ hP
  obtain ⟨tB, htB, hBev⟩ := hE2 n f i ell lam P φ hlam hUf hP
  have hEA3 := hE3 n f i ell lam P φ hlam hUf hP
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set F : Plane → ℂ := fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) with hF
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = F := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  have hA' : ∀ j : ℤ, ∃ tops : ℝ → List (Top × Finset Tile),
      k15eCover tops (CA * (pow2 j) ^ (-2:ℤ) * l2Sq F) ∧
      ∀ᵐ x ∂volume, k15eEnergy (P \ removedBy (tops x))
        (fun ξ p ↦ untruncatedCoeff φ F (γ ξ) p x) (CA * pow2 j) := by
    intro j
    have := hE1 P φ FS (pow2 j) hP (pow2_pos j)
    rw [hFSeq] at this
    exact this
  choose tA htA hEA using hA'
  have hl2 : 0 ≤ l2Sq F := integral_nonneg (fun x ↦ by positivity)
  have hC3J : C3 * lam ≤ CA * pow2 J := by
    have : C3 * lam = CA * (C3 / CA * lam) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hJ hCA.le
  -- the filtration
  obtain ⟨D, hD⟩ : ∃ D : ℤ → ℝ → Finset Tile, D = fun j x ↦
      (if j < J then removedBy (tA j x) else ∅) ∪ removedBy (tB j x) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ → ℝ → Finset Tile, R = fun j x ↦
      (P.filter (fun p ↦ Active U' x p)).filter (fun p ↦ ∀ k, j ≤ k → p ∉ D k x) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ → ℝ → Finset Tile, E = fun j x ↦ R (j+1) x \ R j x := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ → ℝ → List (Top × Finset Tile), T = fun j x ↦
      if j < J then tA j x ++ tB j x else tB j x := ⟨_, rfl⟩
  have hRsub : ∀ j x, R j x ⊆ P.filter (fun p ↦ Active U' x p) := by
    intro j x; rw [hR]; exact Finset.filter_subset _ _
  have hRD : ∀ j x p, p ∈ R j x → p ∉ D j x := by
    intro j x p hp; rw [hR] at hp; exact (Finset.mem_filter.1 hp).2 j le_rfl
  have hED : ∀ j x, E j x ⊆ D j x := by
    intro j x p hp
    rw [hE, Finset.mem_sdiff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hpA := hRsub _ _ hp1
    rw [hR] at hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    by_contra hpD
    apply hp2
    refine ⟨Finset.mem_filter.1 hpA, fun k hk hpk ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hpD hpk
    · exact hp1.2 k (by omega) hpk
  have hEsub : ∀ j x, E j x ⊆ R (j+1) x := by
    intro j x; rw [hE]; exact Finset.sdiff_subset
  have hRA : ∀ j x, j < J → R j x ⊆ P \ removedBy (tA j x) := by
    intro j x hj p hp
    refine Finset.mem_sdiff.2 ⟨Finset.filter_subset _ P (hRsub j x hp), fun h ↦ hRD j x p hp ?_⟩
    rw [hD]; simp only [hj, ite_true, Finset.mem_union]; exact Or.inl h
  have hRB : ∀ j x, R j x ⊆ P.filter (fun p ↦ Active U' x p) \ removedBy (tB j x) := by
    intro j x p hp
    refine Finset.mem_sdiff.2 ⟨hRsub j x hp, fun h ↦ hRD j x p hp ?_⟩
    rw [hD]; simp only [Finset.mem_union]; exact Or.inr h
  have hDT : ∀ j x, D j x ⊆ removedBy (T j x) := by
    intro j x p hp
    rw [hD] at hp; rw [hT]
    by_cases hj : j < J
    · simp only [hj, ite_true, Finset.mem_union] at hp ⊢
      exact k15e_mem_append.2 hp
    · simp only [hj, ite_false, Finset.mem_union, Finset.notMem_empty, false_or] at hp ⊢
      exact hp
  have hTcov : ∀ j, k15eCover (T j) (∫ x, coverCost (T j x)) ∧
      (j < J → (∫ x, coverCost (T j x)) ≤ CA * (pow2 j) ^ (-2:ℤ) * l2Sq F +
        Cl * (pow2 j) ^ (-2:ℤ) * l2Sq F) ∧
      (¬ j < J → (∫ x, coverCost (T j x)) ≤ Cl * (pow2 j) ^ (-2:ℤ) * l2Sq F ∧
        (∫ x, coverCost (T j x)) ≤ Ch * (pow2 j) ^ (-2:ℤ) * l2Sq F *
          (lam / pow2 j) ^ (2 * (r - 1))) := by
    intro j
    by_cases hj : j < J
    · have hTj : T j = fun x ↦ tA j x ++ tB j x := by rw [hT]; simp only [hj, ite_true]
      have hc := k15e_cover_append (htA j) (htB j).1
      rw [hTj]
      exact ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, le_rfl⟩, fun _ ↦ hc.2.2.2.2,
        fun h ↦ absurd hj h⟩
    · have hTj : T j = tB j := by rw [hT]; funext x; simp only [hj, ite_false]
      have hc := (htB j).1
      rw [hTj]
      exact ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, le_rfl⟩, fun h ↦ absurd h hj,
        fun _ ↦ ⟨hc.2.2.2.2, (htB j).2.1⟩⟩
  -- a.e. good slices
  have hgood : ∀ᵐ x ∂volume,
      (∀ j, k15eEnergy (P \ removedBy (tA j x))
        (fun ξ p ↦ untruncatedCoeff φ F (γ ξ) p x) (CA * pow2 j)) ∧
      k15eEnergy (P.filter (fun p ↦ Active U' x p))
        (fun ξ p ↦ untruncatedCoeff φ F (γ ξ) p x) (C3 * lam) ∧
      (∀ j, k15eREnergy Φ γ η φ F x
        (P.filter (fun p ↦ Active U' x p) \ removedBy (tB j x)) (CB * pow2 j)) ∧
      (∃ K : ℤ, ∀ k, K ≤ k → removedBy (tB k x) = ∅) := by
    have g1 := ae_all_iff.2 hEA
    have g2 := ae_all_iff.2 (fun j ↦ (htB j).2.2)
    filter_upwards [g1, hEA3, g2, hBev] with x a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  refine ⟨E, fun j ↦ ∫ x, coverCost (T j x), fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_, ?_⟩
  · obtain ⟨⟨c1, m1, cm1, ci1, cb1⟩, -, -⟩ := hTcov j
    exact ⟨T j, fun x ↦ s06_treeCover_mono (c1 x) ((hED j x).trans (hDT j x)), m1, cm1, ci1,
      cb1⟩
  · exact integral_nonneg (fun x ↦ s07_coverCost_nonneg _)
  · by_cases hjJ : j < J
    · refine ((hTcov j).2.1 hjJ).trans (le_of_eq ?_); ring
    · refine ((hTcov j).2.2 hjJ).1.trans ?_
      have : 0 ≤ CA * (pow2 j) ^ (-2:ℤ) * l2Sq F := by
        have := pow2_pos j; positivity
      nlinarith
  · exact ((hTcov j).2.2 (by omega)).2
  · filter_upwards [hgood] with x ⟨a1, a2, a3, a4⟩
    -- energies of the residual sets
    have hRU : ∀ j, k15eEnergy (R j x) (fun ξ p ↦ untruncatedCoeff φ F (γ ξ) p x)
        (CA * pow2 j) := by
      intro j
      by_cases hj : j < J
      · exact k15e_energy_mono (hRA j x hj) (a1 j)
      · refine k15e_energy_mono_e (by positivity) (hC3J.trans ?_)
          (k15e_energy_mono (hRsub j x) a2)
        exact mul_le_mul_of_nonneg_left (s06_pow2_mono (by omega)) hCA.le
    have hRR : ∀ j, k15eREnergy Φ γ η φ F x (R j x) (CB * pow2 j) :=
      fun j ↦ k15e_renergy_mono (hRB j x) (a3 j)
    refine ⟨fun j ↦ (hEsub j x).trans (hRsub (j+1) x), ?_, ?_⟩
    · intro j T' q hT' _
      have hkey := k15e_tree Φ γ η φ F x (by have := pow2_pos (j+1); positivity) (hRU (j+1))
        (hRR (j+1)) (hT'.trans (hEsub j x)) q
      have : CA * pow2 (j+1) + CB * pow2 (j+1) = 2 * (CA + CB) * pow2 j := by
        rw [s06_pow2_succ]; ring
      rw [this] at hkey
      exact hkey
    · intro T' q hT' hdisj _
      obtain ⟨K, hK⟩ := a4
      set K' := max K J with hK'
      have htop : T' ⊆ R K' x := by
        intro p hp
        rw [hR]
        refine Finset.mem_filter.2 ⟨hT' hp, fun k hk hpk ↦ ?_⟩
        rw [hD] at hpk
        have hkJ : ¬ k < J := by omega
        simp only [hkJ, ite_false, Finset.mem_union, Finset.notMem_empty, false_or,
          hK k (le_trans (le_max_left _ _) hk)] at hpk
      have hdown : ∀ m : ℕ, T' ⊆ R (K' - m) x := by
        intro m
        induction m with
        | zero => simpa using htop
        | succ m ih =>
          intro p hp
          by_contra hpn
          have h1 : p ∈ R (K' - ((m + 1 : ℕ) : ℤ) + 1) x := by
            have : K' - ((m + 1 : ℕ) : ℤ) + 1 = K' - (m : ℤ) := by push_cast; ring
            rw [this]; exact ih hp
          have h2 : p ∈ E (K' - ((m + 1 : ℕ) : ℤ)) x := by
            rw [hE]; exact Finset.mem_sdiff.2 ⟨h1, hpn⟩
          exact Finset.disjoint_left.1 (hdisj _) hp h2
      have hall : ∀ j ≤ K', T' ⊆ R j x := by
        intro j hj
        have := hdown (K' - j).toNat
        rwa [show K' - (((K' - j).toNat : ℕ) : ℤ) = j by omega] at this
      have hU0 : k15eEnergy T' (fun ξ p ↦ untruncatedCoeff φ F (γ ξ) p x) 0 :=
        k15e_energy_zero K' (fun j hj ↦ ⟨CA * pow2 j, by have := pow2_pos j; positivity,
          le_rfl, k15e_energy_mono (hall j hj) (hRU j)⟩)
      have hR0 : k15eREnergy Φ γ η φ F x T' 0 :=
        k15e_renergy_zero K' (fun j hj ↦ k15e_renergy_mono (hall j hj) (hRR j))
      have := k15e_tree Φ γ η φ F x le_rfl hU0 hR0 subset_rfl q
      rwa [add_zero] at this

lemma k15u_hmul_smul (c : ℂ) (m : ℝ → ℂ) (f : Plane → ℂ) (u : Plane) :
    horizontalMultiplier (fun ξ ↦ c * m ξ) f u = c * horizontalMultiplier m f u := by
  unfold horizontalMultiplier multiplier1 inverse1
  rw [← integral_const_mul]
  congr 1; funext ξ; ring

lemma k15u_coeff_smul (c : ℂ) (h φ : ℝ → ℂ) : coeff (fun y ↦ c * h y) φ = c * coeff h φ := by
  unfold coeff; rw [← integral_const_mul]; congr 1; funext y; ring

/-- Measurability (indeed continuity) in the frozen frequency of a high-pass packet
coefficient; adapted from `s04_cont` via `w08_T1` for the normalized symbol. -/
theorem k15u_coeff_meas (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (F : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ) (s x : ℝ) :
    Measurable (fun τ ↦ coeff (fun y ↦
      horizontalMultiplier (highHilbertSymbol Φ s τ) F (point x y)) φ0) := by
  have hΦcont : Continuous Φ := (hΦ.1 0).continuous
  obtain ⟨CΦ, hCΦ⟩ := hΦcont.bounded_above_of_compact_support hΦ.2.1
  set B : ℝ := 1 + |CΦ| with hBdef
  have hB : 0 < B := by positivity
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB.ne'
  set m : ℝ → ℝ → ℂ := fun τ ξ ↦ ((B : ℂ)⁻¹) * highHilbertSymbol Φ s τ ξ with hm
  have hhb : ∀ τ ξ, ‖highHilbertSymbol Φ s τ ξ‖ ≤ B := by
    intro τ ξ
    have h1 := w08_hilb_bound τ ξ
    have h2 : ‖Φ (s * (ξ - τ))‖ ≤ |CΦ| := (hCΦ _).trans (le_abs_self _)
    unfold highHilbertSymbol lowHilbertSymbol
    calc ‖hilbertSymbol τ ξ - hilbertSymbol τ ξ * Φ (s * (ξ - τ))‖
        ≤ ‖hilbertSymbol τ ξ‖ + ‖hilbertSymbol τ ξ‖ * ‖Φ (s * (ξ - τ))‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 1 + 1 * |CΦ| := by gcongr
      _ = B := by ring
  have hmb : ∀ τ ξ, ‖m τ ξ‖ ≤ 1 := by
    intro τ ξ
    simp only [hm, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    rw [inv_mul_le_iff₀ hB, mul_one]; exact hhb τ ξ
  have hmm : ∀ τ, Measurable (m τ) := by
    intro τ
    refine measurable_const.mul ?_
    unfold highHilbertSymbol lowHilbertSymbol
    exact (w08_hilb_meas τ).sub ((w08_hilb_meas τ).mul
      (hΦcont.measurable.comp ((measurable_id.sub measurable_const).const_mul s)))
  have e : (fun τ ↦ coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ s τ) F
      (point x y)) φ0) = fun τ ↦ (B : ℂ) *
        w08T φ0 (fun p ↦ m τ p.1 * 𝓕 (F : Plane → ℂ) (point p.1 p.2)) x := by
    funext τ
    rw [← w08_T1 F φ0 (m τ) (hmm τ) (hmb τ) x]
    have : highHilbertSymbol Φ s τ = fun ξ ↦ (B : ℂ) * m τ ξ := by
      funext ξ; simp only [hm]; field_simp
    rw [this]
    simp_rw [k15u_hmul_smul]
    rw [k15u_coeff_smul]
  rw [e]
  refine (Continuous.mul continuous_const ?_).measurable
  unfold w08T
  obtain ⟨hkc, hkb⟩ := w08_khat φ0 φ0.integrable
  set Cφ := ∫ v, ‖φ0 v‖
  rw [continuous_iff_continuousAt]
  intro τ0
  have hF2 := w08_F2_int F
  refine continuousAt_of_dominated (bound := fun p ↦ ‖𝓕 (F : Plane → ℂ) (point p.1 p.2)‖ * Cφ)
    (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ ?_) (hF2.norm.mul_const _) ?_
  · refine (((((hmm τ).comp measurable_fst).aestronglyMeasurable).mul hF2.1).mul
      ?_).mul ?_
    · exact (Complex.continuous_conj.comp (hkc.comp continuous_snd)).aestronglyMeasurable
    · exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun p ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_character, mul_one, Complex.norm_conj]
    calc ‖m τ p.1‖ * ‖𝓕 (F : Plane → ℂ) (point p.1 p.2)‖ * ‖fourier1 φ0 p.2‖
        ≤ 1 * ‖𝓕 (F : Plane → ℂ) (point p.1 p.2)‖ * Cφ := by
          gcongr
          · exact hmb τ p.1
          · exact hkb p.2
      _ = _ := by ring
  · filter_upwards [s04_ae_ne τ0] with p hp
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ continuousAt_const)
      continuousAt_const) continuousAt_const
    have hc : ContinuousAt (fun τ ↦ hilbertSymbol τ p.1) τ0 := by
      unfold hilbertSymbol
      refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
      show ContinuousAt (realSign ∘ fun τ : ℝ ↦ p.1 - τ) τ0
      exact ContinuousAt.comp (s04_realSign_contAt (p.1 - τ0) (sub_ne_zero.2 hp))
        (continuousAt_const.sub continuousAt_id)
    simp only [hm, highHilbertSymbol, lowHilbertSymbol]
    refine continuousAt_const.mul (hc.sub (hc.mul ?_))
    exact hΦcont.continuousAt.comp (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))

/-! ## 3. Slice mass decomposition for the generalized class -/

/-- The slice mass decomposition for `GenUniverse`. The parabolic argument uses the universe
hypothesis only through the common spatial/coarse grids and `band = 0`, which `GenUniverse`
also provides, so the same proof applies. -/
theorem k15u_mass (σ c : ℝ) (a : Fin 3) : ∃ C > 0, ∀ (P : Finset Tile)
    (N : Plane → ℝ) (G : Set Plane), GenUniverse σ c a P → Measurable N →
    MeasurableSet G → volume G < ∞ → ∃ layer : ℕ → ℝ → Finset Tile,
      (∀ k p, MeasurableSet {x | p ∈ layer k x}) ∧
      (∀ k, FiberCoverFor (layer k) (C*(2:ℝ)^k*volumeR G)) ∧
      ∀ᵐ x ∂volume,
        (∀ j k, j ≠ k → Disjoint (layer j x) (layer k x)) ∧
        (∀ k p, p ∈ layer k x → p ∈ P ∧
          ENNReal.ofReal ((2:ℝ)^(-((k+1:ℕ):ℤ))) < mass p (fun y ↦ N (point x y)) {y | point x y ∈ G} ∧
          mass p (fun y ↦ N (point x y)) {y | point x y ∈ G} ≤ ENNReal.ofReal ((2:ℝ)^(-(k:ℤ)))) ∧
        (∀ p ∈ P, 0 < mass p (fun y ↦ N (point x y)) {y | point x y ∈ G} → ∃ k, p ∈ layer k x) := by
  refine ⟨8, by norm_num, ?_⟩
  intro P N G hU hN hG hGf
  obtain ⟨-, -, -, -, -, ⟨r0, s0, hrs⟩, -⟩ := hU
  refine ⟨s01Layer P N G, fun k p ↦ s01_layer_meas hN hG P k p, fun k ↦ ?_, ?_⟩
  · set tops := fun x ↦ s01Tops P (s01WofF P (s01F P N G k x)) with htops
    have hmeasF := s01_F_meas hN hG P k
    have hcm : Measurable (fun x ↦ coverCost (tops x)) :=
      s01_fiber_measurable (s01F P N G k) hmeasF (fun v ↦ coverCost (s01Tops P (s01WofF P v)))
    have hgm : AEMeasurable (fun x ↦ volume (s01Fib G x)) := (s01_fib_meas hG).aemeasurable
    have hint : Integrable (fun x ↦ (volume (s01Fib G x)).toReal) :=
      integrable_toReal_of_lintegral_ne_top hgm (by rw [s01_lint hG]; exact hGf.ne)
    have hbound : ∀ x, coverCost (tops x) ≤ 7 * 2^k * (volume (s01Fib G x)).toReal := by
      intro x
      by_cases hx : volume (s01Fib G x) < ∞
      · exact s01_cost_le hN hG hx
      · have hW : s01WofF P (s01F P N G k x) = ∅ := by
          ext w
          simp only [s01_mem_W, Finset.notMem_empty, iff_false, not_exists, not_and]
          intro p hp
          exact absurd (s01_mem_layer.mp hp).1 hx
        have hS : s01Sel (s01WofF P (s01F P N G k x)) = ∅ := by
          rw [hW]; exact Finset.subset_empty.mp (s01_sel_spec ∅).1
        simp only [htops, s01_cost_eq, hS, Finset.sum_empty]
        positivity
    have hci : Integrable (fun x ↦ coverCost (tops x)) :=
      (hint.const_mul (7*2^k)).mono' hcm.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (s01_cost_nonneg _ _)]; exact hbound x)
    refine ⟨tops, fun x ↦ s01_treeCover hrs x, fun p ↦ ?_, hcm, hci, ?_⟩
    · exact s01_fiber_meas (s01F P N G k) hmeasF
        (fun v ↦ removedBy (s01Tops P (s01WofF P v))) {T | p ∈ T}
    · calc ∫ x, coverCost (tops x) ≤ ∫ x, 7 * 2^k * (volume (s01Fib G x)).toReal :=
            integral_mono hci (hint.const_mul _) hbound
        _ = 7 * 2^k * volumeR G := by
            rw [integral_const_mul, integral_toReal hgm (s01_ae_good hG hGf), s01_lint hG]; rfl
        _ ≤ 8 * 2^k * volumeR G := by
            have : 0 ≤ volumeR G := ENNReal.toReal_nonneg
            gcongr; norm_num
  · filter_upwards [s01_ae_good hG hGf] with x hx
    refine ⟨?_, ?_, ?_⟩
    · intro j k hjk
      rw [Finset.disjoint_left]
      intro p hj hk
      have h1 := s01_mem_layer.mp hj
      have h2 := s01_mem_layer.mp hk
      rcases lt_or_gt_of_ne hjk with h | h
      · exact absurd (h2.2.2.2.trans (s01_top_le_thr h)) (not_le.mpr h1.2.2.1)
      · exact absurd (h1.2.2.2.trans (s01_top_le_thr h)) (not_le.mpr h2.2.2.1)
    · intro k p hp
      have h := s01_mem_layer.mp hp
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    · intro p hp hpos
      obtain ⟨k, hk1, hk2⟩ := s01_exists_level hpos (s01_mass_le_one N G x p)
      exact ⟨k, s01_mem_layer.mpr ⟨hx, hp, hk1, hk2⟩⟩

/-! ## 4. Abstract layer bookkeeping (disjointified tree covers in absolute form) -/

lemma k15u_cover (Λ : Finset Tile → ℝ≥0∞)
    (hsplit : ∀ (S T : Finset Tile), Λ S ≤ Λ (S ∩ T) + Λ (S \ T))
    (hempty : Λ ∅ = 0) (S0 : Finset Tile) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (htree : ∀ (T : Finset Tile) q, T ⊆ S0 → IsTree T q → Λ T ≤ ENNReal.ofReal (Kc * q.I.length))
    (L : List (Top × Finset Tile)) :
    ∀ S : Finset Tile, S ⊆ S0 → (∀ t ∈ L, IsTree t.2 t.1) → (∀ p ∈ S, ∃ t ∈ L, p ∈ t.2) →
      Λ S ≤ ENNReal.ofReal (Kc * coverCost L) := by
  induction L with
  | nil =>
    intro S _ _ hcov
    have : S = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; obtain ⟨t, ht, _⟩ := hcov p hp; simp at ht
    subst this; simp [hempty]
  | cons t L ih =>
    intro S hS htr hcov
    refine (hsplit S t.2).trans ?_
    have hl1 : 0 ≤ Kc * t.1.I.length := mul_nonneg hKc (pow2_pos _).le
    have hl2 : 0 ≤ Kc * coverCost L := mul_nonneg hKc (s07_coverCost_nonneg _)
    rw [s07_coverCost_cons, mul_add, ENNReal.ofReal_add hl1 hl2]
    refine add_le_add ?_ ?_
    · refine htree _ _ (Finset.inter_subset_left.trans hS) ?_
      exact s07_isTree_mono Finset.inter_subset_right (htr t List.mem_cons_self)
    · refine ih _ (Finset.sdiff_subset.trans hS)
        (fun t' ht' ↦ htr t' (List.mem_cons_of_mem _ ht')) ?_
      intro p hp
      rw [Finset.mem_sdiff] at hp
      obtain ⟨t', ht', hpt'⟩ := hcov p hp.1
      rcases List.mem_cons.1 ht' with rfl | h
      · exact absurd hpt' hp.2
      · exact ⟨t', h, hpt'⟩

lemma k15u_label {ι : Type*} [DecidableEq ι] (Λ : Finset Tile → ℝ≥0∞)
    (hsplit : ∀ (S T : Finset Tile), Λ S ≤ Λ (S ∩ T) + Λ (S \ T))
    (hempty : Λ ∅ = 0) (lab : Tile → ι) :
    ∀ (I : Finset ι) (S : Finset Tile), (∀ p ∈ S, lab p ∈ I) →
      Λ S ≤ ∑ i ∈ I, Λ (S.filter (fun p ↦ lab p = i)) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro S hS
    have : S = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; simpa using hS p hp
    simp [this, hempty]
  | insert i I hi ih =>
    intro S hS
    rw [Finset.sum_insert hi]
    refine (hsplit S (S.filter (fun p ↦ lab p = i))).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
    · refine (ih _ ?_).trans (le_of_eq (Finset.sum_congr rfl fun j hj ↦ ?_))
      · intro p hp
        rw [Finset.mem_sdiff, Finset.mem_filter] at hp
        rcases Finset.mem_insert.1 (hS p hp.1) with h | h
        · exact absurd ⟨hp.1, h⟩ hp.2
        · exact h
      · congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun h ↦ hi ?_⟩, h2⟩
          rw [← h.2, h2]; exact hj

/-- The per-slice layer bookkeeping of the restricted model bound: zero-mass tiles, mass
layers, energy layers and the zero-energy residual, with the smaller tree covers
disjointified on each (mass, energy) layer. -/
lemma k15u_slice_abstract (Λ : Finset Tile → ℝ≥0∞)
    (hsplit : ∀ (S T : Finset Tile), Λ S ≤ Λ (S ∩ T) + Λ (S \ T))
    (hempty : Λ ∅ = 0) (A0 Z : Finset Tile)
    (M : ℕ → Finset Tile) (E : ℤ → Finset Tile)
    (tM : ℕ → List (Top × Finset Tile)) (tE : ℤ → List (Top × Finset Tile))
    (hM : ∀ k, TreeCover (M k) (tM k)) (hE : ∀ j, TreeCover (E j) (tE j))
    (K : ℝ) (hK : 0 ≤ K)
    (hcov : ∀ p ∈ A0, p ∉ Z → ∃ k, p ∈ M k)
    (hZ : Λ (A0 ∩ Z) = 0)
    (htree : ∀ j k (T : Finset Tile) q, T ⊆ M k → T ⊆ E j → IsTree T q →
      Λ T ≤ ENNReal.ofReal (K * pow2 j * (2:ℝ)^(-(k:ℤ)) * q.I.length))
    (hres : ∀ k (T : Finset Tile) q, T ⊆ A0 → T ⊆ M k → (∀ j, Disjoint T (E j)) →
      IsTree T q → Λ T = 0) :
    Λ A0 ≤ ∑' jk : ℤ × ℕ, ENNReal.ofReal (K * (pow2 jk.1 * (2:ℝ)^(-(jk.2:ℤ)) *
      min (coverCost (tM jk.2)) (coverCost (tE jk.1)))) := by
  set A1 := A0 \ Z with hA1
  set kLab : Tile → ℕ := fun p ↦ if h : ∃ k, p ∈ M k then h.choose else 0 with hkLab
  set jLab : Tile → ℤ := fun p ↦ if h : ∃ j, p ∈ E j then h.choose else 0 with hjLab
  have hkspec : ∀ p ∈ A1, p ∈ M (kLab p) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have h := hcov p hp.1 hp.2
    simp only [hkLab, h, dite_true]
    exact h.choose_spec
  have hjspec : ∀ p, (∃ j, p ∈ E j) → p ∈ E (jLab p) := by
    intro p h
    simp only [hjLab, h, dite_true]
    exact h.choose_spec
  set A2 := A1.filter (fun p ↦ ∃ j, p ∈ E j) with hA2
  set R := A1 \ A2 with hR
  have hRmem : ∀ p ∈ R, p ∈ A0 ∧ p ∈ A1 ∧ ∀ j, p ∉ E j := by
    intro p hp
    rw [hR, Finset.mem_sdiff, hA2, Finset.mem_filter] at hp
    refine ⟨(Finset.mem_sdiff.1 hp.1).1, hp.1, fun j hj ↦ hp.2 ⟨hp.1, j, hj⟩⟩
  -- the residual has zero contribution
  have hRk : ∀ k (S0 : Finset Tile), (∀ p ∈ S0, p ∈ R ∧ kLab p = k) → Λ S0 ≤ 0 := by
    intro k S0 hS0
    have hsub : S0 ⊆ M k := by
      intro p hp
      obtain ⟨hpR, hk⟩ := hS0 p hp
      exact hk ▸ hkspec p (hRmem p hpR).2.1
    have := k15u_cover Λ hsplit hempty S0 0 le_rfl
      (fun T q hT hTq ↦ by
        rw [hres k T q (fun p hp ↦ (hRmem p (hS0 p (hT hp)).1).1) (hT.trans hsub) ?_ hTq]
        · exact bot_le
        · intro j
          rw [Finset.disjoint_left]
          intro p hp hpE
          exact (hRmem p (hS0 p (hT hp)).1).2.2 j hpE)
      (tM k) _ subset_rfl (hM k).1 (fun p hp ↦ (hM k).2 p (hsub hp))
    exact this.trans (by simp)
  have hR0 : Λ R ≤ 0 := by
    refine (k15u_label Λ hsplit hempty kLab (R.image kLab) R
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun k _ ↦ le_antisymm ?_ bot_le
    exact hRk k _ (fun p hp ↦ Finset.mem_filter.1 hp)
  -- the energy layers
  set lab : Tile → ℤ × ℕ := fun p ↦ (jLab p, kLab p) with hlab
  have hlayer : ∀ j k (S0 : Finset Tile), (∀ p ∈ S0, p ∈ A2 ∧ lab p = (j, k)) →
      Λ S0 ≤ ENNReal.ofReal (K * (pow2 j * (2:ℝ)^(-(k:ℤ)) *
        min (coverCost (tM k)) (coverCost (tE j)))) := by
    intro j k S0 hS0
    have hSM : S0 ⊆ M k := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hS0 p hp
      rw [hA2, Finset.mem_filter] at hp1
      have : kLab p = k := (Prod.mk.inj hp2).2
      exact this ▸ hkspec p hp1.1
    have hSE : S0 ⊆ E j := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hS0 p hp
      rw [hA2, Finset.mem_filter] at hp1
      have : jLab p = j := (Prod.mk.inj hp2).1
      exact this ▸ hjspec p hp1.2
    have hKc : 0 ≤ K * pow2 j * (2:ℝ)^(-(k:ℤ)) := by
      have := pow2_pos j; positivity
    have htr : ∀ (T : Finset Tile) q, T ⊆ S0 → IsTree T q →
        Λ T ≤ ENNReal.ofReal (K * pow2 j * (2:ℝ)^(-(k:ℤ)) * q.I.length) :=
      fun T q hT hTq ↦ htree j k T q (hT.trans hSM) (hT.trans hSE) hTq
    have h1 := k15u_cover Λ hsplit hempty S0 _ hKc htr (tM k) S0 subset_rfl (hM k).1
      (fun p hp ↦ (hM k).2 p (hSM hp))
    have h2 := k15u_cover Λ hsplit hempty S0 _ hKc htr (tE j) S0 subset_rfl (hE j).1
      (fun p hp ↦ (hE j).2 p (hSE hp))
    have := le_min h1 h2
    rw [← ENNReal.ofReal_min, ← mul_min_of_nonneg _ _ hKc] at this
    refine this.trans (le_of_eq ?_)
    congr 1; ring
  have hA2b : Λ A2 ≤ ∑' jk : ℤ × ℕ, ENNReal.ofReal (K * (pow2 jk.1 * (2:ℝ)^(-(jk.2:ℤ)) *
      min (coverCost (tM jk.2)) (coverCost (tE jk.1)))) := by
    refine (k15u_label Λ hsplit hempty lab (A2.image lab) A2
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)).trans ?_
    refine le_trans (Finset.sum_le_sum fun jk _ ↦ ?_) (ENNReal.sum_le_tsum _)
    exact hlayer jk.1 jk.2 _ (fun p hp ↦ Finset.mem_filter.1 hp)
  have hA12 : A1 ∩ A2 = A2 := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
  calc Λ A0 ≤ Λ (A0 ∩ Z) + Λ A1 := hsplit A0 Z
    _ ≤ 0 + (Λ A2 + Λ R) := by
      refine add_le_add (le_of_eq hZ) ?_
      have := hsplit A1 A2
      rwa [hA12] at this
    _ ≤ _ := by
      rw [zero_add]
      calc Λ A2 + Λ R ≤ _ + 0 := add_le_add hA2b hR0
        _ = _ := add_zero _

/-! ## 5. The concrete slice functional -/

/-- The absolute slice pairing of the model restricted to a finite tile set `S`. -/
def k15uLam (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (φ ψ : Tile → SchwartzMap ℝ ℂ) (N : Plane → ℝ)
    (F : Plane → ℂ) (g : Plane → ℂ) (x : ℝ) (S : Finset Tile) : ℝ≥0∞ :=
  ∫⁻ y, ‖genFiniteModelMode ν Φ γ S φ ψ N F (point x y)‖ₑ * ‖g (point x y)‖ₑ

lemma k15u_mode_split (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (φ ψ : Tile → SchwartzMap ℝ ℂ)
    (N : Plane → ℝ) (F : Plane → ℂ) (S T : Finset Tile) (u : Plane) :
    genFiniteModelMode ν Φ γ S φ ψ N F u =
      genFiniteModelMode ν Φ γ (S ∩ T) φ ψ N F u + genFiniteModelMode ν Φ γ (S \ T) φ ψ N F u := by
  unfold genFiniteModelMode
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T).symm, Finset.union_comm,
    Finset.sdiff_union_inter]

lemma k15u_mode_congr (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (φ ψ : Tile → SchwartzMap ℝ ℂ)
    (N N' : Plane → ℝ) (F : Plane → ℂ) (S : Finset Tile) (u : Plane) (h : N u = N' u) :
    genFiniteModelMode ν Φ γ S φ ψ N F u = genFiniteModelMode ν Φ γ S φ ψ N' F u := by
  simp [genFiniteModelMode, genFiniteModel, h]

lemma k15u_lam_empty (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (φ ψ : Tile → SchwartzMap ℝ ℂ)
    (N : Plane → ℝ) (F : Plane → ℂ) (g : Plane → ℂ) (x : ℝ) :
    k15uLam ν Φ γ φ ψ N F g x ∅ = 0 := by
  simp [k15uLam, genFiniteModelMode]

lemma k15u_lam_split (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (φ ψ : Tile → SchwartzMap ℝ ℂ)
    (N : Plane → ℝ) (F : Plane → ℂ) (g : Plane → ℂ) (x : ℝ)
    (hm : ∀ S : Finset Tile, Measurable (fun y ↦ genFiniteModelMode ν Φ γ S φ ψ N F (point x y)))
    (hg : Measurable g) (S T : Finset Tile) :
    k15uLam ν Φ γ φ ψ N F g x S ≤
      k15uLam ν Φ γ φ ψ N F g x (S ∩ T) + k15uLam ν Φ γ φ ψ N F g x (S \ T) := by
  unfold k15uLam
  have hmeas : Measurable (fun y ↦
      ‖genFiniteModelMode ν Φ γ (S ∩ T) φ ψ N F (point x y)‖ₑ * ‖g (point x y)‖ₑ) :=
    ((hm (S ∩ T)).enorm).mul ((hg.comp (v07_point_meas_left x)).enorm)
  rw [← lintegral_add_left hmeas]
  refine lintegral_mono fun y ↦ ?_
  rw [k15u_mode_split ν Φ γ φ ψ N F S T, ← add_mul]
  gcongr
  exact enorm_add_le _ _

lemma k15u_omega_sub {σ c : ℝ} {p : Tile} (hp : ValidTileS σ c p) :
    p.omega.set ⊆ p.coarse.set := by
  refine Subset.trans ?_ hp.2.2.2.2.2.1
  intro y hy
  have hl : 0 < p.omega.length := pow2_pos _
  simp only [Cell.set, Cell.dilate, Cell.center, mem_Ico] at hy ⊢
  constructor <;> linarith [hy.1, hy.2]

lemma k15u_dilate_cover (I : Cell) (y : ℝ) : ∃ r : ℕ, y ∈ I.dilate ((2:ℝ)^r) := by
  have hl : 0 < I.length := pow2_pos _
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2 * |y - I.center| / I.length) (by norm_num : (1:ℝ) < 2)
  refine ⟨r, ?_⟩
  have h1 : 2 * |y - I.center| < (2:ℝ)^r * I.length := by
    rwa [div_lt_iff₀ hl] at hr
  have h2 := abs_lt.1 (show |y - I.center| < (2:ℝ)^r * I.length / 2 by linarith)
  simp only [Cell.dilate, mem_Ico]
  constructor <;> linarith [h2.1, h2.2]

lemma k15u_mass_null {σ c : ℝ} {p : Tile} (hp : ValidTileS σ c p) (N : ℝ → ℝ) (G : Set ℝ)
    (h : mass p N G = 0) : volume ({y | N y ∈ p.coarse.set} ∩ G) = 0 := by
  have hcond : p.le p ∧ p.I.grid = p.I.grid ∧ p.coarse.grid = p.coarse.grid ∧
      p.coarse.k = 14 - p.I.k := ⟨⟨rfl, subset_rfl, subset_rfl⟩, rfl, rfl, hp.2.2.2.2.1⟩
  have hr : ∀ r : ℕ, volume ({y | N y ∈ p.coarse.set} ∩ G ∩ p.I.dilate ((2:ℝ)^r)) = 0 := by
    intro r
    unfold mass at h
    have h2 := (ENNReal.iSup_eq_zero.1 ((ENNReal.iSup_eq_zero.1 (ENNReal.iSup_eq_zero.1 h p))
      hcond)) r
    rw [ENNReal.div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (ENNReal.ofReal_pos.2 (by positivity)).ne'
      · exact h3
    · exact absurd h2 ENNReal.ofReal_ne_top
  have hU : {y | N y ∈ p.coarse.set} ∩ G =
      ⋃ r : ℕ, ({y | N y ∈ p.coarse.set} ∩ G ∩ p.I.dilate ((2:ℝ)^r)) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hy
      obtain ⟨r, hr⟩ := k15u_dilate_cover p.I y
      exact ⟨r, hy, hr⟩
    · rintro ⟨r, hy, -⟩; exact hy
  rw [hU]
  exact measure_iUnion_null hr

lemma k15u_lam_zero (σ c : ℝ) (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (φ ψ : Tile → SchwartzMap ℝ ℂ)
    (N : Plane → ℝ) (F : Plane → ℂ) (g : Plane → ℂ) (G : Set Plane) (x : ℝ) (S : Finset Tile)
    (hval : ∀ p ∈ S, ValidTileS σ c p) (hdom : dominated g G)
    (hz : ∀ p ∈ S, mass p (fun y ↦ N (point x y)) {y | point x y ∈ G} = 0) :
    k15uLam ν Φ γ φ ψ N F g x S = 0 := by
  set B := ⋃ p ∈ S, ({y | N (point x y) ∈ p.coarse.set} ∩ {y | point x y ∈ G}) with hB
  have hB0 : volume B = 0 :=
    (measure_biUnion_null_iff S.countable_toSet).2 fun p hp ↦ k15u_mass_null (hval p hp) _ _ (hz p hp)
  have hae : ∀ᵐ y ∂volume,
      ‖genFiniteModelMode ν Φ γ S φ ψ N F (point x y)‖ₑ * ‖g (point x y)‖ₑ = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hB0
    simp only [Set.mem_ofPred_eq, mul_eq_zero, not_or, enorm_eq_zero] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hG : point x y ∈ G := by
      by_contra hn
      have := hdom (point x y)
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hn)] at this
      exact hy2 (norm_le_zero_iff.1 this)
    by_contra hnot
    apply hy1
    unfold genFiniteModelMode
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hω : N (point x y) ∉ p.omega.set := by
      intro hm
      exact hnot (mem_biUnion hp ⟨k15u_omega_sub (hval p hp) hm, hG⟩)
    simp [genFiniteModel, hω]
  unfold k15uLam
  rw [lintegral_congr_ae hae, lintegral_zero]

lemma k15u_slice_meas (σ : ℝ) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ) (Φ : ℝ → ℂ)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (ν : ℤ) (S : Finset Tile) (φ ψ : Tile → SchwartzMap ℝ ℂ)
    (N : Plane → ℝ) (hN : Measurable N) (hNr : ∀ u, N u ∈ Icc 1 4) (F : SchwartzMap Plane ℂ)
    (x : ℝ) : Measurable (fun y ↦ genFiniteModelMode ν Φ γ S φ ψ N F (point x y)) := by
  have hγN : ∀ u, γ (N u) = clampCurve γ (N u) := fun u ↦
    (k08_clamp_eq γ _ ⟨by linarith [(hNr u).1], by linarith [(hNr u).2]⟩).symm
  have hNx : Measurable (fun y ↦ N (point x y)) := hN.comp (v07_point_meas_left x)
  unfold genFiniteModelMode genFiniteModel
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  simp only [Finset.sum_singleton, hγN, o03_point0, o03_point1]
  refine Measurable.mul ?_ ?_
  · exact continuous_character.measurable.comp
      (((measurable_const.mul (hNx.sub measurable_const))).div_const _)
  · refine Measurable.ite (hNx measurableSet_Ico) (Measurable.mul ?_ ?_) measurable_const
    · exact (k15u_coeff_meas Φ hΦ F (φ p) p.I.length x).comp
        ((k08_clamp_cont σ γ hγ).measurable.comp hNx)
    · exact (ψ p).continuous.measurable

lemma k15u_int_min (a b : ℝ → ℝ) (ha : Integrable a) (hb : Integrable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (c : ℝ) (hc : 0 ≤ c) (A B : ℝ)
    (hA : ∫ x, a x ≤ A) (hB : ∫ x, b x ≤ B) :
    ∫⁻ x, ENNReal.ofReal (c * min (a x) (b x)) ≤ ENNReal.ofReal (c * min A B) := by
  rw [mul_min_of_nonneg _ _ hc, ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · calc ∫⁻ x, ENNReal.ofReal (c * min (a x) (b x)) ≤ ∫⁻ x, ENNReal.ofReal (c * a x) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hc)
      _ = ENNReal.ofReal (∫ x, c * a x) :=
          (ofReal_integral_eq_lintegral_ofReal (ha.const_mul c)
            (Eventually.of_forall fun x ↦ mul_nonneg hc (ha0 x))).symm
      _ ≤ _ := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA hc)
  · calc ∫⁻ x, ENNReal.ofReal (c * min (a x) (b x)) ≤ ∫⁻ x, ENNReal.ofReal (c * b x) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)
      _ = ENNReal.ofReal (∫ x, c * b x) :=
          (ofReal_integral_eq_lintegral_ofReal (hb.const_mul c)
            (Eventually.of_forall fun x ↦ mul_nonneg hc (hb0 x))).symm
      _ ≤ _ := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB hc)

lemma k15u_genPF_sub {A σ c : ℝ} {a : Fin 3} {P T : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (h : GenPacketFamily A σ c a P φ) (hT : T ⊆ P) : GenPacketFamily A σ c a T φ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, ⟨r, s, h6⟩, h7⟩, hA, h8⟩ := h
  exact ⟨⟨h1, h2, h3, h4, fun p hp ↦ h5 p (hT hp), ⟨r, s, fun p hp ↦ h6 p (hT hp)⟩,
    fun p hp ↦ h7 p (hT hp)⟩, hA, fun p hp ↦ h8 p (hT hp)⟩

lemma k15u_tonelli (H : Plane → ℝ≥0∞) : ∫⁻ u, H u ≤ ∫⁻ x, ∫⁻ y, H (point x y) := by
  rw [← v07_P_mp.lintegral_comp_emb v07P.measurableEmbedding, Measure.volume_eq_prod]
  exact lintegral_prod_le (fun z ↦ H (v07P z))

/-! ## 6. The unit-band layer estimate -/

/-- The unit-band active estimate with its mass/energy layer data (intersect the mass layer
`M_μ` with the energy layer `P_e`, disjointify the mass and energy covers; the mass bound and
the count `N(e)` give `|⟨Tf,g⟩| ≤ C Σ_e Σ_μ e μ min(|G|/μ, N(e))`, with
`e = 2^j`, `μ = 2^{-k}`), for one band in band coordinates: the input is the rescaled
`f_i ∘ D_{-ℓ}`, activity is against the rescaled exceptional set of the whole family, the
selector `Nu` is unit-band on `Gu`. Ingredients: the slice mass decomposition `k15u_mass`
(mass layers, cost `Cm 2^k |Gu|`); the untruncated four-family removal (low count
`Ce 2^{-2j} ‖f‖²`) and the remainder counts (high count `Cr 2^{-2j} ‖f‖² (λ/2^j)^{2(r-1)}`),
using `RemainderEnvironment` for the rescaled input (box and slice parts of the exceptional
set, transported by `D_ℓ`), glued at the join `J`, `a₀ λ ≤ 2^J` (`k15u_energy_layers`); the
active untruncated energy bound `≤ Cλ`; and the generalized slice tree bound `k15t_core`
(decoupling by `bounded_shift_smooth_decoupling`, `(1+|ν|)` loss). -/
theorem k15c_unit_layers (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (hA : 0 < A) (hγ : OrientedCurve σ γ) (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1))
    (hc : 512 ≤ c) (hc' : c < 2048)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1)
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ a₀ Cm Ce Cr K : ℝ, 0 < a₀ ∧ 0 < Cm ∧ 0 < Ce ∧ 0 < Cr ∧ 0 < K ∧
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ) (J ν : ℤ)
      (P : Finset Tile) (φ ψ : Tile → SchwartzMap ℝ ℂ) (Nu : Plane → ℝ) (Gu : Set Plane)
      (gu : Plane → ℂ),
    0 < lam → volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ → a₀ * lam ≤ pow2 J →
    GenPacketFamily A σ c a P φ → GenPacketFamily A σ c a P ψ →
    Measurable Nu → (∀ u ∈ Gu, Nu u ∈ Icc 1 4) →
    MeasurableSet Gu → volume Gu < ∞ → Measurable gu → dominated gu Gu →
    ∃ (Am : ℕ → ℝ) (Ne : ℤ → ℝ),
      (∀ k, 0 ≤ Am k ∧ Am k ≤ Cm * 2 ^ k * volumeR Gu) ∧ (∀ j, 0 ≤ Ne j) ∧
      (∀ j, j ≤ J → Ne j ≤ Ce * (pow2 j) ^ (-2:ℤ) *
        l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u))) ∧
      (∀ j, J < j → Ne j ≤ Cr * (pow2 j) ^ (-2:ℤ) *
        l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) * (lam / pow2 j) ^ (2 * (r - 1))) ∧
      (∫⁻ u, ‖k15cUnitAct ν Φ γ P φ ψ
          (k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam)) Nu
          (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) u‖ₑ * ‖gu u‖ₑ) ≤
        ENNReal.ofReal (K * (1 + |(ν : ℝ)|)) *
          ∑' jk : ℤ × ℕ, ENNReal.ofReal (pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) *
            min (Am jk.2) (Ne jk.1)) := by
  obtain ⟨η, hη⟩ := k15u_dec_exists Φ hΦ h1
  obtain ⟨Ct, hCt, htree⟩ := k15u_tree A σ c a γ Φ η hγ hΦ hη
  obtain ⟨a₀, Ce, Cr, Ee, ha₀, hCe, hCr, hEe, hen⟩ :=
    k15u_energy_layers A σ c a γ e₀ e₁ Φ η hA hγ he hc hc' hΦ h1 hη r hr
  obtain ⟨Cm, hCm, hmass⟩ := k15u_mass σ c a
  refine ⟨a₀, Cm, Ce, Cr, Ct * Ee, ha₀, hCm, hCe, hCr, mul_pos hCt hEe, ?_⟩
  intro n f i ell lam J ν P φ ψ Nu Gu gu hlam hUf hJ hPφ hPψ hNu hNuG hGu hGuf hgu hdom
  set U' := k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) with hU'
  set FS : SchwartzMap Plane ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (k15uCLE e₀ e₁ (-ell)) (f i) with hFS
  have hFSeq : (⇑FS : Plane → ℂ) = fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u) := by
    funext u
    rw [hFS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      k15uCLE_apply]
  set Nu' : Plane → ℝ := fun u ↦ if u ∈ Gu then Nu u else 1 with hNu'
  have hNu'm : Measurable Nu' := Measurable.ite hGu hNu measurable_const
  have hNu'r : ∀ u, Nu' u ∈ Icc 1 4 := by
    intro u
    by_cases h : u ∈ Gu
    · simp only [hNu', h, ite_true]; exact hNuG u h
    · simp only [hNu', h, ite_false]; norm_num
  obtain ⟨E, Ne, hEcov, hNe0, hlow, hhigh, hEae⟩ := hen n f i ell lam J P φ hlam hUf hJ hPφ
  obtain ⟨M, -, hMcov, hMae⟩ := hmass P Nu' Gu hPφ.1 hNu'm hGu hGuf
  choose tM htM using hMcov
  choose tE htE using hEcov
  refine ⟨fun k ↦ Cm * 2 ^ k * volumeR Gu, Ne,
    fun k ↦ ⟨by have : 0 ≤ volumeR Gu := ENNReal.toReal_nonneg; positivity, le_rfl⟩,
    hNe0, hlow, hhigh, ?_⟩
  set K := Ct * Ee with hK
  have hν : 0 ≤ 1 + |(ν:ℝ)| := by positivity
  -- the dominating layer functions
  set H : ℤ × ℕ → ℝ → ℝ≥0∞ := fun jk x ↦ ENNReal.ofReal (K * (1 + |(ν : ℝ)|)) *
    ENNReal.ofReal (pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) *
      min (coverCost (tM jk.2 x)) (coverCost (tE jk.1 x))) with hH
  have hHm : ∀ jk, Measurable (H jk) := fun jk ↦
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((htM jk.2).2.2.1.min (htE jk.1).2.2.1)))
  -- step 1: replace `Nu` by `Nu'` and the input by the Schwartz function `FS`
  have hstep1 : ∀ u, ‖k15cUnitAct ν Φ γ P φ ψ U' Nu
      (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) u‖ₑ * ‖gu u‖ₑ =
      ‖genFiniteModelMode ν Φ γ (P.filter (fun p ↦ Active U' (u 0) p)) φ ψ Nu' FS u‖ₑ *
        ‖gu u‖ₑ := by
    intro u
    by_cases hu : u ∈ Gu
    · unfold k15cUnitAct
      rw [hFSeq, k15u_mode_congr ν Φ γ φ ψ Nu Nu' _ _ u (by simp only [hNu', hu, ite_true])]
    · have : ‖gu u‖ₑ = 0 := by
        have := hdom u
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hu)] at this
        exact enorm_eq_zero.2 (norm_le_zero_iff.1 this)
      rw [this, mul_zero, mul_zero]
  -- step 3: the slice estimate
  have hslice : ∀ᵐ x ∂volume,
      (∫⁻ y, ‖genFiniteModelMode ν Φ γ (P.filter (fun p ↦ Active U' ((point x y) 0) p)) φ ψ
        Nu' FS (point x y)‖ₑ * ‖gu (point x y)‖ₑ) ≤ ∑' jk, H jk x := by
    filter_upwards [hMae, hEae, s01_ae_good hGu hGuf] with x hMx hEx hGx
    obtain ⟨-, hMx2, hMx3⟩ := hMx
    obtain ⟨hEx1, hEx2, hEx3⟩ := hEx
    have hmeas : ∀ S : Finset Tile,
        Measurable (fun y ↦ genFiniteModelMode ν Φ γ S φ ψ Nu' FS (point x y)) :=
      fun S ↦ k15u_slice_meas σ γ hγ Φ hΦ ν S φ ψ Nu' hNu'm hNu'r FS x
    set Λ := k15uLam ν Φ γ φ ψ Nu' FS gu x with hΛ
    set A0 := P.filter (fun p ↦ Active U' x p) with hA0
    have hinner : (∫⁻ y, ‖genFiniteModelMode ν Φ γ (P.filter (fun p ↦ Active U' ((point x y) 0) p))
        φ ψ Nu' FS (point x y)‖ₑ * ‖gu (point x y)‖ₑ) = Λ A0 := by
      simp only [hΛ, k15uLam, o03_point0, hA0]
    rw [hinner]
    set Gx := {y | point x y ∈ Gu} with hGxdef
    have hGxm : MeasurableSet Gx := s08_slice_meas hGu x
    have hgx : Measurable (fun y ↦ gu (point x y)) := hgu.comp (v07_point_meas_left x)
    have hdomx : dominated (fun y ↦ gu (point x y)) Gx := by
      intro y; exact hdom (point x y)
    have hMP : ∀ k, M k x ⊆ P := fun k p hp ↦ (hMx2 k p hp).1
    have key := k15u_slice_abstract Λ
      (fun S T ↦ k15u_lam_split ν Φ γ φ ψ Nu' FS gu x hmeas hgu S T)
      (k15u_lam_empty ν Φ γ φ ψ Nu' FS gu x) A0
      (A0.filter (fun p ↦ mass p (fun y ↦ Nu' (point x y)) Gx = 0))
      (fun k ↦ M k x) (fun j ↦ E j x) (fun k ↦ tM k x) (fun j ↦ tE j x)
      (fun k ↦ (htM k).1 x) (fun j ↦ (htE j).1 x) (K * (1 + |(ν:ℝ)|))
      (mul_nonneg (mul_pos hCt hEe).le hν)
      ?_ ?_ ?_ ?_
    · refine key.trans (le_of_eq (tsum_congr fun jk ↦ ?_))
      simp only [hH]
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_pos hCt hEe).le hν)]
    · intro p hp hpZ
      have hpos : 0 < mass p (fun y ↦ Nu' (point x y)) Gx := by
        refine pos_iff_ne_zero.2 fun h0 ↦ hpZ (Finset.mem_filter.2 ⟨hp, h0⟩)
      exact hMx3 p (Finset.mem_filter.1 hp).1 hpos
    · refine k15u_lam_zero σ c ν Φ γ φ ψ Nu' FS gu Gu x _ ?_ hdom ?_
      · intro p hp
        exact hPφ.1.2.2.2.2.1 p (Finset.mem_filter.1 (Finset.mem_inter.1 hp).1).1
      · intro p hp
        exact (Finset.mem_filter.1 (Finset.mem_inter.1 hp).2).2
    · intro j k T q hTM hTE hTq
      have hTP : T ⊆ P := hTM.trans (hMP k)
      have hmb : MassBound T (fun y ↦ Nu' (point x y)) Gx ((2:ℝ)^(-(k:ℤ))) :=
        fun p hp ↦ (hMx2 k p (hTM hp)).2.2
      have hen' : k15uTreeEnergy Φ γ η φ FS T q x (Ee * pow2 j) := by
        rw [hFSeq]; exact hEx2 j T q hTE hTq
      have := htree T φ ψ q FS x Nu' Gx (fun y ↦ gu (point x y)) (Ee * pow2 j)
        ((2:ℝ)^(-(k:ℤ))) ν (k15u_genPF_sub hPφ hTP) (k15u_genPF_sub hPψ hTP) hTq hNu'm hNu'r
        hGxm hGx hgx hdomx (mul_nonneg hEe.le (pow2_pos j).le) (by positivity) hmb hen'
      refine this.trans (le_of_eq ?_)
      congr 1; rw [hK]; ring
    · intro k T q hTA hTM hTdisj hTq
      have hTP : T ⊆ P := hTM.trans (hMP k)
      have hmb : MassBound T (fun y ↦ Nu' (point x y)) Gx ((2:ℝ)^(-(k:ℤ))) :=
        fun p hp ↦ (hMx2 k p (hTM hp)).2.2
      have hen' : k15uTreeEnergy Φ γ η φ FS T q x 0 := by
        rw [hFSeq]; exact hEx3 T q hTA hTdisj hTq
      have := htree T φ ψ q FS x Nu' Gx (fun y ↦ gu (point x y)) 0
        ((2:ℝ)^(-(k:ℤ))) ν (k15u_genPF_sub hPφ hTP) (k15u_genPF_sub hPψ hTP) hTq hNu'm hNu'r
        hGxm hGx hgx hdomx le_rfl (by positivity) hmb hen'
      simp only [mul_zero, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this
      exact this
  -- assembly
  calc (∫⁻ u, ‖k15cUnitAct ν Φ γ P φ ψ U' Nu
          (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) u‖ₑ * ‖gu u‖ₑ)
      = ∫⁻ u, ‖genFiniteModelMode ν Φ γ (P.filter (fun p ↦ Active U' (u 0) p)) φ ψ Nu' FS u‖ₑ *
          ‖gu u‖ₑ := lintegral_congr fun u ↦ hstep1 u
    _ ≤ ∫⁻ x, ∫⁻ y, ‖genFiniteModelMode ν Φ γ
          (P.filter (fun p ↦ Active U' ((point x y) 0) p)) φ ψ Nu' FS (point x y)‖ₑ *
          ‖gu (point x y)‖ₑ := k15u_tonelli _
    _ ≤ ∫⁻ x, ∑' jk, H jk x := lintegral_mono_ae hslice
    _ = ∑' jk, ∫⁻ x, H jk x := lintegral_tsum fun jk ↦ (hHm jk).aemeasurable
    _ = ENNReal.ofReal (K * (1 + |(ν : ℝ)|)) * ∑' jk : ℤ × ℕ, ∫⁻ x,
          ENNReal.ofReal (pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) *
            min (coverCost (tM jk.2 x)) (coverCost (tE jk.1 x))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun jk ↦ ?_
        simp only [hH]
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((htM jk.2).2.2.1.min (htE jk.1).2.2.1)))
    _ ≤ _ := by
        gcongr with jk
        exact k15u_int_min _ _ (htM jk.2).2.2.2.1 (htE jk.1).2.2.2.1
          (fun x ↦ s07_coverCost_nonneg _) (fun x ↦ s07_coverCost_nonneg _) _
          (by have := pow2_pos jk.1; positivity) _ _ (htM jk.2).2.2.2.2 (htE jk.1).2.2.2.2

/-! ## 4. Assembly of the active part: band rescaling, band summation and
`mass_energy_double_sum` -/

lemma k15c_sum_min {ι : Type*} (s : Finset ι) (κ x y : ι → ℝ) (hκ : ∀ i, 0 ≤ κ i) :
    ∑ i ∈ s, κ i * min (x i) (y i) ≤ min (∑ i ∈ s, κ i * x i) (∑ i ∈ s, κ i * y i) :=
  le_min (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hκ i))
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) (hκ i))

lemma k15c_dyadic (x : ℝ) (hx : 0 < x) : ∃ J : ℤ, x ≤ pow2 J ∧ pow2 J < 2 * x := by
  refine ⟨Int.clog 2 x, ?_, ?_⟩
  · have := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) x
    simpa [pow2] using this
  · have := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) hx
    rw [zpow_sub_one₀ (by norm_num)] at this
    unfold pow2
    push_cast at this
    linarith

lemma k15c_tsum_le (X : ℤ × ℕ → ℝ) (hX : ∀ jk, 0 ≤ X jk) (M : ℝ)
    (h : ∀ (js : Finset ℤ) (ks : Finset ℕ), ∑ j ∈ js, ∑ k ∈ ks, X (j, k) ≤ M) :
    ∑' jk, ENNReal.ofReal (X jk) ≤ ENNReal.ofReal M := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hsub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun jk hjk ↦
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hjk, Finset.mem_image_of_mem _ hjk⟩
  calc ∑ jk ∈ s, ENNReal.ofReal (X jk)
      ≤ ∑ jk ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), ENNReal.ofReal (X jk) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ jk ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), X jk) :=
        (ENNReal.ofReal_sum_of_nonneg fun jk _ ↦ hX jk).symm
    _ ≤ ENNReal.ofReal M := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_product]; exact h _ _

lemma k15c_vol_le_sum {n : ℕ} (band : Plane → Fin n) :
    (volume : Measure Plane) ≤ ∑ i, volume.restrict {x | band x = i} := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.restrict_apply hs]
  calc volume s ≤ volume (⋃ i, s ∩ {x | band x = i}) :=
        measure_mono (fun x hx ↦ mem_iUnion.2 ⟨band x, hx, rfl⟩)
    _ ≤ ∑ i, volume (s ∩ {x | band x = i}) := measure_iUnion_fintype_le _ _

lemma k15c_sum_band_vol {n : ℕ} (band : Plane → Fin n)
    (hband : ∀ i, MeasurableSet {x | band x = i}) (G : Set Plane) (hG : MeasurableSet G) :
    ∑ i, volume (G ∩ {x | band x = i}) ≤ volume G := by
  rw [← measure_biUnion_finset (s := Finset.univ) (f := fun i ↦ G ∩ {x | band x = i})]
  · exact measure_mono (iUnion₂_subset fun i _ ↦ inter_subset_left)
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun x hx hy ↦ hij (hx.2.symm.trans hy.2)
  · exact fun i _ ↦ hG.inter (hband i)

/-- The active part of the generalized multiband model (active-tile bound). -/
theorem k15c_active_bound (A B σ c p p₀ : ℝ) (a : Fin 3) (γ : ℝ → ℝ)
    (e₀ e₁ : ℤ) (Φ : ℝ → ℂ) (hA : 0 < A) (hB : 0 < B) (hγ : OrientedCurve σ γ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (hc' : c < 2048)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1) :
    ∃ K > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (F G : Set Plane) (lam : ℝ),
    finitePositive F → finitePositive G →
    (∑ i, l2Sq (f i)) ≤ B * volumeR F → 0 < lam →
    volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    ∀ (ν : ℤ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile)
      (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (band : Plane → Fin n) (N : Plane → ℝ)
      (g : Plane → ℂ),
    (∀ i, GenPacketFamily A σ c a (P i) (φ i) ∧ GenPacketFamily A σ c a (P i) (ψ i)) →
    (∀ i, MeasurableSet {x | band x = i}) → Measurable N →
    (∀ x, pow2 (-(e₁ * ell (band x))) * N x ∈ Icc 1 4) → Measurable g → dominated g G →
    (∫⁻ x, ‖k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N
        (exceptionalSet (exceptionalEnvelope f) lam) x‖ₑ * ‖g x‖ₑ) ≤
      ENNReal.ofReal (K * (1 + |(ν : ℝ)|) * (lam^(1-2*((1/p-1/p₀)/(1-2/p₀))) *
        (volumeR F)^((1/p-1/p₀)/(1-2/p₀)) * (volumeR G)^(1-(1/p-1/p₀)/(1-2/p₀)))) := by
  obtain ⟨hα0, hα1, -⟩ := alpha_range_and_identity p p₀ hexp
  set α := (1/p-1/p₀)/(1-2/p₀) with hα
  set r : ℕ := ⌈1/(2*α)⌉₊ + 2 with hrdef
  have hr : 2 ≤ r := by omega
  have har : 1 < 2*α*r := by
    have h0 : 1/(2*α) ≤ (⌈1/(2*α)⌉₊ : ℝ) := Nat.le_ceil _
    have hrr : (r:ℝ) = ⌈1/(2*α)⌉₊ + 2 := by rw [hrdef]; push_cast; ring
    have h2 : 2*α*(1/(2*α)) = 1 := by field_simp
    rw [hrr]; nlinarith
  obtain ⟨a₀, Cm, Ce, Cr, Ku, ha₀, hCm, hCe, hCr, hKu, hunit⟩ :=
    k15c_unit_layers A σ c a γ e₀ e₁ Φ hA hγ he hc hc' hΦ h1 r hr
  obtain ⟨C12, hC12, h12⟩ := mass_energy_double_sum α a₀ (Ce*B) (Cr*B) r hα0 hα1 ha₀
    (mul_pos hCe hB) (mul_pos hCr hB) hr har
  refine ⟨Ku * C12 * Cm^(1-α), by positivity, ?_⟩
  intro n f F G lam hF hG hl2 hlam hUf ν ell P φ ψ band N g hP hband hN hsel hg hdom
  have hFr : 0 < volumeR F := ENNReal.toReal_pos hF.2.1.ne' hF.2.2.ne
  have hGr : 0 < volumeR G := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  set U := exceptionalSet (exceptionalEnvelope f) lam with hU
  obtain ⟨J, hJ1, hJ2⟩ := k15c_dyadic (a₀*lam) (mul_pos ha₀ hlam)
  have hGu_vol : ∀ i, volume (k15cResU e₀ e₁ (ell i) (G ∩ {x | band x = i})) =
      ENNReal.ofReal (k15cJac e₀ e₁ (ell i)) * volume (G ∩ {x | band x = i}) :=
    fun i ↦ k15c_vol_resc _ _ _ _
  have hex : ∀ i, ∃ (Am : ℕ → ℝ) (Ne : ℤ → ℝ),
      (∀ k, 0 ≤ Am k ∧ Am k ≤ Cm * 2 ^ k *
        volumeR (k15cResU e₀ e₁ (ell i) (G ∩ {x | band x = i}))) ∧ (∀ j, 0 ≤ Ne j) ∧
      (∀ j, j ≤ J → Ne j ≤ Ce * (pow2 j) ^ (-2:ℤ) *
        l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u))) ∧
      (∀ j, J < j → Ne j ≤ Cr * (pow2 j) ^ (-2:ℤ) *
        l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) * (lam / pow2 j) ^ (2 * (r - 1))) ∧
      (∫⁻ u, ‖k15cUnitAct ν Φ γ (P i) (φ i) (ψ i) (k15cResU e₀ e₁ (ell i) U)
          (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
          (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) u‖ₑ *
          ‖(if band (anisoDilation e₀ e₁ (-ell i) u) = i then
              g (anisoDilation e₀ e₁ (-ell i) u) else 0)‖ₑ) ≤
        ENNReal.ofReal (Ku * (1 + |(ν : ℝ)|)) *
          ∑' jk : ℤ × ℕ, ENNReal.ofReal (pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) *
            min (Am jk.2) (Ne jk.1)) := by
    intro i
    refine hunit n f i (ell i) lam J ν (P i) (φ i) (ψ i) _
      (k15cResU e₀ e₁ (ell i) (G ∩ {x | band x = i})) _ hlam hUf hJ1 (hP i).1 (hP i).2
      ?_ ?_ ?_ ?_ ?_ ?_
    · exact measurable_const.mul (hN.comp (k15c_aniso_meas _ _ _))
    · intro u hu
      have hb : band (anisoDilation e₀ e₁ (-ell i) u) = i := hu.2
      have := hsel (anisoDilation e₀ e₁ (-ell i) u)
      rw [hb] at this; exact this
    · exact (k15c_aniso_meas _ _ _) (hG.1.inter (hband i))
    · rw [hGu_vol]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (measure_mono inter_subset_left) hG.2.2)
    · exact Measurable.ite ((k15c_aniso_meas _ _ _) (hband i))
        (hg.comp (k15c_aniso_meas _ _ _)) measurable_const
    · intro u
      by_cases hb : band (anisoDilation e₀ e₁ (-ell i) u) = i
      · by_cases hGx : anisoDilation e₀ e₁ (-ell i) u ∈ G
        · have hmem : u ∈ k15cResU e₀ e₁ (ell i) (G ∩ {x | band x = i}) := ⟨hGx, hb⟩
          have h := hdom (anisoDilation e₀ e₁ (-ell i) u)
          simp only [hb, hGx, hmem, ite_true] at h ⊢
          exact h
        · have hmem : u ∉ k15cResU e₀ e₁ (ell i) (G ∩ {x | band x = i}) := fun h ↦ hGx h.1
          have h := hdom (anisoDilation e₀ e₁ (-ell i) u)
          simp only [hb, hGx, hmem, ite_true, ite_false] at h ⊢
          exact h
      · simp only [hb, ite_false, norm_zero]; split_ifs <;> norm_num
  choose Am Ne hAm hNe0 hNelo hNehi hint using hex
  set κ : Fin n → ℝ := fun i ↦ (k15cJac e₀ e₁ (ell i))⁻¹ with hκ
  have hκ0 : ∀ i, 0 ≤ κ i := fun i ↦ (inv_pos.2 (k15c_jac_pos _ _ _)).le
  have hκJ : ∀ i, κ i * k15cJac e₀ e₁ (ell i) = 1 := fun i ↦
    inv_mul_cancel₀ (k15c_jac_pos _ _ _).ne'
  set Nc : ℤ → ℝ := fun j ↦ ∑ i, κ i * Ne i j with hNc
  set X : ℤ × ℕ → ℝ := fun jk ↦ pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) *
    min (Cm * volumeR G * (2:ℝ) ^ jk.2) (Nc jk.1) with hX
  have hNc0 : ∀ j, 0 ≤ Nc j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hκ0 i) (hNe0 i j)
  have hl2i : ∀ i, κ i * l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) = l2Sq (f i) := by
    intro i; rw [k15c_l2_resc, ← mul_assoc, hκJ, one_mul]
  have hNclo : ∀ j, j ≤ J → Nc j ≤ (Ce*B) * (pow2 j)^(-2:ℤ) * volumeR F := by
    intro j hj
    have hp : 0 ≤ (pow2 j)^(-2:ℤ) := zpow_nonneg (pow2_pos _).le _
    calc Nc j ≤ ∑ i, κ i * (Ce * (pow2 j) ^ (-2:ℤ) *
          l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u))) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hNelo i j hj) (hκ0 i)
      _ = Ce * (pow2 j) ^ (-2:ℤ) * ∑ i, l2Sq (f i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hl2i i]; ring
      _ ≤ Ce * (pow2 j) ^ (-2:ℤ) * (B * volumeR F) :=
          mul_le_mul_of_nonneg_left hl2 (mul_nonneg hCe.le hp)
      _ = (Ce*B) * (pow2 j)^(-2:ℤ) * volumeR F := by ring
  have hNchi : ∀ j, J < j → Nc j ≤ (Cr*B) * (pow2 j)^(-2:ℤ) * volumeR F *
      (lam / pow2 j) ^ (2 * (r - 1)) := by
    intro j hj
    have hp : 0 ≤ (pow2 j)^(-2:ℤ) * (lam / pow2 j) ^ (2 * (r - 1)) :=
      mul_nonneg (zpow_nonneg (pow2_pos _).le _) (pow_nonneg (div_pos hlam (pow2_pos _)).le _)
    calc Nc j ≤ ∑ i, κ i * (Cr * (pow2 j) ^ (-2:ℤ) *
          l2Sq (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) * (lam / pow2 j) ^ (2 * (r - 1))) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hNehi i j hj) (hκ0 i)
      _ = Cr * ((pow2 j) ^ (-2:ℤ) * (lam / pow2 j) ^ (2 * (r - 1))) * ∑ i, l2Sq (f i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hl2i i]; ring
      _ ≤ Cr * ((pow2 j) ^ (-2:ℤ) * (lam / pow2 j) ^ (2 * (r - 1))) * (B * volumeR F) :=
          mul_le_mul_of_nonneg_left hl2 (mul_nonneg hCr.le hp)
      _ = (Cr*B) * (pow2 j)^(-2:ℤ) * volumeR F * (lam / pow2 j) ^ (2 * (r - 1)) := by ring
  have hvolG : ∑ i, volumeR (G ∩ {x | band x = i}) ≤ volumeR G := by
    have hfin : ∀ i, volume (G ∩ {x | band x = i}) ≠ ∞ := fun i ↦
      ne_top_of_le_ne_top hG.2.2.ne (measure_mono inter_subset_left)
    unfold volumeR
    rw [← ENNReal.toReal_sum fun i _ ↦ hfin i]
    exact ENNReal.toReal_mono hG.2.2.ne (k15c_sum_band_vol band hband G hG.1)
  have hAmsum : ∀ k, ∑ i, κ i * Am i k ≤ Cm * volumeR G * (2:ℝ) ^ k := by
    intro k
    calc ∑ i, κ i * Am i k ≤ ∑ i, Cm * 2 ^ k * volumeR (G ∩ {x | band x = i}) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h := mul_le_mul_of_nonneg_left (hAm i k).2 (hκ0 i)
          have hv : volumeR (k15cResU e₀ e₁ (ell i) (G ∩ {x | band x = i})) =
              k15cJac e₀ e₁ (ell i) * volumeR (G ∩ {x | band x = i}) := by
            unfold volumeR
            rw [hGu_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (k15c_jac_pos _ _ _).le]
          rw [hv] at h
          calc κ i * Am i k ≤ κ i * (Cm * 2 ^ k * (k15cJac e₀ e₁ (ell i) *
                volumeR (G ∩ {x | band x = i}))) := h
            _ = Cm * 2 ^ k * volumeR (G ∩ {x | band x = i}) * (κ i * k15cJac e₀ e₁ (ell i)) := by
                ring
            _ = _ := by rw [hκJ, mul_one]
      _ = Cm * 2 ^ k * ∑ i, volumeR (G ∩ {x | band x = i}) := by rw [Finset.mul_sum]
      _ ≤ Cm * 2 ^ k * volumeR G := mul_le_mul_of_nonneg_left hvolG (by positivity)
      _ = Cm * volumeR G * (2:ℝ) ^ k := by ring
  let Hi : Fin n → Plane → ℝ≥0∞ := fun i u ↦ ‖k15cUnitAct ν Φ γ (P i) (φ i) (ψ i) (k15cResU e₀ e₁ (ell i) U)
          (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
          (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) u‖ₑ *
          ‖(if band (anisoDilation e₀ e₁ (-ell i) u) = i then
              g (anisoDilation e₀ e₁ (-ell i) u) else 0)‖ₑ
  have hpt : ∀ i, ∀ x ∈ {x | band x = i},
      ‖k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ =
      Hi i (anisoDilation e₀ e₁ (ell i) x) := by
    intro i x hx
    have hx' : band x = i := hx
    simp only [k15cAct, Hi, k15c_aniso_cancel]
    rw [hx']; simp only [ite_true]
  have hpt2 : ∀ jk : ℤ × ℕ, ∑ i, ENNReal.ofReal (κ i) * ENNReal.ofReal (pow2 jk.1 *
      (2:ℝ) ^ (-(jk.2 : ℤ)) * min (Am i jk.2) (Ne i jk.1)) ≤ ENNReal.ofReal (X jk) := by
    intro jk
    have hw : 0 ≤ pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) :=
      mul_nonneg (pow2_pos _).le (zpow_nonneg (by norm_num) _)
    simp_rw [← ENNReal.ofReal_mul (hκ0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hκ0 i)
      (mul_nonneg hw (le_min (hAm i _).1 (hNe0 i _)))]
    apply ENNReal.ofReal_le_ofReal
    calc ∑ i, κ i * (pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) * min (Am i jk.2) (Ne i jk.1))
        = pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) * ∑ i, κ i * min (Am i jk.2) (Ne i jk.1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) *
            min (∑ i, κ i * Am i jk.2) (∑ i, κ i * Ne i jk.1) :=
          mul_le_mul_of_nonneg_left (k15c_sum_min _ _ _ _ hκ0) hw
      _ ≤ X jk := mul_le_mul_of_nonneg_left (min_le_min (hAmsum _) le_rfl) hw
  have hXnn : ∀ jk, 0 ≤ X jk := fun jk ↦
    mul_nonneg (mul_nonneg (pow2_pos _).le (zpow_nonneg (by norm_num) _))
      (le_min (by positivity) (hNc0 _))
  have hXsum := k15c_tsum_le X hXnn (C12*lam^(1-2*α)*(volumeR F)^α*(Cm*volumeR G)^(1-α))
    (fun js ks ↦ h12 (volumeR F) (Cm*volumeR G) lam J Nc hFr (mul_pos hCm hGr) hlam hJ1 (by linarith)
      hNc0 hNclo hNchi js ks)
  have hc0 : 0 ≤ Ku * (1 + |(ν:ℝ)|) := by positivity
  calc (∫⁻ x, ‖k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ)
      ≤ ∑ i, ∫⁻ x in {x | band x = i},
          ‖k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ :=
        (lintegral_mono' (k15c_vol_le_sum band) le_rfl).trans_eq
          (lintegral_finsetSum_measure _ _ _)
    _ ≤ ∑ i, ENNReal.ofReal (κ i) * (ENNReal.ofReal (Ku * (1 + |(ν : ℝ)|)) *
          ∑' jk : ℤ × ℕ, ENNReal.ofReal (pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) *
            min (Am i jk.2) (Ne i jk.1))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine le_trans (le_of_eq (setLIntegral_congr_fun (hband i) (hpt i))) ?_
        refine (setLIntegral_le_lintegral _ _).trans ?_
        refine le_trans (k15c_lintegral_comp e₀ e₁ (ell i) (Hi i)).le ?_
        gcongr; exact hint i
    _ = ENNReal.ofReal (Ku * (1 + |(ν : ℝ)|)) * ∑' jk : ℤ × ℕ, ∑ i, ENNReal.ofReal (κ i) *
          ENNReal.ofReal (pow2 jk.1 * (2:ℝ) ^ (-(jk.2 : ℤ)) * min (Am i jk.2) (Ne i jk.1)) := by
        rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.tsum_mul_left]; ring
    _ ≤ ENNReal.ofReal (Ku * (1 + |(ν : ℝ)|)) * ∑' jk, ENNReal.ofReal (X jk) :=
        by gcongr with jk; exact hpt2 jk
    _ ≤ ENNReal.ofReal (Ku * (1 + |(ν : ℝ)|)) *
          ENNReal.ofReal (C12*lam^(1-2*α)*(volumeR F)^α*(Cm*volumeR G)^(1-α)) :=
        by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc0, Real.mul_rpow hCm.le hGr.le]
        congr 1; ring

/-! ## 5. The analytic core of `oriented_monotone_graph_model_proof` -/

/-- The analytic core of `oriented_monotone_graph_model_proof`.
Per-class estimate for an arbitrary threshold `lam` with exceptional set
`U = exceptionalSet (exceptionalEnvelope f) lam`, for inputs dominated on
`G \ {M^{(2)} 1_U > 1/10}`, for the generalized model with curve `γ`, orientation `σ`,
grid/parity class `a`, band exponents `(e₀,e₁)` and selector range `[1,4]`:
inactive tiles cost `lam * |U|` (`k15c_inactive_multiband`), active tiles cost
`lam^(1-2α) |F|^α |G|^(1-α)` (`k15c_active_bound`, via the mass and energy layers and
`mass_energy_double_sum`). -/
theorem k15_class_bound (A B σ c p p₀ : ℝ) (a : Fin 3) (γ : ℝ → ℝ)
    (e₀ e₁ : ℤ) (Φ : ℝ → ℂ) (hA : 0 < A) (hB : 0 < B) (hγ : OrientedCurve σ γ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (hc' : c < 2048)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1) :
    ∃ K > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (F G : Set Plane) (lam : ℝ),
    finitePositive F → finitePositive G →
    (∑ i, l2Sq (f i)) ≤ B * volumeR F →
    MemLp (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume → 0 < lam →
    volume (exceptionalSet (exceptionalEnvelope f) lam) < ∞ →
    ∀ (ν : ℤ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile)
      (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (band : Plane → Fin n) (N : Plane → ℝ)
      (g : Plane → ℂ),
    (∀ i, GenPacketFamily A σ c a (P i) (φ i) ∧ GenPacketFamily A σ c a (P i) (ψ i)) →
    (∀ i, MeasurableSet {x | band x = i}) → Measurable N →
    (∀ x, pow2 (-(e₁ * ell (band x))) * N x ∈ Icc 1 4) → Measurable g →
    dominated g (G \ {x : Plane | (1/10:ℝ≥0∞) < maximal1
      (fun y ↦ if point (x 0) y ∈ exceptionalSet (exceptionalEnvelope f) lam then (1:ℂ) else 0)
        (x 1)}) →
    ‖coeff (genMultibandModel ν Φ γ e₀ e₁ ell P φ ψ f band N) g‖ ≤
      K * (1 + |(ν : ℝ)|) * (lam * volumeR (exceptionalSet (exceptionalEnvelope f) lam) +
        lam^(1-2*((1/p-1/p₀)/(1-2/p₀))) * (volumeR F)^((1/p-1/p₀)/(1-2/p₀)) *
          (volumeR G)^(1-(1/p-1/p₀)/(1-2/p₀))) := by
  obtain ⟨Kact, hKact, hact⟩ :=
    k15c_active_bound A B σ c p p₀ a γ e₀ e₁ Φ hA hB hγ he hc hc' hexp hΦ h1
  obtain ⟨Cv, hCv, henv⟩ := k15c_highHilbert_envelope e₀ e₁ Φ hΦ
  obtain ⟨Cin, hCin, hin⟩ := k15c_inactive_multiband A σ c a γ e₀ e₁ Φ Cv hCv
  refine ⟨Kact + Cin, by positivity, ?_⟩
  intro n f F G lam hF hG hl2 hmem hlam hUf ν ell P φ ψ band N g hP hband hN hsel hg hdom
  set U := exceptionalSet (exceptionalEnvelope f) lam with hU
  have hUo : IsOpen U := v07_strong_open _ _
  have hV := fun i ↦ henv n f i (ell i) lam hlam
  choose V hVm hV0 hVb hVmax using hV
  have hI := hin n f U G lam ν ell P φ ψ band N g V hlam hUo.measurableSet hUf
    (fun x ↦ hUo.preimage (v07_point_cont_left x)) hP hband hN hsel hg
    (fun i ↦ ⟨hVm i, hV0 i⟩) hVb hVmax hdom
  have hdomG : dominated g G := by
    intro x
    refine (hdom x).trans ?_
    split_ifs with h1 h2 <;> first | exact absurd h1.1 h2 | norm_num
  have hA' := hact n f F G lam hF hG hl2 hlam hUf ν ell P φ ψ band N g hP hband hN hsel hg hdomG
  have haem := k15c_act_aemeasurable A σ c a γ e₀ e₁ Φ hγ hΦ n f U ν ell P φ ψ band N g hUo hP
    hband hN hsel hg
  set α := (1/p-1/p₀)/(1-2/p₀) with hα
  set L := lam^(1-2*α) * (volumeR F)^α * (volumeR G)^(1-α) with hL
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hX0 : 0 ≤ lam * volumeR U := mul_nonneg hlam.le ENNReal.toReal_nonneg
  have hw : 1 ≤ 1 + |(ν : ℝ)| := by linarith [abs_nonneg (ν : ℝ)]
  have hE : ‖coeff (genMultibandModel ν Φ γ e₀ e₁ ell P φ ψ f band N) g‖ₑ ≤
      ENNReal.ofReal (Kact * (1 + |(ν : ℝ)|) * L) + ENNReal.ofReal (Cin * lam * volumeR U) := by
    unfold coeff
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ x, ‖genMultibandModel ν Φ γ e₀ e₁ ell P φ ψ f band N x * conj (g x)‖ₑ
        ≤ ∫⁻ x, (‖k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ +
            ‖k15cInact ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ) := by
          refine lintegral_mono fun x ↦ ?_
          have hc : ‖conj (g x)‖ₑ = ‖g x‖ₑ := by simp
          rw [enorm_mul, k15c_split ν Φ γ e₀ e₁ ell P φ ψ f band N U x, ← add_mul, hc]
          gcongr
          exact enorm_add_le _ _
      _ = (∫⁻ x, ‖k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ) +
            ∫⁻ x, ‖k15cInact ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ :=
          lintegral_add_left' haem _
      _ ≤ _ := add_le_add hA' hI
  have hT1 : 0 ≤ Kact * (1 + |(ν : ℝ)|) * L := mul_nonneg (by positivity) hL0
  have hT2 : 0 ≤ Cin * lam * volumeR U := by rw [mul_assoc]; exact mul_nonneg hCin.le hX0
  rw [← ENNReal.ofReal_add hT1 hT2] at hE
  have hR := ENNReal.toReal_le_of_le_ofReal (add_nonneg hT1 hT2) hE
  rw [toReal_enorm] at hR
  refine hR.trans ?_
  nlinarith [mul_nonneg hKact.le (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + |(ν : ℝ)|) hX0),
    mul_nonneg hCin.le (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + |(ν : ℝ)|) hL0),
    mul_nonneg hCin.le (mul_nonneg (by linarith : (0:ℝ) ≤ |(ν : ℝ)|) hX0)]

/-- The parameterized model proof: for every oriented monotone curve, every class
    `(σ, c, a)` of `finite_rational_separation_classes` and either band dilation pair, the generalized multiband model
    satisfies the restricted bound (selector range `[1,4]`), with a constant independent
    of the selector, bands and finite cutoffs. -/
theorem oriented_monotone_graph_model_proof (A B σ c p p₀ : ℝ) (a : Fin 3) (γ : ℝ → ℝ)
    (e₀ e₁ : ℤ) (Φ : ℝ → ℂ) (hA : 0 < A) (hB : 0 < B) (hγ : OrientedCurve σ γ)
    (he : (e₀ = 1 ∧ e₁ = 2) ∨ (e₀ = 2 ∧ e₁ = 1)) (hc : 512 ≤ c) (hc' : c < 2048)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀))
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1) :
    ∃ C > 0, GenRestrictedModelBound A σ c a γ e₀ e₁ 4 B p p₀ C Φ := by
  have hp₀ : 1 < p₀ := by rcases hexp with h | h <;> linarith [h.1, h.2]
  obtain ⟨K, hK, hcls⟩ := k15_class_bound A B σ c p p₀ a γ e₀ e₁ Φ hA hB hγ he hc hc' hexp hΦ h1
  obtain ⟨C₀, hC₀, hR06⟩ := common_exceptional_set p₀ B hp₀ hB
  obtain ⟨CM, hCM, hW⟩ := s08_W_vol
  set K₁ : ℝ := CM + 1 with hK₁
  have hK₁0 : 0 < K₁ := by linarith
  set D : ℝ := C₀*K₁^(1/p₀) with hD
  have hD0 : 0 < D := mul_pos hC₀ (Real.rpow_pos_of_pos hK₁0 _)
  set α := (1/p-1/p₀)/(1-2/p₀) with hα
  refine ⟨K*(D + D^(1-2*α)), mul_pos hK (add_pos hD0 (Real.rpow_pos_of_pos hD0 _)), ?_⟩
  intro n f F G hF hG hreg hl2 hmem hnorm
  have hFr : 0 < volumeR F := ENNReal.toReal_pos hF.2.1.ne' hF.2.2.ne
  have hGr : 0 < volumeR G := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  obtain ⟨G₀, hG₀, hG₀v⟩ := s08_box (volumeR G / K₁) (div_pos hGr hK₁0)
  have hR := hR06 n f F G₀ hF hG₀ hmem hnorm
  set lam := C₀*(volumeR F/volumeR G₀)^(1/p₀) with hlam
  set U := exceptionalSet (exceptionalEnvelope f) lam with hUdef
  obtain ⟨hUv, -, -⟩ := hR
  have hlamD : lam = D*(volumeR F/volumeR G)^(1/p₀) := by
    rw [hlam, hG₀v, hD, show volumeR F / (volumeR G / K₁) = K₁ * (volumeR F / volumeR G) by
      field_simp, Real.mul_rpow hK₁0.le (div_pos hFr hGr).le]
    ring
  have hlam0 : 0 < lam := by
    rw [hlamD]; exact mul_pos hD0 (Real.rpow_pos_of_pos (div_pos hFr hGr) _)
  have hG₀e : volume G₀ = ENNReal.ofReal (volumeR G / K₁) := by
    rw [← hG₀v, volumeR, ENNReal.ofReal_toReal hG₀.2.2.ne]
  have hUle : volume U ≤ ENNReal.ofReal (volumeR G / K₁ / 40) := by
    refine hUv.trans (le_of_eq ?_)
    rw [hG₀e, ENNReal.ofReal_div_of_pos (y := 40) (by norm_num)]; simp
  have hUfin : volume U < ∞ := lt_of_le_of_lt hUle ENNReal.ofReal_lt_top
  have hUr : volumeR U ≤ volumeR G := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUle
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    refine h.trans ?_
    rw [div_div]
    exact div_le_self hGr.le (by nlinarith)
  have hUmeas : MeasurableSet U := (v07_strong_open _ _).measurableSet
  set W := {x : Plane | (1/10:ℝ≥0∞) <
      maximal1 (fun y ↦ if point (x 0) y ∈ U then (1:ℂ) else 0) (x 1)} with hWdef
  have hWm : MeasurableSet W := s08_W_meas hUmeas
  have hWv : volume W ≤ ENNReal.ofReal (volumeR G / 4) := by
    refine (hW U hUmeas).trans ?_
    refine (mul_le_mul_right hUle _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 10*CM*(volumeR G / K₁ / 40) = volumeR G * (CM / (4*K₁)) by field_simp; ring]
    have : CM / (4*K₁) ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith
  refine ⟨G \ W, hG.1.diff hWm, sdiff_subset, ?_, ?_⟩
  · -- the major subset
    have hGe : volume G = ENNReal.ofReal (volumeR G) := by
      rw [volumeR, ENNReal.ofReal_toReal hG.2.2.ne]
    have hcov : volume G ≤ volume (G \ W) + volume W := by
      calc volume G ≤ volume ((G \ W) ∪ W) := measure_mono (by intro x hx; by_cases h : x ∈ W <;> simp [hx, h])
        _ ≤ _ := measure_union_le _ _
    have hfin : volume (G \ W) ≠ ∞ := ne_top_of_le_ne_top hG.2.2.ne (measure_mono sdiff_subset)
    have hr : volumeR G ≤ (volume (G \ W)).toReal + volumeR G / 4 := by
      have h := hcov.trans (add_le_add le_rfl hWv)
      rw [hGe] at h
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h
      rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hGr.le,
        ENNReal.toReal_ofReal (by positivity)] at h2
    have h2 : volume G / 2 = ENNReal.ofReal (volumeR G / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ← hGe, ENNReal.ofReal_ofNat]
    rw [h2, ENNReal.ofReal_le_iff_le_toReal hfin]
    linarith
  · intro ν ell P φ ψ band N g hP hband hN hscale hg hdom
    have hb := hcls n f F G lam hF hG hl2 hmem hlam0 hUfin ν ell P φ ψ band N g hP hband hN
      hscale hg hdom
    refine hb.trans ?_
    have hν : 0 < 1+|(ν:ℝ)| := by positivity
    have hFG : (1 < p₀ ∧ p₀ < p ∧ p < 2 ∧ volumeR F ≤ volumeR G) ∨
        (2 < p ∧ p < p₀ ∧ volumeR G ≤ volumeR F) := by
      rcases hreg with ⟨hp2, hle⟩ | ⟨hp2, hle⟩
      · rcases hexp with h | h
        · exact Or.inl ⟨h.1, h.2.1, h.2.2, ENNReal.toReal_mono hG.2.2.ne hle⟩
        · linarith [h.1]
      · rcases hexp with h | h
        · linarith [h.2.2]
        · exact Or.inr ⟨h.1, h.2, ENNReal.toReal_mono hF.2.2.ne hle⟩
    have hA11 := exceptional_contribution_exponents (volumeR F) (volumeR G) D p p₀ hFr hGr hD0 hFG
    have t1 : lam*volumeR U ≤ D*(volumeR F)^(1/p)*(volumeR G)^(1-1/p) := by
      calc lam*volumeR U ≤ lam*volumeR G := mul_le_mul_of_nonneg_left hUr hlam0.le
        _ = D*(volumeR F/volumeR G)^(1/p₀)*volumeR G := by rw [hlamD]
        _ ≤ _ := hA11
    have t2 : lam^(1-2*α)*(volumeR F)^α*(volumeR G)^(1-α) =
        D^(1-2*α)*(volumeR F)^(1/p)*(volumeR G)^(1-1/p) := by
      rw [hlamD]; exact s08_power_identity D _ _ p p₀ hD0 hFr hGr hexp
    rw [t2]
    calc K*(1+|(ν:ℝ)|)*(lam*volumeR U + D^(1-2*α)*(volumeR F)^(1/p)*(volumeR G)^(1-1/p))
        ≤ K*(1+|(ν:ℝ)|)*(D*(volumeR F)^(1/p)*(volumeR G)^(1-1/p) +
            D^(1-2*α)*(volumeR F)^(1/p)*(volumeR G)^(1-1/p)) := by gcongr
      _ = K*(D + D^(1-2*α))*(1+|(ν:ℝ)|)*(volumeR F)^(1/p)*(volumeR G)^(1-1/p) := by ring

/-- The four curve orientations have the finite-model bound for every class. -/
theorem four_orientation_finite_model_bound : ∀ p p₀ : ℝ,
    (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀) → AllGenFiniteModelBounds p p₀ := by
  intro p p₀ hexp o ho A B c a Φ hA hB hc hc' hΦ h1
  obtain ⟨hγ, he, -, hN4⟩ := orientations_admissible o ho
  obtain ⟨C, hC, hb⟩ := oriented_monotone_graph_model_proof A B o.σ c p p₀ a o.γ o.e₀ o.e₁ Φ
    hA hB hγ he hc hc' hexp hΦ h1
  exact ⟨C, hC, genRestrictedModelBound_mono_range A o.σ c a o.γ o.e₀ o.e₁ o.Nmax 4 B p p₀ C Φ
    hN4 hb⟩

end RectangleFourierSum.Internal.Discretization
