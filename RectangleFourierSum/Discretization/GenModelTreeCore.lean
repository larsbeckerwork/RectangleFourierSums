module

public import RectangleFourierSum.Discretization.GenModelCore

@[expose] public section

/-! # Generalized slice trees and the four-term identity

The active/inactive decomposition, slice-tree bound, four-term coefficient
identity, single-mode fiber energy decomposition, and untruncated removal. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform

namespace RectangleFourierSum.Internal.Discretization
open RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ## 2. The active / inactive splitting of the generalized multiband model -/

/-- The rescaled set `D_ℓ U = {u | D_{-ℓ} u ∈ U}` (band coordinates). -/
def k15cResU (e₀ e₁ ell : ℤ) (U : Set Plane) : Set Plane :=
  {u | anisoDilation e₀ e₁ (-ell) u ∈ U}

/-- Unit-band model restricted to tiles active at the output slice. -/
def k15cUnitAct (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (P : Finset Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (U : Set Plane) (N : Plane → ℝ) (f : Plane → ℂ)
    (u : Plane) : ℂ :=
  genFiniteModelMode ν Φ γ (P.filter (fun p ↦ Active U (u 0) p)) φ ψ N f u

/-- Unit-band model restricted to inactive tiles. -/
def k15cUnitInact (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (P : Finset Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (U : Set Plane) (N : Plane → ℝ) (f : Plane → ℂ)
    (u : Plane) : ℂ :=
  genFiniteModelMode ν Φ γ (P.filter (fun p ↦ ¬ Active U (u 0) p)) φ ψ N f u

/-- Active part of `genMultibandModel`: activity of a band-`i` tile is measured against
the rescaled exceptional set `D_{ℓ_i} U` in band coordinates. -/
def k15cAct {n : ℕ} (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (e₀ e₁ : ℤ)
    (ell : Fin n → ℤ) (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ)
    (f : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n) (N : Plane → ℝ) (U : Set Plane)
    (x : Plane) : ℂ :=
  let i := band x
  k15cUnitAct ν Φ γ (P i) (φ i) (ψ i) (k15cResU e₀ e₁ (ell i) U)
    (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
    (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (anisoDilation e₀ e₁ (ell i) x)

/-- Inactive part of `genMultibandModel`. -/
def k15cInact {n : ℕ} (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (e₀ e₁ : ℤ)
    (ell : Fin n → ℤ) (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ)
    (f : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n) (N : Plane → ℝ) (U : Set Plane)
    (x : Plane) : ℂ :=
  let i := band x
  k15cUnitInact ν Φ γ (P i) (φ i) (ψ i) (k15cResU e₀ e₁ (ell i) U)
    (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
    (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (anisoDilation e₀ e₁ (ell i) x)

lemma k15c_split {n : ℕ} (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (e₀ e₁ : ℤ)
    (ell : Fin n → ℤ) (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ)
    (f : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n) (N : Plane → ℝ) (U : Set Plane)
    (x : Plane) :
    genMultibandModel ν Φ γ e₀ e₁ ell P φ ψ f band N x =
      k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x +
        k15cInact ν Φ γ e₀ e₁ ell P φ ψ f band N U x := by
  simp only [genMultibandModel, k15cAct, k15cInact, k15cUnitAct, k15cUnitInact,
    genFiniteModelMode]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The sliced vertical maximal set `{M^{(2)} 1_U > 1/10}`. -/
def k15cW (U : Set Plane) : Set Plane :=
  {x : Plane | (1/10:ℝ≥0∞) < maximal1 (fun y ↦ if point (x 0) y ∈ U then (1:ℂ) else 0) (x 1)}

/-! ## 3. Analytic sub-lemmas -/

lemma k15m_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

lemma k15m_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

lemma k15m_point_cont : Continuous (fun q : ℝ × ℝ ↦ point q.1 q.2) := by
  unfold point
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp <;> fun_prop

lemma k15m_point_meas : Measurable (fun q : ℝ × ℝ ↦ point q.1 q.2) :=
  k15m_point_cont.measurable

lemma k15m_realSign_meas : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma k15m_aniso_cont (e₀ e₁ ell : ℤ) : Continuous (anisoDilation e₀ e₁ ell) := by
  have hc : Continuous (⇑(k15c_lin e₀ e₁ ell) : Plane → Plane) :=
    LinearMap.continuous_of_finiteDimensional _
  have : (⇑(k15c_lin e₀ e₁ ell) : Plane → Plane) = anisoDilation e₀ e₁ ell :=
    funext fun u ↦ k15c_lin_apply _ _ _ u
  rw [← this]; exact hc

/-- The symbol `(τ, ξ) ↦ m_τ(ξ)` is jointly measurable. -/
lemma k15m_symbol_meas (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (L : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ highHilbertSymbol Φ L q.1 q.2) := by
  have hs : Measurable (fun q : ℝ × ℝ ↦ ((realSign (q.2 - q.1) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (k15m_realSign_meas.comp (by fun_prop))
  have hp : Measurable (fun q : ℝ × ℝ ↦ Φ (L * (q.2 - q.1))) := hΦ.comp (by fun_prop)
  unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
  exact (measurable_const.mul hs).sub ((measurable_const.mul hs).mul hp)

lemma k15m_A_meas (fr : Plane → ℂ) (hfr : Measurable fr) :
    Measurable (fun q : ℝ × ℝ ↦ ∫ z, fr (point z q.1) * character (-z * q.2)) := by
  have hF : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦
      fr (point r.2 r.1.1) * character (-r.2 * r.1.2)) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ (r.2, r.1.1)) := by fun_prop
    have h2 : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ -r.2 * r.1.2) := by fun_prop
    exact (hfr.comp (k15m_point_meas.comp h1)).mul (continuous_character.measurable.comp h2)
  exact (hF.integral_prod_right' (ν := volume)).measurable

lemma k15m_B_meas (m A : ℝ × ℝ → ℂ) (hm : Measurable m) (hA : Measurable A) :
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

lemma k15m_C_meas (B : (ℝ × ℝ) × ℝ → ℂ) (hB : Measurable B) (φ : ℝ → ℂ) (hφ : Measurable φ) :
    Measurable (fun q : ℝ × ℝ ↦ ∫ y, B (q, y) * conj (φ y)) := by
  have hF : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦ B r * conj (φ r.2)) := by
    refine Measurable.stronglyMeasurable ?_
    exact hB.mul ((Complex.continuous_conj.measurable.comp hφ).comp measurable_snd)
  exact (hF.integral_prod_right' (ν := volume)).measurable

/-- The packet coefficient of the horizontally multiplied input is jointly measurable in
the output slice `t` and the frozen frequency `τ`. -/
lemma k15m_coeff_meas (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (L : ℝ) (fr : Plane → ℂ)
    (hfr : Measurable fr) (φ : ℝ → ℂ) (hφ : Measurable φ) :
    Measurable (fun q : ℝ × ℝ ↦
      coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ L q.2) fr (point q.1 y)) φ) := by
  have hB := k15m_B_meas (fun q ↦ highHilbertSymbol Φ L q.1 q.2)
    (fun q ↦ ∫ z, fr (point z q.1) * character (-z * q.2)) (k15m_symbol_meas Φ hΦ L)
    (k15m_A_meas fr hfr)
  have hC := k15m_C_meas _ hB φ hφ
  convert hC using 1
  funext q
  simp only [coeff, horizontalMultiplier, multiplier1, inverse1, fourier1, k15m_point0,
    k15m_point1]

/-- Activity sets are Borel for open `V` (complements of projections of σ-compact sets). -/
lemma k15m_active_meas (V : Set Plane) (hV : IsOpen V) (p : Tile) :
    MeasurableSet {t : ℝ | Active V t p} := by
  set a := p.I.left
  set b := p.I.left + p.I.length
  set Cl : Set (ℝ × ℝ) := {q | point q.1 q.2 ∉ V} with hCl_def
  have hCl : IsClosed Cl := by
    have : IsOpen {q : ℝ × ℝ | point q.1 q.2 ∈ V} := hV.preimage k15m_point_cont
    exact this.isClosed_compl
  have heq : {t : ℝ | Active V t p} = ⋃ (m : ℕ) (k : ℕ),
      Prod.fst '' ((Icc (-(m : ℝ)) m ×ˢ Icc a (b - 1 / ((k : ℝ) + 1))) ∩ Cl) := by
    ext t
    simp only [Active, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro ht
      have ht' : ¬ p.I.set ⊆ {y | point t y ∈ V} := ht
      rw [Set.not_subset] at ht'
      obtain ⟨y, hy, hyV⟩ := ht'
      have hy' : y ∈ Ico a b := by simpa [Cell.set, a, b] using hy
      obtain ⟨m, hm⟩ := exists_nat_ge |t|
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy'.2)
      refine ⟨m, k, (t, y), ⟨⟨⟨?_, ?_⟩, ⟨hy'.1, ?_⟩⟩, hyV⟩, rfl⟩
      · linarith [neg_abs_le t]
      · linarith [le_abs_self t]
      · linarith
    · rintro ⟨m, k, ⟨t', y⟩, ⟨⟨-, hy1, hy2⟩, hyV⟩, rfl⟩
      intro hsub
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hy : y ∈ p.I.set := by
        show y ∈ Ico a b
        exact ⟨hy1, by linarith⟩
      exact hyV (hsub hy)
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun k ↦ ?_
  have hK : IsCompact ((Icc (-(m : ℝ)) m ×ˢ Icc a (b - 1 / ((k : ℝ) + 1))) ∩ Cl) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right hCl
  exact (hK.image continuous_fst).isClosed.measurableSet

/-- The per-band active expression with a general (continuous) curve `γ'`. -/
def k15m_T (ν : ℤ) (Φ : ℝ → ℂ) (γ' : ℝ → ℝ) (P : Finset Tile) (φ ψ : Tile → SchwartzMap ℝ ℂ)
    (V : Set Plane) (Nr : Plane → ℝ) (fr : Plane → ℂ) (D : Plane → Plane) (x : Plane) : ℂ :=
  ∑ p ∈ P, if Active V ((D x) 0) p then
    character ((ν : ℝ) * p.I.length * (Nr (D x) - p.omega.center) / 2) *
      (if Nr (D x) ∈ p.omega.set then
        coeff (fun y ↦ horizontalMultiplier
          (highHilbertSymbol Φ p.I.length (γ' (Nr (D x)))) fr (point ((D x) 0) y)) (φ p) *
            ψ p ((D x) 1)
      else 0)
    else 0

lemma k15m_T_meas (ν : ℤ) (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (γ' : ℝ → ℝ) (hγ' : Measurable γ')
    (P : Finset Tile) (φ ψ : Tile → SchwartzMap ℝ ℂ) (V : Set Plane) (hV : IsOpen V)
    (Nr : Plane → ℝ) (hNr : Measurable Nr) (fr : Plane → ℂ) (hfr : Measurable fr)
    (D : Plane → Plane) (hD : Measurable D) :
    Measurable (k15m_T ν Φ γ' P φ ψ V Nr fr D) := by
  unfold k15m_T
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  have hD0 : Measurable (fun x ↦ (D x) 0) :=
    (measurable_pi_apply 0).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hD)
  have hD1 : Measurable (fun x ↦ (D x) 1) :=
    (measurable_pi_apply 1).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hD)
  have hS : Measurable (fun x ↦ Nr (D x)) := hNr.comp hD
  refine Measurable.ite ((k15m_active_meas _ hV p).preimage hD0) ?_ measurable_const
  refine Measurable.mul ?_ ?_
  · have h3 : Measurable (fun x ↦ (ν : ℝ) * p.I.length * (Nr (D x) - p.omega.center) / 2) :=
      ((measurable_const.mul (hS.sub measurable_const)).div_const _)
    exact continuous_character.measurable.comp h3
  refine Measurable.ite (measurableSet_Ico.preimage hS) ?_ measurable_const
  refine Measurable.mul ?_ (((ψ p).continuous.measurable).comp hD1)
  have hc := k15m_coeff_meas Φ hΦ p.I.length fr hfr (φ p) (φ p).continuous.measurable
  exact hc.comp (f := fun x ↦ ((D x) 0, γ' (Nr (D x)))) (hD0.prodMk (hγ'.comp hS))

/-- Measurability of the active absolute pairing integrand.
The selector `N`, the band partition and `g` are measurable; for open `U` the activity sets
`{x₁ | I_p ⊄ U_{x₁}}` are Borel (complements of projections of σ-compact sets); the packet
coefficients are continuous in the output slice and in the frozen frequency `γ(N)` (here
`γ` is continuous on `[1/2,5] ⊇ [1,4]`, where the rescaled selector lives). -/
theorem k15c_act_aemeasurable (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (hγ : OrientedCurve σ γ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) :
    ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (U : Set Plane) (ν : ℤ) (ell : Fin n → ℤ)
      (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (band : Plane → Fin n)
      (N : Plane → ℝ) (g : Plane → ℂ),
    IsOpen U →
    (∀ i, GenPacketFamily A σ c a (P i) (φ i) ∧ GenPacketFamily A σ c a (P i) (ψ i)) →
    (∀ i, MeasurableSet {x | band x = i}) → Measurable N →
    (∀ x, pow2 (-(e₁ * ell (band x))) * N x ∈ Icc 1 4) → Measurable g →
    AEMeasurable (fun x ↦ ‖k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ) := by
  intro n f U ν ell P φ ψ band N g hU _ hband hN hNr hg
  have hΦm : Measurable Φ := ((hΦ.1 0).continuous).measurable
  have hγc := k08_clamp_cont σ γ hγ
  have hT : ∀ i, Measurable (k15m_T ν Φ (clampCurve γ) (P i) (φ i) (ψ i)
      (k15cResU e₀ e₁ (ell i) U)
      (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
      (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (anisoDilation e₀ e₁ (ell i))) := by
    intro i
    exact k15m_T_meas ν Φ hΦm _ hγc.measurable _ _ _ _ (hU.preimage (k15m_aniso_cont _ _ _))
      _ (measurable_const.mul (hN.comp (k15c_aniso_meas _ _ _)))
      _ ((f i).continuous.measurable.comp (k15c_aniso_meas _ _ _)) _ (k15c_aniso_meas _ _ _)
  have heq : ∀ x, k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x =
      k15m_T ν Φ (clampCurve γ) (P (band x)) (φ (band x)) (ψ (band x))
        (k15cResU e₀ e₁ (ell (band x)) U)
        (fun u ↦ pow2 (-(e₁ * ell (band x))) * N (anisoDilation e₀ e₁ (-ell (band x)) u))
        (fun u ↦ f (band x) (anisoDilation e₀ e₁ (-ell (band x)) u))
        (anisoDilation e₀ e₁ (ell (band x))) x := by
    intro x
    have hcl : clampCurve γ (pow2 (-(e₁ * ell (band x))) * N (anisoDilation e₀ e₁ (-ell (band x))
        (anisoDilation e₀ e₁ (ell (band x)) x))) =
        γ (pow2 (-(e₁ * ell (band x))) * N (anisoDilation e₀ e₁ (-ell (band x))
        (anisoDilation e₀ e₁ (ell (band x)) x))) := by
      apply k08_clamp_eq
      rw [k15c_aniso_cancel]
      have := hNr x
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    simp only [k15cAct, k15cUnitAct, genFiniteModelMode, k15m_T]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with h h2
    · simp only [genFiniteModel, Finset.sum_singleton]
      rw [hcl]; simp only [h2, ↓reduceIte]
    · simp only [genFiniteModel, Finset.sum_singleton]
      simp only [h2, ↓reduceIte]
    · rfl
  have hAct : Measurable (fun x ↦ k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x) := by
    have : (fun x ↦ k15cAct ν Φ γ e₀ e₁ ell P φ ψ f band N U x) =
        fun x ↦ ∑ i, if band x = i then k15m_T ν Φ (clampCurve γ) (P i) (φ i) (ψ i)
          (k15cResU e₀ e₁ (ell i) U)
          (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
          (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (anisoDilation e₀ e₁ (ell i)) x
          else 0 := by
      funext x
      rw [heq x, Finset.sum_ite_eq Finset.univ (band x)]
      simp
    rw [this]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (hband i) (hT i) measurable_const
  exact (hAct.enorm.mul hg.enorm).aemeasurable

lemma k15v_realSign_mul (c t : ℝ) (hc : 0 < c) : realSign (c * t) = realSign t := by
  unfold realSign
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : c * t < 0 := mul_neg_of_pos_of_neg hc h
    simp [h1, h, not_lt.2 h1.le, not_lt.2 h.le]
  · subst h; simp
  · have h1 : 0 < c * t := mul_pos hc h
    simp [h1, h]

lemma k15v_fourier_dil (g : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    fourier1 (fun t => g (a * t)) ξ = ((a⁻¹ : ℝ) : ℂ) * fourier1 g (ξ / a) := by
  unfold fourier1
  have key := Measure.integral_comp_mul_left (fun w => g w * character (-w * (ξ / a))) a
  beta_reduce at key
  calc ∫ y, g (a * y) * character (-y * ξ)
      = ∫ y, g (a * y) * character (-(a * y) * (ξ / a)) := by
        congr 1; ext y; congr 2; field_simp
    _ = _ := by rw [key, abs_of_pos (inv_pos.2 ha), Complex.real_smul]

lemma k15v_mult_dil (g : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (τ x : ℝ) :
    multiplier1 (hilbertSymbol τ) (fun t => g (a * t)) x =
      multiplier1 (hilbertSymbol (τ / a)) g (a * x) := by
  unfold multiplier1 inverse1
  simp_rw [k15v_fourier_dil g a ha]
  have key := Measure.integral_comp_div
    (fun η => hilbertSymbol (τ / a) η * fourier1 g η * character (a * x * η)) a
  beta_reduce at key
  calc ∫ ξ, hilbertSymbol τ ξ * (((a⁻¹ : ℝ) : ℂ) * fourier1 g (ξ / a)) * character (x * ξ)
      = ∫ ξ, ((a⁻¹ : ℝ) : ℂ) * (hilbertSymbol (τ / a) (ξ / a) * fourier1 g (ξ / a) *
          character (a * x * (ξ / a))) := by
        congr 1; ext ξ
        have h1 : hilbertSymbol τ ξ = hilbertSymbol (τ / a) (ξ / a) := by
          unfold hilbertSymbol
          rw [show ξ / a - τ / a = a⁻¹ * (ξ - τ) by ring,
            k15v_realSign_mul _ _ (inv_pos.2 ha)]
        have h2 : a * x * (ξ / a) = x * ξ := by field_simp
        rw [h1, h2]; ring
    _ = ((a⁻¹ : ℝ) : ℂ) * ∫ ξ, hilbertSymbol (τ / a) (ξ / a) * fourier1 g (ξ / a) *
          character (a * x * (ξ / a)) := integral_const_mul _ _
    _ = _ := by
        rw [key, abs_of_pos ha, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

lemma k15v_carleson1_dil (g : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    carleson1 (fun t => g (a * t)) x = carleson1 g (a * x) := by
  unfold carleson1
  apply le_antisymm
  · refine iSup_le fun τ => ?_
    rw [k15v_mult_dil g a ha]
    exact le_iSup (fun τ' => ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ') g (a * x)‖) (τ / a)
  · refine iSup_le fun τ => ?_
    have h := k15v_mult_dil g a ha (a * τ) x
    rw [show a * τ / a = τ by field_simp] at h
    rw [← h]
    exact le_iSup (fun τ' => ENNReal.ofReal
      ‖multiplier1 (hilbertSymbol τ') (fun t => g (a * t)) x‖) (a * τ)

lemma k15v_hm_point (m : ℝ → ℂ) (f : Plane → ℂ) (x c : ℝ) :
    horizontalMultiplier m f (point x c) = multiplier1 m (fun t => f (point t c)) x := by
  simp only [horizontalMultiplier, v07_point0, v07_point1]

lemma k15v_carleson1_slice (f : SchwartzMap Plane ℂ) (x c : ℝ) :
    carleson1 (fun t => f (point t c)) x = ENNReal.ofReal (horizontalCarleson f (point x c)) := by
  obtain ⟨B, hB⟩ := o02_hm_bound f
  have hfin : carleson1 (fun t => f (point t c)) x ≠ ⊤ := by
    unfold carleson1
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup_le fun τ => ?_)
    rw [← k15v_hm_point (hilbertSymbol τ) f x c]
    exact ENNReal.ofReal_le_ofReal (hB τ _)
  have h : horizontalCarleson f (point x c) = (carleson1 (fun t => f (point t c)) x).toReal := by
    unfold horizontalCarleson carleson1; simp only [k15v_hm_point]
  rw [h, ENNReal.ofReal_toReal hfin]

/-- A dilated horizontal slice of a Schwartz function is Schwartz. -/
lemma k15v_slice_dil (f : SchwartzMap Plane ℂ) (a c : ℝ) (ha : 0 < a) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ t, g t = f (point (a * t) c) := by
  have e : (fun s : ℝ => point (a * s) c) = fun s => s • point a 0 + point 0 c := by
    funext s; ext i; fin_cases i <;> simp [point, mul_comm]
  have hg : Function.HasTemperateGrowth (fun s : ℝ => point (a * s) c) := by
    rw [e]; fun_prop
  have hanti : AntilipschitzWith (Real.toNNReal a⁻¹) (fun s : ℝ => point (a * s) c) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h := PiLp.dist_apply_le (point (a * x) c) (point (a * y) c) 0
    simp only [v07_point0, Real.dist_eq] at h
    rw [Real.coe_toNNReal _ (inv_pos.2 ha).le, Real.dist_eq]
    calc |x - y| = a⁻¹ * |a * x - a * y| := by
          rw [← mul_sub, abs_mul, abs_of_pos ha, inv_mul_cancel_left₀ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha.le)
  exact ⟨SchwartzMap.compCLMOfAntilipschitz ℝ hg hanti f, fun t => by simp⟩

/-! ### Strong maximal function: slices, dilations, monotonicity -/

/-- Horizontal slices of a nonnegative lower semicontinuous function: the one-dimensional
maximal function in the first variable is dominated by the strong maximal function. -/
lemma k15v_hslice_le_strong (h : Plane → ℝ) (hh : LowerSemicontinuous h) (h0 : ∀ y, 0 ≤ h y)
    (x y : ℝ) :
    Hunt.maximalE (fun t ↦ ENNReal.ofReal (h (point t y))) x ≤ strongMaximal h (point x y) := by
  have hm : Measurable h := hh.measurable
  unfold Hunt.maximalE
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
  set Φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ t in Icc a b, ENNReal.ofReal (h (point t s)) with hΦ
  change Φ y / ENNReal.ofReal (b - a) ≤ _
  have hL0 : ENNReal.ofReal (b - a) ≠ 0 := by simp; linarith
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hc1 : c * ENNReal.ofReal (b - a) < Φ y :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hL0) (Or.inl ENNReal.ofReal_ne_top)).mp hc
  have hlsc : LowerSemicontinuousAt Φ y := by
    rw [lowerSemicontinuousAt_iff_le_liminf]
    have hpt : ∀ t, ENNReal.ofReal (h (point t y)) ≤
        liminf (fun s => ENNReal.ofReal (h (point t s))) (𝓝 y) := by
      intro t
      have h1 : LowerSemicontinuousAt (h ∘ fun s => point t s) y :=
        LowerSemicontinuousAt.comp (g := fun s => point t s) (hh (point t y))
          (v07_point_cont_left t).continuousAt
      have h2 : LowerSemicontinuousAt (fun s => ENNReal.ofReal (h (point t s))) y :=
        ENNReal.continuous_ofReal.continuousAt.comp_lowerSemicontinuousAt h1
          (fun _ _ hle => ENNReal.ofReal_le_ofReal hle)
      exact lowerSemicontinuousAt_iff_le_liminf.mp h2
    calc Φ y ≤ ∫⁻ t in Icc a b, liminf (fun s => ENNReal.ofReal (h (point t s))) (𝓝 y) :=
          lintegral_mono fun t => hpt t
      _ ≤ liminf Φ (𝓝 y) :=
          lintegral_liminf_le' fun s =>
            (ENNReal.measurable_ofReal.comp
              (hm.comp (v07_point_cont_right s).measurable)).aemeasurable
  have hev : ∀ᶠ s in 𝓝 y, c * ENNReal.ofReal (b - a) < Φ s := hlsc _ hc1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  set A := point a (y - δ / 2) with hA
  set B := point b (y + δ / 2) with hB
  have hAB : ∀ i, A i < B i := by
    rw [Fin.forall_fin_two]; simp only [hA, hB, v07_point0, v07_point1]
    constructor <;> linarith
  have hxAB : point x y ∈ box A B := by
    show ∀ i, (point x y) i ∈ Icc (A i) (B i)
    rw [Fin.forall_fin_two]; simp only [hA, hB, v07_point0, v07_point1, mem_Icc]
    exact ⟨hx, ⟨by linarith, by linarith⟩⟩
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
  have hpm : Measurable (fun p : ℝ × ℝ => point p.1 p.2) := v07P.measurable
  have hmeas : AEMeasurable (Function.uncurry fun (u v : ℝ) => ENNReal.ofReal (h (point u v)))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (y - δ / 2) (y + δ / 2)))) :=
    (ENNReal.measurable_ofReal.comp (hm.comp hpm)).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  change c * ENNReal.ofReal (δ * (b - a)) ≤ ∫⁻ u in Icc (y - δ / 2) (y + δ / 2), Φ u
  calc c * ENNReal.ofReal (δ * (b - a))
      = ∫⁻ _ in Icc (y - δ / 2) (y + δ / 2), c * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hδ.le]
        ring_nf
    _ ≤ ∫⁻ u in Icc (y - δ / 2) (y + δ / 2), Φ u := by
        refine setLIntegral_mono' measurableSet_Icc fun u hu => (hδ' ?_).le
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]

/-- The strong maximal function commutes with anisotropic dilations (one inequality). -/
lemma k15v_strong_comp (e₀ e₁ m : ℤ) (u : Plane → ℝ) (y : Plane) :
    strongMaximal (fun z => u (anisoDilation e₀ e₁ m z)) y ≤
      strongMaximal u (anisoDilation e₀ e₁ m y) := by
  unfold strongMaximal
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hy => ?_
  have hd0 : ∀ z : Plane, (anisoDilation e₀ e₁ m z) 0 = pow2 (e₀ * m) * z 0 := fun z => by
    simp [anisoDilation]
  have hd1 : ∀ z : Plane, (anisoDilation e₀ e₁ m z) 1 = pow2 (e₁ * m) * z 1 := fun z => by
    simp [anisoDilation]
  have hp0 := pow2_pos (e₀ * m)
  have hp1 := pow2_pos (e₁ * m)
  set a' := anisoDilation e₀ e₁ m a with ha'
  set b' := anisoDilation e₀ e₁ m b with hb'
  have hmem : ∀ z : Plane, (∀ i, z i ∈ Icc (a i) (b i)) ↔
      (∀ i, (anisoDilation e₀ e₁ m z) i ∈ Icc (a' i) (b' i)) := by
    intro z
    simp only [Fin.forall_fin_two, mem_Icc, ha', hb', hd0, hd1]
    rw [mul_le_mul_iff_of_pos_left hp0, mul_le_mul_iff_of_pos_left hp0,
      mul_le_mul_iff_of_pos_left hp1, mul_le_mul_iff_of_pos_left hp1]
  set S := {z : Plane | ∀ i, z i ∈ Icc (a i) (b i)} with hS
  set S' := {z : Plane | ∀ i, z i ∈ Icc (a' i) (b' i)} with hS'
  have hind : (S.indicator fun z => ENNReal.ofReal |u (anisoDilation e₀ e₁ m z)|) =
      fun z => S'.indicator (fun z => ENNReal.ofReal |u z|) (anisoDilation e₀ e₁ m z) := by
    funext z
    by_cases hz : z ∈ S
    · have hz' : anisoDilation e₀ e₁ m z ∈ S' := (hmem z).1 hz
      rw [indicator_of_mem hz, indicator_of_mem hz']
    · have hz' : anisoDilation e₀ e₁ m z ∉ S' := fun h => hz ((hmem z).2 h)
      rw [indicator_of_notMem hz, indicator_of_notMem hz']
  have hint : ∫⁻ z in S, ENNReal.ofReal |u (anisoDilation e₀ e₁ m z)| =
      ENNReal.ofReal (k15cJac e₀ e₁ m)⁻¹ * ∫⁻ z in S', ENNReal.ofReal |u z| := by
    rw [← lintegral_indicator (show MeasurableSet S from v07_box_meas a b), ← lintegral_indicator (show MeasurableSet S' from v07_box_meas a' b'),
      hind, k15c_lintegral_comp]
  have harea : (b' 0 - a' 0) * (b' 1 - a' 1) =
      k15cJac e₀ e₁ m * ((b 0 - a 0) * (b 1 - a 1)) := by
    rw [ha', hb', hd0, hd0, hd1, hd1]; unfold k15cJac; ring
  have hJ := k15c_jac_pos e₀ e₁ m
  have hc0 : ENNReal.ofReal (k15cJac e₀ e₁ m)⁻¹ ≠ 0 := by simpa using hJ
  have hcan : ENNReal.ofReal (k15cJac e₀ e₁ m)⁻¹ * ENNReal.ofReal (k15cJac e₀ e₁ m) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hJ.le), inv_mul_cancel₀ hJ.ne', ENNReal.ofReal_one]
  have heq : (∫⁻ z in S, ENNReal.ofReal |u (anisoDilation e₀ e₁ m z)|) /
        ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) =
      (∫⁻ z in S', ENNReal.ofReal |u z|) / ENNReal.ofReal ((b' 0 - a' 0) * (b' 1 - a' 1)) := by
    rw [hint, harea, ENNReal.ofReal_mul hJ.le,
      ← ENNReal.mul_div_mul_left _ (ENNReal.ofReal (k15cJac e₀ e₁ m) * _) hc0
        ENNReal.ofReal_ne_top,
      ← mul_assoc, hcan, one_mul]
  have hab' : ∀ i, a' i < b' i := by
    rw [Fin.forall_fin_two, ha', hb', hd0, hd0, hd1, hd1]
    exact ⟨mul_lt_mul_of_pos_left (hab 0) hp0, mul_lt_mul_of_pos_left (hab 1) hp1⟩
  rw [heq]
  exact le_iSup_of_le a' (le_iSup_of_le b' (le_iSup_of_le hab'
    (le_iSup_of_le ((hmem y).1 hy) le_rfl)))

lemma k15v_strong_mono (F G : Plane → ℝ) (hFG : ∀ z, |F z| ≤ |G z|) (x : Plane) :
    strongMaximal F x ≤ strongMaximal G x := by
  unfold strongMaximal
  refine iSup_mono fun a => iSup_mono fun b => iSup_mono fun _ => iSup_mono fun _ => ?_
  gcongr ?_ / _
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hFG z)

lemma k15v_strong_const_mul (c : ℝ) (hc : 0 ≤ c) (F : Plane → ℝ) (x : Plane) :
    strongMaximal (fun z => c * F z) x ≤ ENNReal.ofReal c * strongMaximal F x := by
  unfold strongMaximal
  rw [ENNReal.mul_iSup]; refine iSup_mono fun a => ?_
  rw [ENNReal.mul_iSup]; refine iSup_mono fun b => ?_
  rw [ENNReal.mul_iSup]; refine iSup_mono fun _ => ?_
  rw [ENNReal.mul_iSup]; refine iSup_mono fun _ => ?_
  have h : ∀ z, ENNReal.ofReal |c * F z| = ENNReal.ofReal c * ENNReal.ofReal |F z| := fun z => by
    rw [abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc]

lemma k15v_aniso_cont (e₀ e₁ m : ℤ) : Continuous (anisoDilation e₀ e₁ m) := by
  have hc : Continuous (⇑(k15c_lin e₀ e₁ m) : Plane → Plane) :=
    LinearMap.continuous_of_finiteDimensional _
  have : (⇑(k15c_lin e₀ e₁ m) : Plane → Plane) = anisoDilation e₀ e₁ m :=
    funext fun u ↦ k15c_lin_apply _ _ _ u
  rwa [← this]

/-- Envelope for the normalized high-pass inputs, `V_ℓ ≲ C^{(1)} f_ℓ + M^{(1)} C^{(1)} f_ℓ`,
in band coordinates. Proof: `V = C_H f_i' + C·(M^{(1)} C_H f_i')`, `f_i' = f_i ∘ D_{-ℓ}`;
the low-pass part `H^τ f * (s⁻¹ Φ̌(·/s))` is bounded by the horizontal maximal function of
`C_H f_i'` (Schwartz kernel); `C_H` and all maximal operators commute with `D_ℓ`; for the
lower semicontinuous `h = C_H f_i` one has `M^{(1)} h, M^{(2)} h ≤ M_S h` (Fatou), so
`M^{(2)} V ≤ C M_S(M_S h) ≤ C M_S(exceptionalEnvelope f) ≤ C λ/25` off the rescaled `U`. -/
theorem k15c_highHilbert_envelope (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) :
    ∃ Cv > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (i : Fin n) (ell : ℤ) (lam : ℝ),
    0 < lam →
    ∃ V : Plane → ℝ, Measurable V ∧ (∀ u, 0 ≤ V u) ∧
      (∀ s τ u, 0 < s →
        ‖horizontalMultiplier (highHilbertSymbol Φ s τ)
          (fun u ↦ f i (anisoDilation e₀ e₁ (-ell) u)) u‖ ≤ V u) ∧
      ∀ x z, point x z ∉ k15cResU e₀ e₁ ell (exceptionalSet (exceptionalEnvelope f) lam) →
        maximal1 (fun y ↦ (V (point x y) : ℂ)) z ≤ ENNReal.ofReal (Cv * lam) := by
  obtain ⟨CΦ, hCΦ, hH12⟩ := Hunt.carleson_hilbert_and_smooth_truncation.2 Φ hΦ.1 hΦ.2.1
  refine ⟨(1 + CΦ) / 25 + 1, by positivity, ?_⟩
  intro n f i ell lam hlam
  obtain ⟨⟨K, hK⟩, hlsc⟩ := v07_hc_reg (f i)
  set h : Plane → ℝ := horizontalCarleson (f i) with hh
  have h0 : ∀ z, 0 ≤ h z := fun z => v07_hc_nonneg _ z
  have hKabs : ∀ z, |h z| ≤ K := fun z => by rw [abs_of_nonneg (h0 z)]; exact hK z
  set D : Plane → Plane := anisoDilation e₀ e₁ (-ell) with hD
  have hDc : Continuous D := k15v_aniso_cont _ _ _
  set R : Plane → ℝ := realStrong h with hR
  set V : Plane → ℝ := fun u => (1 + CΦ) * R (D u) with hV
  have hV0 : ∀ u, 0 ≤ V u := fun u => mul_nonneg (by linarith) (v07_realStrong_nonneg _ _)
  have hVm : Measurable V :=
    measurable_const.mul ((v07_realStrong_meas h).comp (k15c_aniso_meas _ _ _))
  have hfinS : ∀ w, strongMaximal h w = ENNReal.ofReal (R w) := fun w => by
    rw [hR, realStrong, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v07_strong_le_const h K hKabs w))]
  refine ⟨V, hVm, hV0, ?_, ?_⟩
  · intro s τ u hs
    set a := pow2 (e₀ * -ell) with ha
    set c := pow2 (e₁ * -ell) * u 1 with hc
    have hapos : 0 < a := pow2_pos _
    obtain ⟨g, hg⟩ := k15v_slice_dil (f i) a c hapos
    have hDpt : ∀ t, D (point t (u 1)) = point (a * t) c := fun t => by
      simp only [hD, anisoDilation, v07_point0, v07_point1, ha, hc]
    have hslice : (fun y => f i (D (point y (u 1)))) = ⇑g :=
      funext fun y => by rw [hg, hDpt]
    have hlhs : horizontalMultiplier (highHilbertSymbol Φ s τ) (fun u ↦ f i (D u)) u =
        multiplier1 (highHilbertSymbol Φ s τ) g (u 0) := by
      show multiplier1 _ (fun y => f i (D (point y (u 1)))) (u 0) = _
      rw [hslice]
    have hcar : ∀ t, carleson1 g t = ENNReal.ofReal (h (D (point t (u 1)))) := by
      intro t
      have e1 : carleson1 g t = carleson1 (fun t => f i (point (a * t) c)) t := by
        congr 1; exact funext hg
      have e2 := k15v_carleson1_dil (fun w => f i (point w c)) a hapos t
      beta_reduce at e2
      rw [e1, e2, k15v_carleson1_slice, hDpt]
    have hcarfun : carleson1 g = fun t => ENNReal.ofReal (h (point t (u 1) |> D)) :=
      funext hcar
    have hb := (hH12 g s τ (u 0) hs).2
    have hhD : LowerSemicontinuous (fun z => h (D z)) := hlsc.comp hDc
    have hT1 : carleson1 g (u 0) ≤ strongMaximal h (D u) := by
      rw [hcar, w05_point_eta]; exact v07_le_strong h hlsc (D u)
    have hT2 : Hunt.maximalE (carleson1 g) (u 0) ≤ strongMaximal h (D u) := by
      rw [hcarfun]
      calc Hunt.maximalE (fun t => ENNReal.ofReal (h (D (point t (u 1))))) (u 0)
          ≤ strongMaximal (fun z => h (D z)) (point (u 0) (u 1)) :=
            k15v_hslice_le_strong (fun z => h (D z)) hhD (fun z => h0 _) (u 0) (u 1)
        _ ≤ strongMaximal h (D (point (u 0) (u 1))) := k15v_strong_comp e₀ e₁ (-ell) h _
        _ = strongMaximal h (D u) := by rw [w05_point_eta]
    have key : ENNReal.ofReal ‖horizontalMultiplier (highHilbertSymbol Φ s τ)
        (fun u ↦ f i (D u)) u‖ ≤ ENNReal.ofReal (V u) := by
      rw [hlhs]
      calc _ ≤ carleson1 g (u 0) + ENNReal.ofReal CΦ * Hunt.maximalE (carleson1 g) (u 0) := hb
        _ ≤ strongMaximal h (D u) + ENNReal.ofReal CΦ * strongMaximal h (D u) := by
            gcongr
        _ = ENNReal.ofReal (V u) := by
            rw [hfinS, ← ENNReal.ofReal_mul hCΦ.le,
              ← ENNReal.ofReal_add (v07_realStrong_nonneg _ _)
                (mul_nonneg hCΦ.le (v07_realStrong_nonneg _ _))]
            congr 1; simp only [hV]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (hV0 u)).mp key
  · intro x z hxz
    have hE : strongMaximal (exceptionalEnvelope f) (D (point x z)) ≤ ENNReal.ofReal (lam / 25) :=
      le_of_not_gt fun hlt => hxz hlt
    have hVlsc : LowerSemicontinuous V := by
      have hRD : LowerSemicontinuous (R ∘ D) := (v07_realStrong_lsc h K hKabs).comp hDc
      exact Continuous.comp_lowerSemicontinuous (g := fun r : ℝ => (1 + CΦ) * r)
        (continuous_const.mul continuous_id) hRD
        (fun p q hpq => mul_le_mul_of_nonneg_left hpq (by linarith))
    have hmono : ∀ w, |R w| ≤ |exceptionalEnvelope f w| := fun w => by
      rw [abs_of_nonneg (v07_realStrong_nonneg _ _), abs_of_nonneg (v07_env_nonneg f w)]
      exact v07_rs_le_env f i w
    calc maximal1 (fun y ↦ (V (point x y) : ℂ)) z ≤ strongMaximal V (point x z) :=
          v07_slice_le_strong V hVlsc hV0 x z
      _ ≤ strongMaximal (fun w => (1 + CΦ) * R w) (D (point x z)) :=
          k15v_strong_comp e₀ e₁ (-ell) (fun w => (1 + CΦ) * R w) (point x z)
      _ ≤ ENNReal.ofReal (1 + CΦ) * strongMaximal R (D (point x z)) :=
          k15v_strong_const_mul _ (by linarith) R _
      _ ≤ ENNReal.ofReal (1 + CΦ) * strongMaximal (exceptionalEnvelope f) (D (point x z)) := by
          gcongr; exact k15v_strong_mono R _ hmono _
      _ ≤ ENNReal.ofReal (1 + CΦ) * ENNReal.ofReal (lam / 25) := by gcongr
      _ ≤ ENNReal.ofReal (((1 + CΦ) / 25 + 1) * lam) := by
          rw [← ENNReal.ofReal_mul (by linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : ((1 + CΦ) / 25 + 1) * lam = (1 + CΦ) * (lam / 25) + lam := by ring
          linarith

/-- The cell `2^{-m} I` (vertical rescaling of a cell); for odd `m` the grid parity flips. -/
def k15iResc (m : ℤ) (I : Cell) : Cell :=
  if Even m then ⟨I.k - m, I.index, I.grid⟩
  else ⟨I.k - m, I.index + (if Even I.k then 1 else -1) * (if I.grid = 0 then 0 else 1),
    if I.grid = 0 then 0 else if I.grid = 1 then 2 else 1⟩

lemma k15i_pow2_inv (m : ℤ) : pow2 m * pow2 (-m) = 1 := by
  rw [k15c_pow2_mul, show m + -m = 0 by ring]; simp [pow2]

lemma k15i_resc_k (m : ℤ) (I : Cell) : (k15iResc m I).k = I.k - m := by
  unfold k15iResc; split_ifs <;> rfl

lemma k15i_resc_length (m : ℤ) (I : Cell) : (k15iResc m I).length = pow2 (-m) * I.length := by
  unfold Cell.length; rw [k15i_resc_k, k15c_pow2_mul]; congr 1; ring

lemma k15i_resc_left (m : ℤ) (I : Cell) : (k15iResc m I).left = pow2 (-m) * I.left := by
  obtain ⟨k, n, r⟩ := I
  have hp : pow2 (k - m) = pow2 (-m) * pow2 k := by rw [k15c_pow2_mul]; congr 1; ring
  unfold k15iResc
  by_cases hm : Even m
  · rw [ite_eq_left hm]; unfold Cell.left Cell.length; simp only
    have : (-1:ℝ) ^ (k - m) = (-1) ^ k := by
      rw [zpow_sub₀ (by norm_num), hm.neg_one_zpow, div_one]
    rw [hp, this]; ring
  · rw [ite_eq_right hm]; unfold Cell.left Cell.length
    have hm' : Odd m := Int.not_even_iff_odd.mp hm
    have h1 : (-1:ℝ) ^ (k - m) = -(-1) ^ k := by
      rw [zpow_sub₀ (by norm_num), hm'.neg_one_zpow]; ring
    simp only
    rw [hp, h1]
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow]
      fin_cases r <;> simp [hk] <;> ring
    · rw [hk.neg_one_zpow]
      have hk' : ¬ Even k := Int.not_even_iff_odd.mpr hk
      fin_cases r <;> simp [hk'] <;> ring

lemma k15i_resc_center (m : ℤ) (I : Cell) : (k15iResc m I).center = pow2 (-m) * I.center := by
  unfold Cell.center; rw [k15i_resc_left, k15i_resc_length]; ring

lemma k15i_resc_mem (m : ℤ) (I : Cell) {y : ℝ} (hy : y ∈ (k15iResc m I).set) :
    pow2 m * y ∈ I.set := by
  unfold Cell.set at *
  rw [k15i_resc_left, k15i_resc_length] at hy
  have hq := pow2_pos m
  have hinv := k15i_pow2_inv m
  obtain ⟨h1, h2⟩ := hy
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hq.le
    rw [← mul_assoc, hinv, one_mul] at this; exact this
  · have := mul_lt_mul_of_pos_left h2 hq
    rw [mul_add, ← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at this; exact this

lemma k15i_resc_inj (m : ℤ) {I₁ I₂ : Cell} (h : k15iResc m I₁ = k15iResc m I₂)
    (hg : I₁.grid = I₂.grid) : I₁ = I₂ := by
  have hk : I₁.k = I₂.k := by
    have := congrArg Cell.k h; rw [k15i_resc_k, k15i_resc_k] at this; linarith
  have hl : I₁.left = I₂.left := by
    have := congrArg Cell.left h; rw [k15i_resc_left, k15i_resc_left] at this
    exact mul_left_cancel₀ (pow2_pos _).ne' this
  refine s03_cell_eq I₁ I₂ hk hg I₁.left (s03_left_mem I₁) ?_
  rw [hl]; exact s03_left_mem I₂

/-! ### Geometry of the rescaling -/

lemma k15i_aniso_pt (e₀ e₁ l : ℤ) (x0 x1 : ℝ) :
    anisoDilation e₀ e₁ l (point x0 x1) = point (pow2 (e₀ * l) * x0) (pow2 (e₁ * l) * x1) := by
  unfold anisoDilation; rw [s03_point0, s03_point1]

lemma k15i_aniso_back (e₀ e₁ l : ℤ) (x0 y : ℝ) :
    anisoDilation e₀ e₁ (-l) (point (pow2 (e₀ * l) * x0) (pow2 (e₁ * l) * y)) = point x0 y := by
  rw [k15i_aniso_pt, ← mul_assoc, ← mul_assoc, k15c_pow2_mul, k15c_pow2_mul,
    show e₀ * -l + e₀ * l = 0 by ring, show e₁ * -l + e₁ * l = 0 by ring]
  simp [pow2]

lemma k15i_sub (e₀ e₁ l : ℤ) (U : Set Plane) (x0 : ℝ) {I : Cell}
    (hI : I.set ⊆ {y | point (pow2 (e₀ * l) * x0) y ∈ k15cResU e₀ e₁ l U}) :
    (k15iResc (e₁ * l) I).set ⊆ {y | point x0 y ∈ U} := by
  intro y hy
  have := hI (k15i_resc_mem _ I hy)
  simp only [Set.mem_ofPred_eq, k15cResU] at this ⊢
  rwa [k15i_aniso_back] at this

/-! ### Selection uniqueness for `GenUniverse` -/

lemma k15i_sel_unique {σ c : ℝ} {a : Fin 3} {P : Finset Tile} (hU : GenUniverse σ c a P)
    {p p' : Tile} (hp : p ∈ P) (hp' : p' ∈ P) (hI : p.I = p'.I) (u : ℝ)
    (h : u ∈ p.omega.set) (h' : u ∈ p'.omega.set) : p = p' := by
  obtain ⟨-, -, -, -, hval, ⟨r, s, hrs⟩, -⟩ := hU
  obtain ⟨-, v1, v2, -, v4, v5, -⟩ := hval p hp
  obtain ⟨-, v1', v2', -, v4', v5', -⟩ := hval p' hp'
  have homega : p.omega = p'.omega :=
    s03_cell_eq _ _ (by rw [v1, v1', hI]) (by rw [v2, v2']) u h h'
  have hcoarse : p.coarse = p'.coarse :=
    s03_cell_eq _ _ (by rw [v4, v4', hI]) (by rw [(hrs p hp).2.1, (hrs p' hp').2.1])
      p.omega.center (v5 (s03_center_mem_dilate _ _ (by norm_num)))
      (by rw [homega]; exact v5' (s03_center_mem_dilate _ _ (by norm_num)))
  have hband : p.band = p'.band := by rw [(hrs p hp).2.2, (hrs p' hp').2.2]
  obtain ⟨I1, o1, c1, b1⟩ := p
  obtain ⟨I2, o2, c2, b2⟩ := p'
  simp only at hI homega hcoarse hband
  subst hI homega hcoarse hband
  rfl

/-! ### Per-tile estimate -/

/-- The weight of a cell `J` (original coordinates) at height `x1`. -/
def k15iK (A M : ℝ) (U' : Set ℝ) (x1 : ℝ) (J : Cell) : ℝ :=
  2^83 * A^2 * M * (J.length / s03L U' J)^39 * ((1 + |x1 - J.center| / s03L U' J)^40)⁻¹

lemma k15i_K_nonneg (A M : ℝ) (hM : 0 ≤ M) (U' : Set ℝ) (x1 : ℝ) (J : Cell) :
    0 ≤ k15iK A M U' x1 J := by
  unfold k15iK
  have h1 : 0 ≤ s03L U' J := ENNReal.toReal_nonneg
  have h2 : 0 ≤ J.length / s03L U' J := div_nonneg (pow2_pos _).le h1
  have h3 : 0 ≤ |x1 - J.center| / s03L U' J := div_nonneg (abs_nonneg _) h1
  positivity

/-- Pointwise core of the inactive-tile estimate, with the geometric data given as numbers. -/
lemma k15i_core {A M s L d z x1 : ℝ} {I : Cell} {ξ ξ' : ℝ} {φ ψ : ℝ → ℂ} {F : ℝ → ℂ}
    {W : ℝ → ℝ} (hφ : Adapted1 A I ξ φ) (hψ : Adapted1 A I ξ' ψ) (hA : 0 < A) (hM : 0 ≤ M)
    (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (hFW : ∀ y, ‖F y‖ ≤ W y)
    (hs : s = I.length) (hsL : s ≤ L) (hLd : L ≤ d) (hd : d = |x1 - I.center|)
    (hzc : |z - I.center| ≤ L)
    (hmax : ∀ a b, a < b → z ∈ Icc a b →
      ∫⁻ y in Icc a b, ENNReal.ofReal (W y) ≤ ENNReal.ofReal (M * (b - a))) :
    ‖coeff F φ * ψ x1‖ ≤ 2^83 * A^2 * M * (s / L)^39 * ((1 + d / L)^40)⁻¹ := by
  have hs0 : 0 < s := by rw [hs]; exact pow2_pos _
  have hL : 0 < L := hs0.trans_le hsL
  set cc := I.center
  have hdφ := fun y ↦ s03_decay hφ y
  have hdψ := s03_decay hψ x1
  set a := A * s^(-(1/2:ℝ)) with ha
  have ha0 : 0 ≤ a := by positivity
  have hW' : Measurable (fun y ↦ ENNReal.ofReal (W y)) := ENNReal.measurable_ofReal.comp hW
  have hcoef_l := s03_coef_lint _ hW' cc s L M z hs0 hL.le hM hzc hmax
  have hcoef : ‖coeff F φ‖ ≤ a * (2^42 * M * (s + L)) := by
    unfold coeff
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have hle : ∫⁻ y, ENNReal.ofReal ‖F y * conj (φ y)‖ ≤ ENNReal.ofReal a *
        ∫⁻ y, ENNReal.ofReal (W y) * ENNReal.ofReal (((1+|y-cc|/s)^40)⁻¹) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [norm_mul, Complex.norm_conj, ← ENNReal.ofReal_mul (hW0 _),
        ← ENNReal.ofReal_mul ha0]
      apply ENNReal.ofReal_le_ofReal
      have := hdφ y
      rw [← hs] at this
      calc ‖F y‖ * ‖φ y‖ ≤ W y * (a * ((1+|y-cc|/s)^40)⁻¹) :=
            mul_le_mul (hFW y) this (norm_nonneg _) (hW0 _)
        _ = a * (W y * ((1+|y-cc|/s)^40)⁻¹) := by ring
    have hle2 := hle.trans (mul_le_mul_right hcoef_l _)
    rw [← ENNReal.ofReal_mul ha0] at hle2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle2
  have hpsi : ‖ψ x1‖ ≤ a * ((1 + d/s)^40)⁻¹ := by rw [hd, ha, hs]; exact hdψ
  have hss : a * a = A^2 / s := by
    rw [ha]
    have : s^(-(1/2:ℝ)) * s^(-(1/2:ℝ)) = s⁻¹ := by
      rw [← Real.rpow_add hs0]; norm_num; exact Real.rpow_neg_one s
    calc A * s^(-(1/2:ℝ)) * (A * s^(-(1/2:ℝ))) = A^2 * (s^(-(1/2:ℝ)) * s^(-(1/2:ℝ))) := by ring
      _ = A^2 / s := by rw [this, div_eq_mul_inv]
  have halg := s03_alg s L d hs0 hsL hLd
  rw [norm_mul]
  calc ‖coeff F φ‖ * ‖ψ x1‖ ≤ (a * (2^42 * M * (s + L))) * (a * ((1 + d/s)^40)⁻¹) := by
        gcongr
    _ ≤ (a * (2^42 * M * (2 * L))) * (a * ((1 + d/s)^40)⁻¹) := by gcongr; linarith
    _ = 2^43 * M * A^2 * (L / s * ((1 + d/s)^40)⁻¹) := by
        rw [show (a * (2^42 * M * (2 * L))) * (a * ((1 + d/s)^40)⁻¹) =
          2^43 * M * L * (a * a) * ((1 + d/s)^40)⁻¹ by ring, hss]
        field_simp
    _ ≤ 2^43 * M * A^2 * (2^40 * (s/L)^39 * ((1 + d/L)^40)⁻¹) := by gcongr
    _ = 2^83 * A^2 * M * (s / L)^39 * ((1 + d / L)^40)⁻¹ := by ring

/-- Per-tile bound: a band-`l` tile inactive for the rescaled set is bounded by the weight of
its rescaled cell in original coordinates. -/
lemma k15i_tile {A M : ℝ} {e₀ e₁ l : ℤ} {U : Set Plane} {x0 x1 : ℝ} {W : Plane → ℝ} {I : Cell}
    {ξ ξ' : ℝ} {φ ψ : ℝ → ℂ} {F : ℝ → ℂ}
    (hφ : Adapted1 A I ξ φ) (hψ : Adapted1 A I ξ' ψ) (hA : 0 < A) (hM : 0 ≤ M)
    (hW : Measurable W) (hW0 : ∀ u, 0 ≤ W u)
    (hF : ∀ y, ‖F y‖ ≤ W (point (pow2 (e₀ * l) * x0) y))
    (hmaxW : ∀ x z, point x z ∉ k15cResU e₀ e₁ l U →
      maximal1 (fun y ↦ (W (point x y) : ℂ)) z ≤ ENNReal.ofReal M)
    (hUo : IsOpen {y | point x0 y ∈ U}) (hUf : volume {y | point x0 y ∈ U} < ∞)
    (hI : I.set ⊆ {y | point (pow2 (e₀ * l) * x0) y ∈ k15cResU e₀ e₁ l U})
    (hMx : maximal1 (fun y ↦ if y ∈ {y | point x0 y ∈ U} then (1:ℂ) else 0) x1 ≤ 1/10) :
    ‖coeff F φ * ψ (pow2 (e₁ * l) * x1)‖ ≤
      k15iK A M {y | point x0 y ∈ U} x1 (k15iResc (e₁ * l) I) := by
  set U' := {y | point x0 y ∈ U} with hU'
  set J := k15iResc (e₁ * l) I with hJ
  set m := e₁ * l with hm
  set u0 := pow2 (e₀ * l) * x0 with hu0
  have hJsub : J.set ⊆ U' := k15i_sub e₀ e₁ l U x0 hI
  set L0 := s03L U' J with hL0
  have hlen := s03_len_le hUf hJsub
  have hL0p := s03_L_pos hUf hJsub
  have hfar := s03_far hUf hJsub x1 hMx
  obtain ⟨z, hzU, hz⟩ := s03_endpoint hUo hUf hJsub
  have hzc0 : |z - J.center| ≤ L0 := hz J.center (s03_I_sub hJsub (s03_center_mem _))
  set q := pow2 m with hq
  have hq0 : 0 < q := pow2_pos m
  have hinv : q * pow2 (-m) = 1 := k15i_pow2_inv m
  have hIlen : I.length = q * J.length := by
    rw [hJ, k15i_resc_length, ← mul_assoc, hinv, one_mul]
  have hIc : I.center = q * J.center := by
    rw [hJ, k15i_resc_center, ← mul_assoc, hinv, one_mul]
  have hW' : Measurable (fun y ↦ W (point u0 y)) := hW.comp (s03_point_meas u0)
  have key := k15i_core (M := M) (s := I.length) (L := q * L0) (d := q * |x1 - J.center|)
    (z := q * z) (x1 := q * x1) (W := fun y ↦ W (point u0 y)) hφ hψ hA hM hW'
    (fun y ↦ hW0 _) hF rfl
    (by rw [hIlen]; exact mul_le_mul_of_nonneg_left hlen hq0.le)
    (by apply mul_le_mul_of_nonneg_left _ hq0.le; linarith)
    (by rw [hIc, ← mul_sub, abs_mul, abs_of_pos hq0])
    (by rw [hIc, ← mul_sub, abs_mul, abs_of_pos hq0]
        exact mul_le_mul_of_nonneg_left hzc0 hq0.le)
    (by
      intro a b hab hzab
      have h1 := s03_max_le (fun y ↦ (W (point u0 y) : ℂ)) (q * z) a b hab hzab
      have e : ∀ y, ENNReal.ofReal ‖(W (point u0 y) : ℂ)‖ = ENNReal.ofReal (W (point u0 y)) := by
        intro y; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 _)]
      simp_rw [e] at h1
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul hM]
      refine mul_le_mul_left (hmaxW u0 (q * z) ?_) _
      intro hmem
      simp only [k15cResU, Set.mem_ofPred_eq] at hmem
      rw [hu0, hq, k15i_aniso_back] at hmem
      exact hzU hmem)
  have e1 : I.length / (q * L0) = J.length / L0 := by
    rw [hIlen, mul_div_mul_left _ _ hq0.ne']
  have e2 : q * |x1 - J.center| / (q * L0) = |x1 - J.center| / L0 :=
    mul_div_mul_left _ _ hq0.ne'
  rw [e1, e2] at key
  exact key

/-! ### Pointwise bound for one band -/

lemma k15i_unit {A σ c M : ℝ} {a : Fin 3} {e₀ e₁ l : ℤ} {U : Set Plane} {x0 x1 : ℝ}
    (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) {Q : Finset Tile} {φ ψ : Tile → SchwartzMap ℝ ℂ}
    (Ni : Plane → ℝ) (f' : Plane → ℂ) {W : Plane → ℝ}
    (hφ : GenPacketFamily A σ c a Q φ) (hψ : GenPacketFamily A σ c a Q ψ) (hM : 0 ≤ M)
    (hW : Measurable W) (hW0 : ∀ u, 0 ≤ W u)
    (hVb : ∀ s τ u, 0 < s → ‖horizontalMultiplier (highHilbertSymbol Φ s τ) f' u‖ ≤ W u)
    (hmaxW : ∀ x z, point x z ∉ k15cResU e₀ e₁ l U →
      maximal1 (fun y ↦ (W (point x y) : ℂ)) z ≤ ENNReal.ofReal M)
    (hUo : IsOpen {y | point x0 y ∈ U}) (hUf : volume {y | point x0 y ∈ U} < ∞)
    (hMx : maximal1 (fun y ↦ if y ∈ {y | point x0 y ∈ U} then (1:ℂ) else 0) x1 ≤ 1/10) :
    ‖k15cUnitInact ν Φ γ Q φ ψ (k15cResU e₀ e₁ l U) Ni f'
        (point (pow2 (e₀ * l) * x0) (pow2 (e₁ * l) * x1))‖ ≤
      ∑ J ∈ (Q.filter (fun p ↦ ¬ Active (k15cResU e₀ e₁ l U) (pow2 (e₀ * l) * x0) p)).image
        (fun p ↦ k15iResc (e₁ * l) p.I), k15iK A M {y | point x0 y ∈ U} x1 J := by
  set U' := {y | point x0 y ∈ U} with hU'
  set u0 := pow2 (e₀ * l) * x0 with hu0
  set u1 := pow2 (e₁ * l) * x1 with hu1
  set Ui := k15cResU e₀ e₁ l U with hUi
  set P0 := Q.filter (fun p ↦ ¬ Active Ui u0 p) with hP0
  set rs : Tile → Cell := fun p ↦ k15iResc (e₁ * l) p.I with hrs
  set K : Cell → ℝ := k15iK A M U' x1 with hK
  have hK0 : ∀ J, 0 ≤ K J := fun J ↦ k15i_K_nonneg A M hM U' x1 J
  have hA : 0 < A := hφ.2.1
  obtain ⟨-, -, -, -, -, ⟨r0, s0, hgr⟩, -⟩ := hφ.1
  unfold k15cUnitInact genFiniteModelMode
  simp only [s03_point0]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := P0) (t := P0.image rs) (g := rs)
    (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  set T := (P0.filter (fun p ↦ rs p = J)).filter (fun p ↦ Ni (point u0 u1) ∈ p.omega.set) with hT
  have hTmem : ∀ p ∈ T, p ∈ Q ∧ ¬ Active Ui u0 p ∧ rs p = J ∧ Ni (point u0 u1) ∈ p.omega.set := by
    intro p hp
    simp only [hT, hP0, Finset.mem_filter] at hp
    exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩
  have hcard : T.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp p' hp' ↦ ?_
    obtain ⟨h1, -, h3, h4⟩ := hTmem p hp
    obtain ⟨h1', -, h3', h4'⟩ := hTmem p' hp'
    have hI : p.I = p'.I := k15i_resc_inj _ (h3.trans h3'.symm)
      ((hgr p h1).1.trans (hgr p' h1').1.symm)
    exact k15i_sel_unique hφ.1 h1 h1' hI _ h4 h4'
  have hterm : ∀ p ∈ P0.filter (fun p ↦ rs p = J),
      ‖character ((ν:ℝ) * p.I.length * (Ni (point u0 u1) - p.omega.center) / 2) *
        genFiniteModel Φ γ {p} φ ψ Ni f' (point u0 u1)‖ ≤
      if p ∈ T then K J else 0 := by
    intro p hp
    rw [norm_mul, norm_character, one_mul]
    unfold genFiniteModel
    rw [Finset.sum_singleton]
    simp only [s03_point0, s03_point1]
    by_cases hsel : Ni (point u0 u1) ∈ p.omega.set
    · have hpT : p ∈ T := by rw [hT, Finset.mem_filter]; exact ⟨hp, hsel⟩
      rw [ite_eq_left hsel, ite_eq_left hpT]
      obtain ⟨h1, h2, h3, -⟩ := hTmem p hpT
      rw [← h3]
      exact k15i_tile (hφ.2.2 p h1).1 (hψ.2.2 p h1).1 hA hM hW hW0
        (fun y ↦ hVb _ _ _ (pow2_pos _)) hmaxW hUo hUf (s03_inactive h2) hMx
    · rw [ite_eq_right hsel, norm_zero]
      split_ifs <;> simp [hK0 J]
  calc _ ≤ ∑ p ∈ P0.filter (fun p ↦ rs p = J), (if p ∈ T then K J else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ p ∈ T, K J := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    _ = T.card * K J := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K J := by
        have : (T.card:ℝ) ≤ 1 := by exact_mod_cast hcard
        nlinarith [hK0 J]

/-! ### All cells at a fiber and the fiber integral -/

/-- All rescaled inactive cells at the fiber `x0`, over all bands. -/
def k15iCells {n : ℕ} (e₀ e₁ : ℤ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile) (U : Set Plane)
    (x0 : ℝ) : Finset Cell :=
  Finset.univ.biUnion (fun i ↦ ((P i).filter (fun p ↦
    ¬ Active (k15cResU e₀ e₁ (ell i) U) (pow2 (e₀ * ell i) * x0) p)).image
      (fun p ↦ k15iResc (e₁ * ell i) p.I))

lemma k15i_cells_sub {n : ℕ} (e₀ e₁ : ℤ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile)
    (U : Set Plane) (x0 : ℝ) : ∀ J ∈ k15iCells e₀ e₁ ell P U x0, J.set ⊆ {y | point x0 y ∈ U} := by
  intro J hJ
  simp only [k15iCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter] at hJ
  obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := hJ
  exact k15i_sub e₀ e₁ (ell i) U x0 (s03_inactive hp)

lemma k15i_fiber {A M : ℝ} (hM : 0 ≤ M) {U' : Set ℝ} (hUo : IsOpen U') (hUf : volume U' < ∞)
    (cells : Finset Cell) (hsub : ∀ J ∈ cells, J.set ⊆ U') :
    ∫⁻ x1, ∑ J ∈ cells, ENNReal.ofReal (k15iK A M U' x1 J) ≤
      ENNReal.ofReal (2^128 * A^2 * M) * volume U' := by
  have hr : ∀ J ∈ cells, 0 ≤ 2^83 * A^2 * M * (J.length / s03L U' J)^39 := by
    intro J hJ
    have h1 := s03_L_pos hUf (hsub J hJ)
    have h2 : 0 ≤ J.length / s03L U' J := div_nonneg (pow2_pos J.k).le h1.le
    positivity
  have hgrid : ∑ J ∈ cells, J.length * (J.length / s03L U' J)^38 ≤ 6 * (volume U').toReal := by
    rw [← Finset.sum_fiberwise cells Cell.grid]
    calc ∑ r : Fin 3, ∑ J ∈ cells with J.grid = r, J.length * (J.length / s03L U' J)^38
        ≤ ∑ _r : Fin 3, 2 * (volume U').toReal := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact s03_cells_sum hUo hUf _ r (fun J hJ ↦ (Finset.mem_filter.mp hJ).2)
            (fun J hJ ↦ hsub J (Finset.mem_filter.mp hJ).1)
      _ = 6 * (volume U').toReal := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold k15iK
  calc ∫⁻ x1, ∑ J ∈ cells, ENNReal.ofReal (2^83 * A^2 * M * (J.length / s03L U' J)^39 *
        ((1 + |x1 - J.center| / s03L U' J)^40)⁻¹)
      = ∑ J ∈ cells, ∫⁻ x1, ENNReal.ofReal (2^83 * A^2 * M * (J.length / s03L U' J)^39 *
          ((1 + |x1 - J.center| / s03L U' J)^40)⁻¹) := by
        rw [lintegral_finsetSum]
        intro J _
        exact ENNReal.measurable_ofReal.comp (by fun_prop)
    _ ≤ ∑ J ∈ cells, ENNReal.ofReal (2^42 * (2^83 * A^2 * M *
          (J.length / s03L U' J)^39) * s03L U' J) :=
        Finset.sum_le_sum fun J hJ ↦ s03_K_int _ _ _ (hr J hJ) (s03_L_pos hUf (hsub J hJ))
    _ = ENNReal.ofReal (2^125 * A^2 * M *
          ∑ J ∈ cells, J.length * (J.length / s03L U' J)^38) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (f := fun J ↦ 2^42 * (2^83 * A^2 * M *
          (J.length / s03L U' J)^39) * s03L U' J) (fun J hJ ↦
          mul_nonneg (mul_nonneg (by norm_num) (hr J hJ)) (s03_L_pos hUf (hsub J hJ)).le)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hL := s03_L_pos hUf (hsub J hJ)
        field_simp
    _ ≤ ENNReal.ofReal (2^125 * A^2 * M * (6 * (volume U').toReal)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ ≤ ENNReal.ofReal (2^128 * A^2 * M * (volume U').toReal) := by
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ A^2 * M * (volume U').toReal := by positivity
        nlinarith
    _ = ENNReal.ofReal (2^128 * A^2 * M) * volume U' := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hUf.ne]

/-- The inactive-tile pairing bound for the generalized multiband model. A point selects
only one band, so the pointwise estimate does not acquire the number of bands, and the
estimate is independent of the curve. The vertical phase is unimodular, so no `(1+|ν|)`
loss. Stated for the absolute pairing (the proof bounds this lintegral). The
`[1,4]` selector and `GenUniverse` give at most one upper interval per scale at each point. -/
theorem k15c_inactive_multiband (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ) (Φ : ℝ → ℂ)
    (Bv : ℝ) (hBv : 0 < Bv) :
    ∃ C > 0, ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (U G : Set Plane) (lam : ℝ) (ν : ℤ)
      (ell : Fin n → ℤ) (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ)
      (band : Plane → Fin n) (N : Plane → ℝ) (g : Plane → ℂ) (V : Fin n → Plane → ℝ),
    0 < lam → MeasurableSet U → volume U < ∞ → (∀ x, IsOpen {y | point x y ∈ U}) →
    (∀ i, GenPacketFamily A σ c a (P i) (φ i) ∧ GenPacketFamily A σ c a (P i) (ψ i)) →
    (∀ i, MeasurableSet {x | band x = i}) → Measurable N →
    (∀ x, pow2 (-(e₁ * ell (band x))) * N x ∈ Icc 1 4) → Measurable g →
    (∀ i, Measurable (V i) ∧ ∀ u, 0 ≤ V i u) →
    (∀ i s τ u, 0 < s →
      ‖horizontalMultiplier (highHilbertSymbol Φ s τ)
        (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) u‖ ≤ V i u) →
    (∀ i x z, point x z ∉ k15cResU e₀ e₁ (ell i) U →
      maximal1 (fun y ↦ (V i (point x y) : ℂ)) z ≤ ENNReal.ofReal (Bv * lam)) →
    dominated g (G \ k15cW U) →
    (∫⁻ x, ‖k15cInact ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ) ≤
      ENNReal.ofReal (C * lam * volumeR U) := by
  refine ⟨2^128 * (A^2 + 1) * Bv, by positivity, ?_⟩
  intro n f U G lam ν ell P φ ψ band N g V hlam hU hUf hUo hP _ _ _ _ hV hVb hmax hdom
  have hM : 0 ≤ Bv * lam := by positivity
  set C := 2^128 * (A^2 + 1) * Bv with hC
  set Fn : Plane → ℝ≥0∞ := fun x ↦
    ‖k15cInact ν Φ γ e₀ e₁ ell P φ ψ f band N U x‖ₑ * ‖g x‖ₑ with hFn
  have hCl : 0 < C * lam := by positivity
  -- fiberwise bound
  have hfib : ∀ x0, ∫⁻ x1, Fn (point x0 x1) ≤
      ENNReal.ofReal (C * lam) * volume {y | point x0 y ∈ U} := by
    intro x0
    by_cases hinf : volume {y | point x0 y ∈ U} = ⊤
    · rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCl).ne']; exact le_top
    have hfin : volume {y | point x0 y ∈ U} < ∞ := lt_top_iff_ne_top.mpr hinf
    have hpt : ∀ x1, Fn (point x0 x1) ≤ ∑ J ∈ k15iCells e₀ e₁ ell P U x0,
        ENNReal.ofReal (k15iK A (Bv * lam) {y | point x0 y ∈ U} x1 J) := by
      intro x1
      simp only [hFn]
      by_cases hg0 : g (point x0 x1) = 0
      · rw [hg0, enorm_zero, mul_zero]; exact bot_le
      have hdx := hdom (point x0 x1)
      have hxS : point x0 x1 ∈ G \ k15cW U := by
        by_contra h; rw [ite_eq_right h] at hdx; exact hg0 (norm_le_zero_iff.mp hdx)
      rw [ite_eq_left hxS] at hdx
      have hMx : maximal1 (fun y ↦ if y ∈ {y | point x0 y ∈ U} then (1:ℂ) else 0) x1 ≤ 1/10 := by
        have := hxS.2
        simp only [k15cW, Set.mem_ofPred_eq, not_lt, s03_point0, s03_point1] at this
        exact this
      rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ ↦ k15i_K_nonneg A _ hM _ x1 J),
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_of_le_one_right (norm_nonneg _) hdx).trans ?_
      set i := band (point x0 x1) with hi
      have hunit := k15i_unit (e₀ := e₀) (e₁ := e₁) (l := ell i) (U := U) (x0 := x0) (x1 := x1)
        ν Φ γ (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
        (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (hP i).1 (hP i).2 hM (hV i).1 (hV i).2
        (hVb i) (hmax i) (hUo x0) hfin hMx
      have heq : k15cInact ν Φ γ e₀ e₁ ell P φ ψ f band N U (point x0 x1) =
          k15cUnitInact ν Φ γ (P i) (φ i) (ψ i) (k15cResU e₀ e₁ (ell i) U)
            (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
            (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u))
            (point (pow2 (e₀ * ell i) * x0) (pow2 (e₁ * ell i) * x1)) := by
        rw [← k15i_aniso_pt]; rfl
      rw [heq]
      refine hunit.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun J _ _ ↦ k15i_K_nonneg A _ hM _ x1 J))
      intro J hJ
      simp only [k15iCells, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hJ⟩
    refine (lintegral_mono hpt).trans ?_
    refine (k15i_fiber hM (hUo x0) hfin _ (k15i_cells_sub e₀ e₁ ell P U x0)).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [hC]
    have : 0 ≤ A^2 * (Bv * lam) := by positivity
    nlinarith
  calc ∫⁻ x, Fn x = ∫⁻ z, Fn (s03Pe z) ∂(volume.prod volume) := by
        rw [← s03_Pe_mp.lintegral_comp_emb s03Pe.measurableEmbedding, Measure.volume_eq_prod]
    _ ≤ ∫⁻ x0, ∫⁻ x1, Fn (s03Pe (x0, x1)) := lintegral_prod_le _
    _ ≤ ∫⁻ x0, ENNReal.ofReal (C * lam) * volume {y | point x0 y ∈ U} :=
        lintegral_mono fun x0 ↦ hfib x0
    _ = ENNReal.ofReal (C * lam) * volume U := by
        rw [lintegral_const_mul _ (s03_fib_meas hU), s03_lint hU]
    _ = ENNReal.ofReal (C * lam * volumeR U) := by
        rw [ENNReal.ofReal_mul hCl.le]; unfold volumeR; rw [ENNReal.ofReal_toReal hUf.ne]

/-- The decoupling family of `bounded_shift_smooth_decoupling` for bounded normalized shifts,
`D = 20` (the shift bound of the general-curve envelope:
`|I| |γ(N) - γ(N_q)| ≤ 20` when `N ∈ ω_p`, `N_q ∈ 3ω_p`). This is the conclusion of
`bounded_shift_smooth_decoupling` at `D = 20`. -/
def k15uDec (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ) : Prop :=
  (∀ n, smoothCompact (η n) (Icc (-(9 + 20)) (9 + 20))) ∧
  (∀ r L : ℕ, ∃ C > 0, ∀ (n : ℤ) u,
    ‖iteratedDeriv r (η n) u‖ ≤ C * (1 + |(n : ℝ)|) ^ (-(L : ℤ))) ∧
  (∀ u, HasSum (fun n ↦ η n u) 0) ∧
  (∀ s t τ ξ : ℝ, 0 < s → s * |t - τ| ≤ 20 →
    HasSum (fun n : ℤ ↦ character ((n : ℝ) * s * (t - τ) / (2 * (20 + 2))) * η n (s * (ξ - τ)))
      (highHilbertSymbol Φ s τ ξ - highHilbertSymbol Φ s t ξ)) ∧
  ∀ (d : ℝ) (n : ℤ) (K : Finset ℤ), (∀ k ∈ K, pow2 k * |d| ≤ 20) →
    (∑ k ∈ K, ‖character ((n : ℝ) * pow2 k * d / (2 * (20 + 2))) - 1‖) ≤
      2 * Real.pi * 20 / (20 + 2) * |(n : ℝ)|

lemma k15u_dec_exists (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1) : ∃ η, k15uDec Φ η :=
  bounded_shift_smooth_decoupling Φ hΦ h1 20 (by norm_num)

/-- Tree coefficient energy for the generalized class: only the horizontal freezing map
`√·` is replaced by `γ`: two-part energies at `γ(N_q)`, one-part singletons at their own
`γ(c(ω_p))`, and the decoupling modes of `bounded_shift_smooth_decoupling` (`k15uDec`). -/
def k15uTreeEnergy (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (η : ℤ → ℝ → ℂ)
    (φ : Tile → SchwartzMap ℝ ℂ) (f : Plane → ℂ) (P : Finset Tile) (q : Top) (x e : ℝ) : Prop :=
  ∃ eu er : ℝ, ∃ en : ℤ → ℝ, 0 ≤ eu ∧ 0 ≤ er ∧ (∀ n, 0 ≤ en n) ∧
    Summable (fun n : ℤ ↦ (1+|n|:ℝ)*en n) ∧ eu+er+(∑' n : ℤ, (1+|n|:ℝ)*en n) ≤ e ∧
    TopEnergyBound (twoPart P q) q (fun p ↦ untruncatedCoeff φ f (γ q.freq) p x) eu ∧
    TopEnergyBound (twoPart P q) q (fun p ↦ remainderCoeff Φ φ f (γ q.freq) p x) er ∧
    (∀ n, TopEnergyBound (twoPart P q) q (fun p ↦ modeCoeff η φ f n (γ q.freq) p x) (en n)) ∧
    ∀ p ∈ onePart P q,
      Summable (fun n : ℤ ↦ (2+|n|:ℝ)*‖modeCoeff η φ f n (γ p.omega.center) p x‖) ∧
      ‖untruncatedCoeff φ f (γ p.omega.center) p x‖ +
        ‖remainderCoeff Φ φ f (γ p.omega.center) p x‖ +
        (∑' n : ℤ, (2+|n|:ℝ)*‖modeCoeff η φ f n (γ p.omega.center) p x‖) ≤
          e*Real.sqrt p.I.length

/-! ## 2. Analytic sub-lemmas -/

lemma k15t_fourier_neg (F : SchwartzMap ℝ ℂ) (ζ : ℝ) :
    fourier1 (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) F)) ζ =
      fourier1 F (-ζ) := by
  unfold fourier1
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.neg_apply]
  rw [← integral_neg_eq_self (fun y ↦ F y * character (-y * -ζ))]
  congr 1; funext y; ring_nf

lemma k15t_window (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (q a b : ℤ) (K : Finset ℤ)
    (F : ℤ → SchwartzMap ℝ ℂ) (θ : ℝ → ℂ)
    (hθ : smoothCompact θ (Ioo (-8192) 8192)) (hθ1 : ∀ u ∈ Icc (-4096) 4096, θ u = 1)
    (hK : ∀ k ∈ K, k % 5 = q % 5)
    (ha : a % 5 = q % 5) (hb : b % 5 = q % 5) (hab : a ≤ b)
    (hF : ∀ k ∈ K, tsupport (fourier1 (F k)) ⊆
      (fun ζ ↦ σ * ζ) ⁻¹' Icc (-2050*pow2 (-k)) (-510*pow2 (-k))) (x : ℝ) :
    (∑ k ∈ K.filter (fun k ↦ a ≤ k ∧ k ≤ b), F k x) =
      convolution (fun z ↦ dilation (pow2 a) (inverse1 θ) (σ * z) -
        dilation (pow2 (b+5)) (inverse1 θ) (σ * z)) (fun y ↦ ∑ k ∈ K, F k y) x := by
  rcases hσ with h | h
  · subst h
    simp only [one_mul]
    refine separated_scale_window_identity q a b K F θ hθ hθ1 hK ha hb hab
      (fun k hk z hz ↦ by simpa using hF k hk hz) x
  · subst h
    set F' : ℤ → SchwartzMap ℝ ℂ := fun k ↦
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (F k) with hF'
    have hF'a : ∀ k z, F' k z = F k (-z) := fun k z ↦ by
      simp [hF', SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    have hsupp : ∀ k ∈ K, tsupport (fourier1 (F' k)) ⊆ Icc (-2050*pow2 (-k)) (-510*pow2 (-k)) := by
      intro k hk
      refine closure_minimal (fun ζ hζ ↦ ?_) isClosed_Icc
      rw [Function.mem_support, hF', k15t_fourier_neg] at hζ
      have := hF k hk (subset_tsupport _ hζ)
      simp only [mem_preimage, mem_Icc] at this
      constructor <;> linarith [this.1, this.2]
    have L := separated_scale_window_identity q a b K F' θ hθ hθ1 hK ha hb hab hsupp (-x)
    simp only [hF'a, neg_neg] at L
    rw [L]
    unfold convolution
    rw [← integral_neg_eq_self]
    congr 1; funext y
    simp only [neg_neg]
    congr 1
    congr 1 <;> congr 1 <;> ring

lemma k15t_l05_phi_bound {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) {p : Tile} (hp : p ∈ P) (x : ℝ) :
    ‖φ p x‖ ≤ A * p.I.length^(-(1/2:ℝ)) * (1+|x-p.I.center|/p.I.length)^(-40:ℤ) := by
  have := (hP.2.2 p hp).1 0 (by norm_num) x
  simp only [iteratedDeriv_zero, modulation, norm_mul, norm_character, one_mul, Nat.cast_zero,
    sub_zero] at this
  exact this

lemma k15t_l05_supp {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTwoTree P q) {p : Tile} (hp : p ∈ P) (ξ : ℝ)
    (hξ : 𝓕 (φ p : ℝ → ℂ) ξ ≠ 0) :
    |ξ - q.freq + σ * c / p.I.length| < 2 / p.I.length := by
  have hsub := (hP.2.2 p hp).2
  have hmem : ξ ∈ p.lowerS σ c :=
    hsub (subset_tsupport _ (by rw [Function.mem_support, l05_fourier1_eq]; exact hξ))
  have hq := hT.2 p hp
  have hV := hP.1.2.2.2.2.1 p hp
  have hωk : p.omega.k = -p.I.k := hV.2.1
  have hlen : p.omega.length = (p.I.length)⁻¹ := by
    unfold Cell.length; rw [hωk]; unfold pow2; rw [zpow_neg]
  simp only [Tile.lowerS, Set.mem_ofPred_eq, Cell.set, mem_Ico] at hmem
  simp only [Cell.dilate, Cell.center, mem_Ico] at hq
  rw [hlen] at hmem hq
  rw [abs_lt]
  have e : 2 / p.I.length = 2 * (p.I.length)⁻¹ := by ring
  rw [e]
  constructor <;> linarith

lemma k15t_l05_orth_pair {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTwoTree P q) {p p' : Tile} (hp : p ∈ P) (hp' : p' ∈ P)
    (hmod : p.I.k % 5 = p'.I.k % 5) (hne : p.I.k ≠ p'.I.k) :
    ∫ x, conj (φ p x) * φ p' x = 0 := by
  have hpl := SchwartzMap.integral_inner_fourier_fourier (φ p) (φ p')
  simp only [RCLike.inner_apply'] at hpl
  rw [← hpl]
  have hc : 512 ≤ c := hP.1.2.1
  have hz : ∀ ξ, conj (𝓕 (φ p) ξ) * 𝓕 (φ p') ξ = 0 := by
    intro ξ
    by_contra hne0
    have h1 : 𝓕 (φ p : ℝ → ℂ) ξ ≠ 0 := by
      intro h; apply hne0; rw [SchwartzMap.fourier_coe, h]; simp
    have h2 : 𝓕 (φ p' : ℝ → ℂ) ξ ≠ 0 := by
      intro h; apply hne0; rw [SchwartzMap.fourier_coe (φ p'), h]; simp
    have s1 := k15t_l05_supp hP hT hp ξ h1
    have s2 := k15t_l05_supp hP hT hp' ξ h2
    rcases hP.1.1 with hσ | hσ
    · subst hσ
      simp only [one_mul] at s1 s2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact l05_disj c _ _ _ hc (pow2_pos _) (l05_pow2_sep _ _ hmod hlt) s1 s2
      · exact l05_disj c _ _ _ hc (pow2_pos _) (l05_pow2_sep _ _ hmod.symm hlt) s2 s1
    · subst hσ
      have e : ∀ h : ℝ, |ξ - q.freq + -1 * c / h| = |-(ξ - q.freq) + c / h| := fun h ↦ by
        rw [← abs_neg]; ring_nf
      rw [e] at s1 s2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact l05_disj c _ _ _ hc (pow2_pos _) (l05_pow2_sep _ _ hmod hlt) s1 s2
      · exact l05_disj c _ _ _ hc (pow2_pos _) (l05_pow2_sep _ _ hmod.symm hlt) s2 s1
  simp [hz]

lemma k15t_l05_inj {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top} {offset : ℤ}
    (hP : GenPacketFamily A σ c ag P φ)
    (hoff : ∀ p ∈ P, p.omega.index-(cellAt 0 p.omega.k q.freq).index = offset)
    {p p' : Tile} (hp : p ∈ P) (hp' : p' ∈ P) (hk : p.I.k = p'.I.k)
    (hn : p.I.index = p'.I.index) : p = p' := by
  obtain ⟨_, _, _, _, hV, ⟨r, s, hrs⟩, _⟩ := hP.1
  have V := hV p hp
  have V' := hV p' hp'
  have R := hrs p hp
  have R' := hrs p' hp'
  have hI : p.I = p'.I := l05_cell_ext _ _ hk hn (by rw [R.1, R'.1])
  have hωk : p.omega.k = p'.omega.k := by rw [V.2.1, V'.2.1, hk]
  have hω : p.omega = p'.omega := by
    refine l05_cell_ext _ _ hωk ?_ (by rw [V.2.2.1, V'.2.2.1])
    have e1 := hoff p hp
    have e2 := hoff p' hp'
    rw [hωk] at e1
    omega
  have hmem : ∀ t : Tile, ValidTileS σ c t → t.omega.center ∈ t.coarse.set := by
    intro t ht
    apply ht.2.2.2.2.2.1
    have := pow2_pos t.omega.k
    simp only [Cell.dilate, mem_Ico, Cell.length] at *
    constructor <;> linarith
  have hc : p.coarse = p'.coarse := by
    refine l05_cell_eq_of_mem _ _ (by rw [V.2.2.2.2.1, V'.2.2.2.2.1, hk]) (by rw [R.2.1, R'.2.1])
      p.omega.center (hmem p V) ?_
    rw [hω]; exact hmem p' V'
  exact l05_tile_ext _ _ hI hω hc (by rw [R.2.2, R'.2.2])

lemma k15t_l05_same_scale {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ (t : ℝ) (T : Finset ℤ), ∑ n ∈ T, (1+|t-n|)^(-40:ℤ) ≤ M)
    (S : Finset Tile) (hS : S ⊆ P) (k : ℤ) (hk : ∀ p ∈ S, p.I.k = k)
    (hinj : ∀ p ∈ S, ∀ p' ∈ S, p.I.index = p'.I.index → p = p') (b : Tile → ℂ) :
    ∫ x, ‖∑ p ∈ S, b p * φ p x‖^2 ≤
      A^2 * M * (∫ u : ℝ, (1+|u|)^(-40:ℤ)) * ∑ p ∈ S, ‖b p‖^2 := by
  obtain ⟨_, _, _, _, _, ⟨r, s, hrs⟩, _⟩ := hP.1
  have hA : 0 < A := hP.2.1
  set h := pow2 k with hhdef
  have hh : 0 < h := pow2_pos k
  set I0 := ∫ u : ℝ, (1+|u|)^(-40:ℤ)
  have hI0 : 0 ≤ I0 := integral_nonneg (fun u ↦ by positivity)
  have hlen : ∀ p ∈ S, p.I.length = h := fun p hp ↦ by simp only [Cell.length, hk p hp, h]
  set B := A * h^(-(1/2:ℝ))
  have hB : 0 ≤ B := by positivity
  -- pointwise packet bound
  have hφ : ∀ p ∈ S, ∀ x, ‖φ p x‖ ≤ B * (1+|x-p.I.center|/h)^(-40:ℤ) := by
    intro p hp x
    have := k15t_l05_phi_bound hP (hS hp) x
    rwa [hlen p hp] at this
  -- lattice bound
  have hsumφ : ∀ x, ∑ p ∈ S, ‖φ p x‖ ≤ B * M := by
    intro x
    set t := x/h - (-1:ℝ)^k * (r:ℕ)/3 - 1/2
    have hc : ∀ p ∈ S, |x-p.I.center|/h = |t - p.I.index| := by
      intro p hp
      have hg := (hrs p (hS hp)).1
      rw [show |x-p.I.center|/h = |(x-p.I.center)/h| by rw [abs_div, abs_of_pos hh]]
      congr 1
      simp only [Cell.center, Cell.left, hlen p hp, hk p hp, hg, t]
      field_simp
      ring
    calc ∑ p ∈ S, ‖φ p x‖ ≤ ∑ p ∈ S, B * (1+|t - p.I.index|)^(-40:ℤ) := by
          refine Finset.sum_le_sum (fun p hp ↦ ?_)
          rw [← hc p hp]; exact hφ p hp x
      _ = B * ∑ n ∈ S.image (fun p ↦ p.I.index), (1+|t - n|)^(-40:ℤ) := by
          rw [Finset.mul_sum, Finset.sum_image (fun p hp p' hp' he ↦ hinj p hp p' hp' he)]
      _ ≤ B * M := by gcongr; exact hM t _
  -- pointwise Cauchy-Schwarz
  have hpt : ∀ x, ‖∑ p ∈ S, b p * φ p x‖^2 ≤ (B*M) * ∑ p ∈ S, ‖b p‖^2 * ‖φ p x‖ := by
    intro x
    calc ‖∑ p ∈ S, b p * φ p x‖^2 ≤ (∑ p ∈ S, ‖b p‖ * ‖φ p x‖)^2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
      _ ≤ (∑ p ∈ S, ‖φ p x‖) * ∑ p ∈ S, ‖b p‖^2 * ‖φ p x‖ := by
          apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
          · exact fun _ _ ↦ norm_nonneg _
          · exact fun _ _ ↦ by positivity
          · intro p _; apply le_of_eq; ring
      _ ≤ (B*M) * ∑ p ∈ S, ‖b p‖^2 * ‖φ p x‖ := by
          exact mul_le_mul_of_nonneg_right (hsumφ x) (Finset.sum_nonneg (fun _ _ ↦ by positivity))
  -- each packet's L1 norm
  have hL1 : ∀ p ∈ S, ∫ x, ‖φ p x‖ ≤ B * (h * I0) := by
    intro p hp
    obtain ⟨hdi, hdv⟩ := l05_decay_int p.I.center h hh
    calc ∫ x, ‖φ p x‖ ≤ ∫ x, B * (1+|x-p.I.center|/h)^(-40:ℤ) :=
          integral_mono (φ p).integrable.norm (hdi.const_mul B) (fun x ↦ hφ p hp x)
      _ = B * (h * I0) := by rw [integral_const_mul, hdv]
  have hBB : B * (B * (h * I0)) = A^2 * I0 := by
    simp only [B]
    have : h^(-(1/2:ℝ)) * h^(-(1/2:ℝ)) * h = 1 := by
      rw [← Real.rpow_add hh]; norm_num; rw [Real.rpow_neg_one]; field_simp
    calc A * h ^ (-(1/2:ℝ)) * (A * h ^ (-(1/2:ℝ)) * (h * I0))
        = A^2 * I0 * (h^(-(1/2:ℝ)) * h^(-(1/2:ℝ)) * h) := by ring
      _ = A^2 * I0 := by rw [this, mul_one]
  have hint : Integrable (fun x ↦ (B*M) * ∑ p ∈ S, ‖b p‖^2 * ‖φ p x‖) :=
    (integrable_finsetSum _ (fun p _ ↦ (φ p).integrable.norm.const_mul _)).const_mul _
  calc ∫ x, ‖∑ p ∈ S, b p * φ p x‖^2 ≤ ∫ x, (B*M) * ∑ p ∈ S, ‖b p‖^2 * ‖φ p x‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun x ↦ by positivity) hint
          (Eventually.of_forall hpt)
    _ = (B*M) * ∑ p ∈ S, ‖b p‖^2 * ∫ x, ‖φ p x‖ := by
        rw [integral_const_mul, integral_finsetSum _ (fun p _ ↦ (φ p).integrable.norm.const_mul _)]
        congr 1
        exact Finset.sum_congr rfl (fun p _ ↦ integral_const_mul _ _)
    _ ≤ (B*M) * ∑ p ∈ S, ‖b p‖^2 * (B * (h * I0)) := by
        gcongr with p hp
        exact hL1 p hp
    _ = A^2 * M * I0 * ∑ p ∈ S, ‖b p‖^2 := by
        rw [← Finset.sum_mul]
        rw [show (B*M) * ((∑ p ∈ S, ‖b p‖^2) * (B * (h * I0))) =
          M * (B * (B * (h * I0))) * ∑ p ∈ S, ‖b p‖^2 by ring, hBB]
        ring

/-- `L²` bound for the synthesis of separated packets (generalized class). One neighbor
class is specified by the integer cell offset. -/
theorem k15t_separated_packet_synthesis_l2 (A σ c : ℝ) (ag : Fin 3) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (q : Top) (b : Tile → ℂ)
      (r offset : ℤ), GenPacketFamily A σ c ag P φ → IsTwoTree P q →
    (∀ p ∈ P, p.I.k % 5 = r % 5 ∧ p.omega.index-(cellAt 0 p.omega.k q.freq).index = offset) →
      l2Sq (modulation (-q.freq) (packetSynthesis P φ b)) ≤ C*∑ p ∈ P, ‖b p‖^2 := by
  obtain ⟨M, hM0, hM⟩ := l05_lattice
  set I0 := ∫ u : ℝ, (1+|u|)^(-40:ℤ)
  have hI0 : 0 ≤ I0 := integral_nonneg (fun u ↦ by positivity)
  refine ⟨A^2 * M * I0 + 1, by positivity, ?_⟩
  intro P φ q b r offset hP hT hcls
  set f : Tile → ℝ → ℂ := fun p x ↦ b p * φ p x
  have hint : ∀ p ∈ P, ∀ p' ∈ P, Integrable (fun x ↦ conj (f p x) * f p' x) :=
    fun p _ p' _ ↦ l05_pair_int φ b p p'
  have hl2 : l2Sq (modulation (-q.freq) (packetSynthesis P φ b)) =
      ∫ x, ‖∑ p ∈ P, f p x‖^2 := by
    unfold l2Sq modulation packetSynthesis
    congr 1; ext x
    rw [norm_mul, norm_character, one_mul]
  set κ : Tile → ℤ := fun p ↦ p.I.k
  have hzero : ∀ p ∈ P, ∀ p' ∈ P, κ p ≠ κ p' → (∫ x, conj (f p x) * f p' x).re = 0 := by
    intro p hp p' hp' hne
    have e : (fun x ↦ conj (f p x) * f p' x) =
        fun x ↦ (conj (b p) * b p') * (conj (φ p x) * φ p' x) := by
      ext x; simp only [f, map_mul]; ring
    rw [e, integral_const_mul,
      k15t_l05_orth_pair hP hT hp hp' (by rw [(hcls p hp).1, (hcls p' hp').1]) hne]
    simp
  have hsub : ∀ k, P.filter (fun p ↦ κ p = k) ⊆ P := fun k ↦ Finset.filter_subset _ _
  rw [hl2, l05_expand P f hint, l05_regroup P κ _ hzero]
  have hscale : ∀ k ∈ P.image κ,
      ∑ i ∈ P.filter (fun p ↦ κ p = k), ∑ j ∈ P.filter (fun p ↦ κ p = k),
        (∫ x, conj (f i x) * f j x).re ≤
      A^2 * M * I0 * ∑ p ∈ P.filter (fun p ↦ κ p = k), ‖b p‖^2 := by
    intro k _
    rw [← l05_expand _ f (fun i hi j hj ↦ hint i (hsub k hi) j (hsub k hj))]
    refine k15t_l05_same_scale hP hM0 hM _ (hsub k) k (fun p hp ↦ (Finset.mem_filter.1 hp).2) ?_ b
    intro p hp p' hp' hn
    have h1 := Finset.mem_filter.1 hp
    have h2 := Finset.mem_filter.1 hp'
    exact k15t_l05_inj hP (fun p hp ↦ (hcls p hp).2) h1.1 h2.1 (by simp only [κ] at h1 h2; rw [h1.2, h2.2]) hn
  calc _ ≤ ∑ k ∈ P.image κ, A^2 * M * I0 * ∑ p ∈ P.filter (fun p ↦ κ p = k), ‖b p‖^2 :=
        Finset.sum_le_sum hscale
    _ = A^2 * M * I0 * ∑ p ∈ P, ‖b p‖^2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to
          (fun i hi ↦ Finset.mem_image_of_mem κ hi)]
    _ ≤ (A^2 * M * I0 + 1) * ∑ p ∈ P, ‖b p‖^2 := by
        gcongr; linarith

lemma k15t_l06_pf_sub {A σ c : ℝ} {ag : Fin 3} {P S : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) (hS : S ⊆ P) : GenPacketFamily A σ c ag S φ := by
  obtain ⟨⟨h0, h1, h2, h3, h4, ⟨r, s, h5⟩, h7⟩, hA, h6⟩ := hP
  exact ⟨⟨h0, h1, h2, h3, fun p hp ↦ h4 p (hS hp), ⟨r, s, fun p hp ↦ h5 p (hS hp)⟩,
    fun p hp ↦ h7 p (hS hp)⟩, hA, fun p hp ↦ h6 p (hS hp)⟩

lemma k15t_l06_off_range {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTwoTree P q) {p : Tile} (hp : p ∈ P) :
    -1 ≤ l06_off q p ∧ l06_off q p ≤ 1 := by
  have hV := hP.1.2.2.2.2.1 p hp
  have hg : p.omega.grid = 0 := hV.2.2.1
  have hq := hT.2 p hp
  have hL := pow2_pos p.omega.k
  unfold l06_off
  rw [l06_cellAt0_index]
  simp only [Cell.dilate, Cell.center, Cell.left, Cell.length, hg, mem_Ico] at hq
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero] at hq
  set L := pow2 p.omega.k
  set n := p.omega.index
  have e1 : ((n - 1 : ℤ) : ℝ) ≤ q.freq / L := by
    rw [le_div_iff₀ hL]; push_cast; nlinarith
  have e2 : q.freq / L < ((n + 2 : ℤ) : ℝ) := by
    rw [div_lt_iff₀ hL]; push_cast; nlinarith
  have f1 := Int.le_floor.2 e1
  have f2 := Int.floor_lt.2 e2
  constructor <;> omega

lemma k15t_l06_Fk_supp {A σ c : ℝ} {ag : Fin 3} {S : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag S φ) (hT : IsTwoTree S q) (b : Tile → ℂ) (k : ℤ) :
    tsupport (fourier1 (⇑(∑ p ∈ S.filter (fun p ↦ p.I.k = k), b p • l06_mod (-q.freq) (φ p)))) ⊆
      (fun ζ ↦ σ * ζ) ⁻¹' Icc (-2050*pow2 (-k)) (-510*pow2 (-k)) := by
  refine closure_minimal (fun ζ hζ ↦ ?_)
    (isClosed_Icc.preimage (continuous_const.mul continuous_id))
  rw [Function.mem_support, l06_fourier_sum] at hζ
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hζ
  rw [Finset.mem_filter] at hp
  rw [l06_fourier_mod] at hne
  have h1 : 𝓕 (φ p : ℝ → ℂ) (ζ + q.freq) ≠ 0 := by
    rw [← l05_fourier1_eq]; intro h; apply hne; rw [h, mul_zero]
  have hs0 := k15t_l05_supp hP hT hp.1 _ h1
  have hσ2 : σ * σ = 1 := by rcases hP.1.1 with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hP.1.1 with h | h <;> rw [h] <;> norm_num
  have hs : |σ * ζ + c / p.I.length| < 2 / p.I.length := by
    have e : σ * ζ + c / p.I.length = σ * (ζ + q.freq - q.freq + σ * c / p.I.length) := by
      rw [mul_add, ← mul_div_assoc, ← mul_assoc, hσ2]; ring
    rw [e, abs_mul, hσa, one_mul]; exact hs0
  show σ * ζ ∈ Icc (-2050*pow2 (-k)) (-510*pow2 (-k))
  have hlen : p.I.length = pow2 k := by rw [Cell.length, hp.2]
  rw [hlen] at hs
  have hc1 : 512 ≤ c := hP.1.2.1
  have hc2 : c < 2048 := hP.1.2.2.1
  have hpk : pow2 (-k) = (pow2 k)⁻¹ := by unfold pow2; rw [zpow_neg]
  have hh := pow2_pos k
  have hi := inv_pos.2 hh
  rw [hpk]
  rw [abs_lt, div_eq_mul_inv, div_eq_mul_inv] at hs
  constructor
  · nlinarith [hs.1]
  · nlinarith [hs.2]

lemma k15t_l06_mem_omega_iff {A σ c : ℝ} {ag : Fin 3} {S : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag S φ) {o : ℤ} {p : Tile} (hp : p ∈ S) (hoff : l06_off q p = o) (η : ℝ) :
    η ∈ p.omega.set ↔ l06_D η q.freq p.I.k = o := by
  have hV := hP.1.2.2.2.2.1 p hp
  have hk : p.omega.k = -p.I.k := hV.2.1
  have hg : p.omega.grid = 0 := hV.2.2.1
  unfold l06_off at hoff
  rw [l06_cellAt0_index, hk] at hoff
  unfold l06_D
  have hL := pow2_pos (-p.I.k)
  simp only [Cell.set, Cell.left, Cell.length, hg, hk, Fin.val_zero, Nat.cast_zero, mul_zero,
    zero_div, add_zero, mem_Ico]
  rw [show ⌊η / pow2 (-p.I.k)⌋ - ⌊q.freq / pow2 (-p.I.k)⌋ = o ↔
      ⌊η / pow2 (-p.I.k)⌋ = p.omega.index by omega]
  rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

lemma k15t_l06_core {A σ c : ℝ} {ag : Fin 3} {S : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top} (b : Tile → ℂ)
    (hP : GenPacketFamily A σ c ag S φ) (hT : IsTwoTree S q) (r o : ℤ) (ho1 : -1 ≤ o) (ho2 : o ≤ 1)
    (hcls : ∀ p ∈ S, p.I.k % 5 = r % 5 ∧ l06_off q p = o)
    {θ : ℝ → ℂ} (hθ : smoothCompact θ (Ioo (-8192) 8192))
    (hθ1 : ∀ u ∈ Icc (-4096:ℝ) 4096, θ u = 1)
    (hθc : Continuous (inverse1 θ)) {B : ℝ} (hB : 0 < B)
    (hθB : ∀ u, ‖inverse1 θ u‖ ≤ B*(1+|u|)^(-2:ℤ)) {C4 : ℝ}
    (hL04 : ∀ (J : Cell) (h A : ℝ) (K : ℝ → ℂ) (F : SchwartzMap ℝ ℂ), J.length ≤ h → 0 ≤ A →
      AEStronglyMeasurable K volume → (∀ z, ‖K z‖ ≤ A*h⁻¹*(1+|z|/h)^(-2:ℤ)) →
      ∀ x ∈ J.set, ∀ y ∈ J.set,
        ENNReal.ofReal ‖convolution K F x‖ ≤ ENNReal.ofReal (C4*A)*maximal1 F y)
    (J : Cell) (N : ℝ → ℝ) (x : ℝ) (hx : x ∈ J.set) (y : ℝ) (hy : y ∈ J.set) :
    ENNReal.ofReal ‖∑ p ∈ S, if 16*J.length ≤ p.I.length ∧ N x ∈ p.omega.set
        then b p * φ p x else 0‖ ≤
      2 * (ENNReal.ofReal (C4*B) * maximal1 (⇑(∑ p ∈ S, b p • φ p)) y) := by
  set ξ := q.freq
  set Fv : SchwartzMap ℝ ℂ := ∑ p ∈ S, b p • φ p with hFv
  set η := N x
  set sel : ℤ → Prop := fun k ↦ 16*J.length ≤ pow2 k ∧ l06_D η ξ k = o with hseldef
  have hsel : ∀ p ∈ S, (16*J.length ≤ p.I.length ∧ N x ∈ p.omega.set) ↔ sel p.I.k := by
    intro p hp
    rw [k15t_l06_mem_omega_iff hP hp (hcls p hp).2]
    rfl
  set K := S.image (fun p ↦ p.I.k) with hKdef
  set Fk : ℤ → SchwartzMap ℝ ℂ :=
    fun k ↦ ∑ p ∈ S.filter (fun p ↦ p.I.k = k), b p • l06_mod (-ξ) (φ p) with hFkdef
  have hFk : ∀ k z, Fk k z = character (-ξ*z) * ∑ p ∈ S.filter (fun p ↦ p.I.k = k), b p * φ p z := by
    intro k z
    simp only [Fk, l06_sum_apply, smul_apply, l06_mod_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ ↦ by ring)
  have hsum : (∑ p ∈ S, if 16*J.length ≤ p.I.length ∧ N x ∈ p.omega.set
      then b p * φ p x else 0) = character (ξ*x) * ∑ k ∈ K.filter sel, Fk k x := by
    rw [Finset.sum_congr rfl (fun p hp ↦ if_congr (hsel p hp) rfl rfl)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p.I.k) (t := K)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    split_ifs with hk
    · rw [hFk, ← mul_assoc, ← character_add, show ξ*x + -ξ*x = 0 by ring, l06_char_zero, one_mul]
      refine Finset.sum_congr rfl (fun p hp ↦ ?_)
      rw [(Finset.mem_filter.1 hp).2, ite_eq_left hk]
    · rw [mul_zero]
      exact Finset.sum_eq_zero (fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, ite_eq_right hk])
  rw [hsum, norm_mul, norm_character, one_mul]
  by_cases hne : (K.filter sel).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  set a := (K.filter sel).min' hne with hadef
  set bb := (K.filter sel).max' hne with hbdef
  have ham := Finset.min'_mem _ hne
  have hbm := Finset.max'_mem _ hne
  rw [← hadef] at ham
  rw [← hbdef] at hbm
  have hab : a ≤ bb := Finset.min'_le _ _ hbm
  have ha := Finset.mem_filter.1 ham
  have hb := Finset.mem_filter.1 hbm
  have hint : K.filter sel = K.filter (fun k ↦ a ≤ k ∧ k ≤ bb) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hs⟩
      exact ⟨hk, Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hk, hs⟩),
        Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hk, hs⟩)⟩
    · rintro ⟨hk, hak, hkb⟩
      refine ⟨hk, ?_, ?_⟩
      · exact ha.2.1.trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hak)
      · exact l06_interval (l06_D η ξ) (fun k ↦ (l06_D_step η ξ k).1) (fun k ↦ (l06_D_step η ξ k).2)
          o ho1 ho2 a bb k hak hkb ha.2.2 hb.2.2
  rw [hint]
  have hKmod : ∀ k ∈ K, k % 5 = a % 5 := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨p', hp', hpa⟩ := Finset.mem_image.1 ha.1
    rw [(hcls p hp).1, ← hpa, (hcls p' hp').1]
  have L3 := k15t_window σ hP.1.1 a a bb K Fk θ hθ hθ1 hKmod rfl (hKmod bb hb.1) hab
    (fun k _ ↦ k15t_l06_Fk_supp hP hT b k) x
  rw [L3]
  have hG : (fun z ↦ ∑ k ∈ K, Fk k z) = ⇑(l06_mod (-ξ) Fv) := by
    ext z
    rw [l06_mod_apply]
    simp only [hFk]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    simp only [Fv, l06_sum_apply, smul_apply, smul_eq_mul]
  rw [hG]
  have hLJ := pow2_pos J.k
  have hpa := pow2_pos a
  have hpb := pow2_pos (bb+5)
  have hJa : J.length ≤ pow2 a := by
    have : J.length = pow2 J.k := rfl
    linarith [ha.2.1]
  have hJb : J.length ≤ pow2 (bb+5) :=
    hJa.trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
  obtain ⟨c1, k1⟩ := l06_kernel hθc hθB (pow2 a) hpa
  obtain ⟨c2, k2⟩ := l06_kernel hθc hθB (pow2 (bb+5)) hpb
  have hσa : ∀ z : ℝ, |σ * z| = |z| := fun z ↦ by
    rcases hP.1.1 with h | h <;> rw [h] <;> simp
  have c1' : Continuous (fun z ↦ dilation (pow2 a) (inverse1 θ) (σ * z)) :=
    c1.comp (continuous_const.mul continuous_id)
  have c2' : Continuous (fun z ↦ dilation (pow2 (bb+5)) (inverse1 θ) (σ * z)) :=
    c2.comp (continuous_const.mul continuous_id)
  have k1' : ∀ z, ‖dilation (pow2 a) (inverse1 θ) (σ * z)‖ ≤
      B * (pow2 a)⁻¹ * (1 + |z| / pow2 a) ^ (-2:ℤ) := fun z ↦ by
    have := k1 (σ * z); rwa [hσa] at this
  have k2' : ∀ z, ‖dilation (pow2 (bb+5)) (inverse1 θ) (σ * z)‖ ≤
      B * (pow2 (bb+5))⁻¹ * (1 + |z| / pow2 (bb+5)) ^ (-2:ℤ) := fun z ↦ by
    have := k2 (σ * z); rwa [hσa] at this
  rw [l06_conv_sub _ _ c1' c2' _ _ (fun z ↦ l06_kernel_bdd hB _ hpa (σ * z) (k1 (σ * z)))
    (fun z ↦ l06_kernel_bdd hB _ hpb (σ * z) (k2 (σ * z)))]
  have e1 := hL04 J (pow2 a) B _ (l06_mod (-ξ) Fv) hJa hB.le c1'.aestronglyMeasurable k1' x hx y hy
  have e2 := hL04 J (pow2 (bb+5)) B _ (l06_mod (-ξ) Fv) hJb hB.le c2'.aestronglyMeasurable k2'
    x hx y hy
  rw [l06_max_mod] at e1 e2
  calc ENNReal.ofReal ‖_ - _‖ ≤ ENNReal.ofReal (‖convolution (fun z ↦ dilation (pow2 a) (inverse1 θ) (σ * z))
          (l06_mod (-ξ) Fv) x‖ + ‖convolution (fun z ↦ dilation (pow2 (bb+5)) (inverse1 θ) (σ * z))
          (l06_mod (-ξ) Fv) x‖) := ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    _ = ENNReal.ofReal ‖convolution (fun z ↦ dilation (pow2 a) (inverse1 θ) (σ * z)) (l06_mod (-ξ) Fv) x‖ +
        ENNReal.ofReal ‖convolution (fun z ↦ dilation (pow2 (bb+5)) (inverse1 θ) (σ * z)) (l06_mod (-ξ) Fv) x‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by rw [two_mul]; exact add_le_add e1 e2

lemma k15t_l06_cls_prop {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTwoTree P q) (v : Fin 15) :
    ∀ p ∈ l06_cls P q v, p.I.k % 5 = (((v:ℕ):ℤ) % 5) % 5 ∧ l06_off q p = ((v:ℕ):ℤ)/5 - 1 := by
  intro p hp
  obtain ⟨hpP, hv⟩ := Finset.mem_filter.1 hp
  have hr := k15t_l06_off_range hP hT hpP
  have hv' := congrArg Fin.val hv
  simp only [l06_v0] at hv'
  have hvl := v.isLt
  omega

/-- Reconstruction of a large two-tree (generalized class). The fifteen functions are chosen
before the interval and selector. -/
theorem k15t_large_two_tree_reconstruction (A σ c : ℝ) (ag : Fin 3) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (q : Top) (b : Tile → ℂ) (e : ℝ),
    GenPacketFamily A σ c ag P φ → IsTwoTree P q → 0 ≤ e →
    (∑ p ∈ P, ‖b p‖^2) ≤ e^2*q.I.length →
    ∃ F : Fin 15 → SchwartzMap ℝ ℂ,
      (∑ v, Real.sqrt (l2Sq (F v))) ≤ C*e*Real.sqrt q.I.length ∧
      ∀ (J : Cell) (N : ℝ → ℝ), Measurable N → ∀ x ∈ J.set,
        ENNReal.ofReal ‖selectedSynthesis (P.filter (fun p ↦ 16*J.length ≤ p.I.length)) φ
          (fun p _ ↦ b p) N x‖ ≤
          ENNReal.ofReal C * ∑ v, ⨅ y ∈ J.set, maximal1 (F v) y := by
  obtain ⟨C4, hC4, hL04⟩ := coarse_kernel_local_maximal
  obtain ⟨C5, hC5, hL05⟩ := k15t_separated_packet_synthesis_l2 A σ c ag
  obtain ⟨θ, hθ, hθ1, hθc, B, hB, hθB⟩ := l06_theta
  refine ⟨2*(C4*B) + 15*Real.sqrt C5 + 1, by positivity, ?_⟩
  intro P φ q b e hP hT he hE
  refine ⟨fun v ↦ ∑ p ∈ l06_cls P q v, b p • φ p, ?_, ?_⟩
  · have hv : ∀ v : Fin 15, Real.sqrt (l2Sq (⇑(∑ p ∈ l06_cls P q v, b p • φ p))) ≤
        Real.sqrt C5 * e * Real.sqrt q.I.length := by
      intro v
      have hsub : l06_cls P q v ⊆ P := Finset.filter_subset _ _
      have hcl := k15t_l06_cls_prop hP hT v
      have h5 := hL05 (l06_cls P q v) φ q b (((v:ℕ):ℤ) % 5) (((v:ℕ):ℤ)/5 - 1)
        (k15t_l06_pf_sub hP hsub) (l06_tt_sub hT hsub) (fun p hp ↦ hcl p hp)
      have heq : l2Sq (⇑(∑ p ∈ l06_cls P q v, b p • φ p)) =
          l2Sq (modulation (-q.freq) (packetSynthesis (l06_cls P q v) φ b)) := by
        unfold l2Sq modulation packetSynthesis
        congr 1; ext x
        rw [norm_mul, norm_character, one_mul, l06_sum_apply]
        simp only [smul_apply, smul_eq_mul]
      have hs : ∑ p ∈ l06_cls P q v, ‖b p‖^2 ≤ ∑ p ∈ P, ‖b p‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      rw [heq]
      calc Real.sqrt _ ≤ Real.sqrt (C5 * (e^2 * q.I.length)) := by
            apply Real.sqrt_le_sqrt
            calc _ ≤ C5 * ∑ p ∈ l06_cls P q v, ‖b p‖^2 := h5
              _ ≤ _ := by gcongr; exact hs.trans hE
        _ = _ := by
            rw [Real.sqrt_mul hC5.le, Real.sqrt_mul (sq_nonneg e), Real.sqrt_sq he]; ring
    calc _ ≤ ∑ _v : Fin 15, Real.sqrt C5 * e * Real.sqrt q.I.length := Finset.sum_le_sum (fun v _ ↦ hv v)
      _ = 15 * Real.sqrt C5 * e * Real.sqrt q.I.length := by simp; ring
      _ ≤ _ := by
          have : 0 ≤ e * Real.sqrt q.I.length := by positivity
          nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2*(C4*B)+1) he)
            (Real.sqrt_nonneg q.I.length)]
  · intro J N _ x hx
    set T : Fin 15 → ℂ := fun v ↦ ∑ p ∈ l06_cls P q v,
      if 16*J.length ≤ p.I.length ∧ N x ∈ p.omega.set then b p * φ p x else 0
    have hdec : selectedSynthesis (P.filter (fun p ↦ 16*J.length ≤ p.I.length)) φ
        (fun p _ ↦ b p) N x = ∑ v, T v := by
      unfold selectedSynthesis
      rw [Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (g := l06_v0 q) (t := Finset.univ)
        (fun p _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun v _ ↦ Finset.sum_congr rfl (fun p _ ↦ ?_))
      by_cases h1 : 16*J.length ≤ p.I.length
      · by_cases h2 : N x ∈ p.omega.set <;> simp [h1, h2]
      · simp [h1]
    have hT' : ∀ v, ENNReal.ofReal ‖T v‖ ≤ ENNReal.ofReal (2*(C4*B)) *
        ⨅ y ∈ J.set, maximal1 (⇑(∑ p ∈ l06_cls P q v, b p • φ p)) y := by
      intro v
      have hsub : l06_cls P q v ⊆ P := Finset.filter_subset _ _
      have hcl := k15t_l06_cls_prop hP hT v
      have ho : -1 ≤ ((v:ℕ):ℤ)/5 - 1 ∧ ((v:ℕ):ℤ)/5 - 1 ≤ 1 := by
        have := v.isLt; omega
      have hne : ENNReal.ofReal (2*(C4*B)) ≠ 0 := by
        rw [ENNReal.ofReal_ne_zero_iff]; positivity
      rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
      refine le_iInf (fun y ↦ ?_)
      rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
      refine le_iInf (fun hy ↦ ?_)
      have := k15t_l06_core b (k15t_l06_pf_sub hP hsub) (l06_tt_sub hT hsub) _ _ ho.1 ho.2 hcl hθ hθ1 hθc hB
        hθB hL04 J N x hx y hy
      refine this.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ← mul_assoc, ENNReal.ofReal_ofNat]
    rw [hdec]
    calc ENNReal.ofReal ‖∑ v, T v‖ ≤ ENNReal.ofReal (∑ v, ‖T v‖) :=
          ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ v, ENNReal.ofReal ‖T v‖ := ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ norm_nonneg _)
      _ ≤ ∑ v, ENNReal.ofReal (2*(C4*B)) *
          ⨅ y ∈ J.set, maximal1 (⇑(∑ p ∈ l06_cls P q v, b p • φ p)) y :=
          Finset.sum_le_sum (fun v _ ↦ hT' v)
      _ = ENNReal.ofReal (2*(C4*B)) * ∑ v,
          ⨅ y ∈ J.set, maximal1 (⇑(∑ p ∈ l06_cls P q v, b p • φ p)) y := by rw [Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          have : 0 ≤ Real.sqrt C5 := Real.sqrt_nonneg _
          linarith

/-- Conjunct four of `k15t_whitney_small_tiles_and_large_selector_mass`. -/
lemma k15t_l07_part4 {σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {q : Top} {N : ℝ → ℝ} {G : Set ℝ} {μ : ℝ}
    (hU : GenUniverse σ c ag P) (hT : IsTree P q)
    (hm : MassBound P N G μ) {J : Cell} (hJ : J ∈ whitneyCells P q.I.grid) :
    ∃ Q : Tile, (∃ p ∈ P, p.le Q) ∧ Q.I.length = 4*J.length ∧
      (∀ p ∈ P, 16*J.length ≤ p.I.length → p.omega.set ⊆ Q.coarse.set) ∧
      volume (G ∩ J.set ∩ {x | N x ∈ Q.coarse.set}) ≤ ENNReal.ofReal (2^26*μ*J.length) := by
  obtain ⟨_, _, _, _, hV, ⟨r0, s0, hrs⟩, _⟩ := hU
  obtain ⟨p0, hp0, _, hk0, hdist⟩ := l07_near hJ
  set d : ℕ := (J.k + 2 - p0.I.k).toNat
  obtain ⟨m, hmI⟩ := Cell.exists_ancestor p0.I.k p0.I.index p0.I.grid d
  set QI : Cell := ⟨p0.I.k + d, m, p0.I.grid⟩
  have hQk : QI.k = J.k + 2 := by show p0.I.k + d = J.k + 2; omega
  set Qc : Cell := cellAt p0.coarse.grid (14 - QI.k) q.freq
  set Q : Tile := ⟨QI, p0.omega, Qc, p0.band⟩
  have V0 := hV p0 hp0
  have hQc_sub : Qc.set ⊆ p0.coarse.set := by
    refine l07_subset_nested rfl ?_ q.freq (l07_mem_cellAt _ _ _) (hT p0 hp0).2
    show 14 - QI.k ≤ p0.coarse.k
    rw [V0.2.2.2.2.1]; show 14 - (p0.I.k + d) ≤ 14 - p0.I.k; omega
  have hle : p0.le Q := ⟨rfl, hmI, hQc_sub⟩
  have hL := l07_len_pos J
  have hQlen : QI.length = 4 * J.length := by
    show pow2 QI.k = 4 * pow2 J.k
    rw [hQk, show J.k + 2 = J.k + ((2:ℕ):ℤ) by norm_num, l07_pow2_add]; norm_num
  refine ⟨Q, ⟨p0, hp0, hle⟩, hQlen, ?_, ?_⟩
  · intro p hp hp16
    have Vp := hV p hp
    have hkp : J.k + 4 ≤ p.I.k := by
      by_contra hc
      push Not at hc
      have : p.I.length ≤ 8 * J.length := by
        show pow2 p.I.k ≤ 8 * pow2 J.k
        have h3 : pow2 p.I.k ≤ pow2 (J.k + ((3:ℕ):ℤ)) := by
          unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
        rw [l07_pow2_add] at h3; norm_num at h3; linarith
      linarith
    have hcs : p.coarse.set ⊆ Qc.set := by
      refine l07_subset_nested ?_ ?_ q.freq (hT p hp).2 (l07_mem_cellAt _ _ _)
      · show p.coarse.grid = p0.coarse.grid; rw [(hrs p hp).2.1, (hrs p0 hp0).2.1]
      · show p.coarse.k ≤ 14 - QI.k; rw [Vp.2.2.2.2.1, hQk]; omega
    exact (l07_omega_dilate7 _).trans (Vp.2.2.2.2.2.1.trans hcs)
  · have hJQ : J.set ⊆ QI.dilate ((2:ℝ)^4) := by
      intro x hx
      have h1 := hdist x hx
      have h2 := l07_near_center QI p0.I.center (hmI (l07_center_mem p0.I))
      rw [hQlen] at h2
      simp only [Cell.dilate, mem_Ico, hQlen]
      have := abs_le.1 h1; have := abs_le.1 h2
      norm_num
      constructor <;> linarith
    have hmass := l07_mass (hm p0 hp0) hle rfl rfl rfl 4
    calc volume (G ∩ J.set ∩ {x | N x ∈ Q.coarse.set})
        ≤ volume ({x | N x ∈ Q.coarse.set} ∩ G ∩ Q.I.dilate ((2:ℝ)^4)) := by
          apply measure_mono
          intro x ⟨⟨hG, hJx⟩, hN⟩
          exact ⟨⟨hN, hG⟩, hJQ hJx⟩
      _ ≤ ENNReal.ofReal (μ * 2^(6*4) * Q.I.length) := hmass
      _ = ENNReal.ofReal (2^26*μ*J.length) := by
          congr 1; show μ * 2^(6*4) * QI.length = _; rw [hQlen]; ring

lemma k15t_l07_phi_bound {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) {p : Tile} (hp : p ∈ P) (x : ℝ) :
    ‖φ p x‖ ≤ A * p.I.length^(-(1/2:ℝ)) * (1+|x-p.I.center|/p.I.length)^(-40:ℤ) := by
  have := (hP.2.2 p hp).1 0 (by norm_num) x
  simp only [iteratedDeriv_zero, modulation, norm_mul, norm_character, one_mul, Nat.cast_zero,
    sub_zero] at this
  exact this

/-- The contribution of one scale `k` to a Whitney cell `J`. -/
lemma k15t_l07_scale_term {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    {a : Tile → ℝ → ℂ} {N : ℝ → ℝ} {G : Set ℝ} {g : ℝ → ℂ} {e μ M : ℝ}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTree P q) (hgrid : ∀ p ∈ P, p.I.grid = q.I.grid)
    (hN : Measurable N) (hG : MeasurableSet G) (hgd : dominated g G) (he : 0 ≤ e)
    (hμ : 0 ≤ μ) (hm : MassBound P N G μ)
    (ha : ∀ p ∈ P, ∀ x, N x ∈ p.omega.set → ‖a p x‖ ≤ e*Real.sqrt p.I.length)
    (hM0 : 0 < M) (hM : ∀ (t : ℝ) (T : Finset ℤ), ∑ n ∈ T, (1+|t-n|)^(-2:ℤ) ≤ M)
    {J : Cell} (hJ : J ∈ whitneyCells P q.I.grid) (S : Finset Tile) (hS : S ⊆ P) (k : ℤ)
    (hk : ∀ p ∈ S, p.I.k = k) (ps : Tile) (hps : ps ∈ S)
    (hmin : ∀ p ∈ S, l07_rho J ps.I.center ≤ l07_rho J p.I.center) :
    ∫⁻ x in J.set, ∑ p ∈ S, (if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0)
      ≤ ENNReal.ofReal (8^6 * e * A * M * μ *
          (pow2 k * (1 + l07_rho J ps.I.center / pow2 k)^(-32:ℤ))) := by
  obtain ⟨_, _, _, _, hV, ⟨r0, s0, hrs⟩, _⟩ := hP.1
  have hA : 0 < A := hP.2.1
  set h := pow2 k with hhdef
  have hh : 0 < h := pow2_pos k
  set D := l07_rho J ps.I.center
  have hD : 0 ≤ D := l07_rho_nonneg _ _
  set L := J.length
  have hL : 0 < L := l07_len_pos J
  set Ω := ps.coarse.set
  set B := e*A*M*(1+D/h)^(-38:ℤ)
  have hB : 0 ≤ B := by positivity
  have hlen : ∀ p ∈ S, p.I.length = h := fun p hp ↦ by simp only [Cell.length, hk p hp, h]
  have hcoarse : ∀ p ∈ S, p.coarse = ps.coarse := by
    intro p hp
    refine l07_cell_eq_of_mem _ _ ?_ ?_ q.freq (hT p (hS hp)).2 (hT ps (hS hps)).2
    · rw [(hV p (hS hp)).2.2.2.2.1, (hV ps (hS hps)).2.2.2.2.1, hk p hp, hk ps hps]
    · rw [(hrs p (hS hp)).2.1, (hrs ps (hS hps)).2.1]
  have hωΩ : ∀ p ∈ S, p.omega.set ⊆ Ω := by
    intro p hp
    have := (l07_omega_dilate7 p.omega).trans (hV p (hS hp)).2.2.2.2.2.1
    rwa [hcoarse p hp] at this
  -- pointwise bound
  have hpt : ∀ x ∈ J.set, ∑ p ∈ S, (if N x ∈ p.omega.set then
      ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0) ≤
      (G ∩ N ⁻¹' Ω).indicator (fun _ ↦ ENNReal.ofReal B) x := by
    intro x hxJ
    by_cases hxin : x ∈ G ∩ N ⁻¹' Ω
    · rw [Set.indicator_of_mem hxin]
      set t := x/h - (-1:ℝ)^k * (q.I.grid:ℕ)/3 - 1/2
      have hct : ∀ p ∈ S, |x - p.I.center|/h = |t - p.I.index| := by
        intro p hp
        have hg := hgrid p (hS hp)
        rw [show |x-p.I.center|/h = |(x-p.I.center)/h| by rw [abs_div, abs_of_pos hh]]
        congr 1
        simp only [Cell.center, Cell.left, hlen p hp, hk p hp, hg, t]
        field_simp
        ring
      set F : Tile → ℝ := fun p ↦ if N x ∈ p.omega.set then
        e * A * (1+|t - p.I.index|)^(-40:ℤ) else 0
      have hF0 : ∀ p, 0 ≤ F p := fun p ↦ by simp only [F]; split_ifs <;> positivity
      have hterm : ∀ p ∈ S, (if N x ∈ p.omega.set then
          ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0) ≤ ENNReal.ofReal (F p) := by
        intro p hp
        simp only [F]
        split_ifs with hNx
        · apply ENNReal.ofReal_le_ofReal
          have h1 := ha p (hS hp) x hNx
          have h2 := k15t_l07_phi_bound hP (hS hp) x
          have h3 : ‖g x‖ ≤ 1 := by have := hgd x; split_ifs at this <;> linarith
          rw [hlen p hp, hct p hp] at h2
          rw [hlen p hp] at h1
          rw [norm_mul, norm_mul]
          have hs := l07_sqrt_rpow h hh
          calc ‖a p x‖ * ‖φ p x‖ * ‖g x‖ ≤ (e * Real.sqrt h) *
                (A * h^(-(1/2:ℝ)) * (1+|t - p.I.index|)^(-40:ℤ)) * 1 := by
                gcongr
            _ = e * A * (1+|t - p.I.index|)^(-40:ℤ) * (Real.sqrt h * h^(-(1/2:ℝ))) := by ring
            _ = _ := by rw [hs, mul_one]
        · simp
      have hinj : Set.InjOn (fun p : Tile ↦ p.I.index) (S.filter (fun p ↦ N x ∈ p.omega.set)) := by
        intro p hp p' hp' he'
        rw [Finset.coe_filter] at hp hp'
        obtain ⟨hpS, hNp⟩ := hp
        obtain ⟨hpS', hNp'⟩ := hp'
        have Vp := hV p (hS hpS)
        have Vp' := hV p' (hS hpS')
        refine l07_tile_ext _ _ ?_ ?_ ?_ ?_
        · exact l07_cell_ext _ _ (by rw [hk p hpS, hk p' hpS']) he'
            (by rw [hgrid p (hS hpS), hgrid p' (hS hpS')])
        · refine l07_cell_eq_of_mem _ _ ?_ ?_ (N x) hNp hNp'
          · rw [Vp.2.1, Vp'.2.1, hk p hpS, hk p' hpS']
          · rw [Vp.2.2.1, Vp'.2.2.1]
        · rw [hcoarse p hpS, hcoarse p' hpS']
        · rw [(hrs p (hS hpS)).2.2, (hrs p' (hS hpS')).2.2]
      calc ∑ p ∈ S, (if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0)
          ≤ ∑ p ∈ S, ENNReal.ofReal (F p) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (∑ p ∈ S, F p) :=
            (ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hF0 p)).symm
        _ ≤ ENNReal.ofReal B := by
            apply ENNReal.ofReal_le_ofReal
            simp only [F]
            rw [← Finset.sum_filter]
            calc ∑ p ∈ S.filter (fun p ↦ N x ∈ p.omega.set), e * A * (1+|t - p.I.index|)^(-40:ℤ)
                ≤ ∑ p ∈ S.filter (fun p ↦ N x ∈ p.omega.set),
                    e * A * ((1+D/h)^(-38:ℤ) * (1+|t - p.I.index|)^(-2:ℤ)) := by
                  refine Finset.sum_le_sum (fun p hp ↦ ?_)
                  have hpS := (Finset.mem_filter.1 hp).1
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply l07_split_decay _ _ (by positivity)
                  rw [← hct p hpS]
                  apply div_le_div_of_nonneg_right _ hh.le
                  exact (hmin p hpS).trans (l07_rho_le J _ x hxJ)
              _ = e * A * (1+D/h)^(-38:ℤ) * ∑ n ∈ (S.filter (fun p ↦ N x ∈ p.omega.set)).image
                    (fun p ↦ p.I.index), (1+|t - n|)^(-2:ℤ) := by
                  rw [Finset.sum_image hinj, Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun p _ ↦ by ring)
              _ ≤ e * A * (1+D/h)^(-38:ℤ) * M := by gcongr; exact hM t _
              _ = B := by simp only [B]; ring
    · have hzero : ∀ p ∈ S, (if N x ∈ p.omega.set then
          ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0) = 0 := by
        intro p hp
        split_ifs with hNx
        · have hxG : x ∉ G := fun hxG ↦ hxin ⟨hxG, hωΩ p hp hNx⟩
          have : g x = 0 := by
            have := hgd x; simp only [hxG, ite_false] at this; exact norm_le_zero_iff.1 this
          simp [this]
        · rfl
      rw [Finset.sum_eq_zero hzero]; exact bot_le
  -- choose the dilation exponent
  obtain ⟨s, hs1, hs2⟩ := l07_choose_s (2*(D+L)/h) (by positivity)
  have hJsub : J.set ⊆ ps.I.dilate ((2:ℝ)^s) := by
    intro x hx
    have h1 := l07_le_rho J ps.I.center x hx
    have hlen' := hlen ps hps
    simp only [Cell.dilate, mem_Ico, hlen']
    rw [div_lt_iff₀ hh] at hs1
    have := abs_le.1 h1
    constructor <;> nlinarith
  have hvol : volume ((G ∩ N ⁻¹' Ω) ∩ J.set) ≤ ENNReal.ofReal (μ * 2^(6*s) * h) := by
    have hle : ps.le ps := ⟨rfl, subset_rfl, subset_rfl⟩
    have := l07_mass (hm ps (hS hps)) hle rfl rfl (hV ps (hS hps)).2.2.2.2.1 s
    rw [hlen ps hps] at this
    refine le_trans (measure_mono ?_) this
    intro x ⟨⟨hG', hN'⟩, hJ'⟩
    exact ⟨⟨hN', hG'⟩, hJsub hJ'⟩
  have hmeas : MeasurableSet (G ∩ N ⁻¹' Ω) := hG.inter (hN measurableSet_Ico)
  -- arithmetic
  have hfac : 1 + 4*(D+L)/h ≤ 8*(1+D/h) := by
    rcases le_or_gt h L with hhL | hhL
    · have hkJ : k ≤ J.k := by
        by_contra hc; push Not at hc
        have : L < h := by
          show pow2 J.k < pow2 k; unfold pow2; exact zpow_lt_zpow_right₀ (by norm_num) hc
        linarith
      have hDL : L ≤ D := l07_sep_small (hJ.2.1 ps (hS hps))
        (by rw [hgrid ps (hS hps), hJ.1]) (by rw [hk ps hps]; exact hkJ)
      have : 4*(D+L)/h ≤ 8*D/h := div_le_div_of_nonneg_right (by linarith) hh.le
      have e2 : 8*(1+D/h) = 8 + 8*D/h := by ring
      linarith
    · have e1 : 4*(D+L)/h = 4*D/h + 4*(L/h) := by ring
      have : L/h < 1 := by rw [div_lt_one hh]; exact hhL
      have e2 : 8*(1+D/h) = 8 + 8*(D/h) := by ring
      have e3 : 4*D/h = 4*(D/h) := by ring
      have := div_nonneg hD hh.le
      linarith
  have h2s : ((2:ℝ)^s)^6 ≤ (8*(1+D/h))^6 := by
    apply pow_le_pow_left₀ (by positivity)
    calc (2:ℝ)^s ≤ 1 + 2*(2*(D+L)/h) := hs2
      _ = 1 + 4*(D+L)/h := by ring
      _ ≤ _ := hfac
  have hzp : (1+D/h)^(-38:ℤ) * (1+D/h)^6 = (1+D/h)^(-32:ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by positivity)]; norm_num
  calc ∫⁻ x in J.set, ∑ p ∈ S, (if N x ∈ p.omega.set then
        ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0)
      ≤ ∫⁻ x in J.set, (G ∩ N ⁻¹' Ω).indicator (fun _ ↦ ENNReal.ofReal B) x :=
        setLIntegral_mono (measurable_const.indicator hmeas) hpt
    _ = ENNReal.ofReal B * volume ((G ∩ N ⁻¹' Ω) ∩ J.set) := by
        rw [lintegral_indicator_const hmeas, Measure.restrict_apply hmeas]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (μ * 2^(6*s) * h) := by gcongr
    _ = ENNReal.ofReal (B * (μ * ((2:ℝ)^s)^6 * h)) := by
        rw [← ENNReal.ofReal_mul hB, ← pow_mul, mul_comm s 6]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        simp only [B]
        calc e * A * M * (1 + D/h)^(-38:ℤ) * (μ * ((2:ℝ)^s)^6 * h)
            ≤ e * A * M * (1 + D/h)^(-38:ℤ) * (μ * (8*(1+D/h))^6 * h) := by gcongr
          _ = 8^6 * e * A * M * μ * (h * ((1+D/h)^(-38:ℤ) * (1+D/h)^6)) := by ring
          _ = _ := by rw [hzp]

/-- The bound for one Whitney cell. -/
lemma k15t_l07_cell_bound {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    {a : Tile → ℝ → ℂ} {N : ℝ → ℝ} {G : Set ℝ} {g : ℝ → ℂ} {e μ M : ℝ}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTree P q) (hgrid : ∀ p ∈ P, p.I.grid = q.I.grid)
    (hN : Measurable N) (hG : MeasurableSet G) (hamea : ∀ p ∈ P, Measurable (a p))
    (hgm : Measurable g) (hgd : dominated g G) (he : 0 ≤ e)
    (hμ : 0 ≤ μ) (hm : MassBound P N G μ)
    (ha : ∀ p ∈ P, ∀ x, N x ∈ p.omega.set → ‖a p x‖ ≤ e*Real.sqrt p.I.length)
    (hM0 : 0 < M) (hM : ∀ (t : ℝ) (T : Finset ℤ), ∑ n ∈ T, (1+|t-n|)^(-2:ℤ) ≤ M)
    {J : Cell} (hJ : J ∈ whitneyCells P q.I.grid) :
    ∫⁻ x in J.set, ∑ p ∈ P.filter (fun p ↦ p.I.length ≤ 8*J.length),
        (if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0) ≤
      ENNReal.ofReal (8^6 * e * A * M * μ * 1000) *
        ∫⁻ x in J.set, ENNReal.ofReal ((1 + |x - q.I.center|/q.I.length)^(-2:ℤ)) := by
  have hA : 0 < A := hP.2.1
  set P8 := P.filter (fun p ↦ p.I.length ≤ 8*J.length)
  set K8 := P8.image (fun p ↦ p.I.k)
  set Pk : ℤ → Finset Tile := fun k ↦ P8.filter (fun p ↦ p.I.k = k)
  set f : Tile → ℝ → ℝ≥0∞ := fun p x ↦
    if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x * φ p x * g x‖ else 0
  have hP8 : P8 ⊆ P := Finset.filter_subset _ _
  have hPk : ∀ k, Pk k ⊆ P := fun k ↦ (Finset.filter_subset _ _).trans hP8
  have hex : ∀ k ∈ K8, ∃ p ∈ Pk k, ∀ p' ∈ Pk k,
      l07_rho J p.I.center ≤ l07_rho J p'.I.center := by
    intro k hk
    apply Finset.exists_min_image
    obtain ⟨p, hp, hpk⟩ := Finset.mem_image.1 hk
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpk⟩⟩
  have : Inhabited Tile := ⟨⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,0⟩⟩
  choose! ps hps hmin using hex
  set D : ℤ → ℝ := fun k ↦ l07_rho J (ps k).I.center
  set K0 := 8^6 * e * A * M * μ
  have hK0 : 0 ≤ K0 := by positivity
  have hL := l07_len_pos J
  have hLq := l07_len_pos q.I
  -- step 1: split by scales
  have hsplit : ∀ x, ∑ p ∈ P8, f p x = ∑ k ∈ K8, ∑ p ∈ Pk k, f p x := by
    intro x
    exact (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp) _).symm
  have hstep1 : ∫⁻ x in J.set, ∑ p ∈ P8, f p x = ∑ k ∈ K8, ∫⁻ x in J.set, ∑ p ∈ Pk k, f p x := by
    simp only [hsplit]
    refine lintegral_finsetSum' _ (fun k _ ↦ ?_)
    refine (Finset.measurable_sum _ (fun p hp ↦ ?_)).aemeasurable
    exact l07_f_meas hN hgm p (hamea p (hPk k hp))
  have hstep2 : ∀ k ∈ K8, ∫⁻ x in J.set, ∑ p ∈ Pk k, f p x ≤
      ENNReal.ofReal (K0 * (pow2 k * (1 + D k / pow2 k)^(-32:ℤ))) := by
    intro k hk
    exact k15t_l07_scale_term hP hT hgrid hN hG hgd he hμ hm ha hM0 hM hJ (Pk k) (hPk k) k
      (fun p hp ↦ (Finset.mem_filter.1 hp).2) (ps k) (hps k hk) (hmin k hk)
  -- facts for the scale sum
  obtain ⟨p0, hp0, hρ0, _, _⟩ := l07_near hJ
  have hcq : ∀ p ∈ P, |p.I.center - q.I.center| ≤ q.I.length / 2 :=
    fun p hp ↦ l07_near_center q.I _ ((hT p hp).1 (l07_center_mem p.I))
  have hρ4 : l07_rho J q.I.center ≤ pow2 q.I.k/2 + 4*pow2 J.k := by
    have h1 := l07_rho_lip J p0.I.center q.I.center
    have h2 := hcq p0 hp0
    have e1 : pow2 q.I.k = q.I.length := rfl
    have e2 : pow2 J.k = J.length := rfl
    rw [e1, e2]; linarith
  have hscale := l07_scale_sum K8 J.k q.I.k (l07_rho J q.I.center) D (l07_rho_nonneg _ _) hρ4
    (by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      have hl := (Finset.mem_filter.1 hp).2
      by_contra hc; push Not at hc
      have : pow2 (J.k + ((3:ℕ):ℤ)) < pow2 p.I.k := by
        unfold pow2; exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
      rw [l07_pow2_add] at this
      have e : p.I.length = pow2 p.I.k := rfl
      have e2 : J.length = pow2 J.k := rfl
      norm_num at this; linarith)
    (by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      exact l07_k_le_of_len_le (l07_len_le (hT p (hP8 hp)).1))
    (fun k _ ↦ l07_rho_nonneg _ _)
    (by
      intro k hk hkJ
      have hpk := hps k hk
      have hpkP := hPk k hpk
      have hkk := (Finset.mem_filter.1 hpk).2
      exact l07_sep_small (hJ.2.1 _ hpkP) (by rw [hgrid _ hpkP, hJ.1]) (by rw [hkk]; exact hkJ))
    (by
      intro k hk
      have hpkP := hPk k (hps k hk)
      have h1 := l07_rho_lip J (ps k).I.center q.I.center
      have h2 := hcq _ hpkP
      have e1 : pow2 q.I.k = q.I.length := rfl
      simp only [D]; rw [e1]; linarith)
  set Y := ((1 + (l07_rho J q.I.center + pow2 J.k)/pow2 q.I.k)^2)⁻¹
  have hY : 0 ≤ Y := by positivity
  -- step 3: lower bound of the weight on J
  have hw : ENNReal.ofReal (Y * J.length) ≤
      ∫⁻ x in J.set, ENNReal.ofReal ((1 + |x - q.I.center|/q.I.length)^(-2:ℤ)) := by
    calc ENNReal.ofReal (Y * J.length) = ∫⁻ x in J.set, ENNReal.ofReal Y := by
          rw [setLIntegral_const, ENNReal.ofReal_mul hY]
          congr 1
          simp only [Cell.set, Real.volume_Ico]; ring_nf
      _ ≤ _ := by
          apply setLIntegral_mono
          · have hcont : Continuous (fun x : ℝ ↦ (1 + |x - q.I.center|/q.I.length)^(-2:ℤ)) :=
              (by fun_prop : Continuous fun x : ℝ ↦ 1 + |x - q.I.center|/q.I.length).zpow₀ _
                (fun x ↦ Or.inl (by positivity))
            exact hcont.measurable.ennreal_ofReal
          · intro x hx
            apply ENNReal.ofReal_le_ofReal
            have h1 := l07_le_rho J q.I.center x hx
            have e1 : pow2 q.I.k = q.I.length := rfl
            have e2 : pow2 J.k = J.length := rfl
            simp only [Y, e1, e2]
            rw [zpow_neg, zpow_ofNat]
            apply inv_anti₀ (by positivity)
            apply pow_le_pow_left₀ (by positivity)
            have : |x - q.I.center|/q.I.length ≤ (l07_rho J q.I.center + J.length)/q.I.length :=
              div_le_div_of_nonneg_right h1 hLq.le
            linarith
  calc ∫⁻ x in J.set, ∑ p ∈ P8, f p x = ∑ k ∈ K8, ∫⁻ x in J.set, ∑ p ∈ Pk k, f p x := hstep1
    _ ≤ ∑ k ∈ K8, ENNReal.ofReal (K0 * (pow2 k * (1 + D k / pow2 k)^(-32:ℤ))) :=
        Finset.sum_le_sum hstep2
    _ = ENNReal.ofReal (K0 * ∑ k ∈ K8, pow2 k * (1 + D k / pow2 k)^(-32:ℤ)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro k hk
        have := pow2_pos k
        have := l07_rho_nonneg J (ps k).I.center
        have : 0 < 1 + D k / pow2 k := by simp only [D]; positivity
        positivity
    _ ≤ ENNReal.ofReal (K0 * (1000 * pow2 J.k * Y)) := by
        apply ENNReal.ofReal_le_ofReal; exact mul_le_mul_of_nonneg_left hscale hK0
    _ = ENNReal.ofReal (K0 * 1000) * ENNReal.ofReal (Y * J.length) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        have e2 : pow2 J.k = J.length := rfl
        rw [e2]; ring
    _ ≤ _ := by gcongr

/-- Whitney small tiles and large selector mass (generalized class). Includes the outside
Whitney intervals and a common large-tile selector set. -/
theorem k15t_whitney_small_tiles_and_large_selector_mass (A σ c : ℝ) (ag : Fin 3) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (q : Top)
      (a : Tile → ℝ → ℂ) (N : ℝ → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (e μ : ℝ),
    GenPacketFamily A σ c ag P φ → P.Nonempty → IsTree P q →
    (∀ p ∈ P, p.I.grid = q.I.grid) → Measurable N → MeasurableSet G → volume G < ∞ →
    (∀ p ∈ P, Measurable (a p)) → Measurable g → dominated g G → 0 ≤ e → 0 ≤ μ →
    MassBound P N G μ → (∀ p ∈ P, ∀ x, N x ∈ p.omega.set → ‖a p x‖ ≤ e*Real.sqrt p.I.length) →
    (whitneyCells P q.I.grid).PairwiseDisjoint Cell.set ∧
    (⋃ J ∈ whitneyCells P q.I.grid, J.set) = univ ∧
    (∑' J : whitneyCells P q.I.grid, ∫⁻ x in J.val.set,
      ∑ p ∈ P.filter (fun p ↦ p.I.length ≤ 8*J.val.length),
        if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x*φ p x*g x‖ else 0) ≤
      ENNReal.ofReal (C*e*μ*q.I.length) ∧
    ∀ J ∈ whitneyCells P q.I.grid, ∃ Q : Tile, (∃ p ∈ P, p.le Q) ∧ Q.I.length = 4*J.length ∧
      (∀ p ∈ P, 16*J.length ≤ p.I.length → p.omega.set ⊆ Q.coarse.set) ∧
      volume (G ∩ J.set ∩ {x | N x ∈ Q.coarse.set}) ≤ ENNReal.ofReal (C*μ*J.length) := by
  obtain ⟨M, hM0, hM⟩ := l07_lattice
  set I2 := ∫ u : ℝ, (1+|u|)^(-2:ℤ)
  have hI2 : 0 ≤ I2 := integral_nonneg (fun u ↦ by positivity)
  refine ⟨8^6 * 1000 * |A| * M * I2 + 2^26 + 1, by positivity, ?_⟩
  intro P φ q a N G g e μ hP hPne hT hgrid hN hG _ hamea hgm hgd he hμ hm ha
  have hA : 0 < A := hP.2.1
  have habs : |A| = A := abs_of_pos hA
  set W := whitneyCells P q.I.grid
  refine ⟨l07_disjoint P q.I.grid, l07_cover P q.I.grid hPne, ?_, ?_⟩
  · set w : ℝ → ℝ := fun x ↦ (1 + |x - q.I.center|/q.I.length)^(-2:ℤ)
    have hLq := l07_len_pos q.I
    obtain ⟨hwi, hwv⟩ := l07_decay_int q.I.center q.I.length hLq
    set K := 8^6 * e * A * M * μ * 1000
    have hdisj : Pairwise (Function.onFun Disjoint fun J : W ↦ J.val.set) := by
      intro J J' hne
      exact l07_disjoint P q.I.grid J.2 J'.2 (fun h ↦ hne (Subtype.ext h))
    calc (∑' J : W, ∫⁻ x in J.val.set,
          ∑ p ∈ P.filter (fun p ↦ p.I.length ≤ 8*J.val.length),
            if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x*φ p x*g x‖ else 0)
        ≤ ∑' J : W, ENNReal.ofReal K * ∫⁻ x in J.val.set, ENNReal.ofReal (w x) :=
          ENNReal.tsum_le_tsum (fun J ↦ k15t_l07_cell_bound hP hT hgrid hN hG hamea hgm hgd he hμ hm ha
            hM0 hM J.2)
      _ = ENNReal.ofReal K * ∫⁻ x in ⋃ J : W, J.val.set, ENNReal.ofReal (w x) := by
          rw [ENNReal.tsum_mul_left]; congr 1
          exact (lintegral_iUnion (fun J : W ↦ (measurableSet_Ico : MeasurableSet J.val.set)) hdisj _).symm
      _ ≤ ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (w x) := by
          exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
      _ = ENNReal.ofReal K * ENNReal.ofReal (q.I.length * I2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hwi
            (Eventually.of_forall fun x ↦ by positivity), hwv]
      _ = ENNReal.ofReal (K * (q.I.length * I2)) := by
          rw [← ENNReal.ofReal_mul (by simp only [K]; positivity)]
      _ ≤ ENNReal.ofReal ((8^6 * 1000 * |A| * M * I2 + 2^26 + 1) * e * μ * q.I.length) := by
          apply ENNReal.ofReal_le_ofReal
          rw [habs]
          have h0 : 0 ≤ e * μ * q.I.length := by positivity
          simp only [K]
          nlinarith
  · intro J hJ
    obtain ⟨Q, h1, h2, h3, h4⟩ := k15t_l07_part4 hP.1 hT hm hJ
    refine ⟨Q, h1, h2, h3, h4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hL := l07_len_pos J
    have : 0 ≤ 8^6 * 1000 * |A| * M * I2 := by positivity
    have h0 : 0 ≤ μ * J.length := by positivity
    nlinarith [mul_nonneg this h0]

lemma k15t_l08_frame (A σ c : ℝ) (ag : Fin 3) : ∃ C > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (q : Top)
    (a : Tile → ℝ → ℂ) (N : ℝ → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (e μ : ℝ) (Φ : Cell → ℝ≥0∞)
    (H : ℝ → ℝ≥0∞),
    GenPacketFamily A σ c ag P φ → P.Nonempty → IsTree P q →
    (∀ p ∈ P, p.I.grid = q.I.grid) → Measurable N → MeasurableSet G → volume G < ∞ →
    (∀ p ∈ P, Measurable (a p)) → Measurable g → dominated g G → 0 ≤ e → 0 ≤ μ →
    MassBound P N G μ → (∀ p ∈ P, ∀ x, N x ∈ p.omega.set → ‖a p x‖ ≤ e*Real.sqrt p.I.length) →
    (∀ J ∈ whitneyCells P q.I.grid, ∀ x ∈ J.set,
      ENNReal.ofReal ‖∑ p ∈ P.filter (fun p ↦ 16*J.length ≤ p.I.length),
        if N x ∈ p.omega.set then a p x * φ p x else 0‖ ≤ Φ J) →
    (∀ J ∈ whitneyCells P q.I.grid, Φ J * ENNReal.ofReal J.length ≤ ∫⁻ z in J.set, H z) →
    ∫⁻ x, ENNReal.ofReal ‖selectedSynthesis P φ a N x * conj (g x)‖ ≤
      ENNReal.ofReal (C*e*μ*q.I.length) + ENNReal.ofReal (C*μ) *
        ∫⁻ z in Ico (q.I.left - q.I.length) (q.I.left - q.I.length + 3*q.I.length), H z := by
  obtain ⟨C, hC, hL07⟩ := k15t_whitney_small_tiles_and_large_selector_mass A σ c ag
  refine ⟨C, hC, ?_⟩
  intro P φ q a N G g e μ Φ H hP hne hT hgrid hN hG hGf ha hg hgd he hμ hm hab hΦ hH
  obtain ⟨hdisj, hcov, hsmall, hsel⟩ :=
    hL07 P φ q a N G g e μ hP hne hT hgrid hN hG hGf ha hg hgd he hμ hm hab
  set W := whitneyCells P q.I.grid with hW
  set R := Ico (q.I.left - q.I.length) (q.I.left - q.I.length + 3*q.I.length) with hR
  set Sm : Cell → ℝ → ℝ≥0∞ := fun J x ↦ ∑ p ∈ P.filter (fun p ↦ p.I.length ≤ 8*J.length),
    if N x ∈ p.omega.set then ENNReal.ofReal ‖a p x*φ p x*g x‖ else 0 with hSm
  set Lg : Cell → ℝ → ℝ≥0∞ := fun J x ↦ ENNReal.ofReal
    (‖∑ p ∈ P.filter (fun p ↦ 16*J.length ≤ p.I.length),
      if N x ∈ p.omega.set then a p x * φ p x else 0‖ * ‖g x‖) with hLg
  have hdisjW : Pairwise (Function.onFun Disjoint fun J : W ↦ J.val.set) := by
    intro J J' hne'
    exact hdisj J.2 J'.2 (fun h ↦ hne' (Subtype.ext h))
  have hU : (⋃ J : W, J.val.set) = univ := by
    rw [← hcov]; ext x; simp
  have hpt : ∀ (J : Cell) x, ENNReal.ofReal ‖selectedSynthesis P φ a N x * conj (g x)‖ ≤
      Sm J x + Lg J x := by
    intro J x
    simp only [Sm, Lg]
    unfold selectedSynthesis
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.I.length ≤ 8*J.length)]
    have hfl : P.filter (fun p ↦ ¬ p.I.length ≤ 8*J.length) =
        P.filter (fun p ↦ 16*J.length ≤ p.I.length) :=
      Finset.filter_congr (fun p _ ↦ l08_small_iff p J)
    rw [hfl, norm_mul, RCLike.norm_conj]
    set S2 := ∑ p ∈ P.filter (fun p ↦ 16*J.length ≤ p.I.length),
      if N x ∈ p.omega.set then a p x * φ p x else 0
    calc ENNReal.ofReal (‖(∑ p ∈ P.filter (fun p ↦ p.I.length ≤ 8*J.length),
          if N x ∈ p.omega.set then a p x * φ p x else 0) + S2‖ * ‖g x‖)
        ≤ ENNReal.ofReal ((∑ p ∈ P.filter (fun p ↦ p.I.length ≤ 8*J.length),
          ‖if N x ∈ p.omega.set then a p x * φ p x else 0‖ + ‖S2‖) * ‖g x‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)) (norm_nonneg _))
      _ = ENNReal.ofReal (∑ p ∈ P.filter (fun p ↦ p.I.length ≤ 8*J.length),
          ‖if N x ∈ p.omega.set then a p x * φ p x else 0‖ * ‖g x‖) +
          ENNReal.ofReal (‖S2‖ * ‖g x‖) := by
          rw [add_mul, Finset.sum_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          gcongr
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs <;> simp
  have hSmeas : ∀ J, Measurable (Sm J) := by
    intro J
    refine Finset.measurable_sum _ fun p hp ↦ ?_
    refine Measurable.ite (hN measurableSet_Ico) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((((ha p (Finset.mem_filter.1 hp).1).mul (φ p).continuous.measurable).mul hg).norm)
  have hLJ : ∀ J : W, ∫⁻ x in J.val.set, Lg J.val x ≤
      ENNReal.ofReal (C*μ) * ∫⁻ x in J.val.set, R.indicator H x := by
    intro J
    by_cases hex : ∃ p ∈ P, 16*J.val.length ≤ p.I.length
    · obtain ⟨p, hp, hl⟩ := hex
      have hJR : J.val.set ⊆ R := l08_near hT J.2 hp hl
      obtain ⟨Q, -, -, hQsel, hQvol⟩ := hsel J.val J.2
      set E := G ∩ J.val.set ∩ {x | N x ∈ Q.coarse.set} with hEdef
      have hE : MeasurableSet E := (hG.inter measurableSet_Ico).inter (hN measurableSet_Ico)
      have hptL : ∀ x ∈ J.val.set, Lg J.val x ≤ Φ J.val * E.indicator 1 x := by
        intro x hx
        by_cases hxE : x ∈ E
        · rw [indicator_of_mem hxE, Pi.one_apply, mul_one]
          have hg1 : ‖g x‖ ≤ 1 := by
            have := hgd x; split_ifs at this <;> linarith [norm_nonneg (g x)]
          calc Lg J.val x ≤ ENNReal.ofReal ‖∑ p ∈ P.filter (fun p ↦ 16*J.val.length ≤ p.I.length),
                if N x ∈ p.omega.set then a p x * φ p x else 0‖ :=
                ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) hg1)
            _ ≤ Φ J.val := hΦ J.val J.2 x hx
        · rw [indicator_of_notMem hxE, mul_zero]
          simp only [Lg]
          rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
          by_cases hxG : x ∈ G
          · have hNx : N x ∉ Q.coarse.set := fun h ↦ hxE ⟨⟨hxG, hx⟩, h⟩
            have hz : (∑ p ∈ P.filter (fun p ↦ 16*J.val.length ≤ p.I.length),
                if N x ∈ p.omega.set then a p x * φ p x else 0) = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              rw [ite_eq_right]
              intro hN'
              exact absurd (hQsel p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2 hN') hNx
            rw [hz, norm_zero, zero_mul]
          · have h0 : ‖g x‖ = 0 := by
              have := hgd x; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxG)] at this; exact le_antisymm this (norm_nonneg _)
            rw [h0, mul_zero]
      calc ∫⁻ x in J.val.set, Lg J.val x ≤ ∫⁻ x in J.val.set, Φ J.val * E.indicator 1 x :=
            setLIntegral_mono' measurableSet_Ico hptL
        _ = Φ J.val * volume (E ∩ J.val.set) := by
            rw [lintegral_const_mul _ (measurable_one.indicator hE), lintegral_indicator_one hE,
              Measure.restrict_apply hE]
        _ ≤ Φ J.val * ENNReal.ofReal (C*μ*J.val.length) := by
            gcongr
            exact (measure_mono inter_subset_left).trans hQvol
        _ = ENNReal.ofReal (C*μ) * (Φ J.val * ENNReal.ofReal J.val.length) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ ENNReal.ofReal (C*μ) * ∫⁻ x in J.val.set, H x := by gcongr; exact hH J.val J.2
        _ = _ := by
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ico (fun x hx ↦ ?_)
            rw [indicator_of_mem (hJR hx)]
    · push Not at hex
      have h0 : ∀ x, Lg J.val x = 0 := by
        intro x
        simp only [Lg]
        rw [Finset.filter_false_of_mem (fun p hp ↦ not_le.2 (hex p hp))]
        simp
      simp [h0]
  calc ∫⁻ x, ENNReal.ofReal ‖selectedSynthesis P φ a N x * conj (g x)‖
      = ∫⁻ x in ⋃ J : W, J.val.set, ENNReal.ofReal ‖selectedSynthesis P φ a N x * conj (g x)‖ := by
        rw [hU, Measure.restrict_univ]
    _ = ∑' J : W, ∫⁻ x in J.val.set, ENNReal.ofReal ‖selectedSynthesis P φ a N x * conj (g x)‖ :=
        lintegral_iUnion (fun J ↦ measurableSet_Ico) hdisjW _
    _ ≤ ∑' J : W, ((∫⁻ x in J.val.set, Sm J.val x) + ∫⁻ x in J.val.set, Lg J.val x) :=
        ENNReal.tsum_le_tsum fun J ↦ (lintegral_mono fun x ↦ hpt J.val x).trans_eq
          (lintegral_add_left (hSmeas J.val) _)
    _ = (∑' J : W, ∫⁻ x in J.val.set, Sm J.val x) + ∑' J : W, ∫⁻ x in J.val.set, Lg J.val x :=
        ENNReal.tsum_add
    _ ≤ ENNReal.ofReal (C*e*μ*q.I.length) +
          ∑' J : W, ENNReal.ofReal (C*μ) * ∫⁻ x in J.val.set, R.indicator H x :=
        add_le_add hsmall (ENNReal.tsum_le_tsum hLJ)
    _ = ENNReal.ofReal (C*e*μ*q.I.length) +
          ENNReal.ofReal (C*μ) * ∫⁻ x in ⋃ J : W, J.val.set, R.indicator H x := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (s := fun J : W ↦ J.val.set) (fun J ↦ measurableSet_Ico) hdisjW]
    _ = _ := by
        rw [hU, Measure.restrict_univ, lintegral_indicator measurableSet_Ico]

lemma k15t_l08_tile_eq {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) {p p' : Tile} (hp : p ∈ P) (hp' : p' ∈ P) (hI : p.I = p'.I)
    (hω : p.omega = p'.omega) : p = p' := by
  obtain ⟨_, _, _, _, hV, ⟨r, s, hrs⟩, _⟩ := hP.1
  have V := hV p hp
  have V' := hV p' hp'
  have R := hrs p hp
  have R' := hrs p' hp'
  have hmem : ∀ t : Tile, ValidTileS σ c t → t.omega.center ∈ t.coarse.set := by
    intro t ht
    apply ht.2.2.2.2.2.1
    have := pow2_pos t.omega.k
    simp only [Cell.dilate, mem_Ico, Cell.length] at *
    constructor <;> linarith
  have hc : p.coarse = p'.coarse := by
    refine l05_cell_eq_of_mem _ _ (by rw [V.2.2.2.2.1, V'.2.2.2.2.1, hI]) (by rw [R.2.1, R'.2.1])
      p.omega.center (hmem p V) ?_
    rw [hω]; exact hmem p' V'
  exact l05_tile_ext _ _ hI hω hc (by rw [R.2.2, R'.2.2])

lemma k15t_l08_scale_window {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTree P q) {p : Tile} (hp : p ∈ P)
    (hone : q.freq ∉ p.omega.dilate 3) {η : ℝ} (hη : η ∈ p.omega.set) :
    1 < pow2 p.I.k * |η - q.freq| ∧ pow2 p.I.k * |η - q.freq| < 2^14 := by
  have hV := hP.1.2.2.2.2.1 p hp
  have hk : p.omega.k = -p.I.k := hV.2.1
  have hck : p.coarse.k = 14 - p.I.k := hV.2.2.2.2.1
  have hcoar : η ∈ p.coarse.set := hV.2.2.2.2.2.1 (l07_omega_dilate7 _ hη)
  have hξc : q.freq ∈ p.coarse.set := (hT p hp).2
  have hh := pow2_pos p.I.k
  have hlω : p.omega.length * pow2 p.I.k = 1 := by
    rw [Cell.length, hk]; unfold pow2; rw [← zpow_add₀ two_ne_zero]; simp
  have hlc : p.coarse.length * pow2 p.I.k = 2^14 := by
    rw [Cell.length, hck]; unfold pow2; rw [← zpow_add₀ two_ne_zero]; norm_num
  simp only [Cell.dilate, Cell.center, mem_Ico, not_and_or, not_le, not_lt] at hone
  simp only [Cell.set, mem_Ico] at hη hcoar hξc
  constructor
  · have : p.omega.length < |η - q.freq| := by
      rcases hone with h | h
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    nlinarith
  · have : |η - q.freq| < p.coarse.length := by
      rw [abs_lt]; constructor <;> linarith
    nlinarith

lemma k15t_l08_one_bound {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTree P q) {M : ℝ}
    (hM : ∀ (t : ℝ) (T : Finset ℤ), ∑ n ∈ T, (1+|t-n|)^(-40:ℤ) ≤ M)
    (S : Finset Tile) (hS : S ⊆ P) (hone : ∀ p ∈ S, q.freq ∉ p.omega.dilate 3)
    (a : Tile → ℝ → ℂ) (N : ℝ → ℝ) (e : ℝ) (he : 0 ≤ e) (x : ℝ)
    (ha : ∀ p ∈ S, N x ∈ p.omega.set → ‖a p x‖ ≤ e*Real.sqrt p.I.length) :
    ‖∑ p ∈ S, if N x ∈ p.omega.set then a p x * φ p x else 0‖ ≤ 14 * (A * M * e) := by
  have hA : 0 < A := hP.2.1
  obtain ⟨_, _, _, _, _, ⟨r, s, hrs⟩, _⟩ := hP.1
  set Ss := S.filter (fun p ↦ N x ∈ p.omega.set) with hSs
  have hsubP : Ss ⊆ P := (Finset.filter_subset _ _).trans hS
  rw [← Finset.sum_filter]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p.I.k) (t := Ss.image (fun p ↦ p.I.k))
    (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
  -- per scale
  have hscale : ∀ k ∈ Ss.image (fun p ↦ p.I.k),
      ∑ p ∈ Ss.filter (fun p ↦ p.I.k = k), ‖a p x * φ p x‖ ≤ A * M * e := by
    intro k hk
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hk
    set Sk := Ss.filter (fun p ↦ p.I.k = p0.I.k)
    set h := pow2 p0.I.k
    have hh : 0 < h := pow2_pos _
    set t := x / h - (-1:ℝ)^p0.I.k * (r:ℕ) / 3 - 1/2
    have hterm : ∀ p ∈ Sk, ‖a p x * φ p x‖ ≤ A * e * (1 + |t - p.I.index|)^(-40:ℤ) := by
      intro p hp
      obtain ⟨hpS, hpk⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpS', hsel⟩ := Finset.mem_filter.1 hpS
      have hlen : p.I.length = h := by rw [Cell.length, hpk]
      have hgr : p.I.grid = r := (hrs p (hsubP hpS)).1
      have hφ := k15t_l07_phi_bound hP (hsubP hpS) x
      have hc : |x - p.I.center| / p.I.length = |t - p.I.index| := by
        rw [hlen]
        simp only [Cell.center, Cell.left, Cell.length, hpk, hgr, t]
        change |x - (h * (↑p.I.index + (-1:ℝ) ^ p0.I.k * ↑(r:ℕ) / 3) + h / 2)| / h = _
        have e3 : x / h - (-1:ℝ) ^ p0.I.k * ↑(r:ℕ) / 3 - 1 / 2 - p.I.index =
            (x - (h * (↑p.I.index + (-1:ℝ) ^ p0.I.k * ↑(r:ℕ) / 3) + h / 2)) / h := by
          field_simp; ring
        rw [e3, abs_div, abs_of_pos hh]
      rw [hc, hlen] at hφ
      rw [norm_mul]
      have hav := ha p hpS' hsel
      rw [hlen] at hav
      calc ‖a p x‖ * ‖φ p x‖ ≤ (e * Real.sqrt h) * (A * h^(-(1/2:ℝ)) * (1+|t - p.I.index|)^(-40:ℤ)) :=
            mul_le_mul hav hφ (norm_nonneg _) (by positivity)
        _ = A * e * (Real.sqrt h * h^(-(1/2:ℝ))) * (1+|t - p.I.index|)^(-40:ℤ) := by ring
        _ = _ := by rw [l07_sqrt_rpow h hh, mul_one]
    have hinj : Set.InjOn (fun p : Tile ↦ p.I.index) Sk := by
      intro p hp p' hp' hidx
      have m := Finset.mem_filter.1 hp
      have m' := Finset.mem_filter.1 hp'
      have s1 := Finset.mem_filter.1 m.1
      have s2 := Finset.mem_filter.1 m'.1
      have hI : p.I = p'.I := l05_cell_ext _ _ (by rw [m.2, m'.2]) hidx
        (by rw [(hrs p (hsubP m.1)).1, (hrs p' (hsubP m'.1)).1])
      have V := hP.1.2.2.2.2.1 p (hsubP m.1)
      have V' := hP.1.2.2.2.2.1 p' (hsubP m'.1)
      have hω : p.omega = p'.omega :=
        l05_cell_eq_of_mem _ _ (by rw [V.2.1, V'.2.1, hI]) (by rw [V.2.2.1, V'.2.2.1]) (N x) s1.2 s2.2
      exact k15t_l08_tile_eq hP (hsubP m.1) (hsubP m'.1) hI hω
    calc ∑ p ∈ Sk, ‖a p x * φ p x‖ ≤ ∑ p ∈ Sk, A * e * (1 + |t - p.I.index|)^(-40:ℤ) :=
          Finset.sum_le_sum hterm
      _ = A * e * ∑ n ∈ Sk.image (fun p ↦ p.I.index), (1 + |t - n|)^(-40:ℤ) := by
          rw [Finset.mul_sum, Finset.sum_image (fun p hp p' hp' h ↦ hinj hp hp' h)]
      _ ≤ A * e * M := by gcongr; exact hM t _
      _ = A * M * e := by ring
  -- number of scales
  have hcard : (Ss.image (fun p ↦ p.I.k)).card ≤ 14 := by
    rcases (Ss.image (fun p ↦ p.I.k)).eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp
    set km := (Ss.image (fun p ↦ p.I.k)).min' hne
    have hkm := Finset.min'_mem _ hne
    obtain ⟨pm, hpm, hpmk⟩ := Finset.mem_image.1 hkm
    have hpm' := Finset.mem_filter.1 hpm
    have wm := k15t_l08_scale_window hP hT (hS hpm'.1) (hone pm hpm'.1) hpm'.2
    have hsub : Ss.image (fun p ↦ p.I.k) ⊆ Finset.Icc km (km + 13) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      have hp' := Finset.mem_filter.1 hp
      have w := k15t_l08_scale_window hP hT (hS hp'.1) (hone p hp'.1) hp'.2
      have hle : km ≤ p.I.k := Finset.min'_le _ _ hk
      rw [Finset.mem_Icc]
      refine ⟨hle, ?_⟩
      by_contra hgt; push Not at hgt
      have e1 : pow2 p.I.k = pow2 km * pow2 (p.I.k - km) := by
        unfold pow2; rw [← zpow_add₀ two_ne_zero]; ring_nf
      have e2 : (2:ℝ)^14 ≤ pow2 (p.I.k - km) := by
        unfold pow2
        calc (2:ℝ)^14 = 2^(14:ℤ) := by norm_num
          _ ≤ 2^(p.I.k - km) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hpmk] at wm
      have hd := abs_nonneg (N x - q.freq)
      have := pow2_pos km
      nlinarith [wm.1, w.2]
    calc _ ≤ (Finset.Icc km (km + 13)).card := Finset.card_le_card hsub
      _ = 14 := by rw [Int.card_Icc]; omega
  have hM0 : 0 ≤ M := by have := hM 0 ∅; simpa using this
  have hAMe : 0 ≤ A * M * e := by positivity
  calc _ ≤ ∑ k ∈ Ss.image (fun p ↦ p.I.k), A * M * e := Finset.sum_le_sum hscale
    _ = (Ss.image (fun p ↦ p.I.k)).card * (A * M * e) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 14 * (A * M * e) := by gcongr; exact_mod_cast hcard

/-- Coefficient tree bound for arbitrary subsets of a tree (generalized class). -/
theorem k15t_coefficient_tree_bound_arbitrary_subsets (A σ c : ℝ) (ag : Fin 3) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (q : Top)
      (b : Tile → ℂ) (a : Tile → ℝ → ℂ) (N : ℝ → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (e μ : ℝ),
    GenPacketFamily A σ c ag P φ → IsTree P q → (∀ p ∈ P, p.I.grid = q.I.grid) →
    Measurable N → MeasurableSet G → volume G < ∞ → Measurable g → dominated g G →
    (∀ p ∈ P, Measurable (a p)) → 0 ≤ e → 0 ≤ μ → MassBound P N G μ →
    (∀ p ∈ twoPart P q, ‖b p‖ ≤ e*Real.sqrt p.I.length) →
    (∑ p ∈ twoPart P q, ‖b p‖^2) ≤ e^2*q.I.length →
    (∀ p ∈ onePart P q, ∀ x, N x ∈ p.omega.set → ‖a p x‖ ≤ e*Real.sqrt p.I.length) →
    ‖coeff (selectedSynthesis P φ (fun p x ↦ if q.freq ∈ p.omega.dilate 3 then b p else a p x) N) g‖ ≤
      C*e*μ*q.I.length := by
  obtain ⟨C6, hC6, hL06⟩ := k15t_large_two_tree_reconstruction A σ c ag
  obtain ⟨Cf, hCf, hfr⟩ := k15t_l08_frame A σ c ag
  obtain ⟨M, hM0, hM⟩ := l05_lattice
  set C1 := 14*(abs A*M) with hC1
  set K := Real.sqrt 3 * Real.sqrt 864 with hK
  have hK0 : 0 ≤ K := by positivity
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨Cf + Cf*(C6*K*C6 + 3*C1), by positivity, ?_⟩
  intro P φ q b a N G g e μ hP hT hgrid hN hG hGf hg hgd ha he hμ hm hb hE ha1
  have hA : 0 < A := hP.2.1
  have hL := pow2_pos q.I.k
  have hLl : q.I.length = pow2 q.I.k := rfl
  rcases P.eq_empty_or_nonempty with h0 | hne
  · subst h0
    unfold coeff selectedSynthesis
    simp only [Finset.sum_empty, zero_mul, integral_zero, norm_zero]
    rw [hLl]; positivity
  set a' : Tile → ℝ → ℂ := fun p x ↦ if q.freq ∈ p.omega.dilate 3 then b p else a p x with ha'
  have hsub2 : twoPart P q ⊆ P := Finset.filter_subset _ _
  have hT2 : IsTwoTree (twoPart P q) q :=
    ⟨fun p hp ↦ hT p (hsub2 hp), fun p hp ↦ (Finset.mem_filter.1 hp).2⟩
  obtain ⟨F, hF2, hFpt⟩ := hL06 (twoPart P q) φ q b e (k15t_l06_pf_sub hP hsub2) hT2 he hE
  have ha'b : ∀ p ∈ P, ∀ x, N x ∈ p.omega.set → ‖a' p x‖ ≤ e*Real.sqrt p.I.length := by
    intro p hp x hx
    simp only [a']
    split_ifs with h
    · exact hb p (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact ha1 p (Finset.mem_filter.2 ⟨hp, h⟩) x hx
  have ha'm : ∀ p ∈ P, Measurable (a' p) := by
    intro p hp
    simp only [a']
    split_ifs
    · exact measurable_const
    · exact ha p hp
  set Φ : Cell → ℝ≥0∞ := fun J ↦ ENNReal.ofReal C6 * (∑ v, ⨅ y ∈ J.set, maximal1 (F v) y) +
    ENNReal.ofReal (C1*e) with hΦ
  set H : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal C6 * (∑ v, maximal1 (F v) z) +
    ENNReal.ofReal (C1*e) with hH
  have hlarge : ∀ J ∈ whitneyCells P q.I.grid, ∀ x ∈ J.set,
      ENNReal.ofReal ‖∑ p ∈ P.filter (fun p ↦ 16*J.length ≤ p.I.length),
        if N x ∈ p.omega.set then a' p x * φ p x else 0‖ ≤ Φ J := by
    intro J _ x hx
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ q.freq ∈ p.omega.dilate 3)]
    set S1 := (P.filter (fun p ↦ 16*J.length ≤ p.I.length)).filter
      (fun p ↦ q.freq ∈ p.omega.dilate 3)
    set S2 := (P.filter (fun p ↦ 16*J.length ≤ p.I.length)).filter
      (fun p ↦ ¬ q.freq ∈ p.omega.dilate 3)
    have h1 : (∑ p ∈ S1, if N x ∈ p.omega.set then a' p x * φ p x else 0) =
        selectedSynthesis ((twoPart P q).filter (fun p ↦ 16*J.length ≤ p.I.length)) φ
          (fun p _ ↦ b p) N x := by
      unfold selectedSynthesis twoPart
      rw [Finset.filter_comm]
      refine Finset.sum_congr rfl (fun p hp ↦ ?_)
      have := (Finset.mem_filter.1 hp).2
      simp only [a', ite_eq_left this]
    have h2 : (∑ p ∈ S2, if N x ∈ p.omega.set then a' p x * φ p x else 0) =
        ∑ p ∈ S2, if N x ∈ p.omega.set then a p x * φ p x else 0 := by
      refine Finset.sum_congr rfl (fun p hp ↦ ?_)
      have := (Finset.mem_filter.1 hp).2
      simp only [a', ite_eq_right this]
    have hS2P : S2 ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hob := k15t_l08_one_bound hP hT hM S2 hS2P (fun p hp ↦ (Finset.mem_filter.1 hp).2) a N e he x
      (fun p hp hx' ↦ ha1 p (Finset.mem_filter.2 ⟨hS2P hp, (Finset.mem_filter.1 hp).2⟩) x hx')
    rw [h1, h2]
    calc ENNReal.ofReal ‖_ + _‖ ≤ ENNReal.ofReal (‖selectedSynthesis ((twoPart P q).filter
            (fun p ↦ 16*J.length ≤ p.I.length)) φ (fun p _ ↦ b p) N x‖ +
            ‖∑ p ∈ S2, if N x ∈ p.omega.set then a p x * φ p x else 0‖) :=
          ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ = ENNReal.ofReal ‖selectedSynthesis ((twoPart P q).filter
            (fun p ↦ 16*J.length ≤ p.I.length)) φ (fun p _ ↦ b p) N x‖ +
          ENNReal.ofReal ‖∑ p ∈ S2, if N x ∈ p.omega.set then a p x * φ p x else 0‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by
          show _ ≤ ENNReal.ofReal C6 * (∑ v, ⨅ y ∈ J.set, maximal1 (F v) y) + ENNReal.ofReal (C1*e)
          refine add_le_add (hFpt J N hN x hx) (ENNReal.ofReal_le_ofReal (hob.trans (le_of_eq ?_)))
          rw [hC1, abs_of_pos hA]; ring
  have hHJ : ∀ J ∈ whitneyCells P q.I.grid, Φ J * ENNReal.ofReal J.length ≤
      ∫⁻ z in J.set, H z := by
    intro J _
    calc Φ J * ENNReal.ofReal J.length = ∫⁻ z in J.set, Φ J := by
          rw [setLIntegral_const, Cell.set, Real.volume_Ico]; congr 2; ring
      _ ≤ _ := setLIntegral_mono' measurableSet_Ico (fun z hz ↦
          add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ iInf₂_le z hz) bot_le) le_rfl)
  have hfrm := hfr P φ q a' N G g e μ Φ H hP hne hT hgrid hN hG hGf ha'm hg hgd he hμ hm ha'b
    hlarge hHJ
  set u := q.I.left - q.I.length
  set L := q.I.length
  have hL0 : 0 < L := pow2_pos _
  have hR : ∫⁻ z in Ico u (u + 3*L), H z ≤
      ENNReal.ofReal (C6 * (K*C6*e*L) + C1*e*(3*L)) := by
    have hmeas : ∀ v ∈ (Finset.univ : Finset (Fin 15)), Measurable (maximal1 (F v)) :=
      fun v _ ↦ l08_maximal1_meas _
    have hv : ∀ v, ∫⁻ z in Ico u (u + 3*L), maximal1 (F v) z ≤
        ENNReal.ofReal (K * Real.sqrt L * Real.sqrt (l2Sq (F v))) := by
      intro v
      refine (l08_max_int (F v) u (3*L) (by positivity)).trans (le_of_eq ?_)
      congr 1
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), hK]; ring
    calc ∫⁻ z in Ico u (u + 3*L), H z
        = ENNReal.ofReal C6 * ∑ v, (∫⁻ z in Ico u (u + 3*L), maximal1 (F v) z) +
            ENNReal.ofReal (C1*e) * ENNReal.ofReal (3*L) := by
          simp only [H]
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ hmeas, setLIntegral_const, Real.volume_Ico]
          congr 3; ring
      _ ≤ ENNReal.ofReal C6 * ∑ v, ENNReal.ofReal (K * Real.sqrt L * Real.sqrt (l2Sq (F v))) +
            ENNReal.ofReal (C1*e) * ENNReal.ofReal (3*L) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hv v) bot_le) le_rfl
      _ = ENNReal.ofReal (C6 * (K * Real.sqrt L * ∑ v, Real.sqrt (l2Sq (F v))) + C1*e*(3*L)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ by positivity),
            ← ENNReal.ofReal_mul hC6.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; simp only [Finset.mul_sum]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : K * Real.sqrt L * ∑ v, Real.sqrt (l2Sq (F v)) ≤ K * Real.sqrt L * (C6*e*Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hF2 (by positivity)
          have h2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by positivity)
          have h3 : K * Real.sqrt L * (C6*e*Real.sqrt L) = K*C6*e*L := by
            rw [show K * Real.sqrt L * (C6*e*Real.sqrt L) = K*C6*e*(Real.sqrt L * Real.sqrt L) by ring, h2]
          rw [h3] at h1
          nlinarith
  apply l08_coeff_le _ _ _ (by rw [hLl]; positivity)
  refine hfrm.trans ?_
  calc ENNReal.ofReal (Cf*e*μ*L) + ENNReal.ofReal (Cf*μ) * (∫⁻ z in Ico u (u + 3*L), H z)
      ≤ ENNReal.ofReal (Cf*e*μ*L) + ENNReal.ofReal (Cf*μ) *
          ENNReal.ofReal (C6 * (K*C6*e*L) + C1*e*(3*L)) := by gcongr
    _ = ENNReal.ofReal (Cf*e*μ*L + Cf*μ * (C6 * (K*C6*e*L) + C1*e*(3*L))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = _ := by congr 1; ring

/-- Scale-by-scale packet sum with a scale-dependent coefficient bound. -/
lemma k15t_l09_scale_bound {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) {M : ℝ}
    (hM : ∀ (t : ℝ) (T : Finset ℤ), ∑ n ∈ T, (1+|t-n|)^(-40:ℤ) ≤ M)
    (S : Finset Tile) (hS : S ⊆ P) (a : Tile → ℝ → ℂ) (N : ℝ → ℝ) (x : ℝ) (β : ℤ → ℝ)
    (hβ : ∀ k, 0 ≤ β k)
    (ha : ∀ p ∈ S, N x ∈ p.omega.set → ‖a p x‖ ≤ β p.I.k * Real.sqrt p.I.length) :
    ‖∑ p ∈ S, if N x ∈ p.omega.set then a p x * φ p x else 0‖ ≤
      A * M * ∑ k ∈ (S.filter (fun p ↦ N x ∈ p.omega.set)).image (fun p ↦ p.I.k), β k := by
  have hA : 0 < A := hP.2.1
  obtain ⟨_, _, _, _, _, ⟨r, s, hrs⟩, _⟩ := hP.1
  set Ss := S.filter (fun p ↦ N x ∈ p.omega.set) with hSs
  have hsubP : Ss ⊆ P := (Finset.filter_subset _ _).trans hS
  rw [← Finset.sum_filter]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p.I.k) (t := Ss.image (fun p ↦ p.I.k))
    (fun p hp ↦ Finset.mem_image_of_mem _ hp), Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk ↦ ?_)
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hk
  set Sk := Ss.filter (fun p ↦ p.I.k = p0.I.k)
  set h := pow2 p0.I.k
  have hh : 0 < h := pow2_pos _
  set t := x / h - (-1:ℝ)^p0.I.k * (r:ℕ) / 3 - 1/2
  have hb0 := hβ p0.I.k
  have hterm : ∀ p ∈ Sk, ‖a p x * φ p x‖ ≤ A * β p0.I.k * (1 + |t - p.I.index|)^(-40:ℤ) := by
    intro p hp
    obtain ⟨hpS, hpk⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpS', hsel⟩ := Finset.mem_filter.1 hpS
    have hlen : p.I.length = h := by rw [Cell.length, hpk]
    have hgr : p.I.grid = r := (hrs p (hsubP hpS)).1
    have hφ := k15t_l07_phi_bound hP (hsubP hpS) x
    have hc : |x - p.I.center| / p.I.length = |t - p.I.index| := by
      rw [hlen]
      simp only [Cell.center, Cell.left, Cell.length, hpk, hgr, t]
      change |x - (h * (↑p.I.index + (-1:ℝ) ^ p0.I.k * ↑(r:ℕ) / 3) + h / 2)| / h = _
      have e3 : x / h - (-1:ℝ) ^ p0.I.k * ↑(r:ℕ) / 3 - 1 / 2 - p.I.index =
          (x - (h * (↑p.I.index + (-1:ℝ) ^ p0.I.k * ↑(r:ℕ) / 3) + h / 2)) / h := by
        field_simp; ring
      rw [e3, abs_div, abs_of_pos hh]
    rw [hc, hlen] at hφ
    rw [norm_mul]
    have hav := ha p hpS' hsel
    rw [hlen, hpk] at hav
    calc ‖a p x‖ * ‖φ p x‖ ≤ (β p0.I.k * Real.sqrt h) *
          (A * h^(-(1/2:ℝ)) * (1+|t - p.I.index|)^(-40:ℤ)) :=
          mul_le_mul hav hφ (norm_nonneg _) (by positivity)
      _ = A * β p0.I.k * (Real.sqrt h * h^(-(1/2:ℝ))) * (1+|t - p.I.index|)^(-40:ℤ) := by ring
      _ = _ := by rw [l07_sqrt_rpow h hh, mul_one]
  have hinj : Set.InjOn (fun p : Tile ↦ p.I.index) Sk := by
    intro p hp p' hp' hidx
    have m := Finset.mem_filter.1 hp
    have m' := Finset.mem_filter.1 hp'
    have s1 := Finset.mem_filter.1 m.1
    have s2 := Finset.mem_filter.1 m'.1
    have hI : p.I = p'.I := l05_cell_ext _ _ (by rw [m.2, m'.2]) hidx
      (by rw [(hrs p (hsubP m.1)).1, (hrs p' (hsubP m'.1)).1])
    have V := hP.1.2.2.2.2.1 p (hsubP m.1)
    have V' := hP.1.2.2.2.2.1 p' (hsubP m'.1)
    have hω : p.omega = p'.omega :=
      l05_cell_eq_of_mem _ _ (by rw [V.2.1, V'.2.1, hI]) (by rw [V.2.2.1, V'.2.2.1]) (N x) s1.2 s2.2
    exact k15t_l08_tile_eq hP (hsubP m.1) (hsubP m'.1) hI hω
  calc ∑ p ∈ Sk, ‖a p x * φ p x‖ ≤ ∑ p ∈ Sk, A * β p0.I.k * (1 + |t - p.I.index|)^(-40:ℤ) :=
        Finset.sum_le_sum hterm
    _ = A * β p0.I.k * ∑ n ∈ Sk.image (fun p ↦ p.I.index), (1 + |t - n|)^(-40:ℤ) := by
        rw [Finset.mul_sum, Finset.sum_image (fun p hp p' hp' h ↦ hinj hp hp' h)]
    _ ≤ A * β p0.I.k * M := by gcongr; exact hM t _
    _ = A * M * β p0.I.k := by ring

/-- The frame of `k15t_coefficient_tree_bound_arbitrary_subsets` with constant large-tile
bound. -/
lemma k15t_l09_frame_const (A σ c : ℝ) (ag : Fin 3) : ∃ C > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (q : Top) (a : Tile → ℝ → ℂ) (N : ℝ → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (e μ B : ℝ),
    GenPacketFamily A σ c ag P φ → IsTree P q →
    (∀ p ∈ P, p.I.grid = q.I.grid) → Measurable N → MeasurableSet G → volume G < ∞ →
    (∀ p ∈ P, Measurable (a p)) → Measurable g → dominated g G → 0 ≤ e → 0 ≤ μ → 0 ≤ B →
    MassBound P N G μ → (∀ p ∈ P, ∀ x, N x ∈ p.omega.set → ‖a p x‖ ≤ e*Real.sqrt p.I.length) →
    (∀ (S : Finset Tile), S ⊆ P → ∀ x,
      ‖∑ p ∈ S, if N x ∈ p.omega.set then a p x * φ p x else 0‖ ≤ B) →
    ‖coeff (selectedSynthesis P φ a N) g‖ ≤ C*(e + B)*μ*q.I.length := by
  obtain ⟨Cf, hCf, hfr⟩ := k15t_l08_frame A σ c ag
  refine ⟨4*Cf, by positivity, ?_⟩
  intro P φ q a N G g e μ B hP hT hgrid hN hG hGf ha hg hgd he hμ hB hm hab hS
  have hL : 0 < q.I.length := pow2_pos _
  rcases P.eq_empty_or_nonempty with h0 | hne
  · subst h0
    unfold coeff selectedSynthesis
    simp only [Finset.sum_empty, zero_mul, integral_zero, norm_zero]
    positivity
  have hfrm := hfr P φ q a N G g e μ (fun _ ↦ ENNReal.ofReal B) (fun _ ↦ ENNReal.ofReal B)
    hP hne hT hgrid hN hG hGf ha hg hgd he hμ hm hab
    (fun J _ x _ ↦ ENNReal.ofReal_le_ofReal (hS _ (Finset.filter_subset _ _) x))
    (fun J _ ↦ by rw [setLIntegral_const, Cell.set, Real.volume_Ico]; apply le_of_eq; congr 2; ring)
  apply l08_coeff_le _ _ _ (by positivity)
  refine hfrm.trans ?_
  have e1 : q.I.left - q.I.length + 3 * q.I.length - (q.I.left - q.I.length) = 3*q.I.length := by ring
  rw [setLIntegral_const, Real.volume_Ico, e1, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 0 ≤ Cf*e*μ*q.I.length := by positivity
  have h2 : 0 ≤ Cf*μ*B*q.I.length := by positivity
  nlinarith

lemma k15t_l09_two_window {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ} {q : Top}
    (hP : GenPacketFamily A σ c ag P φ) (hT : IsTwoTree P q) {p : Tile} (hp : p ∈ P) {η : ℝ}
    (hη : η ∈ p.omega.set) : pow2 p.I.k * |η - q.freq| ≤ 2 := by
  have hV := hP.1.2.2.2.2.1 p hp
  have hk : p.omega.k = -p.I.k := hV.2.1
  have hq := hT.2 p hp
  have hh := pow2_pos p.I.k
  have hlω : p.omega.length * pow2 p.I.k = 1 := by
    rw [Cell.length, hk]; unfold pow2; rw [← zpow_add₀ two_ne_zero]; simp
  simp only [Cell.dilate, Cell.center, mem_Ico] at hq
  simp only [Cell.set, mem_Ico] at hη
  have : |η - q.freq| ≤ 2 * p.omega.length := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

lemma k15t_l09_selsyn_int {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) {N : ℝ → ℝ} (hN : Measurable N) {G : Set ℝ} (hG : MeasurableSet G)
    (hGf : volume G < ∞)
    {g : ℝ → ℂ} (hg : Measurable g) (hgd : dominated g G) (a : Tile → ℝ → ℂ)
    (ha : ∀ p ∈ P, Measurable (a p)) (K : ℝ) (hK : ∀ p ∈ P, ∀ x, ‖a p x‖ ≤ K) :
    Integrable (fun x ↦ selectedSynthesis P φ a N x * conj (g x)) := by
  have hind : Integrable (G.indicator (fun _ ↦ (1:ℝ))) :=
    (integrable_indicator_iff hG).2 (integrableOn_const (C := (1:ℝ)) hGf.ne)
  have hcg : Integrable (fun x ↦ conj (g x)) := by
    refine hind.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_conj]
    have := hgd x
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]; rw [ite_eq_left hx] at this; exact this
    · rw [indicator_of_notMem hx]; rw [ite_eq_right hx] at this; exact this
  have hf : Measurable (selectedSynthesis P φ a N) := by
    unfold selectedSynthesis
    refine Finset.measurable_sum _ fun p hp ↦ ?_
    exact Measurable.ite (hN measurableSet_Ico) ((ha p hp).mul (φ p).continuous.measurable)
      measurable_const
  refine hcg.bdd_mul (c := ∑ p ∈ P, K * (A * p.I.length^(-(1/2:ℝ)))) hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  unfold selectedSynthesis
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hA := hP.2.1
  have hφ := k15t_l07_phi_bound hP hp x
  have h1 : (1+|x-p.I.center|/p.I.length)^(-40:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by
    have : 0 ≤ |x-p.I.center|/p.I.length := div_nonneg (abs_nonneg _) (pow2_pos _).le
    linarith) (by norm_num)
  have hpos : 0 ≤ A * p.I.length^(-(1/2:ℝ)) :=
    mul_nonneg hA.le (Real.rpow_nonneg (pow2_pos _).le _)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK p hp x)
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (hK p hp x) (hφ.trans (by nlinarith)) (norm_nonneg _) hK0
  · rw [norm_zero]; exact mul_nonneg hK0 hpos

lemma k15t_l09_coeff_add {A σ c : ℝ} {ag : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c ag P φ) {N : ℝ → ℝ} (hN : Measurable N) {G : Set ℝ} (hG : MeasurableSet G)
    (hGf : volume G < ∞) {g : ℝ → ℂ} (hg : Measurable g) (hgd : dominated g G) (a1 a2 : Tile → ℝ → ℂ)
    (ha1 : ∀ p ∈ P, Measurable (a1 p)) (ha2 : ∀ p ∈ P, Measurable (a2 p)) (K1 K2 : ℝ)
    (hK1 : ∀ p ∈ P, ∀ x, ‖a1 p x‖ ≤ K1) (hK2 : ∀ p ∈ P, ∀ x, ‖a2 p x‖ ≤ K2) :
    coeff (selectedSynthesis P φ (fun p x ↦ a1 p x + a2 p x) N) g =
      coeff (selectedSynthesis P φ a1 N) g + coeff (selectedSynthesis P φ a2 N) g := by
  unfold coeff
  rw [← integral_add (k15t_l09_selsyn_int hP hN hG hGf hg hgd a1 ha1 K1 hK1)
    (k15t_l09_selsyn_int hP hN hG hGf hg hgd a2 ha2 K2 hK2)]
  congr 1; ext x
  unfold selectedSynthesis
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> ring

/-- Tree bound with a vertical Fourier phase (generalized class). The vertical phase costs
`1+|ν|`, uniformly in every other model parameter. -/
theorem k15t_vertical_phase_tree_bound (A σ c : ℝ) (ag : Fin 3) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (q : Top) (b : Tile → ℂ)
      (N : ℝ → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (e μ : ℝ) (ν : ℤ),
    GenPacketFamily A σ c ag P φ → IsTwoTree P q → (∀ p ∈ P, p.I.grid = q.I.grid) →
    Measurable N → MeasurableSet G → volume G < ∞ → Measurable g → dominated g G →
    0 ≤ e → 0 ≤ μ → MassBound P N G μ →
    (∀ p ∈ P, ‖b p‖ ≤ e*Real.sqrt p.I.length) →
    (∑ p ∈ P, ‖b p‖^2) ≤ e^2*q.I.length →
    ‖coeff (selectedSynthesis P φ
      (fun p x ↦ character ((ν:ℝ)*p.I.length*(N x-p.omega.center)/2)*b p) N) g‖ ≤
      C*(1+|ν|:ℝ)*e*μ*q.I.length := by
  obtain ⟨C8, hC8, hL08⟩ := k15t_coefficient_tree_bound_arbitrary_subsets A σ c ag
  obtain ⟨C9, hC9, hfc⟩ := k15t_l09_frame_const A σ c ag
  obtain ⟨M, hM0, hM⟩ := l05_lattice
  refine ⟨C8 + C9*(2 + 16*(abs A*M)), by positivity, ?_⟩
  intro P φ q b N G g e μ ν hP hT hgrid hN hG hGf hg hgd he hμ hm hb hE
  have hA : 0 < A := hP.2.1
  have hL : 0 < q.I.length := pow2_pos _
  set ξ := q.freq
  set b' : Tile → ℂ := fun p ↦ character ((ν:ℝ)*p.I.length*(ξ-p.omega.center)/2) * b p with hb'
  set er : Tile → ℝ → ℂ := fun p x ↦ character ((ν:ℝ)*p.I.length*(ξ-p.omega.center)/2) *
    (character ((ν:ℝ)*p.I.length*(N x-ξ)/2) - 1) * b p with her
  have hsplit : (fun p x ↦ character ((ν:ℝ)*p.I.length*(N x-p.omega.center)/2)*b p) =
      fun p x ↦ b' p + er p x := by
    ext p x
    simp only [b', er]
    rw [show (ν:ℝ)*p.I.length*(N x-p.omega.center)/2 =
      (ν:ℝ)*p.I.length*(ξ-p.omega.center)/2 + (ν:ℝ)*p.I.length*(N x-ξ)/2 by ring, character_add]
    ring
  have hb'n : ∀ p, ‖b' p‖ = ‖b p‖ := fun p ↦ by simp only [b', norm_mul, norm_character, one_mul]
  have her2 : ∀ p ∈ P, ∀ x, ‖er p x‖ ≤ (2*e)*Real.sqrt p.I.length := by
    intro p hp x
    simp only [er, norm_mul, norm_character, one_mul]
    calc _ ≤ 2 * (e*Real.sqrt p.I.length) :=
          mul_le_mul (l09_char_sub_one_le_two _) (hb p hp) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have herm : ∀ p ∈ P, Measurable (er p) := by
    intro p _
    exact (measurable_const.mul
      (((continuous_character.comp (by fun_prop : Continuous fun s : ℝ ↦
        (ν:ℝ)*p.I.length*(s-ξ)/2)).measurable.comp hN).sub measurable_const)).mul measurable_const
  have hKb : ∀ p ∈ P, ∀ x : ℝ, ‖b' p‖ ≤ ∑ p ∈ P, ‖b p‖ := fun p hp _ ↦ by
    rw [hb'n]; exact Finset.single_le_sum (f := fun p ↦ ‖b p‖) (fun _ _ ↦ norm_nonneg _) hp
  have hKe : ∀ p ∈ P, ∀ x, ‖er p x‖ ≤ ∑ p ∈ P, 2*‖b p‖ := by
    intro p hp x
    simp only [er, norm_mul, norm_character, one_mul]
    calc _ ≤ 2 * ‖b p‖ := mul_le_mul_of_nonneg_right (l09_char_sub_one_le_two _) (norm_nonneg _)
      _ ≤ _ := Finset.single_le_sum (f := fun p ↦ 2*‖b p‖) (fun _ _ ↦ by positivity) hp
  rw [hsplit, k15t_l09_coeff_add hP hN hG hGf hg hgd (fun p _ ↦ b' p) er (fun _ _ ↦ measurable_const) herm
    _ _ hKb hKe]
  -- main term via the coefficient tree bound
  have htwo : twoPart P q = P := Finset.filter_true_of_mem (fun p hp ↦ hT.2 p hp)
  have hmain := hL08 P φ q b' (fun _ _ ↦ 0) N G g e μ hP hT.1 hgrid hN hG hGf hg hgd
    (fun _ _ ↦ measurable_const) he hμ hm
    (fun p hp ↦ by rw [hb'n]; rw [htwo] at hp; exact hb p hp)
    (by rw [htwo]; simp only [hb'n]; exact hE)
    (fun p hp ↦ absurd (hT.2 p (Finset.mem_filter.1 hp).1) (Finset.mem_filter.1 hp).2)
  have hmain' : selectedSynthesis P φ (fun p x ↦ if q.freq ∈ p.omega.dilate 3 then b' p else 0) N =
      selectedSynthesis P φ (fun p _ ↦ b' p) N := by
    ext x; unfold selectedSynthesis
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [ite_eq_left (hT.2 p hp)]
  rw [hmain'] at hmain
  -- error term via the frame
  have hlarge : ∀ (S : Finset Tile), S ⊆ P → ∀ x,
      ‖∑ p ∈ S, if N x ∈ p.omega.set then er p x * φ p x else 0‖ ≤ 16*(abs (ν:ℝ))*A*M*e := by
    intro S hS x
    have hb2 := k15t_l09_scale_bound hP hM S hS er N x
      (fun k ↦ Real.pi*(abs (ν:ℝ))*e*(pow2 k * |N x - ξ|)) (fun k ↦ by have := pow2_pos k; positivity)
      (fun p hp _ ↦ by
        simp only [er, norm_mul, norm_character, one_mul]
        have h1 := l09_char_sub_one ((ν:ℝ)*p.I.length*(N x-ξ)/2)
        have hlen : p.I.length = pow2 p.I.k := rfl
        have e1 : 2*Real.pi*|(ν:ℝ)*p.I.length*(N x-ξ)/2| =
            Real.pi*(abs (ν:ℝ))*(pow2 p.I.k * |N x - ξ|) := by
          rw [hlen, abs_div, abs_mul, abs_mul, abs_of_pos (pow2_pos _)]; norm_num; ring
        rw [e1] at h1
        calc _ ≤ (Real.pi*(abs (ν:ℝ))*(pow2 p.I.k * |N x - ξ|)) * (e*Real.sqrt p.I.length) :=
              mul_le_mul h1 (hb p (hS hp)) (norm_nonneg _) (by have := pow2_pos p.I.k; positivity)
          _ = _ := by ring)
    refine hb2.trans ?_
    rw [← Finset.mul_sum]
    have hg2 := l09_geom ((S.filter (fun p ↦ N x ∈ p.omega.set)).image (fun p ↦ p.I.k))
      (N x - ξ) 2 (fun k hk ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
        exact k15t_l09_two_window hP hT (hS (Finset.mem_filter.1 hp).1) (Finset.mem_filter.1 hp).2)
      (by norm_num)
    have hpi := Real.pi_le_four
    have h0 : 0 ≤ A * M := by positivity
    calc A * M * (Real.pi*(abs (ν:ℝ))*e * ∑ k ∈ _, pow2 k * |N x - ξ|) ≤
          A * M * (Real.pi*(abs (ν:ℝ))*e * (2*2)) := by gcongr
      _ = 4 * (A * M * (abs (ν:ℝ)) * e) * Real.pi := by ring
      _ ≤ 4 * (A * M * (abs (ν:ℝ)) * e) * 4 := by gcongr
      _ = _ := by ring
  have herr := hfc P φ q er N G g (2*e) μ (16*(abs (ν:ℝ))*A*M*e) hP hT.1 hgrid hN hG hGf herm hg hgd
    (by positivity) hμ (by positivity) hm (fun p hp x _ ↦ her2 p hp x) hlarge
  refine (norm_add_le _ _).trans ?_
  have hν : (0:ℝ) ≤ (abs (ν:ℝ)) := abs_nonneg _
  have hX : 0 ≤ e*μ*q.I.length := by positivity
  rw [abs_of_pos hA] at *
  have e2 : C9*(2*e + 16*(abs (ν:ℝ))*A*M*e)*μ*q.I.length =
      C9*(2 + 16*(abs (ν:ℝ))*(A*M))*(e*μ*q.I.length) := by ring
  have e3 : (C8 + C9*(2 + 16*(A*M)))*(1+|ν|:ℝ)*e*μ*q.I.length =
      (C8 + C9*(2 + 16*(A*M)))*(1+(abs (ν:ℝ)))*(e*μ*q.I.length) := by push_cast; ring
  rw [e2] at herr
  have e4 : C8*e*μ*q.I.length = C8*(e*μ*q.I.length) := by ring
  rw [e4] at hmain
  rw [e3]
  have hAM : 0 ≤ A*M := by positivity
  nlinarith [mul_nonneg (mul_nonneg hC9.le hAM) (mul_nonneg hν hX), mul_nonneg hC8.le (mul_nonneg hν hX),
    mul_nonneg hC9.le (mul_nonneg hν hX), mul_nonneg (mul_nonneg hC9.le hAM) hX]

/-! ## Generalized slice tree bound: horizontal expansion with decoupling modes
(`k15uDec`, `D = 20`) -/

lemma k15t_F2 (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ) (hΦ : Continuous Φ) (CΦ : ℝ) (hC : ∀ u, ‖Φ u‖ ≤ CΦ)
    (hη : k15uDec Φ η) (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ)
    (p : Tile) (x τ t : ℝ) (h : p.I.length * |t - τ| ≤ 20) :
    HasSum (fun n : ℤ ↦ character ((n:ℝ)*p.I.length*(t-τ)/(2*(20+2))) * modeCoeff η φ f n τ p x)
      (coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length τ) f (point x y)) (φ p) -
        coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length t) f (point x y)) (φ p)) := by
  obtain ⟨Cη, hCη, hηb⟩ := hη.2.1 0 10
  simp only [iteratedDeriv_zero] at hηb
  have hs : 0 < p.I.length := pow2_pos _
  have hηc : ∀ n, Continuous (η n) := fun n ↦ ((hη.1 n).1 0).continuous
  have hw : ∀ n : ℤ, (1 + |(n:ℝ)|) ^ (-((10:ℕ):ℤ)) = (1+|n|:ℝ)^(-10:ℤ) := fun n ↦ by
    push_cast; rfl
  have hS := o03_K_hasSum f (φ p)
    (fun n ξ ↦ character ((n:ℝ)*p.I.length*(t-τ)/(2*(20+2))) * η n (p.I.length * (ξ - τ)))
    (fun ξ ↦ highHilbertSymbol Φ p.I.length τ ξ - highHilbertSymbol Φ p.I.length t ξ)
    (fun n ↦ measurable_const.mul ((hηc n).comp (by fun_prop)).measurable)
    (fun n ↦ Cη * (1+|n|:ℝ)^(-10:ℤ)) ((o03_summable_int (-10) (by norm_num)).mul_left _)
    (fun n ξ ↦ by rw [norm_mul, norm_character, one_mul, ← hw]; exact hηb n _)
    (fun ξ ↦ hη.2.2.2.1 p.I.length t τ ξ hs h) x
  rw [o03_K_sub f (φ p) _ _ (o03_high_meas Φ hΦ _ τ) (o03_high_meas Φ hΦ _ t) (1 + CΦ) (1 + CΦ)
    (o03_high_le Φ CΦ hC _ τ) (o03_high_le Φ CΦ hC _ t) x] at hS
  convert hS using 1
  funext n
  rw [o03_K_smul]
  rfl

lemma k15t_H_expand (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ) (hΦ : Continuous Φ) (CΦ : ℝ)
    (hC : ∀ u, ‖Φ u‖ ≤ CΦ) (hη : k15uDec Φ η) (φ : Tile → SchwartzMap ℝ ℂ)
    (f : SchwartzMap Plane ℂ) (p : Tile) (x τ t : ℝ) (h : p.I.length * |t - τ| ≤ 20) :
    coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length t) f (point x y)) (φ p) =
      (untruncatedCoeff φ f τ p x - remainderCoeff Φ φ f τ p x) +
        ∑' n : ℤ, (1 - character ((n:ℝ)*p.I.length*(t-τ)/(2*(20+2)))) * modeCoeff η φ f n τ p x := by
  have h1 := k15t_F2 Φ η hΦ CΦ hC hη φ f p x τ t h
  have h0 := k15t_F2 Φ η hΦ CΦ hC hη φ f p x τ τ (by simp)
  simp only [sub_self, mul_zero, zero_div, o03_char_zero, one_mul] at h0
  have h2 := h0.sub h1
  rw [← o03_F1 Φ hΦ CΦ hC φ f τ p x]
  have h3 : HasSum (fun n : ℤ ↦ (1 - character ((n:ℝ)*p.I.length*(t-τ)/(2*(20+2)))) *
      modeCoeff η φ f n τ p x)
      (0 - (coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length τ) f (point x y)) (φ p) -
        coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length t) f (point x y)) (φ p))) := by
    convert h2 using 1; funext n; ring
  rw [h3.tsum_eq]; ring

/-- Two-part window (shift bound): `|I| |γ(N) - γ(N_q)| ≤ 20` for `N ∈ ω_p`, `N_q ∈ 3ω_p`. -/
lemma k15t_win2 {σ c : ℝ} {γ : ℝ → ℝ} (hγ : OrientedCurve σ γ) {p : Tile} (hV : ValidTileS σ c p)
    {ξ s : ℝ} (hξ : ξ ∈ p.omega.dilate 3) (hsel : s ∈ p.omega.set) :
    p.I.length * |γ s - γ ξ| ≤ 20 := by
  have hk : p.omega.k = -p.I.k := hV.2.1
  have hh : 0 < p.I.length := pow2_pos _
  have hlω : p.I.length * p.omega.length = 1 := by
    rw [Cell.length, Cell.length, hk]; unfold pow2; rw [← zpow_add₀ two_ne_zero]; simp
  have hωl : 0 < p.omega.length := pow2_pos _
  have hsmall : p.omega.length ≤ 1/8192 := by
    rw [Cell.length, hk]; unfold pow2
    calc (2:ℝ) ^ (-p.I.k) ≤ 2 ^ (-13:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by linarith [hV.1])
      _ = 1/8192 := by norm_num
  have hlm : p.omega.left ∈ p.omega.set := by
    simp only [Cell.set, mem_Ico]; exact ⟨le_rfl, by linarith⟩
  have hl1 := (hV.2.2.2.1 hlm).1
  have hl4 := (hV.2.2.2.1 hlm).2
  simp only [Cell.set, mem_Ico] at hsel
  simp only [Cell.dilate, Cell.center, mem_Ico] at hξ
  have hsI : s ∈ Icc (1/2:ℝ) 5 := ⟨by linarith, by linarith⟩
  have hξI : ξ ∈ Icc (1/2:ℝ) 5 := ⟨by linarith, by linarith⟩
  have hd : |s - ξ| ≤ 2 * p.omega.length := by rw [abs_le]; constructor <;> linarith
  have hlip := k08_lip σ γ hγ ξ s hξI hsI
  calc p.I.length * |γ s - γ ξ| ≤ p.I.length * (10 * (2 * p.omega.length)) := by
        gcongr; linarith
    _ = 20 * (p.I.length * p.omega.length) := by ring
    _ = 20 := by rw [hlω, mul_one]

/-- One-part window: `|I| |γ(N) - γ(c(ω_p))| ≤ 20` for `N ∈ ω_p`. -/
lemma k15t_win1 {σ c : ℝ} {γ : ℝ → ℝ} (hγ : OrientedCurve σ γ) {p : Tile} (hV : ValidTileS σ c p)
    {s : ℝ} (hsel : s ∈ p.omega.set) :
    p.I.length * |γ s - γ p.omega.center| ≤ 20 := by
  refine k15t_win2 hγ hV ?_ hsel
  have hωl : 0 < p.omega.length := pow2_pos _
  simp only [Cell.dilate, mem_Ico]; constructor <;> linarith

/-- The tree energy of `k15uTreeEnergy` in the form used by the core: pointwise two-part bounds,
two-part square sums against a length `L`, and the one-part singleton bounds. Inherited by
subfamilies. -/
def k15tEnergy (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (η : ℤ → ℝ → ℂ)
    (φ : Tile → SchwartzMap ℝ ℂ) (f : Plane → ℂ) (P : Finset Tile) (ξ L x e : ℝ) : Prop :=
  ∃ eu er : ℝ, ∃ en : ℤ → ℝ, 0 ≤ eu ∧ 0 ≤ er ∧ (∀ n, 0 ≤ en n) ∧
    Summable (fun n : ℤ ↦ (1+|n|:ℝ)*en n) ∧ eu+er+(∑' n : ℤ, (1+|n|:ℝ)*en n) ≤ e ∧
    (∀ p ∈ P, ξ ∈ p.omega.dilate 3 →
      ‖untruncatedCoeff φ f (γ ξ) p x‖ ≤ eu * Real.sqrt p.I.length ∧
      ‖remainderCoeff Φ φ f (γ ξ) p x‖ ≤ er * Real.sqrt p.I.length ∧
      ∀ n, ‖modeCoeff η φ f n (γ ξ) p x‖ ≤ en n * Real.sqrt p.I.length) ∧
    (∑ p ∈ P.filter (fun p ↦ ξ ∈ p.omega.dilate 3), ‖untruncatedCoeff φ f (γ ξ) p x‖^2) ≤ eu^2*L ∧
    (∑ p ∈ P.filter (fun p ↦ ξ ∈ p.omega.dilate 3), ‖remainderCoeff Φ φ f (γ ξ) p x‖^2) ≤ er^2*L ∧
    ∀ p ∈ P, ξ ∉ p.omega.dilate 3 →
      Summable (fun n : ℤ ↦ (2+|n|:ℝ)*‖modeCoeff η φ f n (γ p.omega.center) p x‖) ∧
      ‖untruncatedCoeff φ f (γ p.omega.center) p x‖ +
        ‖remainderCoeff Φ φ f (γ p.omega.center) p x‖ +
        (∑' n : ℤ, (2+|n|:ℝ)*‖modeCoeff η φ f n (γ p.omega.center) p x‖) ≤
          e*Real.sqrt p.I.length

lemma k15t_energy_sub {Φ : ℝ → ℂ} {γ : ℝ → ℝ} {η : ℤ → ℝ → ℂ} {φ : Tile → SchwartzMap ℝ ℂ}
    {f : Plane → ℂ} {P S : Finset Tile} {ξ L x e : ℝ} (hS : S ⊆ P)
    (h : k15tEnergy Φ γ η φ f P ξ L x e) : k15tEnergy Φ γ η φ f S ξ L x e := by
  obtain ⟨eu, er, en, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨eu, er, en, h1, h2, h3, h4, h5, fun p hp ↦ h6 p (hS hp), ?_, ?_,
    fun p hp ↦ h9 p (hS hp)⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
      (fun _ _ _ ↦ sq_nonneg _)).trans h7
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
      (fun _ _ _ ↦ sq_nonneg _)).trans h8

lemma k15t_energy_of_tree {Φ : ℝ → ℂ} {γ : ℝ → ℝ} {η : ℤ → ℝ → ℂ} {φ : Tile → SchwartzMap ℝ ℂ}
    {f : Plane → ℂ} {P : Finset Tile} {q : Top} {x e : ℝ} (hT : IsTree P q)
    (h : k15uTreeEnergy Φ γ η φ f P q x e) : k15tEnergy Φ γ η φ f P q.freq q.I.length x e := by
  obtain ⟨eu, er, en, heu, her, hen, hs, he, hU, hR, hM, hone⟩ := h
  have hT2 : IsTree (twoPart P q) q := fun p hp ↦ hT p (Finset.filter_subset _ _ hp)
  refine ⟨eu, er, en, heu, her, hen, hs, he, fun p hp h2 ↦ ?_, o03_top_sum hU hT2,
    o03_top_sum hR hT2, fun p hp h1 ↦ hone p (Finset.mem_filter.2 ⟨hp, h1⟩)⟩
  have hp2 : p ∈ twoPart P q := Finset.mem_filter.2 ⟨hp, h2⟩
  exact ⟨o03_top_single hU heu hT2 hp2, o03_top_single hR her hT2 hp2,
    fun n ↦ o03_top_single (hM n) (hen n) hT2 hp2⟩

/-- The complex sign `z / |z|` (`0` at `0`). -/
def k15t_sgn (z : ℂ) : ℂ := if z = 0 then 0 else z / (‖z‖ : ℂ)

lemma k15t_sgn_meas : Measurable k15t_sgn := by
  unfold k15t_sgn
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.mul (Complex.measurable_ofReal.comp measurable_norm).inv)

lemma k15t_sgn_le (z : ℂ) : ‖k15t_sgn z‖ ≤ 1 := by
  unfold k15t_sgn
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 h)]

lemma k15t_mul_conj_sgn (z : ℂ) : z * conj (k15t_sgn z) = (‖z‖ : ℂ) := by
  unfold k15t_sgn
  split_ifs with h
  · simp [h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj', pow_two,
      mul_div_assoc, div_self hn, mul_one]

/-! ## The generalized slice tree bound: core (same-grid trees, absolute pairing) -/

lemma k15t_point_meas (x : ℝ) : Measurable (fun y : ℝ ↦ point x y) := s01_point_meas x

/-- A uniform bound on pairings with dominated tests bounds the absolute pairing. -/
private lemma absolute_pairing_le_of_coeff_le
    (m g : ℝ → ℂ) (G : Set ℝ) (C : ℝ)
    (hmm : Measurable m) (hg : Measurable g) (hgd : dominated g G)
    (hint : Integrable (fun y ↦ ‖m y‖ * ‖g y‖))
    (hkey : ∀ h : ℝ → ℂ, Measurable h → dominated h G → ‖coeff m h‖ ≤ C) :
    (∫⁻ y, ‖m y‖ₑ * ‖g y‖ₑ) ≤ ENNReal.ofReal C := by
  let g' : ℝ → ℂ := fun y ↦ ((‖g y‖ : ℝ) : ℂ) * k15t_sgn (m y)
  have hg'm : Measurable g' :=
    (Complex.measurable_ofReal.comp hg.norm).mul (k15t_sgn_meas.comp hmm)
  have hg'd : dominated g' G := fun y ↦ by
    refine le_trans ?_ (hgd y)
    simp only [g', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (k15t_sgn_le _)
  have hpt : ∀ y, m y * conj (g' y) = ((‖m y‖ * ‖g y‖ : ℝ) : ℂ) := fun y ↦ by
    simp only [g', map_mul, Complex.conj_ofReal]
    rw [mul_comm ((‖g y‖ : ℝ) : ℂ), ← mul_assoc, k15t_mul_conj_sgn]
    push_cast
    ring
  have hcoeff : coeff m g' = ((∫ y, ‖m y‖ * ‖g y‖ : ℝ) : ℂ) := by
    unfold coeff
    simp only [hpt]
    exact integral_ofReal
  calc (∫⁻ y, ‖m y‖ₑ * ‖g y‖ₑ)
      = ∫⁻ y, ENNReal.ofReal (‖m y‖ * ‖g y‖) := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ = ENNReal.ofReal (∫ y, ‖m y‖ * ‖g y‖) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun y ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        have hnorm : ‖coeff m g'‖ = ∫ y, ‖m y‖ * ‖g y‖ := by
          rw [hcoeff, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (integral_nonneg fun y ↦ by positivity)]
        rw [← hnorm]
        exact hkey g' hg'm hg'd

/-- Combine the three synthesis bounds with the common mode and mass factors. -/
private lemma three_synthesis_bounds
    (Cv C8 C9 A M e μ L eu er v : ℝ)
    (hCv : 0 ≤ Cv) (hC8 : 0 ≤ C8) (hC9 : 0 ≤ C9)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (he : 0 ≤ e) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (heuer : eu + er ≤ e) (hv : 1 ≤ v) :
    Cv*v*(eu+er)*μ*L + C8*e*μ*L + C9*(2*e + 8*A*M*e)*μ*L ≤
      (Cv + C8 + C9*(2 + 8*(A*M)))*v*e*μ*L := by
  have hv0 : 0 ≤ v := le_trans zero_le_one hv
  have hfirst : Cv*v*(eu+er)*μ*L ≤ Cv*v*e*μ*L := by gcongr
  have hsecond : C8*e*μ*L ≤ C8*v*e*μ*L := by
    calc C8*e*μ*L = (C8*e*μ*L)*1 := by ring
      _ ≤ (C8*e*μ*L)*v := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  have hthird : C9*(2*e + 8*A*M*e)*μ*L ≤ C9*(2+8*(A*M))*v*e*μ*L := by
    calc C9*(2*e + 8*A*M*e)*μ*L = (C9*(2+8*(A*M))*e*μ*L)*1 := by ring
      _ ≤ (C9*(2+8*(A*M))*e*μ*L)*v := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  calc _ ≤ Cv*v*e*μ*L + C8*v*e*μ*L + C9*(2+8*(A*M))*v*e*μ*L :=
      add_le_add (add_le_add hfirst hsecond) hthird
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- The slice tree bound for arbitrary subsets, generalized class, for trees whose tiles
share the grid of the top, in absolute-pairing form,
with the energy hypothesis in the subfamily-stable form `k15tEnergy`. -/
theorem k15t_core (A σ c : ℝ) (ag : Fin 3) (γ : ℝ → ℝ) (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ)
    (hγ : OrientedCurve σ γ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) (hη : k15uDec Φ η) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ ψ : Tile → SchwartzMap ℝ ℂ) (q : Top) (f : SchwartzMap Plane ℂ)
      (x : ℝ) (N : Plane → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (e μ : ℝ) (ν : ℤ),
    GenPacketFamily A σ c ag P φ → GenPacketFamily A σ c ag P ψ → IsTree P q →
    (∀ p ∈ P, p.I.grid = q.I.grid) → Measurable N →
    MeasurableSet G → volume G < ∞ → Measurable g → dominated g G → 0 ≤ e → 0 ≤ μ →
    MassBound P (fun y ↦ N (point x y)) G μ → k15tEnergy Φ γ η φ f P q.freq q.I.length x e →
    Measurable (fun y ↦ genFiniteModelMode ν Φ γ P φ ψ N f (point x y)) ∧
    (∫⁻ y, ‖genFiniteModelMode ν Φ γ P φ ψ N f (point x y)‖ₑ * ‖g y‖ₑ) ≤
      ENNReal.ofReal (C*(1+|(ν:ℝ)|)*e*μ*q.I.length) := by
  obtain ⟨C8, hC8, hL08⟩ := k15t_coefficient_tree_bound_arbitrary_subsets A σ c ag
  obtain ⟨Cv, hCv, hL09b⟩ := k15t_vertical_phase_tree_bound A σ c ag
  obtain ⟨C9, hC9, hfc⟩ := k15t_l09_frame_const A σ c ag
  obtain ⟨M, hM0, hM⟩ := l05_lattice
  have hΦc : Continuous Φ := (hΦ.1 0).continuous
  obtain ⟨CΦ, hCΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
  refine ⟨Cv + C8 + C9*(2 + 8*(|A| * M)), by positivity, ?_⟩
  intro P φ ψ q f x N0 G g e μ ν hPφ hPψ hT hgrid hN0 hG hGf hg hgd he hμ hm hE
  obtain ⟨eu, er, en, heu, her, hen, hsum, hetot, hpt, h7, h8, hone⟩ := hE
  have hA : 0 < A := hPψ.2.1
  have hL : 0 < q.I.length := pow2_pos _
  set Nx : ℝ → ℝ := fun y ↦ N0 (point x y) with hNxdef
  have hN : Measurable Nx := hN0.comp (k15t_point_meas x)
  set tt : ℝ → ℝ := fun y ↦ clampCurve γ (Nx y) with httdef
  have htt : Measurable tt := (k08_clamp_cont σ γ hγ).measurable.comp hN
  set τ := γ q.freq with hτ
  -- two-part data
  have hsub2 : twoPart P q ⊆ P := Finset.filter_subset _ _
  have hP2 : GenPacketFamily A σ c ag (twoPart P q) ψ := k15t_l06_pf_sub hPψ hsub2
  have hT2 : IsTwoTree (twoPart P q) q :=
    ⟨fun p hp ↦ hT p (hsub2 hp), fun p hp ↦ (Finset.mem_filter.1 hp).2⟩
  have hgrid2 : ∀ p ∈ twoPart P q, p.I.grid = q.I.grid := fun p hp ↦ hgrid p (hsub2 hp)
  have hm2 : MassBound (twoPart P q) Nx G μ := fun p hp ↦ hm p (hsub2 hp)
  have hVψ : ∀ p ∈ P, ValidTileS σ c p := hPψ.1.2.2.2.2.1
  have hsel14 : ∀ p ∈ P, ∀ s, s ∈ p.omega.set → s ∈ Icc (1/2 : ℝ) 5 := by
    intro p hp s hs
    have := (hVψ p hp).2.2.2.1 hs
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- mode sums
  have htsum0 : 0 ≤ ∑' n : ℤ, (1+|n|:ℝ)*en n :=
    tsum_nonneg (fun n ↦ mul_nonneg (by positivity) (hen n))
  have hsume : ∑' n : ℤ, (1+|n|:ℝ)*en n ≤ e := by linarith
  have heuer : eu + er ≤ e := by linarith
  have hle1 : ∀ n : ℤ, en n ≤ (1+|n|:ℝ)*en n := fun n ↦ by
    have h1 := hen n; have h2 : (0:ℝ) ≤ ((|n|:ℤ):ℝ) := by exact_mod_cast abs_nonneg n
    nlinarith [mul_nonneg h2 h1]
  have hle2 : ∀ n : ℤ, ((|n|:ℤ):ℝ)*en n ≤ (1+|n|:ℝ)*en n := fun n ↦ by
    rw [add_mul, one_mul]; linarith [hen n]
  have hs1 : Summable en := Summable.of_nonneg_of_le hen hle1 hsum
  have hs2 : Summable (fun n : ℤ ↦ ((|n|:ℤ):ℝ)*en n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hen n)) hle2 hsum
  have hE1 : ∑' n, en n ≤ e := (hs1.tsum_le_tsum hle1 hsum).trans hsume
  have hE2 : ∑' n : ℤ, ((|n|:ℤ):ℝ)*en n ≤ e := (hs2.tsum_le_tsum hle2 hsum).trans hsume
  have hMd1 : ∀ n, ∀ p ∈ twoPart P q,
      ‖modeCoeff η φ f n τ p x‖ ≤ en n * Real.sqrt p.I.length :=
    fun n p hp ↦ (hpt p (hsub2 hp) (Finset.mem_filter.1 hp).2).2.2 n
  -- the coefficient pieces
  obtain ⟨cν, hcν⟩ : ∃ cν : Tile → ℝ → ℂ,
      cν = fun p y ↦ character ((ν:ℝ)*p.I.length*(Nx y-p.omega.center)/2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Tile → ℂ,
      b = fun p ↦ untruncatedCoeff φ f τ p x - remainderCoeff Φ φ f τ p x := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E : Tile → ℝ → ℂ, E = fun p y ↦
      ∑' n : ℤ, (1 - character ((n:ℝ)*p.I.length*(tt y-τ)/(2*(20+2)))) * modeCoeff η φ f n τ p x :=
    ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1 : Tile → ℝ → ℂ, a1 = fun p y ↦ cν p y *
      ((untruncatedCoeff φ f (γ p.omega.center) p x - remainderCoeff Φ φ f (γ p.omega.center) p x) +
        ∑' n : ℤ, (1 - character ((n:ℝ)*p.I.length*(tt y-(γ p.omega.center))/(2*(20+2)))) *
          modeCoeff η φ f n (γ p.omega.center) p x) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : Tile → ℝ → ℂ,
      T1 = fun p y ↦ if q.freq ∈ p.omega.dilate 3 then cν p y * b p else 0 := ⟨_, rfl⟩
  obtain ⟨T2, hT2d⟩ : ∃ T2 : Tile → ℝ → ℂ,
      T2 = fun p y ↦ if q.freq ∈ p.omega.dilate 3 then 0 else a1 p y := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T3 : Tile → ℝ → ℂ,
      T3 = fun p y ↦ if q.freq ∈ p.omega.dilate 3 then cν p y * E p y else 0 := ⟨_, rfl⟩
  have hcν1 : ∀ p y, ‖cν p y‖ = 1 := fun p y ↦ by rw [hcν]; exact norm_character _
  -- rewriting the model
  have hmodel : (fun y ↦ genFiniteModelMode ν Φ γ P φ ψ N0 f (point x y)) =
      selectedSynthesis P ψ (fun p y ↦ T1 p y + T2 p y + T3 p y) Nx := by
    funext y
    have eN : N0 (point x y) = Nx y := rfl
    simp only [genFiniteModelMode, genFiniteModel, selectedSynthesis, Finset.sum_singleton,
      o03_point0, o03_point1, eN]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    by_cases hs : Nx y ∈ p.omega.set
    · simp only [hs, ite_true]
      have htty : tt y = γ (Nx y) := k08_clamp_eq γ _ (hsel14 p hp _ hs)
      rw [← htty]
      by_cases h2 : q.freq ∈ p.omega.dilate 3
      · rw [k15t_H_expand Φ η hΦc CΦ hCΦ hη φ f p x τ (tt y)
          (by rw [htty]; exact k15t_win2 hγ (hVψ p hp) h2 hs)]
        simp only [hT1, hT2d, hT3, hcν, hb, hEd, h2, ite_true]; ring
      · rw [k15t_H_expand Φ η hΦc CΦ hCΦ hη φ f p x (γ p.omega.center) (tt y)
          (by rw [htty]; exact k15t_win1 hγ (hVψ p hp) hs)]
        simp only [hT1, hT2d, hT3, hcν, ha1, h2, ite_false]; ring
    · simp only [hs, ite_false, mul_zero]
  -- measurability
  have hcνm : ∀ p, Measurable (cν p) := fun p ↦ by
    rw [hcν]
    exact (continuous_character.comp (by fun_prop : Continuous fun s : ℝ ↦
      (ν:ℝ)*p.I.length*(s-p.omega.center)/2)).measurable.comp hN
  have hEm : ∀ p ∈ twoPart P q, Measurable (E p) := by
    intro p hp
    have hc : Continuous (fun s : ℝ ↦ ∑' n : ℤ,
        (1 - character ((n:ℝ)*p.I.length*(s-τ)/(2*(20+2)))) * modeCoeff η φ f n τ p x) := by
      refine continuous_tsum (u := fun n ↦ 2 * Real.sqrt p.I.length * en n)
        (fun n ↦ ?_) (hs1.mul_left _) (fun n s ↦ ?_)
      · exact (continuous_const.sub (continuous_character.comp (by fun_prop))).mul continuous_const
      · rw [norm_mul, norm_sub_rev]
        calc _ ≤ 2 * (en n * Real.sqrt p.I.length) :=
              mul_le_mul (l09_char_sub_one_le_two _) (hMd1 n p hp) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
    rw [hEd]
    exact hc.measurable.comp htt
  have hmode2 : ∀ p ∈ onePart P q, ∀ n : ℤ, 2 * ‖modeCoeff η φ f n (γ p.omega.center) p x‖ ≤
      (2+|n|:ℝ)*‖modeCoeff η φ f n (γ p.omega.center) p x‖ := by
    intro p _ n
    have h2 : (0:ℝ) ≤ ((|n|:ℤ):ℝ) := by exact_mod_cast abs_nonneg n
    have := norm_nonneg (modeCoeff η φ f n (γ p.omega.center) p x)
    push_cast at h2 ⊢
    nlinarith
  have ha1m : ∀ p ∈ onePart P q, Measurable (a1 p) := by
    intro p hp
    obtain ⟨hsm, -⟩ := hone p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
    have hs' : Summable (fun n : ℤ ↦ 2 * ‖modeCoeff η φ f n (γ p.omega.center) p x‖) :=
      Summable.of_nonneg_of_le (fun n ↦ by positivity) (hmode2 p hp) hsm
    have hc : Continuous (fun s : ℝ ↦ ∑' n : ℤ,
        (1 - character ((n:ℝ)*p.I.length*(s-(γ p.omega.center))/(2*(20+2)))) * modeCoeff η φ f n (γ p.omega.center) p x) := by
      refine continuous_tsum (u := fun n ↦ 2 * ‖modeCoeff η φ f n (γ p.omega.center) p x‖)
        (fun n ↦ ?_) hs' (fun n s ↦ ?_)
      · exact (continuous_const.sub (continuous_character.comp (by fun_prop))).mul continuous_const
      · rw [norm_mul, norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (l09_char_sub_one_le_two _) (norm_nonneg _)
    rw [ha1]
    exact (hcνm p).mul (measurable_const.add (hc.measurable.comp htt))
  have hT1m : ∀ p ∈ P, Measurable (T1 p) := fun p _ ↦ by
    by_cases h2 : q.freq ∈ p.omega.dilate 3
    · simp only [hT1, h2, ite_true]; exact (hcνm p).mul measurable_const
    · simp only [hT1, h2, ite_false]; exact measurable_const
  have hT2m : ∀ p ∈ P, Measurable (T2 p) := fun p hp ↦ by
    by_cases h2 : q.freq ∈ p.omega.dilate 3
    · simp only [hT2d, h2, ite_true]; exact measurable_const
    · simp only [hT2d, h2, ite_false]
      exact ha1m p (Finset.mem_filter.2 ⟨hp, h2⟩)
  have hT3m : ∀ p ∈ P, Measurable (T3 p) := fun p hp ↦ by
    by_cases h2 : q.freq ∈ p.omega.dilate 3
    · simp only [hT3, h2, ite_true]
      exact (hcνm p).mul (hEm p (Finset.mem_filter.2 ⟨hp, h2⟩))
    · simp only [hT3, h2, ite_false]; exact measurable_const
  -- pointwise bounds
  have hUb : ∀ p ∈ twoPart P q, ‖untruncatedCoeff φ f τ p x‖ ≤ eu * Real.sqrt p.I.length :=
    fun p hp ↦ (hpt p (hsub2 hp) (Finset.mem_filter.1 hp).2).1
  have hRb : ∀ p ∈ twoPart P q, ‖remainderCoeff Φ φ f τ p x‖ ≤ er * Real.sqrt p.I.length :=
    fun p hp ↦ (hpt p (hsub2 hp) (Finset.mem_filter.1 hp).2).2.1
  have hbb : ∀ p ∈ twoPart P q, ‖b p‖ ≤ (eu + er) * Real.sqrt p.I.length := by
    intro p hp
    rw [hb]
    calc _ ≤ ‖untruncatedCoeff φ f τ p x‖ + ‖remainderCoeff Φ φ f τ p x‖ := norm_sub_le _ _
      _ ≤ eu * Real.sqrt p.I.length + er * Real.sqrt p.I.length := add_le_add (hUb p hp) (hRb p hp)
      _ = _ := by ring
  have hEb : ∀ p ∈ twoPart P q, ∀ y, ‖E p y‖ ≤ (2*e) * Real.sqrt p.I.length := by
    intro p hp y
    rw [hEd]
    calc ‖∑' n : ℤ, (1 - character ((n:ℝ)*p.I.length*(tt y-τ)/(2*(20+2)))) * modeCoeff η φ f n τ p x‖
        ≤ ∑' n, 2 * Real.sqrt p.I.length * en n :=
          l09_tsum_bound _ _ (hs1.mul_left _) (fun n ↦ by
            rw [norm_mul, norm_sub_rev]
            calc _ ≤ 2 * (en n * Real.sqrt p.I.length) :=
                  mul_le_mul (l09_char_sub_one_le_two _) (hMd1 n p hp) (norm_nonneg _) (by norm_num)
              _ = _ := by ring)
      _ = 2 * Real.sqrt p.I.length * ∑' n, en n := tsum_mul_left
      _ ≤ 2 * Real.sqrt p.I.length * e := by gcongr
      _ = _ := by ring
  have hEb2 : ∀ p ∈ twoPart P q, ∀ y, ‖E p y‖ ≤
      (Real.pi/22 * e * (pow2 p.I.k * |tt y - τ|)) * Real.sqrt p.I.length := by
    intro p hp y
    have hlen : p.I.length = pow2 p.I.k := rfl
    rw [hEd]
    calc ‖∑' n : ℤ, (1 - character ((n:ℝ)*p.I.length*(tt y-τ)/(2*(20+2)))) * modeCoeff η φ f n τ p x‖
        ≤ ∑' n : ℤ, (Real.pi/22 * (pow2 p.I.k * |tt y - τ|) * Real.sqrt p.I.length) *
          (((|n|:ℤ):ℝ) * en n) :=
          l09_tsum_bound _ _ (hs2.mul_left _) (fun n ↦ by
            rw [norm_mul, norm_sub_rev]
            have h1 := l09_char_sub_one ((n:ℝ)*p.I.length*(tt y-τ)/(2*(20+2)))
            have h2 := hMd1 n p hp
            have e1 : 2*Real.pi*|(n:ℝ)*p.I.length*(tt y-τ)/(2*(20+2))| =
                Real.pi/22 * (pow2 p.I.k * |tt y - τ|) * |(n:ℝ)| := by
              rw [hlen, abs_div, abs_mul, abs_mul, abs_of_pos (pow2_pos _)]; norm_num; ring
            rw [e1] at h1
            calc _ ≤ (Real.pi/22 * (pow2 p.I.k * |tt y - τ|) * |(n:ℝ)|) *
                  (en n * Real.sqrt p.I.length) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by have := pow2_pos p.I.k; positivity)
              _ = _ := by push_cast; ring)
      _ = (Real.pi/22 * (pow2 p.I.k * |tt y - τ|) * Real.sqrt p.I.length) *
          ∑' n : ℤ, ((|n|:ℤ):ℝ) * en n := tsum_mul_left
      _ ≤ (Real.pi/22 * (pow2 p.I.k * |tt y - τ|) * Real.sqrt p.I.length) * e := by
          have := pow2_pos p.I.k; gcongr
      _ = _ := by ring
  have ha1b : ∀ p ∈ onePart P q, ∀ y, ‖a1 p y‖ ≤ e * Real.sqrt p.I.length := by
    intro p hp y
    obtain ⟨hsm, hbd⟩ := hone p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
    have hts : ‖∑' n : ℤ, (1 - character ((n:ℝ)*p.I.length*(tt y-(γ p.omega.center))/(2*(20+2)))) *
        modeCoeff η φ f n (γ p.omega.center) p x‖ ≤
        ∑' n : ℤ, (2+|n|:ℝ)*‖modeCoeff η φ f n (γ p.omega.center) p x‖ :=
      l09_tsum_bound _ _ hsm (fun n ↦ by
        rw [norm_mul, norm_sub_rev]
        exact (mul_le_mul_of_nonneg_right (l09_char_sub_one_le_two _) (norm_nonneg _)).trans
          (hmode2 p hp n))
    simp only [ha1]
    rw [norm_mul, hcν1, one_mul]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (untruncatedCoeff φ f (γ p.omega.center) p x) (remainderCoeff Φ φ f (γ p.omega.center) p x)
    linarith
  set K : ℝ := ∑ p ∈ P, 2*e*Real.sqrt p.I.length with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hK : ∀ p ∈ P, 2*e*Real.sqrt p.I.length ≤ K := fun p hp ↦
    Finset.single_le_sum (f := fun p ↦ 2*e*Real.sqrt p.I.length) (fun _ _ ↦ by positivity) hp
  have hT1b : ∀ p ∈ P, ∀ y, ‖T1 p y‖ ≤ K := by
    intro p hp y
    by_cases h2 : q.freq ∈ p.omega.dilate 3
    · simp only [hT1, h2, ite_true]
      rw [norm_mul, hcν1, one_mul]
      refine (hbb p (Finset.mem_filter.2 ⟨hp, h2⟩)).trans ((?_ : _ ≤ _).trans (hK p hp))
      have := Real.sqrt_nonneg p.I.length
      nlinarith
    · simp only [hT1, h2, ite_false, norm_zero]; exact hK0
  have hT2b : ∀ p ∈ P, ∀ y, ‖T2 p y‖ ≤ K := by
    intro p hp y
    by_cases h2 : q.freq ∈ p.omega.dilate 3
    · simp only [hT2d, h2, ite_true, norm_zero]; exact hK0
    · simp only [hT2d, h2, ite_false]
      refine (ha1b p (Finset.mem_filter.2 ⟨hp, h2⟩) y).trans ((?_ : _ ≤ _).trans (hK p hp))
      have := Real.sqrt_nonneg p.I.length
      nlinarith
  have hT3b : ∀ p ∈ P, ∀ y, ‖T3 p y‖ ≤ K := by
    intro p hp y
    by_cases h2 : q.freq ∈ p.omega.dilate 3
    · simp only [hT3, h2, ite_true]
      rw [norm_mul, hcν1, one_mul]
      exact (hEb p (Finset.mem_filter.2 ⟨hp, h2⟩) y).trans (hK p hp)
    · simp only [hT3, h2, ite_false, norm_zero]; exact hK0
  have hV : (1:ℝ) ≤ (1+|ν|:ℝ) := by
    have : (0:ℝ) ≤ ((|ν|:ℤ):ℝ) := by exact_mod_cast abs_nonneg ν
    push_cast at this ⊢; linarith
  have hT1eq : selectedSynthesis P ψ T1 Nx =
      selectedSynthesis (twoPart P q) ψ
        (fun p y ↦ character ((ν:ℝ)*p.I.length*(Nx y-p.omega.center)/2) * b p)
        Nx := by
    funext y
    simp only [selectedSynthesis, twoPart]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h2 : q.freq ∈ p.omega.dilate 3 <;> simp [hT1, hcν, h2]
  have hb_sq : ∑ p ∈ twoPart P q, ‖b p‖^2 ≤ (eu+er)^2 * q.I.length := by
    calc ∑ p ∈ twoPart P q, ‖b p‖^2 ≤ ∑ p ∈ twoPart P q,
          (‖untruncatedCoeff φ f τ p x‖ + ‖remainderCoeff Φ φ f τ p x‖)^2 := by
          refine Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [hb]; exact norm_sub_le _ _
      _ ≤ _ := o03_minkowski _ _ _ eu er _ heu her hL.le h7 h8
  have hT2eq : (fun p y ↦ if q.freq ∈ p.omega.dilate 3 then (fun _ ↦ (0:ℂ)) p else T2 p y) = T2 := by
    funext p y
    by_cases h2 : q.freq ∈ p.omega.dilate 3 <;> simp [hT2d, h2]
  have hT3eq : selectedSynthesis P ψ T3 Nx =
      selectedSynthesis (twoPart P q) ψ (fun p y ↦ cν p y * E p y) Nx := by
    funext y
    simp only [selectedSynthesis, twoPart]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h2 : q.freq ∈ p.omega.dilate 3 <;> simp [hT3, h2]
  have hlarge : ∀ (S : Finset Tile), S ⊆ twoPart P q → ∀ y,
      ‖∑ p ∈ S, if Nx y ∈ p.omega.set then cν p y * E p y * ψ p y else 0‖ ≤ 8*A*M*e := by
    intro S hS y
    have hb' := k15t_l09_scale_bound hP2 hM S hS (fun p y ↦ cν p y * E p y) Nx y
      (fun k ↦ Real.pi/22 * e * (pow2 k * |tt y - τ|)) (fun k ↦ by have := pow2_pos k; positivity)
      (fun p hp _ ↦ by
        rw [norm_mul, hcν1, one_mul]
        exact hEb2 p (hS hp) y)
    refine hb'.trans ?_
    rw [← Finset.mul_sum]
    have hg2 := l09_geom ((S.filter (fun p ↦ Nx y ∈ p.omega.set)).image (fun p ↦ p.I.k))
      (tt y - τ) 20 (fun k hk ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
        have hpS := Finset.mem_filter.1 hp
        have hp2 := hS hpS.1
        have htty : tt y = γ (Nx y) := k08_clamp_eq γ _ (hsel14 p (hsub2 hp2) _ hpS.2)
        rw [htty]
        exact k15t_win2 hγ (hVψ p (hsub2 hp2)) (Finset.mem_filter.1 hp2).2 hpS.2) (by norm_num)
    have hpi := Real.pi_le_four
    have h0 : 0 ≤ A * M := by positivity
    calc A * M * (Real.pi / 22 * e * ∑ k ∈ _, pow2 k * |tt y - τ|) ≤
          A * M * (Real.pi / 22 * e * (2*20)) := by gcongr
      _ = A * M * e * (Real.pi * (40/22)) := by ring
      _ ≤ A * M * e * (4 * (40/22)) := by gcongr
      _ ≤ A * M * e * 8 := by gcongr; norm_num
      _ = _ := by ring
  have key : ∀ g : ℝ → ℂ, Measurable g → dominated g G →
      ‖coeff (selectedSynthesis P ψ (fun p y ↦ T1 p y + T2 p y + T3 p y) Nx) g‖ ≤
        (Cv + C8 + C9*(2 + 8*(|A| * M)))*(1+|ν|:ℝ)*e*μ*q.I.length := by
    intro g hg hgd
    have hc1 := k15t_l09_coeff_add hPψ hN hG hGf hg hgd (fun p y ↦ T1 p y + T2 p y) T3
      (fun p hp ↦ (hT1m p hp).add (hT2m p hp)) hT3m (K+K) K
      (fun p hp y ↦ (norm_add_le _ _).trans (add_le_add (hT1b p hp y) (hT2b p hp y))) hT3b
    have hc2 := k15t_l09_coeff_add hPψ hN hG hGf hg hgd T1 T2 hT1m hT2m K K hT1b hT2b
    beta_reduce at hc1 hc2
    rw [hc1, hc2]
    have hv := hL09b (twoPart P q) ψ q b Nx G g (eu+er) μ ν hP2 hT2 hgrid2 hN hG hGf
      hg hgd (by positivity) hμ hm2 hbb hb_sq
    beta_reduce at hv
    rw [← hT1eq] at hv
    have h8' := hL08 P ψ q (fun _ ↦ 0) T2 Nx G g e μ hPψ hT hgrid hN hG hGf hg hgd
      hT2m he hμ hm (fun p _ ↦ by simp only [norm_zero]; positivity)
      (by simpa using (by positivity : (0:ℝ) ≤ e^2 * q.I.length))
      (fun p hp y _ ↦ by
        have h2 := (Finset.mem_filter.1 hp).2
        simp only [hT2d, h2, ite_false]
        exact ha1b p hp y)
    rw [hT2eq] at h8'
    have h9 := hfc (twoPart P q) ψ q (fun p y ↦ cν p y * E p y) Nx G g (2*e) μ
      (8*A*M*e) hP2 hT2.1 hgrid2 hN hG hGf (fun p hp ↦ (hcνm p).mul (hEm p hp)) hg hgd
      (by positivity) hμ (by positivity) hm2
      (fun p hp y _ ↦ by
        rw [norm_mul, hcν1, one_mul]
        exact hEb p hp y) hlarge
    rw [← hT3eq] at h9
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [abs_of_pos hA]
    exact (add_le_add (add_le_add hv h8') h9).trans
      (three_synthesis_bounds Cv C8 C9 A M e μ q.I.length eu er (1+|ν|:ℝ)
        hCv.le hC8.le hC9.le hA.le hM0.le he hμ hL.le heuer hV)
  -- absolute pairing: test against `|g| · sgn(model)`
  set m : ℝ → ℂ := selectedSynthesis P ψ (fun p y ↦ T1 p y + T2 p y + T3 p y) Nx with hmdef
  have hmm : Measurable m := by
    rw [hmdef]; unfold selectedSynthesis
    refine Finset.measurable_sum _ fun p hp ↦ ?_
    exact Measurable.ite (hN measurableSet_Ico)
      ((((hT1m p hp).add (hT2m p hp)).add (hT3m p hp)).mul (ψ p).continuous.measurable)
      measurable_const
  have hint := k15t_l09_selsyn_int hPψ hN hG hGf hg hgd (fun p y ↦ T1 p y + T2 p y + T3 p y)
    (fun p hp ↦ ((hT1m p hp).add (hT2m p hp)).add (hT3m p hp)) (K+K+K)
    (fun p hp y ↦ (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hT1b p hp y) (hT2b p hp y))) (hT3b p hp y)))
  have hint' : Integrable (fun y ↦ ‖m y‖ * ‖g y‖) := by
    refine hint.norm.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [norm_mul, Complex.norm_conj, hmdef]
  have hmod : (fun y ↦ genFiniteModelMode ν Φ γ P φ ψ N0 f (point x y)) = m := hmodel
  refine ⟨by rw [hmod]; exact hmm, ?_⟩
  have hpoint : ∀ y, genFiniteModelMode ν Φ γ P φ ψ N0 f (point x y) = m y :=
    congrFun hmod
  have habs := absolute_pairing_le_of_coeff_le m g G
    ((Cv + C8 + C9*(2 + 8*(|A| * M)))*(1+|ν|:ℝ)*e*μ*q.I.length)
    hmm hg hgd hint' key
  simpa only [hpoint, Int.cast_abs] using habs

/-! ## Splitting a tree into at most two same-grid trees -/

lemma k15t_left_mem (I : Cell) : I.left ∈ I.set := by
  have := pow2_pos I.k
  simp only [Cell.set, mem_Ico]; exact ⟨le_rfl, by unfold Cell.length; linarith⟩

lemma k15t_two_cells (r : Fin 3) (I : Cell) (y : ℝ) (hy : y ∈ I.set) :
    y ∈ (cellAt r I.k I.left).set ∨ y ∈ (cellAt r I.k (I.left + I.length)).set := by
  have hh := pow2_pos I.k
  have hL := l07_mem_cellAt r I.k I.left
  set u : ℝ := I.left / pow2 I.k - (-1:ℝ) ^ I.k * (r:ℕ) / 3 with hu
  have hidx : (cellAt r I.k (I.left + I.length)).index = (cellAt r I.k I.left).index + 1 := by
    show ⌊(I.left + I.length) / pow2 I.k - (-1:ℝ) ^ I.k * (r:ℕ) / 3⌋ =
      ⌊I.left / pow2 I.k - (-1:ℝ) ^ I.k * (r:ℕ) / 3⌋ + 1
    rw [← Int.floor_add_one]; congr 1
    have : I.length = pow2 I.k := rfl
    rw [this]; field_simp; ring
  have hleft : (cellAt r I.k (I.left + I.length)).left = (cellAt r I.k I.left).left + pow2 I.k := by
    have e1 : (cellAt r I.k (I.left + I.length)).k = I.k := rfl
    have e2 : (cellAt r I.k I.left).k = I.k := rfl
    have e3 : (cellAt r I.k (I.left + I.length)).grid = r := rfl
    have e4 : (cellAt r I.k I.left).grid = r := rfl
    have hl : ∀ Z : Cell, Z.left = pow2 Z.k * ((Z.index:ℝ) + (-1:ℝ)^Z.k * (Z.grid:ℕ)/3) :=
      fun Z ↦ rfl
    rw [hl (cellAt r I.k (I.left + I.length)), hl (cellAt r I.k I.left), e1, e2, e3, e4, hidx]
    push_cast; ring
  have hlen1 : (cellAt r I.k I.left).length = pow2 I.k := rfl
  have hlen2 : (cellAt r I.k (I.left + I.length)).length = pow2 I.k := rfl
  have hIl : I.length = pow2 I.k := rfl
  simp only [Cell.set, mem_Ico] at hL hy ⊢
  rw [hleft, hlen1, hlen2]
  rw [hlen1] at hL
  rw [hIl] at hy
  by_cases h : y < (cellAt r I.k I.left).left + pow2 I.k
  · left; exact ⟨by linarith, h⟩
  · right; constructor <;> linarith

/-- k15u_tree. -/
theorem k15u_tree (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (Φ : ℝ → ℂ) (η : ℤ → ℝ → ℂ)
    (hγ : OrientedCurve σ γ) (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (hη : k15uDec Φ η) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ ψ : Tile → SchwartzMap ℝ ℂ) (q : Top) (F : SchwartzMap Plane ℂ)
      (x : ℝ) (N : Plane → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (e μ : ℝ) (ν : ℤ),
    GenPacketFamily A σ c a P φ → GenPacketFamily A σ c a P ψ → IsTree P q →
    Measurable N → (∀ u, N u ∈ Icc 1 4) →
    MeasurableSet G → volume G < ∞ → Measurable g → dominated g G → 0 ≤ e → 0 ≤ μ →
    MassBound P (fun y ↦ N (point x y)) G μ → k15uTreeEnergy Φ γ η φ F P q x e →
    (∫⁻ y, ‖genFiniteModelMode ν Φ γ P φ ψ N F (point x y)‖ₑ * ‖g y‖ₑ) ≤
      ENNReal.ofReal (C*(1+|(ν:ℝ)|)*e*μ*q.I.length) := by
  obtain ⟨C0, hC0, hcore⟩ := k15t_core A σ c a γ Φ η hγ hΦ hη
  refine ⟨2 * C0, by positivity, ?_⟩
  intro P φ ψ q F x N G g e μ ν hPφ hPψ hT hN _ hG hGf hg hgd he hμ hm hE
  have hEt := k15t_energy_of_tree hT hE
  obtain ⟨r, s, hrs⟩ := hPψ.1.2.2.2.2.2.1
  set Q1 : Cell := cellAt r q.I.k q.I.left with hQ1
  set Q2 : Cell := cellAt r q.I.k (q.I.left + q.I.length) with hQ2
  set P1 := P.filter (fun p ↦ p.I.left ∈ Q1.set) with hP1
  set P2 := P.filter (fun p ↦ ¬ p.I.left ∈ Q1.set) with hP2
  have hk : ∀ p ∈ P, p.I.k ≤ q.I.k := fun p hp ↦ l07_k_le_of_len_le (l07_len_le (hT p hp).1)
  have hlq : ∀ p ∈ P, p.I.left ∈ q.I.set := fun p hp ↦ (hT p hp).1 (k15t_left_mem _)
  -- the two subtrees
  have hpart : ∀ (Pi : Finset Tile) (Qi : Cell), Pi ⊆ P → Qi.grid = r → Qi.k = q.I.k →
      (∀ p ∈ Pi, p.I.left ∈ Qi.set) →
      Measurable (fun y ↦ genFiniteModelMode ν Φ γ Pi φ ψ N F (point x y)) ∧
      (∫⁻ y, ‖genFiniteModelMode ν Φ γ Pi φ ψ N F (point x y)‖ₑ * ‖g y‖ₑ) ≤
        ENNReal.ofReal (C0*(1+|(ν:ℝ)|)*e*μ*q.I.length) := by
    intro Pi Qi hsub hgr hkk hmem
    have hTi : IsTree Pi ⟨Qi, q.freq⟩ := fun p hp ↦
      ⟨l07_subset_nested (by rw [(hrs p (hsub hp)).1, hgr]) (by rw [hkk]; exact hk p (hsub hp))
        p.I.left (k15t_left_mem _) (hmem p hp), (hT p (hsub hp)).2⟩
    have hlen : (⟨Qi, q.freq⟩ : Top).I.length = q.I.length := by
      show pow2 Qi.k = pow2 q.I.k; rw [hkk]
    have := hcore Pi φ ψ ⟨Qi, q.freq⟩ F x N G g e μ ν (k15t_l06_pf_sub hPφ hsub)
      (k15t_l06_pf_sub hPψ hsub) hTi (fun p hp ↦ by rw [(hrs p (hsub hp)).1, ← hgr]) hN hG hGf hg hgd
      he hμ (fun p hp ↦ hm p (hsub hp))
      (by have := k15t_energy_sub hsub hEt; rw [← hlen] at this; exact this)
    rw [hlen] at this
    exact this
  obtain ⟨hm1, hb1⟩ := hpart P1 Q1 (Finset.filter_subset _ _) rfl rfl
    (fun p hp ↦ (Finset.mem_filter.1 hp).2)
  obtain ⟨hm2, hb2⟩ := hpart P2 Q2 (Finset.filter_subset _ _) rfl rfl (fun p hp ↦ by
    obtain ⟨hpP, hn⟩ := Finset.mem_filter.1 hp
    rcases k15t_two_cells r q.I _ (hlq p hpP) with h | h
    · exact absurd h hn
    · exact h)
  have hsplit : ∀ y, genFiniteModelMode ν Φ γ P φ ψ N F (point x y) =
      genFiniteModelMode ν Φ γ P1 φ ψ N F (point x y) +
        genFiniteModelMode ν Φ γ P2 φ ψ N F (point x y) := fun y ↦ by
    simp only [genFiniteModelMode, hP1, hP2]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  calc (∫⁻ y, ‖genFiniteModelMode ν Φ γ P φ ψ N F (point x y)‖ₑ * ‖g y‖ₑ)
      ≤ ∫⁻ y, (‖genFiniteModelMode ν Φ γ P1 φ ψ N F (point x y)‖ₑ * ‖g y‖ₑ +
          ‖genFiniteModelMode ν Φ γ P2 φ ψ N F (point x y)‖ₑ * ‖g y‖ₑ) := by
        refine lintegral_mono fun y ↦ ?_
        rw [hsplit y, ← add_mul]
        exact mul_le_mul_left (enorm_add_le _ _) _
    _ = (∫⁻ y, ‖genFiniteModelMode ν Φ γ P1 φ ψ N F (point x y)‖ₑ * ‖g y‖ₑ) +
        ∫⁻ y, ‖genFiniteModelMode ν Φ γ P2 φ ψ N F (point x y)‖ₑ * ‖g y‖ₑ :=
        lintegral_add_left (hm1.enorm.mul hg.enorm) _
    _ ≤ ENNReal.ofReal (C0*(1+|(ν:ℝ)|)*e*μ*q.I.length) +
        ENNReal.ofReal (C0*(1+|(ν:ℝ)|)*e*μ*q.I.length) := add_le_add hb1 hb2
    _ = ENNReal.ofReal (2*C0*(1+|(ν:ℝ)|)*e*μ*q.I.length) := by
        have hX : 0 ≤ C0*(1+|(ν:ℝ)|)*e*μ*q.I.length := by
          have h0 : (0:ℝ) ≤ 1+|(ν:ℝ)| := by positivity
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0.le h0) he) hμ) (pow2_pos _).le
        rw [← ENNReal.ofReal_add hX hX]; congr 1; ring

/-- Parametric energy at every frequency, without the restriction
`ξ ∈ [1,4]` (a top frequency in `3ω_p` may lie slightly outside `[1,4]`). -/
def k15eEnergy (S : Finset Tile) (b : ℝ → Tile → ℂ) (e : ℝ) : Prop :=
  ∀ (J : Cell) (ξ : ℝ),
    (∑ p ∈ S.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), ‖b ξ p‖ ^ 2) ≤
      e ^ 2 * J.length

/-- Combined remainder and decoupling-mode energy (weights `2+|n|`), parametric at
every frequency, horizontal frequency `γ(ξ)`. -/
def k15eREnergy (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (η : ℤ → ℝ → ℂ) (φ : Tile → SchwartzMap ℝ ℂ)
    (F : Plane → ℂ) (x : ℝ) (S : Finset Tile) (e : ℝ) : Prop :=
  ∃ er : ℝ, ∃ en : ℤ → ℝ, 0 ≤ er ∧ (∀ n, 0 ≤ en n) ∧
    Summable (fun n : ℤ ↦ (2+|n|:ℝ) * en n) ∧ er + (∑' n : ℤ, (2+|n|:ℝ) * en n) ≤ e ∧
    k15eEnergy S (fun ξ p ↦ remainderCoeff Φ φ F (γ ξ) p x) er ∧
    ∀ n, k15eEnergy S (fun ξ p ↦ modeCoeff η φ F n (γ ξ) p x) (en n)

/-- A measurable fiber tree removal with integrated cost `≤ B` (the cover part of
a fiber removal). -/
def k15eCover (tops : ℝ → List (Top × Finset Tile)) (B : ℝ) : Prop :=
  (∀ x, TreeCover (removedBy (tops x)) (tops x)) ∧
  (∀ p, MeasurableSet {x | p ∈ removedBy (tops x)}) ∧
  Measurable (fun x ↦ coverCost (tops x)) ∧ Integrable (fun x ↦ coverCost (tops x)) ∧
  (∫ x, coverCost (tops x)) ≤ B

/-! ## 2. Analytic sub-lemmas -/

lemma k15e1_mult (σ c : ℝ) (γ : ℝ → ℝ) (p : Tile) (hγ : OrientedCurve σ γ)
    (hp : ValidTileS σ c p) (hc : 512 ≤ c) (hc' : c < 2048)
    (Ψ : SchwartzMap ℝ ℂ) (hΨ : tsupport (fourier1 Ψ) ⊆ Icc (-2 * 20516) (2 * 20516))
    (hΨ1 : ∀ ζ ∈ Icc (-20516 : ℝ) 20516, fourier1 Ψ ζ = 1)
    (ξ : ℝ) (hξ : ξ ∈ p.omega.dilate 3) (a b : ℝ) (hb : b ∈ p.lowerS σ c) :
    hilbertSymbol (γ ξ) a =
      -Complex.I + 2 * Complex.I *
        {ζ : Plane | clampCurve γ (ζ 1) < ζ 0}.indicator (fun _ ↦ (1:ℂ)) (point a b) -
      2 * Complex.I * ({ζ : Plane | clampCurve γ (ζ 1) < ζ 0}.indicator
        (fun _ ↦ (1:ℂ)) (point a b) * fourier1 Ψ (p.I.length * (a - γ p.omega.center))) +
      (hilbertSymbol (γ ξ) a *
          (whitneyGen σ c γ p.omega 51 62000).indicator (fun _ ↦ (1:ℂ)) (point a b) -
        Complex.I * (whitneyGen σ c γ p.omega 51 62000).indicator (fun _ ↦ (1:ℂ)) (point a b) +
        2 * Complex.I * ((whitneyGen σ c γ p.omega 51 62000).indicator (fun _ ↦ (1:ℂ)) (point a b) *
          fourier1 Ψ (p.I.length * (a - γ p.omega.center)))) := by
  obtain ⟨hLpos, hLsmall, hsL, hspos, hl1, hl4, habs, hdiv⟩ := k08_tile σ c p hγ.1 hp hc hc'
  obtain ⟨hs1, hs2, hs3⟩ := k08_sep σ c γ p ξ b hγ hp hc hc' hξ hb
  set L := p.omega.length with hL
  set s := p.I.length with hs
  have hinv : s⁻¹ = L := (eq_inv_of_mul_eq_one_right hsL).symm
  have e1 : (c - 2) / (5 * s) = (c - 2) * L / 5 := by rw [← hinv]; field_simp
  have e2 : 10 * (c + 2) / s = 10 * (c + 2) * L := by rw [← hinv]; field_simp
  have e3 : 15 / s = 15 * L := by rw [← hinv]; field_simp
  rw [e1] at hs1; rw [e2] at hs2; rw [e3] at hs3
  have hcL : 512 * L ≤ c * L := mul_le_mul_of_nonneg_right hc hLpos.le
  have hcL' : c * L ≤ 2048 * L := mul_le_mul_of_nonneg_right hc'.le hLpos.le
  have hd1 : 102 * L ≤ γ ξ - γ b := by linarith
  have hd2 : γ ξ - γ b ≤ 20500 * L := by linarith
  obtain ⟨he1, he2⟩ := abs_le.mp hs3
  have hb' : b + σ * c * L ∈ p.omega.set := by
    have := hb; simp only [Tile.lowerS, Set.mem_ofPred_eq] at this; rwa [← hs, hdiv] at this
  have hbI := k08_lower_range σ c p hγ.1 hp hc hc' b hb'
  have hS : {ζ : Plane | clampCurve γ (ζ 1) < ζ 0}.indicator (fun _ ↦ (1:ℂ)) (point a b) =
      if γ b < a then 1 else 0 := by
    by_cases h : γ b < a
    · rw [ite_eq_left h, Set.indicator_of_mem]
      show clampCurve γ ((point a b) 1) < (point a b) 0
      simp only [w08_point0, w08_point1]; rw [k08_clamp_eq γ b hbI]; exact h
    · rw [ite_eq_right h, Set.indicator_of_notMem]
      intro hm
      have hm2 : clampCurve γ ((point a b) 1) < (point a b) 0 := hm
      simp only [w08_point0, w08_point1] at hm2
      rw [k08_clamp_eq γ b hbI] at hm2
      exact h hm2
  have hWm : point a b ∈ whitneyGen σ c γ p.omega 51 62000 ↔
      (51 * L ≤ a - γ b ∧ a - γ b ≤ 62000 * L) := by
    simp only [whitneyGen, Set.mem_ofPred_eq, w08_point0, w08_point1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hb', h⟩⟩
  have hW : (whitneyGen σ c γ p.omega 51 62000).indicator (fun _ ↦ (1:ℂ)) (point a b) =
      if (51 * L ≤ a - γ b ∧ a - γ b ≤ 62000 * L) then 1 else 0 := by
    by_cases h : (51 * L ≤ a - γ b ∧ a - γ b ≤ 62000 * L)
    · rw [ite_eq_left h, Set.indicator_of_mem (hWm.mpr h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm ↦ h (hWm.mp hm))]
  have rsneg : ∀ x : ℝ, x < 0 → realSign x = -1 := by
    intro x hx; unfold realSign; rw [ite_eq_right (not_lt.2 hx.le), ite_eq_left hx]
  have rspos : ∀ x : ℝ, 0 < x → realSign x = 1 := by
    intro x hx; unfold realSign; rw [ite_eq_left hx]
  rw [hS, hW]
  unfold hilbertSymbol
  rcases le_or_gt a (γ b) with h1 | h1
  · rw [ite_eq_right (not_lt.2 h1), ite_eq_right (by intro h; linarith [h.1]),
      rsneg _ (by linarith)]
    push_cast; ring
  rcases lt_or_ge (a - γ b) (51 * L) with h2 | h2
  · have hK1 : fourier1 Ψ (s * (a - γ p.omega.center)) = 1 := by
      apply hΨ1
      have hlo : -20516 * L ≤ a - γ p.omega.center := by linarith
      have hhi : a - γ p.omega.center ≤ 20516 * L := by linarith
      have e1 := mul_le_mul_of_nonneg_left hlo hspos.le
      have e2 := mul_le_mul_of_nonneg_left hhi hspos.le
      have q1 : s * (-20516 * L) = -20516 := by rw [mul_left_comm, hsL]; ring
      have q2 : s * (20516 * L) = 20516 := by rw [mul_left_comm, hsL]; ring
      constructor <;> linarith
    rw [ite_eq_left h1, ite_eq_right (by intro h; linarith [h.1]), rsneg _ (by linarith), hK1]
    push_cast; ring
  rcases le_or_gt (a - γ b) (62000 * L) with h3 | h3
  · rw [ite_eq_left h1, ite_eq_left ⟨h2, h3⟩]
    ring
  · have hK0 : fourier1 Ψ (s * (a - γ p.omega.center)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hm' := (hΨ hm).2
      have hlo : 41033 * L ≤ a - γ p.omega.center := by linarith
      have e1 := mul_le_mul_of_nonneg_left hlo hspos.le
      have q1 : s * (41033 * L) = 41033 := by rw [mul_left_comm, hsL]; ring
      linarith
    rw [ite_eq_left h1, ite_eq_right (by intro h; linarith [h.2]), rspos _ (by linarith), hK0]
    push_cast; ring

/-- The four-term identity for oriented monotone curves (constants `R = 20516`, strip `[51, 62000]`) for every
`ξ ∈ 3ω_p` (no restriction `ξ ∈ [1,4]`). -/
lemma k15e1_identity (σ c : ℝ) (γ : ℝ → ℝ) (p : Tile) (φ Ψ : SchwartzMap ℝ ℂ)
    (f : SchwartzMap Plane ℂ) (ξ : ℝ)
    (hγ : OrientedCurve σ γ) (hp : ValidTileS σ c p) (hc : 512 ≤ c) (hc' : c < 2048)
    (hφ : tsupport (fourier1 φ) ⊆ p.lowerS σ c)
    (hΨ : tsupport (fourier1 Ψ) ⊆ Icc (-2 * 20516) (2 * 20516))
    (hΨ1 : ∀ ζ ∈ Icc (-20516 : ℝ) 20516, fourier1 Ψ ζ = 1)
    (hξ : ξ ∈ p.omega.dilate 3) :
    let τ := γ ξ
    let g := multiplierL2 ({ζ : Plane | clampCurve γ (ζ 1) < ζ 0}.indicator (fun _ ↦ (1:ℂ)))
      (asL2 f)
    let a := fun x ↦ coeff (fun y ↦ multiplierL2
      ((whitneyGen σ c γ p.omega 51 62000).indicator (fun _ ↦ (1:ℂ))) (asL2 f) (point x y)) φ
    let K := modulation (γ p.omega.center) (dilation p.I.length Ψ)
    ∀ᵐ x ∂volume,
      coeff (fun y ↦ horizontalMultiplier (hilbertSymbol τ) f (point x y)) φ =
        -Complex.I * coeff (fun y ↦ f (point x y)) φ +
        2 * Complex.I * coeff (fun y ↦ g (point x y)) φ -
        2 * Complex.I * coeff (fun y ↦ horizontalConvolution K g (point x y)) φ +
        (multiplierL2R (hilbertSymbol τ) a x - Complex.I * a x +
          2 * Complex.I * convolution K a x) := by
  intro τ g a K
  set F₂ : ℝ × ℝ → ℂ := fun p ↦ 𝓕 (f : Plane → ℂ) (point p.1 p.2) with hF₂
  set MS : Plane → ℂ := {ζ : Plane | clampCurve γ (ζ 1) < ζ 0}.indicator (fun _ ↦ (1:ℂ))
    with hMS
  set MW : Plane → ℂ := (whitneyGen σ c γ p.omega 51 62000).indicator (fun _ ↦ (1:ℂ))
    with hMW
  have hMSm : Measurable MS := measurable_const.indicator (k08_S_meas σ γ hγ)
  have hMWm : Measurable MW :=
    measurable_const.indicator (k08_W_meas σ c γ p hγ hp hc hc' 51 62000)
  have hMSb : ∀ v, ‖MS v‖ ≤ 1 := w08_ind_bound _
  have hMWb : ∀ v, ‖MW v‖ ≤ 1 := w08_ind_bound _
  have hKint : Integrable K := w08_K_int Ψ p.I.length (pow2_pos _) (γ p.omega.center)
  obtain ⟨hKc, hKb⟩ := w08_khat K hKint
  have hF₂i : Integrable F₂ := w08_F2_int f
  set HW : ℝ × ℝ → ℂ := fun q ↦ MW (point q.1 q.2) * F₂ q with hHW
  have hHWi : Integrable HW :=
    w08_bdd_int _ hF₂i _ (hMWm.comp w08P.measurable).aestronglyMeasurable 1 (fun q ↦ hMWb _)
  obtain ⟨CF, hCF0, hCF⟩ := w08_decay (𝓕 f)
  have hHWb : ∀ a b, ‖HW (a, b)‖ ≤ CF * ((1 + a ^ 2)⁻¹ * (1 + b ^ 2)⁻¹) := by
    intro a b
    simp only [HW, F₂, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hMWb _)).trans (hCF a b)
  have h0 := w08_T0 f φ
  have h1 := w08_T1 f φ (hilbertSymbol τ) (w08_hilb_meas τ) (w08_hilb_bound τ)
  have h2 := w08_T2 f φ MS hMSm hMSb
  have h3 := w08_T3 f φ MS hMSm hMSb K hKint
  have ha : a =ᵐ[volume] w08T φ HW := w08_T2 f φ MW hMWm hMWb
  have h5 := w08_T5 φ HW hHWi CF hCF0 hHWb a ha (hilbertSymbol τ) (w08_hilb_meas τ)
    (w08_hilb_bound τ)
  have h6 := w08_T6 φ HW hHWi a ha K hKint
  filter_upwards [h2, ha, h5] with x hx2 hxa hx5
  rw [h1, h0, hx2, h3, hx5, hxa, h6]
  set S : ℝ × ℝ → ℂ := fun q ↦ MS (point q.1 q.2) * F₂ q with hS
  have iS : Integrable S :=
    w08_bdd_int _ hF₂i _ (hMSm.comp w08P.measurable).aestronglyMeasurable 1 (fun q ↦ hMSb _)
  have iK : ∀ H : ℝ × ℝ → ℂ, Integrable H → Integrable (fun q ↦ H q * fourier1 K q.1) :=
    fun H hH ↦ hH.mul_bdd (hKc.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ hKb q.1)
  have iH : ∀ H : ℝ × ℝ → ℂ, Integrable H → Integrable (fun q ↦ hilbertSymbol τ q.1 * H q) :=
    fun H hH ↦ w08_bdd_int _ hH _ ((w08_hilb_meas τ).comp measurable_fst).aestronglyMeasurable 1
      (fun q ↦ w08_hilb_bound τ q.1)
  have key : w08T φ (fun q ↦ hilbertSymbol τ q.1 * F₂ q) x =
      w08T φ (fun q ↦ ((-Complex.I * F₂ q + 2 * Complex.I * S q) -
          2 * Complex.I * (S q * fourier1 K q.1)) +
        ((hilbertSymbol τ q.1 * HW q - Complex.I * HW q) +
          2 * Complex.I * (HW q * fourier1 K q.1))) x := by
    unfold w08T; congr 1; ext q
    by_cases hΦ : fourier1 φ q.2 = 0
    · simp [hΦ]
    · have hq : q.2 ∈ p.lowerS σ c := hφ (subset_tsupport _ (Function.mem_support.mpr hΦ))
      have hm := k15e1_mult σ c γ p hγ hp hc hc' Ψ hΨ hΨ1 ξ hξ q.1 q.2 hq
      have hK := w08_fourier_K Ψ p.I.length (pow2_pos _) (γ p.omega.center) q.1
      simp only [K, τ, S, HW, MS, MW]
      rw [hK]; conv_lhs => rw [hm]
      ring
  rw [key,
    w08T_add φ (fun q ↦ (-Complex.I * F₂ q + 2 * Complex.I * S q) -
      2 * Complex.I * (S q * fourier1 K q.1))
      (fun q ↦ (hilbertSymbol τ q.1 * HW q - Complex.I * HW q) +
          2 * Complex.I * (HW q * fourier1 K q.1))
      (((hF₂i.const_mul _).add (iS.const_mul _)).sub ((iK S iS).const_mul _))
      (((iH HW hHWi).sub (hHWi.const_mul _)).add ((iK HW hHWi).const_mul _)),
    w08T_sub φ (fun q ↦ -Complex.I * F₂ q + 2 * Complex.I * S q)
      (fun q ↦ 2 * Complex.I * (S q * fourier1 K q.1))
      ((hF₂i.const_mul _).add (iS.const_mul _)) ((iK S iS).const_mul _),
    w08T_add φ (fun q ↦ -Complex.I * F₂ q) (fun q ↦ 2 * Complex.I * S q)
      (hF₂i.const_mul _) (iS.const_mul _),
    w08T_add φ (fun q ↦ hilbertSymbol τ q.1 * HW q - Complex.I * HW q)
      (fun q ↦ 2 * Complex.I * (HW q * fourier1 K q.1))
      ((iH HW hHWi).sub (hHWi.const_mul _)) ((iK HW hHWi).const_mul _),
    w08T_sub φ (fun q ↦ hilbertSymbol τ q.1 * HW q) (fun q ↦ Complex.I * HW q)
      (iH HW hHWi) (hHWi.const_mul _),
    w08T_cmul φ F₂ (-Complex.I), w08T_cmul φ S (2 * Complex.I),
    w08T_cmul φ (fun q ↦ S q * fourier1 K q.1) (2 * Complex.I),
    w08T_cmul φ HW Complex.I,
    w08T_cmul φ (fun q ↦ HW q * fourier1 K q.1) (2 * Complex.I)]

/-! ## 2. The objects of the generalized four-term identity -/

/-- The graph projection `{ζ₁ > γ(ζ₂)}` applied to `f`. -/
def k15e1G (γ : ℝ → ℝ) (f : SchwartzMap Plane ℂ) : Plane → ℂ :=
  ⇑(multiplierL2 ({ζ : Plane | clampCurve γ (ζ 1) < ζ 0}.indicator (fun _ ↦ (1:ℂ)))
    (asL2 (f : Plane → ℂ)))

/-- The strip projection of `f` for the upper cell `ω`. -/
def k15e1F (σ c : ℝ) (γ : ℝ → ℝ) (ω : Cell) (f : SchwartzMap Plane ℂ) : Plane → ℂ :=
  ⇑(multiplierL2 ((whitneyGen σ c γ ω 51 62000).indicator (fun _ ↦ (1:ℂ)))
    (asL2 (f : Plane → ℂ)))

def k15e1a (σ c : ℝ) (γ : ℝ → ℝ) (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ)
    (p : Tile) : ℝ → ℂ :=
  fun x ↦ coeff (fun y ↦ k15e1F σ c γ p.omega f (point x y)) (φ p)

def k15e1K (Ψ : SchwartzMap ℝ ℂ) (γ : ℝ → ℝ) (p : Tile) : ℝ → ℂ :=
  modulation (γ p.omega.center) (dilation p.I.length Ψ)

def k15e1r (σ c : ℝ) (γ : ℝ → ℝ) (φ : Tile → SchwartzMap ℝ ℂ) (Ψ : SchwartzMap ℝ ℂ)
    (f : SchwartzMap Plane ℂ) (p : Tile) (τ x : ℝ) : ℂ :=
  multiplierL2R (hilbertSymbol τ) (k15e1a σ c γ φ f p) x - Complex.I * k15e1a σ c γ φ f p x +
    2 * Complex.I * convolution (k15e1K Ψ γ p) (k15e1a σ c γ φ f p) x

/-- The horizontal coefficient with horizontal frequency `γ(c(ω_p))` (in place of `p.tau`). -/
def k15e1H (γ : ℝ → ℝ) (Ψ : SchwartzMap ℝ ℂ) (φ : Tile → SchwartzMap ℝ ℂ) (g : Plane → ℂ)
    (p : Tile) (x : ℝ) : ℂ :=
  coeff (fun y ↦ horizontalConvolution (k15e1K Ψ γ p) g (point x y)) (φ p)

/-- Fourier series expansion of localized translates, with Fourier support radius `R`. -/
theorem k15f9_w04 (R : ℝ) (Ψ : SchwartzMap ℝ ℂ) (ρ : ℝ → ℂ)
    (hΨ : tsupport (fourier1 Ψ) ⊆ Icc (-R) R)
    (hρ : smoothCompact ρ (Ioo (-1) 1)) (hρ1 : ∀ s ∈ Icc (-1/2:ℝ) (1/2), ρ s = 1) :
    (∀ s ∈ Icc (-1/2:ℝ) (1/2), ∀ u,
      HasSum (fun n : ℤ ↦ character ((n:ℝ)*s/2)*translateFourierCoeff ρ Ψ n u) (Ψ (s+u))) ∧
    (∀ n, tsupport (fourier1 (translateFourierCoeff ρ Ψ n)) ⊆ Icc (-R) R) ∧
    ∀ a N M : ℕ, ∃ C > 0, ∀ n : ℤ, ∀ u : ℝ,
      ‖iteratedDeriv a (translateFourierCoeff ρ Ψ n) u‖ ≤
        C*(1+|n|:ℝ)^(-(M:ℤ))*(1+|u|)^(-(N:ℤ)) := by
  have hρs : ∀ r : ℕ, ContDiff ℝ r ρ := hρ.1
  have hρc : Continuous ρ := (hρ.1 0).continuous
  have hρz : ∀ s, 1 ≤ |s| → ρ s = 0 := by
    intro s hs
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have := hρ.2.2 h
    rw [mem_Ioo] at this
    rcases le_abs'.mp hs with h1 | h1 <;> linarith
  have hρz' : ∀ s, 1 < |s| → ρ s = 0 := fun s hs ↦ hρz s hs.le
  have hΨs : ∀ r : ℕ, ContDiff ℝ r (Ψ : ℝ → ℂ) := fun r ↦
    (Ψ.smooth ⊤).of_le (by exact_mod_cast le_top)
  have hnice : ∀ N : ℕ, w04_Nice N Ψ := fun N ↦ ⟨hΨs, fun k ↦
    ⟨2^N * (Finset.Iic (N,k)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) Ψ, fun x ↦ by
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N,k)) le_rfl le_rfl Ψ x
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h⟩⟩
  have hform : ∀ n : ℤ, translateFourierCoeff ρ Ψ n =
      fun u ↦ ∫ s, ((1/2:ℂ) * ρ s * character (-(n:ℝ)*s/2)) * Ψ (s+u) := by
    intro n; funext u; unfold translateFourierCoeff
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_const_mul]
    · congr 1; funext s; ring
    · intro s hs
      have : 1 < |s| := by
        by_contra h; push Not at h; exact hs (abs_le.mp h)
      rw [hρz' s this]; ring
  have hformJ : ∀ n : ℤ, translateFourierCoeff ρ Ψ n =
      w04_J (fun s ↦ (1/2:ℂ) * ρ s) Ψ ((n:ℝ)/2) := by
    intro n; rw [hform n]; funext u; unfold w04_J; congr 1; funext s
    rw [show -((n:ℝ)/2*s) = -(n:ℝ)*s/2 by ring]; ring
  have hρ2z : ∀ s, 1 < |s| → (1/2:ℂ) * ρ s = 0 := fun s hs ↦ by rw [hρz' s hs, mul_zero]
  have hρ2c : Continuous (fun s ↦ (1/2:ℂ) * ρ s) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · intro s hs u
    have hz : ∀ x, 2/2 ≤ |x| → ρ x * Ψ (x+u) = 0 := fun x hx ↦ by
      rw [hρz x (by linarith)]; ring
    have hsm : ∀ r : ℕ, ContDiff ℝ r (fun x ↦ ρ x * Ψ (x+u)) := fun r ↦
      (hρs r).mul ((hΨs r).comp (contDiff_id.add contDiff_const))
    have hs' : s ∈ Icc (-2/2:ℝ) (2/2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := w04_inversion 2 two_pos _ hsm hz s hs'
    simp only [hρ1 s hs, one_mul] at this
    convert this using 1
    funext n
    unfold translateFourierCoeff
    rw [mul_comm, show (-2/2:ℝ) = -1 by norm_num, show (2/2:ℝ) = 1 by norm_num]
    congr 1
    congr 1
    · push_cast; norm_num
    · congr 1; funext y; congr 2; ring
  · intro n
    rw [hform n]
    have : fourier1 (fun u ↦ ∫ s, ((1/2:ℂ) * ρ s * character (-(n:ℝ)*s/2)) * Ψ (s+u)) =
        fun ξ ↦ (∫ s, ((1/2:ℂ) * ρ s * character (-(n:ℝ)*s/2)) * character (s*ξ)) *
          fourier1 Ψ ξ := by
      have hch : Continuous character := continuous_character
      funext ξ
      exact w04_fourier_conv _ _ (by fun_prop) 1 (fun s hs ↦ by rw [hρz' s hs]; ring)
        Ψ.integrable Ψ.continuous ξ
    rw [this]
    exact tsupport_mul_subset_right.trans hΨ
  · intro a N M
    obtain ⟨C, hC0, hC⟩ := w04_J_bound (fun s ↦ (1/2:ℂ) * ρ s) (iteratedDeriv a Ψ)
      (fun r ↦ contDiff_const.mul (hρs r)) 1 zero_le_one hρ2z ((hnice N).iter a) M
    refine ⟨C * 2^M + 1, by positivity, fun n u ↦ ?_⟩
    rw [hformJ n, w04_J_iter _ hρ2c 1 hρ2z _ a Ψ (hnice N)]
    refine (hC _ u).trans ?_
    have hn : (1+|(n:ℝ)/2|)^(-(M:ℤ)) ≤ 2^M * (1+|(n:ℝ)|)^(-(M:ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_eq_one_div, inv_eq_one_div,
        mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (1+|(n:ℝ)|)^M ≤ (2*(1+|(n:ℝ)/2|))^M := by
            apply pow_le_pow_left₀ (by positivity)
            rw [abs_div, abs_two]; linarith
        _ = 2^M * (1+|(n:ℝ)/2|)^M := mul_pow _ _ _
    have hw := w04_weight_pos N u
    have hw2 := w04_weight_pos M (n:ℝ)
    rw [Int.cast_abs]
    calc C * (1+|(n:ℝ)/2|)^(-(M:ℤ)) * (1+|u|)^(-(N:ℤ))
        ≤ C * (2^M * (1+|(n:ℝ)|)^(-(M:ℤ))) * (1+|u|)^(-(N:ℤ)) := by gcongr
      _ ≤ (C * 2^M + 1) * (1+|(n:ℝ)|)^(-(M:ℤ)) * (1+|u|)^(-(N:ℤ)) := by
          rw [← mul_assoc C]; gcongr; linarith

/-- Fourier support of the localized horizontal multiplier, with radius `R`. -/
lemma k15f9_h_tsupport (R : ℝ) (b : ℝ → ℂ) (hb2 : tsupport (fourier1 b) ⊆ Icc (-R) R)
    (s τ z c : ℝ) (hs : 0 < s) :
    tsupport (fourier1 (w05_h b s τ z c)) ⊆ {ξ | |ξ - τ| ≤ R/s} := by
  refine closure_minimal (fun ξ hξ ↦ ?_)
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const)
  rw [Function.mem_support, w05_h_fourier b s τ z c hs] at hξ
  have h1 : fourier1 b (s*(ξ-τ)) ≠ 0 := by
    intro h; apply hξ; rw [h, map_zero, mul_zero]
  have h2 := hb2 (subset_tsupport _ h1)
  have h3 : |s*(ξ-τ)| ≤ R := abs_le.mpr h2
  rw [abs_mul, abs_of_pos hs] at h3
  show |ξ - τ| ≤ R/s
  rw [le_div_iff₀ hs]; linarith

/-- Horizontal packet expansion for `GenPacketFamily`: horizontal center `γ(c(ω))`,
radius `R`. -/
theorem k15f9_w05 (A σ c R : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (Ψ : SchwartzMap ℝ ℂ)
    (hΨ : tsupport (fourier1 Ψ) ⊆ Icc (-R) R) :
    ∃ C > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ),
    GenPacketFamily A σ c a P φ → ∀ r : Fin 3,
    ∃ ψ : ℤ → SquareTile → SchwartzMap Plane ℂ,
      (∀ n Q, Q.vertical ∈ P → Q.horizontal.k = Q.vertical.I.k →
        Adapted2 C Q (point (γ Q.vertical.omega.center) (lowerCenterS σ c Q.vertical)) (ψ n Q) ∧
        eLpNorm (ψ n Q) 2 volume ≤ ENNReal.ofReal C ∧
        tsupport (fourier2 (ψ n Q)) ⊆ {ξ | |ξ 0-(γ Q.vertical.omega.center)| ≤ R/Q.vertical.I.length ∧
          ξ 1 ∈ Q.vertical.lowerS σ c}) ∧
      ∀ g : Plane → ℂ, MemLp g 2 volume → ∀ᵐ x ∂volume, ∀ p ∈ P,
        ‖k15e1H γ Ψ φ g p x‖^2 ≤ 3*p.I.length *
          ∑' n : ℤ, (1+|n|:ℝ)^(-20:ℤ)*‖squareCoeff g (ψ n) (fiberSquare r x p)‖^2 := by
  obtain ⟨ρ, hρ, hρ1⟩ := w05_bump
  obtain ⟨hb1, hb2, hb3⟩ := k15f9_w04 R Ψ ρ hΨ hρ hρ1
  have hbs : ∀ n (r : ℕ), ContDiff ℝ r (translateFourierCoeff ρ Ψ n) :=
    fun n r ↦ w05_b_smooth Ψ ρ hρ n r
  have hbc : ∀ n, Continuous (translateFourierCoeff ρ Ψ n) := fun n ↦ (hbs n 0).continuous
  have hbd : ∀ n, ∀ a N : ℕ, ∃ K, ∀ u,
      ‖iteratedDeriv a (translateFourierCoeff ρ Ψ n) u‖ ≤ K * (1+|u|)^(-(N:ℤ)) := by
    intro n a N
    obtain ⟨C, -, hC⟩ := hb3 a N 0
    exact ⟨_, fun u ↦ hC n u⟩
  choose Kf hKf0 hKf using fun a : ℕ ↦ hb3 a 40 20
  set Kh := ∑ a ∈ Finset.range 41, Kf a with hKh
  have hKh0 : 0 ≤ Kh := Finset.sum_nonneg fun a _ ↦ (hKf0 a).le
  have hKa : ∀ a ≤ 40, Kf a ≤ Kh := fun a ha ↦
    Finset.single_le_sum (f := Kf) (fun i _ ↦ (hKf0 i).le) (Finset.mem_range.mpr (by omega))
  obtain ⟨C0, hC00, hC0⟩ := hb3 0 1 20
  obtain ⟨CΨ, hCΨ, hΨd⟩ := w05_sdecay Ψ
  have hcM : ∀ (n : ℤ) (s : ℝ), 0 < s →
      (s^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ)) * (1+|n|:ℝ)^(-((20:ℕ):ℤ)) = s^(-(1/2:ℝ)) := by
    intro n s hs
    simp only [Nat.cast_ofNat, Int.cast_abs]
    rw [mul_assoc, ← zpow_add₀ (by positivity), add_neg_cancel, zpow_zero, mul_one]
  have hcn0 : ∀ (n : ℤ) (s : ℝ), 0 < s → 0 ≤ s^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ) := fun n s hs ↦
    mul_nonneg (Real.rpow_nonneg hs.le _) (by positivity)
  refine ⟨2^40 * Kh * |A| + C0 * |A| * Real.pi + 1, by positivity, ?_⟩
  intro P φ hPF r
  obtain ⟨_, hA, hPφ⟩ := hPF
  have hCge1 : 2^40 * Kh * A ≤ 2^40 * Kh * |A| + C0 * |A| * Real.pi + 1 := by
    rw [abs_of_pos hA]
    have := mul_nonneg (mul_nonneg hC00.le hA.le) Real.pi_pos.le; linarith
  have hCge2 : C0 * A * Real.pi ≤ 2^40 * Kh * |A| + C0 * |A| * Real.pi + 1 := by
    rw [abs_of_pos hA]
    have : 0 ≤ 2^40 * Kh * A := by positivity
    linarith
  refine ⟨fun n Q ↦ w05_TS (w05_hS (translateFourierCoeff ρ Ψ n) (hbs n) (hbd n)
    Q.vertical.I.length (γ Q.vertical.omega.center) Q.horizontal.center
    (Q.vertical.I.length^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ)) (pow2_pos _)) (φ Q.vertical), ?_, ?_⟩
  · intro n Q hQ hk
    obtain ⟨hAd, hsupp⟩ := hPφ _ hQ
    have hs : 0 < Q.vertical.I.length := pow2_pos _
    refine ⟨?_, ?_, ?_⟩
    · intro r' hr' x
      have hcen : Q.square.center = point Q.horizontal.center Q.vertical.I.center := by
        simp only [Cube.center, point]
        congr 1
        funext i
        fin_cases i <;>
          simp [SquareTile.square, Cube.axis, Cell.center, Cell.left, Cell.length, hk]
      have hG : ∀ a ≤ 40, ∀ y, ‖iteratedDeriv a (fun y ↦
          ((Q.vertical.I.length^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ) : ℝ) : ℂ) *
            w05_G (translateFourierCoeff ρ Ψ n) Q.vertical.I.length Q.horizontal.center y) y‖ ≤
          Kh * Q.vertical.I.length^(-(1/2:ℝ) - a) *
            (1+|y-Q.horizontal.center|/Q.vertical.I.length)^(-40:ℤ) := by
        intro a ha y
        have hba : ∀ u, ‖iteratedDeriv a (translateFourierCoeff ρ Ψ n) u‖ ≤
            Kf a * (1+|n|:ℝ)^(-((20:ℕ):ℤ)) * (1+|u|)^(-40:ℤ) := by
          intro u; have := hKf a n u; simpa only [Nat.cast_ofNat] using this
        refine (w05_cG_bound _ (hbs n) _ _ hs _ (Kf a) _ (hcn0 n _ hs) a hba
          (hcM n _ hs) y).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKa a ha)
          (Real.rpow_nonneg hs.le _)) (zpow_nonneg (by
            have := div_nonneg (abs_nonneg (y - Q.horizontal.center)) hs.le; linarith) _)
      have key := w05_adapted (translateFourierCoeff ρ Ψ n) (hbs n) Q.vertical.I.length
        (γ Q.vertical.omega.center) Q.horizontal.center _ hs Kh hKh0 hG (φ Q.vertical)
        (fun r ↦ (φ Q.vertical).smooth r) (lowerCenterS σ c Q.vertical) Q.vertical.I.center A
        hA.le hAd r' hr' x
      rw [w05_point0, w05_point1]
      refine key.trans ?_
      rw [hcen]
      show _ ≤ _ * Q.vertical.I.length ^ _ *
        (1 + ‖x - point Q.horizontal.center Q.vertical.I.center‖ / Q.vertical.I.length) ^ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCge1
        (Real.rpow_nonneg hs.le _)) (zpow_nonneg (by
          have := div_nonneg (norm_nonneg (x - point Q.horizontal.center Q.vertical.I.center))
            hs.le; linarith) _)
    · show eLpNorm (w05_T (w05_h (translateFourierCoeff ρ Ψ n) Q.vertical.I.length (γ Q.vertical.omega.center)
        Q.horizontal.center (Q.vertical.I.length^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ)))
        (φ Q.vertical)) 2 volume ≤ _
      rw [w05_T_eLpNorm _ _ ?_ (φ Q.vertical).continuous]
      on_goal 2 => exact (w05_hS _ (hbs n) (hbd n) _ _ _ _ hs).continuous
      have hb' : ∀ u, ‖translateFourierCoeff ρ Ψ n u‖ ≤
          C0 * (1+|n|:ℝ)^(-((20:ℕ):ℤ)) * (1+|u|)^(-1:ℤ) := by
        intro u; have := hC0 n u; rw [iteratedDeriv_zero] at this
        simpa only [Nat.cast_one] using this
      have h1 := w05_h_L2 _ (hbc n) _ (by positivity) hb' Q.vertical.I.length (γ Q.vertical.omega.center)
        Q.horizontal.center _ hs (hcn0 n _ hs)
      rw [show ∀ X Y W : ℝ, X * (C0 * Y) * W = C0 * ((X * Y) * W) from fun _ _ _ ↦ by ring,
        hcM n _ hs, w05_rpow_sqrt _ hs] at h1
      have h2 := w05_phiL2 A hA _ _ _ hAd
      calc _ ≤ ENNReal.ofReal (C0 * Real.sqrt Real.pi) * ENNReal.ofReal (A * Real.sqrt Real.pi) :=
            mul_le_mul' h1 h2
        _ = ENNReal.ofReal (C0 * A * Real.pi) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show C0 * Real.sqrt Real.pi * (A * Real.sqrt Real.pi) =
              C0 * A * (Real.sqrt Real.pi * Real.sqrt Real.pi) by ring,
              Real.mul_self_sqrt Real.pi_pos.le]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hCge2
    · refine (w05_T_tsupport (w05_h (translateFourierCoeff ρ Ψ n) Q.vertical.I.length
        (γ Q.vertical.omega.center) Q.horizontal.center (Q.vertical.I.length^(-(1/2:ℝ)) * (1+|(n:ℝ)|)^(20:ℤ)))
        (φ Q.vertical)).trans ?_
      rintro ξ ⟨h0, h1⟩
      exact ⟨k15f9_h_tsupport R _ (hb2 n) _ _ _ _ hs h0, hsupp h1⟩
  · intro g hg
    refine ae_of_all _ (fun x p hp ↦ ?_)
    obtain ⟨hAd, -⟩ := hPφ p hp
    have hs : 0 < p.I.length := pow2_pos _
    have hφ2 : eLpNorm (φ p) 2 volume < ⊤ :=
      lt_of_le_of_lt (w05_phiL2 A hA _ _ _ hAd) ENNReal.ofReal_lt_top
    have hbB : ∀ (n : ℤ) u, ‖translateFourierCoeff ρ Ψ n u‖ ≤
        C0 * (1+|(n:ℝ)|)^(-20:ℤ) * (1+|u|)^(-1:ℤ) := by
      intro n u; have := hC0 n u; rw [iteratedDeriv_zero] at this
      simpa only [Nat.cast_one, Nat.cast_ofNat, Int.cast_abs] using this
    have := w05_expansion Ψ Ψ.continuous CΨ hCΨ hΨd _ hbc hb1 C0 hC00.le hbB (φ p)
      (φ p).continuous hφ2 p.I.length (γ p.omega.center) (cellAt r p.I.k x).center x hs
      (w05_cellAt r p.I.k x) g hg
    refine this.trans (le_of_eq ?_)
    congr 1
    refine tsum_congr fun n ↦ ?_
    congr 1
    simp only [Int.cast_abs]

/-! ## Single-mode fiber energy decomposition for the generalized square universe -/

/-- High-energy trees on slices (no universe hypothesis needed). -/
theorem k15f9_f01 (B : ℝ) (hB : 0 < B) : ∃ C > 0,
    ∀ (E : ℝ) (P : Finset SquareTile) (a : SquareTile → ℂ) (D : EnergyLevels),
    0 ≤ E → EnergyLevelsSpec P a E B D →
    ∀ (r : Fin 3) (J : ℤ),
      FiberCoverFor (highRemoved r (P.image SquareTile.vertical) D J) (C*(pow2 J)^(-2:ℤ)*E) := by
  refine ⟨B * 4 ^ 7, by positivity, ?_⟩
  intro E P a D hE hD r J
  obtain ⟨hlay, -, -, ⟨J0, hJ0⟩, htree, -, -, hcost, -, -⟩ := hD
  set P' := P.image SquareTile.vertical with hP'
  set Js := J0.filter (fun j ↦ J - 6 ≤ j) with hJs
  set idxF : Finset (Σ j : ℤ, Fin (D.forest j).n) := Js.sigma (fun _ ↦ Finset.univ) with hidxF
  set R : (Σ j : ℤ, Fin (D.forest j).n) → Cube 2 := fun s ↦ ((D.forest s.1).top s.2).R with hR
  set top : (Σ j : ℤ, Fin (D.forest j).n) → Top :=
    fun s ↦ ⟨(R s).axis 1, ((D.forest s.1).top s.2).freq⟩ with htop
  set slice : (Σ j : ℤ, Fin (D.forest j).n) → ℝ → Finset Tile :=
    fun s x ↦ P'.filter (fun p ↦ fiberSquare r x p ∈ (D.forest s.1).tiles s.2) with hslice
  set A : (Σ j : ℤ, Fin (D.forest j).n) → Set ℝ := fun s ↦ ((R s).axis 0).set with hA
  set tops : ℝ → List (Top × Finset Tile) := fun x ↦
    (idxF.toList.filter (fun s ↦ decide (x ∈ A s))).map (fun s ↦ (top s, slice s x)) with htops
  set F : ℝ → ℝ := fun x ↦ ∑ s ∈ idxF, (A s).indicator (fun _ ↦ (top s).I.length) x with hF
  have hcostF : ∀ x, coverCost (tops x) = F x := by
    intro x
    simp only [htops, hF]
    rw [f01_cost idxF.toList A top (fun s ↦ slice s x) x, Finset.sum_map_toList]
  have hAmeas : ∀ s, MeasurableSet (A s) := fun s ↦ measurableSet_Ico
  have hFmeas : Measurable F :=
    Finset.measurable_sum _ (fun s _ ↦ measurable_const.indicator (hAmeas s))
  have hFint : Integrable F := by
    refine integrable_finsetSum _ (fun s _ ↦ ?_)
    refine IntegrableOn.integrable_indicator ?_ (hAmeas s)
    exact integrableOn_const (by simp [hA, Cell.set, Real.volume_Ico]) (by simp)
  have hFval : ∫ x, F x = ∑ s ∈ idxF, (R s).vol := by
    simp only [hF]
    rw [integral_finsetSum _ (fun s _ ↦ (integrableOn_const (by simp [hA, Cell.set,
      Real.volume_Ico]) (by simp)).integrable_indicator (hAmeas s))]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    rw [integral_indicator_const _ (hAmeas s)]
    have hl := pow2_pos (R s).k
    simp only [hA, Cell.set, htop, Cube.axis, Cell.length, Cube.vol, Cube.side, smul_eq_mul]
    rw [Real.volume_real_Ico_of_le (by linarith)]
    ring
  refine ⟨tops, fun x ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- tree property
    intro t ht
    simp only [htops, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨s, ⟨-, -⟩, rfl⟩ := ht
    intro p hp
    simp only [hslice, Finset.mem_filter] at hp
    obtain ⟨hsub, hfreq⟩ := htree s.1 s.2 _ hp.2
    exact ⟨(f01_slice_geom r x p _ hsub).2, hfreq⟩
  · -- covering
    intro p hp
    simp only [highRemoved, Finset.mem_filter] at hp
    obtain ⟨hpP, j, hj, hjl⟩ := hp
    have hmem := hjl
    rw [(hlay j).2, SquareForest.members, Finset.mem_biUnion] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    have hjJ0 : j ∈ J0 := by
      by_contra hn
      rw [hJ0 j hn] at hjl
      simp at hjl
    obtain ⟨hsub, -⟩ := htree j i _ hi
    refine ⟨(top ⟨j, i⟩, slice ⟨j, i⟩ x), ?_, ?_⟩
    · simp only [htops, List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_toList]
      refine ⟨⟨j, i⟩, ⟨?_, (f01_slice_geom r x p _ hsub).1⟩, rfl⟩
      simp [hidxF, hJs, hjJ0]; omega
    · simp only [hslice, Finset.mem_filter]
      exact ⟨hpP, hi⟩
  · -- measurability of removal sets
    intro p
    have hset : {x | p ∈ removedBy (tops x)} =
        ⋃ s ∈ idxF, A s ∩ {x | p ∈ slice s x} := by
      ext x
      simp only [Set.mem_ofPred_eq, f01_mem_removedBy, htops, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Finset.mem_toList, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨t, ⟨s, ⟨hs, hx⟩, rfl⟩, hp⟩
        exact ⟨s, hs, hx, hp⟩
      · rintro ⟨s, hs, hx, hp⟩
        exact ⟨_, ⟨s, ⟨hs, hx⟩, rfl⟩, hp⟩
    rw [hset]
    refine Finset.measurableSet_biUnion _ (fun s _ ↦ (hAmeas s).inter ?_)
    have : {x | p ∈ slice s x} = (fun x : ℝ ↦
        ⌊x / pow2 p.I.k - (-1 : ℝ) ^ p.I.k * ((r : ℕ) : ℝ) / 3⌋) ⁻¹'
        {n : ℤ | p ∈ P' ∧ (⟨⟨p.I.k, n, r⟩, p⟩ : SquareTile) ∈ (D.forest s.1).tiles s.2} := by
      ext x
      simp only [hslice, Finset.mem_filter, Set.mem_ofPred_eq, Set.mem_preimage]
      rfl
    rw [this]
    exact f01_floor_meas _ ((measurable_id.div_const _).sub_const _) _
  · rw [show (fun x ↦ coverCost (tops x)) = F from funext hcostF]; exact hFmeas
  · rw [show (fun x ↦ coverCost (tops x)) = F from funext hcostF]; exact hFint
  · rw [show (fun x ↦ coverCost (tops x)) = F from funext hcostF, hFval, hidxF,
      Finset.sum_sigma]
    have h1 : ∑ j ∈ Js, ∑ i : Fin (D.forest j).n, (R ⟨j, i⟩).vol =
        ∑ j ∈ Js, (D.forest j).cost := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      simp [SquareForest.cost, hR]
    rw [h1]
    have h2 : ∑ j ∈ Js, (D.forest j).cost ≤ ∑ j ∈ Js, B * (pow2 j) ^ (-2 : ℤ) * E :=
      Finset.sum_le_sum (fun j _ ↦ hcost j)
    have h3 : ∑ j ∈ Js, B * (pow2 j) ^ (-2 : ℤ) * E =
        B * E * ∑ j ∈ Js, (pow2 j) ^ (-2 : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    have h4 := f01_geom Js (J - 6) (fun j hj ↦ (Finset.mem_filter.1 hj).2)
    have h5 : (pow2 (J - 6)) ^ (-2 : ℤ) = 4 ^ 6 * (pow2 J) ^ (-2 : ℤ) := by
      simp only [pow2]
      rw [← zpow_mul, ← zpow_mul, show (J - 6) * (-2) = 12 + J * (-2) by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have hBE : 0 ≤ B * E := mul_nonneg hB.le hE
    have hw : 0 ≤ (pow2 J) ^ (-2 : ℤ) := by have := pow2_pos J; positivity
    calc _ ≤ B * E * ∑ j ∈ Js, (pow2 j) ^ (-2 : ℤ) := h2.trans h3.le
      _ ≤ B * E * ((4 / 3) * (4 ^ 6 * (pow2 J) ^ (-2 : ℤ))) := by
          rw [← h5]; exact mul_le_mul_of_nonneg_left h4 hBE
      _ ≤ B * 4 ^ 7 * (pow2 J) ^ (-2 : ℤ) * E := by
          have : B * E * ((4 / 3) * (4 ^ 6 * (pow2 J) ^ (-2 : ℤ))) =
              (4 / 3 * 4 ^ 6) * (B * E * (pow2 J) ^ (-2 : ℤ)) := by ring
          rw [this]
          have : B * 4 ^ 7 * (pow2 J) ^ (-2 : ℤ) * E = 4 ^ 7 * (B * E * (pow2 J) ^ (-2 : ℤ)) := by
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hBE hw)

/-- The tree cost of stopping fibers (no universe hypothesis needed). -/
theorem k15f9_v05 (B : ℝ) (hB : 0 < B) : ∃ C > 0,
    ∀ (E : ℝ) (P : Finset SquareTile) (a : SquareTile → ℂ) (D : EnergyLevels) (J : ℤ),
    0 ≤ E → EnergyLevelsSpec P a E B D →
      FiberCoverFor (lowRemoved (P.image SquareTile.vertical) D a J) (C*(pow2 J)^(-2:ℤ)*E) := by
  set f : ℕ → ℝ := fun n ↦ (n:ℝ)^4 * (1/4:ℝ)^n with hf
  have hfs : Summable f := summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num)
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by positivity
  have hSm : 0 ≤ ∑' n, f n := tsum_nonneg hf0
  refine ⟨B * (∑' n, f n + 1), by positivity, ?_⟩
  intro E P a D J hE hD
  obtain ⟨hlay, -, -, ⟨J0, hJ0⟩, -, -, hgrid, hcost, -, hen⟩ := hD
  set P' := P.image SquareTile.vertical with hP'
  set th : ℕ → ℝ := fun n ↦ (pow2 J)^2/(8*(n:ℝ)^2) with hth
  have hthp : ∀ n : ℕ, 1 ≤ n → 0 < th n := by
    intro n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    have := pow2_pos J
    simp only [hth]; positivity
  set Ns : Finset ℕ := (J0.image (fun j ↦ (J-6-j).toNat)).filter (fun n ↦ 1 ≤ n) with hNs
  set idx : Finset (Σ n : ℕ, Fin (D.forest (J-6-n)).n) := Ns.sigma (fun _ ↦ Finset.univ)
    with hidx
  set stp : (Σ n : ℕ, Fin (D.forest (J-6-n)).n) → Set (Cube 2) := fun s ↦
    stoppingCubes (levelUnder D (J-6-s.1) s.2) ((D.forest (J-6-s.1)).top s.2).R
      (cubeWeight D a (J-6-s.1) s.2) (th s.1) with hstp
  set stf : (Σ n : ℕ, Fin (D.forest (J-6-n)).n) → Finset (Cube 2) := fun s ↦
    if h : (stp s).Finite then h.toFinset else ∅ with hstf
  set T := idx.sigma stf with hT
  set fr : (Σ s : (Σ n : ℕ, Fin (D.forest (J-6-n)).n), Cube 2) → ℝ :=
    fun t ↦ ((D.forest (J-6-t.1.1)).top t.1.2).freq with hfr
  set top : (Σ s : (Σ n : ℕ, Fin (D.forest (J-6-n)).n), Cube 2) → Top :=
    fun t ↦ ⟨t.2.axis 1, fr t⟩ with htop
  set tl : (Σ s : (Σ n : ℕ, Fin (D.forest (J-6-n)).n), Cube 2) → Finset Tile :=
    fun t ↦ P'.filter (fun p ↦ p.I.set ⊆ (t.2.axis 1).set ∧ fr t ∈ p.coarse.set) with htl
  set A : (Σ s : (Σ n : ℕ, Fin (D.forest (J-6-n)).n), Cube 2) → Set ℝ :=
    fun t ↦ (t.2.axis 0).set with hA
  set tops : ℝ → List (Top × Finset Tile) := fun x ↦
    (T.toList.filter (fun t ↦ decide (x ∈ A t))).map (fun t ↦ (top t, tl t)) with htops
  set F : ℝ → ℝ := fun x ↦ ∑ t ∈ T, (A t).indicator (fun _ ↦ (top t).I.length) x with hF
  have hcostF : ∀ x, coverCost (tops x) = F x := by
    intro x
    simp only [htops, hF]
    rw [f01_cost T.toList A top tl x, Finset.sum_map_toList]
  have hAmeas : ∀ t, MeasurableSet (A t) := fun t ↦ measurableSet_Ico
  have hFmeas : Measurable F :=
    Finset.measurable_sum _ (fun t _ ↦ measurable_const.indicator (hAmeas t))
  have hFint : Integrable F := by
    refine integrable_finsetSum _ (fun t _ ↦ ?_)
    refine IntegrableOn.integrable_indicator ?_ (hAmeas t)
    exact integrableOn_const (by simp [hA, Cell.set, Real.volume_Ico]) (by simp)
  have hFval : ∫ x, F x = ∑ t ∈ T, t.2.vol := by
    simp only [hF]
    rw [integral_finsetSum _ (fun t _ ↦ (integrableOn_const (by simp [hA, Cell.set,
      Real.volume_Ico]) (by simp)).integrable_indicator (hAmeas t))]
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    rw [integral_indicator_const _ (hAmeas t)]
    have hl := pow2_pos t.2.k
    simp only [hA, Cell.set, htop, Cube.axis, Cell.length, Cube.vol, Cube.side, smul_eq_mul]
    rw [Real.volume_real_Ico_of_le (by linarith)]
    ring
  -- stopping-cube data at each index
  have hV3 : ∀ s ∈ idx, 1 ≤ s.1 ∧ (stp s).Finite ∧ (stp s).PairwiseDisjoint Cube.set ∧
      volume (⋃ R ∈ stp s, R.set) ≤ ENNReal.ofReal ((th s.1)^(-2:ℤ) *
        (∫ x, (positiveSum (levelUnder D (J-6-s.1) s.2) (cubeWeight D a (J-6-s.1) s.2) x)^2)) := by
    intro s hs
    have hs1 : 1 ≤ s.1 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hs).1).2
    obtain ⟨h1, h2, -, h4⟩ := stopping_cubes_union_and_measure (by norm_num)
      (levelUnder D (J-6-s.1) s.2) ((D.forest (J-6-s.1)).top s.2).R
      (cubeWeight D a (J-6-s.1) s.2) (th s.1) (hthp _ hs1)
      (v05_LU_hg P D _ s.2 (hlay _).1 (hgrid _))
      (fun Q _ ↦ v05_cubeWeight_nonneg D a _ s.2 Q)
    exact ⟨hs1, h1, h2, h4⟩
  have hlevel : ∀ s ∈ idx, ∑ R ∈ stf s, R.vol ≤
      (th s.1)^(-2:ℤ) * ((Nat.factorial 2 : ℝ) * ((pow2 (J-6-s.1))^2)^2 *
        ((D.forest (J-6-s.1)).top s.2).R.vol) := by
    intro s hs
    obtain ⟨hs1, hfin, hdisj, hmeas⟩ := hV3 s hs
    set L := levelUnder D (J-6-s.1) s.2 with hL
    set w := cubeWeight D a (J-6-s.1) s.2 with hw
    set R0 := ((D.forest (J-6-s.1)).top s.2).R with hR0
    have hstf : stf s = hfin.toFinset := by simp only [hstf, dite_eq_left hfin]
    have hU : (⋃ R ∈ stp s, R.set) = ⋃ R ∈ hfin.toFinset, R.set := by
      ext z; simp [Set.Finite.mem_toFinset]
    rw [hU, measure_biUnion_finset (by rw [Set.Finite.coe_toFinset]; exact hdisj)
      (fun R _ ↦ Cube.measurableSet R)] at hmeas
    simp only [Cube.volume_set] at hmeas
    rw [← ENNReal.ofReal_sum_of_nonneg (fun R _ ↦ v05_vol_nonneg R)] at hmeas
    have hthn : 0 ≤ (th s.1)^(-2:ℤ) := by have := hthp _ hs1; positivity
    have hI0 : 0 ≤ ∫ x, (positiveSum L w x)^2 := integral_nonneg (fun _ ↦ sq_nonneg _)
    have h1 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hthn hI0)).1 hmeas
    rw [hstf]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hthn)
    have hg := v05_LU_hg P D _ s.2 (hlay _).1 (hgrid _)
    have hfilt : L.filter (fun Q ↦ Q.set ⊆ R0.set) = L :=
      Finset.filter_true_of_mem (fun Q hQ ↦ (hg Q hQ).2)
    have hV2 := positive_dyadic_factorial_moment L w ((pow2 (J-6-s.1))^2)
      (by have := pow2_pos (J-6-s.1); positivity)
      ⟨R0.grid, fun Q hQ ↦ (hg Q hQ).1⟩ (fun Q _ ↦ v05_cubeWeight_nonneg D a _ s.2 Q)
      (v05_packing D a _ s.2 (hen _)) R0 2
    rw [hfilt] at hV2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := R0.set) (fun z hz ↦ by
      rw [positiveSum_eq_zero_of_notMem L R0 w (fun Q hQ ↦ (hg Q hQ).2) z hz]; norm_num)]
    exact hV2
  refine ⟨tops, fun x ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [htops, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨s, -, rfl⟩ := ht
    intro p hp
    simp only [htl, Finset.mem_filter] at hp
    exact hp.2
  · intro p hp
    simp only [lowRemoved, Finset.mem_filter] at hp
    obtain ⟨hpP, n, hn, i, R, hR, hx, hI, hfrq⟩ := hp
    have hnJ : J - 6 - (n:ℤ) ∈ J0 := by
      by_contra hc
      have hemp := hJ0 _ hc
      have hLU : levelUnder D (J-6-n) i = ∅ := by simp [levelUnder, hemp]
      have := hR.2.2.1
      rw [hLU] at this
      simp [ancestorSum] at this
      exact absurd this (not_le.2 (hthp n hn))
    have hnN : n ∈ Ns := by
      simp only [hNs, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨_, hnJ, by omega⟩, hn⟩
    have hsI : (⟨n, i⟩ : Σ n : ℕ, Fin (D.forest (J-6-n)).n) ∈ idx := by
      simp [hidx, hnN]
    obtain ⟨-, hfin, -, -⟩ := hV3 _ hsI
    have hRs : R ∈ stf ⟨n, i⟩ := by
      simp only [hstf, dite_eq_left hfin, Set.Finite.mem_toFinset]; exact hR
    refine ⟨(top ⟨⟨n, i⟩, R⟩, tl ⟨⟨n, i⟩, R⟩), ?_, ?_⟩
    · simp only [htops, List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_toList]
      refine ⟨⟨⟨n, i⟩, R⟩, ⟨?_, hx⟩, rfl⟩
      simp only [hT, Finset.mem_sigma]; exact ⟨hsI, hRs⟩
    · simp only [htl, Finset.mem_filter]
      exact ⟨hpP, hI, hfrq⟩
  · intro p
    have hset : {x | p ∈ removedBy (tops x)} = ⋃ t ∈ T.filter (fun t ↦ p ∈ tl t), A t := by
      ext x
      simp only [Set.mem_ofPred_eq, f01_mem_removedBy, htops, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Finset.mem_toList, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨t, ⟨s, ⟨hs, hx⟩, rfl⟩, hp⟩
        exact ⟨s, ⟨hs, hp⟩, hx⟩
      · rintro ⟨s, ⟨hs, hp⟩, hx⟩
        exact ⟨_, ⟨s, ⟨hs, hx⟩, rfl⟩, hp⟩
    rw [hset]
    exact Finset.measurableSet_biUnion _ (fun t _ ↦ hAmeas t)
  · rw [show (fun x ↦ coverCost (tops x)) = F from funext hcostF]; exact hFmeas
  · rw [show (fun x ↦ coverCost (tops x)) = F from funext hcostF]; exact hFint
  · rw [show (fun x ↦ coverCost (tops x)) = F from funext hcostF, hFval, hT, Finset.sum_sigma]
    have hpw := pow2_pos J
    calc ∑ s ∈ idx, ∑ R ∈ stf s, R.vol
        ≤ ∑ s ∈ idx, (th s.1)^(-2:ℤ) * ((Nat.factorial 2 : ℝ) * ((pow2 (J-6-s.1))^2)^2 *
            ((D.forest (J-6-s.1)).top s.2).R.vol) := Finset.sum_le_sum hlevel
      _ = ∑ n ∈ Ns, (th n)^(-2:ℤ) * ((Nat.factorial 2 : ℝ) * ((pow2 (J-6-n))^2)^2) *
            (D.forest (J-6-n)).cost := by
          rw [hidx, Finset.sum_sigma]
          refine Finset.sum_congr rfl (fun n _ ↦ ?_)
          simp only [SquareForest.cost, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ ↦ by ring)
      _ ≤ ∑ n ∈ Ns, (th n)^(-2:ℤ) * ((Nat.factorial 2 : ℝ) * ((pow2 (J-6-n))^2)^2) *
            (B * (pow2 (J-6-n))^(-2:ℤ) * E) := by
          refine Finset.sum_le_sum (fun n hn ↦ mul_le_mul_of_nonneg_left (hcost _) ?_)
          have := hthp n (Finset.mem_filter.1 hn).2
          positivity
      _ = ∑ n ∈ Ns, B * E * (pow2 J)^(-2:ℤ) * (f n / 32) := by
          refine Finset.sum_congr rfl (fun n hn ↦ ?_)
          exact v05_arith B E J n (Finset.mem_filter.1 hn).2
      _ = B * E * (pow2 J)^(-2:ℤ) * ((∑ n ∈ Ns, f n) / 32) := by
          rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ B * E * (pow2 J)^(-2:ℤ) * ((∑' n, f n) / 32) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (hfs.sum_le_tsum _ (fun n _ ↦ hf0 n)) (by norm_num)
      _ ≤ B * (∑' n, f n + 1) * (pow2 J)^(-2:ℤ) * E := by
          have h0 : 0 ≤ B * E * (pow2 J)^(-2:ℤ) := by positivity
          have : B * (∑' n, f n + 1) * (pow2 J)^(-2:ℤ) * E =
              B * E * (pow2 J)^(-2:ℤ) * (∑' n, f n + 1) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) h0

/-- At most three tiles of a fixed scale contain a given point (for `ValidTileS`). -/
lemma k15f9_card3 (σ c ξ y : ℝ) (k : ℤ) (r0 s0 : Fin 3) (C : Finset Tile)
    (hC : ∀ p ∈ C, ValidTileS σ c p ∧ p.I.grid = r0 ∧ p.coarse.grid = s0 ∧ p.band = 0 ∧
      ξ ∈ p.omega.dilate 3 ∧ y ∈ p.I.set ∧ p.I.k = k) : C.card ≤ 3 := by
  have hinj : Set.InjOn (fun p : Tile ↦ p.omega.index) C := by
    intro p hp p' hp' he
    obtain ⟨hv, hg, hs, hb, -, hy, hk⟩ := hC p hp
    obtain ⟨hv', hg', hs', hb', -, hy', hk'⟩ := hC p' hp'
    have hI : p.I = p'.I := v06_cell_eq _ _ (hk.trans hk'.symm) (hg.trans hg'.symm) y hy hy'
    have hO : p.omega = p'.omega := by
      refine v06_cell_ext _ _ ?_ he ?_
      · rw [hv.2.1, hv'.2.1, hI]
      · rw [hv.2.2.1, hv'.2.2.1]
    have hc1 : p.omega.center ∈ p.coarse.set := by
      apply hv.2.2.2.2.2.1
      have hl : 0 < p.omega.length := pow2_pos _
      simp only [Cell.dilate, mem_Ico]
      constructor <;> linarith
    have hc2 : p.omega.center ∈ p'.coarse.set := by
      rw [hO]
      apply hv'.2.2.2.2.2.1
      have hl : 0 < p'.omega.length := pow2_pos _
      simp only [Cell.dilate, mem_Ico]
      constructor <;> linarith
    have hCo : p.coarse = p'.coarse := by
      refine v06_cell_eq _ _ ?_ (hs.trans hs'.symm) _ hc1 hc2
      rw [hv.2.2.2.2.1, hv'.2.2.2.2.1, hI]
    exact v06_tile_ext p p' hI hO hCo (hb.trans hb'.symm)
  rw [← Finset.card_image_of_injOn hinj]
  apply v06c_frequency_multiplicity 0 (-k) ξ 3
  intro n hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨hv, -, -, -, hξ, -, hk⟩ := hC p hp
  have : p.omega = Cell.mk (-k) p.omega.index 0 :=
    v06_cell_ext _ _ (by rw [hv.2.1, hk]) rfl hv.2.2.1
  rw [← this]
  simpa using hξ

/-- The remaining energy after removing stopping fibers, for `GenSquareUniverse`. -/
theorem k15f9_v06 (σ c E B : ℝ) (ag : Fin 3) (P : Finset SquareTile)
    (a : SquareTile → ℂ) (D : EnergyLevels) (J : ℤ) (r : Fin 3)
    (hP : GenSquareUniverse σ c ag P) (hD : EnergyLevelsSpec P a E B D) :
    ∀ x : ℝ, EnergyBound
      ((P.image SquareTile.vertical) \ (highRemoved r (P.image SquareTile.vertical) D J x ∪
        lowRemoved (P.image SquareTile.vertical) D a J x))
      (fiberCoeffs r P a x) (pow2 J) := by
  intro x
  unfold EnergyBound
  intro Jc ξ
  obtain ⟨hlay, -, hcov, ⟨J0, hJ0⟩, htree, -, hgrid, -, -, hen⟩ := hD
  obtain ⟨hU, -, -⟩ := hP
  set P' := P.image SquareTile.vertical with hP'
  have hvalid : ∀ p ∈ P', ValidTileS σ c p := hU.2.2.2.2.1
  obtain ⟨r0, s0, hrs⟩ := hU.2.2.2.2.2.1
  set Rem := P' \ (highRemoved r P' D J x ∪ lowRemoved P' D a J x) with hRem
  set S := Rem.filter (fun p ↦ p.I.set ⊆ Jc.set ∧ ξ ∈ p.omega.dilate 3) with hS
  set Qf : Tile → SquareTile := fun p ↦ fiberSquare r x p with hQf
  set w : Tile → ℝ := fun p ↦ if Qf p ∈ P then ‖a (Qf p)‖^2 else 0 with hw
  have hw0 : ∀ p, 0 ≤ w p := by
    intro p; simp only [hw]; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hnorm : ∀ p, ‖fiberCoeffs r P a x p‖^2 = p.I.length * w p := by
    intro p
    have hl : 0 ≤ p.I.length := (pow2_pos _).le
    simp only [fiberCoeffs, hw, hQf]
    split_ifs
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hl]
    · simp
  rw [Finset.sum_congr rfl (fun p _ ↦ hnorm p)]
  by_contra hcon
  push Not at hcon
  have hSI : ∀ p ∈ S, p.I.set ⊆ Jc.set := fun p hp ↦ (Finset.mem_filter.1 hp).2.1
  obtain ⟨y, -, hy⟩ := v06_exists_point S Jc w _ hSI hcon
  -- decomposition into levels
  set Ns : Finset ℕ := (J0.image (fun j ↦ (J-6-j).toNat)).filter (fun n ↦ 1 ≤ n) with hNs
  set G : ℕ → ℝ := fun n ↦
    ∑ p ∈ S.filter (fun p ↦ Qf p ∈ D.layer (J-6-n)), w p * ind p.I.set y with hG
  have hind0 : ∀ p : Tile, 0 ≤ ind p.I.set y := by
    intro p; unfold ind; split_ifs <;> norm_num
  have hdec : ∑ p ∈ S, w p * ind p.I.set y ≤ ∑ n ∈ Ns, G n := by
    have h1 : ∀ p ∈ S, w p * ind p.I.set y ≤ ∑ n ∈ Ns,
        (if Qf p ∈ D.layer (J-6-n) then w p * ind p.I.set y else 0) := by
      intro p hp
      have hnn : ∀ n ∈ Ns, 0 ≤ (if Qf p ∈ D.layer (J-6-n) then w p * ind p.I.set y else 0) := by
        intro n _; split_ifs
        · exact mul_nonneg (hw0 p) (hind0 p)
        · exact le_rfl
      by_cases hwp : w p = 0
      · have h0 : w p * ind p.I.set y = 0 := by rw [hwp, zero_mul]
        exact h0.trans_le (Finset.sum_nonneg hnn)
      · have hQP : Qf p ∈ P := by
          by_contra h; exact hwp (by simp only [hw]; rw [ite_eq_right h])
        have ha : a (Qf p) ≠ 0 := by
          intro h; exact hwp (by simp only [hw]; rw [ite_eq_left hQP, h]; simp)
        obtain ⟨j, hj⟩ := hcov _ hQP ha
        have hjJ0 : j ∈ J0 := by
          by_contra h; rw [hJ0 j h] at hj; simp at hj
        have hpR := (Finset.mem_filter.1 hp).1
        have hnh : p ∉ highRemoved r P' D J x := fun h ↦
          (Finset.mem_sdiff.1 hpR).2 (Finset.mem_union_left _ h)
        have hjlt : j < J - 6 := by
          by_contra hge
          push Not at hge
          exact hnh (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hpR).1, j, hge, hj⟩)
        have hnj : J - 6 - (((J-6-j).toNat : ℕ) : ℤ) = j := by omega
        have hnN : (J-6-j).toNat ∈ Ns :=
          Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, hjJ0, rfl⟩, by omega⟩
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hnN)
        simp only [hnj, hj, ite_true]
    calc ∑ p ∈ S, w p * ind p.I.set y
        ≤ ∑ p ∈ S, ∑ n ∈ Ns, (if Qf p ∈ D.layer (J-6-n) then w p * ind p.I.set y else 0) :=
          Finset.sum_le_sum h1
      _ = ∑ n ∈ Ns, ∑ p ∈ S, (if Qf p ∈ D.layer (J-6-n) then w p * ind p.I.set y else 0) :=
          Finset.sum_comm
      _ = ∑ n ∈ Ns, G n := by
          refine Finset.sum_congr rfl (fun n _ ↦ ?_)
          simp only [hG]; exact (Finset.sum_filter _ _).symm
  have hex : ∃ n ∈ Ns, (pow2 J)^2 / (2*(n:ℝ)^2) < G n := by
    by_contra hc
    push Not at hc
    have h1 : ∑ n ∈ Ns, G n ≤ ∑ n ∈ Ns, (pow2 J)^2/2 * (1/(n:ℝ)^2) :=
      Finset.sum_le_sum (fun n hn ↦ (hc n hn).trans (le_of_eq (by ring)))
    rw [← Finset.mul_sum] at h1
    have h2 := v06_inv_sq_fin Ns (fun n hn ↦ (Finset.mem_filter.1 hn).2)
    have h3 : (pow2 J)^2/2 * ∑ n ∈ Ns, 1/(n:ℝ)^2 ≤ (pow2 J)^2/2 * 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  obtain ⟨n, hnN, hGn⟩ := hex
  have hn1 : 1 ≤ n := (Finset.mem_filter.1 hnN).2
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  set j : ℤ := J - 6 - n with hj
  set θ : ℝ := (pow2 J)^2/(8*(n:ℝ)^2) with hθ
  have hθp : 0 < θ := by have := pow2_pos J; positivity
  set C := (S.filter (fun p ↦ Qf p ∈ D.layer j)).filter (fun p ↦ y ∈ p.I.set) with hC
  set v : Tile → ℝ := fun p ↦ ‖a (Qf p)‖^2 with hv
  have hGC : G n = ∑ p ∈ C, v p := by
    simp only [hG, hC]
    rw [Finset.sum_filter (s := S.filter (fun p ↦ Qf p ∈ D.layer j)) (p := fun p ↦ y ∈ p.I.set)]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    have hQP : Qf p ∈ P := (hlay j).1 (Finset.mem_filter.1 hp).2
    by_cases hyp : y ∈ p.I.set
    · simp only [ind, hyp, ite_true, hw, hv, ite_eq_left hQP, mul_one]
    · simp only [ind, hyp, ite_false, mul_zero]
  have hCsum : 4*θ < ∑ p ∈ C, v p := by
    rw [← hGC]
    have : 4*θ = (pow2 J)^2 / (2*(n:ℝ)^2) := by
      simp only [hθ]; field_simp; ring
    rw [this]; exact hGn
  have hCmem : ∀ p ∈ C, p ∈ Rem ∧ p.I.set ⊆ Jc.set ∧ ξ ∈ p.omega.dilate 3 ∧
      Qf p ∈ D.layer j ∧ y ∈ p.I.set := by
    intro p hp
    simp only [hC, hS, Finset.mem_filter] at hp
    exact ⟨hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2, hp.1.2, hp.2⟩
  have hCP' : ∀ p ∈ C, p ∈ P' := fun p hp ↦ (Finset.mem_sdiff.1 (hCmem p hp).1).1
  have hCne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h, Finset.sum_empty] at hCsum; linarith
  obtain ⟨p0, hp0C, hp0max⟩ := C.exists_max_image (fun p ↦ p.I.k) hCne
  obtain ⟨-, -, hξ0, hQ0L, -⟩ := hCmem p0 hp0C
  have hQ0mem : Qf p0 ∈ (D.forest j).members := (hlay j).2 ▸ hQ0L
  rw [SquareForest.members, Finset.mem_biUnion] at hQ0mem
  obtain ⟨i, -, hi⟩ := hQ0mem
  set q := (D.forest j).top i with hq
  obtain ⟨hQ0R, hq0c⟩ := htree j i _ hi
  have hpt : ∀ p, point x y ∈ (Qf p).square.set ↔ y ∈ p.I.set := by
    intro p
    rw [f01_point_mem, f01_axis0, f01_axis1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨f01_mem_cellAt _ _ _, h⟩⟩
  have hgr : ∀ p ∈ C, (Qf p).square.grid = q.R.grid := fun p hp ↦
    hgrid j i _ ((hlay j).1 (hCmem p hp).2.2.2.1)
  have hnest : ∀ p ∈ C, ∀ p' ∈ C, p.I.k ≤ p'.I.k →
      (Qf p).square.set ⊆ (Qf p').square.set := fun p hp p' hp' hk ↦
    Cube.nested_of_mem _ _ (by rw [hgr p hp, hgr p' hp']) hk _ ((hpt p).2 (hCmem p hp).2.2.2.2)
      ((hpt p').2 (hCmem p' hp').2.2.2.2)
  -- the fifteen largest scales
  set Clo := C.filter (fun p ↦ p.I.k + 15 ≤ p0.I.k) with hClo
  set Chi := C.filter (fun p ↦ ¬ (p.I.k + 15 ≤ p0.I.k)) with hChi
  have hsplit := Finset.sum_filter_add_sum_filter_not C (fun p ↦ p.I.k + 15 ≤ p0.I.k) v
  have hvle : ∀ p ∈ C, v p ≤ (pow2 j)^2 := fun p hp ↦
    v06_single _ a _ (hen j) _ (hCmem p hp).2.2.2.1
  have hcard : Chi.card ≤ 45 := by
    have hsub : Chi ⊆ (Finset.range 15).biUnion
        (fun m ↦ C.filter (fun p ↦ p.I.k = p0.I.k - m)) := by
      intro p hp
      obtain ⟨hpC, hk⟩ := Finset.mem_filter.1 hp
      have := hp0max p hpC
      rw [Finset.mem_biUnion]
      exact ⟨(p0.I.k - p.I.k).toNat, Finset.mem_range.2 (by omega),
        Finset.mem_filter.2 ⟨hpC, by omega⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le_card_mul _ _ 3 (fun m _ ↦ ?_)).trans (by simp)
    refine k15f9_card3 σ c ξ y (p0.I.k - m) r0 s0 _ (fun p hp ↦ ?_)
    obtain ⟨hpC, hk⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2, h3⟩ := hrs p (hCP' p hpC)
    exact ⟨hvalid p (hCP' p hpC), h1, h2, h3, (hCmem p hpC).2.2.1, (hCmem p hpC).2.2.2.2, hk⟩
  have hhi : ∑ p ∈ Chi, v p ≤ 45 * (pow2 j)^2 := by
    calc ∑ p ∈ Chi, v p ≤ Chi.card • (pow2 j)^2 :=
          Finset.sum_le_card_nsmul _ _ _ (fun p hp ↦ hvle p (Finset.mem_filter.1 hp).1)
      _ ≤ 45 * (pow2 j)^2 := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have h45 : 45 * (pow2 j)^2 ≤ 2*θ := by
    obtain ⟨-, h4⟩ := v06c_stopping_square_numerics
    have h5 := (h4 (pow2 J) n (pow2_pos J) hn1).1
    have heps : (2:ℝ)^(-(n:ℤ)) * pow2 J / 64 = pow2 j := by
      simp only [hj, pow2]
      rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
      norm_num; ring
    rw [heps] at h5
    exact h5
  have hlo : 2*θ < ∑ p ∈ Clo, v p := by linarith
  -- retained tiles belong to the tree below q
  have hfreq : ∀ p ∈ Clo, q.freq ∈ p.omega.dilate 7 := by
    intro p hp
    obtain ⟨hpC, hk⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, -, hξp, -, -⟩ := hCmem p hpC
    have hv1 := hvalid p (hCP' p hpC)
    have hv0 := hvalid p0 (hCP' p0 hp0C)
    have hξc : ξ ∈ p0.coarse.set := hv0.2.2.2.2.2.1 (v06_dil_sub _ hξ0)
    have hlen : p0.coarse.length ≤ p.omega.length / 2 := by
      show pow2 p0.coarse.k ≤ pow2 p.omega.k / 2
      rw [hv0.2.2.2.2.1, hv1.2.1]
      unfold pow2
      rw [show (2:ℝ)^(-p.I.k) / 2 = (2:ℝ)^(-p.I.k - 1) by
        rw [zpow_sub_one₀ (by norm_num)]; ring]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hL : 0 < p.omega.length := pow2_pos _
    change p0.coarse.left ≤ q.freq ∧ q.freq < p0.coarse.left + p0.coarse.length at hq0c
    simp only [Cell.set, mem_Ico] at hξc
    simp only [Cell.dilate, mem_Ico] at hξp ⊢
    constructor <;> linarith [hq0c.1, hq0c.2, hξc.1, hξc.2, hξp.1, hξp.2]
  have hLU : ∀ p ∈ Clo, (Qf p).square ∈ levelUnder D j i := by
    intro p hp
    have hpC := (Finset.mem_filter.1 hp).1
    simp only [levelUnder, Finset.mem_image, Finset.mem_filter]
    exact ⟨Qf p, ⟨(hCmem p hpC).2.2.2.1,
      (hnest p hpC p0 hp0C (hp0max p hpC)).trans hQ0R, hfreq p hp⟩, rfl⟩
  have hClone : Clo.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h, Finset.sum_empty] at hlo; linarith
  obtain ⟨ps, hpsC, hpsmin⟩ := Clo.exists_min_image (fun p ↦ p.I.k) hClone
  have hpsC' := (Finset.mem_filter.1 hpsC).1
  have hQsR : (Qf ps).square.set ⊆ q.R.set :=
    (hnest ps hpsC' p0 hp0C (hp0max ps hpsC')).trans hQ0R
  have hanc : θ ≤ ancestorSum (levelUnder D j i) (cubeWeight D a j i) (Qf ps).square := by
    have e1 := v06_sum_cube (D.layer j)
      ((levelUnder D j i).filter (fun K ↦ (Qf ps).square.set ⊆ K.set))
      (fun T ↦ q.freq ∈ T.vertical.omega.dilate 7) (fun T ↦ ‖a T‖^2) (fun _ ↦ 1)
    simp only [mul_one] at e1
    have e2 : ancestorSum (levelUnder D j i) (cubeWeight D a j i) (Qf ps).square =
        ∑ T ∈ (D.layer j).filter (fun T ↦ T.square ∈ (levelUnder D j i).filter
          (fun K ↦ (Qf ps).square.set ⊆ K.set) ∧ q.freq ∈ T.vertical.omega.dilate 7),
          ‖a T‖^2 := by
      unfold ancestorSum; rw [← e1]; rfl
    rw [e2]
    have e3 : ∑ p ∈ Clo, v p = ∑ T ∈ Clo.image Qf, ‖a T‖^2 := by
      rw [Finset.sum_image]
      intro p _ p' _ h
      exact congrArg SquareTile.vertical h
    have e4 : ∑ T ∈ Clo.image Qf, ‖a T‖^2 ≤ ∑ T ∈ (D.layer j).filter (fun T ↦ T.square ∈
        (levelUnder D j i).filter (fun K ↦ (Qf ps).square.set ⊆ K.set) ∧
          q.freq ∈ T.vertical.omega.dilate 7), ‖a T‖^2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
      intro T hT
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hT
      have hpC := (Finset.mem_filter.1 hp).1
      exact Finset.mem_filter.2 ⟨(hCmem p hpC).2.2.2.1,
        Finset.mem_filter.2 ⟨hLU p hp, hnest ps hpsC' p hpC (hpsmin p hp)⟩, hfreq p hp⟩
    linarith
  have hV3 := stopping_cubes_union_and_measure (by norm_num) (levelUnder D j i) q.R
    (cubeWeight D a j i) θ hθp (v06_LU_hg P D j i (hlay j).1 (hgrid j))
    (fun K _ ↦ v06_cubeWeight_nonneg D a j i K)
  have hz : point x y ∈ (Qf ps).square.set := (hpt ps).2 (hCmem ps hpsC').2.2.2.2
  have hzU : point x y ∈ ⋃ R ∈ stoppingCubes (levelUnder D j i) q.R (cubeWeight D a j i) θ,
      R.set := by
    rw [hV3.2.2.1]
    refine ⟨hQsR hz, hanc.trans ?_⟩
    unfold ancestorSum positiveSum
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun K _ ↦ ?_)
    by_cases h : (Qf ps).square.set ⊆ K.set
    · rw [ite_eq_left h, ite_eq_left (h hz)]
    · rw [ite_eq_right h]
      split_ifs
      · exact v06_cubeWeight_nonneg D a j i K
      · exact le_rfl
  simp only [Set.mem_iUnion, exists_prop] at hzU
  obtain ⟨R, hR, hzR⟩ := hzU
  have hQsRR : (Qf ps).square.set ⊆ R.set := by
    have hRg := hR.1
    have hQg : (Qf ps).square.grid = q.R.grid := hgr ps hpsC'
    rcases le_total (Qf ps).square.k R.k with hk | hk
    · exact Cube.nested_of_mem _ _ (by rw [hQg, hRg]) hk _ hz hzR
    · have hsub := Cube.nested_of_mem R (Qf ps).square (by rw [hQg, hRg]) hk _ hzR hz
      by_contra hns
      have := hR.2.2.2 (Qf ps).square hQg ⟨hsub, hns⟩ hQsR
      linarith
  have hlow : ps ∈ lowRemoved P' D a J x := by
    obtain ⟨hx0, hI1⟩ := f01_slice_geom r x ps R hQsRR
    have hvs := hvalid ps (hCP' ps hpsC')
    exact Finset.mem_filter.2 ⟨hCP' ps hpsC', n, hn1, i, R, hR, hx0, hI1,
      hvs.2.2.2.2.2.1 (hfreq ps hpsC)⟩
  exact (Finset.mem_sdiff.1 (hCmem ps hpsC').1).2 (Finset.mem_union_right _ hlow)

/-- The single-mode fiber energy decomposition for `GenSquareUniverse`. -/
theorem k15f9_f08 (B : ℝ) (hB : 0 < B) : ∃ C > 0,
    ∀ (σ c E : ℝ) (ag : Fin 3) (P : Finset SquareTile) (a : SquareTile → ℂ) (D : EnergyLevels) (r : Fin 3),
    0 ≤ E → GenSquareUniverse σ c ag P → EnergyLevelsSpec P a E B D →
    (∀ Q ∈ P, Q.horizontal.grid = r) → ∀ J : ℤ,
      FiberRemoval (P.image SquareTile.vertical) (fiberCoeffs r P a) (pow2 J)
        (C*(pow2 J)^(-2:ℤ)*E) := by
  obtain ⟨C1, hC1, hF1⟩ := k15f9_f01 B hB
  obtain ⟨C2, hC2, hV5⟩ := k15f9_v05 B hB
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro σ c E ag P a D r hE hP hD hr J
  obtain ⟨t1, h1cov, h1ms, h1m, h1i, h1le⟩ := hF1 E P a D hE hD r J
  obtain ⟨t2, h2cov, h2ms, h2m, h2i, h2le⟩ := hV5 E P a D J hE hD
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
  refine ⟨fun x ↦ t1 x ++ t2 x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcost]; exact h1m.add h2m
  · rw [hcost]; exact h1i.add h2i
  · intro x
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact (h1cov x).1 t ht
      · exact (h2cov x).1 t ht
    · intro p hp
      exact (f08_mem_removedBy p _).1 hp
  · intro p _
    have : {x | p ∈ removedBy (t1 x ++ t2 x)} =
        {x | p ∈ removedBy (t1 x)} ∪ {x | p ∈ removedBy (t2 x)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact hmem x p
    rw [this]; exact (h1ms p).union (h2ms p)
  · refine Filter.Eventually.of_forall (fun x ↦ ?_)
    refine f08_energyBound_mono ?_ (k15f9_v06 σ c E B ag P a D J r hP hD x)
    intro p hp
    rw [Finset.mem_sdiff] at hp ⊢
    refine ⟨hp.1, fun hp2 ↦ hp.2 ?_⟩
    rw [hmem]
    rcases Finset.mem_union.1 hp2 with h | h
    · obtain ⟨t, ht, hpt⟩ := (h1cov x).2 p h
      exact Or.inl ((f08_mem_removedBy p _).2 ⟨t, ht, hpt⟩)
    · obtain ⟨t, ht, hpt⟩ := (h2cov x).2 p h
      exact Or.inr ((f08_mem_removedBy p _).2 ⟨t, ht, hpt⟩)
  · simp only [f08_coverCost_append]
    rw [integral_add h1i h2i]
    have : (C1 + C2) * pow2 J ^ (-2:ℤ) * E =
        C1 * pow2 J ^ (-2:ℤ) * E + C2 * pow2 J ^ (-2:ℤ) * E := by ring
    rw [this]; exact add_le_add h1le h2le

/-- The horizontal coefficient fiber decomposition for the generalized class: horizontal
frequency `γ(c(ω_p))`, cutoff radius `2·20516` (twice the radius of `k15e1_identity`),
`GenPacketFamily`. -/
lemma k15e1_f09 (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ)
    (Ψ : SchwartzMap ℝ ℂ) (hΨ : tsupport (fourier1 Ψ) ⊆ Icc (-2 * 20516) (2 * 20516)) :
    ∃ C > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (g : Plane → ℂ) (e : ℝ),
    GenPacketFamily A σ c a P φ → MemLp g 2 volume → 0 < e →
    FiberRemoval P (fun x p ↦ k15e1H γ Ψ φ g p x) e (C * e ^ (-2:ℤ) * l2Sq g) := by
  have hΨ : tsupport (fourier1 Ψ) ⊆ Icc (-(2 * 20516)) (2 * 20516) := by
    rw [show -(2 * 20516 : ℝ) = -2 * 20516 by ring]; exact hΨ
  obtain ⟨CW, hCW, hW⟩ := k15f9_w05 A σ c (2 * 20516) a γ Ψ hΨ
  obtain ⟨CE, hCE, hE6⟩ := k13_e06 CW (2 * 20516) σ c a γ hγ
  obtain ⟨CF, hCF, hF8⟩ := k15f9_f08 CE hCE
  obtain ⟨CA, hCA, hA7⟩ := combine_packet_modes
  set S4 := ∑' n : ℤ, (1+|n| : ℝ)^(-4:ℤ) with hS4def
  have hS4 : 0 ≤ S4 := tsum_nonneg fun n ↦ zpow_nonneg (by
    have : (0:ℝ) ≤ ((|n|:ℤ):ℝ) := by exact_mod_cast abs_nonneg n
    linarith) _
  set cs : ℝ := 1/(3*S4+1) with hcsdef
  have hcs : 0 < cs := by positivity
  have hcS : 3*cs^2*S4 ≤ 1 := by
    have h1 : 0 < 3*S4+1 := by linarith
    rw [show 3*cs^2*S4 = (3*S4)/((3*S4+1)^2) by rw [hcsdef]; field_simp]
    rw [div_le_one (by positivity)]
    nlinarith
  refine ⟨6*(CA*cs^(-2:ℤ)*CF), by positivity, ?_⟩
  intro P φ g e hfam hg he
  set r : Fin 3 := 0 with hrdef
  obtain ⟨ψ, hψ, hψg⟩ := hW P φ hfam r
  have hU : GenUniverse σ c a P := hfam.1
  have hE0 : 0 ≤ l2Sq g := e05_l2Sq_nonneg g
  set G : Set ℝ := {x | ∀ p ∈ P, ‖k15e1H γ Ψ φ g p x‖^2 ≤ 3*p.I.length *
      ∑' n : ℤ, (1+|n|:ℝ)^(-20:ℤ)*‖squareCoeff g (ψ n) (fiberSquare r x p)‖^2} with hGdef
  have hG : ∀ᵐ x ∂volume, x ∈ G := hψg g hg
  set ix : Tile → ℝ → ℤ := fun p x ↦ (cellAt r p.I.k x).index with hixdef
  set X : ℕ → Set ℝ := fun M ↦ {x | ∀ p ∈ P, |ix p x| ≤ (M:ℤ)} with hXdef
  set Psq : ℕ → Finset SquareTile := fun M ↦
    (P ×ˢ Finset.Icc (-(M:ℤ)) M).image
      (fun pi ↦ (⟨⟨pi.1.I.k, pi.2, r⟩, pi.1⟩ : SquareTile)) with hPsqdef
  have hfib : ∀ M x p, p ∈ P → x ∈ X M → fiberSquare r x p ∈ Psq M := by
    intro M x p hp hx
    exact Finset.mem_image.2 ⟨(p, ix p x),
      Finset.mem_product.2 ⟨hp, Finset.mem_Icc.2 (abs_le.1 (hx p hp))⟩, rfl⟩
  have hPsqv : ∀ M, ∀ Q ∈ Psq M, Q.vertical ∈ P ∧ Q.horizontal.k = Q.vertical.I.k ∧
      Q.horizontal.grid = r := by
    intro M Q hQ
    obtain ⟨pi, hpi, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨(Finset.mem_product.1 hpi).1, rfl, rfl⟩
  have himg : ∀ M, (Psq M).image SquareTile.vertical = P := by
    intro M
    ext p
    constructor
    · intro hp
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hp
      exact (hPsqv M Q hQ).1
    · intro hp
      refine Finset.mem_image.2 ⟨⟨⟨p.I.k, 0, r⟩, p⟩, Finset.mem_image.2 ⟨(p, 0),
        Finset.mem_product.2 ⟨hp, Finset.mem_Icc.2 ⟨by simp, by simp⟩⟩, rfl⟩, rfl⟩
  have hixm : ∀ p, Measurable (ix p) := by
    intro p
    show Measurable (fun x : ℝ ↦
      ⌊x / pow2 p.I.k - (-1 : ℝ) ^ p.I.k * ((r : ℕ) : ℝ) / 3⌋)
    have hfl : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun z ↦ by
      rw [Int.preimage_floor_singleton]; exact measurableSet_Ico
    exact hfl.comp (by fun_prop)
  have hXm : ∀ M, MeasurableSet (X M) := by
    intro M
    have : X M = ⋂ p ∈ P, ix p ⁻¹' {z : ℤ | |z| ≤ (M:ℤ)} := by
      ext x; simp [hXdef]
    rw [this]
    exact MeasurableSet.biInter P.countable_toSet
      (fun p _ ↦ hixm p MeasurableSet.of_discrete)
  have hXmono : Monotone X := by
    intro M N h x hx p hp
    exact (hx p hp).trans (by exact_mod_cast h)
  have hXcov : ∀ x, ∃ M, x ∈ X M := by
    intro x
    refine ⟨∑ p ∈ P, (ix p x).natAbs, fun p hp ↦ ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun p ↦ (ix p x).natAbs)
      (fun _ _ ↦ Nat.zero_le _) hp
  -- dyadic thresholds
  have hJ : ∀ n : ℤ, ∃ j : ℤ, cs*(1+|n|:ℝ)^8*e/2 < pow2 j ∧ pow2 j ≤ cs*(1+|n|:ℝ)^8*e := by
    intro n
    have hpos : 0 < cs*(1+|n|:ℝ)^8*e := by
      have : (0:ℝ) ≤ ((|n|:ℤ):ℝ) := by exact_mod_cast abs_nonneg n
      have : (0:ℝ) < 1 + ((|n|:ℤ):ℝ) := by linarith
      positivity
    obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow hpos (one_lt_two : (1:ℝ) < 2)
    refine ⟨j, ?_, hj1⟩
    unfold pow2
    rw [zpow_add_one₀ two_ne_zero] at hj2
    linarith
  choose J hJ using hJ
  set en : ℤ → ℝ := fun n ↦ pow2 (J n) with hendef
  -- modes, truncated to the finite square universes
  set am : ℕ → ℤ → ℝ → Tile → ℂ := fun M n x p ↦
    if fiberSquare r x p ∈ Psq M then squareCoeff g (ψ n) (fiberSquare r x p) else 0
    with hadef
  set b : ℕ → ℝ → Tile → ℂ := fun M x p ↦
    if x ∈ G ∧ x ∈ X M then k15e1H γ Ψ φ g p x else 0 with hbdef
  have hFR : ∀ M n, FiberRemoval P (fun x p ↦ (Real.sqrt p.I.length : ℂ) * am M n x p)
      (en n) (CF*(en n)^(-2:ℤ)*l2Sq g) := by
    intro M n
    have hSU : GenSquareUniverse σ c a (Psq M) :=
      ⟨by rw [himg]; exact hU, fun Q hQ ↦ (hPsqv M Q hQ).2.1, ⟨r, fun Q hQ ↦ (hPsqv M Q hQ).2.2⟩⟩
    have hSPF : GenSquarePacketFamily CW (2 * 20516) σ c a γ (Psq M) (ψ n) := by
      refine ⟨hSU, hCW, fun Q hQ ↦ ?_⟩
      have h := hψ n Q (hPsqv M Q hQ).1 (hPsqv M Q hQ).2.1
      exact ⟨h.1, h.2.2⟩
    obtain ⟨D, hD⟩ := hE6 (Psq M) (ψ n) g hSPF hg
    have h8 := hF8 σ c (l2Sq g) a (Psq M) (squareCoeff g (ψ n)) D r hE0 hSU hD
      (fun Q hQ ↦ (hPsqv M Q hQ).2.2) (J n)
    rw [himg] at h8
    have hco : (fun x p ↦ (Real.sqrt p.I.length : ℂ) * am M n x p) =
        fiberCoeffs r (Psq M) (squareCoeff g (ψ n)) := by
      funext x p
      simp only [hadef, fiberCoeffs]
      split_ifs <;> simp
    rw [hco]
    exact h8
  have hb : ∀ M x p, p ∈ P → ‖b M x p‖^2 ≤
      3*p.I.length*(∑' n : ℤ, (1+|n|:ℝ)^(-20:ℤ)*‖am M n x p‖^2) := by
    intro M x p hp
    by_cases h : x ∈ G ∧ x ∈ X M
    · have ha : ∀ n, am M n x p = squareCoeff g (ψ n) (fiberSquare r x p) :=
        fun n ↦ ite_eq_left (hfib M x p hp h.2)
      simp only [hbdef, ite_eq_left h, ha]
      exact h.1 p hp
    · simp only [hbdef, ite_eq_right h, norm_zero]
      rw [zero_pow two_ne_zero]
      refine mul_nonneg (by unfold Cell.length pow2; positivity)
        (tsum_nonneg fun n ↦ mul_nonneg (zpow_nonneg ?_ _) (by positivity))
      have : (0:ℝ) ≤ ((|n|:ℤ):ℝ) := by exact_mod_cast abs_nonneg n
      linarith
  have hA : ∀ M, FiberRemoval P (b M) e (CA*cs^(-2:ℤ)*CF*e^(-2:ℤ)*l2Sq g) := fun M ↦
    hA7 P (am M) (b M) e CF (l2Sq g) cs en he hCF hE0 hcs hcS hJ (hb M) (hFR M)
  choose T hTm hTi hTcov hTms hTae hTle using hA
  have hK : 0 ≤ CA*cs^(-2:ℤ)*CF*e^(-2:ℤ)*l2Sq g := by positivity
  have hTae' : ∀ M, ∀ᵐ x ∂volume, x ∈ X M →
      EnergyBound (P \ removedBy (T M x)) ((fun x p ↦ k15e1H γ Ψ φ g p x) x) e := by
    intro M
    filter_upwards [hTae M, hG] with x hx hxG hxX
    have : b M x = fun p ↦ k15e1H γ Ψ φ g p x := funext fun p ↦ ite_eq_left ⟨hxG, hxX⟩
    rw [this] at hx
    exact hx
  have hfin := f09_exhaust P (fun x p ↦ k15e1H γ Ψ φ g p x) e _ hK X hXm hXmono hXcov
    T hTm hTi hTcov hTms hTae' hTle
  have heq : 6 * (CA*cs^(-2:ℤ)*CF*e^(-2:ℤ)*l2Sq g) =
      6*(CA*cs^(-2:ℤ)*CF)*e^(-2:ℤ)*l2Sq g := by ring
  rwa [heq] at hfin

lemma k15e1_Psi : ∃ Ψ : SchwartzMap ℝ ℂ,
    tsupport (fourier1 Ψ) ⊆ Icc (-2 * 20516) (2 * 20516) ∧
    ∀ ξ ∈ Icc (-20516:ℝ) 20516, fourier1 Ψ ξ = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨20516, 30000, by norm_num, by norm_num⟩
  set θ : ℝ → ℂ := fun u ↦ ((b u : ℝ) : ℂ) with hθdef
  have hcs : HasCompactSupport θ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  set θs : SchwartzMap ℝ ℂ := hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hθs : (θs : ℝ → ℂ) = θ := rfl
  set g : SchwartzMap ℝ ℂ := 𝓕⁻ θs
  have e : fourier1 (⇑g) = θ := by
    ext ξ
    rw [l03_fourier1_eq, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, hθs]
  refine ⟨g, ?_, ?_⟩
  · rw [e]
    refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
    rw [b.tsupport_eq]
    intro u hu
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu
    have : b.rOut = 30000 := rfl
    rw [this, abs_le] at hu
    constructor <;> linarith [hu.1, hu.2]
  · intro ξ hξ
    rw [e]
    have : b ξ = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by have := hξ.1; show -(20516:ℝ) ≤ ξ; linarith, hξ.2⟩
    simp [θ, this]

lemma k15e1_tile3 (σ c : ℝ) (p : Tile) (hσ : σ = 1 ∨ σ = -1) (hp : ValidTileS σ c p)
    (hc : 512 ≤ c) (hc' : c < 2048) : p.omega.dilate 3 ⊆ Icc (1/2 : ℝ) 5 := by
  obtain ⟨hLpos, hLsmall, -, -, hl1, hl4, -, -⟩ := k08_tile σ c p hσ hp hc hc'
  intro ξ hξ
  simp only [Cell.dilate, Cell.center, mem_Ico] at hξ
  constructor <;> linarith [hξ.1, hξ.2]

lemma k15e1_dense (l r : ℝ) (F : ℝ → ℝ) (hF : Continuous F) (U : ℝ)
    (hq : ∀ q : ℚ, (q : ℝ) ∈ Ico l r → F q ≤ U) : ∀ ξ ∈ Ico l r, F ξ ≤ U := by
  intro ξ hξ
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ t in 𝓝 ξ, U < F t := hF.continuousAt.eventually (lt_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (show ξ < ξ + ε by linarith) hξ.2)
  have hqm : (q:ℝ) ∈ Ico l r := ⟨hξ.1.trans hq1.le, lt_of_lt_of_le hq2 (min_le_right _ _)⟩
  have hd : dist (q:ℝ) ξ < ε := by
    rw [Real.dist_eq, abs_lt]
    have := lt_of_lt_of_le hq2 (min_le_left _ _)
    constructor <;> linarith
  exact absurd (hq q hqm) (not_le.2 (hball hd))

lemma k15e1_overlap (σ c : ℝ) (γ : ℝ → ℝ) (T : Finset Cell) (f : SchwartzMap Plane ℂ)
    (hT : ∀ ω ∈ T, ω.grid = 0) (hTm : ∀ ω ∈ T, MeasurableSet (whitneyGen σ c γ ω 51 62000)) :
    ∑ ω ∈ T, ∫⁻ ζ, ‖(whitneyGen σ c γ ω 51 62000).indicator (fun _ ↦ (1:ℂ)) ζ *
        (Lp.fourierTransformₗᵢ Plane ℂ (asL2 (f : Plane → ℂ))) ζ‖ₑ ^ 2 ≤
      ((11 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (l2Sq (f : Plane → ℂ)) := by
  set N : ℕ := 11
  set H := Lp.fourierTransformₗᵢ Plane ℂ (asL2 (f : Plane → ℂ))
  set g : Plane → ℝ≥0∞ := fun ζ ↦ ‖H ζ‖ₑ ^ 2
  have hg : Measurable g := (Lp.stronglyMeasurable H).measurable.enorm.pow_const 2
  have e1 : ∀ ω ζ, ‖(whitneyGen σ c γ ω 51 62000).indicator (fun _ ↦ (1:ℂ)) ζ * H ζ‖ₑ ^ 2 =
      (whitneyGen σ c γ ω 51 62000).indicator g ζ := by
    intro ω ζ
    by_cases h : ζ ∈ whitneyGen σ c γ ω 51 62000
    · simp [Set.indicator_of_mem h, g]
    · simp [Set.indicator_of_notMem h]
  simp_rw [e1]
  rw [← lintegral_finsetSum _ (fun ω hω ↦ hg.indicator (hTm ω hω))]
  have hpt : ∀ ζ, ∑ ω ∈ T, (whitneyGen σ c γ ω 51 62000).indicator g ζ ≤ N * g ζ := by
    intro ζ
    have hcard : (T.filter (fun ω ↦ ζ ∈ whitneyGen σ c γ ω 51 62000)).card ≤ N :=
      w02_card _ (ζ 1) (σ * c) (ζ 0 - γ (ζ 1)) 51 62000 10 (by norm_num)
        (by norm_num [pow2]) (fun ω hω ↦ hT ω (Finset.mem_filter.mp hω).1)
        (fun ω hω ↦ (Finset.mem_filter.mp hω).2.1) (fun ω hω ↦ (Finset.mem_filter.mp hω).2.2)
    calc ∑ ω ∈ T, (whitneyGen σ c γ ω 51 62000).indicator g ζ
        = ∑ ω ∈ T.filter (fun ω ↦ ζ ∈ whitneyGen σ c γ ω 51 62000), g ζ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases h : ζ ∈ whitneyGen σ c γ ω 51 62000
          · simp [h]
          · simp [h]
      _ = (T.filter (fun ω ↦ ζ ∈ whitneyGen σ c γ ω 51 62000)).card * g ζ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * g ζ := by gcongr
  calc ∫⁻ ζ, ∑ ω ∈ T, (whitneyGen σ c γ ω 51 62000).indicator g ζ ≤ ∫⁻ ζ, N * g ζ :=
        lintegral_mono hpt
    _ = N * ∫⁻ ζ, g ζ := lintegral_const_mul _ hg
    _ = N * ENNReal.ofReal (l2Sq (f : Plane → ℂ)) := by
        congr 1
        simp only [g]
        rw [s04_Lp_lintegral, LinearIsometryEquiv.norm_map, s04_asL2_sq]

lemma k15e1_G_memLp (γ : ℝ → ℝ) (f : SchwartzMap Plane ℂ) : MemLp (k15e1G γ f) 2 volume :=
  Lp.memLp _

lemma k15e1_G_l2 (σ : ℝ) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ) (f : SchwartzMap Plane ℂ) :
    l2Sq (k15e1G γ f) ≤ l2Sq f := by
  unfold k15e1G
  rw [s04_l2Sq_Lp, ← s04_asL2_sq]
  have h := s04_mult_le _ (measurable_const.indicator (k08_S_meas σ γ hγ))
    (fun ζ ↦ w08_ind_bound _ ζ) (asL2 (f : Plane → ℂ))
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma k15e1_combine (P : Finset Tile) (b : ℝ → ℝ → Tile → ℂ) (u1 u2 u3 u4 : ℝ → Tile → ℂ)
    (e B1 B2 B3 B4 : ℝ) (he : 0 ≤ e)
    (h1 : FiberRemoval P u1 e B1) (h2 : FiberRemoval P u2 e B2)
    (h3 : FiberRemoval P u3 e B3) (h4 : FiberRemoval P u4 e B4)
    (hpt : ∀ᵐ x ∂volume, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
      ‖b x ξ p‖ ≤ ‖u1 x p‖ + 2 * ‖u2 x p‖ + 2 * ‖u3 x p‖ + ‖u4 x p‖) :
    ∃ tops : ℝ → List (Top × Finset Tile), k15eCover tops (B1+B2+B3+B4) ∧
      ∀ᵐ x ∂volume, k15eEnergy (P \ removedBy (tops x)) (b x) (6*e) := by
  obtain ⟨t1, m1, i1, c1, s1, b1, e1⟩ := h1
  obtain ⟨t2, m2, i2, c2, s2, b2, e2⟩ := h2
  obtain ⟨t3, m3, i3, c3, s3, b3, e3⟩ := h3
  obtain ⟨t4, m4, i4, c4, s4, b4, e4⟩ := h4
  let tops : ℝ → List (Top × Finset Tile) := fun x ↦ s04_restrict P (t1 x ++ t2 x ++ t3 x ++ t4 x)
  have hcost : ∀ x, coverCost (tops x) =
      coverCost (t1 x) + coverCost (t2 x) + coverCost (t3 x) + coverCost (t4 x) := by
    intro x
    simp only [tops, s04_cost_restrict, s04_cost_append]
  have hmem : ∀ x p, p ∈ removedBy (tops x) ↔ p ∈ P ∧ (p ∈ removedBy (t1 x) ∨
      p ∈ removedBy (t2 x) ∨ p ∈ removedBy (t3 x) ∨ p ∈ removedBy (t4 x)) := by
    intro x p
    show p ∈ removedBy (s04_restrict P _) ↔ _
    rw [s04_mem_restrict, s04_mem_removedBy, s04_mem_removedBy, s04_mem_removedBy,
      s04_mem_removedBy, s04_mem_removedBy]
    simp only [List.mem_append]
    constructor
    · rintro ⟨hP, t, (((ht | ht) | ht) | ht), hp⟩
      · exact ⟨hP, Or.inl ⟨t, ht, hp⟩⟩
      · exact ⟨hP, Or.inr (Or.inl ⟨t, ht, hp⟩)⟩
      · exact ⟨hP, Or.inr (Or.inr (Or.inl ⟨t, ht, hp⟩))⟩
      · exact ⟨hP, Or.inr (Or.inr (Or.inr ⟨t, ht, hp⟩))⟩
    · rintro ⟨hP, (⟨t, ht, hp⟩ | ⟨t, ht, hp⟩ | ⟨t, ht, hp⟩ | ⟨t, ht, hp⟩)⟩
      · exact ⟨hP, t, Or.inl (Or.inl (Or.inl ht)), hp⟩
      · exact ⟨hP, t, Or.inl (Or.inl (Or.inr ht)), hp⟩
      · exact ⟨hP, t, Or.inl (Or.inr ht), hp⟩
      · exact ⟨hP, t, Or.inr ht, hp⟩
  have hsub : ∀ x, ∀ (R : List (Top × Finset Tile)), (∀ p ∈ P, p ∈ removedBy R →
      p ∈ removedBy (tops x)) → P \ removedBy (tops x) ⊆ P \ removedBy R := by
    intro x R hR p hp
    rw [Finset.mem_sdiff] at hp ⊢
    exact ⟨hp.1, fun h ↦ hp.2 (hR p hp.1 h)⟩
  refine ⟨tops, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [s04_treeCover_iff]
    refine s04_tree_restrict P _ ?_
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with ((ht | ht) | ht) | ht
    · exact (c1 x).1 t ht
    · exact (c2 x).1 t ht
    · exact (c3 x).1 t ht
    · exact (c4 x).1 t ht
  · intro p
    by_cases hP : p ∈ P
    · have : {x | p ∈ removedBy (tops x)} = {x | p ∈ removedBy (t1 x)} ∪
          ({x | p ∈ removedBy (t2 x)} ∪ ({x | p ∈ removedBy (t3 x)} ∪
            {x | p ∈ removedBy (t4 x)})) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, hmem, hP, true_and]
      rw [this]
      exact (s1 p hP).union ((s2 p hP).union ((s3 p hP).union (s4 p hP)))
    · have : {x | p ∈ removedBy (tops x)} = ∅ := by
        ext x; simp [hmem, hP]
      rw [this]; exact MeasurableSet.empty
  · simp only [hcost]
    exact ((m1.add m2).add m3).add m4
  · simp only [hcost]
    exact ((i1.add i2).add i3).add i4
  · simp only [hcost]
    have j1 := integral_add ((i1.add i2).add i3) i4
    have j2 := integral_add (i1.add i2) i3
    have j3 := integral_add i1 i2
    simp only [Pi.add_apply] at j1 j2 j3
    rw [j1, j2, j3]
    linarith
  · filter_upwards [b1, b2, b3, b4, hpt] with x hb1 hb2 hb3 hb4 hx
    intro J ξ
    set S := (P \ removedBy (tops x)).filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3)
    have hL : 0 ≤ J.length := (zpow_pos (by norm_num) _).le
    have hS : ∀ (u : ℝ → Tile → ℂ) (R : List (Top × Finset Tile)),
        (∀ p ∈ P, p ∈ removedBy R → p ∈ removedBy (tops x)) →
        EnergyBound (P \ removedBy R) (u x) e → ∑ p ∈ S, ‖u x p‖ ^ 2 ≤ e ^ 2 * J.length := by
      intro u R hR hE
      exact (s04_energy_mono _ _ (hsub x R hR) (u x) J ξ).trans (hE J ξ)
    have q1 := hS u1 (t1 x) (fun p hP h ↦ (hmem x p).2 ⟨hP, Or.inl h⟩) hb1
    have q2 := hS u2 (t2 x) (fun p hP h ↦ (hmem x p).2 ⟨hP, Or.inr (Or.inl h)⟩) hb2
    have q3 := hS u3 (t3 x) (fun p hP h ↦ (hmem x p).2 ⟨hP, Or.inr (Or.inr (Or.inl h))⟩) hb3
    have q4 := hS u4 (t4 x) (fun p hP h ↦ (hmem x p).2 ⟨hP, Or.inr (Or.inr (Or.inr h))⟩) hb4
    have q2' : ∑ p ∈ S, (2 * ‖u2 x p‖) ^ 2 ≤ (2 * e) ^ 2 * J.length := by
      simp only [mul_pow, ← Finset.mul_sum]; nlinarith
    have q3' : ∑ p ∈ S, (2 * ‖u3 x p‖) ^ 2 ≤ (2 * e) ^ 2 * J.length := by
      simp only [mul_pow, ← Finset.mul_sum]; nlinarith
    have m12 := s04_minkowski S _ _ e (2*e) _ he (by positivity) hL q1 q2'
    have m123 := s04_minkowski S _ _ (e + 2*e) (2*e) _ (by positivity) (by positivity) hL m12 q3'
    have m1234 := s04_minkowski S _ _ (e + 2*e + 2*e) e _ (by positivity) he hL m123 q4
    refine le_trans (Finset.sum_le_sum fun p hp ↦ ?_) (le_of_le_of_eq m1234 (by ring))
    have hp' := Finset.mem_filter.1 hp
    have hpP : p ∈ P := (Finset.mem_sdiff.1 hp'.1).1
    have hb := hx p hpP ξ hp'.2.2
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

/-! ### Slices of L² functions on the plane -/

lemma k15e1_slice_removal (A σ c : ℝ) (a : Fin 3) : ∃ C > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (G : Plane → ℂ) (e : ℝ), GenPacketFamily A σ c a P φ → MemLp G 2 volume → 0 < e →
    FiberRemoval P (fun x p ↦ coeff (fun y ↦ G (point x y)) (φ p)) e (C*e^(-2:ℤ)*l2Sq G) := by
  obtain ⟨C, hC, hE⟩ := k13_e07 A σ c a
  refine ⟨C, hC, fun P φ G e hP hG he ↦ ?_⟩
  obtain ⟨hLi, hLe⟩ := s04_slice_l2 G hG
  set Lm := hLi.aestronglyMeasurable.mk _ with hLm
  have hLmeas : Measurable Lm := hLi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hLae : (fun x ↦ l2Sq (fun y ↦ G (point x y))) =ᵐ[volume] Lm :=
    hLi.aestronglyMeasurable.ae_eq_mk
  have hLmi : Integrable Lm := hLi.congr hLae
  have hcf : ∀ p, AEStronglyMeasurable (fun x ↦ coeff (fun y ↦ G (point x y)) (φ p)) :=
    fun p ↦ s04_slice_coeff_aesm G hG (φ p) (φ p).continuous
  let v : Tile → ℝ → ℂ := fun p ↦ (hcf p).mk _
  have hv : ∀ p, Measurable (v p) := fun p ↦ (hcf p).stronglyMeasurable_mk.measurable
  have hvb : ∀ᵐ x ∂volume, ∀ p ∈ P, v p x = coeff (fun y ↦ G (point x y)) (φ p) := by
    have : ∀ᵐ x ∂volume, ∀ p : Tile, v p x = coeff (fun y ↦ G (point x y)) (φ p) := by
      rw [ae_all_iff]
      intro p
      filter_upwards [(hcf p).ae_eq_mk] with x hx using hx.symm
    filter_upwards [this] with x hx p _ using hx p
  have hR := s04_removal_of_pointwise P (fun x p ↦ coeff (fun y ↦ G (point x y)) (φ p)) e
    (fun x ↦ C * e ^ (-2:ℤ) * Lm x) (hLmeas.const_mul _) (hLmi.const_mul _) v hv hvb (by
      filter_upwards [s04_slice_memLp G hG, hLae] with x hx hLx
      obtain ⟨tops, h1, h2, h3⟩ := hE P φ _ e hP hx he
      exact ⟨tops, h1, by rw [← hLx]; exact h2, h3⟩)
  have : ∫ x, C * e ^ (-2:ℤ) * Lm x = C * e ^ (-2:ℤ) * l2Sq G := by
    rw [integral_const_mul, ← integral_congr_ae hLae, hLe]
  rw [this] at hR
  exact hR

/-! ## 3. The pointwise four-term bound at every frequency of `3ω_p` -/

lemma k15e1_pointwise (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ)
    (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (Ψ : SchwartzMap ℝ ℂ) (hΨ : tsupport (fourier1 Ψ) ⊆ Icc (-2 * 20516) (2 * 20516))
    (hΨ1 : ∀ ζ ∈ Icc (-20516 : ℝ) 20516, fourier1 Ψ ζ = 1)
    (f : SchwartzMap Plane ℂ) (hP : GenPacketFamily A σ c a P φ) (β : Tile → ℝ → ℝ)
    (hβ : ∀ p ∈ P, ∀ τ : ℝ, ∀ᵐ x ∂volume, ‖k15e1r σ c γ φ Ψ f p τ x‖ ≤ β p x) :
    ∀ᵐ x ∂volume, ∀ p ∈ P, ∀ ξ ∈ p.omega.dilate 3,
      ‖untruncatedCoeff φ f (γ ξ) p x‖ ≤
        ‖coeff (fun y ↦ (f : Plane → ℂ) (point x y)) (φ p)‖ +
        2 * ‖coeff (fun y ↦ k15e1G γ f (point x y)) (φ p)‖ +
        2 * ‖k15e1H γ Ψ φ (k15e1G γ f) p x‖ + ‖((β p x : ℝ) : ℂ)‖ := by
  have hU := hP.1
  have hrat : ∀ᵐ x ∂volume, ∀ p : Tile, ∀ q : ℚ, p ∈ P →
      (q : ℝ) ∈ p.omega.dilate 3 →
      ‖untruncatedCoeff φ f (γ q) p x‖ ≤
        ‖coeff (fun y ↦ (f : Plane → ℂ) (point x y)) (φ p)‖ +
        2 * ‖coeff (fun y ↦ k15e1G γ f (point x y)) (φ p)‖ +
        2 * ‖k15e1H γ Ψ φ (k15e1G γ f) p x‖ + ‖((β p x : ℝ) : ℂ)‖ := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    by_cases hp : p ∈ P
    · by_cases hq : (q : ℝ) ∈ p.omega.dilate 3
      · have hV : ValidTileS σ c p := hU.2.2.2.2.1 p hp
        have hW := k15e1_identity σ c γ p (φ p) Ψ f q hγ hV hU.2.1 hU.2.2.1
          (hP.2.2 p hp).2 hΨ hΨ1 hq
        dsimp only at hW
        filter_upwards [hW, hβ p hp (γ q)] with x hx hb
        intro _ _
        have e : untruncatedCoeff φ f (γ q) p x =
            -Complex.I * coeff (fun y ↦ (f : Plane → ℂ) (point x y)) (φ p) +
            2 * Complex.I * coeff (fun y ↦ k15e1G γ f (point x y)) (φ p) -
            2 * Complex.I * k15e1H γ Ψ φ (k15e1G γ f) p x + k15e1r σ c γ φ Ψ f p (γ q) x :=
          hx
        rw [e]
        have hβn : β p x ≤ ‖((β p x : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
        have hI : ‖Complex.I‖ = 1 := Complex.norm_I
        have h2 : ‖(2:ℂ) * Complex.I‖ = 2 := by rw [norm_mul, hI]; norm_num
        set t1 := coeff (fun y ↦ (f : Plane → ℂ) (point x y)) (φ p)
        set t2 := coeff (fun y ↦ k15e1G γ f (point x y)) (φ p)
        set t3 := k15e1H γ Ψ φ (k15e1G γ f) p x
        set t4 := k15e1r σ c γ φ Ψ f p (γ q) x
        have n1 : ‖-Complex.I * t1‖ = ‖t1‖ := by rw [norm_mul, norm_neg, hI, one_mul]
        have n2 : ‖2 * Complex.I * t2‖ = 2 * ‖t2‖ := by rw [norm_mul, h2]
        have n3 : ‖2 * Complex.I * t3‖ = 2 * ‖t3‖ := by rw [norm_mul, h2]
        have k1 := norm_add_le (-Complex.I * t1 + 2 * Complex.I * t2 - 2 * Complex.I * t3) t4
        have k2 := norm_sub_le (-Complex.I * t1 + 2 * Complex.I * t2) (2 * Complex.I * t3)
        have k3 := norm_add_le (-Complex.I * t1) (2 * Complex.I * t2)
        linarith
      · exact Eventually.of_forall fun x _ h ↦ absurd h hq
    · exact Eventually.of_forall fun x h ↦ absurd h hp
  filter_upwards [hrat] with x hx
  intro p hp ξ hξ
  have hsub := k15e1_tile3 σ c p hU.1 (hU.2.2.2.2.1 p hp) hU.2.1 hU.2.2.1
  have hcont : Continuous (fun t ↦ ‖untruncatedCoeff φ f (clampCurve γ t) p x‖) :=
    continuous_norm.comp ((s04_cont f (φ p) x).comp (k08_clamp_cont σ γ hγ))
  have key := k15e1_dense (p.omega.center - 3 * p.omega.length / 2)
    (p.omega.center + 3 * p.omega.length / 2) _ hcont _ (fun q hq ↦ by
      have := hx p q hp hq
      rw [k08_clamp_eq γ _ (hsub hq)]; exact this) ξ hξ
  rw [k08_clamp_eq γ _ (hsub hξ)] at key
  exact key

/-! ### Weighted Cauchy--Schwarz and Young's inequality for `L¹ * L²` -/

lemma k15e1_greedy (σ c : ℝ) (w : Tile → ℝ) (e : ℝ) (he : 0 < e) :
    ∀ (n : ℕ) (P : Finset Tile), P.card = n → (∀ p ∈ P, ValidTileS σ c p) →
    ∃ tops, TreeCover (removedBy tops) tops ∧ coverCost tops ≤ e^(-2:ℤ) * ∑ p ∈ P, w p ^ 2 ∧
      EnergyBound (P \ removedBy tops) (fun p ↦ (w p : ℂ)) e := by
  have hnw : ∀ p, ‖(w p : ℂ)‖ ^ 2 = w p ^ 2 := fun p ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have he2 : 0 < e ^ (-2:ℤ) := zpow_pos he _
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hcard hV
  by_cases hE : EnergyBound P (fun p ↦ (w p : ℂ)) e
  · refine ⟨[], (s04_treeCover_iff _).2 (by simp), ?_, ?_⟩
    · simp only [coverCost, List.map_nil, List.sum_nil]
      exact mul_nonneg he2.le (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
    · have : removedBy ([] : List (Top × Finset Tile)) = ∅ := rfl
      rw [this, Finset.sdiff_empty]; exact hE
  · unfold EnergyBound at hE
    push Not at hE
    obtain ⟨J, ξ, hJ⟩ := hE
    set S := P.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3) with hS
    have hL : 0 < J.length := zpow_pos (by norm_num) _
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty] at hJ
      have : 0 < e ^ 2 * J.length := by positivity
      linarith
    have hSsub : S ⊆ P := Finset.filter_subset _ _
    set P' := P \ S
    have hcard' : P'.card < n := by
      rw [← hcard]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hSsub hSne)
    obtain ⟨tops', hT', hc', hE'⟩ := ih _ hcard' P' rfl
      (fun p hp ↦ hV p (Finset.mem_sdiff.1 hp).1)
    refine ⟨(⟨J, ξ⟩, S) :: tops', ?_, ?_, ?_⟩
    · rw [s04_treeCover_iff]
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · intro p hp
        have hp' := Finset.mem_filter.1 hp
        exact ⟨hp'.2.1, (hV p hp'.1).2.2.2.2.2.1 (s04_dil_sub _ hp'.2.2)⟩
      · exact hT'.1 t ht
    · have hcost : coverCost ((⟨J, ξ⟩, S) :: tops') = J.length + coverCost tops' := by
        simp [coverCost]
      rw [hcost]
      have h1 : J.length ≤ e ^ (-2:ℤ) * ∑ p ∈ S, w p ^ 2 := by
        simp only [hnw] at hJ
        rw [zpow_neg, zpow_two, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : ∑ p ∈ P, w p ^ 2 = ∑ p ∈ P', w p ^ 2 + ∑ p ∈ S, w p ^ 2 :=
        (Finset.sum_sdiff hSsub).symm
      rw [h2, mul_add]
      linarith
    · have heq : P \ removedBy ((⟨J, ξ⟩, S) :: tops') = P' \ removedBy tops' := by
        ext p
        simp only [Finset.mem_sdiff, s04_mem_removedBy, List.mem_cons, P']
        constructor
        · rintro ⟨hp, hn⟩
          exact ⟨⟨hp, fun h ↦ hn ⟨_, Or.inl rfl, h⟩⟩, fun ⟨t, ht, hpt⟩ ↦ hn ⟨t, Or.inr ht, hpt⟩⟩
        · rintro ⟨⟨hp, hnS⟩, hn⟩
          refine ⟨hp, ?_⟩
          rintro ⟨t, (rfl | ht), hpt⟩
          · exact hnS hpt
          · exact hn ⟨t, ht, hpt⟩
      rw [heq]; exact hE'

/-! ### Fixed-frequency Bessel bound for the Whitney coefficients -/

lemma k15e1_phi_le {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) {p : Tile} (hp : p ∈ P) (y : ℝ) :
    ‖φ p y‖ ≤ A * p.I.length ^ (-(1/2:ℝ)) * (1 / (1 + |p.I.center - y| / p.I.length) ^ 10) := by
  have h := (hP.2.2 p hp).1 0 (by norm_num) y
  have hA := hP.2.1
  rw [iteratedDeriv_zero] at h
  have hmod : ‖modulation (-lowerCenterS σ c p) (φ p) y‖ = ‖φ p y‖ := by
    unfold modulation; rw [norm_mul, norm_character, one_mul]
  rw [hmod] at h
  have hs : 0 < p.I.length := zpow_pos (by norm_num) _
  set t := |y - p.I.center| / p.I.length
  have ht : 0 ≤ t := by positivity
  have e1 : |p.I.center - y| / p.I.length = t := by rw [abs_sub_comm]
  rw [e1]
  refine h.trans ?_
  simp only [Nat.cast_zero, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [zpow_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have : (1 + t) ^ 10 ≤ (1 + t) ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast this

lemma k15e1_F_sm (σ c : ℝ) (γ : ℝ → ℝ) (ω : Cell) (f : SchwartzMap Plane ℂ) : StronglyMeasurable (k15e1F σ c γ ω f) :=
  Lp.stronglyMeasurable _

lemma k15e1_a_meas (σ c : ℝ) (γ : ℝ → ℝ) (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ) (p : Tile) :
    StronglyMeasurable (k15e1a σ c γ φ f p) := by
  unfold k15e1a coeff
  have h : StronglyMeasurable (fun z : ℝ × ℝ ↦ k15e1F σ c γ p.omega f (point z.1 z.2) * conj (φ p z.2)) :=
    ((k15e1_F_sm σ c γ p.omega f).comp_measurable w08P.measurable).mul
      ((Complex.continuous_conj.comp ((φ p).continuous.comp continuous_snd)).stronglyMeasurable)
  exact h.integral_prod_right'

lemma k15e1_a_cs (γ : ℝ → ℝ) {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) {p : Tile} (hp : p ∈ P) (f : SchwartzMap Plane ℂ) (x : ℝ) :
    ‖k15e1a σ c γ φ f p x‖ₑ ^ 2 ≤
      (∫⁻ y, s04W A p y) * ∫⁻ y, s04W A p y * ‖k15e1F σ c γ p.omega f (point x y)‖ₑ ^ 2 := by
  have hFm : Measurable (fun y ↦ ‖k15e1F σ c γ p.omega f (point x y)‖ₑ) :=
    ((k15e1_F_sm σ c γ p.omega f).measurable.comp (w08P.measurable.comp
      (measurable_const.prodMk measurable_id))).enorm
  have h1 : ‖k15e1a σ c γ φ f p x‖ₑ ≤ ∫⁻ y, s04W A p y * ‖k15e1F σ c γ p.omega f (point x y)‖ₑ := by
    unfold k15e1a coeff
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [enorm_mul, mul_comm]
    gcongr
    rw [← ofReal_norm, Complex.norm_conj]
    exact ENNReal.ofReal_le_ofReal (k15e1_phi_le hP hp y)
  have h2 := s04_cs volume (s04W A p) (fun y ↦ ‖k15e1F σ c γ p.omega f (point x y)‖ₑ)
    (s04_W_meas A p).aemeasurable hFm.aemeasurable
  calc ‖k15e1a σ c γ φ f p x‖ₑ ^ 2 ≤ (∫⁻ y, s04W A p y * ‖k15e1F σ c γ p.omega f (point x y)‖ₑ) ^ 2 := by
        gcongr
    _ ≤ _ := h2

lemma k15e1_W_prod {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) (p : Tile) (y : ℝ) :
    (∫⁻ y, s04W A p y) * s04W A p y ≤
      ENNReal.ofReal (A ^ 2 * Real.pi * (1 / (1 + |p.I.center - y| / p.I.length) ^ 10)) := by
  have hA := hP.2.1
  have hs : 0 < p.I.length := zpow_pos (by norm_num) _
  have h1 := s04_weight_int A p.I.length p.I.center hA.le hs
  unfold s04W at h1 ⊢
  calc (∫⁻ y, ENNReal.ofReal (A * p.I.length ^ (-(1/2:ℝ)) *
          (1 / (1 + |p.I.center - y| / p.I.length) ^ 10))) *
        ENNReal.ofReal (A * p.I.length ^ (-(1/2:ℝ)) * (1 / (1 + |p.I.center - y| / p.I.length) ^ 10))
      ≤ ENNReal.ofReal (A * p.I.length ^ (-(1/2:ℝ)) * (p.I.length * Real.pi)) *
        ENNReal.ofReal (A * p.I.length ^ (-(1/2:ℝ)) *
          (1 / (1 + |p.I.center - y| / p.I.length) ^ 10)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e : p.I.length ^ (-(1/2:ℝ)) * p.I.length ^ (-(1/2:ℝ)) = p.I.length⁻¹ := by
          rw [← Real.rpow_add hs]; norm_num; rw [Real.rpow_neg_one]
        have e2 : p.I.length ^ (-(1/2:ℝ)) * p.I.length ^ (-(1/2:ℝ)) * p.I.length = 1 := by
          rw [e, inv_mul_cancel₀ hs.ne']
        calc A * p.I.length ^ (-(1/2:ℝ)) * (p.I.length * Real.pi) *
              (A * p.I.length ^ (-(1/2:ℝ)) * (1 / (1 + |p.I.center - y| / p.I.length) ^ 10))
            = A ^ 2 * Real.pi * (1 / (1 + |p.I.center - y| / p.I.length) ^ 10) *
              (p.I.length ^ (-(1/2:ℝ)) * p.I.length ^ (-(1/2:ℝ)) * p.I.length) := by ring
          _ = _ := by rw [e2, mul_one]

lemma k15e1_tile_eq {σ c : ℝ} {a : Fin 3} {P : Finset Tile} (hU : GenUniverse σ c a P) {p q : Tile} (hp : p ∈ P)
    (hq : q ∈ P) (hω : p.omega = q.omega) (hI : p.I = q.I) : p = q := by
  obtain ⟨r, s, hrs⟩ := hU.2.2.2.2.2.1
  have hVp := hU.2.2.2.2.1 p hp
  have hVq := hU.2.2.2.2.1 q hq
  have hl : 0 < p.omega.length := zpow_pos (by norm_num) _
  have hcm : p.omega.center ∈ p.omega.dilate 7 := by
    simp only [Cell.dilate, mem_Ico]; constructor <;> linarith
  have hcm' : p.omega.center ∈ q.omega.dilate 7 := hω ▸ hcm
  have hcoarse : p.coarse = q.coarse := by
    refine l07_cell_eq_of_mem _ _ ?_ ?_ p.omega.center (hVp.2.2.2.2.2.1 hcm)
      (hVq.2.2.2.2.2.1 hcm')
    · rw [hVp.2.2.2.2.1, hVq.2.2.2.2.1, hI]
    · rw [(hrs p hp).2.1, (hrs q hq).2.1]
  exact l07_tile_ext p q hI hω hcoarse (by rw [(hrs p hp).2.2, (hrs q hq).2.2])

lemma k15e1_fiber {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) (ω : Cell) (y : ℝ) :
    ∑ p ∈ P.filter (fun p ↦ p.omega = ω),
        ENNReal.ofReal (A ^ 2 * Real.pi * (1 / (1 + |p.I.center - y| / p.I.length) ^ 10)) ≤
      ENNReal.ofReal (A ^ 2 * Real.pi * (4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1) ^ 2)) := by
  have hU := hP.1
  obtain ⟨r, s, hrs⟩ := hU.2.2.2.2.2.1
  set T := P.filter (fun p ↦ p.omega = ω)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hT : ∀ a ∈ T, a.I.k = -ω.k ∧ a.I.grid = r := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    refine ⟨?_, (hrs a ha'.1).1⟩
    have := (hU.2.2.2.2.1 a ha'.1).2.1
    rw [ha'.2] at this; omega
  have hinj : Set.InjOn Tile.I T := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    exact k15e1_tile_eq hU ha'.1 hb'.1 (ha'.2.trans hb'.2.symm) hab
  have h := r08_lattice_sum T Tile.I (-ω.k) r y hT hinj
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a ha ↦ ?_) h
  rw [show a.I.length = pow2 (-ω.k) by rw [Cell.length, (hT a ha).1]]

def k15e1Gp (A σ c : ℝ) (γ : ℝ → ℝ) (f : SchwartzMap Plane ℂ) (p : Tile) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ((∫⁻ y, s04W A p y) * s04W A p z.2) * ‖k15e1F σ c γ p.omega f (point z.1 z.2)‖ₑ ^ 2

lemma k15e1_Fsq_meas (σ c : ℝ) (γ : ℝ → ℝ) (ω : Cell) (f : SchwartzMap Plane ℂ) :
    Measurable (fun z : ℝ × ℝ ↦ ‖k15e1F σ c γ ω f (point z.1 z.2)‖ₑ ^ 2) :=
  (((k15e1_F_sm σ c γ ω f).measurable.comp w08P.measurable).enorm).pow_const 2

lemma k15e1_Gp_meas (A σ c : ℝ) (γ : ℝ → ℝ) (f : SchwartzMap Plane ℂ) (p : Tile) :
    Measurable (k15e1Gp A σ c γ f p) := by
  unfold k15e1Gp
  exact (measurable_const.mul ((s04_W_meas A p).comp measurable_snd)).mul
    (k15e1_Fsq_meas σ c γ p.omega f)

lemma k15e1_Fsq_y (σ c : ℝ) (γ : ℝ → ℝ) (ω : Cell) (f : SchwartzMap Plane ℂ) (x : ℝ) :
    Measurable (fun y ↦ ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2) :=
  ((k15e1_F_sm σ c γ ω f).measurable.comp (w08P.measurable.comp
      (measurable_const.prodMk measurable_id))).enorm.pow_const 2

lemma k15e1_Fsq_x (σ c : ℝ) (γ : ℝ → ℝ) (ω : Cell) (f : SchwartzMap Plane ℂ) :
    Measurable (fun x ↦ ∫⁻ y, ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2) :=
  (k15e1_Fsq_meas σ c γ ω f).lintegral_prod_right'

lemma k15e1_slice_sum (σ c : ℝ) (γ : ℝ → ℝ) (f : SchwartzMap Plane ℂ) (T : Finset Cell) (K : ℝ≥0∞)
    (hTm : ∀ ω ∈ T, MeasurableSet (whitneyGen σ c γ ω 51 62000)) :
    ∫⁻ x, ∫⁻ y, ∑ ω ∈ T, K * ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2 =
      K * ∑ ω ∈ T, ∫⁻ ζ, ‖(whitneyGen σ c γ ω 51 62000).indicator (fun _ ↦ (1:ℂ)) ζ *
        (Lp.fourierTransformₗᵢ Plane ℂ (asL2 (f : Plane → ℂ))) ζ‖ₑ ^ 2 := by
  calc ∫⁻ x, ∫⁻ y, ∑ ω ∈ T, K * ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2
      = ∫⁻ x, K * ∑ ω ∈ T, ∫⁻ y, ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2 := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_finsetSum _ (fun ω _ ↦ (k15e1_Fsq_y σ c γ ω f x).const_mul K), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [lintegral_const_mul _ (k15e1_Fsq_y σ c γ ω f x)]
    _ = K * ∑ ω ∈ T, ∫⁻ x, ∫⁻ y, ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2 := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ω _ ↦ k15e1_Fsq_x σ c γ ω f),
          lintegral_finsetSum _ (fun ω _ ↦ k15e1_Fsq_x σ c γ ω f)]
    _ = K * ∑ ω ∈ T, ∫⁻ z, ‖k15e1F σ c γ ω f z‖ₑ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        exact s04_plane_fubini _ (k15e1_F_sm σ c γ ω f)
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        exact s04_mult_lintegral _ (measurable_const.indicator (hTm ω hω))
          (fun ζ ↦ w08_ind_bound _ ζ) _

lemma k15e1_bessel (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ) : ∃ CB > 0, ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (f : SchwartzMap Plane ℂ), GenPacketFamily A σ c a P φ →
    (∀ p ∈ P, MemLp (k15e1a σ c γ φ f p) 2 volume) ∧
      ∑ p ∈ P, l2Sq (k15e1a σ c γ φ f p) ≤ CB * l2Sq (f : Plane → ℂ) := by
  set N : ℕ := 11 with hNdef
  set M := 4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨A ^ 2 * Real.pi * M * N + 1, by positivity, fun P φ f hP ↦ ?_⟩
  have hU := hP.1
  set K : ℝ≥0∞ := ENNReal.ofReal (A ^ 2 * Real.pi * M)
  have hFm : ∀ ω, Measurable (fun z : ℝ × ℝ ↦ ‖k15e1F σ c γ ω f (point z.1 z.2)‖ₑ ^ 2) :=
    fun ω ↦ k15e1_Fsq_meas σ c γ ω f
  have hGy : ∀ p x, Measurable (fun y ↦ k15e1Gp A σ c γ f p (x, y)) := fun p x ↦
    (k15e1_Gp_meas A σ c γ f p).comp (measurable_const.prodMk measurable_id)
  have hGx : ∀ p, Measurable (fun x ↦ ∫⁻ y, k15e1Gp A σ c γ f p (x, y)) := fun p ↦
    (k15e1_Gp_meas A σ c γ f p).lintegral_prod_right'
  have hstep1 : ∀ p ∈ P, ∫⁻ x, ‖k15e1a σ c γ φ f p x‖ₑ ^ 2 ≤ ∫⁻ x, ∫⁻ y, k15e1Gp A σ c γ f p (x, y) := by
    intro p hp
    refine lintegral_mono fun x ↦ (k15e1_a_cs γ hP hp f x).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ (by
      have := s04_weight_int A p.I.length p.I.center hP.2.1.le (zpow_pos (by norm_num) _)
      unfold s04W; exact (this.trans_lt ENNReal.ofReal_lt_top).ne)]
    refine lintegral_congr fun y ↦ ?_
    simp only [k15e1Gp]; ring
  set T := P.image Tile.omega
  have hpt : ∀ x y, ∑ p ∈ P, k15e1Gp A σ c γ f p (x, y) ≤ ∑ ω ∈ T, K * ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2 := by
    intro x y
    rw [← Finset.sum_fiberwise_of_maps_to (g := Tile.omega) (t := T)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    calc ∑ p ∈ P.filter (fun p ↦ p.omega = ω), k15e1Gp A σ c γ f p (x, y)
        = (∑ p ∈ P.filter (fun p ↦ p.omega = ω), (∫⁻ y, s04W A p y) * s04W A p y) *
            ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [k15e1Gp, (Finset.mem_filter.1 hp).2]
      _ ≤ K * ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2 := by
          gcongr
          exact (Finset.sum_le_sum fun p _ ↦ k15e1_W_prod hP p y).trans (k15e1_fiber hP ω y)
  have hT : ∀ ω ∈ T, ω.grid = 0 ∧ ω.k ≤ -13 ∧ ω.set ⊆ Icc 1 4 := by
    intro ω hω
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hω
    have hV := hU.2.2.2.2.1 p hp
    exact ⟨hV.2.2.1, by have := hV.1; have := hV.2.1; omega, hV.2.2.2.1⟩
  have hTm : ∀ ω ∈ T, MeasurableSet (whitneyGen σ c γ ω 51 62000) := by
    intro ω hω
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hω
    exact k08_W_meas σ c γ p hγ (hU.2.2.2.2.1 p hp) hU.2.1 hU.2.2.1 51 62000
  have htot : ∑ p ∈ P, ∫⁻ x, ‖k15e1a σ c γ φ f p x‖ₑ ^ 2 ≤
      K * (N * ENNReal.ofReal (l2Sq (f : Plane → ℂ))) := by
    calc ∑ p ∈ P, ∫⁻ x, ‖k15e1a σ c γ φ f p x‖ₑ ^ 2 ≤ ∑ p ∈ P, ∫⁻ x, ∫⁻ y, k15e1Gp A σ c γ f p (x, y) :=
          Finset.sum_le_sum hstep1
      _ = ∫⁻ x, ∑ p ∈ P, ∫⁻ y, k15e1Gp A σ c γ f p (x, y) := (lintegral_finsetSum _ (fun p _ ↦ hGx p)).symm
      _ = ∫⁻ x, ∫⁻ y, ∑ p ∈ P, k15e1Gp A σ c γ f p (x, y) := by
          refine lintegral_congr fun x ↦ ?_
          exact (lintegral_finsetSum _ (fun p _ ↦ hGy p x)).symm
      _ ≤ ∫⁻ x, ∫⁻ y, ∑ ω ∈ T, K * ‖k15e1F σ c γ ω f (point x y)‖ₑ ^ 2 :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
      _ = K * ∑ ω ∈ T, ∫⁻ ζ, ‖(whitneyGen σ c γ ω 51 62000).indicator (fun _ ↦ (1:ℂ)) ζ *
            (Lp.fourierTransformₗᵢ Plane ℂ (asL2 (f : Plane → ℂ))) ζ‖ₑ ^ 2 :=
          k15e1_slice_sum σ c γ f T K hTm
      _ ≤ K * (N * ENNReal.ofReal (l2Sq (f : Plane → ℂ))) := by
          gcongr
          exact k15e1_overlap σ c γ T f (fun ω hω ↦ (hT ω hω).1) hTm
  have hfin : K * (N * ENNReal.ofReal (l2Sq (f : Plane → ℂ))) < ∞ := by finiteness
  have heach : ∀ p ∈ P, ∫⁻ x, ‖k15e1a σ c γ φ f p x‖ₑ ^ 2 < ∞ := fun p hp ↦
    lt_of_le_of_lt ((Finset.single_le_sum (f := fun p ↦ ∫⁻ x, ‖k15e1a σ c γ φ f p x‖ₑ ^ 2)
      (fun _ _ ↦ zero_le) hp).trans htot) hfin
  refine ⟨fun p hp ↦ s04_memLp_of_lintegral _ (k15e1_a_meas σ c γ φ f p).aestronglyMeasurable
    (heach p hp), ?_⟩
  have hf0 : 0 ≤ l2Sq (f : Plane → ℂ) := integral_nonneg (fun x ↦ by positivity)
  calc ∑ p ∈ P, l2Sq (k15e1a σ c γ φ f p)
      = ∑ p ∈ P, (∫⁻ x, ‖k15e1a σ c γ φ f p x‖ₑ ^ 2).toReal :=
        Finset.sum_congr rfl fun p _ ↦ s04_l2Sq_eq _ (k15e1_a_meas σ c γ φ f p).aestronglyMeasurable
    _ = (∑ p ∈ P, ∫⁻ x, ‖k15e1a σ c γ φ f p x‖ₑ ^ 2).toReal :=
        (ENNReal.toReal_sum fun p hp ↦ (heach p hp).ne).symm
    _ ≤ (K * (N * ENNReal.ofReal (l2Sq (f : Plane → ℂ)))).toReal :=
        ENNReal.toReal_mono hfin.ne htot
    _ = A ^ 2 * Real.pi * M * N * l2Sq (f : Plane → ℂ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal hf0]
        simp; ring
    _ ≤ (A ^ 2 * Real.pi * M * N + 1) * l2Sq (f : Plane → ℂ) := by nlinarith

/-! ### The fourth family: Carleson majorant and greedy removal -/

lemma k15e1_K_props (Ψ : SchwartzMap ℝ ℂ) (γ : ℝ → ℝ) (p : Tile) :
    Continuous (k15e1K Ψ γ p) ∧ Integrable (k15e1K Ψ γ p) ∧ ∫ v, ‖k15e1K Ψ γ p v‖ = ∫ v, ‖Ψ v‖ := by
  have hs : 0 < p.I.length := zpow_pos (by norm_num) _
  have hn : ∀ v, ‖k15e1K Ψ γ p v‖ = p.I.length⁻¹ * ‖Ψ (v / p.I.length)‖ := by
    intro v
    simp only [k15e1K, modulation, dilation, norm_mul, norm_character, one_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hc : Continuous (k15e1K Ψ γ p) := by
    unfold k15e1K modulation dilation
    exact (continuous_character.comp (by fun_prop)).mul
      (continuous_const.mul (Ψ.continuous.comp (by fun_prop)))
  have hi : Integrable (fun v ↦ p.I.length⁻¹ * ‖Ψ (v / p.I.length)‖) :=
    ((Ψ.integrable.norm).comp_div hs.ne').const_mul _
  refine ⟨hc, hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun v ↦ (hn v).le), ?_⟩
  simp_rw [hn]
  rw [integral_const_mul, Measure.integral_comp_div (fun v ↦ ‖Ψ v‖) p.I.length, abs_of_pos hs,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

lemma k15e1_term4 (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ) (Ψ : SchwartzMap ℝ ℂ) (hcar : S04CarlesonInput) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ) (e : ℝ),
    GenPacketFamily A σ c a P φ → 0 < e →
    ∃ β : Tile → ℝ → ℝ, (∀ p x, 0 ≤ β p x) ∧
      (∀ p ∈ P, ∀ τ : ℝ, ∀ᵐ x ∂volume, ‖k15e1r σ c γ φ Ψ f p τ x‖ ≤ β p x) ∧
      FiberRemoval P (fun x p ↦ (β p x : ℂ)) e (C*e^(-2:ℤ)*l2Sq f) := by
  obtain ⟨Cc, hCc, hC⟩ := hcar
  obtain ⟨CB, hCB, hBes⟩ := k15e1_bessel A σ c a γ hγ
  set κ := ∫ v, ‖Ψ v‖ with hκ
  set D := 3 * Cc + 3 + 12 * κ ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * CB + 1, by positivity, fun P φ f e hP he ↦ ?_⟩
  obtain ⟨ha2, hsum⟩ := hBes P φ f hP
  have hex : ∀ p, ∃ B : ℝ → ℝ, Measurable B ∧ (∀ x, 0 ≤ B x) ∧
      Integrable (fun x ↦ B x ^ 2) ∧ (∫ x, B x ^ 2) ≤ Cc * l2Sq (k15e1a σ c γ φ f p) ∧
      (p ∈ P → ∀ τ : ℝ, ∀ᵐ x ∂volume,
        ‖multiplierL2R (hilbertSymbol τ) (k15e1a σ c γ φ f p) x‖ ≤ B x) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨B, h1, h2, h3, h4, h5⟩ := hC _ (ha2 p hp)
      exact ⟨B, h1, h2, h3, h4, fun _ ↦ h5⟩
    · refine ⟨fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl, by simp, ?_, fun h ↦ absurd h hp⟩
      have : 0 ≤ l2Sq (k15e1a σ c γ φ f p) := integral_nonneg (fun x ↦ by positivity)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
  choose B hBm hB0 hBi hBl hBH using hex
  set cv : Tile → ℝ → ℂ := fun p ↦ convolution (k15e1K Ψ γ p) (k15e1a σ c γ φ f p) with hcv
  set β : Tile → ℝ → ℝ := fun p x ↦ B p x + ‖k15e1a σ c γ φ f p x‖ + 2 * ‖cv p x‖ with hβ
  have hcvm : ∀ p, StronglyMeasurable (cv p) := fun p ↦
    s04_conv_sm _ (k15e1_K_props Ψ γ p).1 _ (k15e1_a_meas σ c γ φ f p)
  have hβm : ∀ p, Measurable (β p) := fun p ↦
    ((hBm p).add (k15e1_a_meas σ c γ φ f p).measurable.norm).add
      (measurable_const.mul (hcvm p).measurable.norm)
  have hβ0 : ∀ p x, 0 ≤ β p x := fun p x ↦ by
    have := hB0 p x; simp only [hβ]; positivity
  -- L² bounds for each tile
  have hβ2 : ∀ p ∈ P, Integrable (fun x ↦ β p x ^ 2) ∧
      (∫ x, β p x ^ 2) ≤ D * l2Sq (k15e1a σ c γ φ f p) := by
    intro p hp
    obtain ⟨hK1, hK2, hK3⟩ := k15e1_K_props Ψ γ p
    obtain ⟨hy1, hy2⟩ := s04_young _ hK1 hK2 _ (k15e1_a_meas σ c γ φ f p) (ha2 p hp)
    rw [hK3] at hy2
    have ia : Integrable (fun x ↦ ‖k15e1a σ c γ φ f p x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (ha2 p hp).aestronglyMeasurable).1 (ha2 p hp)
    have ic : Integrable (fun x ↦ ‖cv p x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hy1.aestronglyMeasurable).1 hy1
    have ibd : Integrable (fun x ↦ 3 * B p x ^ 2 + 3 * ‖k15e1a σ c γ φ f p x‖ ^ 2 +
        12 * ‖cv p x‖ ^ 2) :=
      (((hBi p).const_mul 3).add (ia.const_mul 3)).add (ic.const_mul 12)
    have hpt : ∀ x, β p x ^ 2 ≤ 3 * B p x ^ 2 + 3 * ‖k15e1a σ c γ φ f p x‖ ^ 2 +
        12 * ‖cv p x‖ ^ 2 := by
      intro x
      simp only [hβ]
      nlinarith [sq_nonneg (B p x - ‖k15e1a σ c γ φ f p x‖), sq_nonneg (B p x - 2 * ‖cv p x‖),
        sq_nonneg (‖k15e1a σ c γ φ f p x‖ - 2 * ‖cv p x‖)]
    have iβ : Integrable (fun x ↦ β p x ^ 2) :=
      ibd.mono' ((hβm p).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
    refine ⟨iβ, ?_⟩
    have hla : l2Sq (k15e1a σ c γ φ f p) = ∫ x, ‖k15e1a σ c γ φ f p x‖ ^ 2 := rfl
    have hlc : l2Sq (cv p) = ∫ x, ‖cv p x‖ ^ 2 := rfl
    have hl0 : 0 ≤ l2Sq (k15e1a σ c γ φ f p) := integral_nonneg (fun x ↦ by positivity)
    calc ∫ x, β p x ^ 2 ≤ ∫ x, (3 * B p x ^ 2 + 3 * ‖k15e1a σ c γ φ f p x‖ ^ 2 +
          12 * ‖cv p x‖ ^ 2) := integral_mono iβ ibd hpt
      _ = 3 * (∫ x, B p x ^ 2) + 3 * l2Sq (k15e1a σ c γ φ f p) + 12 * l2Sq (cv p) := by
          have j1 := integral_add (((hBi p).const_mul 3).add (ia.const_mul 3)) (ic.const_mul 12)
          have j2 := integral_add ((hBi p).const_mul 3) (ia.const_mul 3)
          simp only [Pi.add_apply] at j1 j2
          rw [j1, j2, integral_const_mul, integral_const_mul, integral_const_mul, ← hla, ← hlc]
      _ ≤ 3 * (Cc * l2Sq (k15e1a σ c γ φ f p)) + 3 * l2Sq (k15e1a σ c γ φ f p) +
          12 * (κ ^ 2 * l2Sq (k15e1a σ c γ φ f p)) := by
          have := hBl p
          nlinarith
      _ = D * l2Sq (k15e1a σ c γ φ f p) := by rw [hD]; ring
  refine ⟨β, hβ0, ?_, ?_⟩
  · intro p hp τ
    filter_upwards [hBH p hp τ] with x hx
    unfold k15e1r
    have h1 := norm_add_le (multiplierL2R (hilbertSymbol τ) (k15e1a σ c γ φ f p) x -
      Complex.I * k15e1a σ c γ φ f p x) (2 * Complex.I * cv p x)
    have h2 := norm_sub_le (multiplierL2R (hilbertSymbol τ) (k15e1a σ c γ φ f p) x)
      (Complex.I * k15e1a σ c γ φ f p x)
    have n1 : ‖Complex.I * k15e1a σ c γ φ f p x‖ = ‖k15e1a σ c γ φ f p x‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have n2 : ‖2 * Complex.I * cv p x‖ = 2 * ‖cv p x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I]; norm_num
    simp only [hβ]
    change ‖multiplierL2R (hilbertSymbol τ) (k15e1a σ c γ φ f p) x - Complex.I * k15e1a σ c γ φ f p x +
      2 * Complex.I * cv p x‖ ≤ _
    linarith
  · set L : ℝ → ℝ := fun x ↦ e ^ (-2:ℤ) * ∑ p ∈ P, β p x ^ 2 with hL
    have hLm : Measurable L :=
      measurable_const.mul (Finset.measurable_sum _ fun p _ ↦ (hβm p).pow_const 2)
    have hLi : Integrable L :=
      (integrable_finsetSum _ fun p hp ↦ (hβ2 p hp).1).const_mul _
    have hR := s04_removal_of_pointwise P (fun x p ↦ (β p x : ℂ)) e L hLm hLi
      (fun p x ↦ (β p x : ℂ)) (fun p ↦ Complex.measurable_ofReal.comp (hβm p))
      (Eventually.of_forall fun x p _ ↦ rfl)
      (Eventually.of_forall fun x ↦ k15e1_greedy σ c (fun p ↦ β p x) e he P.card P rfl
        hP.1.2.2.2.2.1)
    obtain ⟨tops, h1, h2, h3, h4, h5, h6⟩ := hR
    refine ⟨tops, h1, h2, h3, h4, h5, h6.trans ?_⟩
    have hf0 : 0 ≤ l2Sq (f : Plane → ℂ) := integral_nonneg (fun x ↦ by positivity)
    have he2 : 0 < e ^ (-2:ℤ) := zpow_pos he _
    calc ∫ x, L x = e ^ (-2:ℤ) * ∑ p ∈ P, ∫ x, β p x ^ 2 := by
          rw [hL, integral_const_mul, integral_finsetSum _ fun p hp ↦ (hβ2 p hp).1]
      _ ≤ e ^ (-2:ℤ) * ∑ p ∈ P, D * l2Sq (k15e1a σ c γ φ f p) := by
          gcongr with p hp; exact (hβ2 p hp).2
      _ = e ^ (-2:ℤ) * (D * ∑ p ∈ P, l2Sq (k15e1a σ c γ φ f p)) := by congr 1; rw [Finset.mul_sum]
      _ ≤ e ^ (-2:ℤ) * (D * (CB * l2Sq (f : Plane → ℂ))) := by gcongr
      _ ≤ (D * CB + 1) * e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ) := by
          have : 0 ≤ e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ) := by positivity
          nlinarith

/-! ## 2. Analytic sub-lemmas -/

/-- The untruncated four-family removal for the generalized class:
`GenPacketFamily`, horizontal frequency `γ(ξ)` in place of `√ξ`, energy at every frequency
`ξ` (only `ξ ∈ 3ω_p ⊆ [1/2,5]` matter, where `γ` is `C¹` with derivative in `[1/5,10]`).
Proof: the four-term identity `k15e1_identity`, the Carleson input `s04_carleson_input`,
the generalized energy decompositions (`k13_e06`, `k13_e07`) and the horizontal coefficient
fiber decomposition `k15e1_f09`; the pointwise comparison of the parabolic case, which uses
`p.tau = √c(ω_p)`, is replaced by one at `γ(c(ω_p))` with the Lipschitz bound of `γ` on
`[1/2,5]`. -/
theorem k15e_untrunc_removal (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ)
    (hγ : OrientedCurve σ γ) : ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (F : SchwartzMap Plane ℂ) (e : ℝ),
    GenPacketFamily A σ c a P φ → 0 < e →
    ∃ tops : ℝ → List (Top × Finset Tile),
      k15eCover tops (C * e ^ (-2:ℤ) * l2Sq (F : Plane → ℂ)) ∧
      ∀ᵐ x ∂volume, k15eEnergy (P \ removedBy (tops x))
        (fun ξ p ↦ untruncatedCoeff φ F (γ ξ) p x) (C * e) := by
  obtain ⟨Ψ, hΨs, hΨ1⟩ := k15e1_Psi
  obtain ⟨C1, hC1, h1⟩ := k15e1_slice_removal A σ c a
  obtain ⟨C3, hC3, h3⟩ := k15e1_f09 A σ c a γ hγ Ψ hΨs
  obtain ⟨C4, hC4, h4⟩ := k15e1_term4 A σ c a γ hγ Ψ s04_carleson_input
  refine ⟨6 + 2*C1 + C3 + C4, by positivity, ?_⟩
  intro P φ f e hP he
  have hg := k15e1_G_memLp γ f
  have hgl := k15e1_G_l2 σ γ hγ f
  have r1 := h1 P φ f e hP (f.memLp 2) he
  have r2 := h1 P φ (k15e1G γ f) e hP hg he
  have r3 := h3 P φ (k15e1G γ f) e hP hg he
  obtain ⟨β, hβ0, hβ, r4⟩ := h4 P φ f e hP he
  have hpt := k15e1_pointwise A σ c a γ hγ P φ Ψ hΨs hΨ1 f hP β hβ
  obtain ⟨tops, hcov, hen⟩ := k15e1_combine P (fun x ξ p ↦ untruncatedCoeff φ f (γ ξ) p x)
    (fun x p ↦ coeff (fun y ↦ (f : Plane → ℂ) (point x y)) (φ p))
    (fun x p ↦ coeff (fun y ↦ k15e1G γ f (point x y)) (φ p))
    (fun x p ↦ k15e1H γ Ψ φ (k15e1G γ f) p x) (fun x p ↦ ((β p x : ℝ) : ℂ))
    e _ _ _ _ he.le r1 r2 r3 r4 hpt
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcov
  refine ⟨tops, ⟨c1, c2, c3, c4, c5.trans ?_⟩, ?_⟩
  · have hf0 : 0 ≤ l2Sq (f : Plane → ℂ) := integral_nonneg (fun x ↦ by positivity)
    have he2 : 0 < e ^ (-2:ℤ) := zpow_pos he _
    have hE : 0 ≤ e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ) := by positivity
    have hgg : e ^ (-2:ℤ) * l2Sq (k15e1G γ f) ≤ e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ) :=
      mul_le_mul_of_nonneg_left hgl he2.le
    calc C1 * e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ) + C1 * e ^ (-2:ℤ) * l2Sq (k15e1G γ f) +
          C3 * e ^ (-2:ℤ) * l2Sq (k15e1G γ f) + C4 * e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ)
        = C1 * (e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ)) + C1 * (e ^ (-2:ℤ) * l2Sq (k15e1G γ f)) +
          C3 * (e ^ (-2:ℤ) * l2Sq (k15e1G γ f)) + C4 * (e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ)) := by
          ring
      _ ≤ C1 * (e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ)) + C1 * (e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ)) +
          C3 * (e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ)) + C4 * (e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ)) := by
          gcongr
      _ ≤ (6 + 2*C1 + C3 + C4) * e ^ (-2:ℤ) * l2Sq (f : Plane → ℂ) := by nlinarith
  · filter_upwards [hen] with x hx
    intro J ξ
    refine (hx J ξ).trans ?_
    have h6 : 6 * e ≤ (6 + 2*C1 + C3 + C4) * e := by nlinarith
    have h62 : (6*e)^2 ≤ ((6 + 2*C1 + C3 + C4) * e)^2 := pow_le_pow_left₀ (by positivity) h6 2
    exact mul_le_mul_of_nonneg_right h62 (zpow_pos (by norm_num) _).le

/-- The general-curve remainder envelope at every frequency `ξ ∈ 3ω_p` (no restriction
`ξ ∈ [1,4]`). -/
lemma k15e2_env4x (A : ℝ) (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) : ∃ C > 0,
    ∀ (σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
      (f : SchwartzMap Plane ℂ),
    OrientedCurve σ γ → GenPacketFamily A σ c a P φ → ∃ G : Tile → ℝ → ℝ,
      (∀ p y, 0 ≤ G p y) ∧ (∀ p, Integrable (G p)) ∧
      (∀ p ∈ P, ∀ x : ℝ, ∀ ξ ∈ p.omega.dilate 3,
        ‖remainderCoeff Φ φ f (γ ξ) p x‖^2 ≤
          ∫ y, G p y * (1 / (p.I.length * (1 + |x - y| / p.I.length)^10))) ∧
      (∑ p ∈ P, ∫ y, G p y) ≤ C * l2Sq f := by
  obtain ⟨K, hK, hpt⟩ := k14e_pointwise Φ hΦ
  obtain ⟨Cc, hCc, hcarl⟩ := k14e_carl_L2
  obtain ⟨CB, hCB, hbes⟩ := k14g_bessel A
  have hΦc : Continuous Φ := by simpa using (hΦ.1 0).continuous
  obtain ⟨BΦ, hBΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
  refine ⟨K * Cc * CB, by positivity, fun σ c a γ P φ f hγ hP => ?_⟩
  set av : Tile → SchwartzMap ℝ ℂ := fun p ↦ k14gAstar f (φ p) p.I.length (γ p.omega.center)
    with hav
  refine ⟨fun p y ↦ K * ((carleson1 (av p) y).toReal) ^ 2, fun p y ↦ by positivity,
    fun p ↦ (hcarl (av p)).1.const_mul K, fun p hp x ξ hξ ↦ ?_, ?_⟩
  · have hs : 0 < p.I.length := r08_length_pos p.I
    have hvp : ValidTileS σ c p := hP.1.2.2.2.2.1 p hp
    have hτ := k14g_tau_close σ c γ p hγ hvp ξ hξ
    set τ := γ ξ
    have hmm : Measurable (lowHilbertSymbol Φ p.I.length τ) := (Hunt.h12_hilbert_meas τ).mul
      (hΦc.measurable.comp (measurable_const.mul (measurable_id.sub_const τ)))
    have hmb : ∀ ζ, ‖lowHilbertSymbol Φ p.I.length τ ζ‖ ≤ BΦ := fun ζ => by
      show ‖hilbertSymbol τ ζ * Φ (p.I.length * (ζ - τ))‖ ≤ BΦ
      rw [norm_mul]
      calc ‖hilbertSymbol τ ζ‖ * ‖Φ (p.I.length * (ζ - τ))‖ ≤ 1 * BΦ :=
            mul_le_mul (Hunt.h12_norm_hilbert τ ζ) (hBΦ _) (norm_nonneg _) zero_le_one
        _ = BΦ := one_mul _
    have hsupp : ∀ ζ, lowHilbertSymbol Φ p.I.length τ ζ ≠ 0 →
        |p.I.length * (ζ - γ p.omega.center)| ≤ 45 := by
      intro ζ hne
      have h0 : Φ (p.I.length * (ζ - τ)) ≠ 0 := fun h0 => hne (by
        show hilbertSymbol τ ζ * Φ (p.I.length * (ζ - τ)) = 0; rw [h0, mul_zero])
      have hm : p.I.length * (ζ - τ) ∈ Ioo (-8:ℝ) 8 := hΦ.2.2 (subset_tsupport _ h0)
      have h3 : |p.I.length * (ζ - τ)| < 8 := abs_lt.mpr hm
      have e : p.I.length * (ζ - γ p.omega.center) =
          p.I.length * (ζ - τ) + p.I.length * (τ - γ p.omega.center) := by ring
      have h4 : |p.I.length * (τ - γ p.omega.center)| ≤ 15 := by
        rw [abs_mul, abs_of_pos hs]; exact hτ
      rw [e]
      have := abs_add_le (p.I.length * (ζ - τ)) (p.I.length * (τ - γ p.omega.center))
      linarith
    have e : remainderCoeff Φ φ f τ p x =
        multiplier1 (lowHilbertSymbol Φ p.I.length τ) (av p) x :=
      k14g_coeff _ hmm BΦ hmb f (φ p) p.I.length (γ p.omega.center) hs hsupp x
    rw [e]
    exact hpt (av p) p.I.length τ x hs
  · have h1 : ∀ p ∈ P, ∫ y, K * ((carleson1 (av p) y).toReal) ^ 2 ≤
        K * Cc * ∫ y, ‖av p y‖ ^ 2 := by
      intro p _
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcarl (av p)).2 hK.le
    calc (∑ p ∈ P, ∫ y, K * ((carleson1 (av p) y).toReal) ^ 2)
        ≤ ∑ p ∈ P, K * Cc * ∫ y, ‖av p y‖ ^ 2 := Finset.sum_le_sum h1
      _ = K * Cc * ∑ p ∈ P, ∫ y, ‖av p y‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ K * Cc * (CB * l2Sq f) :=
          mul_le_mul_of_nonneg_left (hbes σ c a γ P φ f hγ hP) (by positivity)
      _ = K * Cc * CB * l2Sq f := by ring

/-- The general-curve envelope for normalized mode multipliers at every frequency
`ξ ∈ 3ω_p` (no restriction `ξ ∈ [1,4]`). -/
lemma k15e2_env5x (A M : ℝ) : ∃ C > 0,
    ∀ (σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
      (f : SchwartzMap Plane ℂ) (η : ℝ → ℂ),
    OrientedCurve σ γ → GenPacketFamily A σ c a P φ →
    smoothCompact η (Icc (-29) 29) → (∀ k ≤ 10, ∀ u, ‖iteratedDeriv k η u‖ ≤ M) →
    ∃ G : Tile → ℝ → ℝ,
      (∀ p y, 0 ≤ G p y) ∧ (∀ p, Integrable (G p)) ∧
      (∀ p ∈ P, ∀ x : ℝ, ∀ ξ ∈ p.omega.dilate 3,
        ‖coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (p.I.length * (ζ - γ ξ))) f
            (point x y)) (φ p)‖ ^ 2 ≤
          ∫ y, G p y * (1 / (p.I.length * (1 + |x - y| / p.I.length)^10))) ∧
      (∑ p ∈ P, ∫ y, G p y) ≤ C * l2Sq f := by
  obtain ⟨CB, hCB, hbes⟩ := k14g_bessel A
  set D : ℝ := 2 ^ 10 * 116 * |M| with hDdef
  have hD : 0 ≤ D := by positivity
  set Wc : ℝ := ∫ v : ℝ, 1 / (1 + |v|) ^ 10
  have hWc : 0 ≤ Wc := integral_nonneg fun v => by positivity
  set K0 : ℝ := (D + 1) ^ 2 * (Wc + 1) with hK0def
  have hK0 : 0 < K0 := by positivity
  refine ⟨K0 * CB, by positivity, fun σ c a γ P φ f η hγ hP hη hM => ?_⟩
  set av : Tile → SchwartzMap ℝ ℂ := fun p ↦ k14gAstar f (φ p) p.I.length (γ p.omega.center)
    with hav
  have hav2 : ∀ p, Integrable (fun y ↦ ‖av p y‖ ^ 2) := fun p =>
    ((av p).memLp 2 volume).integrable_norm_pow two_ne_zero
  -- the kernel of the mode
  have hηc : Continuous η := by simpa using (hη.1 0).continuous
  set ηS : SchwartzMap ℝ ℂ := hη.2.1.toSchwartzMap (contDiff_infty.mpr hη.1)
  set ψS : SchwartzMap ℝ ℂ := 𝓕⁻ ηS
  have hψ : (ψS : ℝ → ℂ) = 𝓕⁻ η := SchwartzMap.fourierInv_coe ηS
  have hK1 : ∀ t, ∫ u, ψS u * character (-u * t) = η t := by
    intro t
    have hi : Integrable (𝓕 η) := by
      have : ((𝓕 ηS : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 (ηS : ℝ → ℂ) := SchwartzMap.fourier_coe ηS
      rw [show (ηS : ℝ → ℂ) = η from rfl] at this
      rw [← this]; exact (𝓕 ηS).integrable
    have h := congrFun (hηc.fourier_fourierInv_eq ηS.integrable hi) t
    rw [← hψ, ← l10_fourier1_eq] at h
    exact h
  have hdec : ∀ u, ‖ψS u‖ ≤ D * (1 / (1 + |u|) ^ 10) := by
    intro u
    rw [hψ]
    refine (k14g_psi_dec M η hη hM u).trans ?_
    have := le_abs_self M
    have : 2 ^ 10 * 116 * M ≤ D := by rw [hDdef]; linarith
    gcongr
  refine ⟨fun p y ↦ K0 * ‖av p y‖ ^ 2, fun p y ↦ by positivity,
    fun p ↦ (hav2 p).const_mul K0, fun p hp x ξ hξ ↦ ?_, ?_⟩
  · set s := p.I.length with hsdef
    have hs : 0 < s := r08_length_pos p.I
    have hvp : ValidTileS σ c p := hP.1.2.2.2.2.1 p hp
    have hτ := k14g_tau_close σ c γ p hγ hvp ξ hξ
    set τ := γ ξ
    have hmm : Measurable (fun ζ ↦ η (s * (ζ - τ))) :=
      hηc.measurable.comp (measurable_const.mul (measurable_id.sub_const τ))
    have hmb : ∀ ζ, ‖η (s * (ζ - τ))‖ ≤ M := fun ζ => by
      simpa using hM 0 (by norm_num) (s * (ζ - τ))
    have hsupp : ∀ ζ, η (s * (ζ - τ)) ≠ 0 → |s * (ζ - γ p.omega.center)| ≤ 45 := by
      intro ζ hne
      have hm : s * (ζ - τ) ∈ Icc (-29:ℝ) 29 := hη.2.2 (subset_tsupport _ hne)
      have h3 : |s * (ζ - τ)| ≤ 29 := abs_le.mpr hm
      have e : s * (ζ - γ p.omega.center) = s * (ζ - τ) + s * (τ - γ p.omega.center) := by ring
      have h4 : |s * (τ - γ p.omega.center)| ≤ 15 := by
        rw [abs_mul, abs_of_pos hs]; exact hτ
      rw [e]
      have := abs_add_le (s * (ζ - τ)) (s * (τ - γ p.omega.center))
      linarith
    have e : coeff (fun y ↦ horizontalMultiplier (fun ζ ↦ η (s * (ζ - τ))) f (point x y)) (φ p) =
        multiplier1 (fun ζ ↦ η (s * (ζ - τ))) (av p) x :=
      k14g_coeff _ hmm M hmb f (φ p) s (γ p.omega.center) hs hsupp x
    rw [e, k14g_conv_eq (av p) η ψS ψS.continuous ψS.integrable hK1 s τ x hs]
    -- pointwise bound and Cauchy--Schwarz
    set B : ℝ → ℝ := fun y ↦ ‖av p y‖
    set w : ℝ → ℝ := fun y ↦ 1 / (s * (1 + |x - y| / s) ^ 10)
    have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
    obtain ⟨hwi, hwint⟩ := k14e_wx_int s x hs
    have hwb : ∀ y, w y ≤ 1 / s := fun y => by
      have h1 : 1 ≤ (1 + |x - y| / s) ^ 10 :=
        one_le_pow₀ (by have h : 0 ≤ |x - y| / s := (by positivity); linarith)
      apply one_div_le_one_div_of_le hs
      nlinarith
    have hwc : Continuous w := by
      apply Continuous.div continuous_const (by fun_prop)
      intro y; positivity
    have hBc : Continuous B := (av p).continuous.norm
    have hwB2 : Integrable (fun y ↦ w y * B y ^ 2) := by
      refine ((hav2 p).bdd_mul (c := 1 / s) hwc.aestronglyMeasurable (ae_of_all _ fun y => ?_))
      rw [Real.norm_of_nonneg (hw0 y)]; exact hwb y
    have hstep : ‖∫ y, ((s⁻¹ : ℝ) : ℂ) * character (τ * y) * ψS (y / s) * av p (x - y)‖ ≤
        ∫ y, (D * w y) * B y := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_sub_left_eq_self _ volume x]
      refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) ?_ ?_
      · refine (hwB2.const_mul (D / 2)).add ((hwi.const_mul (D / 2))) |>.mono' ?_ ?_
        · exact ((hwc.const_mul D).aestronglyMeasurable.mul hBc.aestronglyMeasurable)
        · refine ae_of_all _ fun y => ?_
          have hB0 : 0 ≤ B y := norm_nonneg _
          rw [Real.norm_of_nonneg (by have := hw0 y; positivity)]
          have : B y ≤ (B y ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (B y - 1)]
          have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hD (hw0 y))
          calc _ ≤ _ := h2
            _ = _ := by simp only [Pi.add_apply]; ring
      · refine ae_of_all _ fun y => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
          norm_character, mul_one, sub_sub_cancel]
        have hd : ‖ψS ((x - y) / s)‖ ≤ D * (1 / (1 + |x - y| / s) ^ 10) := by
          have := hdec ((x - y) / s); rwa [abs_div, abs_of_pos hs] at this
        have hwy : s⁻¹ * (D * (1 / (1 + |x - y| / s) ^ 10)) = D * w y := by
          simp only [w]; field_simp
        calc s⁻¹ * ‖ψS ((x - y) / s)‖ * ‖av p y‖
            ≤ s⁻¹ * (D * (1 / (1 + |x - y| / s) ^ 10)) * B y := by
              gcongr
          _ = D * w y * B y := by rw [hwy]
    have hcs := k14e_cs (fun y => D * w y) B (fun y => mul_nonneg hD (hw0 y))
      (fun y => norm_nonneg _) (hwi.const_mul D)
      (by simpa [mul_assoc] using hwB2.const_mul D)
    have hX0 : 0 ≤ ∫ y, (D * w y) * B y :=
      integral_nonneg fun y => mul_nonneg (mul_nonneg hD (hw0 y)) (norm_nonneg _)
    calc _ ≤ (∫ y, (D * w y) * B y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep 2
      _ ≤ (∫ y, D * w y) * ∫ y, D * w y * B y ^ 2 := hcs
      _ = (D * Wc) * (D * ∫ y, w y * B y ^ 2) := by
          rw [integral_const_mul, hwint]
          congr 1
          rw [← integral_const_mul]; congr 1; funext y; ring
      _ ≤ K0 * ∫ y, w y * B y ^ 2 := by
          have hI : 0 ≤ ∫ y, w y * B y ^ 2 :=
            integral_nonneg fun y => mul_nonneg (hw0 y) (sq_nonneg _)
          have : D * Wc * D ≤ K0 := by rw [hK0def]; nlinarith
          nlinarith
      _ = ∫ y, K0 * ‖av p y‖ ^ 2 * w y := by
          rw [← integral_const_mul]; congr 1; funext y; ring
  · have h1 : ∀ p ∈ P, ∫ y, K0 * ‖av p y‖ ^ 2 = K0 * ∫ y, ‖av p y‖ ^ 2 := fun p _ =>
      integral_const_mul _ _
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    calc K0 * ∑ p ∈ P, ∫ y, ‖av p y‖ ^ 2 ≤ K0 * (CB * l2Sq f) :=
          mul_le_mul_of_nonneg_left (hbes σ c a γ P φ f hγ hP) hK0.le
      _ = K0 * CB * l2Sq f := by ring

lemma k15e2_len {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) : ∀ p ∈ P, 1 ≤ p.I.length := by
  intro p hp
  have h13 : 13 ≤ p.I.k := (hP.1.2.2.2.2.1 p hp).1
  show (1:ℝ) ≤ pow2 p.I.k
  unfold pow2
  exact one_le_zpow₀ (by norm_num) (by omega)

/-- The G-form envelope gives a pointwise bound `≤ C‖F‖²` (weight `≤ 1/|I| ≤ 1`). -/
lemma k15e2_Gpt {P : Finset Tile} {G : Tile → ℝ → ℝ} {C L : ℝ} (hG0 : ∀ p y, 0 ≤ G p y)
    (hGi : ∀ p, Integrable (G p)) (hsum : (∑ p ∈ P, ∫ y, G p y) ≤ C * L) {p : Tile}
    (hp : p ∈ P) (hs : 1 ≤ p.I.length) (x : ℝ) :
    ∫ y, G p y * (1 / (p.I.length * (1 + |x - y| / p.I.length) ^ 10)) ≤ C * L := by
  have hs0 : 0 < p.I.length := by linarith
  have hw : ∀ y, 1 / (p.I.length * (1 + |x - y| / p.I.length) ^ 10) ≤ 1 := by
    intro y
    have h0 : 0 ≤ |x - y| / p.I.length := by positivity
    have h1 : 1 ≤ (1 + |x - y| / p.I.length) ^ 10 := one_le_pow₀ (by linarith)
    rw [div_le_one (by positivity)]
    nlinarith
  calc _ ≤ ∫ y, G p y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ ?_) (hGi p)
          (Eventually.of_forall fun y ↦ ?_)
        · have := hG0 p y
          simp only [Pi.zero_apply]; positivity
        · have h1 := hG0 p y
          have h2 := hw y
          show G p y * _ ≤ G p y
          nlinarith
    _ ≤ ∑ q ∈ P, ∫ y, G q y :=
        Finset.single_le_sum (f := fun q ↦ ∫ y, G q y) (fun q _ ↦ integral_nonneg (hG0 q)) hp
    _ ≤ C * L := hsum

lemma k15e2_hm_smul (c : ℂ) (g : ℝ → ℂ) (F : Plane → ℂ) (z : Plane) :
    horizontalMultiplier (fun ζ ↦ c * g ζ) F z = c * horizontalMultiplier g F z := by
  unfold horizontalMultiplier multiplier1 inverse1
  simp_rw [mul_assoc]
  exact integral_const_mul c _

lemma k15e2_coeff_smul (c : ℂ) (h g : ℝ → ℂ) :
    coeff (fun y ↦ c * h y) g = c * coeff h g := by
  unfold coeff
  simp_rw [mul_assoc]
  exact integral_const_mul c _

end RectangleFourierSum.Internal.Discretization
