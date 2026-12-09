module

public import RectangleFourierSum.Grids

@[expose] public section

/-! # Maximal functions

Cube and strong (rectangle) maximal functions on the plane, with their basic
measurability and boundedness properties. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate FourierTransform
namespace RectangleFourierSum.Internal.Maximal
attribute [local instance] Classical.propDecidable

/-! ## Dyadic maximal function for an arbitrary measure -/

/-- The dyadic maximal function of `μ` for the fixed (shifted) grid `r` and the
    finite range `K` of generations: the largest `μ`-average of `|h|` over a
    grid cube of generation in `K` containing `x`. A cube with `μ Q = 0` has
    `∫⁻_Q |h| dμ = 0`, and `0 / 0 = 0` in `ℝ≥0∞`, so its average is zero. -/
def dyadicMaximalMeasure {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (h : X d → ℂ) (x : X d) : ℝ≥0∞ :=
  ⨆ (Q : Cube d) (_ : Q.grid = r ∧ Q.k ∈ K ∧ x ∈ Q.set),
    (∫⁻ y in Q.set, ‖h y‖ₑ ∂μ) / μ Q.set

/-- The dyadic maximal function of an `ℝ≥0∞`-valued function. -/
def m01Max {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ (Q : Cube d) (_ : Q.grid = r ∧ Q.k ∈ K ∧ x ∈ Q.set),
    (∫⁻ y in Q.set, g y ∂μ) / μ Q.set

/-- Grid cubes of generation in `K` whose average exceeds `a`. -/
def m01Good {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) : Set (Cube d) :=
  {Q | Q.grid = r ∧ Q.k ∈ K ∧ a < (∫⁻ y in Q.set, g y ∂μ) / μ Q.set}

/-- The maximal elements of `m01Good`. -/
def m01Top {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) : Set (Cube d) :=
  {Q | Q ∈ m01Good μ r K g a ∧ ∀ Q' ∈ m01Good μ r K g a,
    (∃ x, x ∈ Q.set ∧ x ∈ Q'.set) → Q'.k ≤ Q.k}

lemma m01_measurableSet_cube {d : ℕ} (Q : Cube d) : MeasurableSet Q.set := by
  have : Q.set = ⋂ i, (fun x : X d => x i) ⁻¹' (Q.axis i).set := by
    ext x; simp [Cube.set]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_Ico.preimage (by fun_prop)

lemma m01_nested {d : ℕ} (Q Q' : Cube d) (hg : Q.grid = Q'.grid) (hk : Q.k ≤ Q'.k) (x : X d)
    (hx : x ∈ Q.set) (hx' : x ∈ Q'.set) : Q.set ⊆ Q'.set := by
  intro y hy i
  rcases Cell.nested_aux (Q.axis i) (Q'.axis i) (by simp [Cube.axis, hg])
      (by simpa [Cube.axis] using hk) with h | h
  · exact absurd (hx' i) (Set.disjoint_left.mp h (hx i))
  · exact h (hy i)

lemma m01_lt_iff {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) (x : X d) :
    a < m01Max μ r K g x ↔ ∃ Q ∈ m01Good μ r K g a, x ∈ Q.set := by
  unfold m01Max m01Good
  simp only [lt_iSup_iff]
  constructor
  · rintro ⟨Q, ⟨hg, hk, hx⟩, h⟩; exact ⟨Q, ⟨hg, hk, h⟩, hx⟩
  · rintro ⟨Q, ⟨hg, hk, h⟩, hx⟩; exact ⟨Q, ⟨hg, hk, hx⟩, h⟩

lemma m01_level {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) :
    {x | a < m01Max μ r K g x} = ⋃ Q ∈ m01Good μ r K g a, Q.set := by
  ext x; simp only [Set.mem_iUnion, exists_prop]; exact m01_lt_iff μ r K g a x

lemma m01_measurable {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) : Measurable (m01Max μ r K g) := by
  refine measurable_of_Ioi fun a => ?_
  change MeasurableSet {x | a < m01Max μ r K g x}
  rw [m01_level]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun Q _ => m01_measurableSet_cube Q)

lemma m01_top_cover {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) :
    ⋃ Q ∈ m01Good μ r K g a, Q.set = ⋃ Q ∈ m01Top μ r K g a, Q.set := by
  apply subset_antisymm
  · intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨Q, hQ, hxQ⟩ := hx
    set T := K.filter (fun k => ∃ Q' ∈ m01Good μ r K g a, Q'.k = k ∧ x ∈ Q'.set) with hT
    have hQT : Q.k ∈ T := Finset.mem_filter.mpr ⟨hQ.2.1, Q, hQ, rfl, hxQ⟩
    have hne : T.Nonempty := ⟨_, hQT⟩
    obtain ⟨_, Q0, hQ0, hk0, hx0⟩ := Finset.mem_filter.mp (T.max'_mem hne)
    refine ⟨Q0, ⟨hQ0, fun Q' hQ' ⟨y, hy0, hy'⟩ => ?_⟩, hx0⟩
    by_contra hlt
    push Not at hlt
    have hsub := m01_nested Q0 Q' (hQ0.1.trans hQ'.1.symm) hlt.le y hy0 hy'
    have hmem : Q'.k ∈ T := Finset.mem_filter.mpr ⟨hQ'.2.1, Q', hQ', rfl, hsub hx0⟩
    have := T.le_max' _ hmem
    omega
  · exact Set.biUnion_mono (fun Q hQ => hQ.1) (fun _ _ => le_rfl)

lemma m01_top_disjoint {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) :
    (m01Top μ r K g a).PairwiseDisjoint Cube.set := by
  intro Q1 h1 Q2 h2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  have k1 := h1.2 Q2 h2.1 ⟨x, hx1, hx2⟩
  have k2 := h2.2 Q1 h1.1 ⟨x, hx2, hx1⟩
  exact hne (Cube.eq_of_k_eq Q1 Q2 x (h1.1.1.trans h2.1.1.symm) (le_antisymm k2 k1) hx1 hx2)

lemma m01_cube_le {d : ℕ} (μ : Measure (X d)) (g : X d → ℝ≥0∞) (Q : Cube d) (a : ℝ≥0∞)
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
lemma m01_weak {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ 0) :
    μ {x | a < m01Max μ r K g x} ≤ a⁻¹ * ∫⁻ y in {x | a < m01Max μ r K g x}, g y ∂μ := by
  rw [m01_level, m01_top_cover]
  have hc : (m01Top μ r K g a).Countable := Set.to_countable _
  have hd := m01_top_disjoint μ r K g a
  rw [measure_biUnion hc hd (fun Q _ => m01_measurableSet_cube Q),
    lintegral_biUnion hc (fun Q _ => m01_measurableSet_cube Q) hd, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun Q => m01_cube_le μ g Q.1 a ha Q.2.1.2.2

lemma m01_lintegral_Ioo (s : ℝ) (hs : 0 < s) (c : ℝ) (hc : 0 ≤ c) :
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

lemma m01_layer_point (s : ℝ) (hs : 0 < s) (m : ℝ≥0∞) :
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
          (m01_lintegral_Ioo s hs _ hq).symm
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
    rw [e, m01_lintegral_Ioo s hs _ hc, ← ENNReal.ofReal_rpow_of_nonneg hc hs.le,
      ENNReal.ofReal_toReal hm]

lemma m01_layer {d : ℕ} (μ : Measure (X d)) [SFinite μ] (F : X d → ℝ≥0∞) (hF : Measurable F)
    (s : ℝ) (hs : 0 < s) :
    ∫⁻ x, F x ^ s ∂μ = ∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal (s * t ^ (s - 1)) * μ {x | ENNReal.ofReal t < F x} := by
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (s * t ^ (s - 1)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc ∫⁻ x, F x ^ s ∂μ
      = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < F x}.indicator
          (fun t => ENNReal.ofReal (s * t ^ (s - 1))) t) ∂μ := by
        congr 1; funext x; rw [m01_layer_point s hs]
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, {t : ℝ | ENNReal.ofReal t < F x}.indicator
          (fun t => ENNReal.ofReal (s * t ^ (s - 1))) t ∂μ := by
        apply lintegral_lintegral_swap
        have hm : MeasurableSet {p : X d × ℝ | ENNReal.ofReal p.2 < F p.1} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst)
        exact ((hf.comp measurable_snd).indicator hm).aemeasurable
    _ = _ := by
        congr 1; funext t
        have hm : MeasurableSet {x | ENNReal.ofReal t < F x} :=
          measurableSet_lt measurable_const hF
        rw [← lintegral_indicator_const hm]
        rfl

lemma m01_key_identity (p t : ℝ) (hp : 1 < p) (ht : 0 < t) :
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

/-- Generic layer-cake bound: a refined weak-type estimate gives a strong bound. -/
lemma m01_strong_aux {d : ℕ} (μ : Measure (X d)) [SFinite μ] (F g G : X d → ℝ≥0∞)
    (hF : Measurable F) (hg : Measurable g) (hG : Measurable G) (c : ℝ≥0∞) (p : ℝ) (hp : 1 < p)
    (h : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < F x} ≤
      c * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < G x}, g x ∂μ) :
    ∫⁻ x, F x ^ p ∂μ ≤ c * ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, g x * G x ^ (p - 1) ∂μ := by
  have hp1 : 0 < p - 1 := by linarith
  set φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((p - 1) * t ^ (p - 1 - 1)) with hφ
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hSx : ∀ t : ℝ, MeasurableSet {x | ENNReal.ofReal t < G x} :=
    fun t => measurableSet_lt measurable_const hG
  rw [m01_layer μ F hF p (by linarith)]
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
        have E := m01_key_identity p t hp ht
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
        have hm : MeasurableSet {q : ℝ × X d | ENNReal.ofReal q.1 < G q.2} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hG.comp measurable_snd)
        exact ((measurable_const.mul (hg.comp measurable_snd)).mul
          ((hφm.comp measurable_fst).indicator hm)).aemeasurable
    _ = ∫⁻ x, c * ENNReal.ofReal (p / (p - 1)) * (g x * G x ^ (p - 1)) ∂μ := by
        congr 1; funext x
        have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < G x} :=
          ENNReal.measurable_ofReal measurableSet_Iio
        rw [lintegral_const_mul _ (hφm.indicator hm), m01_layer_point (p - 1) hp1]
        ring
    _ = _ := lintegral_const_mul _ (hg.mul (hG.pow_const _))

lemma m01_avg_split {d : ℕ} (μ : Measure (X d)) (g : X d → ℝ≥0∞) (b : ℝ≥0∞) (Q : Cube d) :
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

lemma m01_max_split {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (b : ℝ≥0∞) (x : X d) :
    m01Max μ r K g x ≤ m01Max μ r K ({y | b < g y}.indicator g) x + b := by
  unfold m01Max
  exact iSup₂_le fun Q hQ => (m01_avg_split μ g b Q).trans (add_le_add
    (le_iSup₂ (f := fun (Q : Cube d) (_ : Q.grid = r ∧ Q.k ∈ K ∧ x ∈ Q.set) =>
      (∫⁻ y in Q.set, {y | b < g y}.indicator g y ∂μ) / μ Q.set) Q hQ) le_rfl)

lemma m01_marc {d : ℕ} (μ : Measure (X d)) (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    μ {x | ENNReal.ofReal t < m01Max μ r K g x} ≤
      2 * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < 2 * g x}, g x ∂μ := by
  set τ := ENNReal.ofReal t with hτ
  set b := τ / 2 with hb
  have hb0 : b ≠ 0 := by simp [b, τ, ht]
  have hbt : b ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top two_ne_zero
  set gb := {y | b < g y}.indicator g with hgb
  have hsub : {x | τ < m01Max μ r K g x} ⊆ {x | b < m01Max μ r K gb x} := by
    intro x hx
    have h1 := m01_max_split μ r K g b x
    have : b + b < m01Max μ r K gb x + b := by
      rw [hb, ENNReal.add_halves]; exact lt_of_lt_of_le hx h1
    exact (ENNReal.add_lt_add_iff_right hbt).mp this
  have hset : {y | b < g y} = {x | τ < 2 * g x} := by
    ext y
    show b < g y ↔ τ < 2 * g y
    rw [hb, ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  calc μ {x | τ < m01Max μ r K g x} ≤ μ {x | b < m01Max μ r K gb x} := measure_mono hsub
    _ ≤ b⁻¹ * ∫⁻ y in {x | b < m01Max μ r K gb x}, gb y ∂μ := m01_weak μ r K gb b hb0
    _ ≤ b⁻¹ * ∫⁻ y, gb y ∂μ := by gcongr; exact Measure.restrict_le_self
    _ = b⁻¹ * ∫⁻ y in {y | b < g y}, g y ∂μ := by
        rw [hgb, lintegral_indicator (measurableSet_lt measurable_const hg)]
    _ = _ := by
        rw [hset, hb, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
          div_eq_mul_inv]

lemma m01_finite {d : ℕ} (μ : Measure (X d)) [SFinite μ] (r : Fin d → Fin 3) (K : Finset ℤ)
    (g : X d → ℝ≥0∞) (hg : Measurable g) (p : ℝ) (hp : 1 < p)
    (hA : ∫⁻ x, g x ^ p ∂μ < ∞) : ∫⁻ x, m01Max μ r K g x ^ p ∂μ < ∞ := by
  have key := m01_strong_aux μ (m01Max μ r K g) g (fun x => 2 * g x) (m01_measurable μ r K g)
    hg (measurable_const.mul hg) 2 p hp (fun t ht => m01_marc μ r K g hg t ht)
  have e : ∫⁻ x, g x * (2 * g x) ^ (p - 1) ∂μ = 2 ^ (p - 1) * ∫⁻ x, g x ^ p ∂μ := by
    rw [← lintegral_const_mul _ (hg.pow_const _)]
    congr 1; funext x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p - 1)]
    have : g x ^ p = g x ^ (1:ℝ) * g x ^ (p - 1) := by
      rw [← ENNReal.rpow_add_of_nonneg (x := g x) _ _ zero_le_one (by linarith)]
      congr 1; ring
    rw [this, ENNReal.rpow_one]; ring
  rw [e] at key
  refine lt_of_le_of_lt key ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by norm_num)) hA)

/-- Weak (1,1) with constant 1 and strong (p,p) with constant `p'`, for
    every locally finite measure, every fixed grid, and every finite range of
    generations; the constants are explicit, hence independent of `μ`, `r`, `K`. -/
theorem dyadic_maximal_arbitrary_measure (d : ℕ) (μ : Measure (X d))
    [IsLocallyFiniteMeasure μ] (r : Fin d → Fin 3) (K : Finset ℤ) (h : X d → ℂ)
    (hh : AEStronglyMeasurable h μ) :
    Measurable (dyadicMaximalMeasure μ r K h) ∧
    (∀ a : ℝ, 0 < a →
      μ {x | ENNReal.ofReal a < dyadicMaximalMeasure μ r K h x} ≤
        (ENNReal.ofReal a)⁻¹ * ∫⁻ y, ‖h y‖ₑ ∂μ) ∧
    (∀ p : ℝ, 1 < p →
      nonnegativeLpNorm μ p (dyadicMaximalMeasure μ r K h) ≤
        ENNReal.ofReal (p / (p - 1)) * eLpNorm h (ENNReal.ofReal p) μ) := by
  refine ⟨m01_measurable μ r K _, fun a ha => ?_, fun p hp => ?_⟩
  · have h1 := m01_weak μ r K (fun y => ‖h y‖ₑ) (ENNReal.ofReal a) (by simpa using ha)
    exact h1.trans (by gcongr; exact Measure.restrict_le_self)
  · have hae : AEMeasurable (fun y => ‖h y‖ₑ) μ := hh.enorm
    set g := hae.mk _ with hgdef
    have hgm : Measurable g := hae.measurable_mk
    have hgeq : (fun y => ‖h y‖ₑ) =ᵐ[μ] g := hae.ae_eq_mk
    have hMeq : dyadicMaximalMeasure μ r K h = m01Max μ r K g := by
      funext x
      unfold dyadicMaximalMeasure m01Max
      congr 1; funext Q; congr 1; funext _
      rw [lintegral_congr_ae (ae_restrict_of_ae hgeq)]
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have hnorm : eLpNorm h (ENNReal.ofReal p) μ = (∫⁻ y, g y ^ p ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hh,
        ENNReal.toReal_ofReal hp0.le]
      congr 1
      exact lintegral_congr_ae (hgeq.mono fun y hy => by simp only at hy ⊢; rw [hy])
    rw [hMeq, hnorm]
    unfold nonnegativeLpNorm
    set I := ∫⁻ x, m01Max μ r K g x ^ p ∂μ with hI
    set A := ∫⁻ y, g y ^ p ∂μ with hAdef
    set q := p / (p - 1) with hqdef
    have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    have hq0 : 0 < q := div_pos hp0 hp1
    have hMm := m01_measurable μ r K g
    have hDoob : I ≤ ENNReal.ofReal q * ∫⁻ x, g x * m01Max μ r K g x ^ (p - 1) ∂μ := by
      have := m01_strong_aux μ (m01Max μ r K g) g (m01Max μ r K g) hMm hgm hMm 1 p hp
        (fun t ht => by rw [one_mul]; exact m01_weak μ r K g _ (by simpa using ht))
      simpa using this
    have hHold : ∫⁻ x, g x * m01Max μ r K g x ^ (p - 1) ∂μ ≤ A ^ (1 / p) * I ^ (1 / q) := by
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hgm.aemeasurable
        (hMm.pow_const (p - 1)).aemeasurable
      have e : ∫⁻ a, (m01Max μ r K g a ^ (p - 1)) ^ q ∂μ = I := by
        congr 1; funext a; rw [← ENNReal.rpow_mul]; congr 1; rw [hqdef]; field_simp
      rw [e] at this; exact this
    have hq1 : 1 / p + 1 / q = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
    have hmain : I ≤ ENNReal.ofReal q * A ^ (1 / p) * I ^ (1 / q) :=
      hDoob.trans (by rw [mul_assoc]; gcongr)
    have hq' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    rcases eq_or_ne I 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
    rcases eq_or_ne I ⊤ with ht | ht
    · have hA : A = ⊤ := by
        by_contra hA
        exact (m01_finite μ r K g hgm p hp (lt_top_iff_ne_top.mpr hA)).ne ht
      rw [hA, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top hq']; exact le_top
    · have hsplit : I ^ (1 / p) * I ^ (1 / q) = I := by
        rw [← ENNReal.rpow_add _ _ h0 ht, hq1, ENNReal.rpow_one]
      have hq0' : I ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) ht).ne'
      have hqt : I ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ht
      refine (ENNReal.mul_le_mul_iff_left hq0' hqt).mp ?_
      rw [hsplit]; exact hmain

/-! ## Intervals, cubes and the strong maximal function -/

/-- Weak type (1,1) of an `ℝ≥0∞`-valued operator on measurable inputs, constant `C`. -/
def WeakOneOne {Y E : Type*} [MeasureSpace Y] [NormedAddCommGroup E] [MeasurableSpace E]
    (M : (Y → E) → Y → ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ f : Y → E, Measurable f → ∀ a : ℝ, 0 < a →
    volume {x | ENNReal.ofReal a < M f x} ≤ ENNReal.ofReal (C / a) * ∫⁻ y, ‖f y‖ₑ

/-- Strong type (p,p) of an `ℝ≥0∞`-valued operator on measurable inputs, constant `C`. -/
def StrongPP {Y E : Type*} [MeasureSpace Y] [NormedAddCommGroup E] [MeasurableSpace E]
    (M : (Y → E) → Y → ℝ≥0∞) (p C : ℝ) : Prop :=
  ∀ f : Y → E, Measurable f →
    nonnegativeLpNorm volume p (M f) ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- The full `uncentered_and_strong_maximal_bounds` package for one operator: measurable output, weak (1,1),
    strong (p,p) for every `1 < p < ∞`, and strong norm `≤ C p'` uniformly for
    `1 < p ≤ 2`. -/
def UncenteredBounds {Y E : Type*} [MeasureSpace Y] [NormedAddCommGroup E] [MeasurableSpace E]
    (M : (Y → E) → Y → ℝ≥0∞) : Prop :=
  (∀ f : Y → E, Measurable f → Measurable (M f)) ∧
  (∃ C > 0, WeakOneOne M C) ∧
  (∀ p : ℝ, 1 < p → ∃ C > 0, StrongPP M p C) ∧
  (∃ C > 0, ∀ p : ℝ, 1 < p → p ≤ 2 → StrongPP M p (C * (p / (p - 1))))

/-- One-dimensional uncentered maximal function of an `ℝ≥0∞`-valued function
    (same closed intervals as `maximal1`). -/
def maximal1E (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b) (_ : x ∈ Icc a b),
    (∫⁻ y in Icc a b, g y) / ENNReal.ofReal (b - a)

/-- `M^{(2)} f`: the maximal function in the second variable, first variable fixed. -/
def secondMaximal (f : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  maximal1E (fun y ↦ ENNReal.ofReal |f (point (x 0) y)|) (x 1)

/-- `M^{(1)} G`: the maximal function in the first variable, second variable fixed. -/
def firstMaximalE (G : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  maximal1E (fun y ↦ G (point y (x 1))) (x 0)

lemma m02_layer {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] (F : Y → ℝ≥0∞)
    (hF : Measurable F) (s : ℝ) (hs : 0 < s) :
    ∫⁻ x, F x ^ s ∂μ = ∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal (s * t ^ (s - 1)) * μ {x | ENNReal.ofReal t < F x} := by
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (s * t ^ (s - 1)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc ∫⁻ x, F x ^ s ∂μ
      = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < F x}.indicator
          (fun t => ENNReal.ofReal (s * t ^ (s - 1))) t) ∂μ := by
        congr 1; funext x; rw [m01_layer_point s hs]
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

lemma m02_strong_aux {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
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
  rw [m02_layer μ F hF p (by linarith)]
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
        have E := m01_key_identity p t hp ht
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
        rw [lintegral_const_mul _ (hφm.indicator hm), m01_layer_point (p - 1) hp1]
        ring
    _ = _ := lintegral_const_mul _ (hg.mul (hG.pow_const _))

/-- Refined weak type `μ{F > t} ≤ c t⁻¹ ∫_{c' g > t} g` gives the `L^p` integral bound. -/
lemma m02_int_of_refined {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (F g : Y → ℝ≥0∞) (hF : Measurable F) (hg : Measurable g) (c c' : ℝ) (hc : 0 ≤ c)
    (hc' : 0 ≤ c') (p : ℝ) (hp : 1 < p)
    (h : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < F x} ≤
      ENNReal.ofReal c * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal t < ENNReal.ofReal c' * g x}, g x ∂μ) :
    ∫⁻ x, F x ^ p ∂μ ≤
      ENNReal.ofReal (c * c' ^ (p - 1) * (p / (p - 1))) * ∫⁻ x, g x ^ p ∂μ := by
  have key := m02_strong_aux μ F g (fun x => ENNReal.ofReal c' * g x) hF hg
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

lemma m02_norm_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (F : Y → ℝ≥0∞) (A : ℝ≥0∞)
    (K : ℝ) (hK : 0 ≤ K) (p : ℝ) (hp : 0 < p)
    (h : ∫⁻ x, F x ^ p ∂μ ≤ ENNReal.ofReal K * A) :
    nonnegativeLpNorm μ p F ≤ ENNReal.ofReal (K ^ (1 / p)) * A ^ (1 / p) := by
  unfold nonnegativeLpNorm
  have hp' : 0 ≤ 1 / p := by positivity
  calc (∫⁻ x, F x ^ p ∂μ) ^ (1 / p) ≤ (ENNReal.ofReal K * A) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h hp'
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ENNReal.ofReal_rpow_of_nonneg hK hp']

lemma m02_const_bound (B c' p : ℝ) (hB : 1 ≤ B) (hc' : 1 ≤ c') (hBc : c' ≤ B) (hp : 1 < p)
    (hp2 : p ≤ 2) : (B * c' ^ (p - 1) * (p / (p - 1))) ^ (1 / p) ≤ B * B * (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / (p - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h1 : c' ^ (p - 1) ≤ B := by
    calc c' ^ (p - 1) ≤ c' ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hc' (by linarith)
      _ = c' := Real.rpow_one c'
      _ ≤ B := hBc
  have hX : 1 ≤ B * c' ^ (p - 1) * (p / (p - 1)) := by
    have : 1 ≤ c' ^ (p - 1) := Real.one_le_rpow hc' (by linarith)
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hle1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  calc (B * c' ^ (p - 1) * (p / (p - 1))) ^ (1 / p)
      ≤ (B * c' ^ (p - 1) * (p / (p - 1))) ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX hle1
    _ = B * c' ^ (p - 1) * (p / (p - 1)) := Real.rpow_one _
    _ ≤ B * B * (p / (p - 1)) := by gcongr

/-- The whole `UncenteredBounds` package from measurability and a refined weak estimate. -/
lemma m02_package {Y E : Type*} [MeasureSpace Y] [SFinite (volume : Measure Y)]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (M : (Y → E) → Y → ℝ≥0∞) (c c' : ℝ) (hc : 1 ≤ c) (hc' : 1 ≤ c') (hcc : c' ≤ c)
    (hsm : ∀ f : Y → E, Measurable f → AEStronglyMeasurable f volume)
    (hen : ∀ f : Y → E, Measurable f → Measurable fun y => ‖f y‖ₑ)
    (hmeas : ∀ f : Y → E, Measurable f → Measurable (M f))
    (href : ∀ f : Y → E, Measurable f → ∀ t : ℝ, 0 < t →
      volume {x | ENNReal.ofReal t < M f x} ≤ ENNReal.ofReal c * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal t < ENNReal.ofReal c' * ‖f x‖ₑ}, ‖f x‖ₑ) :
    UncenteredBounds M := by
  have hstrong : ∀ p : ℝ, 1 < p → ∀ f : Y → E, Measurable f →
      nonnegativeLpNorm volume p (M f) ≤
        ENNReal.ofReal ((c * c' ^ (p - 1) * (p / (p - 1))) ^ (1 / p)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
    intro p hp f hf
    have hp0 : 0 < p := by linarith
    have hK : 0 ≤ c * c' ^ (p - 1) * (p / (p - 1)) :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
        (div_nonneg hp0.le (by linarith))
    have hI := m02_int_of_refined volume (M f) (fun y => ‖f y‖ₑ) (hmeas f hf) (hen f hf) c c'
      (by linarith) (by linarith) p hp (href f hf)
    have hn := m02_norm_le volume (M f) _ _ hK p hp0 hI
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      (hsm f hf), ENNReal.toReal_ofReal hp0.le]
    exact hn
  refine ⟨hmeas, ⟨c, by linarith, fun f hf a ha => ?_⟩, fun p hp => ?_, ⟨c * c, by nlinarith,
    fun p hp hp2 f hf => (hstrong p hp f hf).trans ?_⟩⟩
  · have h1 := href f hf a ha
    refine h1.trans ?_
    rw [ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv]
    gcongr
    exact Measure.restrict_le_self
  · refine ⟨(c * c' ^ (p - 1) * (p / (p - 1))) ^ (1 / p), ?_, hstrong p hp⟩
    have hp0 : 0 < p := by linarith
    apply Real.rpow_pos_of_pos
    refine mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)) ?_
    exact div_pos hp0 (by linarith)
  · gcongr
    exact m02_const_bound c c' p hc hc' hcc hp hp2

/-! ### Perturbation of the normalising length -/

lemma m02_perturb (φ : ℝ → ℝ) (hφ : Continuous φ) (s0 : ℝ) (I τ : ℝ≥0∞)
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

lemma m02_set_eq {d : ℕ} (Q : Cube d) :
    Q.set = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico (Q.axis i).left ((Q.axis i).left + Q.side)) := by
  ext x
  simp only [Cube.set, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma m02_volume {d : ℕ} (Q : Cube d) : volume Q.set = ENNReal.ofReal Q.vol := by
  rw [m02_set_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Cube.vol, ENNReal.ofReal_pow (show 0 ≤ Q.side from (pow2_pos _).le)]

def m02CubeSet {d : ℕ} (a : X d) (h : ℝ) : Set (X d) := {y | ∀ i, |y i - a i| ≤ h}

def m02CubeMax {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ (a : X d) (h : ℝ) (_ : 0 < h) (_ : ∀ i, |x i - a i| ≤ h),
    (∫⁻ y in m02CubeSet a h, g y) / ENNReal.ofReal ((2 * h) ^ d)

lemma m02_cubeMaximal_eq {d : ℕ} (f : X d → ℝ) :
    cubeMaximal f = m02CubeMax (fun y => ‖f y‖ₑ) := by
  funext x
  unfold cubeMaximal m02CubeMax m02CubeSet
  simp only [Real.enorm_eq_ofReal_abs]

lemma m02_avg_le_cubeMax {d : ℕ} (g : X d → ℝ≥0∞) (x a : X d) (h : ℝ) (hh : 0 < h)
    (hx : ∀ i, |x i - a i| ≤ h) :
    (∫⁻ y in m02CubeSet a h, g y) / ENNReal.ofReal ((2 * h) ^ d) ≤ m02CubeMax g x := by
  unfold m02CubeMax
  exact le_iSup_of_le a (le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le hx le_rfl)))

lemma m02_exists_cube {d : ℕ} (a : X d) (h : ℝ) (hh : 0 < h) :
    ∃ Q : Cube d, m02CubeSet a h ⊆ Q.set ∧ volume Q.set ≤ ENNReal.ofReal ((12 * h) ^ d) := by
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
  · rw [m02_volume, Cube.vol, Cube.side]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (pow2_pos k).le
    show pow2 k ≤ 12 * h
    rw [hpk, hpk2]; linarith

/-- The dyadic maximal function over all grids and all generations. -/
def m02D {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ (Q : Cube d) (_ : x ∈ Q.set), (∫⁻ y in Q.set, g y) / volume Q.set

lemma m02_cubeMax_le {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) :
    m02CubeMax g x ≤ ENNReal.ofReal (6 ^ d) * m02D g x := by
  unfold m02CubeMax
  refine iSup_le fun a => iSup_le fun h => iSup_le fun hh => iSup_le fun hx => ?_
  obtain ⟨Q, hsub, hvol⟩ := m02_exists_cube a h hh
  have hxQ : x ∈ Q.set := hsub hx
  have h6 : ENNReal.ofReal (6 ^ d) ≠ 0 := by simp
  have e : ENNReal.ofReal ((12 * h) ^ d) = ENNReal.ofReal (6 ^ d) * ENNReal.ofReal ((2 * h) ^ d) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]; ring_nf
  calc (∫⁻ y in m02CubeSet a h, g y) / ENNReal.ofReal ((2 * h) ^ d)
      = ENNReal.ofReal (6 ^ d) * ((∫⁻ y in m02CubeSet a h, g y) / ENNReal.ofReal ((12 * h) ^ d)) := by
        rw [e, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h6 ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (6 ^ d) * ((∫⁻ y in Q.set, g y) / volume Q.set) := by
        gcongr
    _ ≤ _ := by
        gcongr
        unfold m02D
        exact le_iSup₂_of_le (f := fun (Q : Cube d) (_ : x ∈ Q.set) =>
          (∫⁻ y in Q.set, g y) / volume Q.set) Q hxQ le_rfl

lemma m02_D_weak {d : ℕ} (g : X d → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < m02D g x} ≤
      3 ^ d * (2 * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < 2 * g x}, g x) := by
  set S : (Fin d → Fin 3) → ℕ → Set (X d) := fun r N =>
    {x | ENNReal.ofReal t < m01Max volume r (Finset.Icc (-(N:ℤ)) N) g x} with hS
  have hsub : {x | ENNReal.ofReal t < m02D g x} ⊆ ⋃ r, ⋃ N, S r N := by
    intro x hx
    simp only [Set.mem_ofPred_eq, m02D, lt_iSup_iff] at hx
    obtain ⟨Q, hxQ, hlt⟩ := hx
    simp only [Set.mem_iUnion]
    refine ⟨Q.grid, Q.k.natAbs, ?_⟩
    show ENNReal.ofReal t < m01Max volume Q.grid (Finset.Icc (-(Q.k.natAbs:ℤ)) Q.k.natAbs) g x
    unfold m01Max
    refine lt_of_lt_of_le hlt ?_
    refine le_iSup₂_of_le (f := fun (Q' : Cube d)
      (_ : Q'.grid = Q.grid ∧ Q'.k ∈ Finset.Icc (-(Q.k.natAbs:ℤ)) Q.k.natAbs ∧ x ∈ Q'.set) =>
        (∫⁻ y in Q'.set, g y) / volume Q'.set) Q ⟨rfl, ?_, hxQ⟩ le_rfl
    simp only [Finset.mem_Icc]; omega
  have hmono : ∀ r, Monotone (S r) := by
    intro r N M hNM x hx
    simp only [hS, Set.mem_ofPred_eq] at hx ⊢
    refine lt_of_lt_of_le hx ?_
    unfold m01Max
    refine iSup₂_mono' fun Q hQ => ⟨Q, ⟨hQ.1, ?_, hQ.2.2⟩, le_rfl⟩
    have := Finset.mem_Icc.mp hQ.2.1
    simp only [Finset.mem_Icc]; omega
  calc volume {x | ENNReal.ofReal t < m02D g x} ≤ volume (⋃ r, ⋃ N, S r N) := measure_mono hsub
    _ ≤ ∑ r, volume (⋃ N, S r N) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _r : Fin d → Fin 3,
          2 * (ENNReal.ofReal t)⁻¹ * ∫⁻ x in {x | ENNReal.ofReal t < 2 * g x}, g x := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [(hmono r).measure_iUnion]
        exact iSup_le fun N => m01_marc volume r _ g hg t ht
    _ = _ := by simp

lemma m02_cube_refined {d : ℕ} (g : X d → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < m02CubeMax g x} ≤
      ENNReal.ofReal (2 * 18 ^ d) * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ d) * g x}, g x := by
  set s : ℝ≥0∞ := ENNReal.ofReal (6 ^ d) with hs
  have hs0 : s ≠ 0 := by simp [hs]
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht' : 0 < t / 6 ^ d := by positivity
  have hdiv : ENNReal.ofReal (t / 6 ^ d) = ENNReal.ofReal t / s := by
    rw [hs, ENNReal.ofReal_div_of_pos (by positivity)]
  have hsub : {x | ENNReal.ofReal t < m02CubeMax g x} ⊆
      {x | ENNReal.ofReal (t / 6 ^ d) < m02D g x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hdiv]
    exact ENNReal.div_lt_of_lt_mul' (lt_of_lt_of_le hx (m02_cubeMax_le g x))
  have hset : {x | ENNReal.ofReal (t / 6 ^ d) < 2 * g x} =
      {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ d) * g x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [hdiv, ENNReal.div_lt_iff (Or.inl hs0) (Or.inl hst),
      ENNReal.ofReal_mul (by norm_num), ← hs]
    simp only [ENNReal.ofReal_ofNat]
    constructor <;> intro h <;> [skip; skip] <;> (convert h using 1; ring)
  calc volume {x | ENNReal.ofReal t < m02CubeMax g x}
      ≤ volume {x | ENNReal.ofReal (t / 6 ^ d) < m02D g x} := measure_mono hsub
    _ ≤ 3 ^ d * (2 * (ENNReal.ofReal (t / 6 ^ d))⁻¹ *
          ∫⁻ x in {x | ENNReal.ofReal (t / 6 ^ d) < 2 * g x}, g x) := m02_D_weak g hg _ ht'
    _ = _ := by
        rw [hset, hdiv, ENNReal.inv_div (Or.inl hst) (Or.inl hs0), div_eq_mul_inv]
        have e : ENNReal.ofReal (2 * 18 ^ d) = 3 ^ d * 2 * s := by
          rw [hs, show (18:ℝ) ^ d = 3 ^ d * 6 ^ d by rw [← mul_pow]; norm_num,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
          simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
          ring
        rw [e]; ring

lemma m02_cubeMax_open {d : ℕ} (g : X d → ℝ≥0∞) (τ : ℝ≥0∞) :
    IsOpen {x | τ < m02CubeMax g x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  simp only [Set.mem_ofPred_eq, m02CubeMax, lt_iSup_iff] at hx
  obtain ⟨a, h, hh, hxa, hlt⟩ := hx
  obtain ⟨δ, hδ, hδ'⟩ := m02_perturb (fun s => (2 * s) ^ d) (by fun_prop) h _ τ hlt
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
  refine lt_of_lt_of_le h1 (le_trans ?_ (m02_avg_le_cubeMax g x' a (h + δ / 2) (by positivity) hx'a))
  gcongr
  intro y hy i
  linarith [hy i]

lemma m02_cubeMax_measurable {d : ℕ} (g : X d → ℝ≥0∞) : Measurable (m02CubeMax g) :=
  measurable_of_Ioi fun τ => (m02_cubeMax_open g τ).measurableSet

/-! ### Cubes: the package -/

lemma m02_cube_bounds (d : ℕ) : UncenteredBounds (cubeMaximal (d := d)) := by
  refine m02_package _ (2 * 18 ^ d) (2 * 6 ^ d) ?_ ?_ ?_ (fun f hf => hf.aestronglyMeasurable)
    (fun f hf => hf.enorm) (fun f _ => by rw [m02_cubeMaximal_eq]; exact m02_cubeMax_measurable _)
    (fun f hf t ht => by rw [m02_cubeMaximal_eq]; exact m02_cube_refined _ hf.enorm t ht)
  · have : (1:ℝ) ≤ 18 ^ d := one_le_pow₀ (by norm_num)
    linarith
  · have : (1:ℝ) ≤ 6 ^ d := one_le_pow₀ (by norm_num)
    linarith
  · have : (6:ℝ) ^ d ≤ 18 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    linarith

/-! ### The one-dimensional operator `maximal1E` -/

lemma m02_avg_le_max1E (g : ℝ → ℝ≥0∞) (x a b : ℝ) (hab : a < b) (hx : x ∈ Icc a b) :
    (∫⁻ y in Icc a b, g y) / ENNReal.ofReal (b - a) ≤ maximal1E g x := by
  unfold maximal1E
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))

lemma m02_int_le_max1E (g : ℝ → ℝ≥0∞) (x a b : ℝ) (hab : a < b) (hx : x ∈ Icc a b) :
    ∫⁻ y in Icc a b, g y ≤ ENNReal.ofReal (b - a) * maximal1E g x := by
  have h := m02_avg_le_max1E g x a b hab hx
  rw [ENNReal.div_le_iff (by simpa using hab) ENNReal.ofReal_ne_top, mul_comm] at h
  exact h

lemma m02_max1_rat (g : ℝ → ℝ≥0∞) (x : ℝ) :
    maximal1E g x = ⨆ q : ℚ × ℚ,
      if ((q.1 : ℚ) : ℝ) < ((q.2 : ℚ) : ℝ) ∧ x ∈ Icc ((q.1 : ℚ) : ℝ) ((q.2 : ℚ) : ℝ) then
        (∫⁻ y in Icc ((q.1 : ℚ) : ℝ) ((q.2 : ℚ) : ℝ), g y) /
          ENNReal.ofReal (((q.2 : ℚ) : ℝ) - ((q.1 : ℚ) : ℝ)) else 0 := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro τ hτ
    simp only [maximal1E, lt_iSup_iff] at hτ
    obtain ⟨a, b, hab, hx, hlt⟩ := hτ
    obtain ⟨δ, hδ, hδ'⟩ := m02_perturb (fun s => b - a + 2 * s) (by fun_prop) 0 _ τ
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
    · exact m02_avg_le_max1E g x _ _ h.1 h.2
    · exact bot_le

lemma m02_max1_measurable (g : ℝ → ℝ≥0∞) : Measurable (maximal1E g) := by
  have e : maximal1E g = fun x => _ := funext (m02_max1_rat g)
  rw [e]
  refine Measurable.iSup fun q => ?_
  by_cases hq : ((q.1 : ℚ) : ℝ) < ((q.2 : ℚ) : ℝ)
  · simp only [hq, true_and]
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  · simp only [hq, false_and, ite_false]
    exact measurable_const

lemma m02_joint (Φ : ℝ → ℝ → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun x : Plane => maximal1E (Φ (x 0)) (x 1) := by
  have e : (fun x : Plane => maximal1E (Φ (x 0)) (x 1)) = fun x => _ :=
    funext fun x => m02_max1_rat (Φ (x 0)) (x 1)
  rw [e]
  refine Measurable.iSup fun q => ?_
  by_cases hq : ((q.1 : ℚ) : ℝ) < ((q.2 : ℚ) : ℝ)
  · simp only [hq, true_and]
    have h0 : Measurable fun x : Plane => x 0 := by fun_prop
    have h1 : Measurable fun x : Plane => x 1 := by fun_prop
    refine Measurable.ite (measurableSet_Icc.preimage h1) ?_ measurable_const
    refine Measurable.div_const ?_ _
    exact (Measurable.lintegral_prod_right' (ν := volume.restrict (Icc ((q.1 : ℚ) : ℝ) ((q.2 : ℚ) : ℝ)))
      hΦ).comp h0
  · simp only [hq, false_and, ite_false]
    exact measurable_const

/-! ### Transfer between `ℝ` and `X 1` -/

def m02E1 : X 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma m02_E1_mp : MeasurePreserving m02E1 :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

lemma m02_max1E_le_cube (g : ℝ → ℝ≥0∞) (x : ℝ) :
    maximal1E g x ≤ m02CubeMax (fun z => g (m02E1 z)) (m02E1.symm x) := by
  unfold maximal1E
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
  set c : X 1 := m02E1.symm ((a + b) / 2) with hc
  have hci : ∀ i : Fin 1, c i = (a + b) / 2 := fun i => rfl
  have hxi : ∀ i : Fin 1, m02E1.symm x i = x := fun i => rfl
  have hset : m02E1 ⁻¹' Icc a b = m02CubeSet c ((b - a) / 2) := by
    ext z
    simp only [Set.mem_preimage, m02CubeSet, Set.mem_ofPred_eq, Fin.forall_fin_one, hci,
      Set.mem_Icc]
    change a ≤ z 0 ∧ z 0 ≤ b ↔ _
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hint : ∫⁻ y in Icc a b, g y = ∫⁻ z in m02CubeSet c ((b - a) / 2), g (m02E1 z) := by
    rw [← hset, m02_E1_mp.setLIntegral_comp_preimage_emb m02E1.measurableEmbedding]
  have hden : ENNReal.ofReal (b - a) = ENNReal.ofReal ((2 * ((b - a) / 2)) ^ 1) := by
    congr 1; ring
  rw [hint, hden]
  refine m02_avg_le_cubeMax _ _ c _ (by linarith) fun i => ?_
  rw [hxi, hci, abs_le]
  constructor <;> linarith [hx.1, hx.2]

lemma m02_max1_refined (g : ℝ → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < maximal1E g x} ≤
      ENNReal.ofReal (2 * 18 ^ 1) * (ENNReal.ofReal t)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ 1) * g x}, g x := by
  set G : X 1 → ℝ≥0∞ := fun z => g (m02E1 z) with hG
  have hGm : Measurable G := hg.comp m02E1.measurable
  have hsub : {x | ENNReal.ofReal t < maximal1E g x} ⊆
      m02E1.symm ⁻¹' {z | ENNReal.ofReal t < m02CubeMax G z} := by
    intro x hx
    exact lt_of_lt_of_le hx (m02_max1E_le_cube g x)
  have hpre : volume (m02E1.symm ⁻¹' {z | ENNReal.ofReal t < m02CubeMax G z}) =
      volume {z | ENNReal.ofReal t < m02CubeMax G z} :=
    m02_E1_mp.symm.measure_preimage
      (measurableSet_lt measurable_const (m02_cubeMax_measurable G)).nullMeasurableSet
  have hset : {z : X 1 | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ 1) * G z} =
      m02E1 ⁻¹' {x | ENNReal.ofReal t < ENNReal.ofReal (2 * 6 ^ 1) * g x} := rfl
  calc volume {x | ENNReal.ofReal t < maximal1E g x}
      ≤ volume {z | ENNReal.ofReal t < m02CubeMax G z} := (measure_mono hsub).trans hpre.le
    _ ≤ _ := m02_cube_refined G hGm t ht
    _ = _ := by
        rw [hset, m02_E1_mp.setLIntegral_comp_preimage_emb m02E1.measurableEmbedding]

lemma m02_maximal1_eq (f : ℝ → ℂ) : maximal1 f = maximal1E (fun y => ‖f y‖ₑ) := by
  funext x
  unfold maximal1 maximal1E
  simp only [ofReal_norm]

lemma m02_maximal1_bounds : UncenteredBounds maximal1 := by
  refine m02_package _ (2 * 18 ^ 1) (2 * 6 ^ 1) (by norm_num) (by norm_num) (by norm_num)
    (fun f hf => hf.aestronglyMeasurable)
    (fun f hf => hf.enorm) (fun f _ => by rw [m02_maximal1_eq]; exact m02_max1_measurable _)
    (fun f hf t ht => by rw [m02_maximal1_eq]; exact m02_max1_refined _ hf.enorm t ht)

/-- One-dimensional `L^p` integral bound for `maximal1E`. -/
lemma m02_max1_int (g : ℝ → ℝ≥0∞) (hg : Measurable g) (p : ℝ) (hp : 1 < p) :
    ∫⁻ x, maximal1E g x ^ p ≤
      ENNReal.ofReal ((2 * 18 ^ 1) * (2 * 6 ^ 1) ^ (p - 1) * (p / (p - 1))) * ∫⁻ x, g x ^ p :=
  m02_int_of_refined volume (maximal1E g) g (m02_max1_measurable g) hg _ _ (by norm_num)
    (by norm_num) p hp (m02_max1_refined g hg)

/-! ### The plane as `ℝ × ℝ` -/

def m02P : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma m02_P_mp : MeasurePreserving m02P :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

lemma m02_P_apply (u v : ℝ) : m02P (u, v) = point u v := rfl

@[simp] lemma m02_point0 (u v : ℝ) : (point u v) 0 = u := by simp [point]

@[simp] lemma m02_point1 (u v : ℝ) : (point u v) 1 = v := by simp [point]

lemma m02_point_meas_left (u : ℝ) : Measurable (point u) :=
  show Measurable fun v => m02P (u, v) from m02P.measurable.comp measurable_prodMk_left

lemma m02_point_meas_right (v : ℝ) : Measurable fun u => point u v :=
  show Measurable fun u => m02P (u, v) from m02P.measurable.comp measurable_prodMk_right

lemma m02_plane_int (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ u, ∫⁻ v, F (point u v) := by
  rw [← m02_P_mp.lintegral_comp_emb m02P.measurableEmbedding, Measure.volume_eq_prod]
  exact lintegral_prod _ (hF.comp m02P.measurable).aemeasurable

lemma m02_plane_int' (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ v, ∫⁻ u, F (point u v) := by
  rw [← m02_P_mp.lintegral_comp_emb m02P.measurableEmbedding, Measure.volume_eq_prod]
  exact lintegral_prod_symm _ (hF.comp m02P.measurable).aemeasurable

lemma m02_rect_int (F : Plane → ℝ≥0∞) (hF : Measurable F) (a b : Plane) :
    ∫⁻ y in {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)}, F y =
      ∫⁻ u in Icc (a 0) (b 0), ∫⁻ v in Icc (a 1) (b 1), F (point u v) := by
  have hset : m02P ⁻¹' {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)} =
      Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_two, m02_P_apply, m02_point0,
      m02_point1, Set.mem_prod]
  rw [← m02_P_mp.setLIntegral_comp_preimage_emb m02P.measurableEmbedding, hset,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod _ (hF.comp m02P.measurable).aemeasurable

/-! ### The strong maximal function -/

lemma m02_strong_le (f : Plane → ℝ) (hf : Measurable f) (x : Plane) :
    strongMaximal f x ≤ firstMaximalE (secondMaximal f) x := by
  unfold strongMaximal
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hx => ?_
  set F : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal |f y| with hFdef
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)
  set G := secondMaximal f with hGdef
  rw [m02_rect_int F hF a b]
  have inner : ∀ u, ∫⁻ v in Icc (a 1) (b 1), F (point u v) ≤
      ENNReal.ofReal (b 1 - a 1) * G (point u (x 1)) := by
    intro u
    have := m02_int_le_max1E (fun y => F (point u y)) (x 1) (a 1) (b 1) (hab 1) (hx 1)
    simpa [hGdef, secondMaximal, hFdef] using this
  have outer := m02_int_le_max1E (fun y => G (point y (x 1))) (x 0) (a 0) (b 0) (hab 0) (hx 0)
  have h01 : 0 ≤ b 0 - a 0 := by linarith [hab 0]
  apply ENNReal.div_le_of_le_mul
  calc ∫⁻ u in Icc (a 0) (b 0), ∫⁻ v in Icc (a 1) (b 1), F (point u v)
      ≤ ∫⁻ u in Icc (a 0) (b 0), ENNReal.ofReal (b 1 - a 1) * G (point u (x 1)) :=
        lintegral_mono fun u => inner u
    _ = ENNReal.ofReal (b 1 - a 1) * ∫⁻ u in Icc (a 0) (b 0), G (point u (x 1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (b 1 - a 1) *
          (ENNReal.ofReal (b 0 - a 0) * maximal1E (fun y => G (point y (x 1))) (x 0)) := by
        gcongr
    _ = firstMaximalE G x * ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
        rw [ENNReal.ofReal_mul h01, firstMaximalE]; ring

lemma m02_strong_open (f : Plane → ℝ) (τ : ℝ≥0∞) : IsOpen {x | τ < strongMaximal f x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  simp only [Set.mem_ofPred_eq, strongMaximal, lt_iSup_iff] at hx
  obtain ⟨a, b, hab, hxab, hlt⟩ := hx
  obtain ⟨δ, hδ, hδ'⟩ := m02_perturb (fun s => (b 0 - a 0 + 2 * s) * (b 1 - a 1 + 2 * s))
    (by fun_prop) 0 _ τ (by simpa using hlt)
  have hs : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have h1 := hδ' _ hs
  refine ⟨δ / 2, by positivity, fun x' hx' => ?_⟩
  have hb : dist x' x < δ / 2 := hx'
  have hc : ∀ i, |x' i - x i| < δ / 2 := by
    intro i
    have hd : dist (x' i) (x i) ≤ dist x' x := PiLp.dist_apply_le x' x i
    rw [Real.dist_eq] at hd
    linarith
  set a' := point (a 0 - δ / 2) (a 1 - δ / 2) with ha'
  set b' := point (b 0 + δ / 2) (b 1 + δ / 2) with hb'
  have hab' : ∀ i, a' i < b' i := by
    rw [Fin.forall_fin_two]
    simp only [ha', hb', m02_point0, m02_point1]
    constructor <;> linarith [hab 0, hab 1]
  have hx'ab : ∀ i, x' i ∈ Icc (a' i) (b' i) := by
    rw [Fin.forall_fin_two]
    simp only [ha', hb', m02_point0, m02_point1, Set.mem_Icc]
    have h0 := abs_lt.mp (hc 0)
    have h1 := abs_lt.mp (hc 1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [(hxab 0).1, (hxab 0).2, (hxab 1).1, (hxab 1).2]
  simp only [Set.mem_ofPred_eq]
  refine lt_of_lt_of_le h1 (le_trans ?_ (le_iSup_of_le a' (le_iSup_of_le b'
    (le_iSup_of_le hab' (le_iSup_of_le hx'ab le_rfl)))))
  have hden : (b' 0 - a' 0) * (b' 1 - a' 1) =
      (b 0 - a 0 + 2 * (δ / 2)) * (b 1 - a 1 + 2 * (δ / 2)) := by
    simp only [ha', hb', m02_point0, m02_point1]; ring
  simp only
  rw [hden]
  refine ENNReal.div_le_div_right (lintegral_mono_set ?_) _
  intro y hy
  have hy' : (a 0 ≤ y 0 ∧ y 0 ≤ b 0) ∧ a 1 ≤ y 1 ∧ y 1 ≤ b 1 := hy
  show ∀ i, y i ∈ Icc (a' i) (b' i)
  rw [Fin.forall_fin_two]
  simp only [ha', hb', m02_point0, m02_point1, Set.mem_Icc]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma m02_strong_measurable (f : Plane → ℝ) : Measurable (strongMaximal f) :=
  measurable_of_Ioi fun τ => (m02_strong_open f τ).measurableSet

lemma m02_second_measurable (f : Plane → ℝ) (hf : Measurable f) :
    Measurable (secondMaximal f) := by
  have hF0 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |f (m02P q)| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hf.comp m02P.measurable))
  have hF : Measurable (Function.uncurry fun s y => ENNReal.ofReal |f (point s y)|) := hF0
  exact m02_joint (fun s y => ENNReal.ofReal |f (point s y)|) hF

def m02K1 (p : ℝ) : ℝ := (2 * 18 ^ 1) * (2 * 6 ^ 1) ^ (p - 1) * (p / (p - 1))

lemma m02_K1_pos (p : ℝ) (hp : 1 < p) : 0 < m02K1 p := by
  unfold m02K1
  refine mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) ?_
  exact div_pos (by linarith) (by linarith)

lemma m02_strong_int (f : Plane → ℝ) (hf : Measurable f) (p : ℝ) (hp : 1 < p) :
    ∫⁻ z, strongMaximal f z ^ p ≤
      ENNReal.ofReal (m02K1 p * m02K1 p) * ∫⁻ z, ‖f z‖ₑ ^ p := by
  set G := secondMaximal f with hGdef
  have hG : Measurable G := m02_second_measurable f hf
  have hS := m02_strong_measurable f
  have hp0 : 0 ≤ p := by linarith
  have hpt : ∀ u v, strongMaximal f (point u v) ≤ maximal1E (fun y => G (point y v)) u := by
    intro u v
    have := m02_strong_le f hf (point u v)
    simpa [firstMaximalE] using this
  have hGe : ∀ u v, G (point u v) = maximal1E (fun y => ENNReal.ofReal |f (point u y)|) v := by
    intro u v; simp [hGdef, secondMaximal]
  have hfu : ∀ u, Measurable fun y => ENNReal.ofReal |f (point u y)| := fun u =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hf.comp (m02_point_meas_left u)))
  calc ∫⁻ z, strongMaximal f z ^ p
      = ∫⁻ v, ∫⁻ u, strongMaximal f (point u v) ^ p := m02_plane_int' _ (hS.pow_const p)
    _ ≤ ∫⁻ v, ∫⁻ u, maximal1E (fun y => G (point y v)) u ^ p :=
        lintegral_mono fun v => lintegral_mono fun u => ENNReal.rpow_le_rpow (hpt u v) hp0
    _ ≤ ∫⁻ v, ENNReal.ofReal (m02K1 p) * ∫⁻ u, G (point u v) ^ p :=
        lintegral_mono fun v => m02_max1_int _ (hG.comp (m02_point_meas_right v)) p hp
    _ = ENNReal.ofReal (m02K1 p) * ∫⁻ v, ∫⁻ u, G (point u v) ^ p :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (m02K1 p) * ∫⁻ u, ∫⁻ v, G (point u v) ^ p := by
        rw [← m02_plane_int' _ (hG.pow_const p), m02_plane_int _ (hG.pow_const p)]
    _ ≤ ENNReal.ofReal (m02K1 p) * ∫⁻ u, ENNReal.ofReal (m02K1 p) *
          ∫⁻ v, ENNReal.ofReal |f (point u v)| ^ p := by
        gcongr with u
        simp only [hGe]
        exact m02_max1_int _ (hfu u) p hp
    _ = ENNReal.ofReal (m02K1 p) * (ENNReal.ofReal (m02K1 p) * ∫⁻ z, ‖f z‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          m02_plane_int (fun z => ‖f z‖ₑ ^ p) (hf.enorm.pow_const p)]
        simp only [Real.enorm_eq_ofReal_abs]
    _ = _ := by
        rw [ENNReal.ofReal_mul (m02_K1_pos p hp).le]; ring

lemma m02_strongPP (p : ℝ) (hp : 1 < p) :
    StrongPP strongMaximal p ((m02K1 p * m02K1 p) ^ (1 / p)) := by
  intro f hf
  have hp0 : 0 < p := by linarith
  have hK := m02_K1_pos p hp
  have hn := m02_norm_le volume (strongMaximal f) _ _ (by positivity) p hp0 (m02_strong_int f hf p hp)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  exact hn

/-- Intervals (`maximal1`) and cubes in every dimension (`cubeMaximal`):
    weak (1,1), strong (p,p) for `1 < p < ∞`, norm `≤ C_d p'` for `1 < p ≤ 2`.
    On `ℝ²`, `M_S f ≤ M^{(1)} M^{(2)} f` pointwise, hence `M_S` is bounded on
    `L^p`, `1 < p < ∞`. No weak (1,1) bound for `M_S` is asserted. -/
theorem uncentered_and_strong_maximal_bounds :
    UncenteredBounds maximal1 ∧
    (∀ d : ℕ, UncenteredBounds (cubeMaximal (d := d))) ∧
    (∀ f : Plane → ℝ, Measurable f → ∀ x : Plane,
      strongMaximal f x ≤ firstMaximalE (secondMaximal f) x) ∧
    (∀ f : Plane → ℝ, Measurable f → Measurable (strongMaximal f)) ∧
    (∀ p : ℝ, 1 < p → ∃ C > 0, StrongPP strongMaximal p C) := by
  refine ⟨m02_maximal1_bounds, m02_cube_bounds, m02_strong_le,
    fun f _ => m02_strong_measurable f, fun p hp => ⟨_, ?_, m02_strongPP p hp⟩⟩
  have hK := m02_K1_pos p hp
  exact Real.rpow_pos_of_pos (by positivity) _

end RectangleFourierSum.Internal.Maximal
