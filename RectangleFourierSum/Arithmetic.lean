module

public import RectangleFourierSum.Grids
public import Mathlib.Data.Int.Log
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries

@[expose] public section
/-! # Arithmetic lemmas

Elementary arithmetic and real-variable inequalities used by the tree and packing
estimates (geometric sums, interpolation exponents, scale counting). -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators NNReal ComplexConjugate FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

private lemma rpow_eq_exp {x : ℝ} (hx : 0 < x) (y : ℝ) : x ^ y = Real.exp (Real.log x * y) :=
  Real.rpow_def_of_pos hx y

/-- `min(A,B) ≤ A^{1-α} B^α` for `A, B ≥ 0` and `0 < α < 1`. -/
theorem min_le_rpow_mul (A B α : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : 0 < α) (hα' : α < 1) : min A B ≤ A ^ (1-α) * B ^ α := by
  rcases le_total A B with h | h
  · rw [min_eq_left h]
    calc A = A ^ (1-α) * A ^ α := by
          rw [← Real.rpow_add' hA (by simp)]; simp
      _ ≤ A ^ (1-α) * B ^ α := by
          gcongr
  · rw [min_eq_right h]
    calc B = B ^ (1-α) * B ^ α := by
          rw [← Real.rpow_add' hB (by simp)]; simp
      _ ≤ A ^ (1-α) * B ^ α := by
          gcongr

/-- The interpolation exponent `α = (1/p - 1/p₀)/(1 - 2/p₀)` lies in `(0, 1/2)` and satisfies
    `α + (1-2α)/p₀ = 1/p`. -/
theorem alpha_range_and_identity (p p₀ : ℝ)
    (h : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀)) :
    let α := (1/p-1/p₀)/(1-2/p₀)
    0 < α ∧ α < 1/2 ∧ α+(1-2*α)/p₀ = 1/p := by
  intro α
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hp0 : 0 < p₀ := by linarith
    have hp : 0 < p := by linarith
    have hd : 1 - 2/p₀ < 0 := by
      rw [sub_neg, lt_div_iff₀ hp0]; linarith
    have hn : 1/p - 1/p₀ < 0 := by
      rw [sub_neg]; exact one_div_lt_one_div_of_lt hp0 h2
    have hhalf : 1/2 < 1/p := one_div_lt_one_div_of_lt hp h3
    refine ⟨div_pos_of_neg_of_neg hn hd, ?_, ?_⟩
    · show (1/p-1/p₀)/(1-2/p₀) < 1/2
      rw [div_lt_iff_of_neg hd]
      have : 1/2*(1-2/p₀) = 1/2 - 1/p₀ := by field_simp
      linarith
    · show (1/p-1/p₀)/(1-2/p₀) + (1-2*((1/p-1/p₀)/(1-2/p₀)))/p₀ = 1/p
      have hd' : p₀ - 2 ≠ 0 := by linarith
      field_simp
      ring
  · have hp : 0 < p := by linarith
    have hp0 : 0 < p₀ := by linarith
    have hd : 0 < 1 - 2/p₀ := by
      rw [sub_pos, div_lt_iff₀ hp0]; linarith
    have hn : 0 < 1/p - 1/p₀ := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt hp h2
    have hhalf : 1/p < 1/2 := one_div_lt_one_div_of_lt (by norm_num) h1
    refine ⟨div_pos hn hd, ?_, ?_⟩
    · show (1/p-1/p₀)/(1-2/p₀) < 1/2
      rw [div_lt_iff₀ hd]
      have : 1/2*(1-2/p₀) = 1/2 - 1/p₀ := by field_simp
      linarith
    · show (1/p-1/p₀)/(1-2/p₀) + (1-2*((1/p-1/p₀)/(1-2/p₀)))/p₀ = 1/p
      have hd' : p₀ - 2 ≠ 0 := by linarith
      field_simp
      ring

/-- The low dyadic geometric sum `∑_{n ≥ 0} (2^{J-n})^β`. HasSum records convergence as well as the value. -/
theorem sum_low_dyadic_rpow (β : ℝ) (hβ : 0 < β) (J : ℤ) :
    HasSum (fun n : ℕ ↦ (pow2 (J-n)) ^ β)
      ((pow2 J)^β / (1-(2:ℝ)^(-β))) := by
  have hr : (2:ℝ)^(-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ (2:ℝ)^(-β) := by positivity
  have key : ∀ n : ℕ, (pow2 (J-n)) ^ β = (pow2 J)^β * ((2:ℝ)^(-β))^n := by
    intro n
    unfold pow2
    rw [zpow_sub₀ (by norm_num), zpow_natCast,
      Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    rw [neg_mul, Real.rpow_neg (by norm_num), mul_comm (n:ℝ)]
  simp_rw [key]
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one hr0 hr).mul_left _

lemma a07_mem_foldl (p : Tile) (L : List (Top × Finset Tile)) (s : Finset Tile) :
    p ∈ L.foldl (fun acc t ↦ acc ∪ t.2) s ↔ p ∈ s ∨ ∃ t ∈ L, p ∈ t.2 := by
  induction L generalizing s with
  | nil => simp
  | cons t L ih =>
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨u, hu, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, Or.inl rfl, h⟩
      · exact Or.inr ⟨u, Or.inr hu, hp⟩
    · rintro (h | ⟨u, (rfl | hu), hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨u, hu, hp⟩

lemma a07_mem_removedBy (p : Tile) (L : List (Top × Finset Tile)) :
    p ∈ removedBy L ↔ ∃ t ∈ L, p ∈ t.2 := by
  unfold removedBy; rw [a07_mem_foldl]; simp

lemma a07_coverCost_nonneg (L : List (Top × Finset Tile)) : 0 ≤ coverCost L := by
  unfold coverCost
  apply List.sum_nonneg
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨t, _, rfl⟩ := hy
  unfold Cell.length pow2; positivity

lemma a07_coverCost_flatMap {ι : Type*} (L : List ι) (f : ι → List (Top × Finset Tile)) :
    coverCost (L.flatMap f) = (L.map (fun n ↦ coverCost (f n))).sum := by
  induction L with
  | nil => simp [coverCost]
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [coverCost, List.map_append, List.sum_append]

lemma a07_summable_nat (k : ℕ) (hk : 1 < k) :
    Summable (fun n : ℕ ↦ (((n:ℝ) + 1) ^ k)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hk)
  refine h.congr fun n ↦ ?_
  simp

lemma a07_summable_int2 : Summable (fun n : ℤ ↦ (1+|n|:ℝ) ^ (-2:ℤ)) := by
  apply Summable.of_nat_of_neg
  · refine (a07_summable_nat 2 (by norm_num)).congr fun n ↦ ?_
    simp [zpow_neg, add_comm]
  · refine (a07_summable_nat 2 (by norm_num)).congr fun n ↦ ?_
    simp [zpow_neg, add_comm]

lemma a07_summable_int (s : ℤ) (hs : s ≤ -2) : Summable (fun n : ℤ ↦ (1+|n|:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) a07_summable_int2
  exact zpow_le_zpow_right₀ (by linarith [(by positivity : (0:ℝ) ≤ ((|n|:ℤ):ℝ))]) hs

def a07_good (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile)) (x : ℝ) (M : ℕ) :
    Prop :=
  ∀ n : ℤ, ∀ p ∈ P, p ∈ removedBy (T n x) →
    ∃ m ∈ Finset.Icc (-(M:ℤ)) M, p ∈ removedBy (T m x)

lemma a07_good_exists (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile)) (x : ℝ) :
    ∃ M, a07_good P T x M := by
  let f : Tile → ℕ := fun p ↦
    if h : ∃ n, p ∈ removedBy (T n x) then (|h.choose|).toNat else 0
  refine ⟨P.sup f, ?_⟩
  intro n p hp hn
  have h : ∃ n, p ∈ removedBy (T n x) := ⟨n, hn⟩
  refine ⟨h.choose, ?_, h.choose_spec⟩
  have hle : f p ≤ P.sup f := Finset.le_sup hp
  have hfp : f p = (|h.choose|).toNat := by simp [f, h]
  rw [hfp] at hle
  have h1 : |h.choose| ≤ ((|h.choose|).toNat : ℤ) := Int.self_le_toNat _
  have h2 : ((|h.choose|).toNat : ℤ) ≤ ((P.sup f : ℕ) : ℤ) := by exact_mod_cast hle
  rw [Finset.mem_Icc, ← abs_le]
  exact h1.trans h2

lemma a07_good_meas (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile))
    (hT : ∀ n, ∀ p ∈ P, MeasurableSet {x | p ∈ removedBy (T n x)}) (M : ℕ) :
    MeasurableSet {x | a07_good P T x M} := by
  have : {x | a07_good P T x M} = ⋂ n : ℤ, ⋂ p ∈ P,
      ({x | p ∈ removedBy (T n x)}ᶜ ∪
        ⋃ m ∈ Finset.Icc (-(M:ℤ)) M, {x | p ∈ removedBy (T m x)}) := by
    ext x
    simp only [a07_good, mem_iInter, mem_union, mem_compl_iff, mem_iUnion]
    constructor
    · intro h n p hp
      by_cases hn : p ∈ removedBy (T n x)
      · right
        obtain ⟨m, hm, h'⟩ := h n p hp hn
        exact ⟨m, hm, h'⟩
      · left; exact hn
    · intro h n p hp hn
      rcases h n p hp with h' | ⟨m, hm, h'⟩
      · exact absurd hn h'
      · exact ⟨m, hm, h'⟩
  rw [this]
  refine MeasurableSet.iInter fun n ↦ Finset.measurableSet_biInter P fun p hp ↦ ?_
  exact (hT n p hp).compl.union (Finset.measurableSet_biUnion _ fun m _ ↦ hT m p hp)

def a07_M (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile)) (x : ℝ) : ℕ :=
  Nat.find (a07_good_exists P T x)

def a07_tops (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile)) (x : ℝ) :
    List (Top × Finset Tile) :=
  (Finset.Icc (-(a07_M P T x : ℤ)) (a07_M P T x)).toList.flatMap (fun n ↦ T n x)

lemma a07_mem_tops (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile)) (x : ℝ)
    {p : Tile} (hp : p ∈ P) :
    p ∈ removedBy (a07_tops P T x) ↔ ∃ n, p ∈ removedBy (T n x) := by
  rw [a07_mem_removedBy]
  constructor
  · rintro ⟨t, ht, hpt⟩
    rw [a07_tops, List.mem_flatMap] at ht
    obtain ⟨n, _, htn⟩ := ht
    exact ⟨n, (a07_mem_removedBy _ _).mpr ⟨t, htn, hpt⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, hpm⟩ := Nat.find_spec (a07_good_exists P T x) n p hp hn
    obtain ⟨t, ht, hpt⟩ := (a07_mem_removedBy _ _).mp hpm
    refine ⟨t, ?_, hpt⟩
    rw [a07_tops, List.mem_flatMap]
    exact ⟨m, Finset.mem_toList.mpr hm, ht⟩

lemma a07_cost_eq (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile)) (x : ℝ) :
    coverCost (a07_tops P T x) =
      ∑ n ∈ Finset.Icc (-(a07_M P T x : ℤ)) (a07_M P T x), coverCost (T n x) := by
  rw [a07_tops, a07_coverCost_flatMap, Finset.sum_map_toList]

lemma a07_cost_meas (P : Finset Tile) (T : ℤ → ℝ → List (Top × Finset Tile))
    (hTm : ∀ n, Measurable (fun x ↦ coverCost (T n x)))
    (hT : ∀ n, ∀ p ∈ P, MeasurableSet {x | p ∈ removedBy (T n x)}) :
    Measurable (fun x ↦ coverCost (a07_tops P T x)) := by
  have hG : Measurable (fun q : ℝ × ℕ ↦
      ∑ n ∈ Finset.Icc (-(q.2:ℤ)) q.2, coverCost (T n q.1)) :=
    measurable_from_prod_countable_left fun k ↦ by dsimp only; exact Finset.measurable_sum _ fun n _ ↦ hTm n
  have hMm : Measurable (a07_M P T) :=
    measurable_find (a07_good_exists P T) (a07_good_meas P T hT)
  have := hG.comp (measurable_id.prodMk hMm)
  simp_rw [a07_cost_eq]
  exact this

lemma a07_integral (c : ℝ → ℝ) (C : ℤ → ℝ → ℝ) (β : ℤ → ℝ)
    (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    (hCm : ∀ n, Measurable (C n)) (hC0 : ∀ n x, 0 ≤ C n x) (hCi : ∀ n, Integrable (C n))
    (hCle : ∀ n, ∫ x, C n x ≤ β n) (hβ : Summable β)
    (hdom : ∀ x, ENNReal.ofReal (c x) ≤ ∑' n, ENNReal.ofReal (C n x)) :
    Integrable c ∧ ∫ x, c x ≤ ∑' n, β n := by
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ (integral_nonneg (hC0 n)).trans (hCle n)
  have hlin : ∫⁻ x, ENNReal.ofReal (c x) ≤ ENNReal.ofReal (∑' n, β n) := by
    calc ∫⁻ x, ENNReal.ofReal (c x) ≤ ∫⁻ x, ∑' n, ENNReal.ofReal (C n x) := lintegral_mono hdom
      _ = ∑' n, ∫⁻ x, ENNReal.ofReal (C n x) :=
          lintegral_tsum fun n ↦ (hCm n).ennreal_ofReal.aemeasurable
      _ = ∑' n, ENNReal.ofReal (∫ x, C n x) := by
          congr 1; ext n
          rw [ofReal_integral_eq_lintegral_ofReal (hCi n) (Eventually.of_forall (hC0 n))]
      _ ≤ ∑' n, ENNReal.ofReal (β n) :=
          ENNReal.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hCle n)
      _ = ENNReal.ofReal (∑' n, β n) := (ENNReal.ofReal_tsum_of_nonneg hβ0 hβ).symm
  have hint : Integrable c := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hc0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hc0) hc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hβ0) hlin

lemma a07_norm_sq (L : ℝ) (hL : 0 ≤ L) (z : ℂ) :
    ‖(Real.sqrt L : ℂ) * z‖ ^ 2 = L * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hL]

lemma a07_zpow_neg (u : ℝ) (k : ℕ) : u ^ (-(k:ℤ)) = (u ^ k)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

/-- Combining packet modes. The normalized input modes are a_n sqrt(|I|). -/
theorem combine_packet_modes : ∃ C > 0, ∀ (P : Finset Tile)
    (a : ℤ → ℝ → Tile → ℂ) (b : ℝ → Tile → ℂ) (e B E c : ℝ) (en : ℤ → ℝ),
    0 < e → 0 < B → 0 ≤ E → 0 < c →
    3*c^2*(∑' n : ℤ, (1+|n| : ℝ)^(-4:ℤ)) ≤ 1 →
    (∀ n : ℤ, c*(1+|n|:ℝ)^8*e/2 < en n ∧ en n ≤ c*(1+|n|:ℝ)^8*e) →
    (∀ x p, p ∈ P → ‖b x p‖^2 ≤
      3*p.I.length*(∑' n : ℤ, (1+|n|:ℝ)^(-20:ℤ)*‖a n x p‖^2)) →
    (∀ n, FiberRemoval P (fun x p ↦ (Real.sqrt p.I.length : ℂ)*a n x p)
      (en n) (B*(en n)^(-2:ℤ)*E)) →
    FiberRemoval P b e (C*c^(-2:ℤ)*B*e^(-2:ℤ)*E) := by
  have hS16s := a07_summable_int (-16) (by norm_num)
  set S16 := ∑' n : ℤ, (1+|n|:ℝ)^(-16:ℤ) with hS16
  have hS16pos : 0 < S16 := by
    have := hS16s.le_tsum 0 (fun j _ ↦ by positivity)
    simp only [Int.cast_zero, abs_zero, add_zero, one_zpow] at this
    linarith
  refine ⟨4 * S16, by positivity, ?_⟩
  intro P a b e B E c en he hB hE hc hcS hen hb hFR
  choose T hTm hTi hTcov hTms hTae hTle using hFR
  have hu1 : ∀ n : ℤ, (1:ℝ) ≤ 1 + ((|n|:ℤ):ℝ) := fun n ↦ by linarith [(by positivity : (0:ℝ) ≤ ((|n|:ℤ):ℝ))]
  have hu0 : ∀ n : ℤ, (0:ℝ) < 1 + ((|n|:ℤ):ℝ) := fun n ↦ by linarith [hu1 n]
  have hen0 : ∀ n, 0 < en n := fun n ↦
    lt_trans (by have := hu0 n; positivity) (hen n).1
  -- cost bound per mode
  have hβle : ∀ n : ℤ, B * en n ^ (-2:ℤ) * E ≤
      (4 * c^(-2:ℤ) * B * e^(-2:ℤ) * E) * (1+|n|:ℝ)^(-16:ℤ) := by
    intro n
    have hx : 0 < c*(1+((|n|:ℤ):ℝ))^8*e/2 := by have := hu0 n; positivity
    have h1 : (en n ^ 2)⁻¹ ≤ ((c*(1+((|n|:ℤ):ℝ))^8*e/2) ^ 2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hx.le (hen n).1.le 2
    rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, show (-16:ℤ) = -((16:ℕ):ℤ) by norm_num,
      a07_zpow_neg, a07_zpow_neg, a07_zpow_neg, a07_zpow_neg]
    calc B * (en n ^ 2)⁻¹ * E ≤ B * ((c*(1+((|n|:ℤ):ℝ))^8*e/2) ^ 2)⁻¹ * E := by
          gcongr
      _ = _ := by
          have := hu0 n
          field_simp
          ring
  have hβs : Summable fun n : ℤ ↦ B * en n ^ (-2:ℤ) * E :=
    Summable.of_nonneg_of_le (fun n ↦ by have := hen0 n; positivity) hβle
      (hS16s.mul_left _)
  have hβsum : ∑' n : ℤ, B * en n ^ (-2:ℤ) * E ≤ 4 * S16 * c^(-2:ℤ) * B * e^(-2:ℤ) * E := by
    calc ∑' n : ℤ, B * en n ^ (-2:ℤ) * E
        ≤ ∑' n : ℤ, (4 * c^(-2:ℤ) * B * e^(-2:ℤ) * E) * (1+|n|:ℝ)^(-16:ℤ) :=
          hβs.tsum_le_tsum hβle (hS16s.mul_left _)
      _ = 4 * S16 * c^(-2:ℤ) * B * e^(-2:ℤ) * E := by
          rw [tsum_mul_left, ← hS16]; ring
  have hcost_dom : ∀ x, ENNReal.ofReal (coverCost (a07_tops P T x)) ≤
      ∑' n, ENNReal.ofReal (coverCost (T n x)) := by
    intro x
    rw [a07_cost_eq, ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ a07_coverCost_nonneg _)]
    exact ENNReal.sum_le_tsum _
  have hI := a07_integral (fun x ↦ coverCost (a07_tops P T x)) (fun n x ↦ coverCost (T n x))
    (fun n ↦ B * en n ^ (-2:ℤ) * E) (a07_cost_meas P T hTm hTms)
    (fun x ↦ a07_coverCost_nonneg _) hTm (fun n x ↦ a07_coverCost_nonneg _) hTi hTle hβs
    hcost_dom
  refine ⟨a07_tops P T, a07_cost_meas P T hTm hTms, hI.1, ?_, ?_, ?_, ?_⟩
  · -- tree cover
    intro x
    refine ⟨fun t ht ↦ ?_, fun p hp ↦ (a07_mem_removedBy _ _).mp hp⟩
    rw [a07_tops, List.mem_flatMap] at ht
    obtain ⟨n, _, htn⟩ := ht
    exact (hTcov n x).1 t htn
  · -- measurability of removal
    intro p hp
    have : {x | p ∈ removedBy (a07_tops P T x)} = ⋃ n, {x | p ∈ removedBy (T n x)} := by
      ext x
      simp only [mem_iUnion]
      exact a07_mem_tops P T x hp
    rw [this]
    exact MeasurableSet.iUnion fun n ↦ hTms n p hp
  · -- energy
    filter_upwards [ae_all_iff.mpr hTae] with x hx
    intro J ξ
    have hJ : 0 < J.length := by unfold Cell.length pow2; positivity
    set Q := (P \ removedBy (a07_tops P T x)).filter
      (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3) with hQ
    have hQP : ∀ p ∈ Q, p ∈ P := fun p hp ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    have hIpos : ∀ p : Tile, 0 < p.I.length := fun p ↦ by unfold Cell.length pow2; positivity
    have hQn : ∀ n, ∑ p ∈ Q, p.I.length * ‖a n x p‖ ^ 2 ≤ en n ^ 2 * J.length := by
      intro n
      refine le_trans ?_ (hx n J ξ)
      rw [← Finset.sum_congr rfl (fun p _ ↦ a07_norm_sq p.I.length (hIpos p).le (a n x p))]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      rw [Finset.mem_sdiff] at hp1 ⊢
      refine ⟨⟨hp1.1, fun hn ↦ hp1.2 ((a07_mem_tops P T x hp1.1).mpr ⟨n, hn⟩)⟩, hp2⟩
    set g : ℤ → Tile → ℝ := fun n p ↦ (1+|n|:ℝ)^(-20:ℤ) * (p.I.length * ‖a n x p‖ ^ 2)
      with hg
    have hg0 : ∀ n p, 0 ≤ g n p := fun n p ↦ by have := hu0 n; have := hIpos p; positivity
    have h20 : ∀ n : ℤ, (1+|n|:ℝ)^(-20:ℤ) * (en n ^ 2 * J.length) ≤
        (c^2 * e^2 * J.length) * (1+|n|:ℝ)^(-4:ℤ) := by
      intro n
      have hu := hu0 n
      have he2 : en n ^ 2 ≤ c^2 * (1+((|n|:ℤ):ℝ))^16 * e^2 := by
        have := pow_le_pow_left₀ (hen0 n).le (hen n).2 2
        calc en n ^ 2 ≤ (c * (1 + ((|n|:ℤ):ℝ)) ^ 8 * e) ^ 2 := this
          _ = _ := by ring
      rw [show (-20:ℤ) = -((20:ℕ):ℤ) by norm_num, show (-4:ℤ) = -((4:ℕ):ℤ) by norm_num,
        a07_zpow_neg, a07_zpow_neg]
      calc ((1 + ((|n|:ℤ):ℝ)) ^ 20)⁻¹ * (en n ^ 2 * J.length)
          ≤ ((1 + ((|n|:ℤ):ℝ)) ^ 20)⁻¹ * ((c^2 * (1+((|n|:ℤ):ℝ))^16 * e^2) * J.length) := by
            gcongr
        _ = _ := by field_simp
    have hsumm4 : Summable fun n : ℤ ↦ (c^2 * e^2 * J.length) * (1+|n|:ℝ)^(-4:ℤ) :=
      (a07_summable_int (-4) (by norm_num)).mul_left _
    have hgQ : ∀ n, ∑ p ∈ Q, g n p ≤ (c^2 * e^2 * J.length) * (1+|n|:ℝ)^(-4:ℤ) := by
      intro n
      rw [hg]
      simp only
      rw [← Finset.mul_sum]
      calc (1+((|n|:ℤ):ℝ))^(-20:ℤ) * ∑ p ∈ Q, p.I.length * ‖a n x p‖ ^ 2
          ≤ (1+((|n|:ℤ):ℝ))^(-20:ℤ) * (en n ^ 2 * J.length) := by
            have := hu0 n
            gcongr
            exact hQn n
        _ ≤ _ := h20 n
    have hgs : ∀ p ∈ Q, Summable (fun n ↦ g n p) := by
      intro p hp
      refine Summable.of_nonneg_of_le (fun n ↦ hg0 n p) (fun n ↦ ?_) hsumm4
      exact (Finset.single_le_sum (fun q _ ↦ hg0 n q) hp).trans (hgQ n)
    have hsQ : Summable (fun n ↦ ∑ p ∈ Q, g n p) :=
      Summable.of_nonneg_of_le (fun n ↦ Finset.sum_nonneg fun p _ ↦ hg0 n p) hgQ hsumm4
    have hS4 : 3 * ∑' n : ℤ, (c^2 * e^2 * J.length) * (1+|n|:ℝ)^(-4:ℤ) ≤ e ^ 2 * J.length := by
      rw [tsum_mul_left]
      have : 3 * c^2 * (∑' n : ℤ, (1+|n| : ℝ)^(-4:ℤ)) * (e^2 * J.length) ≤
          1 * (e^2 * J.length) := by gcongr
      calc _ = 3 * c^2 * (∑' n : ℤ, (1+|n| : ℝ)^(-4:ℤ)) * (e^2 * J.length) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc ∑ p ∈ Q, ‖b x p‖ ^ 2 ≤ ∑ p ∈ Q, 3 * ∑' n, g n p := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          refine (hb x p (hQP p hp)).trans (le_of_eq ?_)
          rw [mul_assoc, ← tsum_mul_left]
          congr 1
          refine tsum_congr fun n ↦ ?_
          simp only [hg]; ring
      _ = 3 * ∑' n, ∑ p ∈ Q, g n p := by
          rw [← Finset.mul_sum, Summable.tsum_finsetSum hgs]
      _ ≤ 3 * ∑' n : ℤ, (c^2 * e^2 * J.length) * (1+|n|:ℝ)^(-4:ℤ) := by
          exact mul_le_mul_of_nonneg_left (hsQ.tsum_le_tsum hgQ hsumm4) (by norm_num)
      _ ≤ e ^ 2 * J.length := hS4
  · -- integral bound
    calc ∫ x, coverCost (a07_tops P T x) ≤ ∑' n : ℤ, B * en n ^ (-2:ℤ) * E := hI.2
      _ ≤ _ := hβsum

/-- In the complementary regime the `L²` bound `F^{1/2} G^{1/2}` is at most
    `F^{1/p} G^{1-1/p}`. -/
theorem l2_bound_in_complementary_regime (F G p : ℝ) (hF : 0 < F) (hG : 0 < G)
    (h : (1 < p ∧ p < 2 ∧ G ≤ F) ∨ (2 < p ∧ F ≤ G)) :
    F^(1/2:ℝ)*G^(1/2:ℝ) ≤ F^(1/p)*G^(1-1/p) := by
  simp only [rpow_eq_exp hF, rpow_eq_exp hG, ← Real.exp_add, Real.exp_le_exp]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hl : Real.log G ≤ Real.log F := Real.log_le_log hG h3
    have : 1/2 < 1/p := one_div_lt_one_div_of_lt (by linarith) h2
    nlinarith
  · have hl : Real.log F ≤ Real.log G := Real.log_le_log hF h2
    have : 1/p < 1/2 := one_div_lt_one_div_of_lt (by norm_num) h1
    nlinarith

/-- The exceptional contribution `C (F/G)^{1/p₀} G` is at most `C F^{1/p} G^{1-1/p}`. -/
theorem exceptional_contribution_exponents (F G C p p₀ : ℝ)
    (hF : 0 < F) (hG : 0 < G) (hC : 0 < C)
    (h : (1 < p₀ ∧ p₀ < p ∧ p < 2 ∧ F ≤ G) ∨ (2 < p ∧ p < p₀ ∧ G ≤ F)) :
    C*(F/G)^(1/p₀)*G ≤ C*F^(1/p)*G^(1-1/p) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hFG : 0 < F/G := div_pos hF hG
  have key : Real.log F * (1/p) + Real.log G * (1-1/p) -
      ((Real.log F - Real.log G) * (1/p₀) + Real.log G) =
      (1/p - 1/p₀) * (Real.log F - Real.log G) := by ring
  calc (F/G)^(1/p₀)*G = Real.exp ((Real.log F - Real.log G) * (1/p₀) + Real.log G) := by
        rw [rpow_eq_exp hFG, Real.log_div hF.ne' hG.ne', Real.exp_add, Real.exp_log hG]
    _ ≤ Real.exp (Real.log F * (1/p) + Real.log G * (1-1/p)) := by
        rw [Real.exp_le_exp, ← sub_nonneg, key]
        rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
        · have hl : Real.log F ≤ Real.log G := Real.log_le_log hF h4
          have : 1/p < 1/p₀ := one_div_lt_one_div_of_lt (by linarith) h2
          nlinarith
        · have hl : Real.log G ≤ Real.log F := Real.log_le_log hG h3
          have : 1/p₀ < 1/p := one_div_lt_one_div_of_lt (by linarith) h2
          nlinarith
    _ = F^(1/p)*G^(1-1/p) := by rw [rpow_eq_exp hF, rpow_eq_exp hG, Real.exp_add]

/-- `2^(-k) * (G 2^k)^(1-α) = G^(1-α) * (2^(-α))^k`. -/
lemma A12_k_identity (α G : ℝ) (hG : 0 < G) (k : ℕ) :
    (2:ℝ)^(-(k:ℤ)) * (G*2^k)^(1-α) = G^(1-α) * ((2:ℝ)^(-α))^k := by
  rw [Real.mul_rpow hG.le (by positivity)]
  have e1 : (2:ℝ)^(-(k:ℤ)) = (2:ℝ)^(-(k:ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; ring_nf
  have e2 : ((2:ℝ)^k)^(1-α) = (2:ℝ)^((k:ℝ)*(1-α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have e3 : ((2:ℝ)^(-α))^k = (2:ℝ)^(-α*k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [e1, e2, e3, mul_left_comm, ← Real.rpow_add (by norm_num)]
  congr 2; ring

/-- The sum over `k` in `mass_energy_double_sum`. -/
lemma A12_ksum (α G Nj : ℝ) (hα : 0 < α) (hα1 : α < 1) (hG : 0 < G) (hN : 0 ≤ Nj)
    (ks : Finset ℕ) :
    ∑ k ∈ ks, (2:ℝ)^(-(k:ℤ)) * min (G*2^k) Nj ≤
      (1 - (2:ℝ)^(-α))⁻¹ * (G^(1-α) * Nj^α) := by
  have hr : (2:ℝ)^(-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ (2:ℝ)^(-α) := by positivity
  calc ∑ k ∈ ks, (2:ℝ)^(-(k:ℤ)) * min (G*2^k) Nj
      ≤ ∑ k ∈ ks, (G^(1-α) * Nj^α) * ((2:ℝ)^(-α))^k := by
        apply Finset.sum_le_sum
        intro k _
        calc (2:ℝ)^(-(k:ℤ)) * min (G*2^k) Nj
            ≤ (2:ℝ)^(-(k:ℤ)) * ((G*2^k)^(1-α) * Nj^α) := by
              gcongr
              exact min_le_rpow_mul _ _ _ (by positivity) hN hα hα1
          _ = (G^(1-α) * Nj^α) * ((2:ℝ)^(-α))^k := by
              rw [← mul_assoc, A12_k_identity α G hG k]; ring
    _ = (G^(1-α) * Nj^α) * ∑ k ∈ ks, ((2:ℝ)^(-α))^k := by rw [Finset.mul_sum]
    _ ≤ (G^(1-α) * Nj^α) * (1 - (2:ℝ)^(-α))⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hr0 hr]
        exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
          (summable_geometric_of_lt_one hr0 hr)
    _ = _ := by ring

/-- Low scales: `j ≤ J`. -/
lemma A12_low_term (α B F u Nj : ℝ) (hα : 0 < α) (hB : 0 < B) (hF : 0 < F) (hu : 0 < u)
    (hN : 0 ≤ Nj) (hNb : Nj ≤ B*u^(-2:ℤ)*F) :
    u * Nj^α ≤ B^α * F^α * u^(1-2*α) := by
  calc u * Nj^α ≤ u * (B*u^(-2:ℤ)*F)^α := by gcongr
    _ = B^α * F^α * u^(1-2*α) := by
      rw [Real.mul_rpow (by positivity) hF.le, Real.mul_rpow hB.le (by positivity)]
      have : (u^(-2:ℤ))^α = u^(-2*α) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hu.le]; push_cast; ring_nf
      rw [this]
      have : u * u^(-2*α) = u^(1-2*α) := by
        rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]; ring_nf
      rw [← this]; ring

/-- High scales: `j > J`, written with `q = U/u ≤ 1`. -/
lemma A12_high_term (α Br F a lam U u Nj : ℝ) (e : ℕ) (hα : 0 < α) (hBr : 0 < Br)
    (hF : 0 < F) (ha : 0 < a) (hlam : 0 < lam) (hU : 0 < U) (hu : 0 < u)
    (hN : 0 ≤ Nj) (haU : a*lam ≤ U)
    (hNb : Nj ≤ Br*u^(-2:ℤ)*F*(lam/u)^e) :
    u * Nj^α ≤ Br^α * F^α * a^(-(e:ℝ)*α) * U^(1-2*α) * (U/u)^((e:ℝ)*α - (1-2*α)) := by
  set q := U/u with hq
  have hq0 : 0 < q := div_pos hU hu
  have hlu : lam/u ≤ q/a := by
    rw [hq, div_div, div_le_div_iff₀ hu (by positivity)]
    nlinarith
  calc u * Nj^α ≤ u * (Br*u^(-2:ℤ)*F*(q/a)^e)^α := by
        gcongr
        exact hNb.trans (by gcongr)
    _ = Br^α * F^α * a^(-(e:ℝ)*α) * U^(1-2*α) * q^((e:ℝ)*α - (1-2*α)) := by
      have hu' : u = U / q := by rw [hq]; field_simp
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hF.le,
        Real.mul_rpow hBr.le (by positivity)]
      have e1 : (u^(-2:ℤ))^α = u^(-2*α) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hu.le]; push_cast; ring_nf
      have e2 : ((q/a)^e)^α = q^((e:ℝ)*α) * a^(-(e:ℝ)*α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          Real.div_rpow hq0.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le]
        ring_nf
      have e3 : u * u^(-2*α) = U^(1-2*α) * q^(-(1-2*α)) := by
        have : u * u^(-2*α) = u^(1-2*α) := by
          rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]; ring_nf
        rw [this, hu', Real.div_rpow hU.le hq0.le, div_eq_mul_inv, ← Real.rpow_neg hq0.le]
      have e4 : q^(-(1-2*α)) * q^((e:ℝ)*α) = q^((e:ℝ)*α - (1-2*α)) := by
        rw [← Real.rpow_add hq0]; ring_nf
      rw [e1, e2]
      calc u * (Br^α * u^(-2*α) * F^α * (q^((e:ℝ)*α) * a^(-(e:ℝ)*α)))
          = Br^α * F^α * a^(-(e:ℝ)*α) * (u * u^(-2*α)) * q^((e:ℝ)*α) := by ring
        _ = Br^α * F^α * a^(-(e:ℝ)*α) * U^(1-2*α) * (q^(-(1-2*α)) * q^((e:ℝ)*α)) := by
          rw [e3]; ring
        _ = _ := by rw [e4]

/-- Reindexing a finite set of integers below `J` into `ℕ`. -/
lemma A12_low_sum (β : ℝ) (hβ : 0 < β) (J : ℤ) (S : Finset ℤ) (hS : ∀ j ∈ S, j ≤ J) :
    ∑ j ∈ S, (pow2 j)^β ≤ (pow2 J)^β / (1-(2:ℝ)^(-β)) := by
  have hinj : Set.InjOn (fun j : ℤ ↦ (J - j).toNat) S := by
    intro x hx y hy h
    have := hS x hx; have := hS y hy
    simp only at h; omega
  have key : ∀ j ∈ S, (pow2 j)^β = (fun n : ℕ ↦ (pow2 (J-n))^β) ((J - j).toNat) := by
    intro j hj
    have := hS j hj
    simp only
    congr 2; omega
  rw [Finset.sum_congr rfl key, ← Finset.sum_image (f := fun n : ℕ ↦ (pow2 (J-n))^β) hinj]
  exact sum_le_hasSum _ (fun n _ ↦ by have := pow2_pos (J-n); positivity)
    (sum_low_dyadic_rpow β hβ J)

lemma A12_high_sum (γ : ℝ) (hγ : 0 < γ) (J : ℤ) (S : Finset ℤ) (hS : ∀ j ∈ S, J < j) :
    ∑ j ∈ S, (pow2 J / pow2 j)^γ ≤ (1 - (2:ℝ)^(-γ))⁻¹ := by
  have hr : (2:ℝ)^(-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ (2:ℝ)^(-γ) := by positivity
  have hinj : Set.InjOn (fun j : ℤ ↦ (j - J).toNat) S := by
    intro x hx y hy h
    have := hS x hx; have := hS y hy
    simp only at h; omega
  have key : ∀ j ∈ S, (pow2 J / pow2 j)^γ = ((2:ℝ)^(-γ))^((j - J).toNat) := by
    intro j hj
    have hm : ((j - J).toNat : ℤ) = j - J := Int.toNat_of_nonneg (by linarith [hS j hj])
    unfold pow2
    rw [← zpow_sub₀ (by norm_num), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    have : ((j - J).toNat : ℝ) = (j:ℝ) - J := by exact_mod_cast hm
    rw [this]; push_cast; ring
  rw [Finset.sum_congr rfl key,
    ← Finset.sum_image (f := fun n : ℕ ↦ ((2:ℝ)^(-γ))^n) hinj,
    ← tsum_geometric_of_lt_one hr0 hr]
  exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) (summable_geometric_of_lt_one hr0 hr)

/-- The mass/energy double sum. Finite ranges give the nonnegative-series statement without assuming convergence. -/
theorem mass_energy_double_sum (α a B Br : ℝ) (r : ℕ)
    (hα : 0 < α) (hα' : α < 1/2) (ha : 0 < a) (hB : 0 < B)
    (hBr : 0 < Br) (hr : 2 ≤ r) (har : 1 < 2*α*r) :
    ∃ C > 0, ∀ (F G lam : ℝ) (J : ℤ) (N : ℤ → ℝ),
    0 < F → 0 < G → 0 < lam → a*lam ≤ pow2 J → pow2 J < 2*a*lam →
    (∀ j, 0 ≤ N j) →
    (∀ j, j ≤ J → N j ≤ B*(pow2 j)^(-2:ℤ)*F) →
    (∀ j, J < j → N j ≤ Br*(pow2 j)^(-2:ℤ)*F*(lam/pow2 j)^(2*(r-1))) →
    ∀ (js : Finset ℤ) (ks : Finset ℕ),
      (∑ j ∈ js, ∑ k ∈ ks, pow2 j*(2:ℝ)^(-(k:ℤ))*min (G*(2:ℝ)^k) (N j)) ≤
        C*lam^(1-2*α)*F^α*G^(1-α) := by
  set β := 1 - 2*α with hβdef
  set e : ℕ := 2*(r-1) with hedef
  set γ := (e:ℝ)*α - β with hγdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hecast : (e:ℝ) = 2*((r:ℝ)-1) := by
    rw [hedef]; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
  have hγ : 0 < γ := by rw [hγdef, hecast, hβdef]; nlinarith
  have hpos : ∀ x : ℝ, 0 < x → 0 < (1 - (2:ℝ)^(-x))⁻¹ := fun x hx ↦
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  set Kα := (1 - (2:ℝ)^(-α))⁻¹
  set Klow := (1 - (2:ℝ)^(-β))⁻¹
  set Khigh := (1 - (2:ℝ)^(-γ))⁻¹
  set K := B^α * Klow + Br^α * a^(-(e:ℝ)*α) * Khigh
  have hKα : 0 < Kα := hpos α hα
  have hK : 0 < K := by have := hpos β hβ; have := hpos γ hγ; positivity
  refine ⟨Kα * K * (2*a)^β, by positivity, ?_⟩
  intro F G lam J N hF hG hlam hJ1 hJ2 hN hlow hhigh js ks
  set U := pow2 J
  have hU : 0 < U := pow2_pos J
  -- Step 1: the k-sums
  have step1 : (∑ j ∈ js, ∑ k ∈ ks, pow2 j*(2:ℝ)^(-(k:ℤ))*min (G*(2:ℝ)^k) (N j)) ≤
      Kα * G^(1-α) * ∑ j ∈ js, pow2 j * (N j)^α := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hj := pow2_pos j
    calc ∑ k ∈ ks, pow2 j*(2:ℝ)^(-(k:ℤ))*min (G*(2:ℝ)^k) (N j)
        = pow2 j * ∑ k ∈ ks, (2:ℝ)^(-(k:ℤ))*min (G*(2:ℝ)^k) (N j) := by
          rw [Finset.mul_sum]; congr 1; ext k; ring
      _ ≤ pow2 j * (Kα * (G^(1-α) * (N j)^α)) := by
          gcongr; exact A12_ksum α G (N j) hα (by linarith) hG (hN j) ks
      _ = Kα * G^(1-α) * (pow2 j * (N j)^α) := by ring
  -- Step 2: the j-sum
  have step2 : ∑ j ∈ js, pow2 j * (N j)^α ≤ F^α * K * U^β := by
    rw [← Finset.sum_filter_add_sum_filter_not js (fun j ↦ j ≤ J)]
    have lo : ∑ j ∈ js.filter (fun j ↦ j ≤ J), pow2 j * (N j)^α ≤ B^α * F^α * (U^β * Klow) := by
      calc ∑ j ∈ js.filter (fun j ↦ j ≤ J), pow2 j * (N j)^α
          ≤ ∑ j ∈ js.filter (fun j ↦ j ≤ J), B^α * F^α * (pow2 j)^β := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_filter] at hj
            exact A12_low_term α B F (pow2 j) (N j) hα hB hF (pow2_pos j) (hN j) (hlow j hj.2)
        _ = B^α * F^α * ∑ j ∈ js.filter (fun j ↦ j ≤ J), (pow2 j)^β := by rw [Finset.mul_sum]
        _ ≤ B^α * F^α * (U^β * Klow) := by
            gcongr
            have := A12_low_sum β hβ J (js.filter (fun j ↦ j ≤ J))
              (fun j hj ↦ (Finset.mem_filter.mp hj).2)
            rwa [div_eq_mul_inv] at this
    have hi : ∑ j ∈ js.filter (fun j ↦ ¬ j ≤ J), pow2 j * (N j)^α ≤
        Br^α * F^α * a^(-(e:ℝ)*α) * U^β * Khigh := by
      calc ∑ j ∈ js.filter (fun j ↦ ¬ j ≤ J), pow2 j * (N j)^α
          ≤ ∑ j ∈ js.filter (fun j ↦ ¬ j ≤ J),
              Br^α * F^α * a^(-(e:ℝ)*α) * U^β * (U / pow2 j)^γ := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_filter] at hj
            have hJj : J < j := lt_of_not_ge hj.2
            exact A12_high_term α Br F a lam U (pow2 j) (N j) e hα hBr hF ha hlam hU
              (pow2_pos j) (hN j) hJ1 (hhigh j hJj)
        _ = Br^α * F^α * a^(-(e:ℝ)*α) * U^β *
              ∑ j ∈ js.filter (fun j ↦ ¬ j ≤ J), (U / pow2 j)^γ := by rw [Finset.mul_sum]
        _ ≤ Br^α * F^α * a^(-(e:ℝ)*α) * U^β * Khigh := by
            gcongr
            exact A12_high_sum γ hγ J _ (fun j hj ↦ lt_of_not_ge (Finset.mem_filter.mp hj).2)
    calc _ ≤ B^α * F^α * (U^β * Klow) + Br^α * F^α * a^(-(e:ℝ)*α) * U^β * Khigh :=
          add_le_add lo hi
      _ = F^α * K * U^β := by ring
  -- Step 3: U < 2 a λ
  have step3 : U^β ≤ (2*a)^β * lam^β := by
    rw [← Real.mul_rpow (by positivity) hlam.le]
    exact Real.rpow_le_rpow hU.le hJ2.le hβ.le
  calc _ ≤ Kα * G^(1-α) * ∑ j ∈ js, pow2 j * (N j)^α := step1
    _ ≤ Kα * G^(1-α) * (F^α * K * U^β) := by gcongr
    _ ≤ Kα * G^(1-α) * (F^α * K * ((2*a)^β * lam^β)) := by gcongr
    _ = Kα * K * (2*a)^β * lam^(1-2*α) * F^α * G^(1-α) := by ring

end RectangleFourierSum.Internal
