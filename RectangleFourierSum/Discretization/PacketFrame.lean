module

public import RectangleFourierSum.Discretization.AnnularCutoff

@[expose] public section

/-! # Selector-dependent packet frames

The three-grid smooth partition, rational separation classes, selector Fourier
modes, half-integer packet frames and spatial tails. Oriented curves and
bounded-shift smooth decoupling supply the generalized model parameters. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform

namespace RectangleFourierSum.Internal.Discretization
open RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ### The three-grid smooth partition -/

/-- The shift `δ_{a,m} = (-1)^m a/3`, written so that the cell `h^{-1}[n+δ, n+1+δ)`,
    `h = 2^m`, is literally `(Cell.mk (-m) n a).set`. -/
def gridShift (a : Fin 3) (m : ℤ) : ℝ := (-1 : ℝ) ^ (-m) * ((a : ℕ) : ℝ) / 3

/-- `χ_{a,n,m}(ξ) = χ₀(a, parity m)(2^m ξ - n - 1/2 - δ_{a,m})`. -/
def gridPartition (χ₀ : Fin 3 → Bool → ℝ → ℝ) (a : Fin 3) (n m : ℤ) (ξ : ℝ) : ℝ :=
  χ₀ a (decide (Even m)) (pow2 m * ξ - n - 1/2 - gridShift a m)

/-- The defining properties of the profiles of `smooth_three_grid_frequency_partition`: smooth, nonnegative, supported in
    `(-5/12, 5/12)`, and the three shifted families sum to one at every scale. -/
def IsK03Partition (χ₀ : Fin 3 → Bool → ℝ → ℝ) : Prop :=
  (∀ a e (r : ℕ), ContDiff ℝ r (χ₀ a e)) ∧ (∀ a e v, 0 ≤ χ₀ a e v) ∧
  (∀ a e, tsupport (χ₀ a e) ⊆ Ioo (-5/12 : ℝ) (5/12)) ∧
  ∀ (m : ℤ) (ξ : ℝ), HasSum (fun an : Fin 3 × ℤ ↦ gridPartition χ₀ an.1 an.2 m ξ) 1

/-- The sign attached to a parity: `true ↦ 1`, `false ↦ -1`. -/
def k03Sgn (e : Bool) : ℝ := if e then 1 else -1

lemma k03_abs_sgn (e : Bool) : |k03Sgn e| = 1 := by cases e <;> simp [k03Sgn]

lemma k03_gridShift (a : Fin 3) (m : ℤ) :
    gridShift a m = k03Sgn (decide (Even m)) * ((a : ℕ) : ℝ) / 3 := by
  unfold gridShift
  rw [neg_one_zpow_eq_gridSign]
  by_cases h : Even m
  · simp [gridSign, k03Sgn, h, even_neg]
  · simp [gridSign, k03Sgn, h, even_neg]

/-- The basic bump `b(w) = smoothTransition (4/25 - w²)`, positive if and only if `|w| < 2/5`. -/
def k03Bump (w : ℝ) : ℝ := Real.smoothTransition (4/25 - w ^ 2)

lemma k03_bump_contDiff {n : ℕ∞} : ContDiff ℝ n k03Bump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma k03_bump_nonneg (w : ℝ) : 0 ≤ k03Bump w := Real.smoothTransition.nonneg _

lemma k03_bump_pos {w : ℝ} (hw : w ^ 2 < 4/25) : 0 < k03Bump w :=
  Real.smoothTransition.pos_of_pos (by linarith)

lemma k03_bump_ne_zero {w : ℝ} (hw : k03Bump w ≠ 0) : |w| < 2/5 := by
  by_contra h
  push Not at h
  apply hw
  apply Real.smoothTransition.zero_of_nonpos
  have := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2/5) h
  rw [abs_mul_abs_self] at this
  nlinarith

/-- The translated bumps `b(v - n - 1/2 - s a/3)`. -/
def k03T (e : Bool) (i : Fin 3 × ℤ) (v : ℝ) : ℝ :=
  k03Bump (v - i.2 - 1/2 - k03Sgn e * ((i.1 : ℕ) : ℝ) / 3)

/-- The window of indices around an integer `N`. -/
def k03G (N : ℤ) : Finset (Fin 3 × ℤ) := Finset.univ ×ˢ Finset.Icc (N - 4) (N + 4)

lemma k03_T_mem {e : Bool} {i : Fin 3 × ℤ} {v : ℝ} {N : ℤ} (hN : |v - N| < 2)
    (hT : k03T e i v ≠ 0) : i ∈ k03G N := by
  have h1 := abs_lt.1 (k03_bump_ne_zero hT)
  have ha : ((i.1 : ℕ) : ℝ) ≤ 2 := by
    have := i.1.isLt; exact_mod_cast (by omega : (i.1 : ℕ) ≤ 2)
  have ha0 : (0:ℝ) ≤ ((i.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs := abs_le.1 (k03_abs_sgn e).le
  have hsa : |k03Sgn e * ((i.1 : ℕ) : ℝ)| ≤ 2 := by
    rw [abs_mul, k03_abs_sgn, one_mul, abs_of_nonneg ha0]; exact ha
  have hsa' := abs_le.1 hsa
  have hN' := abs_lt.1 hN
  simp only [k03G, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · have : ((N - 4 : ℤ) : ℝ) < i.2 + 1 := by push_cast; linarith
    have : N - 4 < i.2 + 1 := by exact_mod_cast this
    omega
  · have : (i.2 : ℝ) < ((N + 4 : ℤ) : ℝ) + 1 := by push_cast; linarith
    have : i.2 < N + 4 + 1 := by exact_mod_cast this
    omega

/-- The denominator `D_e(v) = ∑_{a,n} b(v - n - 1/2 - s a/3)` (a locally finite sum). -/
def k03D (e : Bool) (v : ℝ) : ℝ := ∑ᶠ i, k03T e i v

lemma k03_D_eq (e : Bool) {v : ℝ} {N : ℤ} (hN : |v - N| < 2) :
    k03D e v = ∑ i ∈ k03G N, k03T e i v :=
  finsum_eq_sum_of_support_subset _ fun _ hi ↦ k03_T_mem hN hi

lemma k03_floor_dist (v : ℝ) : |v - ⌊v⌋| < 1 := by
  rw [abs_lt]; constructor <;> linarith [Int.floor_le v, Int.lt_floor_add_one v]

lemma k03_D_periodic (e : Bool) (v : ℝ) (n : ℤ) : k03D e (v - n) = k03D e v := by
  unfold k03D
  rw [← finsum_comp_equiv (Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.addRight (-n)))]
  congr 1
  funext i
  simp only [k03T, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.coe_addRight]
  congr 1
  push_cast
  ring

lemma k03_decomp (e : Bool) (k : ℤ) :
    ∃ (a : Fin 3) (n : ℤ), (k : ℝ) = 3 * n + k03Sgn e * ((a : ℕ) : ℝ) := by
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  cases e
  · rcases h3 with h | h | h
    · refine ⟨0, k / 3, ?_⟩
      have : k = 3 * (k / 3) := by omega
      simp only [k03Sgn, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
      exact_mod_cast this
    · obtain ⟨q, hq⟩ : ∃ q, k = 3 * q - 2 := ⟨k / 3 + 1, by omega⟩
      refine ⟨2, q, ?_⟩
      have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      simp only [k03Sgn, h2]
      rw [hq]; push_cast; ring
    · obtain ⟨q, hq⟩ : ∃ q, k = 3 * q - 1 := ⟨k / 3 + 1, by omega⟩
      refine ⟨1, q, ?_⟩
      have h2 : ((1 : Fin 3) : ℕ) = 1 := rfl
      simp only [k03Sgn, h2]
      rw [hq]; push_cast; ring
  · rcases h3 with h | h | h
    · refine ⟨0, k / 3, ?_⟩
      have : k = 3 * (k / 3) := by omega
      simp only [k03Sgn, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
      exact_mod_cast this
    · obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + 1 := ⟨k / 3, by omega⟩
      refine ⟨1, q, ?_⟩
      have h2 : ((1 : Fin 3) : ℕ) = 1 := rfl
      simp only [k03Sgn, h2]
      rw [hq]; push_cast; ring
    · obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + 2 := ⟨k / 3, by omega⟩
      refine ⟨2, q, ?_⟩
      have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      simp only [k03Sgn, h2]
      rw [hq]; push_cast; ring

lemma k03_D_pos (e : Bool) (v : ℝ) : 0 < k03D e v := by
  have hN0 : |v - (⌊v⌋:ℝ)| < 2 := by linarith [k03_floor_dist v]
  rw [k03_D_eq e hN0]
  set k : ℤ := ⌊3 * (v - 1/2) + 1/2⌋
  have hk1 := Int.floor_le (3 * (v - 1/2) + 1/2)
  have hk2 := Int.lt_floor_add_one (3 * (v - 1/2) + 1/2)
  obtain ⟨a, n, han⟩ := k03_decomp e k
  have hpos : 0 < k03T e (a, n) v := by
    apply k03_bump_pos
    have hw : v - n - 1/2 - k03Sgn e * ((a : ℕ) : ℝ) / 3 = v - 1/2 - k / 3 := by
      rw [han]; ring
    simp only
    rw [hw]
    have h1 : -1/6 ≤ v - 1/2 - k/3 := by linarith
    have h2 : v - 1/2 - k/3 ≤ 1/6 := by linarith
    nlinarith
  exact Finset.sum_pos' (fun i _ ↦ k03_bump_nonneg _)
    ⟨(a, n), k03_T_mem hN0 hpos.ne', hpos⟩

lemma k03_D_contDiff (e : Bool) (r : ℕ) : ContDiff ℝ r (k03D e) := by
  rw [contDiff_iff_contDiffAt]
  intro v₀
  have hs : ContDiff ℝ r (fun v ↦ ∑ i ∈ k03G ⌊v₀⌋, k03T e i v) :=
    ContDiff.sum fun i _ ↦ k03_bump_contDiff.comp (by fun_prop)
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : v₀ - 1 < v₀) (by linarith : v₀ < v₀ + 1)]
    with v hv
  apply k03_D_eq
  have := k03_floor_dist v₀
  rw [abs_lt] at this ⊢
  rw [mem_Ioo] at hv
  constructor <;> linarith [this.1, this.2]

/-- The profiles `χ₀(a, e)(w) = b(w) / D_e(w + 1/2 + s a/3)`. -/
def k03Chi (a : Fin 3) (e : Bool) (w : ℝ) : ℝ :=
  k03Bump w / k03D e (w + 1/2 + k03Sgn e * ((a : ℕ) : ℝ) / 3)

lemma k03_exists : IsK03Partition k03Chi := by
  refine ⟨fun a e r ↦ ?_, fun a e v ↦ div_nonneg (k03_bump_nonneg _) (k03_D_pos _ _).le,
    fun a e ↦ ?_, fun m ξ ↦ ?_⟩
  · exact k03_bump_contDiff.div ((k03_D_contDiff e r).comp (by fun_prop))
      fun w ↦ (k03_D_pos _ _).ne'
  · refine (closure_minimal (fun w hw ↦ ?_) isClosed_Icc).trans
      (Icc_subset_Ioo (by norm_num : (-5/12:ℝ) < -(2/5)) (by norm_num : (2/5:ℝ) < 5/12))
    have : k03Bump w ≠ 0 := fun h ↦ hw (by simp [k03Chi, h])
    exact mem_Icc.2 (abs_le.1 (k03_bump_ne_zero this).le)
  · set e := decide (Even m)
    set v := pow2 m * ξ
    have key : (fun an : Fin 3 × ℤ ↦ gridPartition k03Chi an.1 an.2 m ξ) =
        fun i ↦ k03T e i v / k03D e v := by
      funext i
      simp only [gridPartition, k03Chi, k03T, k03_gridShift]
      rw [← k03_D_periodic e v i.2]
      congr 2
      ring
    rw [key]
    have hN : |v - (⌊v⌋:ℝ)| < 2 := by linarith [k03_floor_dist v]
    have h : HasSum (fun i ↦ k03T e i v / k03D e v)
        (∑ i ∈ k03G ⌊v⌋, k03T e i v / k03D e v) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        have : k03T e i v = 0 := by
          by_contra hc; exact hi (k03_T_mem hN hc)
        rw [this, zero_div]
    rwa [← Finset.sum_div, ← k03_D_eq e hN, div_self (k03_D_pos e v).ne'] at h

/-- Three smooth partitions subordinate to the three shifted grids exist; each
    `χ_{a,n,m}` is supported `1/12` of the cell length inside `(Cell.mk (-m) n a).set`,
    and its normalized derivatives are uniformly bounded. -/
theorem smooth_three_grid_frequency_partition :
    (∃ χ₀ : Fin 3 → Bool → ℝ → ℝ, IsK03Partition χ₀) ∧
    ∀ χ₀, IsK03Partition χ₀ →
      (∀ (a : Fin 3) (n m : ℤ),
        tsupport (gridPartition χ₀ a n m) ⊆
          Ioo ((Cell.mk (-m) n a).left + (Cell.mk (-m) n a).length / 12)
              ((Cell.mk (-m) n a).left + (Cell.mk (-m) n a).length -
                (Cell.mk (-m) n a).length / 12)) ∧
      ∀ r : ℕ, ∃ C > 0, ∀ (a : Fin 3) (n m : ℤ) (ξ : ℝ),
        ‖iteratedDeriv r (gridPartition χ₀ a n m) ξ‖ ≤ C * pow2 m ^ r := by
  refine ⟨⟨k03Chi, k03_exists⟩, fun χ₀ hχ ↦ ⟨fun a n m ↦ ?_, fun r ↦ ?_⟩⟩
  · obtain ⟨-, -, hsupp, -⟩ := hχ
    have hc := tsupport_comp_subset_preimage (χ₀ a (decide (Even m)))
      (f := fun ξ ↦ pow2 m * ξ - n - 1/2 - gridShift a m) (by fun_prop)
    intro ξ hξ
    have h1 := hsupp a _ (hc hξ)
    simp only [mem_Ioo] at h1
    have ht : 0 < pow2 (-m) := pow2_pos _
    have hth : pow2 (-m) * pow2 m = 1 := by
      unfold pow2; rw [zpow_neg, inv_mul_cancel₀ (by positivity)]
    have hξ' : ξ = pow2 (-m) * (pow2 m * ξ) := by rw [← mul_assoc, hth, one_mul]
    have hδ : gridShift a m = (gridSign (-m) : ℝ) * ((a : ℕ) : ℝ) / 3 := by
      unfold gridShift; rw [neg_one_zpow_eq_gridSign]
    rw [hδ] at h1
    simp only [Cell.left_eq, Cell.length, mem_Ioo]
    set t := pow2 (-m)
    set y := pow2 m * ξ
    set δ := (gridSign (-m) : ℝ) * ((a : ℕ) : ℝ) / 3
    have p1 := mul_pos ht (show 0 < y - n - δ - 1/12 by linarith)
    have p2 := mul_pos ht (show 0 < n + δ + 11/12 - y by linarith)
    constructor <;> nlinarith
  · obtain ⟨hcd, -, hsupp, -⟩ := hχ
    have hb : ∀ a e, ∃ M, ∀ y, ‖iteratedDeriv r (χ₀ a e) y‖ ≤ M := by
      intro a e
      have hcs : HasCompactSupport (χ₀ a e) :=
        IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
          ((hsupp a e).trans Ioo_subset_Icc_self)
      obtain ⟨M, hM⟩ := ((hcd a e r).continuous_iteratedFDeriv (m := r) le_rfl
        ).bounded_above_of_compact_support (hcs.iteratedFDeriv r)
      exact ⟨M, fun y ↦ by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hM y⟩
    choose M hM using hb
    refine ⟨1 + ∑ a, ∑ e, |M a e|, by positivity, fun a n m ξ ↦ ?_⟩
    set e := decide (Even m)
    set K : ℝ := n + 1/2 + gridShift a m
    have hg : gridPartition χ₀ a n m = fun x ↦ (fun y ↦ χ₀ a e (y - K)) (pow2 m * x) := by
      funext x; simp only [gridPartition, K, e]; congr 1; ring
    have hgc : ContDiff ℝ r (fun y ↦ χ₀ a e (y - K)) :=
      (hcd a e r).comp (contDiff_id.sub contDiff_const)
    rw [hg, iteratedDeriv_comp_const_mul hgc, iteratedDeriv_comp_sub_const]
    simp only
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (pow2_pos m)]
    have hMle : M a e ≤ 1 + ∑ a, ∑ e, |M a e| := by
      have h1 : |M a e| ≤ ∑ e', |M a e'| :=
        Finset.single_le_sum (f := fun e' ↦ |M a e'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ e)
      have h2 : ∑ e', |M a e'| ≤ ∑ a', ∑ e', |M a' e'| :=
        Finset.single_le_sum (f := fun a' ↦ ∑ e', |M a' e'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
      linarith [le_abs_self (M a e)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM a e _).trans hMle) (pow_nonneg (pow2_pos m).le r)

/-! ### Rational separation classes -/

lemma k04_cutoff_supp {β : ℝ → ℂ} (hβ : IsK01Cutoff β) {z : ℝ} (hz : cutoffA β z ≠ 0) :
    640 ≤ |z| ∧ |z| ≤ 1792 := by
  obtain ⟨-, -, -, hp, ht⟩ := hβ
  by_contra hc
  apply hz
  unfold cutoffA
  rcases not_and_or.1 hc with h | h
  · push Not at h
    have h1 : β (z / 8192) = 1 := hp _ (by
      obtain ⟨q1, q2⟩ := abs_lt.1 h
      rw [mem_Icc, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
      constructor <;> linarith)
    have h2 : β (z / 4096) = 1 := hp _ (by
      obtain ⟨q1, q2⟩ := abs_lt.1 h
      rw [mem_Icc, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
      constructor <;> linarith)
    rw [h1, h2, sub_self, mul_zero]
  · push Not at h
    have hn : ∀ d : ℝ, 0 < d → d ≤ 8192 → β (z / d) = 0 := by
      intro d hd hd'
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      obtain ⟨q1, q2⟩ := ht hm
      have := abs_lt.2 ⟨by linarith, q2⟩
      rw [ abs_div, abs_of_pos hd, div_lt_iff₀ hd] at this
      nlinarith
    rw [hn 8192 (by norm_num) le_rfl, hn 4096 (by norm_num) (by norm_num), sub_self, mul_zero]

lemma k04_grid_supp {χ₀ : Fin 3 → Bool → ℝ → ℝ} (hχ : IsK03Partition χ₀) {a : Fin 3}
    {n m : ℤ} {ξ : ℝ} (h : gridPartition χ₀ a n m ξ ≠ 0) :
    -5/12 < pow2 m * ξ - n - 1/2 - gridShift a m ∧
      pow2 m * ξ - n - 1/2 - gridShift a m < 5/12 :=
  hχ.2.2.1 a _ (subset_tsupport _ h)

/-- If `A(h(ξ-N)) χ_{a,n,m}(ξ) ≠ 0`, `h = 2^m`, and `ω = Cell.mk (-m) ⌊hN⌋ 0` is the
    standard upper cell of `N`, then `c = b - n - δ_{a,m}` is `h` times the difference of
    the two centers, lies in `⅓ℤ` with `639 < |c| < 1793`, and the lower cell is
    `ω - c/h`, i.e. the generalized lower interval `lowerS σ |c|` with `σ = sgn c` of any
    tile with this upper cell. -/
theorem finite_rational_separation_classes (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ) (hχ : IsK03Partition χ₀)
    (m : ℤ) (N ξ : ℝ) (a : Fin 3) (n : ℤ)
    (hne : cutoffA β (pow2 m * (ξ - N)) * (gridPartition χ₀ a n m ξ : ℂ) ≠ 0) :
    let b : ℤ := ⌊pow2 m * N⌋
    let c : ℝ := (b : ℝ) - n - gridShift a m
    N ∈ (Cell.mk (-m) b 0).set ∧
    (639 < |c| ∧ |c| < 1793) ∧ (∃ z : ℤ, 3 * c = z) ∧
    c = pow2 m * ((Cell.mk (-m) b 0).center - (Cell.mk (-m) n a).center) ∧
    ∀ p : Tile, p.I.k = m → p.omega = Cell.mk (-m) b 0 →
      p.lowerS (if 0 < c then 1 else -1) |c| = (Cell.mk (-m) n a).set := by
  intro b c
  obtain ⟨hA, hG⟩ := mul_ne_zero_iff.1 hne
  have hG' : gridPartition χ₀ a n m ξ ≠ 0 := by exact_mod_cast hG
  obtain ⟨hz1, hz2⟩ := k04_cutoff_supp hβ hA
  obtain ⟨hu1, hu2⟩ := k04_grid_supp hχ hG'
  set h := pow2 m with hh
  have hp : 0 < h := pow2_pos m
  set t := pow2 (-m) with htdef
  have htinv : t⁻¹ = h := by rw [htdef, hh]; unfold pow2; rw [zpow_neg, inv_inv]
  have hdiv : ∀ x : ℝ, x / t = h * x := fun x ↦ by rw [div_eq_mul_inv, htinv, mul_comm]
  have ht0 : t ≠ 0 := (pow2_pos (-m)).ne'
  have hht : h * t = 1 := by rw [← htinv]; exact inv_mul_cancel₀ ht0
  set s : ℝ := (gridSign (-m) : ℝ) with hs
  have hδ : gridShift a m = s * ((a : ℕ) : ℝ) / 3 := by
    unfold gridShift; rw [neg_one_zpow_eq_gridSign]
  have hc : c = b - n - s * ((a : ℕ) : ℝ) / 3 := by simp only [c, hδ]
  rw [hδ] at hu1 hu2
  have hb1 : (b : ℝ) ≤ h * N := Int.floor_le _
  have hb2 : h * N < b + 1 := Int.lt_floor_add_one _
  -- z = u + 1/2 - w - c
  have hzc : h * (ξ - N) = (h * ξ - n - 1/2 - s * ((a : ℕ) : ℝ) / 3) + 1/2 - (h * N - b) - c := by
    rw [hc]; ring
  have hc0 : 639 < |c| := by
    rcases le_abs'.1 hz1 with h1 | h1
    · rw [lt_abs]; left; linarith
    · rw [lt_abs]; right; linarith
  refine ⟨?_, ⟨hc0, ?_⟩, ?_, ?_, ?_⟩
  · rw [Cell.mem_set_iff, hdiv]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    exact ⟨hb1, hb2⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hz2
    rw [abs_lt]; constructor <;> linarith
  · refine ⟨3 * b - 3 * n - gridSign (-m) * (a : ℕ), ?_⟩
    rw [hc]; push_cast; ring
  · simp only [Cell.center, Cell.length, Cell.left_eq]
    rw [← htdef, hc]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [← hs]
    have : h * (t * b + t / 2 - (t * (n + s * ((a : ℕ) : ℝ) / 3) + t / 2)) =
        (h * t) * (b - n - s * ((a : ℕ) : ℝ) / 3) := by ring
    rw [this, hht, one_mul]
  · intro p hpk hpo
    have hσ : (if 0 < c then (1 : ℝ) else -1) * |c| = c := by
      split_ifs with hcp
      · rw [one_mul, abs_of_pos hcp]
      · have : c < 0 := lt_of_le_of_ne (not_lt.1 hcp) (fun h0 ↦ by
          rw [h0, abs_zero] at hc0; norm_num at hc0)
        rw [abs_of_neg this]; ring
    have hIl : p.I.length = h := by rw [Cell.length, hpk]
    ext x
    simp only [Tile.lowerS, Set.mem_ofPred_eq, hσ, hIl, hpo]
    rw [Cell.mem_set_iff, Cell.mem_set_iff, hdiv, hdiv, ← hs]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    have he : h * (x + c / h) = h * x + c := by field_simp
    rw [he, hc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Fourier modes of the selector cell -/

/-- `a_{ν,c}(v) = ½ ∫_{-1}^{1} ρ(u) A(v-u-c) χ(v) e^{-π i ν u} du`. -/
def selectorMode (β : ℝ → ℂ) (χ : ℝ → ℝ) (ρ : ℝ → ℂ) (c : ℝ) (ν : ℤ) (v : ℝ) : ℂ :=
  (1/2 : ℂ) * ∫ u in Icc (-1 : ℝ) 1,
    ρ u * cutoffA β (v - u - c) * (χ v : ℂ) * character (-(ν : ℝ) * u / 2)

/-- Periodization with period `L`. -/
def k05Per (L : ℝ) (g : ℝ → ℂ) (u : ℝ) : ℂ := ∑' k : ℤ, g (u + L * k)

/-- The finite window of shifts that can contribute near `u0`. -/
def k05Win (L u0 : ℝ) : Finset ℤ := Finset.Icc (-(⌈|u0| / L⌉ + 1)) (⌈|u0| / L⌉ + 1)

lemma k05_far {L : ℝ} (hL : 0 < L) {u0 u : ℝ} (hu : |u - u0| < L / 2) {k : ℤ}
    (hk : k ∉ k05Win L u0) : L / 2 ≤ |u + L * k| := by
  unfold k05Win at hk
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hc : |u0| / L ≤ (⌈|u0| / L⌉ : ℝ) := Int.le_ceil _
  have hLc : L * (|u0| / L) = |u0| := by field_simp
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  have ha1 := le_abs_self u0
  have ha2 := neg_abs_le u0
  rcases hk with hk | hk
  · have hk' : (k : ℝ) ≤ -(⌈|u0| / L⌉ : ℝ) - 2 := by
      have : k ≤ -(⌈|u0| / L⌉ + 1) - 1 := by omega
      have h3 : ((k:ℤ):ℝ) ≤ ((-(⌈|u0| / L⌉ + 1) - 1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h3; linarith
    have : L * k ≤ -|u0| - 2 * L := by nlinarith
    rw [abs_of_neg (by linarith)]; linarith
  · have hk' : (⌈|u0| / L⌉ : ℝ) + 2 ≤ (k : ℝ) := by
      have : ⌈|u0| / L⌉ + 1 + 1 ≤ k := by omega
      have h3 : ((⌈|u0| / L⌉ + 1 + 1 : ℤ) : ℝ) ≤ ((k:ℤ):ℝ) := by exact_mod_cast this
      push_cast at h3; linarith
    have : |u0| + 2 * L ≤ L * k := by nlinarith
    rw [abs_of_pos (by linarith)]; linarith

lemma k05_vanish {L : ℝ} {f : ℝ → ℂ} (h : tsupport f ⊆ Ioo (-(L / 2)) (L / 2)) :
    ∀ t, L / 2 ≤ |t| → f t = 0 := by
  intro t ht
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
  have := h hm
  rw [mem_Ioo] at this
  have : |t| < L / 2 := abs_lt.2 this
  linarith

lemma k05_per_eventually {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    (u0 : ℝ) : k05Per L g =ᶠ[𝓝 u0] fun u ↦ ∑ k ∈ k05Win L u0, g (u + L * k) := by
  filter_upwards [Metric.ball_mem_nhds u0 (half_pos hL)] with u hu
  rw [Metric.mem_ball, Real.dist_eq] at hu
  exact tsum_eq_sum fun k hk ↦ hg _ (k05_far hL hu hk)

lemma k05_per_eq_at {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    (u0 : ℝ) : k05Per L g u0 = ∑ k ∈ k05Win L u0, g (u0 + L * k) :=
  (k05_per_eventually hL hg u0).self_of_nhds

lemma k05_per_periodic (L : ℝ) (g : ℝ → ℂ) : Function.Periodic (k05Per L g) L := by
  intro u
  unfold k05Per
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun k : ℤ ↦ g (u + L * k))]
  congr 1; funext k
  simp only [Equiv.coe_addRight]
  push_cast
  ring_nf

lemma k05_per_eq_self {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    {u : ℝ} (hu : |u| ≤ L / 2) : k05Per L g u = g u := by
  unfold k05Per
  rw [tsum_eq_single 0 fun k hk ↦ hg _ ?_]
  · simp
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : L * |(k:ℝ)| ≤ |u + L * k| + |u| := by
    have := abs_sub_abs_le_abs_sub (L * k) (-u)
    rw [abs_mul, abs_of_pos hL, abs_neg] at this
    have e : L * (k:ℝ) - -u = u + L * k := by ring
    rw [e] at this; linarith
  nlinarith

lemma k05_per_contDiff {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    {r : ℕ} (hgs : ContDiff ℝ r g) : ContDiff ℝ r (k05Per L g) := by
  rw [contDiff_iff_contDiffAt]
  intro u0
  refine ContDiffAt.congr_of_eventuallyEq ?_ (k05_per_eventually hL hg u0)
  exact (ContDiff.sum fun k _ ↦ hgs.comp (contDiff_id.add contDiff_const)).contDiffAt

lemma k05_tsupport_iter (g : ℝ → ℂ) (j : ℕ) : tsupport (iteratedDeriv j g) ⊆ tsupport g := by
  induction j with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

lemma k05_hcs_iter {g : ℝ → ℂ} (hg : HasCompactSupport g) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j g) := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma k05_iter_smooth {g : ℝ → ℂ} (hg : ∀ r : ℕ, ContDiff ℝ r g) (i r : ℕ) :
    ContDiff ℝ r (iteratedDeriv i g) := by
  rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv' r i (hg (r + i))

lemma k05_per_iteratedDeriv {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (hgt : tsupport g ⊆ Ioo (-(L / 2)) (L / 2)) (j : ℕ) :
    iteratedDeriv j (k05Per L g) = k05Per L (iteratedDeriv j g) := by
  funext u0
  rw [(k05_per_eventually hL (k05_vanish hgt) u0).iteratedDeriv_eq j,
    iteratedDeriv_fun_sum (f := fun (k : ℤ) (u : ℝ) ↦ g (u + L * k)) (fun k _ ↦ ((hg j).comp (contDiff_id.add contDiff_const)).contDiffAt),
    k05_per_eq_at hL (k05_vanish ((k05_tsupport_iter g j).trans hgt)) u0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_comp_add_const]

lemma k05_per_bound {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    {M : ℝ} (hM : ∀ t, ‖g t‖ ≤ M) (u : ℝ) : ‖k05Per L g u‖ ≤ M := by
  set m := ⌊(u + L / 2) / L⌋
  have h1 : (m : ℝ) ≤ (u + L / 2) / L := Int.floor_le _
  have h2 : (u + L / 2) / L < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  rw [← (k05_per_periodic L g).sub_int_mul_eq m, k05_per_eq_self hL hg]
  · exact hM _
  · rw [abs_le]; constructor <;> nlinarith

lemma k05_char_add_int (x : ℝ) (m : ℤ) : character (x + m) = character x := by
  unfold character
  have : (((2 * Real.pi * (x + m) : ℝ)) : ℂ) * Complex.I =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma k05_coeff {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0) (n : ℤ) :
    periodicCoeff L (k05Per L g) n =
      (L⁻¹ : ℂ) * ∫ u in Icc (-(L / 2)) (L / 2), g u * character (-((n:ℝ) * u / L)) := by
  unfold periodicCoeff
  congr 1
  have hp : Function.Periodic (fun x ↦ k05Per L g x * character (-((n:ℝ) * x / L))) L := by
    intro x
    beta_reduce
    rw [k05_per_periodic L g x]
    congr 1
    have : -((n:ℝ) * (x + L) / L) = -((n:ℝ) * x / L) + ((-n : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, k05_char_add_int]
  have := hp.intervalIntegral_add_eq 0 (-(L / 2))
  rw [zero_add, show -(L / 2) + L = L / 2 by ring] at this
  rw [this, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  rw [k05_per_eq_self hL hg (abs_le.2 hu)]

lemma k05_conv_iter {f : ℝ → ℂ} (hf : LocallyIntegrable f) {g : ℝ → ℂ}
    (hg : ∀ r : ℕ, ContDiff ℝ r g) (hgc : HasCompactSupport g) (i : ℕ) :
    iteratedDeriv i (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume) =
      MeasureTheory.convolution f (iteratedDeriv i g) (ContinuousLinearMap.mul ℝ ℂ) volume := by
  induction i with
  | zero => simp [iteratedDeriv_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hf
      (k05_hcs_iter hgc i) (k05_iter_smooth hg i 1) x).deriv

lemma k05_bdd {φ : ℝ → ℂ} (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hc : HasCompactSupport φ) (l : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖iteratedDeriv l φ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support
    ((hφ l).continuous_iteratedDeriv l le_rfl) (k05_hcs_iter hc l)
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

lemma k05_leib {f g : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (Mf Mg : ℕ → ℝ) (hMf : ∀ l u, ‖iteratedDeriv l f u‖ ≤ Mf l)
    (hMg : ∀ l u, ‖iteratedDeriv l g u‖ ≤ Mg l) (u : ℝ) :
    ‖iteratedDeriv n (fun x ↦ f x * g x) u‖ ≤
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * Mf l * Mg (n - l) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have h0 : 0 ≤ Mf l := (norm_nonneg _).trans (hMf l u)
  gcongr
  · exact hMf l u
  · exact hMg _ u

lemma k05_core {ρ : ℝ → ℂ} (hρ : smoothCompact ρ (Ioo (-1) 1)) {φ : ℝ → ℂ}
    (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hφc : HasCompactSupport φ) (L : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (ν : ℤ) (x : ℝ),
      ‖∫ t, ρ t * character (-(ν:ℝ) * t / 2) * φ (x - t)‖ ≤ K * (1 + |(ν:ℝ)|) ^ (-(L:ℤ)) := by
  obtain ⟨hρs, hρc, hρt⟩ := hρ
  have hρt' : tsupport ρ ⊆ Ioo (-((2:ℝ) / 2)) (2 / 2) := by norm_num; exact hρt
  obtain ⟨C, hC0, hC⟩ := (smooth_periodic_fourier_inversion 2 two_pos).2.1 L
  choose Mρ hMρ0 hMρ using k05_bdd hρs hρc
  choose Mφ hMφ0 hMφ using k05_bdd hφ hφc
  set Bj : ℕ → ℝ := fun j ↦ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * Mρ l * Mφ (j - l)
    with hBj
  have hBj0 : ∀ j, 0 ≤ Bj j := fun j ↦ Finset.sum_nonneg fun l _ ↦ by
    have := hMρ0 l; have := hMφ0 (j - l); positivity
  set B := ∑ j ∈ Finset.range (L + 1), Bj j with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hBj0 j
  refine ⟨2 * C * B, by positivity, fun ν x ↦ ?_⟩
  set h : ℝ → ℂ := fun t ↦ ρ t * φ (x - t) with hh
  have hhs : ∀ r : ℕ, ContDiff ℝ r h := fun r ↦
    (hρs r).mul ((hφ r).comp (contDiff_const.sub contDiff_id))
  have hht : tsupport h ⊆ Ioo (-((2:ℝ) / 2)) (2 / 2) := tsupport_mul_subset_left.trans hρt'
  have hderiv : ∀ j u, ‖iteratedDeriv j h u‖ ≤ Bj j := fun j u ↦
    k05_leib (g := fun t ↦ φ (x - t)) (hρs j) ((hφ j).comp (contDiff_const.sub contDiff_id)) Mρ Mφ hMρ (fun l u ↦ by
      rw [iteratedDeriv_comp_const_sub, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hMφ l _) u
  have hck : ckNorm L (k05Per 2 h) ≤ ENNReal.ofReal B := by
    unfold ckNorm
    refine iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun u ↦ ?_
    rw [k05_per_iteratedDeriv two_pos hhs hht, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((k05_per_bound two_pos
      (k05_vanish ((k05_tsupport_iter h j).trans hht)) (hderiv j) u).trans ?_)
    exact Finset.single_le_sum (fun j _ ↦ hBj0 j) (Finset.mem_range.2 (by omega))
  have hcoef := hC (k05Per 2 h) (fun r ↦ k05_per_contDiff two_pos (k05_vanish hht) (hhs r))
    (k05_per_periodic 2 h) ν
  have heq : ∫ t, ρ t * character (-(ν:ℝ) * t / 2) * φ (x - t) =
      2 * periodicCoeff 2 (k05Per 2 h) ν := by
    rw [k05_coeff two_pos (k05_vanish hht)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ ?_)]
    · push_cast
      rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      congr 1; funext t
      rw [hh, show -((ν:ℝ) * t / 2) = -(ν:ℝ) * t / 2 by ring]; ring
    · have h1 : ¬ |u| ≤ 2 / 2 := fun h1 ↦ hu (abs_le.1 h1)
      rw [k05_vanish hht u (le_of_lt (not_le.1 h1)), zero_mul]
  have hw : 0 ≤ (1 + |(ν:ℝ)|) ^ (-(L:ℤ)) := by positivity
  have h2 : ‖periodicCoeff 2 (k05Per 2 h) ν‖ₑ ≤
      ENNReal.ofReal (C * (1 + |(ν:ℝ)|) ^ (-(L:ℤ)) * B) := by
    rw [ENNReal.ofReal_mul (by positivity)]; exact hcoef.trans (by gcongr)
  rw [← ofReal_norm] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  rw [heq, norm_mul]
  have : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [this]
  nlinarith

/-- For `|u| ≤ 1/2`, `A(v-u-c)χ(v) = Σ_ν e^{π i ν u} a_{ν,c}(v)`; every coefficient
    is smooth with support in `|v| < 5/12`; all derivatives decay faster than any power
    of `|ν|`, uniformly in `c`, the grid `a` and the parity. -/
theorem selector_cell_fourier_modes (β : ℝ → ℂ) (hβ : IsK01Cutoff β)
    (χ₀ : Fin 3 → Bool → ℝ → ℝ) (hχ : IsK03Partition χ₀)
    (ρ : ℝ → ℂ) (hρ : smoothCompact ρ (Ioo (-1) 1)) (hρ1 : ∀ u ∈ Icc (-1/2 : ℝ) (1/2), ρ u = 1) :
    (∀ a e c ν, smoothCompact (selectorMode β (χ₀ a e) ρ c ν) (Ioo (-5/12 : ℝ) (5/12))) ∧
    (∀ r L : ℕ, ∃ C > 0, ∀ a e c (ν : ℤ) v,
      ‖iteratedDeriv r (selectorMode β (χ₀ a e) ρ c ν) v‖ ≤ C * (1 + |(ν : ℝ)|) ^ (-(L : ℤ))) ∧
    (∀ a e c u v, u ∈ Icc (-1/2 : ℝ) (1/2) →
      HasSum (fun ν : ℤ ↦ character ((ν : ℝ) * u / 2) * selectorMode β (χ₀ a e) ρ c ν v)
        (cutoffA β (v - u - c) * (χ₀ a e v : ℂ))) := by
  obtain ⟨-, hK01⟩ := annular_cutoff_with_grid_margin
  obtain ⟨-, -, -, -, -, hAs, hAsupp⟩ := hK01 β hβ
  have hAc : HasCompactSupport (cutoffA β) := k01_hasCompactSupport (R := 1792) fun v hv ↦ by
    by_contra h; have := (hAsupp v h).2; linarith
  obtain ⟨hρs, hρc, hρt⟩ := hρ
  have hρt' : tsupport ρ ⊆ Ioo (-((2:ℝ) / 2)) (2 / 2) := by norm_num; exact hρt
  have hρ0 : ∀ u, u ∉ Icc (-1:ℝ) 1 → ρ u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hu (Ioo_subset_Icc_self (hρt h))
  set G : ℤ → ℝ → ℂ := fun ν t ↦ ρ t * character (-(ν:ℝ) * t / 2) with hG
  have hGi : ∀ ν, LocallyIntegrable (G ν) := fun ν ↦
    Continuous.locallyIntegrable ((hρs 0).continuous.mul (by unfold character; fun_prop))
  set F : ℤ → ℝ → ℂ := fun ν ↦
    MeasureTheory.convolution (G ν) (cutoffA β) (ContinuousLinearMap.mul ℝ ℂ) volume with hF
  have hmode : ∀ a e c ν, selectorMode β (χ₀ a e) ρ c ν =
      fun v ↦ (χ₀ a e v : ℂ) * ((1/2 : ℂ) * F ν (v - c)) := by
    intro a e c ν; funext v
    unfold selectorMode
    simp only [hF, MeasureTheory.convolution, ContinuousLinearMap.mul_apply', hG]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ by rw [hρ0 u hu]; ring)]
    have : ∀ t, ρ t * cutoffA β (v - t - c) * (χ₀ a e v : ℂ) * character (-(ν:ℝ) * t / 2) =
        (χ₀ a e v : ℂ) * (ρ t * character (-(ν:ℝ) * t / 2) * cutoffA β (v - c - t)) := fun t ↦ by
      rw [show v - c - t = v - t - c by ring]; ring
    simp_rw [this, integral_const_mul]; ring
  have hFs : ∀ ν (r : ℕ), ContDiff ℝ r (F ν) := fun ν r ↦
    HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hAc (hGi ν) (hAs r)
  have hχc : ∀ a e (r : ℕ), ContDiff ℝ r (fun v ↦ (χ₀ a e v : ℂ)) := fun a e r ↦
    Complex.ofRealCLM.contDiff.comp (hχ.1 a e r)
  have hχt : ∀ a e, tsupport (fun v ↦ (χ₀ a e v : ℂ)) ⊆ Ioo (-5/12 : ℝ) (5/12) := fun a e ↦
    (tsupport_comp_subset (g := fun x : ℝ ↦ (x:ℂ)) Complex.ofReal_zero (χ₀ a e)).trans
      (hχ.2.2.1 a e)
  have hχcs : ∀ a e, HasCompactSupport (fun v ↦ (χ₀ a e v : ℂ)) := fun a e ↦
    IsCompact.of_isClosed_subset (isCompact_Icc (a := -5/12) (b := 5/12)) (isClosed_tsupport _)
      ((hχt a e).trans Ioo_subset_Icc_self)
  have hMp : ∀ (p : Fin 3 × Bool) (l : ℕ), ∃ M, 0 ≤ M ∧
      ∀ x, ‖iteratedDeriv l (fun v ↦ (χ₀ p.1 p.2 v : ℂ)) x‖ ≤ M := fun p l ↦
    k05_bdd (hχc p.1 p.2) (hχcs p.1 p.2) l
  choose Mp hMp0 hMp using hMp
  set Mχ : ℕ → ℝ := fun l ↦ ∑ p, Mp p l with hMχdef
  have hMχ0 : ∀ l, 0 ≤ Mχ l := fun l ↦ Finset.sum_nonneg fun p _ ↦ hMp0 p l
  have hMχ : ∀ a e l x, ‖iteratedDeriv l (fun v ↦ (χ₀ a e v : ℂ)) x‖ ≤ Mχ l := fun a e l x ↦
    (hMp (a, e) l x).trans (Finset.single_le_sum (fun p _ ↦ hMp0 p l) (Finset.mem_univ (a, e)))
  have hgs : ∀ ν c (r : ℕ), ContDiff ℝ r (fun v ↦ (1/2 : ℂ) * F ν (v - c)) := fun ν c r ↦
    contDiff_const.mul ((hFs ν r).comp (contDiff_id.sub contDiff_const))
  refine ⟨fun a e c ν ↦ ?_, fun r L ↦ ?_, fun a e c u v hu ↦ ?_⟩
  · rw [hmode]
    refine ⟨fun r ↦ (hχc a e r).mul (hgs ν c r), ?_, tsupport_mul_subset_left.trans (hχt a e)⟩
    exact IsCompact.of_isClosed_subset (isCompact_Icc (a := -5/12) (b := 5/12))
      (isClosed_tsupport _) (tsupport_mul_subset_left.trans ((hχt a e).trans Ioo_subset_Icc_self))
  · have hcore : ∀ i : ℕ, ∃ K, 0 ≤ K ∧ ∀ (ν : ℤ) (x : ℝ),
        ‖∫ t, ρ t * character (-(ν:ℝ) * t / 2) * iteratedDeriv i (cutoffA β) (x - t)‖ ≤
          K * (1 + |(ν:ℝ)|) ^ (-(L:ℤ)) := fun i ↦
      k05_core ⟨hρs, hρc, hρt⟩ (k05_iter_smooth hAs i) (k05_hcs_iter hAc i) L
    choose K hK0 hK using hcore
    have hFd : ∀ ν (i : ℕ) x, ‖iteratedDeriv i (F ν) x‖ ≤ K i * (1 + |(ν:ℝ)|) ^ (-(L:ℤ)) := by
      intro ν i x
      rw [hF]; dsimp only
      rw [k05_conv_iter (hGi ν) hAs hAc i]
      simp only [MeasureTheory.convolution, ContinuousLinearMap.mul_apply', hG]
      exact hK i ν x
    set S := ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mχ l * ((1/2) * K (r - l)) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ by
      have := hMχ0 l; have := hK0 (r - l); positivity
    refine ⟨S + 1, by positivity, fun a e c ν v ↦ ?_⟩
    have hw : 0 ≤ (1 + |(ν:ℝ)|) ^ (-(L:ℤ)) := by positivity
    rw [hmode]
    refine (k05_leib (hχc a e r) (hgs ν c r) Mχ
      (fun l ↦ (1/2) * K l * (1 + |(ν:ℝ)|) ^ (-(L:ℤ))) (fun l x ↦ hMχ a e l x)
      (fun l x ↦ ?_) v).trans ?_
    · rw [iteratedDeriv_const_mul_field (f := fun v ↦ F ν (v - c)),
        iteratedDeriv_comp_sub_const, norm_mul]
      have : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
      rw [this, mul_assoc]
      gcongr
      exact hFd ν l (x - c)
    · have : ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mχ l *
          ((1/2) * K (r - l) * (1 + |(ν:ℝ)|) ^ (-(L:ℤ))) = S * (1 + |(ν:ℝ)|) ^ (-(L:ℤ)) := by
        rw [hS, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [this]; nlinarith
  · set g : ℝ → ℂ := fun t ↦ ρ t * cutoffA β (v - t - c) * (χ₀ a e v : ℂ) with hg
    have hgs' : ∀ r : ℕ, ContDiff ℝ r g := fun r ↦
      ((hρs r).mul ((hAs r).comp ((contDiff_const.sub contDiff_id).sub contDiff_const))).mul
        contDiff_const
    have hgt : tsupport g ⊆ Ioo (-((2:ℝ) / 2)) (2 / 2) :=
      tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hρt')
    obtain ⟨-, hsum, -⟩ := (smooth_periodic_fourier_inversion 2 two_pos).1 (k05Per 2 g)
      (fun r ↦ k05_per_contDiff two_pos (k05_vanish hgt) (hgs' r)) (k05_per_periodic 2 g)
    have h1 := hsum u
    have hu' : |u| ≤ 2 / 2 := by
      rw [abs_le]; rw [mem_Icc] at hu; constructor <;> linarith [hu.1, hu.2]
    rw [k05_per_eq_self two_pos (k05_vanish hgt) hu'] at h1
    have hcoef : ∀ ν : ℤ, periodicCoeff 2 (k05Per 2 g) ν = selectorMode β (χ₀ a e) ρ c ν v := by
      intro ν
      rw [k05_coeff two_pos (k05_vanish hgt)]
      unfold selectorMode
      rw [show (2:ℝ) / 2 = 1 by norm_num]
      congr 1
      · push_cast; norm_num
      · refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        rw [hg, show -((ν:ℝ) * t / 2) = -(ν:ℝ) * t / 2 by ring]
    simp only [hcoef] at h1
    rw [hg] at h1; dsimp only at h1
    rw [hρ1 u hu, one_mul] at h1
    convert h1 using 1
    funext ν; rw [mul_comm]

/-! ### The half-integer packet frame -/

/-- Analysis packet with Fourier transform `h^{1/2} b₀(h(ξ-ξ₀)) e^{-2π i h(j+1/2)(ξ-ξ₀)}`. -/
def halfFrameAnalysis (h ξ₀ : ℝ) (b₀ : ℝ → ℂ) (j : ℤ) (y : ℝ) : ℂ :=
  ((h ^ (-(1/2 : ℝ)) : ℝ) : ℂ) * character (ξ₀ * y) * inverse1 b₀ (y / h - ((j : ℝ) + 1/2))

/-- Synthesis packet with Fourier transform `a(h(ξ-ξ₀))` times that of the analysis packet. -/
def halfFrameSynthesis (h ξ₀ : ℝ) (b₀ a : ℝ → ℂ) (j : ℤ) : ℝ → ℂ :=
  multiplier1 (fun ζ ↦ a (h * (ζ - ξ₀))) (halfFrameAnalysis h ξ₀ b₀ j)

/-- The explicit Fourier-side packet profile. -/
def k06Q (h ξ s : ℝ) (q : ℝ → ℂ) (ζ : ℝ) : ℂ :=
  ((h ^ (1/2 : ℝ) : ℝ) : ℂ) * q (h * (ζ - ξ)) * character (-(s * (h * (ζ - ξ))))

lemma k06_char_contDiff {g : ℝ → ℝ} {r : ℕ} (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun ζ ↦ character (g ζ)) := by
  unfold character
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hg)).mul contDiff_const)

lemma k06_char_mul_neg (u : ℝ) : character u * character (-u) = 1 := by
  rw [← character_add, add_neg_cancel, l10_char_eq]; simp

lemma k06_inv (h ξ s : ℝ) (hh : 0 < h) (q : ℝ → ℂ) (y : ℝ) :
    inverse1 (k06Q h ξ s q) y =
      ((h ^ (-(1/2:ℝ)) : ℝ) : ℂ) * character (ξ * y) * inverse1 q (y / h - s) := by
  rw [inverse1, l10_subst (inv_pos.mpr hh) ξ, inverse1, Complex.real_smul,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : h * (h⁻¹ * u + ξ - ξ) = u := by field_simp; ring
  simp only [k06Q, e]
  have hp : (h⁻¹ : ℝ) * h ^ (1/2:ℝ) = h ^ (-(1/2:ℝ)) := by
    rw [show (-(1/2):ℝ) = (1/2) + (-1) by norm_num, Real.rpow_add hh, Real.rpow_neg_one]; ring
  have hc : character (-(s * u)) * character (y * (h⁻¹ * u + ξ)) =
      character (ξ * y) * character ((y / h - s) * u) := by
    rw [← character_add, ← character_add]; congr 1; field_simp; ring
  calc _ = (((h⁻¹ : ℝ) * h ^ (1/2:ℝ) : ℝ) : ℂ) * q u *
      (character (-(s * u)) * character (y * (h⁻¹ * u + ξ))) := by push_cast; ring
    _ = _ := by rw [hp, hc]; ring

lemma k06_Qsc (h ξ s : ℝ) (hh : 0 < h) {q : ℝ → ℂ} (hq : smoothCompact q (Ioo (-1/2:ℝ) (1/2))) :
    smoothCompact (k06Q h ξ s q) (Ioo (ξ - 1/(2*h)) (ξ + 1/(2*h))) := by
  have hts : tsupport (k06Q h ξ s q) ⊆ Ioo (ξ - 1/(2*h)) (ξ + 1/(2*h)) := by
    refine (tsupport_mul_subset_left.trans tsupport_mul_subset_right).trans ?_
    refine (tsupport_comp_subset_preimage q (f := fun ζ : ℝ ↦ h * (ζ - ξ))
      (by fun_prop)).trans ?_
    intro ζ hζ
    have := hq.2.2 hζ
    simp only [mem_Ioo] at this
    have h2 : 0 < 2 * h := by positivity
    constructor
    · have : -(1/2:ℝ) < h * (ζ - ξ) := by linarith [this.1]
      have : -1/(2*h) < ζ - ξ := by rw [div_lt_iff₀ h2]; linarith
      have e : -1/(2*h) = -(1/(2*h)) := by ring
      linarith
    · have : h * (ζ - ξ) < 1/2 := this.2
      have : ζ - ξ < 1/(2*h) := by rw [lt_div_iff₀ h2]; linarith
      linarith
  refine ⟨fun r ↦ ?_, ?_, hts⟩
  · unfold k06Q
    exact (contDiff_const.mul ((hq.1 r).comp (contDiff_const.mul (contDiff_id.sub
      contDiff_const)))).mul (k06_char_contDiff (contDiff_const.mul (contDiff_const.mul
        (contDiff_id.sub contDiff_const))).neg)
  · exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (hts.trans Ioo_subset_Icc_self)

lemma k06_half_eq (h ξ : ℝ) (hh : 0 < h) (b : ℝ → ℂ) (j : ℤ) :
    halfFrameAnalysis h ξ b j = inverse1 (k06Q h ξ ((j:ℝ) + 1/2) b) := by
  funext y; rw [k06_inv h ξ _ hh]; rfl

lemma k06_frame_eq (h ξ : ℝ) (hh : 0 < h) (b : ℝ → ℂ) (j : ℤ) :
    frameAnalysis h ξ b j = inverse1 (k06Q h ξ (j:ℝ) b) := by
  funext y; rw [k06_inv h ξ _ hh]; rfl

lemma k06_gen_synth (h ξ s : ℝ) (hh : 0 < h) {b a : ℝ → ℂ}
    (hb : smoothCompact b (Ioo (-1/2:ℝ) (1/2))) (hab : ∀ u ∈ tsupport a, b u = 1) :
    multiplier1 (fun ζ ↦ a (h * (ζ - ξ))) (inverse1 (k06Q h ξ s b)) =
      inverse1 (k06Q h ξ s a) := by
  unfold multiplier1
  rw [l10_inversion (k06_Qsc h ξ s hh hb)]
  congr 1; funext ζ
  simp only [k06Q]
  have := l11_ab hab (h * (ζ - ξ))
  calc a (h * (ζ - ξ)) * (((h ^ (1/2:ℝ) : ℝ) : ℂ) * b (h * (ζ - ξ)) *
        character (-(s * (h * (ζ - ξ)))))
      = ((h ^ (1/2:ℝ) : ℝ) : ℂ) * (a (h * (ζ - ξ)) * b (h * (ζ - ξ))) *
        character (-(s * (h * (ζ - ξ)))) := by ring
    _ = _ := by rw [this]

lemma k06_fourier_half (h ξ : ℝ) (hh : 0 < h) {b : ℝ → ℂ}
    (hb : smoothCompact b (Ioo (-1/2:ℝ) (1/2))) (j : ℤ) :
    fourier1 (halfFrameAnalysis h ξ b j) = k06Q h ξ ((j:ℝ) + 1/2) b := by
  rw [k06_half_eq h ξ hh, l10_inversion (k06_Qsc h ξ _ hh hb)]

lemma k06_synth_eq (h ξ : ℝ) (hh : 0 < h) {b a : ℝ → ℂ}
    (hb : smoothCompact b (Ioo (-1/2:ℝ) (1/2))) (hab : ∀ u ∈ tsupport a, b u = 1) (j : ℤ) :
    halfFrameSynthesis h ξ b a j = inverse1 (k06Q h ξ ((j:ℝ) + 1/2) a) := by
  unfold halfFrameSynthesis
  rw [k06_half_eq h ξ hh, k06_gen_synth h ξ _ hh hb hab]

lemma k06_mod (h ξ s : ℝ) (hh : 0 < h) (q : ℝ → ℂ) :
    modulation (-ξ) (inverse1 (k06Q h ξ s q)) =
      fun y ↦ ((h ^ (-(1/2:ℝ)) : ℝ) : ℂ) * inverse1 q (y / h - s) := by
  funext y
  simp only [modulation]
  rw [k06_inv h ξ s hh]
  have := k06_char_mul_neg (ξ * y)
  rw [show -ξ * y = -(ξ * y) by ring]
  calc character (-(ξ * y)) * (((h ^ (-(1/2:ℝ)) : ℝ) : ℂ) * character (ξ * y) *
        inverse1 q (y / h - s))
      = (character (ξ * y) * character (-(ξ * y))) *
        (((h ^ (-(1/2:ℝ)) : ℝ) : ℂ) * inverse1 q (y / h - s)) := by ring
    _ = _ := by rw [this, one_mul]

/-- Pointwise decay from finitely many Schwartz seminorms, for scaled translates. -/
lemma k06_scaled (N : ℕ) (G : SchwartzMap ℝ ℂ) (K : ℝ)
    (hK : ∀ p ∈ Finset.Iic (N, N), SchwartzMap.seminorm ℝ p.1 p.2 G ≤ K)
    (r : ℕ) (hr : r ≤ N) (h s y : ℝ) (hh : 0 < h) :
    ‖iteratedDeriv r (fun y ↦ ((h ^ (-(1/2:ℝ)) : ℝ) : ℂ) * G (y / h - s)) y‖ ≤
      2 ^ N * K * h ^ (-(1/2:ℝ) - r) * (1 + |y / h - s|) ^ (-(N:ℤ)) := by
  have hK0 : 0 ≤ K := (apply_nonneg _ _).trans (hK (0, 0) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)))
  have hd : ∀ v, ‖iteratedDeriv r G v‖ ≤ 2 ^ N * K * (1 + |v|) ^ (-(N:ℤ)) := by
    intro v
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, N))
      (k := N) (n := r) le_rfl hr G v
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
    have h2 : (Finset.Iic (N, N)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) G ≤ K :=
      Seminorm.finset_sup_apply_le hK0 hK
    have hpos : 0 < (1 + |v|) ^ N := by positivity
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have : (2:ℝ) ^ N * (Finset.Iic (N, N)).sup
        (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) G ≤ 2 ^ N * K := by gcongr
    simp only at h1
    rw [mul_comm] at h1
    exact h1.trans this
  set G' : ℝ → ℂ := fun z ↦ G (z - s)
  have hG : ContDiff ℝ r G' := (G.smooth r).comp (by fun_prop)
  have hfun : (fun y ↦ ((h ^ (-(1/2:ℝ)) : ℝ) : ℂ) * G (y / h - s)) =
      fun y ↦ (h ^ (-(1/2:ℝ)) : ℝ) • G' (h⁻¹ * y) := by
    funext y; simp only [G', Complex.real_smul]; congr 2; ring
  rw [hfun, iteratedDeriv_fun_const_smul_field, iteratedDeriv_comp_const_smul hG,
    iteratedDeriv_comp_sub_const]
  simp only
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  have e1 : h⁻¹ * y - s = y / h - s := by ring
  rw [e1]
  have e2 : h ^ (-(1/2:ℝ) - r) = h ^ (-(1/2:ℝ)) * h⁻¹ ^ r := by
    rw [Real.rpow_sub hh, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  rw [e2]
  have := hd (y / h - s)
  calc h ^ (-(1/2:ℝ)) * (h⁻¹ ^ r * ‖iteratedDeriv r G (y / h - s)‖)
      ≤ h ^ (-(1/2:ℝ)) * (h⁻¹ ^ r * (2 ^ N * K * (1 + |y / h - s|) ^ (-(N:ℤ)))) := by gcongr
    _ = _ := by ring

lemma k06_adapt (G : SchwartzMap ℝ ℂ) (K A : ℝ)
    (hK : ∀ p ∈ Finset.Iic ((40:ℕ), (40:ℕ)), SchwartzMap.seminorm ℝ p.1 p.2 G ≤ K)
    (hA : 2 ^ 40 * K ≤ A) (m j : ℤ) (ξ : ℝ) (φ : ℝ → ℂ)
    (hφ : modulation (-ξ) φ =
      fun y ↦ ((pow2 m ^ (-(1/2:ℝ)) : ℝ) : ℂ) * G (y / pow2 m - ((j:ℝ) + 1/2))) :
    Adapted1 A (Cell.mk m j 0) ξ φ := by
  intro r hr x
  have hh := pow2_pos m
  rw [hφ]
  have hlen : (Cell.mk m j 0).length = pow2 m := rfl
  have hcen : (Cell.mk m j 0).center = pow2 m * ((j:ℝ) + 1/2) := by
    simp [Cell.center, Cell.left, Cell.length]; ring
  have e : |x - (Cell.mk m j 0).center| / (Cell.mk m j 0).length = |x / pow2 m - ((j:ℝ) + 1/2)| := by
    rw [hcen, hlen, ← abs_of_pos hh, ← abs_div, abs_of_pos hh]
    congr 1; field_simp
  rw [e, hlen]
  have hK0 : 0 ≤ K := (apply_nonneg _ _).trans
    (hK (0, 0) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)))
  have h1 := k06_scaled 40 G K hK r hr (pow2 m) ((j:ℝ) + 1/2) x hh
  simp only [Nat.cast_ofNat] at h1
  refine h1.trans ?_
  gcongr

/-- `𝓕⁻` is controlled by finitely many seminorms. -/
lemma k06_fsemi (k n : ℕ) : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ g : SchwartzMap ℝ ℂ,
    SchwartzMap.seminorm ℝ k n (𝓕⁻ g) ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) g := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℂ)
    ((SchwartzMap.seminorm ℝ k n).comp
      (FourierTransform.fourierInvCLM ℝ (SchwartzMap ℝ ℂ)).toLinearMap)
    (by
      rw [Seminorm.coe_comp]
      exact ((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (k, n)).comp
        (FourierTransform.fourierInvCLM ℝ (SchwartzMap ℝ ℂ)).continuous)
  exact ⟨s, C, C.2, fun g ↦ Seminorm.le_def.mp hC g⟩

lemma k06_iteratedDeriv_zero {f : ℝ → ℂ} {n : ℕ} {x : ℝ} (hx : x ∉ tsupport f) :
    iteratedDeriv n f x = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : iteratedFDeriv ℝ n f x = 0 := by
    by_contra hne
    exact hx (support_iteratedFDeriv_subset n hne)
  rw [this]; rfl

/-- Uniform decaying seminorm bounds for the inverse Fourier transforms of the modes. -/
lemma k06_mode_semi (amode : ℤ → ℝ → ℂ)
    (hsupp : ∀ ν, smoothCompact (amode ν) (Ioo (-5/12 : ℝ) (5/12)))
    (hdecay : ∀ r L : ℕ, ∃ C > 0, ∀ ν v,
      ‖iteratedDeriv r (amode ν) v‖ ≤ C * (1 + |(ν : ℝ)|) ^ (-(L : ℤ))) (L k n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ν, SchwartzMap.seminorm ℝ k n
      (𝓕⁻ ((hsupp ν).2.1.toSchwartzMap (contDiff_infty.mpr (hsupp ν).1))) ≤
        C * (1 + |(ν : ℝ)|) ^ (-(L : ℤ)) := by
  choose Cd hCd0 hCd using hdecay
  obtain ⟨s, C, hC0, hC⟩ := k06_fsemi k n
  set D := ∑ i ∈ s, Cd i.2 L
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ (hCd0 i.2 L).le
  refine ⟨C * D, by positivity, fun ν ↦ ?_⟩
  set w := (1 + |(ν : ℝ)|) ^ (-(L : ℤ))
  have hw : 0 ≤ w := by positivity
  refine (hC _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi ↦ ?_
  rw [schwartzSeminormFamily]
  refine SchwartzMap.seminorm_le_bound' ℝ i.1 i.2 _ (by positivity) fun x ↦ ?_
  have hDi : Cd i.2 L ≤ D := Finset.single_le_sum (f := fun i ↦ Cd i.2 L)
    (fun i _ ↦ (hCd0 i.2 L).le) hi
  change |x| ^ i.1 * ‖iteratedDeriv i.2 (amode ν) x‖ ≤ D * w
  by_cases hx : x ∈ tsupport (amode ν)
  · have hx' := (hsupp ν).2.2 hx
    have hxa : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]
    have h1 : |x| ^ i.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hxa
    calc |x| ^ i.1 * ‖iteratedDeriv i.2 (amode ν) x‖ ≤ 1 * (Cd i.2 L * w) :=
          mul_le_mul h1 (hCd i.2 L ν x) (norm_nonneg _) zero_le_one
      _ ≤ D * w := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hDi hw
  · rw [k06_iteratedDeriv_zero hx, norm_zero, mul_zero]; positivity

lemma k06_schwartz_coe {q : ℝ → ℂ} {S : Set ℝ} (hq : smoothCompact q S) :
    ((𝓕⁻ (hq.2.1.toSchwartzMap (contDiff_infty.mpr hq.1)) : SchwartzMap ℝ ℂ) : ℝ → ℂ) =
      inverse1 q := by
  rw [l10_inverse1_eq, SchwartzMap.fourierInv_coe]; rfl

/-- Translating a Schwartz input commutes with the Fourier multiplier. -/
lemma k06_mult_shift (m : ℝ → ℂ) (F : ℝ → ℂ) (t x : ℝ) :
    multiplier1 m (fun y ↦ F (y + t)) (x - t) = multiplier1 m F x := by
  have hf : ∀ ζ, fourier1 (fun y ↦ F (y + t)) ζ = character (t * ζ) * fourier1 F ζ := by
    intro ζ
    rw [fourier1, fourier1, ← integral_const_mul]
    rw [← integral_add_right_eq_self (μ := volume)
      (fun y ↦ character (t * ζ) * (F y * character (-y * ζ))) t]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    have : character (-y * ζ) = character (t * ζ) * character (-(y + t) * ζ) := by
      rw [← character_add]; congr 1; ring
    rw [this]; ring
  simp only [multiplier1, inverse1, hf]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  have : character (x * ζ) = character (t * ζ) * character ((x - t) * ζ) := by
    rw [← character_add]; congr 1; ring
  simp only
  rw [this]; ring

/-- Translation by half a spatial cell transfers the integer packet-frame identity. -/
private lemma half_integer_packet_frame_reproduces (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1)
    (amode : ℤ → ℝ → ℂ) (hsupp : ∀ ν, smoothCompact (amode ν) (Ioo (-5/12 : ℝ) (5/12)))
    (hdecay : ∀ r L : ℕ, ∃ C > 0, ∀ ν v,
      ‖iteratedDeriv r (amode ν) v‖ ≤ C * (1 + |(ν : ℝ)|) ^ (-(L : ℤ))) :
    ∀ (m : ℤ) (ξ₀ : ℝ) (ν : ℤ) (F : SchwartzMap ℝ ℂ) (x : ℝ),
      HasSum (fun j : ℤ ↦ coeff F (halfFrameAnalysis (pow2 m) ξ₀ b₀ j) *
          halfFrameSynthesis (pow2 m) ξ₀ b₀ (amode ν) j x)
        (multiplier1 (fun ζ ↦ amode ν (pow2 m * (ζ - ξ₀))) F x) := by
  have hab : ∀ ν, ∀ u ∈ tsupport (amode ν), b₀ u = 1 := fun ν u hu ↦
    hb1 u (Ioo_subset_Icc_self ((hsupp ν).2.2 hu))
  have hsupp' : ∀ ν, smoothCompact (amode ν) (Ioo (-1/2 : ℝ) (1/2)) := fun ν ↦
    ⟨(hsupp ν).1, (hsupp ν).2.1, (hsupp ν).2.2.trans (Ioo_subset_Ioo (by norm_num) (by norm_num))⟩
  intro m ξ₀ ν F x
  set h := pow2 m with hhdef
  have hh : 0 < h := pow2_pos m
  set c := character (ξ₀ * (h / 2)) with hc
  set mm : ℝ → ℂ := fun ζ ↦ amode ν (h * (ζ - ξ₀)) with hmm
  have hcc : conj c * c = 1 := by
    rw [hc, l10_char_conj, mul_comm]; exact k06_char_mul_neg _
  have hA : ∀ j y, halfFrameAnalysis h ξ₀ b₀ j y = c * frameAnalysis h ξ₀ b₀ j (y - h / 2) := by
    intro j y
    simp only [halfFrameAnalysis, frameAnalysis, hc]
    have e : (y - h / 2) / h - (j:ℝ) = y / h - ((j:ℝ) + 1/2) := by field_simp; ring
    rw [e]
    have e2 : character (ξ₀ * y) = character (ξ₀ * (h / 2)) * character (ξ₀ * (y - h / 2)) := by
      rw [← character_add]; congr 1; ring
    rw [e2]; ring
  have hS : ∀ j x, halfFrameSynthesis h ξ₀ b₀ (amode ν) j x =
      c * frameSynthesis h ξ₀ b₀ mm j (x - h / 2) := by
    intro j x
    rw [k06_synth_eq _ _ hh hb (hab ν), k06_inv _ _ _ hh]
    unfold frameSynthesis
    rw [k06_frame_eq _ _ hh, hmm, k06_gen_synth _ _ _ hh hb (hab ν), k06_inv _ _ _ hh]
    simp only [hc]
    have e : (x - h / 2) / h - (j:ℝ) = x / h - ((j:ℝ) + 1/2) := by field_simp; ring
    rw [e]
    have e2 : character (ξ₀ * x) = character (ξ₀ * (h / 2)) * character (ξ₀ * (x - h / 2)) := by
      rw [← character_add]; congr 1; ring
    rw [e2]; ring
  set τF := SchwartzMap.compSubConstCLM ℝ (-(h / 2)) F with hτF
  have hτ : ∀ y, τF y = F (y + h / 2) := fun y ↦ by
    rw [hτF, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  have hC : ∀ j, coeff F (halfFrameAnalysis h ξ₀ b₀ j) =
      conj c * coeff τF (frameAnalysis h ξ₀ b₀ j) := by
    intro j
    rw [coeff, coeff, ← integral_const_mul,
      ← integral_sub_right_eq_self (μ := volume)
        (fun y ↦ conj c * (τF y * conj (frameAnalysis h ξ₀ b₀ j y))) (h / 2)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hA, hτ, sub_add_cancel, map_mul]; ring
  -- bounds on the multiplier
  obtain ⟨B, hB, hBd⟩ := hdecay 0 0
  have hmB : ∀ ζ, ‖mm ζ‖ ≤ B := fun ζ ↦ by
    have := hBd ν (h * (ζ - ξ₀))
    simpa [iteratedDeriv_zero] using this
  have hmc : Continuous mm := ((hsupp ν).1 0).continuous.comp (by fun_prop)
  have hL10 := (fixed_frequency_packet_parseval_identity h ξ₀ hh b₀ hb hreal τF B).1 mm
    hmc.measurable hmB (x - h / 2)
  have hL11 := (smooth_local_multiplier_packet_adaptation (amode ν) b₀ (hsupp' ν) hb
    (hab ν)).1 h ξ₀ hh τF (x - h / 2)
  have hsum := hL10.2
  rw [hL11] at hsum
  have hmF : multiplier1 mm τF (x - h / 2) = multiplier1 mm F x := by
    have : (τF : ℝ → ℂ) = fun y ↦ F (y + h / 2) := funext hτ
    rw [this]; exact k06_mult_shift mm F (h / 2) x
  rw [hmF] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [hC, hS]
  calc conj c * coeff (⇑τF) (frameAnalysis h ξ₀ b₀ j) * (c * frameSynthesis h ξ₀ b₀ mm j (x - h / 2))
      = (conj c * c) * (coeff (⇑τF) (frameAnalysis h ξ₀ b₀ j) *
        frameSynthesis h ξ₀ b₀ mm j (x - h / 2)) := by ring
    _ = _ := by rw [hcc, one_mul]

set_option maxHeartbeats 400000 in
/-- For a mode family with the properties of `selector_cell_fourier_modes`, the
    half-integer frame reproduces
    the localized multiplier, both packets are supported in the lower cell and adapted
    to the standard spatial cell `[hj, h(j+1)) = Cell.mk m j 0`, the synthesis
    adaptation constants decay faster than any power of `|ν|`, and the packets are
    Schwartz functions. Constants are uniform in scale, cell, grid, `j` and `ν`. -/
theorem constructed_frequency_local_packet_frame (b₀ : ℝ → ℂ)
    (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1)
    (amode : ℤ → ℝ → ℂ) (hsupp : ∀ ν, smoothCompact (amode ν) (Ioo (-5/12 : ℝ) (5/12)))
    (hdecay : ∀ r L : ℕ, ∃ C > 0, ∀ ν v,
      ‖iteratedDeriv r (amode ν) v‖ ≤ C * (1 + |(ν : ℝ)|) ^ (-(L : ℤ))) :
    ∃ A > 0,
      (∀ L : ℕ, ∃ CL > 0, ∀ (m n : ℤ) (g : Fin 3) (ν j : ℤ),
        let Lc := Cell.mk (-m) n g
        Adapted1 A (Cell.mk m j 0) Lc.center (halfFrameAnalysis (pow2 m) Lc.center b₀ j) ∧
        Adapted1 (CL * (1 + |(ν : ℝ)|) ^ (-(L : ℤ))) (Cell.mk m j 0) Lc.center
          (halfFrameSynthesis (pow2 m) Lc.center b₀ (amode ν) j) ∧
        tsupport (fourier1 (halfFrameAnalysis (pow2 m) Lc.center b₀ j)) ⊆ Lc.set ∧
        tsupport (fourier1 (halfFrameSynthesis (pow2 m) Lc.center b₀ (amode ν) j)) ⊆ Lc.set) ∧
      (∀ (m : ℤ) (ξ₀ : ℝ) (ν j : ℤ), ∃ φ ψ : SchwartzMap ℝ ℂ,
        ⇑φ = halfFrameAnalysis (pow2 m) ξ₀ b₀ j ∧
        ⇑ψ = halfFrameSynthesis (pow2 m) ξ₀ b₀ (amode ν) j) ∧
      ∀ (m : ℤ) (ξ₀ : ℝ) (ν : ℤ) (F : SchwartzMap ℝ ℂ) (x : ℝ),
        HasSum (fun j : ℤ ↦ coeff F (halfFrameAnalysis (pow2 m) ξ₀ b₀ j) *
            halfFrameSynthesis (pow2 m) ξ₀ b₀ (amode ν) j x)
          (multiplier1 (fun ζ ↦ amode ν (pow2 m * (ζ - ξ₀))) F x) := by
  have hab : ∀ ν, ∀ u ∈ tsupport (amode ν), b₀ u = 1 := fun ν u hu ↦
    hb1 u (Ioo_subset_Icc_self ((hsupp ν).2.2 hu))
  have hsupp' : ∀ ν, smoothCompact (amode ν) (Ioo (-1/2 : ℝ) (1/2)) := fun ν ↦
    ⟨(hsupp ν).1, (hsupp ν).2.1, (hsupp ν).2.2.trans (Ioo_subset_Ioo (by norm_num) (by norm_num))⟩
  -- analysis constant
  set G0 := 𝓕⁻ (hb.2.1.toSchwartzMap (contDiff_infty.mpr hb.1)) with hG0
  have hG0c : (G0 : ℝ → ℂ) = inverse1 b₀ := k06_schwartz_coe hb
  set K0 := ∑ p ∈ Finset.Iic ((40:ℕ), (40:ℕ)), SchwartzMap.seminorm ℝ p.1 p.2 G0
  have hK0 : ∀ p ∈ Finset.Iic ((40:ℕ), (40:ℕ)), SchwartzMap.seminorm ℝ p.1 p.2 G0 ≤ K0 :=
    fun p hp ↦ Finset.single_le_sum (f := fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2 G0)
      (fun p _ ↦ apply_nonneg _ _) hp
  have hK00 : 0 ≤ K0 := Finset.sum_nonneg fun p _ ↦ apply_nonneg _ _
  -- Fourier support in the lower cell
  have hcell : ∀ (m n : ℤ) (g : Fin 3),
      Ioo ((Cell.mk (-m) n g).center - 1/(2 * pow2 m)) ((Cell.mk (-m) n g).center + 1/(2 * pow2 m))
        ⊆ (Cell.mk (-m) n g).set := by
    intro m n g ζ hζ
    have hl : (Cell.mk (-m) n g).length = 1 / pow2 m := by
      simp only [Cell.length, pow2, zpow_neg, one_div]
    have : 1 / (2 * pow2 m) = (Cell.mk (-m) n g).length / 2 := by rw [hl]; field_simp
    rw [this] at hζ
    simp only [Cell.set, Cell.center] at hζ ⊢
    exact ⟨by linarith only [hζ.1], by linarith only [hζ.2]⟩
  refine ⟨2 ^ 40 * K0 + 1, by positivity, fun L ↦ ?_, fun m ξ₀ ν j ↦ ?_,
    fun m ξ₀ ν F x ↦ ?_⟩
  · -- adaptation and supports
    have hsemi := fun p : ℕ × ℕ ↦ k06_mode_semi amode hsupp hdecay L p.1 p.2
    choose Cp hCp0 hCp using hsemi
    set CS := ∑ p ∈ Finset.Iic ((40:ℕ), (40:ℕ)), Cp p
    have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun p _ ↦ hCp0 p
    refine ⟨2 ^ 40 * CS + 1, by positivity, fun m n g ν j ↦ ?_⟩
    intro Lc
    have hh := pow2_pos m
    set w := (1 + |(ν : ℝ)|) ^ (-(L : ℤ))
    have hw : 0 ≤ w := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine k06_adapt G0 K0 _ hK0 (le_add_of_nonneg_right zero_le_one) m j _ _ ?_
      rw [k06_half_eq _ _ hh, k06_mod _ _ _ hh, hG0c]
    · set Gν := 𝓕⁻ ((hsupp ν).2.1.toSchwartzMap (contDiff_infty.mpr (hsupp ν).1))
      have hGνc : (Gν : ℝ → ℂ) = inverse1 (amode ν) := k06_schwartz_coe (hsupp ν)
      refine k06_adapt Gν (CS * w) _ (fun p hp ↦ ?_) ?_ m j _ _ ?_
      · refine (hCp p ν).trans (mul_le_mul_of_nonneg_right ?_ hw)
        exact Finset.single_le_sum (f := Cp) (fun p _ ↦ hCp0 p) hp
      · have : 2 ^ 40 * (CS * w) = (2 ^ 40 * CS) * w := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw
      · rw [k06_synth_eq _ _ hh hb (hab ν), k06_mod _ _ _ hh, hGνc]
    · rw [k06_fourier_half _ _ hh hb]
      exact (k06_Qsc _ _ _ hh hb).2.2.trans (hcell m n g)
    · rw [k06_synth_eq _ _ hh hb (hab ν), l10_inversion (k06_Qsc _ _ _ hh (hsupp' ν))]
      exact (k06_Qsc _ _ _ hh (hsupp' ν)).2.2.trans (hcell m n g)
  · have hh := pow2_pos m
    have hφ := k06_schwartz_coe (k06_Qsc (pow2 m) ξ₀ ((j:ℝ) + 1/2) hh hb)
    have hψ := k06_schwartz_coe (k06_Qsc (pow2 m) ξ₀ ((j:ℝ) + 1/2) hh (hsupp' ν))
    exact ⟨_, _, by rw [hφ, k06_half_eq _ _ hh], by rw [hψ, k06_synth_eq _ _ hh hb (hab ν)]⟩
  · exact half_integer_packet_frame_reproduces b₀ hb hreal hb1 amode hsupp hdecay m ξ₀ ν F x

/-! ### Spatial packet tails -/

/-- The horizontal input `F_{τ,h}(x₁, ·) = H^{τ}_{<h} f(x₁, ·)`. -/
def lowPassInput (Φ : ℝ → ℂ) (h τ : ℝ) (f : Plane → ℂ) (x₁ : ℝ) (y : ℝ) : ℂ :=
  horizontalMultiplier (highHilbertSymbol Φ h τ) f (point x₁ y)

/-- The explicit Fourier-side packet profile. -/
def k07Q (h ξ s : ℝ) (q : ℝ → ℂ) (ζ : ℝ) : ℂ :=
  ((h ^ (1/2 : ℝ) : ℝ) : ℂ) * q (h * (ζ - ξ)) * character (-(s * (h * (ζ - ξ))))

lemma k07_char_contDiff {g : ℝ → ℝ} {r : ℕ} (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun ζ ↦ character (g ζ)) := by
  unfold character
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hg)).mul contDiff_const)

lemma k07_char_mul_neg (u : ℝ) : character u * character (-u) = 1 := by
  rw [← character_add, add_neg_cancel, l10_char_eq]; simp

lemma k07_inv (h ξ s : ℝ) (hh : 0 < h) (q : ℝ → ℂ) (y : ℝ) :
    inverse1 (k07Q h ξ s q) y =
      ((h ^ (-(1/2:ℝ)) : ℝ) : ℂ) * character (ξ * y) * inverse1 q (y / h - s) := by
  rw [inverse1, l10_subst (inv_pos.mpr hh) ξ, inverse1, Complex.real_smul,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : h * (h⁻¹ * u + ξ - ξ) = u := by field_simp; ring
  simp only [k07Q, e]
  have hp : (h⁻¹ : ℝ) * h ^ (1/2:ℝ) = h ^ (-(1/2:ℝ)) := by
    rw [show (-(1/2):ℝ) = (1/2) + (-1) by norm_num, Real.rpow_add hh, Real.rpow_neg_one]; ring
  have hc : character (-(s * u)) * character (y * (h⁻¹ * u + ξ)) =
      character (ξ * y) * character ((y / h - s) * u) := by
    rw [← character_add, ← character_add]; congr 1; field_simp; ring
  calc _ = (((h⁻¹ : ℝ) * h ^ (1/2:ℝ) : ℝ) : ℂ) * q u *
      (character (-(s * u)) * character (y * (h⁻¹ * u + ξ))) := by push_cast; ring
    _ = _ := by rw [hp, hc]; ring

lemma k07_Qsc (h ξ s : ℝ) (hh : 0 < h) {q : ℝ → ℂ} (hq : smoothCompact q (Ioo (-1/2:ℝ) (1/2))) :
    smoothCompact (k07Q h ξ s q) (Ioo (ξ - 1/(2*h)) (ξ + 1/(2*h))) := by
  have hts : tsupport (k07Q h ξ s q) ⊆ Ioo (ξ - 1/(2*h)) (ξ + 1/(2*h)) := by
    refine (tsupport_mul_subset_left.trans tsupport_mul_subset_right).trans ?_
    refine (tsupport_comp_subset_preimage q (f := fun ζ : ℝ ↦ h * (ζ - ξ))
      (by fun_prop)).trans ?_
    intro ζ hζ
    have := hq.2.2 hζ
    simp only [mem_Ioo] at this
    have h2 : 0 < 2 * h := by positivity
    constructor
    · have : -(1/2:ℝ) < h * (ζ - ξ) := by linarith [this.1]
      have : -1/(2*h) < ζ - ξ := by rw [div_lt_iff₀ h2]; linarith
      have e : -1/(2*h) = -(1/(2*h)) := by ring
      linarith
    · have : h * (ζ - ξ) < 1/2 := this.2
      have : ζ - ξ < 1/(2*h) := by rw [lt_div_iff₀ h2]; linarith
      linarith
  refine ⟨fun r ↦ ?_, ?_, hts⟩
  · unfold k07Q
    exact (contDiff_const.mul ((hq.1 r).comp (contDiff_const.mul (contDiff_id.sub
      contDiff_const)))).mul (k07_char_contDiff (contDiff_const.mul (contDiff_const.mul
        (contDiff_id.sub contDiff_const))).neg)
  · exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (hts.trans Ioo_subset_Icc_self)

lemma k07_half_eq (h ξ : ℝ) (hh : 0 < h) (b : ℝ → ℂ) (j : ℤ) :
    halfFrameAnalysis h ξ b j = inverse1 (k07Q h ξ ((j:ℝ) + 1/2) b) := by
  funext y; rw [k07_inv h ξ _ hh]; rfl

lemma k07_frame_eq (h ξ : ℝ) (hh : 0 < h) (b : ℝ → ℂ) (j : ℤ) :
    frameAnalysis h ξ b j = inverse1 (k07Q h ξ (j:ℝ) b) := by
  funext y; rw [k07_inv h ξ _ hh]; rfl

lemma k07_gen_synth (h ξ s : ℝ) (hh : 0 < h) {b a : ℝ → ℂ}
    (hb : smoothCompact b (Ioo (-1/2:ℝ) (1/2))) (hab : ∀ u ∈ tsupport a, b u = 1) :
    multiplier1 (fun ζ ↦ a (h * (ζ - ξ))) (inverse1 (k07Q h ξ s b)) =
      inverse1 (k07Q h ξ s a) := by
  unfold multiplier1
  rw [l10_inversion (k07_Qsc h ξ s hh hb)]
  congr 1; funext ζ
  simp only [k07Q]
  have := l11_ab hab (h * (ζ - ξ))
  calc a (h * (ζ - ξ)) * (((h ^ (1/2:ℝ) : ℝ) : ℂ) * b (h * (ζ - ξ)) *
        character (-(s * (h * (ζ - ξ)))))
      = ((h ^ (1/2:ℝ) : ℝ) : ℂ) * (a (h * (ζ - ξ)) * b (h * (ζ - ξ))) *
        character (-(s * (h * (ζ - ξ)))) := by ring
    _ = _ := by rw [this]

lemma k07_synth_eq (h ξ : ℝ) (hh : 0 < h) {b a : ℝ → ℂ}
    (hb : smoothCompact b (Ioo (-1/2:ℝ) (1/2))) (hab : ∀ u ∈ tsupport a, b u = 1) (j : ℤ) :
    halfFrameSynthesis h ξ b a j = inverse1 (k07Q h ξ ((j:ℝ) + 1/2) a) := by
  unfold halfFrameSynthesis
  rw [k07_half_eq h ξ hh, k07_gen_synth h ξ _ hh hb hab]

lemma k07_schwartz_coe {q : ℝ → ℂ} {S : Set ℝ} (hq : smoothCompact q S) :
    ((𝓕⁻ (hq.2.1.toSchwartzMap (contDiff_infty.mpr hq.1)) : SchwartzMap ℝ ℂ) : ℝ → ℂ) =
      inverse1 q := by
  rw [l10_inverse1_eq, SchwartzMap.fourierInv_coe]; rfl

/-- Translating a Schwartz input commutes with the Fourier multiplier. -/
lemma k07_mult_shift (m : ℝ → ℂ) (F : ℝ → ℂ) (t x : ℝ) :
    multiplier1 m (fun y ↦ F (y + t)) (x - t) = multiplier1 m F x := by
  have hf : ∀ ζ, fourier1 (fun y ↦ F (y + t)) ζ = character (t * ζ) * fourier1 F ζ := by
    intro ζ
    rw [fourier1, fourier1, ← integral_const_mul]
    rw [← integral_add_right_eq_self (μ := volume)
      (fun y ↦ character (t * ζ) * (F y * character (-y * ζ))) t]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    have : character (-y * ζ) = character (t * ζ) * character (-(y + t) * ζ) := by
      rw [← character_add]; congr 1; ring
    rw [this]; ring
  simp only [multiplier1, inverse1, hf]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  have : character (x * ζ) = character (t * ζ) * character ((x - t) * ζ) := by
    rw [← character_add]; congr 1; ring
  simp only
  rw [this]; ring

lemma k07_coeff (h ξ : ℝ) (hh : 0 < h) (β : ℝ → ℂ) (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (hreal : ∀ u, (β u).im = 0) (f : ℝ → ℂ) (hf : Integrable f) (j : ℤ) :
    coeff f (frameAnalysis h ξ β j) =
      ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * conj (l10Fc (-1/2) (l10F h ξ β f) j) := by
  have hβc : ∀ u, conj (β u) = β u := fun u => Complex.conj_eq_iff_im.mpr (hreal u)
  have hβcont : Continuous β := (hβ.1 0).continuous
  have hβi : Integrable β := hβcont.integrable_of_hasCompactSupport hβ.2.1
  set K : ℝ → ℝ → ℂ := fun y ζ => f y * β ζ * character (-(ξ*y) - (y/h - j)*ζ)
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hp : Integrable (fun z : ℝ × ℝ => f z.1 * β z.2) (volume.prod volume) :=
      hf.mul_prod hβi
    refine hp.mono ?_ (ae_of_all _ fun z => ?_)
    · refine hp.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      have := continuous_character
      fun_prop
    · show ‖f z.1 * β z.2 * character _‖ ≤ _
      rw [norm_mul, norm_character, mul_one, norm_mul]
  have h1 : coeff f (frameAnalysis h ξ β j) =
      ((h^(-(1/2:ℝ)) : ℝ) : ℂ) * ∫ y, ∫ ζ, K y ζ := by
    rw [coeff, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [frameAnalysis, inverse1, map_mul, Complex.conj_ofReal, ← integral_conj,
      l10_char_conj]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [K, hβc]
    rw [show -(ξ*y) - (y/h - j)*ζ = -(ξ*y) + -((y/h-j)*ζ) by ring, character_add]
    ring
  rw [h1, integral_integral_swap hK]
  congr 1
  rw [l10Fc, ← integral_conj, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by simp [l10F, l10_supp hβ hu])]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have hpt : ∀ y, K y ζ = (β ζ * character (j*ζ)) * (f y * character (-y * (h⁻¹*ζ+ξ))) := by
    intro y
    simp only [K]
    rw [show -(ξ*y) - (y/h - j)*ζ = j*ζ + -y * (h⁻¹*ζ+ξ) by field_simp; ring, character_add]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  simp only [l10F, map_mul, l10_char_conj, RCLike.conj_conj, hβc, fourier1, neg_neg]
  ring

lemma k07_pointwise (h ξ : ℝ) (hh : 0 < h)
    (β : ℝ → ℂ) (hβ : smoothCompact β (Ioo (-1/2:ℝ) (1/2)))
    (hreal : ∀ u, (β u).im = 0) (f : ℝ → ℂ) (hf : Integrable f) (B Cβ : ℝ) (hCβ : ∀ u, ‖β u‖ ≤ Cβ)
    (m : ℝ → ℂ) (hm : Measurable m) (hmB : ∀ ζ, ‖m ζ‖ ≤ B) (x : ℝ) :
    Summable (fun j : ℤ => ‖frameSynthesis h ξ β m j x‖^2) ∧
    ∑' j : ℤ, ‖frameSynthesis h ξ β m j x‖^2 ≤ (h^(-(1/2:ℝ)))^2 * (B*Cβ)^2 ∧
    HasSum (fun j : ℤ ↦ coeff f (frameAnalysis h ξ β j)*frameSynthesis h ξ β m j x)
        (frameOutput h ξ β m f x) := by
  set p : ℝ := h^(-(1/2:ℝ)) with hp
  have hβcont : Continuous β := (hβ.1 0).continuous
  have hG : Measurable (l10G h ξ β m x) := by
    unfold l10G
    have h1 : Measurable fun u : ℝ => m (h⁻¹*u+ξ) := hm.comp (by fun_prop)
    have h2 : Continuous fun u : ℝ => character (x*(h⁻¹*u+ξ)) := continuous_character.comp (by fun_prop)
    exact (h1.mul hβcont.measurable).mul h2.measurable
  have hGb : ∀ u, ‖l10G h ξ β m x u‖ ≤ B*Cβ := by
    intro u
    simp only [l10G, norm_mul, norm_character, mul_one]
    exact mul_le_mul (hmB _) (hCβ u) (norm_nonneg _) ((norm_nonneg _).trans (hmB 0))
  have hGL := l10_memLp hG _ hGb (-1/2)
  have hf1 : Continuous (fourier1 f) := by
    rw [l10_fourier1_eq]; exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  have hFm : Measurable (l10F h ξ β f) := by
    unfold l10F
    exact ((Complex.continuous_conj.comp (hf1.comp (by fun_prop))).mul hβcont).measurable
  have hFb : ∀ u, ‖l10F h ξ β f u‖ ≤ (∫ y, ‖f y‖) * Cβ := by
    intro u
    simp only [l10F, norm_mul, RCLike.norm_conj]
    refine mul_le_mul ?_ (hCβ u) (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    rw [l10_fourier1_eq]; exact Real.norm_fourier_le_integral_norm _ _
  have hFL := l10_memLp hFm _ hFb (-1/2)
  obtain ⟨hs, hsle⟩ := l10_sq (-1/2) hGL _ hGb
  have hnorm : ∀ j : ℤ, ‖frameSynthesis h ξ β m j x‖^2 = p^2 * ‖l10Fc (-1/2) (l10G h ξ β m x) j‖^2 := by
    intro j
    rw [l10_synth h ξ hh β hβ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hnorm]; exact hs.mul_left _
  · simp_rw [hnorm]; rw [hs.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hsle (by positivity)
  · have hpar := (l10_parseval (-1/2) hFL hGL).mul_left ((h⁻¹ : ℝ) : ℂ)
    rw [← l10_output h ξ hh β hβ hreal] at hpar
    refine hpar.congr_fun fun j => ?_
    rw [k07_coeff h ξ hh β hβ hreal f hf, l10_synth h ξ hh β hβ]
    have hpp : p * p = h⁻¹ := by
      rw [hp, ← Real.rpow_add hh]; norm_num; exact Real.rpow_neg_one h
    calc _ = ((p * p : ℝ) : ℂ) * (conj (l10Fc (-1/2) (l10F h ξ β f) j) *
        l10Fc (-1/2) (l10G h ξ β m x) j) := by push_cast; ring
      _ = _ := by rw [hpp]

lemma k07_frame_out (h ξ : ℝ) {a β : ℝ → ℂ} (hβ1 : ∀ u ∈ tsupport a, β u = 1) (f : ℝ → ℂ) (x : ℝ) :
    frameOutput h ξ β (fun ζ ↦ a (h*(ζ-ξ))) f x = multiplier1 (fun ζ ↦ a (h*(ζ-ξ))) f x := by
  simp only [frameOutput, multiplier1, inverse1]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have hab := l11_ab hβ1 (h*(ζ-ξ))
  calc _ = (a (h*(ζ-ξ)) * β (h*(ζ-ξ))) * β (h*(ζ-ξ)) * fourier1 f ζ * character (x*ζ) := by ring
    _ = _ := by rw [hab, hab]

/-- The half-integer frame identity for an integrable input, with the synthesis `ℓ²` bound. -/
lemma k07_half_sum (h ξ : ℝ) (hh : 0 < h) {b a : ℝ → ℂ}
    (hb : smoothCompact b (Ioo (-1/2:ℝ) (1/2))) (hreal : ∀ u, (b u).im = 0)
    (ha : smoothCompact a (Ioo (-1/2:ℝ) (1/2))) (hab : ∀ u ∈ tsupport a, b u = 1)
    (B Cβ : ℝ) (hCβ : ∀ u, ‖b u‖ ≤ Cβ) (hB : ∀ v, ‖a v‖ ≤ B)
    (F : ℝ → ℂ) (hF : Integrable F) (x : ℝ) :
    Summable (fun j : ℤ ↦ ‖halfFrameSynthesis h ξ b a j x‖ ^ 2) ∧
    ∑' j : ℤ, ‖halfFrameSynthesis h ξ b a j x‖ ^ 2 ≤ (h ^ (-(1/2:ℝ))) ^ 2 * (B * Cβ) ^ 2 ∧
    HasSum (fun j : ℤ ↦ coeff F (halfFrameAnalysis h ξ b j) * halfFrameSynthesis h ξ b a j x)
      (multiplier1 (fun ζ ↦ a (h * (ζ - ξ))) F x) := by
  set c := character (ξ * (h / 2)) with hc
  set mm : ℝ → ℂ := fun ζ ↦ a (h * (ζ - ξ)) with hmm
  have hcc : conj c * c = 1 := by
    rw [hc, l10_char_conj, mul_comm]; exact k07_char_mul_neg _
  have hcn : ‖c‖ = 1 := norm_character _
  have hA : ∀ j y, halfFrameAnalysis h ξ b j y = c * frameAnalysis h ξ b j (y - h / 2) := by
    intro j y
    simp only [halfFrameAnalysis, frameAnalysis, hc]
    have e : (y - h / 2) / h - (j:ℝ) = y / h - ((j:ℝ) + 1/2) := by field_simp; ring
    rw [e]
    have e2 : character (ξ * y) = character (ξ * (h / 2)) * character (ξ * (y - h / 2)) := by
      rw [← character_add]; congr 1; ring
    rw [e2]; ring
  have hS : ∀ j x, halfFrameSynthesis h ξ b a j x = c * frameSynthesis h ξ b mm j (x - h / 2) := by
    intro j x
    rw [k07_synth_eq _ _ hh hb hab, k07_inv _ _ _ hh]
    unfold frameSynthesis
    rw [k07_frame_eq _ _ hh, hmm, k07_gen_synth _ _ _ hh hb hab, k07_inv _ _ _ hh]
    simp only [hc]
    have e : (x - h / 2) / h - (j:ℝ) = x / h - ((j:ℝ) + 1/2) := by field_simp; ring
    rw [e]
    have e2 : character (ξ * x) = character (ξ * (h / 2)) * character (ξ * (x - h / 2)) := by
      rw [← character_add]; congr 1; ring
    rw [e2]; ring
  set τF : ℝ → ℂ := fun y ↦ F (y + h / 2) with hτF
  have hτi : Integrable τF := hF.comp_add_right (h / 2)
  have hC : ∀ j, coeff F (halfFrameAnalysis h ξ b j) = conj c * coeff τF (frameAnalysis h ξ b j) := by
    intro j
    rw [coeff, coeff, ← integral_const_mul,
      ← integral_sub_right_eq_self (μ := volume)
        (fun y ↦ conj c * (τF y * conj (frameAnalysis h ξ b j y))) (h / 2)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hA, hτF, sub_add_cancel, map_mul]; ring
  have hmB : ∀ ζ, ‖mm ζ‖ ≤ B := fun ζ ↦ hB _
  have hmc : Continuous mm := (ha.1 0).continuous.comp (by fun_prop)
  obtain ⟨hs, hsle, hsum⟩ := k07_pointwise h ξ hh b hb hreal τF hτi B Cβ hCβ mm hmc.measurable hmB
    (x - h / 2)
  have hnorm : ∀ j, ‖halfFrameSynthesis h ξ b a j x‖ ^ 2 = ‖frameSynthesis h ξ b mm j (x - h / 2)‖ ^ 2 := by
    intro j; rw [hS, norm_mul, hcn, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hnorm]; exact hs
  · simp_rw [hnorm]; exact hsle
  · rw [k07_frame_out h ξ hab τF (x - h / 2)] at hsum
    have hmF : multiplier1 mm τF (x - h / 2) = multiplier1 mm F x := k07_mult_shift mm F (h / 2) x
    rw [hmF] at hsum
    refine hsum.congr_fun fun j ↦ ?_
    rw [hC, hS]
    calc conj c * coeff τF (frameAnalysis h ξ b j) * (c * frameSynthesis h ξ b mm j (x - h / 2))
        = (conj c * c) * (coeff τF (frameAnalysis h ξ b j) *
          frameSynthesis h ξ b mm j (x - h / 2)) := by ring
      _ = _ := by rw [hcc, one_mul]

lemma k07_point_eq (x y : ℝ) : point x y = x • point 1 0 + y • point 0 1 := by
  ext i; fin_cases i <;> simp [point]

lemma k07_point_abs (x y : ℝ) : |x| ≤ ‖point x y‖ ∧ |y| ≤ ‖point x y‖ := by
  have h0 := PiLp.norm_apply_le (point x y) 0
  have h1 := PiLp.norm_apply_le (point x y) 1
  have e0 : (point x y) 0 = x := by simp [point]
  have e1 : (point x y) 1 = y := by simp [point]
  rw [e0, Real.norm_eq_abs] at h0
  rw [e1, Real.norm_eq_abs] at h1
  exact ⟨h0, h1⟩

lemma k07_norm_e0 : ‖point 1 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [point]

lemma k07_w2_int : Integrable (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine this.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

lemma k07_w4_int : Integrable (fun x : ℝ ↦ ((1 + |x|) ^ 4)⁻¹) := by
  refine k07_w2_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))

lemma k07_slice_contDiff (f : SchwartzMap Plane ℂ) (y : ℝ) (r : ℕ) :
    ContDiff ℝ r (fun x ↦ f (point x y)) := by
  have : (fun x ↦ f (point x y)) = fun x ↦ f (x • point 1 0 + y • point 0 1) := by
    funext x; rw [k07_point_eq]
  rw [this]; exact (f.smooth r).comp ((contDiff_id.smul contDiff_const).add contDiff_const)

lemma k07_slice (f : SchwartzMap Plane ℂ) : ∃ C, 0 ≤ C ∧ ∀ k ≤ 2, ∀ x y : ℝ,
    ‖iteratedDeriv k (fun x ↦ f (point x y)) x‖ ≤ C * ((1 + |x|) ^ 2)⁻¹ * ((1 + |y|) ^ 4)⁻¹ := by
  set S := (2:ℝ) ^ 6 * (Finset.Iic ((6:ℕ), (2:ℕ))).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨S, by positivity, fun k hk x y ↦ ?_⟩
  set L : ℝ →L[ℝ] Plane := ContinuousLinearMap.toSpanSingleton ℝ (point 1 0) with hL
  set g : Plane → ℂ := fun z ↦ f (z + y • point 0 1) with hg
  have hfun : (fun x ↦ f (point x y)) = g ∘ L := by
    funext x; rw [k07_point_eq x y]; simp only [g, L, Function.comp, ContinuousLinearMap.toSpanSingleton_apply]
  have hgs : ContDiff ℝ k g := (f.smooth k).comp (contDiff_id.add contDiff_const)
  rw [hfun, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    L.iteratedFDeriv_comp_right hgs x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [L, ContinuousLinearMap.norm_toSpanSingleton, k07_norm_e0, Finset.prod_const_one,
    mul_one]
  rw [hg, iteratedFDeriv_comp_add_right]
  have hp : (ContinuousLinearMap.toSpanSingleton ℝ (point 1 0)) x + y • point 0 1 = point x y := by
    rw [ContinuousLinearMap.toSpanSingleton_apply, k07_point_eq x y]
  rw [hp]
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((6:ℕ), (2:ℕ))) (k := 6)
    (n := k) le_rfl hk f (point x y)
  obtain ⟨hx, hy⟩ := k07_point_abs x y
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

lemma k07_Fbound (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) : ∃ D, 0 ≤ D ∧ ∀ x0 y : ℝ,
      ‖multiplier1 m (fun x ↦ f (point x y)) x0‖ ≤ D * ((1 + |y|) ^ 4)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := k07_slice f
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set K1 := C * Iw * (1 + (4 * Real.pi ^ 2)⁻¹) with hK1d
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨B * K1 * Real.pi, by positivity, fun x0 y ↦ ?_⟩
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

lemma k07_meas (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (x0 : ℝ) :
    AEStronglyMeasurable (fun y ↦ multiplier1 m (fun x ↦ f (point x y)) x0) volume := by
  have hc := continuous_character
  have hK : StronglyMeasurable
      (fun p : (ℝ × ℝ) × ℝ ↦ f (point p.2 p.1.1) * character (-p.2 * p.1.2)) := by
    apply Continuous.stronglyMeasurable
    have hp : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ point p.2 p.1.1) := by
      have e : (fun p : (ℝ × ℝ) × ℝ ↦ point p.2 p.1.1) =
          fun p ↦ p.2 • point 1 0 + p.1.1 • point 0 1 := funext fun p ↦ k07_point_eq _ _
      rw [e]; fun_prop
    exact (f.continuous.comp hp).mul (hc.comp (by fun_prop))
  have h1 : StronglyMeasurable (fun q : ℝ × ℝ ↦ fourier1 (fun x ↦ f (point x q.1)) q.2) :=
    hK.integral_prod_right' (ν := volume)
  have h2 : StronglyMeasurable (fun q : ℝ × ℝ ↦
      m q.2 * fourier1 (fun x ↦ f (point x q.1)) q.2 * character (x0 * q.2)) := by
    refine ((hm.comp measurable_snd).stronglyMeasurable.mul h1).mul ?_
    exact (hc.comp (by fun_prop)).stronglyMeasurable
  exact (h2.integral_prod_right' (ν := volume)).aestronglyMeasurable

lemma k07_realSign_meas : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma k07_realSign_abs (x : ℝ) : |realSign x| ≤ 1 := by
  unfold realSign; split_ifs <;> norm_num

lemma k07_hs (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (BΦ : ℝ) (hBΦ : ∀ u, ‖Φ u‖ ≤ BΦ) (h τ : ℝ) :
    Measurable (highHilbertSymbol Φ h τ) ∧ ∀ ξ, ‖highHilbertSymbol Φ h τ ξ‖ ≤ 1 + BΦ := by
  have hs : Measurable (fun ξ : ℝ ↦ ((realSign (ξ - τ) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (k07_realSign_meas.comp (measurable_id.sub_const τ))
  have hp : Measurable (fun ξ ↦ Φ (h * (ξ - τ))) := (hΦ.comp (by fun_prop)).measurable
  refine ⟨?_, fun ξ ↦ ?_⟩
  · unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
    exact (measurable_const.mul hs).sub ((measurable_const.mul hs).mul hp)
  · unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
    have h1 : ‖Complex.I * ((realSign (ξ - τ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact k07_realSign_abs _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (Complex.I * _) (Φ _)]
    have := hBΦ (h * (ξ - τ))
    have h0 : 0 ≤ ‖Φ (h * (ξ - τ))‖ := norm_nonneg _
    nlinarith [norm_nonneg (Complex.I * ((realSign (ξ - τ) : ℝ) : ℂ))]

lemma k07_lpi (Φ : ℝ → ℂ) (h τ : ℝ) (f : Plane → ℂ) (x0 : ℝ) :
    lowPassInput Φ h τ f x0 =
      fun y ↦ multiplier1 (highHilbertSymbol Φ h τ) (fun x ↦ f (point x y)) x0 := by
  funext y
  simp only [lowPassInput, horizontalMultiplier]
  have h0 : (point x0 y) 0 = x0 := by simp [point]
  have h1 : (point x0 y) 1 = y := by simp [point]
  rw [h0, h1]

lemma k07_G0 {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S) :
    ∃ E, 0 ≤ E ∧ ∀ z, ‖inverse1 b z‖ ≤ E * ((1 + |z|) ^ 4)⁻¹ := by
  set G := 𝓕⁻ (hb.2.1.toSchwartzMap (contDiff_infty.mpr hb.1))
  have hG : (G : ℝ → ℂ) = inverse1 b := k07_schwartz_coe hb
  set E := (2:ℝ) ^ 4 * (Finset.Iic ((4:ℕ), (0:ℕ))).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) G
  refine ⟨E, by positivity, fun z ↦ ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((4:ℕ), (0:ℕ))) (k := 4)
    (n := 0) le_rfl le_rfl G z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hG] at h1
  have hp : 0 < (1 + |z|) ^ 4 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  exact h1

lemma k07_peetre (h y s : ℝ) (hh : 0 < h) :
    1 + |s| ≤ (1 + 1/h) * (1 + |y|) * (1 + |y/h - s|) := by
  have h1 : |s| ≤ |y| * (1/h) + |y/h - s| := by
    have := abs_sub (y/h) (y/h - s)
    rw [sub_sub_cancel, abs_div, abs_of_pos hh] at this
    calc |s| ≤ |y| / h + |y/h - s| := this
      _ = _ := by ring
  have ha : 0 < 1/h := by positivity
  have hY := abs_nonneg y
  have hT := abs_nonneg (y/h - s)
  nlinarith [mul_nonneg hY hT, mul_nonneg (mul_nonneg hY hT) ha.le, mul_nonneg ha.le hT,
    mul_nonneg hY ha.le]

lemma k07_weight (h y s : ℝ) (hh : 0 < h) :
    ((1 + |y|) ^ 4)⁻¹ * ((1 + |y/h - s|) ^ 4)⁻¹ ≤
      (1 + 1/h) ^ 2 * ((1 + |s|) ^ 2)⁻¹ * ((1 + |y|) ^ 2)⁻¹ := by
  set P := 1 + |y|
  set Q := 1 + |y/h - s|
  set Sx := 1 + |s|
  set c := 1 + 1/h
  have hP : 1 ≤ P := by simp only [P]; linarith [abs_nonneg y]
  have hQ : 1 ≤ Q := by simp only [Q]; linarith [abs_nonneg (y/h - s)]
  have hS : 1 ≤ Sx := by simp only [Sx]; linarith [abs_nonneg s]
  have hc : 1 ≤ c := by simp only [c]; have : 0 < 1/h := by positivity
                        linarith
  have hpe : Sx ≤ c * P * Q := k07_peetre h y s hh
  have k1 : Sx ^ 2 ≤ (c * P * Q) ^ 2 := pow_le_pow_left₀ (by linarith) hpe 2
  have k2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  have key : Sx ^ 2 * P ^ 2 ≤ c ^ 2 * (P ^ 4 * Q ^ 4) := by
    have : (c * P * Q) ^ 2 * P ^ 2 = c ^ 2 * (P ^ 4 * Q ^ 2) := by ring
    calc Sx ^ 2 * P ^ 2 ≤ (c * P * Q) ^ 2 * P ^ 2 := by gcongr
      _ = c ^ 2 * (P ^ 4 * Q ^ 2) := this
      _ ≤ c ^ 2 * (P ^ 4 * Q ^ 4) := by gcongr
  have hc0 : 0 < c ^ 2 := by positivity
  calc (P ^ 4)⁻¹ * (Q ^ 4)⁻¹ = (P ^ 4 * Q ^ 4)⁻¹ := (mul_inv _ _).symm
    _ ≤ (Sx ^ 2 * P ^ 2 / c ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by rw [div_le_iff₀ hc0]; linarith [key])
    _ = c ^ 2 * (Sx ^ 2)⁻¹ * (P ^ 2)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_inv]; ring

lemma k07_coeff_dom (h ξ : ℝ) (hh : 0 < h) {b : ℝ → ℂ} {S : Set ℝ} (hb : smoothCompact b S)
    (D : ℝ) (hD0 : 0 ≤ D) : ∃ K, 0 ≤ K ∧ ∀ F : ℝ → ℂ, (∀ y, ‖F y‖ ≤ D * ((1 + |y|) ^ 4)⁻¹) →
      ∀ j : ℤ, ‖coeff F (halfFrameAnalysis h ξ b j)‖ ≤ K * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹ := by
  obtain ⟨E, hE0, hE⟩ := k07_G0 hb
  set Iw := ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹
  have hIw : 0 ≤ Iw := integral_nonneg fun x ↦ by positivity
  set p := h ^ (-(1/2:ℝ))
  have hp : 0 < p := by positivity
  set c := 1 + 1/h
  refine ⟨D * p * E * c ^ 2 * Iw, by positivity, fun F hF j ↦ ?_⟩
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

lemma k07_sum_nat : Summable (fun n : ℕ ↦ (((n:ℝ) + 1) ^ 2)⁻¹) := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, (((i:ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 1 / ((n:ℝ) + 1/2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have e : (((n:ℝ) + 1) ^ 2)⁻¹ ≤ 1 / ((n:ℝ) + 1/2) - 1 / (((n + 1 : ℕ) : ℝ) + 1/2) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  refine summable_of_sum_range_le (c := 2) (fun n ↦ by positivity) (fun n ↦ ?_)
  have : 0 ≤ 1 / ((n:ℝ) + 1/2) := by positivity
  linarith [key n]

lemma k07_sum_w (K : ℝ) : Summable (fun j : ℤ ↦ (K * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) ^ 2) := by
  have hb : ∀ j : ℤ, ∀ n : ℕ, (n:ℝ) + 1 ≤ 2 * (1 + |(j:ℝ) + 1/2|) → 
      (K * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) ^ 2 ≤ K ^ 2 * 16 * (((n:ℝ) + 1) ^ 2)⁻¹ := by
    intro j n hjn
    have h1 : 1 ≤ 1 + |(j:ℝ) + 1/2| := by linarith [abs_nonneg ((j:ℝ) + 1/2)]
    set X := 1 + |(j:ℝ) + 1/2|
    have hX : 0 < X := by linarith
    rw [mul_pow, inv_pow, ← pow_mul]
    have hK := sq_nonneg K
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((n:ℝ) + 1) ^ 2 ≤ 4 * X ^ 2 := by nlinarith
    have hX4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have e : X ^ (2 * 2) = X ^ 4 := by norm_num
    rw [e]; nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ hb n n ?_)
      (k07_sum_nat.mul_left (K ^ 2 * 16))
    push_cast
    rw [abs_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ hb (-n) n ?_)
      (k07_sum_nat.mul_left (K ^ 2 * 16))
    push_cast
    have : (n:ℝ) - 1/2 ≤ |-(n:ℝ) + 1/2| := by
      rw [show -(n:ℝ) + 1/2 = -((n:ℝ) - 1/2) by ring, abs_neg]; exact le_abs_self _
    linarith

/-- A tail estimate uniform over coefficient sequences with a common square-summable majorant. -/
lemma k07_tail (A : ℤ → ℝ) (hA : Summable fun j ↦ A j ^ 2) (M : ℝ)
    (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) : ∃ R : ℕ, ∀ (a b : ℤ → ℂ) (s : ℂ), (∀ j, ‖a j‖ ≤ A j) →
      Summable (fun j ↦ ‖b j‖ ^ 2) → ∑' j, ‖b j‖ ^ 2 ≤ M → HasSum (fun j ↦ a j * b j) s →
      ∀ S : Finset ℤ, Finset.Icc (-(R:ℤ)) R ⊆ S → ‖∑ j ∈ S, a j * b j - s‖ < ε := by
  set M' := M + 1 with hM'
  have hM'p : 0 < M' := by linarith
  set δ := ε ^ 2 / (4 * M') with hδ
  have hδp : 0 < δ := by positivity
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, ∑' j, A j ^ 2 - ∑ j ∈ T, A j ^ 2 < δ := by
    have h2 := hA.hasSum
    rw [HasSum] at h2
    change Tendsto _ atTop _ at h2
    rw [Metric.tendsto_atTop] at h2
    obtain ⟨T, hT⟩ := h2 δ hδp
    refine ⟨T, ?_⟩
    have := hT T le_rfl
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  refine ⟨T.sup Int.natAbs, ?_⟩
  intro a b s haA hb hbM hab S hS
  have hTS : T ⊆ S := by
    intro j hj
    apply hS
    have h1 : j.natAbs ≤ T.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hj
    rw [Finset.mem_Icc]
    constructor <;> omega
  set t := 2 * M' / ε with ht
  have htp : 0 < t := by positivity
  set c₁ : ℤ → ℂ := fun j ↦ if j ∈ S then 0 else a j * b j
  have hc₂ : HasSum (fun j ↦ if j ∈ S then a j * b j else 0) (∑ j ∈ S, a j * b j) := by
    have : HasSum (fun j ↦ if j ∈ S then a j * b j else 0)
        (∑ j ∈ S, (if j ∈ S then a j * b j else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun j hj ↦ by simp [hj])
    convert this using 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hc₁ : HasSum c₁ (s - ∑ j ∈ S, a j * b j) := by
    convert hab.sub hc₂ using 1
    funext j; simp only [c₁]; split_ifs <;> simp
  set g : ℤ → ℝ := fun j ↦ t / 2 * (if j ∈ S then 0 else A j ^ 2) + 1 / (2 * t) * ‖b j‖ ^ 2
  have hga : Summable (fun j ↦ if j ∈ S then (0:ℝ) else A j ^ 2) :=
    hA.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) (fun j ↦ by split_ifs <;> simp [sq_nonneg])
  have hg : Summable g := (hga.mul_left _).add (hb.mul_left _)
  have hle : ∀ j, ‖c₁ j‖ ≤ g j := by
    intro j
    simp only [c₁, g]
    split_ifs
    · simp only [norm_zero, mul_zero, zero_add]; positivity
    · rw [norm_mul]
      have hx := norm_nonneg (a j); have hy := norm_nonneg (b j)
      have haj := haA j
      have key : 2 * t * (‖a j‖ * ‖b j‖) ≤ t ^ 2 * A j ^ 2 + ‖b j‖ ^ 2 := by
        have : ‖a j‖ ^ 2 ≤ A j ^ 2 := pow_le_pow_left₀ hx haj 2
        nlinarith [sq_nonneg (t * ‖a j‖ - ‖b j‖)]
      rw [show t / 2 * A j ^ 2 + 1 / (2 * t) * ‖b j‖ ^ 2 =
        (t ^ 2 * A j ^ 2 + ‖b j‖ ^ 2) / (2 * t) by field_simp]
      rw [le_div_iff₀ (by positivity)]; linarith
  have hn : ‖s - ∑ j ∈ S, a j * b j‖ ≤ ∑' j, g j := by
    rw [← hc₁.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle)).trans
      ((hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle).tsum_le_tsum hle hg)
  have htail : ∑' j, (if j ∈ S then (0:ℝ) else A j ^ 2) < δ := by
    have e1 : ∑' j, (if j ∈ S then (0:ℝ) else A j ^ 2) = ∑' j, A j ^ 2 - ∑ j ∈ S, A j ^ 2 := by
      have h3 : HasSum (fun j ↦ if j ∈ S then A j ^ 2 else (0:ℝ)) (∑ j ∈ S, A j ^ 2) := by
        have : HasSum (fun j ↦ if j ∈ S then A j ^ 2 else (0:ℝ))
          (∑ j ∈ S, (if j ∈ S then A j ^ 2 else (0:ℝ))) :=
          hasSum_sum_of_ne_finset_zero (fun j hj ↦ by simp [hj])
        convert this using 1
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      refine HasSum.tsum_eq ?_
      convert hA.hasSum.sub h3 using 1
      funext j; split_ifs <;> simp
    rw [e1]
    have : ∑ j ∈ T, A j ^ 2 ≤ ∑ j ∈ S, A j ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ ↦ by positivity)
    linarith
  have hgsum : ∑' j, g j = t / 2 * ∑' j, (if j ∈ S then (0:ℝ) else A j ^ 2) +
      1 / (2 * t) * ∑' j, ‖b j‖ ^ 2 := by
    rw [(hga.mul_left _).tsum_add (hb.mul_left _), hga.tsum_mul_left, hb.tsum_mul_left]
  have h1 : t / 2 * ∑' j, (if j ∈ S then (0:ℝ) else A j ^ 2) ≤ t / 2 * δ := by
    have := htail.le; gcongr
  have h2 : 1 / (2 * t) * ∑' j, ‖b j‖ ^ 2 ≤ 1 / (2 * t) * M' := by
    gcongr; linarith
  have h3 : t / 2 * δ = ε / 4 := by
    rw [ht, hδ]; field_simp
  have h4 : 1 / (2 * t) * M' = ε / 4 := by
    rw [ht]; field_simp; ring
  rw [norm_sub_rev]
  linarith

/-- `finite_selector_spatial_packet_tails` for a single parameter, scale, center and mode:
    uniform in both output coordinates. -/
lemma k07_single (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (b₀ : ℝ → ℂ) (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1)
    (a : ℝ → ℂ) (ha : smoothCompact a (Ioo (-5/12 : ℝ) (5/12)))
    (τ : ℝ) (mξ : ℤ × ℝ) (f : SchwartzMap Plane ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ J : Finset ℤ, Finset.Icc (-(R : ℤ)) R ⊆ J → ∀ x0 x1 : ℝ,
      ‖(∑ j ∈ J, coeff (lowPassInput Φ (pow2 mξ.1) τ f x0)
            (halfFrameAnalysis (pow2 mξ.1) mξ.2 b₀ j) *
          halfFrameSynthesis (pow2 mξ.1) mξ.2 b₀ a j x1) -
        multiplier1 (fun ζ ↦ a (pow2 mξ.1 * (ζ - mξ.2)))
          (lowPassInput Φ (pow2 mξ.1) τ f x0) x1‖ < ε := by
  set h := pow2 mξ.1
  have hh : 0 < h := pow2_pos _
  have hab : ∀ u ∈ tsupport a, b₀ u = 1 := fun u hu ↦ hb1 u (Ioo_subset_Icc_self (ha.2.2 hu))
  have ha' : smoothCompact a (Ioo (-1/2 : ℝ) (1/2)) :=
    ⟨ha.1, ha.2.1, ha.2.2.trans (Ioo_subset_Ioo (by norm_num) (by norm_num))⟩
  have hΦc : Continuous Φ := (hΦ.1 0).continuous
  obtain ⟨BΦ, hBΦ⟩ := hΦc.bounded_above_of_compact_support hΦ.2.1
  have hBΦ0 : 0 ≤ BΦ := (norm_nonneg _).trans (hBΦ 0)
  obtain ⟨hms, hmb⟩ := k07_hs Φ hΦc BΦ hBΦ h τ
  obtain ⟨D, hD0, hD⟩ := k07_Fbound f (highHilbertSymbol Φ h τ) (1 + BΦ) (by linarith) hmb
  obtain ⟨K, hK0, hK⟩ := k07_coeff_dom h mξ.2 hh hb D hD0
  obtain ⟨Cβ, hCβ⟩ := (hb.1 0).continuous.bounded_above_of_compact_support hb.2.1
  obtain ⟨Ba, hBa⟩ := (ha.1 0).continuous.bounded_above_of_compact_support ha.2.1
  obtain ⟨R, hR⟩ := k07_tail (fun j : ℤ ↦ K * ((1 + |(j:ℝ) + 1/2|) ^ 2)⁻¹) (k07_sum_w K)
    ((h ^ (-(1/2:ℝ))) ^ 2 * (Ba * Cβ) ^ 2) (by positivity) ε hε
  refine ⟨R, fun J hJ x0 x1 ↦ ?_⟩
  set F := lowPassInput Φ h τ f x0 with hFdef
  have hFe : F = fun y ↦ multiplier1 (highHilbertSymbol Φ h τ) (fun x ↦ f (point x y)) x0 :=
    k07_lpi Φ h τ f x0
  have hFb : ∀ y, ‖F y‖ ≤ D * ((1 + |y|) ^ 4)⁻¹ := fun y ↦ by rw [hFe]; exact hD x0 y
  have hFi : Integrable F := by
    rw [hFe]
    refine (k07_w4_int.const_mul D).mono' (k07_meas f _ hms x0) (ae_of_all _ fun y ↦ ?_)
    exact hD x0 y
  obtain ⟨hs, hsle, hsum⟩ := k07_half_sum h mξ.2 hh hb hreal ha' hab Ba Cβ hCβ hBa F hFi x1
  exact hR _ _ _ (fun j ↦ hK F hFb j) hs hsle hsum J hJ

/-- Fix a finite parameter set `T`, finitely many (scale, lower center) pairs `S`,
    finitely many modes, and a bounded output box. For a Schwartz input the spatial
    packet sums of `constructed_frequency_local_packet_frame` converge uniformly on the box, uniformly over the parameter in
    `T` (hence for any selector with values in `T`). -/
theorem finite_selector_spatial_packet_tails (Φ : ℝ → ℂ)
    (hΦ : smoothCompact Φ (Ioo (-8) 8))
    (b₀ : ℝ → ℂ) (hb : smoothCompact b₀ (Ioo (-1/2 : ℝ) (1/2))) (hreal : ∀ u, (b₀ u).im = 0)
    (hb1 : ∀ u ∈ Icc (-5/12 : ℝ) (5/12), b₀ u = 1)
    (r : ℕ) (amode : Fin r → ℝ → ℂ) (hsupp : ∀ i, smoothCompact (amode i) (Ioo (-5/12 : ℝ) (5/12)))
    (T : Finset ℝ) (S : Finset (ℤ × ℝ)) (R₀ : ℝ) (f : SchwartzMap Plane ℂ) :
    ∀ ε > 0, ∃ R : ℕ, ∀ J : Finset ℤ, Finset.Icc (-(R : ℤ)) R ⊆ J →
      ∀ x : Plane, |x 0| ≤ R₀ → |x 1| ≤ R₀ → ∀ τ ∈ T, ∀ i : Fin r, ∀ mξ ∈ S,
        ‖(∑ j ∈ J, coeff (lowPassInput Φ (pow2 mξ.1) τ f (x 0))
              (halfFrameAnalysis (pow2 mξ.1) mξ.2 b₀ j) *
            halfFrameSynthesis (pow2 mξ.1) mξ.2 b₀ (amode i) j (x 1)) -
          multiplier1 (fun ζ ↦ amode i (pow2 mξ.1 * (ζ - mξ.2)))
            (lowPassInput Φ (pow2 mξ.1) τ f (x 0)) (x 1)‖ < ε := by
  intro ε hε
  have hone := fun (τ : ℝ) (i : Fin r) (mξ : ℤ × ℝ) ↦
    k07_single Φ hΦ b₀ hb hreal hb1 (amode i) (hsupp i) τ mξ f ε hε
  choose Rf hRf using hone
  refine ⟨(T ×ˢ (Finset.univ ×ˢ S)).sup (fun p ↦ Rf p.1 p.2.1 p.2.2), fun J hJ x _ _ τ hτ i mξ hmξ ↦ ?_⟩
  refine hRf τ i mξ J (subset_trans ?_ hJ) (x 0) (x 1)
  have hle : Rf τ i mξ ≤ (T ×ˢ (Finset.univ ×ˢ S)).sup (fun p ↦ Rf p.1 p.2.1 p.2.2) :=
    Finset.le_sup (f := fun p ↦ Rf p.1 p.2.1 p.2.2) (b := (τ, i, mξ))
      (Finset.mem_product.mpr ⟨hτ, Finset.mem_product.mpr ⟨Finset.mem_univ i, hmξ⟩⟩)
  intro j hj
  rw [Finset.mem_Icc] at hj ⊢
  constructor <;> omega

/-! ### Oriented monotone curves -/

/-- The curve hypotheses: orientation `σ = ±1`, `γ ∈ C¹[1/2, 5]`, `1/5 ≤ σγ' ≤ 10`. -/
def OrientedCurve (σ : ℝ) (γ : ℝ → ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ ContDiffOn ℝ 1 γ (Icc (1/2 : ℝ) 5) ∧
  ∀ x ∈ Icc (1/2 : ℝ) 5, 1/5 ≤ σ * derivWithin γ (Icc (1/2 : ℝ) 5) x ∧
    σ * derivWithin γ (Icc (1/2 : ℝ) 5) x ≤ 10

/-- The measurable extension of `γ` by the nearest-point map onto `[1/2, 5]`. -/
def clampCurve (γ : ℝ → ℝ) (v : ℝ) : ℝ := γ (max (1/2) (min v 5))

/-- The generalized wide Whitney strip of an upper cell `ω`:
    `ζ₂ ∈ ω - σc|ω|` and `s₀|ω| ≤ ζ₁ - γ(ζ₂) ≤ s₁|ω|`. -/
def whitneyGen (σ c : ℝ) (γ : ℝ → ℝ) (ω : Cell) (s₀ s₁ : ℝ) : Set Plane :=
  {ζ | ζ 1 + σ * c * ω.length ∈ ω.set ∧ s₀ * ω.length ≤ ζ 0 - γ (ζ 1) ∧
    ζ 0 - γ (ζ 1) ≤ s₁ * ω.length}

/-- Basic numerology of a valid oriented tile. -/
lemma k08_tile (σ c : ℝ) (p : Tile) (hσ : σ = 1 ∨ σ = -1) (hp : ValidTileS σ c p)
    (hc : 512 ≤ c) (hc' : c < 2048) :
    0 < p.omega.length ∧ p.omega.length ≤ 1/8192 ∧ p.I.length * p.omega.length = 1 ∧
    0 < p.I.length ∧ 1 ≤ p.omega.left ∧ p.omega.left ≤ 4 ∧
    |σ * c * p.omega.length| ≤ 1/4 ∧ σ * c / p.I.length = σ * c * p.omega.length := by
  obtain ⟨hk13, hk, -, hsub, -⟩ := hp
  have hLpos : 0 < p.omega.length := pow2_pos _
  have hspos : 0 < p.I.length := pow2_pos _
  have hsL : p.I.length * p.omega.length = 1 := by
    rw [Cell.length, Cell.length, hk]; unfold pow2
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))]
  have hLsmall : p.omega.length ≤ 1/8192 := by
    rw [Cell.length, hk]
    unfold pow2
    calc (2:ℝ) ^ (-p.I.k) ≤ 2 ^ (-13:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1/8192 := by norm_num
  have hlmem : p.omega.left ∈ p.omega.set := by
    simp only [Cell.set, mem_Ico]; exact ⟨le_rfl, by linarith⟩
  have habs : |σ * c * p.omega.length| ≤ 1/4 := by
    have h1 : |σ * c * p.omega.length| = c * p.omega.length := by
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_pos (by positivity)]
      · rw [neg_one_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]
    rw [h1]
    calc c * p.omega.length ≤ 2048 * (1/8192) := by gcongr
      _ = 1/4 := by norm_num
  refine ⟨hLpos, hLsmall, hsL, hspos, (hsub hlmem).1, (hsub hlmem).2, habs, ?_⟩
  rw [div_eq_mul_inv]; congr 1; exact (eq_inv_of_mul_eq_one_right hsL).symm

lemma k08_mvt (σ : ℝ) (γ : ℝ → ℝ) (h : OrientedCurve σ γ) (x y : ℝ)
    (hx : x ∈ Icc (1/2 : ℝ) 5) (hy : y ∈ Icc (1/2 : ℝ) 5) (hxy : x ≤ y) :
    (y - x) / 5 ≤ σ * (γ y - γ x) ∧ σ * (γ y - γ x) ≤ 10 * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  obtain ⟨-, hcd, hder⟩ := h
  have hcont : ContinuousOn γ (Icc x y) :=
    hcd.continuousOn.mono (Icc_subset_Icc hx.1 hy.2)
  have hdiff : DifferentiableOn ℝ γ (Ioo x y) := by
    intro z hz
    have hzn : Icc (1/2 : ℝ) 5 ∈ 𝓝 z :=
      Icc_mem_nhds (by linarith [hx.1, hz.1]) (by linarith [hy.2, hz.2])
    exact ((hcd.differentiableOn (by norm_num)).differentiableAt hzn).differentiableWithinAt
  obtain ⟨z, hz, hzd⟩ := exists_deriv_eq_slope γ hlt hcont hdiff
  have hzI : z ∈ Icc (1/2 : ℝ) 5 := ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩
  have hdw : derivWithin γ (Icc (1/2 : ℝ) 5) z = deriv γ z :=
    derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hx.1, hz.1]) (by linarith [hy.2, hz.2]))
  obtain ⟨h1, h2⟩ := hder z hzI
  rw [hdw, hzd] at h1 h2
  have hpos : 0 < y - x := by linarith
  rw [← mul_div_assoc] at h1 h2
  rw [le_div_iff₀ hpos] at h1
  rw [div_le_iff₀ hpos] at h2
  constructor <;> linarith

lemma k08_lip (σ : ℝ) (γ : ℝ → ℝ) (h : OrientedCurve σ γ) (x y : ℝ)
    (hx : x ∈ Icc (1/2 : ℝ) 5) (hy : y ∈ Icc (1/2 : ℝ) 5) :
    |γ y - γ x| ≤ 10 * |y - x| := by
  have hσabs : ∀ t : ℝ, |σ * t| = |t| := by
    intro t; rcases h.1 with rfl | rfl <;> simp
  rcases le_total x y with hxy | hxy
  · obtain ⟨h1, h2⟩ := k08_mvt σ γ h x y hx hy hxy
    rw [← hσabs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h2
  · obtain ⟨h1, h2⟩ := k08_mvt σ γ h y x hy hx hxy
    rw [abs_sub_comm, abs_sub_comm y x, ← hσabs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; exact h2

lemma k08_sep (σ c : ℝ) (γ : ℝ → ℝ) (p : Tile) (Nq ξ₂ : ℝ)
    (hγ : OrientedCurve σ γ) (hp : ValidTileS σ c p) (hc : 512 ≤ c) (hc' : c < 2048)
    (hN : Nq ∈ p.omega.dilate 3) (hξ₂ : ξ₂ ∈ p.lowerS σ c) :
    (c - 2) / (5 * p.I.length) ≤ γ Nq - γ ξ₂ ∧ γ Nq - γ ξ₂ ≤ 10 * (c + 2) / p.I.length ∧
      |γ Nq - γ p.omega.center| ≤ 15 / p.I.length := by
  obtain ⟨hLpos, hLsmall, hsL, hspos, hl1, hl4, habs, hdiv⟩ := k08_tile σ c p hγ.1 hp hc hc'
  set L := p.omega.length with hL
  set s := p.I.length with hs
  set l := p.omega.left with hl
  have hinv : s⁻¹ = L := (eq_inv_of_mul_eq_one_right hsL).symm
  simp only [Cell.dilate, Cell.center, mem_Ico] at hN
  rw [← hL, ← hl] at hN
  simp only [Tile.lowerS, Set.mem_ofPred_eq, Cell.set, mem_Ico] at hξ₂
  rw [← hs, hdiv, ← hL, ← hl] at hξ₂
  obtain ⟨habs1, habs2⟩ := abs_le.mp habs
  have hNI : Nq ∈ Icc (1/2 : ℝ) 5 := ⟨by linarith, by linarith⟩
  have hξI : ξ₂ ∈ Icc (1/2 : ℝ) 5 := ⟨by linarith, by linarith⟩
  have hcI : p.omega.center ∈ Icc (1/2 : ℝ) 5 := by
    simp only [Cell.center]; rw [← hL, ← hl]; constructor <;> linarith
  have e1 : (c - 2) / (5 * s) = (c - 2) * L / 5 := by rw [← hinv]; field_simp
  have e2 : 10 * (c + 2) / s = 10 * (c + 2) * L := by rw [← hinv]; field_simp
  have e3 : 15 / s = 15 * L := by rw [← hinv]; field_simp
  rw [e1, e2, e3]
  have htop : |γ Nq - γ p.omega.center| ≤ 15 * L := by
    refine (k08_lip σ γ hγ _ _ hcI hNI).trans ?_
    have : |Nq - p.omega.center| ≤ 3 * L / 2 := by
      simp only [Cell.center]; rw [← hL, ← hl]; rw [abs_le]; constructor <;> linarith
    linarith
  have hcL : 512 * L ≤ c * L := mul_le_mul_of_nonneg_right hc hLpos.le
  refine ⟨?_, ?_, htop⟩
  all_goals rcases hγ.1 with hσ | hσ
  all_goals rw [hσ] at hξ₂
  · obtain ⟨m1, -⟩ := k08_mvt σ γ hγ ξ₂ Nq hξI hNI (by linarith)
    rw [hσ, one_mul] at m1; linarith
  · obtain ⟨m1, -⟩ := k08_mvt σ γ hγ Nq ξ₂ hNI hξI (by linarith)
    rw [hσ] at m1; linarith
  · obtain ⟨-, m2⟩ := k08_mvt σ γ hγ ξ₂ Nq hξI hNI (by linarith)
    rw [hσ, one_mul] at m2; linarith
  · obtain ⟨-, m2⟩ := k08_mvt σ γ hγ Nq ξ₂ hNI hξI (by linarith)
    rw [hσ] at m2; linarith

lemma k08_clamp_eq (γ : ℝ → ℝ) (b : ℝ) (hb : b ∈ Icc (1/2 : ℝ) 5) : clampCurve γ b = γ b := by
  unfold clampCurve; rw [min_eq_left hb.2, max_eq_right hb.1]

lemma k08_clamp_cont (σ : ℝ) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ) : Continuous (clampCurve γ) := by
  unfold clampCurve
  have hc : ContinuousOn γ (Icc (1/2 : ℝ) 5) := hγ.2.1.continuousOn
  refine hc.comp_continuous (by fun_prop) (fun v ↦ ⟨le_max_left _ _, ?_⟩)
  exact max_le (by norm_num) (min_le_right _ _)

lemma k08_lower_range (σ c : ℝ) (p : Tile) (hσ : σ = 1 ∨ σ = -1) (hp : ValidTileS σ c p)
    (hc : 512 ≤ c) (hc' : c < 2048) (b : ℝ) (hb : b + σ * c * p.omega.length ∈ p.omega.set) :
    b ∈ Icc (1/2 : ℝ) 5 := by
  obtain ⟨hLpos, hLsmall, -, -, hl1, hl4, habs, -⟩ := k08_tile σ c p hσ hp hc hc'
  obtain ⟨habs1, habs2⟩ := abs_le.mp habs
  simp only [Cell.set, mem_Ico] at hb
  constructor <;> linarith [hb.1, hb.2]

lemma k08_S_meas (σ : ℝ) (γ : ℝ → ℝ) (hγ : OrientedCurve σ γ) :
    MeasurableSet {ζ : Plane | clampCurve γ (ζ 1) < ζ 0} :=
  measurableSet_lt ((k08_clamp_cont σ γ hγ).comp (w08_coord 1)).measurable (w08_coord 0).measurable

lemma k08_W_meas (σ c : ℝ) (γ : ℝ → ℝ) (p : Tile) (hγ : OrientedCurve σ γ)
    (hp : ValidTileS σ c p) (hc : 512 ≤ c) (hc' : c < 2048) (s₀ s₁ : ℝ) :
    MeasurableSet (whitneyGen σ c γ p.omega s₀ s₁) := by
  have heq : whitneyGen σ c γ p.omega s₀ s₁ =
      ((fun ζ : Plane ↦ ζ 1 + σ * c * p.omega.length) ⁻¹' p.omega.set) ∩
      ({ζ : Plane | s₀ * p.omega.length ≤ ζ 0 - clampCurve γ (ζ 1)} ∩
        {ζ : Plane | ζ 0 - clampCurve γ (ζ 1) ≤ s₁ * p.omega.length}) := by
    ext ζ
    simp only [whitneyGen, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [k08_clamp_eq γ _ (k08_lower_range σ c p hγ.1 hp hc hc' _ h1)]
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rw [k08_clamp_eq γ _ (k08_lower_range σ c p hγ.1 hp hc hc' _ h1)] at h2 h3
      exact ⟨h1, h2, h3⟩
  rw [heq]
  have h1 : Measurable (fun ζ : Plane ↦ ζ 1 + σ * c * p.omega.length) :=
    ((w08_coord 1).add continuous_const).measurable
  have h2 : Measurable (fun ζ : Plane ↦ ζ 0 - clampCurve γ (ζ 1)) :=
    ((w08_coord 0).sub ((k08_clamp_cont σ γ hγ).comp (w08_coord 1))).measurable
  exact (measurableSet_Ico.preimage h1).inter
    ((measurableSet_le measurable_const h2).inter (measurableSet_le h2 measurable_const))

/-! ### Bounded-shift smooth decoupling -/

/-- Periodization with period `L`. -/
def k09Per (L : ℝ) (g : ℝ → ℂ) (u : ℝ) : ℂ := ∑' k : ℤ, g (u + L * k)

/-- The finite window of shifts that can contribute near `u0`. -/
def k09Win (L u0 : ℝ) : Finset ℤ := Finset.Icc (-(⌈|u0| / L⌉ + 1)) (⌈|u0| / L⌉ + 1)

lemma k09_far {L : ℝ} (hL : 0 < L) {u0 u : ℝ} (hu : |u - u0| < L / 2) {k : ℤ}
    (hk : k ∉ k09Win L u0) : L / 2 ≤ |u + L * k| := by
  unfold k09Win at hk
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hc : |u0| / L ≤ (⌈|u0| / L⌉ : ℝ) := Int.le_ceil _
  have hLc : L * (|u0| / L) = |u0| := by field_simp
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  have ha1 := le_abs_self u0
  have ha2 := neg_abs_le u0
  rcases hk with hk | hk
  · have hk' : (k : ℝ) ≤ -(⌈|u0| / L⌉ : ℝ) - 2 := by
      have : k ≤ -(⌈|u0| / L⌉ + 1) - 1 := by omega
      have h3 : ((k:ℤ):ℝ) ≤ ((-(⌈|u0| / L⌉ + 1) - 1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h3; linarith
    have : L * k ≤ -|u0| - 2 * L := by nlinarith
    rw [abs_of_neg (by linarith)]; linarith
  · have hk' : (⌈|u0| / L⌉ : ℝ) + 2 ≤ (k : ℝ) := by
      have : ⌈|u0| / L⌉ + 1 + 1 ≤ k := by omega
      have h3 : ((⌈|u0| / L⌉ + 1 + 1 : ℤ) : ℝ) ≤ ((k:ℤ):ℝ) := by exact_mod_cast this
      push_cast at h3; linarith
    have : |u0| + 2 * L ≤ L * k := by nlinarith
    rw [abs_of_pos (by linarith)]; linarith

lemma k09_vanish {L : ℝ} {f : ℝ → ℂ} (h : tsupport f ⊆ Ioo (-(L / 2)) (L / 2)) :
    ∀ t, L / 2 ≤ |t| → f t = 0 := by
  intro t ht
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
  have := h hm
  rw [mem_Ioo] at this
  have : |t| < L / 2 := abs_lt.2 this
  linarith

lemma k09_per_eventually {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    (u0 : ℝ) : k09Per L g =ᶠ[𝓝 u0] fun u ↦ ∑ k ∈ k09Win L u0, g (u + L * k) := by
  filter_upwards [Metric.ball_mem_nhds u0 (half_pos hL)] with u hu
  rw [Metric.mem_ball, Real.dist_eq] at hu
  exact tsum_eq_sum fun k hk ↦ hg _ (k09_far hL hu hk)

lemma k09_per_eq_at {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    (u0 : ℝ) : k09Per L g u0 = ∑ k ∈ k09Win L u0, g (u0 + L * k) :=
  (k09_per_eventually hL hg u0).self_of_nhds

lemma k09_per_periodic (L : ℝ) (g : ℝ → ℂ) : Function.Periodic (k09Per L g) L := by
  intro u
  unfold k09Per
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun k : ℤ ↦ g (u + L * k))]
  congr 1; funext k
  simp only [Equiv.coe_addRight]
  push_cast
  ring_nf

lemma k09_per_eq_self {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    {u : ℝ} (hu : |u| ≤ L / 2) : k09Per L g u = g u := by
  unfold k09Per
  rw [tsum_eq_single 0 fun k hk ↦ hg _ ?_]
  · simp
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : L * |(k:ℝ)| ≤ |u + L * k| + |u| := by
    have := abs_sub_abs_le_abs_sub (L * k) (-u)
    rw [abs_mul, abs_of_pos hL, abs_neg] at this
    have e : L * (k:ℝ) - -u = u + L * k := by ring
    rw [e] at this; linarith
  nlinarith

lemma k09_per_contDiff {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    {r : ℕ} (hgs : ContDiff ℝ r g) : ContDiff ℝ r (k09Per L g) := by
  rw [contDiff_iff_contDiffAt]
  intro u0
  refine ContDiffAt.congr_of_eventuallyEq ?_ (k09_per_eventually hL hg u0)
  exact (ContDiff.sum fun k _ ↦ hgs.comp (contDiff_id.add contDiff_const)).contDiffAt

lemma k09_tsupport_iter (g : ℝ → ℂ) (j : ℕ) : tsupport (iteratedDeriv j g) ⊆ tsupport g := by
  induction j with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

lemma k09_hcs_iter {g : ℝ → ℂ} (hg : HasCompactSupport g) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j g) := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma k09_iter_smooth {g : ℝ → ℂ} (hg : ∀ r : ℕ, ContDiff ℝ r g) (i r : ℕ) :
    ContDiff ℝ r (iteratedDeriv i g) := by
  rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv' r i (hg (r + i))

lemma k09_per_iteratedDeriv {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (hgt : tsupport g ⊆ Ioo (-(L / 2)) (L / 2)) (j : ℕ) :
    iteratedDeriv j (k09Per L g) = k09Per L (iteratedDeriv j g) := by
  funext u0
  rw [(k09_per_eventually hL (k09_vanish hgt) u0).iteratedDeriv_eq j,
    iteratedDeriv_fun_sum (f := fun (k : ℤ) (u : ℝ) ↦ g (u + L * k)) (fun k _ ↦ ((hg j).comp (contDiff_id.add contDiff_const)).contDiffAt),
    k09_per_eq_at hL (k09_vanish ((k09_tsupport_iter g j).trans hgt)) u0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_comp_add_const]

lemma k09_per_bound {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0)
    {M : ℝ} (hM : ∀ t, ‖g t‖ ≤ M) (u : ℝ) : ‖k09Per L g u‖ ≤ M := by
  set m := ⌊(u + L / 2) / L⌋
  have h1 : (m : ℝ) ≤ (u + L / 2) / L := Int.floor_le _
  have h2 : (u + L / 2) / L < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  rw [← (k09_per_periodic L g).sub_int_mul_eq m, k09_per_eq_self hL hg]
  · exact hM _
  · rw [abs_le]; constructor <;> nlinarith

lemma k09_char_add_int (x : ℝ) (m : ℤ) : character (x + m) = character x := by
  unfold character
  have : (((2 * Real.pi * (x + m) : ℝ)) : ℂ) * Complex.I =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma k09_coeff {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg : ∀ t, L / 2 ≤ |t| → g t = 0) (n : ℤ) :
    periodicCoeff L (k09Per L g) n =
      (L⁻¹ : ℂ) * ∫ u in Icc (-(L / 2)) (L / 2), g u * character (-((n:ℝ) * u / L)) := by
  unfold periodicCoeff
  congr 1
  have hp : Function.Periodic (fun x ↦ k09Per L g x * character (-((n:ℝ) * x / L))) L := by
    intro x
    beta_reduce
    rw [k09_per_periodic L g x]
    congr 1
    have : -((n:ℝ) * (x + L) / L) = -((n:ℝ) * x / L) + ((-n : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, k09_char_add_int]
  have := hp.intervalIntegral_add_eq 0 (-(L / 2))
  rw [zero_add, show -(L / 2) + L = L / 2 by ring] at this
  rw [this, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  rw [k09_per_eq_self hL hg (abs_le.2 hu)]

lemma k09_conv_iter {f : ℝ → ℂ} (hf : LocallyIntegrable f) {g : ℝ → ℂ}
    (hg : ∀ r : ℕ, ContDiff ℝ r g) (hgc : HasCompactSupport g) (i : ℕ) :
    iteratedDeriv i (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume) =
      MeasureTheory.convolution f (iteratedDeriv i g) (ContinuousLinearMap.mul ℝ ℂ) volume := by
  induction i with
  | zero => simp [iteratedDeriv_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hf
      (k09_hcs_iter hgc i) (k09_iter_smooth hg i 1) x).deriv

lemma k09_bdd {φ : ℝ → ℂ} (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hc : HasCompactSupport φ) (l : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖iteratedDeriv l φ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support
    ((hφ l).continuous_iteratedDeriv l le_rfl) (k09_hcs_iter hc l)
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

lemma k09_leib {f g : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (Mf Mg : ℕ → ℝ) (hMf : ∀ l u, ‖iteratedDeriv l f u‖ ≤ Mf l)
    (hMg : ∀ l u, ‖iteratedDeriv l g u‖ ≤ Mg l) (u : ℝ) :
    ‖iteratedDeriv n (fun x ↦ f x * g x) u‖ ≤
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * Mf l * Mg (n - l) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have h0 : 0 ≤ Mf l := (norm_nonneg _).trans (hMf l u)
  gcongr
  · exact hMf l u
  · exact hMg _ u

lemma k09_core {Lp : ℝ} (hLp : 0 < Lp) {ψ : ℝ → ℂ} (hψs : ∀ r : ℕ, ContDiff ℝ r ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ Ioo (-(Lp / 2)) (Lp / 2)) {φ : ℝ → ℂ}
    (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hφc : HasCompactSupport φ) (Lk : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (n : ℤ) (v : ℝ),
      ‖∫ δ, ψ δ * character (-((n:ℝ) * δ / Lp)) * (φ v - φ (v - δ))‖ ≤
        K * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) := by
  obtain ⟨C, hC0, hC⟩ := (smooth_periodic_fourier_inversion Lp hLp).2.1 Lk
  choose Mψ hMψ0 hMψ using k09_bdd hψs hψc
  choose Mφ hMφ0 hMφ using k09_bdd hφ hφc
  set Bj : ℕ → ℝ := fun j ↦ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * Mψ l * (2 * Mφ (j - l))
    with hBj
  have hBj0 : ∀ j, 0 ≤ Bj j := fun j ↦ Finset.sum_nonneg fun l _ ↦ by
    have := hMψ0 l; have := hMφ0 (j - l); positivity
  set B := ∑ j ∈ Finset.range (Lk + 1), Bj j with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hBj0 j
  refine ⟨Lp * C * B, by positivity, fun n v ↦ ?_⟩
  set h : ℝ → ℂ := fun δ ↦ ψ δ * (φ v - φ (v - δ)) with hh
  have hgs : ∀ r : ℕ, ContDiff ℝ r (fun δ ↦ φ v - φ (v - δ)) := fun r ↦
    contDiff_const.sub ((hφ r).comp (contDiff_const.sub contDiff_id))
  have hhs : ∀ r : ℕ, ContDiff ℝ r h := fun r ↦ (hψs r).mul (hgs r)
  have hht : tsupport h ⊆ Ioo (-(Lp / 2)) (Lp / 2) := tsupport_mul_subset_left.trans hψt
  have hgd : ∀ l u, ‖iteratedDeriv l (fun δ ↦ φ v - φ (v - δ)) u‖ ≤ 2 * Mφ l := by
    intro l u
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [iteratedDeriv_zero]
      refine (norm_sub_le _ _).trans ?_
      have := hMφ 0 v; have := hMφ 0 (v - u)
      rw [iteratedDeriv_zero] at *
      linarith
    · rw [iteratedDeriv_const_sub hl, iteratedDeriv_neg, norm_neg, iteratedDeriv_comp_const_sub,
        norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := hMφ l (v - u); have := hMφ0 l
      linarith
  have hderiv : ∀ j u, ‖iteratedDeriv j h u‖ ≤ Bj j := fun j u ↦
    k09_leib (g := fun δ ↦ φ v - φ (v - δ)) (hψs j) (hgs j) Mψ (fun l ↦ 2 * Mφ l) hMψ hgd u
  have hck : ckNorm Lk (k09Per Lp h) ≤ ENNReal.ofReal B := by
    unfold ckNorm
    refine iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun u ↦ ?_
    rw [k09_per_iteratedDeriv hLp hhs hht, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((k09_per_bound hLp
      (k09_vanish ((k09_tsupport_iter h j).trans hht)) (hderiv j) u).trans ?_)
    exact Finset.single_le_sum (fun j _ ↦ hBj0 j) (Finset.mem_range.2 (by omega))
  have hcoef := hC (k09Per Lp h) (fun r ↦ k09_per_contDiff hLp (k09_vanish hht) (hhs r))
    (k09_per_periodic Lp h) n
  have heq : ∫ δ, ψ δ * character (-((n:ℝ) * δ / Lp)) * (φ v - φ (v - δ)) =
      Lp * periodicCoeff Lp (k09Per Lp h) n := by
    rw [k09_coeff hLp (k09_vanish hht)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ ?_)]
    · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hLp.ne'), one_mul]
      congr 1; funext t
      rw [hh]; ring
    · have h1 : ¬ |u| ≤ Lp / 2 := fun h1 ↦ hu (abs_le.1 h1)
      rw [k09_vanish hht u (le_of_lt (not_le.1 h1)), zero_mul]
  have hw : 0 ≤ (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) := by positivity
  have h2 : ‖periodicCoeff Lp (k09Per Lp h) n‖ₑ ≤
      ENNReal.ofReal (C * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) * B) := by
    rw [ENNReal.ofReal_mul (by positivity)]; exact hcoef.trans (by gcongr)
  rw [← ofReal_norm] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLp]
  calc Lp * ‖periodicCoeff Lp (k09Per Lp h) n‖
      ≤ Lp * (C * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) * B) := by gcongr
    _ = Lp * C * B * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) := by ring

/-- A smooth even cutoff, `1` on `[-a,a]`, `0` outside `(-b,b)`. -/
def k09Cut (a b x : ℝ) : ℂ := (Real.smoothTransition ((b ^ 2 - x ^ 2) / (b ^ 2 - a ^ 2)) : ℂ)

lemma k09_cut_smooth (a b : ℝ) (r : ℕ) : ContDiff ℝ r (k09Cut a b) :=
  Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := r)).comp (by fun_prop))

lemma k09_cut_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {x : ℝ} (hx : |x| ≤ a) :
    k09Cut a b x = 1 := by
  unfold k09Cut
  have h1 : x ^ 2 ≤ a ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg x) hx 2; rwa [sq_abs] at this
  have h2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ h2]; linarith)]; simp

lemma k09_cut_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {x : ℝ} (hx : b ≤ |x|) :
    k09Cut a b x = 0 := by
  unfold k09Cut
  have h1 : b ^ 2 ≤ x ^ 2 := by have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ b) hx 2; rwa [sq_abs] at this
  have h2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [Real.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ h2]; linarith)]; simp

lemma k09_cut_tsupport {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tsupport (k09Cut a b) ⊆ Icc (-b) b :=
  k01_tsupport_subset fun _ hv ↦ k09_cut_zero ha hab hv.le

lemma k09_cut_hcs {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : HasCompactSupport (k09Cut a b) :=
  k01_hasCompactSupport fun _ hv ↦ k09_cut_zero ha hab hv.le

lemma k09_char_sub_one (x : ℝ) : ‖character x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold character
  rw [mul_comm]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this

lemma k09_geom (K : Finset ℤ) {x M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k ∈ K, pow2 k * x ≤ M) : ∑ k ∈ K, pow2 k * x ≤ 2 * M := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp; linarith
  set k0 := K.max' hK
  have hk0 : ∀ k ∈ K, k ≤ k0 := fun k hk ↦ K.le_max' k hk
  have hpow : ∀ k ∈ K, pow2 k = pow2 k0 * (1/2 : ℝ) ^ (k0 - k).toNat := by
    intro k hk
    have h0 : (((k0 - k).toNat : ℕ) : ℤ) = k0 - k := Int.toNat_of_nonneg (by linarith [hk0 k hk])
    unfold pow2
    rw [one_div, inv_pow, ← zpow_natCast, h0, ← zpow_neg, ← zpow_add₀ two_ne_zero]
    congr 1; ring
  have hinj : Set.InjOn (fun k : ℤ ↦ (k0 - k).toNat) K := by
    intro a ha b hb hab
    simp only at hab
    have := Int.toNat_of_nonneg (sub_nonneg.2 (hk0 a ha))
    have := Int.toNat_of_nonneg (sub_nonneg.2 (hk0 b hb))
    omega
  have hsum : ∑ k ∈ K, (1/2 : ℝ) ^ (k0 - k).toNat ≤ 2 := by
    rw [← Finset.sum_image (f := fun j : ℕ ↦ (1/2:ℝ) ^ j) hinj]
    exact (summable_geometric_two.sum_le_tsum _ (fun i _ ↦ by positivity)).trans_eq tsum_geometric_two
  calc ∑ k ∈ K, pow2 k * x = pow2 k0 * x * ∑ k ∈ K, (1/2 : ℝ) ^ (k0 - k).toNat := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hpow k hk]; ring
    _ ≤ M * 2 := mul_le_mul (h k0 (K.max'_mem hK)) hsum
        (Finset.sum_nonneg fun _ _ ↦ by positivity) hM
    _ = 2 * M := by ring

lemma k09_split {f φ : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hφ : Continuous φ) (v : ℝ) :
    ∫ δ, f δ * (φ v - φ (v - δ)) =
      φ v * (∫ δ, f δ) - MeasureTheory.convolution f φ (ContinuousLinearMap.mul ℝ ℂ) volume v := by
  simp only [MeasureTheory.convolution, ContinuousLinearMap.mul_apply', mul_sub]
  rw [integral_sub, integral_mul_const, mul_comm]
  · exact (hf.mul continuous_const).integrable_of_hasCompactSupport hfc.mul_right
  · exact (hf.mul (hφ.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hfc.mul_right

/-- For a fixed shift bound `D`, the difference of the smooth high-pass symbols
    `m(v) - m(v - δ)`, `v = s(ξ-τ)`, `δ = s(t-τ)`, `|δ| ≤ D`, has a Fourier expansion of
    period `2(D+2)` in `δ` with smooth coefficients supported in `|v| ≤ 9 + D`, rapidly
    decreasing seminorms and zero sum; the phase errors are geometrically summable
    with a constant depending on `D`. -/
theorem bounded_shift_smooth_decoupling (Φ : ℝ → ℂ)
    (hΦ : smoothCompact Φ (Ioo (-8) 8)) (h1 : ∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1)
    (D : ℝ) (hD : 0 < D) :
    ∃ η : ℤ → ℝ → ℂ,
      (∀ n, smoothCompact (η n) (Icc (-(9 + D)) (9 + D))) ∧
      (∀ r L : ℕ, ∃ C > 0, ∀ (n : ℤ) u,
        ‖iteratedDeriv r (η n) u‖ ≤ C * (1 + |(n : ℝ)|) ^ (-(L : ℤ))) ∧
      (∀ u, HasSum (fun n ↦ η n u) 0) ∧
      (∀ s t τ ξ : ℝ, 0 < s → s * |t - τ| ≤ D →
        HasSum (fun n : ℤ ↦ character ((n : ℝ) * s * (t - τ) / (2 * (D + 2))) * η n (s * (ξ - τ)))
          (highHilbertSymbol Φ s τ ξ - highHilbertSymbol Φ s t ξ)) ∧
      ∀ (d : ℝ) (n : ℤ) (K : Finset ℤ), (∀ k ∈ K, pow2 k * |d| ≤ D) →
        (∑ k ∈ K, ‖character ((n : ℝ) * pow2 k * d / (2 * (D + 2))) - 1‖) ≤
          2 * Real.pi * D / (D + 2) * |(n : ℝ)| := by
  obtain ⟨hΦs, hΦc, hΦt⟩ := hΦ
  set Lp : ℝ := 2 * (D + 2) with hLp
  have hLp0 : 0 < Lp := by positivity
  set ψ := k09Cut D (D + 1) with hψ
  set χ := k09Cut (8 + D) (9 + D) with hχ
  set χ₂ := k09Cut (9 + 2 * D) (10 + 2 * D) with hχ₂
  set m : ℝ → ℂ := fun w ↦ (realSign w : ℂ) * (Complex.I * (1 - Φ w)) with hm
  have hms : ∀ r : ℕ, ContDiff ℝ r m := fun r ↦
    k01_sign_mul_contDiff (contDiff_const.mul (contDiff_const.sub (hΦs r)))
      (by norm_num : (0:ℝ) < 4) fun v hv ↦ by
        rw [h1 v ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩]; ring
  have hΦ0 : ∀ w, 8 ≤ |w| → Φ w = 0 := by
    intro w hw
    refine image_eq_zero_of_notMem_tsupport fun hm' ↦ ?_
    have := hΦt hm'; rw [mem_Ioo] at this
    have : |w| < 8 := abs_lt.2 this
    linarith
  set mt : ℝ → ℂ := fun w ↦ χ₂ w * m w with hmt
  have hmts : ∀ r : ℕ, ContDiff ℝ r mt := fun r ↦ (k09_cut_smooth _ _ r).mul (hms r)
  have hmtc : HasCompactSupport mt :=
    (k09_cut_hcs (by linarith) (by linarith) : HasCompactSupport χ₂).mul_right
  have hψs : ∀ r : ℕ, ContDiff ℝ r ψ := k09_cut_smooth _ _
  have hψc : HasCompactSupport ψ := k09_cut_hcs hD.le (by linarith)
  have hψt : tsupport ψ ⊆ Ioo (-(Lp / 2)) (Lp / 2) :=
    (k09_cut_tsupport hD.le (by linarith)).trans
      (Icc_subset_Ioo (by rw [hLp]; linarith) (by rw [hLp]; linarith))
  have hfc : ∀ n : ℤ, Continuous (fun δ ↦ ψ δ * character (-((n:ℝ) * δ / Lp))) := fun n ↦
    (hψs 0).continuous.mul (by unfold character; fun_prop)
  have hfcs : ∀ n : ℤ, HasCompactSupport (fun δ ↦ ψ δ * character (-((n:ℝ) * δ / Lp))) :=
    fun n ↦ hψc.mul_right
  -- the coefficients
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℝ → ℂ, c = fun (n : ℤ) v ↦
    (Lp⁻¹ : ℂ) * ∫ δ, ψ δ * character (-((n:ℝ) * δ / Lp)) * (mt v - mt (v - δ)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℂ, g = fun v δ ↦ ψ δ * (mt v - mt (v - δ)) := ⟨_, rfl⟩
  have hgs : ∀ v (r : ℕ), ContDiff ℝ r (g v) := fun v r ↦ by
    rw [hg]; exact
    (hψs r).mul (contDiff_const.sub ((hmts r).comp (contDiff_const.sub contDiff_id)))
  have hgt : ∀ v, tsupport (g v) ⊆ Ioo (-(Lp / 2)) (Lp / 2) := fun v ↦ by
    rw [hg]; exact
    tsupport_mul_subset_left.trans hψt
  have hc_coeff : ∀ n v, c n v = periodicCoeff Lp (k09Per Lp (g v)) n := by
    intro n v
    rw [k09_coeff hLp0 (k09_vanish (hgt v)), hc]
    dsimp only
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ ?_)]
    · refine congrArg _ (integral_congr_ae (Eventually.of_forall fun δ ↦ ?_))
      rw [hg]; dsimp only; ring
    · have h1 : ¬ |u| ≤ Lp / 2 := fun h1 ↦ hu (abs_le.1 h1)
      rw [k09_vanish (hgt v) u (le_of_lt (not_le.1 h1)), zero_mul]
  have hc_fun : ∀ n, c n = fun v ↦ (Lp⁻¹ : ℂ) * (mt v * (∫ δ, ψ δ * character (-((n:ℝ) * δ / Lp)))
      - MeasureTheory.convolution (fun δ ↦ ψ δ * character (-((n:ℝ) * δ / Lp))) mt
          (ContinuousLinearMap.mul ℝ ℂ) volume v) := by
    intro n; funext v
    rw [hc]; dsimp only
    rw [k09_split (hfc n) (hfcs n) (hmts 0).continuous v]
  have hconv_s : ∀ (n : ℤ) (r : ℕ), ContDiff ℝ r (MeasureTheory.convolution
      (fun δ ↦ ψ δ * character (-((n:ℝ) * δ / Lp))) mt (ContinuousLinearMap.mul ℝ ℂ) volume) :=
    fun n r ↦ HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hmtc
      (hfc n).locallyIntegrable (hmts r)
  have hc_smooth : ∀ n (r : ℕ), ContDiff ℝ r (c n) := by
    intro n r; rw [hc_fun n]
    exact contDiff_const.mul (((hmts r).mul contDiff_const).sub (hconv_s n r))
  have hc_iter : ∀ n (i : ℕ) v, iteratedDeriv i (c n) v = (Lp⁻¹ : ℂ) *
      ∫ δ, ψ δ * character (-((n:ℝ) * δ / Lp)) *
        (iteratedDeriv i mt v - iteratedDeriv i mt (v - δ)) := by
    intro n i v
    rw [hc_fun n, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub
      ((hmts i).mul contDiff_const).contDiffAt (hconv_s n i).contDiffAt,
      iteratedDeriv_mul_const_field, k09_conv_iter (hfc n).locallyIntegrable hmts hmtc i,
      k09_split (hfc n) (hfcs n) ((k09_iter_smooth hmts i 0).continuous) v]
  -- key identity
  have hsame : ∀ v δ, |δ| ≤ D → 8 + D < |v| → m v = m (v - δ) := by
    intro v δ hδ hv
    obtain ⟨hd1, hd2⟩ := abs_le.1 hδ
    rcases le_or_gt 0 v with h0 | h0
    · rw [abs_of_nonneg h0] at hv
      rw [hm]; dsimp only
      rw [k01_realSign_pos (by linarith), k01_realSign_pos (by linarith),
        hΦ0 v (by rw [abs_of_nonneg h0]; linarith),
        hΦ0 (v - δ) (by rw [abs_of_nonneg (by linarith)]; linarith)]
    · rw [abs_of_neg h0] at hv
      rw [hm]; dsimp only
      rw [k01_realSign_neg (by linarith), k01_realSign_neg (by linarith),
        hΦ0 v (by rw [abs_of_neg h0]; linarith),
        hΦ0 (v - δ) (by rw [abs_of_neg (by linarith)]; linarith)]
  have hkey : ∀ v δ, |δ| ≤ D → χ v * (mt v - mt (v - δ)) = m v - m (v - δ) := by
    intro v δ hδ
    by_cases hv : |v| ≤ 9 + D
    · have hvd : |v - δ| ≤ 9 + 2 * D := by
        have := abs_sub v δ; linarith
      have e1 : mt v = m v := by
        rw [hmt]; dsimp only
        rw [hχ₂, k09_cut_one (by linarith) (by linarith) (by linarith), one_mul]
      have e2 : mt (v - δ) = m (v - δ) := by
        rw [hmt]; dsimp only
        rw [hχ₂, k09_cut_one (by linarith) (by linarith) hvd, one_mul]
      rw [e1, e2]
      by_cases hv' : |v| ≤ 8 + D
      · rw [hχ, k09_cut_one (by linarith) (by linarith) hv', one_mul]
      · rw [hsame v δ hδ (not_le.1 hv'), sub_self, mul_zero]
    · rw [hχ, k09_cut_zero (by linarith) (by linarith) (not_le.1 hv).le, zero_mul,
        hsame v δ hδ (by linarith [not_le.1 hv]), sub_self]
  have hfour : ∀ v, ∀ x, HasSum (fun n : ℤ ↦ periodicCoeff Lp (k09Per Lp (g v)) n *
      character ((n:ℝ) * x / Lp)) (k09Per Lp (g v) x) := fun v ↦
    ((smooth_periodic_fourier_inversion Lp hLp0).1 (k09Per Lp (g v))
      (fun r ↦ k09_per_contDiff hLp0 (k09_vanish (hgt v)) (hgs v r))
      (k09_per_periodic Lp (g v))).2.1
  have hχs : ∀ r : ℕ, ContDiff ℝ r χ := k09_cut_smooth _ _
  have hχc : HasCompactSupport χ := k09_cut_hcs (by linarith) (by linarith)
  have hχt : tsupport χ ⊆ Icc (-(9 + D)) (9 + D) := k09_cut_tsupport (by linarith) (by linarith)
  refine ⟨fun n v ↦ χ v * c n v, fun n ↦ ?_, fun r Lk ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · refine ⟨fun r ↦ (hχs r).mul (hc_smooth n r), ?_, tsupport_mul_subset_left.trans hχt⟩
    exact IsCompact.of_isClosed_subset (isCompact_Icc (a := -(9 + D)) (b := 9 + D))
      (isClosed_tsupport _) (tsupport_mul_subset_left.trans hχt)
  · have hcore : ∀ i : ℕ, ∃ K, 0 ≤ K ∧ ∀ (n : ℤ) (v : ℝ),
        ‖∫ δ, ψ δ * character (-((n:ℝ) * δ / Lp)) *
          (iteratedDeriv i mt v - iteratedDeriv i mt (v - δ))‖ ≤
          K * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) := fun i ↦
      k09_core hLp0 hψs hψc hψt (k09_iter_smooth hmts i) (k09_hcs_iter hmtc i) Lk
    choose K hK0 hK using hcore
    choose Mχ hMχ0 hMχ using k09_bdd hχs hχc
    have hLinv : ‖((Lp⁻¹ : ℝ) : ℂ)‖ = Lp⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hLp0)]
    have hcd : ∀ n (i : ℕ) x, ‖iteratedDeriv i (c n) x‖ ≤
        Lp⁻¹ * K i * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) := by
      intro n i x
      rw [hc_iter, norm_mul, show (Lp⁻¹ : ℂ) = ((Lp⁻¹ : ℝ) : ℂ) by push_cast; rfl, hLinv,
        mul_assoc]
      gcongr
      exact hK i n x
    set S := ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mχ l * (Lp⁻¹ * K (r - l)) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ by
      have := hMχ0 l; have := hK0 (r - l); positivity
    refine ⟨S + 1, by positivity, fun n v ↦ ?_⟩
    have hw : 0 ≤ (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) := by positivity
    refine (k09_leib (hχs r) (hc_smooth n r) Mχ
      (fun l ↦ Lp⁻¹ * K l * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ))) hMχ (fun l x ↦ hcd n l x) v).trans ?_
    have : ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mχ l *
        (Lp⁻¹ * K (r - l) * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ))) = S * (1 + |(n:ℝ)|) ^ (-(Lk:ℤ)) := by
      rw [hS, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [this]; nlinarith
  · have h := (hfour u 0).mul_left (χ u)
    rw [k09_per_eq_self hLp0 (k09_vanish (hgt u)) (by rw [abs_zero]; positivity)] at h
    rw [hg] at h; dsimp only at h
    rw [sub_zero, sub_self, mul_zero, mul_zero] at h
    convert h using 1
    funext n
    dsimp only
    rw [hc_coeff, hg, mul_zero, zero_div, character]
    simp
  · intro s t τ ξ hs hst
    have hδ : |s * (t - τ)| ≤ D := by rw [abs_mul, abs_of_pos hs]; exact hst
    have h := (hfour (s * (ξ - τ)) (s * (t - τ))).mul_left (χ (s * (ξ - τ)))
    rw [k09_per_eq_self hLp0 (k09_vanish (hgt _)) (by rw [hLp]; linarith)] at h
    rw [hg] at h; dsimp only at h
    rw [hψ, k09_cut_one hD.le (by linarith) hδ, one_mul, ← hψ, hkey _ _ hδ] at h
    have e1 : highHilbertSymbol Φ s τ ξ = m (s * (ξ - τ)) := by
      unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
      rw [hm]; dsimp only
      rw [k01_realSign_mul hs]; ring
    have e2 : highHilbertSymbol Φ s t ξ = m (s * (ξ - τ) - s * (t - τ)) := by
      unfold highHilbertSymbol lowHilbertSymbol hilbertSymbol
      rw [hm]; dsimp only
      rw [show s * (ξ - τ) - s * (t - τ) = s * (ξ - t) by ring, k01_realSign_mul hs]; ring
    rw [e1, e2]
    convert h using 1
    funext n
    dsimp only
    rw [hc_coeff, hg, show (n:ℝ) * s * (t - τ) / (2 * (D + 2)) = (n:ℝ) * (s * (t - τ)) / Lp by
      rw [hLp]; ring]
    ring
  · intro d n K hK
    have hb : ∀ k ∈ K, ‖character ((n : ℝ) * pow2 k * d / (2 * (D + 2))) - 1‖ ≤
        (2 * Real.pi * |(n:ℝ)| / (2 * (D + 2))) * (pow2 k * |d|) := by
      intro k _
      refine (k09_char_sub_one _).trans (le_of_eq ?_)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow2_pos k),
        abs_of_pos (by positivity : (0:ℝ) < 2 * (D + 2))]
      ring
    calc (∑ k ∈ K, ‖character ((n : ℝ) * pow2 k * d / (2 * (D + 2))) - 1‖)
        ≤ ∑ k ∈ K, (2 * Real.pi * |(n:ℝ)| / (2 * (D + 2))) * (pow2 k * |d|) :=
          Finset.sum_le_sum hb
      _ = (2 * Real.pi * |(n:ℝ)| / (2 * (D + 2))) * ∑ k ∈ K, pow2 k * |d| := by
          rw [Finset.mul_sum]
      _ ≤ (2 * Real.pi * |(n:ℝ)| / (2 * (D + 2))) * (2 * D) := by
          gcongr
          exact k09_geom K hD.le hK
      _ = 2 * Real.pi * D / (D + 2) * |(n : ℝ)| := by
          field_simp

end RectangleFourierSum.Internal.Discretization
