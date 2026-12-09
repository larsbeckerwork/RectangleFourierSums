module

public import RectangleFourierSum.Definitions
public import Mathlib.Data.Int.Log

@[expose] public section

/-! # Shifted dyadic grids

Lemmas about the shifted dyadic grids of `Definitions.lean`: endpoints, children,
ancestors, uniqueness of the cell at a given scale, and three-grid containment. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ### Shifted-grid arithmetic helpers -/

/-- The integer sign `(-1)^k`. -/
def gridSign (k : ℤ) : ℤ := if Even k then 1 else -1

lemma neg_one_zpow_eq_gridSign (k : ℤ) : (-1 : ℝ) ^ k = (gridSign k : ℝ) := by
  unfold gridSign
  rcases Int.even_or_odd k with h | h
  · simp [h, h.neg_one_zpow]
  · simp [Int.not_even_iff_odd.mpr h, h.neg_one_zpow]

lemma gridSign_sub_one (k : ℤ) : gridSign (k - 1) = - gridSign k := by
  unfold gridSign
  rcases Int.even_or_odd k with h | h
  · have : ¬ Even (k - 1) := by rw [Int.even_sub_one]; exact not_not.mpr h
    simp [h, this]
  · have : Even (k - 1) := by rw [Int.even_sub_one]; exact Int.not_even_iff_odd.mpr h
    simp [Int.not_even_iff_odd.mpr h, this]

lemma pow2_sub_one (k : ℤ) : pow2 (k - 1) = pow2 k / 2 := by
  unfold pow2; rw [zpow_sub₀ (by norm_num), zpow_one]

lemma Cell.left_eq (k n : ℤ) (r : Fin 3) :
    (Cell.mk k n r).left = pow2 k * (n + gridSign k * (r : ℕ) / 3) := by
  simp [Cell.left, Cell.length, neg_one_zpow_eq_gridSign]

lemma Cell.set_eq (I : Cell) : I.set = Ico I.left (I.left + pow2 I.k) := rfl

lemma Cell.mem_set_iff (k n : ℤ) (r : Fin 3) (x : ℝ) :
    x ∈ (Cell.mk k n r).set ↔
      (n : ℝ) ≤ x / pow2 k - gridSign k * (r : ℕ) / 3 ∧
      x / pow2 k - gridSign k * (r : ℕ) / 3 < n + 1 := by
  have hp := pow2_pos k
  rw [Cell.set_eq, Cell.left_eq, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hp]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; linarith
  · rintro ⟨h1, h2⟩
    rw [le_sub_iff_add_le, le_div_iff₀ hp] at h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp] at h2
    constructor <;> linarith

/-- Children: the cells of indices `2n+σr` and `2n+σr+1` one scale finer. -/
lemma Cell.child_left (k n : ℤ) (r : Fin 3) :
    (Cell.mk (k-1) (2*n + gridSign k * (r : ℕ)) r).left = (Cell.mk k n r).left := by
  rw [Cell.left_eq, Cell.left_eq, pow2_sub_one, gridSign_sub_one]
  push_cast; ring

lemma Cell.child_right (k n : ℤ) (r : Fin 3) :
    (Cell.mk (k-1) (2*n + gridSign k * (r : ℕ) + 1) r).left =
      (Cell.mk k n r).left + pow2 k / 2 := by
  rw [Cell.left_eq, Cell.left_eq, pow2_sub_one, gridSign_sub_one]
  push_cast; ring

lemma Cell.children_union (k n : ℤ) (r : Fin 3) :
    (Cell.mk (k-1) (2*n + gridSign k * (r : ℕ)) r).set ∪
      (Cell.mk (k-1) (2*n + gridSign k * (r : ℕ) + 1) r).set = (Cell.mk k n r).set := by
  simp only [Cell.set_eq, Cell.child_left, Cell.child_right, pow2_sub_one]
  rw [Ico_union_Ico_eq_Ico] <;> [congr 1; skip; skip] <;>
    linarith [pow2_pos k]

/-- Every cell lies in a cell of the same grid one scale coarser. -/
lemma Cell.exists_parent (k n : ℤ) (r : Fin 3) :
    ∃ m : ℤ, (Cell.mk k n r).set ⊆ (Cell.mk (k+1) m r).set := by
  set ε := gridSign (k+1)
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (n - ε * (r : ℕ))
  · refine ⟨m, ?_⟩
    have := Cell.children_union (k+1) m r
    simp only [add_sub_cancel_right] at this
    rw [← this]
    apply subset_union_of_subset_left
    have : n = 2*m + ε * (r:ℕ) := by omega
    rw [this]
  · refine ⟨m, ?_⟩
    have := Cell.children_union (k+1) m r
    simp only [add_sub_cancel_right] at this
    rw [← this]
    apply subset_union_of_subset_right
    have : n = 2*m + ε * (r:ℕ) + 1 := by omega
    rw [this]

lemma Cell.exists_ancestor (k n : ℤ) (r : Fin 3) (d : ℕ) :
    ∃ m : ℤ, (Cell.mk k n r).set ⊆ (Cell.mk (k+d) m r).set := by
  induction d with
  | zero => exact ⟨n, by simp⟩
  | succ d ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := Cell.exists_parent (k+d) m r
    refine ⟨m', hm.trans ?_⟩
    push_cast
    rwa [← add_assoc]

lemma Cell.index_unique (k : ℤ) (r : Fin 3) (x : ℝ) (n n' : ℤ)
    (h : x ∈ (Cell.mk k n r).set) (h' : x ∈ (Cell.mk k n' r).set) : n = n' := by
  rw [Cell.mem_set_iff] at h h'
  have h1 : (n : ℝ) < n' + 1 := by linarith [h.1, h'.2]
  have h2 : (n' : ℝ) < n + 1 := by linarith [h.2, h'.1]
  have h1' : n < n' + 1 := by exact_mod_cast h1
  have h2' : n' < n + 1 := by exact_mod_cast h2
  omega

lemma Cell.same_scale_disjoint_or_eq (k n n' : ℤ) (r : Fin 3) :
    Disjoint (Cell.mk k n r).set (Cell.mk k n' r).set ∨ n = n' := by
  by_cases h : Disjoint (Cell.mk k n r).set (Cell.mk k n' r).set
  · exact Or.inl h
  · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
    exact Or.inr (Cell.index_unique k r x n n' hx hx')

lemma Cell.nested_aux (I J : Cell) (hg : I.grid = J.grid) (hk : I.k ≤ J.k) :
    Disjoint I.set J.set ∨ I.set ⊆ J.set := by
  obtain ⟨k, n, r⟩ := I
  obtain ⟨k', n', r'⟩ := J
  simp only at hg hk
  subst hg
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k' = k + d := ⟨(k' - k).toNat, by omega⟩
  subst hd
  obtain ⟨m, hm⟩ := Cell.exists_ancestor k n r d
  rcases Cell.same_scale_disjoint_or_eq (k+d) m n' r with h | h
  · exact Or.inl (Disjoint.mono_left hm h)
  · subst h; exact Or.inr hm

/-- Fixed-scale three-grid containment: an interval of length at most
    `pow2 k / 3` lies in a cell of scale `k` of one of the three grids. -/
lemma exists_cell_of_le_third (a b : ℝ) (k : ℤ) (hspan : b - a ≤ pow2 k / 3) :
    ∃ J : Cell, J.k = k ∧ Icc a b ⊆ J.set := by
  have hp := pow2_pos k
  set h := pow2 k / 3 with hh
  have hpos : 0 < h := by positivity
  set t := ⌊a / h⌋
  have ht1 : (t : ℝ) * h ≤ a := by
    have := Int.floor_le (a / h); rwa [le_div_iff₀ hpos] at this
  have ht2 : a < ((t : ℝ) + 1) * h := by
    have := Int.lt_floor_add_one (a / h); rwa [div_lt_iff₀ hpos] at this
  -- choose grid and index so that the left endpoint is t*h
  obtain ⟨n, r, hleft⟩ : ∃ (n : ℤ) (r : Fin 3), (Cell.mk k n r).left = t * h := by
    have key : ∀ (n : ℤ) (r : Fin 3), t = 3 * n + gridSign k * (r : ℕ) →
        (Cell.mk k n r).left = t * h := by
      intro n r htn
      rw [Cell.left_eq, htn, hh]; push_cast; ring
    have hs : gridSign k = 1 ∨ gridSign k = -1 := by unfold gridSign; split_ifs <;> simp
    have hm := Int.emod_emod_of_dvd t (dvd_refl 3)
    rcases hs with hs | hs
    · refine ⟨t / 3, ⟨(t % 3).toNat, by omega⟩, key _ _ ?_⟩
      rw [hs]; simp only [one_mul]
      have h0 := Int.emod_nonneg t (by norm_num : (3:ℤ) ≠ 0)
      rw [Int.toNat_of_nonneg h0]; omega
    · refine ⟨-((-t) / 3), ⟨((-t) % 3).toNat, by omega⟩, key _ _ ?_⟩
      rw [hs]
      have h0 := Int.emod_nonneg (-t) (by norm_num : (3:ℤ) ≠ 0)
      simp only
      rw [Int.toNat_of_nonneg h0]; omega
  refine ⟨Cell.mk k n r, rfl, ?_⟩
  intro x hx
  rw [Cell.set_eq, hleft, mem_Ico]
  have : pow2 k = 3 * h := by rw [hh]; ring
  constructor <;> linarith [hx.1, hx.2]

/-- A finite set of integers bounded by `J` has dyadic sum at most `2 * 2^J`. -/
lemma sum_pow2_le_of_le (K : Finset ℤ) (J : ℤ) (hK : ∀ k ∈ K, k ≤ J) :
    ∑ k ∈ K, pow2 k ≤ 2 * pow2 J := by
  have hinj : Set.InjOn (fun k : ℤ ↦ (J - k).toNat) K := by
    intro a ha b hb h
    have := hK a ha; have := hK b hb
    simp only at h; omega
  have key : ∀ k ∈ K, pow2 k = pow2 J * (1/2:ℝ) ^ ((J - k).toNat) := by
    intro k hk
    have h0 : 0 ≤ J - k := by linarith [hK k hk]
    unfold pow2
    rw [one_div, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_neg,
      ← zpow_add₀ (by norm_num)]
    congr 1; ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_comm]
  have hJ : 0 < pow2 J := pow2_pos J
  gcongr
  rw [← Finset.sum_image (f := fun n : ℕ ↦ (1/2:ℝ) ^ n) hinj]
  calc _ ≤ ∑' n : ℕ, (1/2:ℝ) ^ n :=
        Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) summable_geometric_two
    _ = 2 := tsum_geometric_two

/-! ### Cube geometry -/

lemma Cell.left_sub_left (k m n : ℤ) (r : Fin 3) :
    (Cell.mk k m r).left - (Cell.mk k n r).left = pow2 k * (m - n) := by
  rw [Cell.left_eq, Cell.left_eq]; ring

/-- One-dimensional separation: a cell `D` of scale at most `k` that is not inside
    the fivefold dilate of a scale-`k` cell `C` of the same grid is at distance at
    least `2 * 2^k` from `C`. -/
lemma Cell.sep_of_not_subset_dilate5 (C D : Cell) (hg : D.grid = C.grid) (hk : D.k ≤ C.k)
    (hD : ¬ D.set ⊆ C.dilate 5) :
    ∀ x ∈ D.set, ∀ y ∈ C.set, 2 * pow2 C.k ≤ |x - y| := by
  obtain ⟨k, n, r⟩ := C
  obtain ⟨k', n', r'⟩ := D
  simp only at hg hk
  subst hg
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = k' + d := ⟨(k - k').toNat, by omega⟩
  subst hd
  obtain ⟨m, hm⟩ := Cell.exists_ancestor k' n' r' d
  set A := Cell.mk (k'+d) m r'
  set Cc := Cell.mk (k'+d) n r'
  set L := pow2 (k'+d)
  have hL : 0 < L := pow2_pos _
  have hAl : A.left = Cc.left + L * (m - n) := by
    have := Cell.left_sub_left (k'+d) m n r'; linarith
  have hfar : 3 ≤ |m - n| := by
    by_contra hnear
    push Not at hnear
    apply hD
    refine hm.trans ?_
    intro x hx
    simp only [Cell.set_eq] at hx
    simp only [Cell.dilate, Cell.center, Cell.length, mem_Ico] at hx ⊢
    have h1 : ((m - n : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (abs_lt.mp hnear).2 |> Int.lt_add_one_iff.mp
    have h2 : (-2 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by
      have := (abs_lt.mp hnear).1; exact_mod_cast (by omega : (-2 : ℤ) ≤ m - n)
    push_cast at h1 h2
    have hAk : pow2 A.k = L := rfl
    obtain ⟨hx1, hx2⟩ := hx
    have hCk : pow2 Cc.k = L := rfl
    rw [hAl] at hx1 hx2; rw [hAk] at hx2; rw [hCk]
    have e1 : L * ((m:ℝ) - n) ≥ L * (-2) := by nlinarith
    have e2 : L * ((m:ℝ) - n) ≤ L * 2 := by nlinarith
    constructor <;> nlinarith [hx1, hx2]
  intro x hx y hy
  have hxA := hm hx
  simp only [Cell.set_eq] at hxA hy
  have hAk : pow2 A.k = L := rfl
  obtain ⟨hx1, hx2⟩ := hxA
  have hCk : pow2 Cc.k = L := rfl
  rw [hAl] at hx1 hx2; rw [hAk] at hx2
  rw [hCk, mem_Ico] at hy
  rcases le_abs'.mp hfar with h | h
  · have : ((m - n : ℤ) : ℝ) ≤ -3 := by exact_mod_cast h
    push_cast at this
    have : L * ((m:ℝ) - n) ≤ L * (-3) := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have : (3 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    have : L * 3 ≤ L * ((m:ℝ) - n) := by nlinarith
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

/-- The corner point of a cube lies in it. -/
lemma Cube.corner_mem {d : ℕ} (Q : Cube d) :
    (WithLp.toLp 2 (fun i ↦ (Q.axis i).left) : X d) ∈ Q.set := by
  intro i
  simp only [Cell.set_eq, mem_Ico]
  exact ⟨le_rfl, by linarith [pow2_pos (Q.axis i).k]⟩

lemma Cube.axis_subset_of_subset {d : ℕ} (Q R : Cube d) (h : Q.set ⊆ R.set) (i : Fin d) :
    (Q.axis i).set ⊆ (R.axis i).set := by
  intro t ht
  let x : X d := WithLp.toLp 2 (fun j ↦ if j = i then t else (Q.axis j).left)
  have hx : x ∈ Q.set := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [x] using ht
    · simp only [x, hj, ite_false]
      simp only [Cell.set_eq, mem_Ico]
      exact ⟨le_rfl, by linarith [pow2_pos (Q.axis j).k]⟩
  simpa [x] using h hx i

lemma Cube.exists_axis_not_subset_dilate {d : ℕ} (Q B : Cube d) (a : ℝ)
    (h : ¬ Q.set ⊆ B.dilate a) : ∃ i, ¬ (Q.axis i).set ⊆ (B.axis i).dilate a := by
  by_contra hcon
  push Not at hcon
  exact h (fun x hx i ↦ hcon i (hx i))

/-- If every pair has some coordinate gap at least `s`, the cube distance is at least `s`. -/
lemma cubeDist_ge {d : ℕ} (hd : 0 < d) (Q R : Cube d) (s : ℝ) (i : Fin d)
    (h : ∀ x ∈ Q.set, ∀ y ∈ R.set, s ≤ |x i - y i|) : s ≤ cubeDist Q R := by
  unfold cubeDist
  apply le_csInf
  · exact ⟨_, _, Cube.corner_mem Q, _, Cube.corner_mem R, rfl⟩
  · rintro r ⟨x, hx, y, hy, rfl⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact (h x hx y hy).trans (le_ciSup (f := fun i ↦ |x i - y i|) (Finite.bddAbove_range _) i)

lemma Cube.k_lt_of_side_lt {d : ℕ} (Q B : Cube d) (h : Q.side < B.side) : Q.k < B.k := by
  unfold Cube.side pow2 at h
  exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h

lemma Cube.k_le_of_side_le {d : ℕ} (Q B : Cube d) (h : Q.side ≤ B.side) : Q.k ≤ B.k := by
  unfold Cube.side pow2 at h
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h

/-! ### Sup-norm distances -/

lemma supDist_nonneg {d : ℕ} [Nonempty (Fin d)] (x y : X d) : 0 ≤ ⨆ i : Fin d, |x i - y i| :=
  (abs_nonneg _).trans (le_ciSup (f := fun i ↦ |x i - y i|) (Finite.bddAbove_range _)
    (Classical.arbitrary _))

lemma supDist_triangle {d : ℕ} [Nonempty (Fin d)] (x q b : X d) :
    (⨆ i : Fin d, |x i - b i|) ≤ (⨆ i : Fin d, |x i - q i|) + ⨆ i : Fin d, |q i - b i| := by
  apply ciSup_le
  intro i
  calc |x i - b i| ≤ |x i - q i| + |q i - b i| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (le_ciSup (f := fun i ↦ |x i - q i|) (Finite.bddAbove_range _) i)
        (le_ciSup (f := fun i ↦ |q i - b i|) (Finite.bddAbove_range _) i)

lemma supDist_le_side {d : ℕ} [Nonempty (Fin d)] (Q : Cube d) (x q : X d)
    (hx : x ∈ Q.set) (hq : q ∈ Q.set) : (⨆ i : Fin d, |x i - q i|) ≤ Q.side := by
  apply ciSup_le
  intro i
  have h1 := hx i; have h2 := hq i
  simp only [Cell.set_eq, mem_Ico, Cube.axis] at h1 h2
  rw [abs_le]; unfold Cube.side; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma pointCubeDist_nonneg {d : ℕ} [Nonempty (Fin d)] (x : X d) (B : Cube d) :
    0 ≤ pointCubeDist x B :=
  Real.sInf_nonneg (by rintro r ⟨y, -, rfl⟩; exact supDist_nonneg x y)

lemma cubeDist_nonneg' {d : ℕ} [Nonempty (Fin d)] (B Q : Cube d) : 0 ≤ cubeDist B Q :=
  Real.sInf_nonneg (by rintro r ⟨x, -, y, -, rfl⟩; exact supDist_nonneg x y)

/-- `dist(x, B) ≤ dist(B, Q) + side(Q)` for `x ∈ Q`. -/
lemma pointCubeDist_le {d : ℕ} [Nonempty (Fin d)] (x : X d) (B Q : Cube d) (hx : x ∈ Q.set) :
    pointCubeDist x B ≤ cubeDist B Q + Q.side := by
  have hbdd : BddBelow {r | ∃ y ∈ B.set, r = ⨆ i : Fin d, |x i - y i|} :=
    ⟨0, by rintro r ⟨y, -, rfl⟩; exact supDist_nonneg x y⟩
  rw [← sub_le_iff_le_add]
  unfold cubeDist
  apply le_csInf (⟨_, _, Cube.corner_mem B, _, Cube.corner_mem Q, rfl⟩ :
    Set.Nonempty {r | ∃ x ∈ B.set, ∃ y ∈ Q.set, r = ⨆ i : Fin d, |x i - y i|})
  rintro r ⟨b, hb, q, hq, rfl⟩
  rw [sub_le_iff_le_add]
  calc pointCubeDist x B ≤ ⨆ i : Fin d, |x i - b i| := csInf_le hbdd ⟨b, hb, rfl⟩
    _ ≤ (⨆ i : Fin d, |x i - q i|) + ⨆ i : Fin d, |q i - b i| := supDist_triangle x q b
    _ ≤ Q.side + ⨆ i : Fin d, |b i - q i| := by
        have e : (⨆ i : Fin d, |q i - b i|) = ⨆ i : Fin d, |b i - q i| := by
          congr 1; ext i; rw [abs_sub_comm]
        rw [e]; linarith [supDist_le_side Q x q hx hq]
    _ = _ := by ring

/-- Cubes of one grid containing a common point are determined by their scale. -/
lemma Cube.eq_of_k_eq {d : ℕ} (Q₁ Q₂ : Cube d) (x : X d) (hg : Q₁.grid = Q₂.grid)
    (hk : Q₁.k = Q₂.k) (h₁ : x ∈ Q₁.set) (h₂ : x ∈ Q₂.set) : Q₁ = Q₂ := by
  obtain ⟨k₁, n₁, g₁⟩ := Q₁
  obtain ⟨k₂, n₂, g₂⟩ := Q₂
  simp only at hg hk
  subst hg hk
  have : n₁ = n₂ := by
    funext i
    have a := h₁ i; have b := h₂ i
    simp only [Cube.axis] at a b
    exact Cell.index_unique _ _ _ _ _ a b
  subst this; rfl

/-! ### Dyadic sums used in `bad_cube_dyadic_scale_sum` -/

/-- Sum of `pow2 k / R` over distinct scales with `pow2 k ≤ R`. -/
lemma sum_pow2_div_le (K : Finset ℤ) (R : ℝ) (hR : 0 < R) (hK : ∀ k ∈ K, pow2 k ≤ R) :
    ∑ k ∈ K, pow2 k / R ≤ 2 := by
  rcases K.eq_empty_or_nonempty with h | hne
  · simp [h]
  set J := K.max' hne
  have hJ : pow2 J ≤ R := hK J (K.max'_mem hne)
  rw [← Finset.sum_div, div_le_iff₀ hR]
  calc ∑ k ∈ K, pow2 k ≤ 2 * pow2 J := sum_pow2_le_of_le K J (fun k hk ↦ K.le_max' k hk)
    _ ≤ 2 * R := by linarith

/-- Sum of `R / pow2 k` over distinct scales with `R < pow2 k`. -/
lemma sum_div_pow2_le (K : Finset ℤ) (R : ℝ) (hR : 0 < R) (hK : ∀ k ∈ K, R < pow2 k) :
    ∑ k ∈ K, R / pow2 k ≤ 2 := by
  rcases K.eq_empty_or_nonempty with h | hne
  · simp [h]
  set J := K.min' hne
  have hJ : R < pow2 J := hK J (K.min'_mem hne)
  have hneg : ∀ k, R / pow2 k = R * pow2 (-k) := by
    intro k; unfold pow2; rw [zpow_neg, div_eq_mul_inv]
  simp_rw [hneg]
  rw [← Finset.mul_sum]
  have hinj : Set.InjOn (fun k : ℤ ↦ -k) K := fun a _ b _ h ↦ by simpa using h
  rw [← Finset.sum_image (f := pow2) hinj]
  have hb : ∀ k ∈ K.image (fun k : ℤ ↦ -k), k ≤ -J := by
    intro k hk
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
    have := K.min'_le k' hk'; omega
  have h1 := sum_pow2_le_of_le _ (-J) hb
  have h2 : R * pow2 (-J) < 1 := by
    have hp := pow2_pos J
    unfold pow2 at hJ ⊢; rw [zpow_neg, ← div_eq_mul_inv, div_lt_one (by positivity)]; exact hJ
  have h3 : 0 ≤ R := hR.le
  nlinarith [pow2_pos (-J)]

lemma sum_min_dyadic_le (K : Finset ℤ) (R : ℝ) (hR : 0 < R) :
    ∑ k ∈ K, min (R / pow2 k) (pow2 k / R) ≤ 4 := by
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ pow2 k ≤ R)]
  have h1 : ∑ k ∈ K.filter (fun k ↦ pow2 k ≤ R), min (R / pow2 k) (pow2 k / R) ≤ 2 :=
    (Finset.sum_le_sum (fun k _ ↦ min_le_right _ _)).trans
      (sum_pow2_div_le _ R hR (fun k hk ↦ (Finset.mem_filter.mp hk).2))
  have h2 : ∑ k ∈ K.filter (fun k ↦ ¬ pow2 k ≤ R), min (R / pow2 k) (pow2 k / R) ≤ 2 :=
    (Finset.sum_le_sum (fun k _ ↦ min_le_left _ _)).trans
      (sum_div_pow2_le _ R hR (fun k hk ↦ lt_of_not_ge (Finset.mem_filter.mp hk).2))
  linarith

/-! ## Positive dyadic sums and stopping cubes -/

lemma Cube.set_eq_preimage {d : ℕ} (Q : Cube d) :
    Q.set = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico (Q.axis i).left ((Q.axis i).left + Q.side)) := by
  ext x
  simp only [Cube.set, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma Cube.measurableSet {d : ℕ} (Q : Cube d) : MeasurableSet Q.set := by
  rw [Cube.set_eq_preimage]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

lemma Cube.volume_set {d : ℕ} (Q : Cube d) : volume Q.set = ENNReal.ofReal Q.vol := by
  rw [Cube.set_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Cube.vol, ENNReal.ofReal_pow (show 0 ≤ Q.side from (pow2_pos _).le)]

lemma positiveSum_measurable {d : ℕ} (S : Finset (Cube d)) (w : Cube d → ℝ) :
    Measurable (positiveSum S w) := by
  unfold positiveSum
  exact Finset.measurable_sum S (fun Q _ => Measurable.ite (Cube.measurableSet Q)
    measurable_const measurable_const)

lemma positiveSum_abs_le {d : ℕ} (S : Finset (Cube d)) (w : Cube d → ℝ) (x : X d) :
    |positiveSum S w x| ≤ ∑ Q ∈ S, |w Q| := by
  unfold positiveSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ => ?_)
  split_ifs <;> simp

lemma positiveSum_pow_integrableOn {d : ℕ} (S : Finset (Cube d)) (w : Cube d → ℝ) (n : ℕ) (J : Cube d) :
    IntegrableOn (fun x => (positiveSum S w x) ^ n) J.set := by
  refine Measure.integrableOn_of_bounded (M := (∑ Q ∈ S, |w Q|) ^ n)
    (by rw [Cube.volume_set]; exact ENNReal.ofReal_ne_top)
    ((positiveSum_measurable S w).pow_const n).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (positiveSum_abs_le S w x) n

lemma Cube.nested_of_mem {d : ℕ} (Q R : Cube d) (hg : Q.grid = R.grid) (hk : Q.k ≤ R.k) (x : X d)
    (hQ : x ∈ Q.set) (hR : x ∈ R.set) : Q.set ⊆ R.set := by
  intro y hy i
  rcases Cell.nested_aux (Q.axis i) (R.axis i) (by show Q.grid i = R.grid i; rw [hg])
    (by show Q.k ≤ R.k; exact hk) with h | h
  · exact absurd (hR i) (Set.disjoint_left.mp h (hQ i))
  · exact h (hy i)

lemma pow_sub_pow_le_mul (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n+1) - b ^ (n+1) ≤ (n+1) * (a - b) * a ^ n := by
  rw [← geom_sum₂_mul]
  have hs : ∑ i ∈ Finset.range (n+1), a ^ i * b ^ (n + 1 - 1 - i) ≤ (n+1) * a ^ n := by
    calc ∑ i ∈ Finset.range (n+1), a ^ i * b ^ (n + 1 - 1 - i)
        ≤ ∑ i ∈ Finset.range (n+1), a ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          calc a ^ i * b ^ (n + 1 - 1 - i) ≤ a ^ i * a ^ (n - i) := by
                gcongr
                · exact pow_nonneg (hb.trans hab) _
                · exact pow_le_pow_left₀ hb hab _
            _ = a ^ n := by rw [← pow_add]; congr 1; omega
      _ = (n+1) * a ^ n := by simp
  have : 0 ≤ a - b := by linarith
  nlinarith

lemma sum_pow_le_ordered_sum {ι : Type*} [DecidableEq ι] (T : Finset ι) (key : ι → ℤ) (w : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (n : ℕ) :
    (∑ i ∈ T, w i) ^ (n+1) ≤
      (n+1) * ∑ j ∈ T, w j * (∑ i ∈ T.filter (fun i => key i ≤ key j), w i) ^ n := by
  induction T using Finset.induction_on_max_value key with
  | empty => simp
  | insert a s has hmax ih =>
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have ih := ih hws
    have hS : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws
    have hfa : (insert a s).filter (fun i => key i ≤ key a) = insert a s := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert, and_iff_left_iff_imp]
      rintro (rfl | hi)
      · exact le_rfl
      · exact hmax i hi
    rw [Finset.sum_insert has, Finset.sum_insert has, hfa, Finset.sum_insert has]
    have hmono : ∑ j ∈ s, w j * (∑ i ∈ s.filter (fun i => key i ≤ key j), w i) ^ n ≤
        ∑ j ∈ s, w j * (∑ i ∈ (insert a s).filter (fun i => key i ≤ key j), w i) ^ n := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hws j hj)
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun i hi => hws i (Finset.mem_filter.mp hi).1)
        ?_ n
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact Finset.filter_subset_filter _ (Finset.subset_insert a s)
      · intro i hi _
        exact hw i (Finset.mem_filter.mp hi).1
    have hps := pow_sub_pow_le_mul (w a + ∑ i ∈ s, w i) (∑ i ∈ s, w i) hS (by linarith) n
    have : (w a + ∑ i ∈ s, w i) - ∑ i ∈ s, w i = w a := by ring
    rw [this] at hps
    have hn : (0:ℝ) ≤ n + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmono hn]

lemma positiveSum_pow_succ_le {d : ℕ} (P : Finset (Cube d)) (w : Cube d → ℝ) (hg : OneGrid P)
    (hw : ∀ Q ∈ P, 0 ≤ w Q) (J : Cube d) (n : ℕ) (x : X d) :
    (positiveSum (P.filter (fun Q ↦ Q.set ⊆ J.set)) w x) ^ (n+1) ≤
      (n+1) * ∑ R ∈ P.filter (fun Q ↦ Q.set ⊆ J.set), w R *
        R.set.indicator (fun y => (positiveSum (P.filter (fun Q ↦ Q.set ⊆ R.set)) w y) ^ n) x := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨PJ, hPJ⟩ : ∃ PJ, PJ = P.filter (fun Q ↦ Q.set ⊆ J.set) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = PJ.filter (fun Q ↦ x ∈ Q.set) := ⟨_, rfl⟩
  rw [← hPJ]
  have hT : ∀ Q ∈ T, Q ∈ P ∧ x ∈ Q.set := by
    intro Q hQ
    simp only [hTd, hPJ, Finset.mem_filter] at hQ
    exact ⟨hQ.1.1, hQ.2⟩
  have hL : positiveSum PJ w x = ∑ i ∈ T, w i := by
    unfold positiveSum; rw [hTd, Finset.sum_filter]
  have hR : ∑ R ∈ PJ, w R *
        R.set.indicator (fun y => (positiveSum (P.filter (fun Q ↦ Q.set ⊆ R.set)) w y) ^ n) x =
      ∑ R ∈ T, w R * (positiveSum (P.filter (fun Q ↦ Q.set ⊆ R.set)) w x) ^ n := by
    rw [hTd, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hx : x ∈ R.set
    · simp [hx]
    · simp [hx]
  rw [hL, hR]
  refine (sum_pow_le_ordered_sum T Cube.k w (fun i hi => hw i (hT i hi).1) n).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R hRT => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (hw R (hT R hRT).1)
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun i hi =>
    hw i (hT i (Finset.mem_filter.mp hi).1).1) ?_ n
  unfold positiveSum
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := (P.filter (fun Q ↦ Q.set ⊆ R.set)).filter
    (fun Q => x ∈ Q.set)) ?_ ?_) (le_of_eq (Finset.sum_filter _ _))
  · intro i hi
    obtain ⟨hiT, hik⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiP, hix⟩ := hT i hiT
    obtain ⟨hRP, hRx⟩ := hT R hRT
    simp only [Finset.mem_filter]
    exact ⟨⟨hiP, Cube.nested_of_mem i R (by rw [hr i hiP, hr R hRP]) hik x hix hRx⟩, hix⟩
  · intro i hi _
    exact hw i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1

/-- Factorial moment bound for a Carleson-packed positive dyadic sum:
    `∫_J (∑_{Q ⊆ J} w_Q 1_Q)^n ≤ n! Bⁿ |J|`. -/
theorem positive_dyadic_factorial_moment {d : ℕ} (P : Finset (Cube d))
    (w : Cube d → ℝ) (B : ℝ) (hB : 0 < B) (hg : OneGrid P)
    (hw : ∀ Q ∈ P, 0 ≤ w Q) (hp : CarlesonPacking P w B) (J : Cube d) (n : ℕ) :
    (∫ x in J.set, (positiveSum (P.filter (fun Q ↦ Q.set ⊆ J.set)) w x)^n) ≤
      (Nat.factorial n : ℝ)*B^n*J.vol := by
  induction n generalizing J with
  | zero =>
    have hv : 0 ≤ J.vol := pow_nonneg (pow2_pos _).le _
    simp [Measure.real, Cube.volume_set, ENNReal.toReal_ofReal hv]
  | succ n ih =>
    set PJ := P.filter (fun Q ↦ Q.set ⊆ J.set)
    have hint : ∀ R ∈ PJ, IntegrableOn (fun x => w R *
        R.set.indicator (fun y => (positiveSum (P.filter (fun Q ↦ Q.set ⊆ R.set)) w y) ^ n) x)
        J.set := by
      intro R _
      exact (((integrable_indicator_iff (Cube.measurableSet R)).mpr
        (positiveSum_pow_integrableOn _ w n R)).integrableOn).const_mul (w R)
    calc (∫ x in J.set, (positiveSum PJ w x) ^ (n+1))
        ≤ ∫ x in J.set, (n+1:ℝ) * ∑ R ∈ PJ, w R *
            R.set.indicator (fun y => (positiveSum (P.filter (fun Q ↦ Q.set ⊆ R.set)) w y) ^ n) x :=
          integral_mono (positiveSum_pow_integrableOn PJ w (n+1) J)
            ((integrable_finsetSum _ hint).const_mul _)
            (fun x => positiveSum_pow_succ_le P w hg hw J n x)
      _ = (n+1:ℝ) * ∑ R ∈ PJ, w R *
            ∫ x in R.set, (positiveSum (P.filter (fun Q ↦ Q.set ⊆ R.set)) w x) ^ n := by
          rw [integral_const_mul, integral_finsetSum _ hint]
          congr 1
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [integral_const_mul, integral_indicator (Cube.measurableSet R),
            Measure.restrict_restrict (Cube.measurableSet R),
            inter_eq_left.mpr (Finset.mem_filter.mp hR).2]
      _ ≤ (n+1:ℝ) * ∑ R ∈ PJ, w R * ((Nat.factorial n : ℝ) * B ^ n * R.vol) := by
          gcongr with R hR
          · exact hw R (Finset.mem_filter.mp hR).1
          · exact ih R
      _ = (Nat.factorial (n+1) : ℝ) * B ^ n * ∑ R ∈ PJ, w R * R.vol := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun R _ => ?_
          push_cast [Nat.factorial_succ]
          ring
      _ ≤ (Nat.factorial (n+1) : ℝ) * B ^ n * (B * J.vol) := by
          gcongr
          exact hp J
      _ = (Nat.factorial (n+1) : ℝ) * B ^ (n+1) * J.vol := by ring

lemma Cube.volume_set_lt_top {d : ℕ} (Q : Cube d) : volume Q.set < ∞ := by
  rw [Cube.volume_set]
  exact ENNReal.ofReal_lt_top

lemma Cube.nonempty_set {d : ℕ} (Q : Cube d) : ∃ x, x ∈ Q.set := ⟨_, Cube.corner_mem Q⟩

lemma Cube.k_le_of_subset {d : ℕ} (hd : 0 < d) (Q R : Cube d) (h : Q.set ⊆ R.set) :
    Q.k ≤ R.k := by
  have hi := Cube.axis_subset_of_subset Q R h ⟨0, hd⟩
  rw [Cell.set_eq, Cell.set_eq, Set.Ico_subset_Ico_iff (by linarith [pow2_pos (Q.axis ⟨0, hd⟩).k])]
    at hi
  have hp : pow2 Q.k ≤ pow2 R.k := by
    have := hi.1; have := hi.2
    show pow2 (Q.axis ⟨0, hd⟩).k ≤ pow2 (R.axis ⟨0, hd⟩).k
    linarith
  unfold pow2 at hp
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hp

lemma Cube.eq_of_set_eq {d : ℕ} (hd : 0 < d) (Q R : Cube d) (hg : Q.grid = R.grid)
    (h : Q.set = R.set) : Q = R := by
  have hk : Q.k = R.k := le_antisymm (Cube.k_le_of_subset hd Q R h.le)
    (Cube.k_le_of_subset hd R Q h.ge)
  exact Cube.eq_of_k_eq Q R _ hg hk (Cube.corner_mem Q) (h ▸ Cube.corner_mem Q)

lemma Cube.exists_parent {d : ℕ} (S : Cube d) :
    ∃ S' : Cube d, S'.grid = S.grid ∧ S'.k = S.k + 1 ∧ S.set ⊆ S'.set := by
  have h := fun i => Cell.exists_parent S.k (S.index i) (S.grid i)
  choose m hm using h
  exact ⟨⟨S.k + 1, m, S.grid⟩, rfl, rfl, fun x hx i => hm i (hx i)⟩

lemma positiveSum_eq_zero_of_notMem {d : ℕ} (P : Finset (Cube d)) (R : Cube d) (w : Cube d → ℝ)
    (hg : ∀ Q ∈ P, Q.set ⊆ R.set) (x : X d) (hx : x ∉ R.set) : positiveSum P w x = 0 := by
  unfold positiveSum
  refine Finset.sum_eq_zero fun Q hQ => ?_
  rw [ite_eq_right (fun h => hx (hg Q hQ h))]

lemma stoppingCubes_mem_or_eq_root {d : ℕ} (hd : 0 < d) (P : Finset (Cube d)) (R : Cube d)
    (w : Cube d → ℝ) (θ : ℝ)
    (hg : ∀ Q ∈ P, Q.grid = R.grid ∧ Q.set ⊆ R.set) (hw : ∀ Q ∈ P, 0 ≤ w Q)
    (S : Cube d) (hS : S ∈ stoppingCubes P R w θ) : S ∈ P ∨ S = R := by
  obtain ⟨hSg, hSR, hθ, hmax⟩ := hS
  by_contra hc
  push Not at hc
  obtain ⟨hSP, hSne⟩ := hc
  obtain ⟨x, hx⟩ := Cube.nonempty_set S
  have hk : S.k ≤ R.k := Cube.k_le_of_subset hd S R hSR
  have hk' : S.k < R.k := by
    rcases lt_or_eq_of_le hk with h | h
    · exact h
    · exact absurd (Cube.eq_of_k_eq S R x hSg h hx (hSR hx)) hSne
  obtain ⟨S', hS'g, hS'k, hSS'⟩ := Cube.exists_parent S
  have hS'R : S'.set ⊆ R.set :=
    Cube.nested_of_mem S' R (by rw [hS'g, hSg]) (by omega) x (hSS' hx) (hSR hx)
  have hss : S.set ⊂ S'.set := by
    refine ⟨hSS', fun h => ?_⟩
    have := Cube.k_le_of_subset hd S' S h
    omega
  have hlt := hmax S' (by rw [hS'g, hSg]) hss hS'R
  have hle : ancestorSum P w S ≤ ancestorSum P w S' := by
    unfold ancestorSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro Q hQ
      obtain ⟨hQP, hSQ⟩ := Finset.mem_filter.mp hQ
      refine Finset.mem_filter.mpr ⟨hQP, ?_⟩
      have hQk : S.k ≤ Q.k := Cube.k_le_of_subset hd S Q hSQ
      have hQg : Q.grid = S.grid := by rw [(hg Q hQP).1, hSg]
      have hne : S.k ≠ Q.k := by
        intro he
        have := Cube.eq_of_k_eq S Q x hQg.symm he hx (hSQ hx)
        exact hSP (this ▸ hQP)
      exact Cube.nested_of_mem S' Q (by rw [hS'g, hQg]) (by omega) x (hSS' hx) (hSQ hx)
    · intro Q hQ _
      exact hw Q (Finset.mem_filter.mp hQ).1
  linarith

lemma stoppingCubes_disjoint_of_scale_le {d : ℕ} (hd : 0 < d) (P : Finset (Cube d)) (R : Cube d)
    (w : Cube d → ℝ) (θ : ℝ) (S₁ S₂ : Cube d)
    (h₁ : S₁ ∈ stoppingCubes P R w θ) (h₂ : S₂ ∈ stoppingCubes P R w θ)
    (hk : S₁.k ≤ S₂.k) (hne : S₁ ≠ S₂) : Disjoint S₁.set S₂.set := by
  obtain ⟨h1g, h1R, h1θ, h1max⟩ := h₁
  obtain ⟨h2g, h2R, h2θ, h2max⟩ := h₂
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hsub := Cube.nested_of_mem S₁ S₂ (by rw [h1g, h2g]) hk x hx1 hx2
  by_cases hsup : S₂.set ⊆ S₁.set
  · exact hne (Cube.eq_of_set_eq hd S₁ S₂ (by rw [h1g, h2g]) (subset_antisymm hsub hsup))
  · have := h1max S₂ h2g ⟨hsub, hsup⟩ h2R
    linarith

/-- The stopping cubes for `θ ≤ ∑_Q w_Q 1_Q` are finitely many and pairwise disjoint.
    Their union is the superlevel set in `R` and has measure `≤ θ⁻² ‖∑_Q w_Q 1_Q‖₂²`. -/
theorem stopping_cubes_union_and_measure {d : ℕ} (hd : 0 < d) (P : Finset (Cube d)) (R : Cube d)
    (w : Cube d → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hg : ∀ Q ∈ P, Q.grid = R.grid ∧ Q.set ⊆ R.set) (hw : ∀ Q ∈ P, 0 ≤ w Q) :
    (stoppingCubes P R w θ).Finite ∧
    (stoppingCubes P R w θ).PairwiseDisjoint Cube.set ∧
    (⋃ Q ∈ stoppingCubes P R w θ, Q.set) = {x ∈ R.set | θ ≤ positiveSum P w x} ∧
    volume (⋃ Q ∈ stoppingCubes P R w θ, Q.set) ≤
      ENNReal.ofReal (θ^(-2:ℤ)*(∫ x, (positiveSum P w x)^2)) := by
  have hunion : (⋃ Q ∈ stoppingCubes P R w θ, Q.set) = {x ∈ R.set | θ ≤ positiveSum P w x} := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, hx⟩
      obtain ⟨hSg, hSR, hθS, -⟩ := hS
      refine ⟨hSR hx, hθS.trans ?_⟩
      unfold ancestorSum positiveSum
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun Q hQ => ?_
      by_cases h : S.set ⊆ Q.set
      · rw [ite_eq_left h, ite_eq_left (h hx)]
      · rw [ite_eq_right h]
        split_ifs
        · exact hw Q hQ
        · exact le_rfl
    · rintro ⟨hxR, hθx⟩
      set C := P.filter (fun Q ↦ x ∈ Q.set) with hC
      have hFC : positiveSum P w x = ∑ Q ∈ C, w Q := by
        unfold positiveSum; rw [hC, Finset.sum_filter]
      have hCne : C.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [hFC, h, Finset.sum_empty] at hθx
        linarith
      obtain ⟨Q₀, hQ₀C, hQ₀min⟩ := C.exists_min_image Cube.k hCne
      obtain ⟨hQ₀P, hxQ₀⟩ := Finset.mem_filter.mp hQ₀C
      have hA₀ : θ ≤ ancestorSum P w Q₀ := by
        refine hθx.trans (hFC ▸ ?_)
        unfold ancestorSum
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro Q hQ
          obtain ⟨hQP, hxQ⟩ := Finset.mem_filter.mp hQ
          refine Finset.mem_filter.mpr ⟨hQP, ?_⟩
          exact Cube.nested_of_mem Q₀ Q (by rw [(hg Q₀ hQ₀P).1, (hg Q hQP).1]) (hQ₀min Q hQ) x hxQ₀ hxQ
        · intro Q hQ _
          exact hw Q (Finset.mem_filter.mp hQ).1
      obtain ⟨kstar, ⟨Sst, hSg, hQS, hSR, hSθ, hSk⟩, hgreat⟩ :=
        Int.exists_greatest_of_bdd
          (P := fun z => ∃ S : Cube d, S.grid = R.grid ∧ Q₀.set ⊆ S.set ∧ S.set ⊆ R.set ∧
            θ ≤ ancestorSum P w S ∧ S.k = z)
          ⟨R.k, fun z ⟨S, _, _, hSR, _, hSk⟩ => hSk ▸ Cube.k_le_of_subset hd S R hSR⟩
          ⟨Q₀.k, Q₀, (hg Q₀ hQ₀P).1, subset_rfl, (hg Q₀ hQ₀P).2, hA₀, rfl⟩
      refine ⟨Sst, ⟨hSg, hSR, hSθ, ?_⟩, hQS hxQ₀⟩
      intro S' hS'g hss hS'R
      by_contra hcon
      push Not at hcon
      have h1 := hgreat S'.k ⟨S', hS'g, hQS.trans hss.1, hS'R, hcon, rfl⟩
      have h2 := Cube.nested_of_mem S' Sst (by rw [hS'g, hSg]) (by omega) x (hss.1 (hQS hxQ₀)) (hQS hxQ₀)
      exact hss.2 h2
  refine ⟨?_, ?_, hunion, ?_⟩
  · refine (P.finite_toSet.union (Set.finite_singleton R)).subset fun S hS => ?_
    rcases stoppingCubes_mem_or_eq_root hd P R w θ hg hw S hS with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro S₁ h₁ S₂ h₂ hne
    rcases le_total S₁.k S₂.k with hk | hk
    · exact stoppingCubes_disjoint_of_scale_le hd P R w θ S₁ S₂ h₁ h₂ hk hne
    · exact (stoppingCubes_disjoint_of_scale_le hd P R w θ S₂ S₁ h₂ h₁ hk hne.symm).symm
  · rw [hunion]
    have hR0 : ∀ Q ∈ P, Q.set ⊆ R.set := fun Q hQ => (hg Q hQ).2
    set f : X d → ℝ := fun x => (positiveSum P w x) ^ 2 with hf
    have hsupp : Function.support f ⊆ R.set := by
      intro x hx
      by_contra hxR
      exact hx (by simp only [hf, positiveSum_eq_zero_of_notMem P R w hR0 x hxR]; norm_num)
    have hint : Integrable f := by
      rw [← integrableOn_iff_integrable_of_support_subset hsupp]
      refine Measure.integrableOn_of_bounded (M := (∑ Q ∈ P, |w Q|) ^ 2)
        (Cube.volume_set_lt_top R).ne ((positiveSum_measurable P w).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (positiveSum_abs_le P w x) 2
    have hcheb := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => sq_nonneg (positiveSum P w x)) hint (θ^2)
    set A := {x | θ^2 ≤ f x} with hA
    have hAR : A ⊆ R.set := by
      intro x hx
      by_contra hxR
      have : f x = 0 := by simp only [hf, positiveSum_eq_zero_of_notMem P R w hR0 x hxR]; norm_num
      simp only [hA, Set.mem_ofPred_eq, this] at hx
      have := pow_pos hθ 2
      linarith
    have hAfin : volume A ≠ ∞ := (lt_of_le_of_lt (measure_mono hAR) (Cube.volume_set_lt_top R)).ne
    have hsub : {x ∈ R.set | θ ≤ positiveSum P w x} ⊆ A := by
      rintro x ⟨-, hx⟩
      exact pow_le_pow_left₀ hθ.le hx 2
    calc volume {x ∈ R.set | θ ≤ positiveSum P w x} ≤ volume A := measure_mono hsub
      _ = ENNReal.ofReal (volume.real A) := (ENNReal.ofReal_toReal hAfin).symm
      _ ≤ ENNReal.ofReal (θ^(-2:ℤ)*(∫ x, (positiveSum P w x)^2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [show θ^(-2:ℤ) = (θ^2)⁻¹ by rw [zpow_neg]; norm_cast, le_inv_mul_iff₀ (by positivity)]
        exact hcheb

end RectangleFourierSum.Internal
