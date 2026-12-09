module

public import RectangleFourierSum.Packets

@[expose] public section
/-! # Energy and trees

Energy (size) of tile collections and the selection of trees of large energy;
boundary-layer and tree-counting estimates. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

structure SquareForest where
  n : ℕ
  top : Fin n → SquareTop
  tiles : Fin n → Finset SquareTile
def squareTwo (P : Finset SquareTile) (q : SquareTop) : Finset SquareTile :=
  P.filter (fun Q ↦ q.freq ∈ Q.vertical.omega.dilate 7)
def SquareForest.cost (F : SquareForest) : ℝ := ∑ i, (F.top i).R.vol
def SquareForest.members (F : SquareForest) : Finset SquareTile := Finset.univ.biUnion F.tiles
def SquareForest.twoMembers (F : SquareForest) : Finset SquareTile :=
  Finset.univ.biUnion (fun i ↦ squareTwo (F.tiles i) (F.top i))
structure EnergyLevels where
  layer : ℤ → Finset SquareTile
  forest : ℤ → SquareForest
def EnergyLevelsSpec (P : Finset SquareTile) (a : SquareTile → ℂ)
    (E C : ℝ) (D : EnergyLevels) : Prop :=
  (∀ j, D.layer j ⊆ P ∧ D.layer j = (D.forest j).members) ∧
  (∀ j k, j ≠ k → Disjoint (D.layer j) (D.layer k)) ∧
  (∀ Q ∈ P, a Q ≠ 0 → ∃ j, Q ∈ D.layer j) ∧
  (∃ J : Finset ℤ, ∀ j ∉ J, D.layer j = ∅) ∧
  (∀ j, ∀ i, IsSquareTree ((D.forest j).tiles i) ((D.forest j).top i)) ∧
  (∀ j, ∀ i k, i ≠ k → Disjoint ((D.forest j).tiles i) ((D.forest j).tiles k)) ∧
  (∀ j, ∀ i Q, Q ∈ P → Q.square.grid = ((D.forest j).top i).R.grid) ∧
  (∀ j, (D.forest j).cost ≤ C*(pow2 j)^(-2:ℤ)*E) ∧
  (∀ j, ∑ Q ∈ (D.forest j).twoMembers, ‖a Q‖^2*Q.square.vol ≤ C*E) ∧
  ∀ j, SquareEnergyBound (D.layer j) a (pow2 j)

lemma e02_cube_subset (Q R : Cube 2) (hg : Q.grid = R.grid) (hk : Q.k ≤ R.k)
    (x : Plane) (hxQ : x ∈ Q.set) (hxR : x ∈ R.set) : Q.set ⊆ R.set := by
  have hax : ∀ i, (Q.axis i).set ⊆ (R.axis i).set := by
    intro i
    rcases Cell.nested_aux (Q.axis i) (R.axis i) (by simp [Cube.axis, hg]) (by simpa [Cube.axis]) with h | h
    · exact absurd (Set.disjoint_left.mp h (hxQ i)) (not_not.mpr (hxR i))
    · exact h
  intro y hy i
  exact hax i (hy i)

/-- One-dimensional containment of half-open intervals. -/
lemma e02_Ico_subset {a s b L : ℝ} (hs : 0 < s) (h : Ico a (a + s) ⊆ Ico b (b + L)) :
    b ≤ a ∧ a + s ≤ b + L := by
  have ha : a ∈ Ico b (b + L) := h ⟨le_rfl, by linarith⟩
  refine ⟨ha.1, ?_⟩
  by_contra hc
  push Not at hc
  have hm : max a (b + L) ∈ Ico a (a + s) := ⟨le_max_left _ _, max_lt (by linarith) hc⟩
  have := (h hm).2
  linarith [le_max_right a (b + L)]

lemma e02_k_le (S R : Cube 2) (hS : S.set ⊆ R.set) : S.k ≤ R.k := by
  apply Cube.k_le_of_side_le
  have h := Cube.axis_subset_of_subset S R hS 0
  rw [Cell.set_eq, Cell.set_eq] at h
  have := e02_Ico_subset (pow2_pos _) h
  simp only [Cube.side, Cube.axis] at this ⊢
  linarith [this.1, this.2]

/-- The basic integrable profile `(1+|z|)^{-2}` on the line. -/
lemma e03_profile_integrable : Integrable (fun z : ℝ ↦ (1 + ‖z‖) ^ (-(2:ℝ))) :=
  integrable_one_add_norm (by simp)

/-- The integral of the basic profile. -/
def e03K : ℝ := ∫ z : ℝ, (1 + ‖z‖) ^ (-(2:ℝ))

lemma e03_scaled_eq (a s : ℝ) (hs : 0 < s) (y : ℝ) :
    (1 + |y - a| / s) ^ (-(2:ℝ)) = (fun z : ℝ ↦ (1 + ‖z‖) ^ (-(2:ℝ))) (y / s - a / s) := by
  simp only [Real.norm_eq_abs]
  congr 2
  rw [← sub_div, abs_div, abs_of_pos hs]

lemma e03_scaled_integrable (a s : ℝ) (hs : 0 < s) :
    Integrable (fun y : ℝ ↦ (1 + |y - a| / s) ^ (-(2:ℝ))) := by
  have h := (e03_profile_integrable.comp_sub_right (a / s)).comp_div hs.ne'
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  exact (e03_scaled_eq a s hs y).symm

lemma e03_scaled_integral (a s : ℝ) (hs : 0 < s) :
    ∫ y : ℝ, (1 + |y - a| / s) ^ (-(2:ℝ)) = s * e03K := by
  have : ∀ y : ℝ, (1 + |y - a| / s) ^ (-(2:ℝ)) =
      (fun x : ℝ ↦ (fun z : ℝ ↦ (1 + ‖z‖) ^ (-(2:ℝ))) (x - a / s)) (y / s) := by
    intro y; rw [e03_scaled_eq a s hs y]
  simp_rw [this]
  rw [Measure.integral_comp_div (fun x : ℝ ↦ (fun z : ℝ ↦ (1 + ‖z‖) ^ (-(2:ℝ))) (x - a / s)) s,
    integral_sub_right_eq_self (fun z : ℝ ↦ (1 + ‖z‖) ^ (-(2:ℝ))) (a / s), abs_of_pos hs,
    smul_eq_mul, e03K]

lemma e03_zpow_neg (x : ℝ) (n : ℕ) : x ^ (-(n:ℤ)) = (x ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

lemma e03_alg (p q D : ℝ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hD1 : 1 ≤ D) (hDpq : D ≤ p * q) :
    p ^ (-40:ℤ) * q ^ (-40:ℤ) ≤ D ^ (-38:ℤ) * p ^ (-2:ℤ) := by
  have e40 : (-40:ℤ) = -((40:ℕ):ℤ) := by norm_num
  have e38 : (-38:ℤ) = -((38:ℕ):ℤ) := by norm_num
  have e2 : (-2:ℤ) = -((2:ℕ):ℤ) := by norm_num
  rw [e40, e38, e2, e03_zpow_neg, e03_zpow_neg, e03_zpow_neg, e03_zpow_neg, ← mul_inv, ← mul_inv]
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hD0 : 0 < D := by linarith
  apply inv_anti₀ (by positivity)
  have h1 : D ^ 38 ≤ (p * q) ^ 38 := pow_le_pow_left₀ hD0.le hDpq 38
  have h2 : q ^ 38 ≤ q ^ 40 := pow_le_pow_right₀ hq1 (by norm_num)
  have h3 : D ^ 38 * p ^ 2 ≤ (p * q) ^ 38 * p ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h4 : (p * q) ^ 38 * p ^ 2 = p ^ 40 * q ^ 38 := by
    rw [mul_pow, mul_comm (p ^ 38), mul_assoc, ← pow_add, mul_comm]
  have h5 : p ^ 40 * q ^ 38 ≤ p ^ 40 * q ^ 40 := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc D ^ 38 * p ^ 2 ≤ p ^ 40 * q ^ 38 := h4 ▸ h3
    _ ≤ p ^ 40 * q ^ 40 := h5

/-- Pointwise splitting of the product of two decay factors. -/
lemma e03_pointwise (a b s t y : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    (1 + |y - a| / s) ^ (-40:ℤ) * (1 + |y - b| / t) ^ (-40:ℤ) ≤
      (1 + |a - b| / t) ^ (-38:ℤ) * (1 + |y - a| / s) ^ (-2:ℤ) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have g1 : 0 ≤ |y - a| / s := by positivity
  have g2 : 0 ≤ |y - b| / t := by positivity
  have g3 : 0 ≤ |a - b| / t := by positivity
  apply e03_alg _ _ _ (by linarith) (by linarith) (by linarith)
  have h1 : |a - b| ≤ |y - a| + |y - b| := by
    calc |a - b| = |(y - b) - (y - a)| := by ring_nf
      _ ≤ |y - b| + |y - a| := abs_sub _ _
      _ = _ := add_comm _ _
  have h2 : |y - a| / t ≤ |y - a| / s := div_le_div_of_nonneg_left (abs_nonneg _) hs hst
  have h3 : |a - b| / t ≤ |y - a| / t + |y - b| / t := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h1 ht.le
  have h4 : 0 ≤ (|y - a| / s) * (|y - b| / t) := mul_nonneg g1 g2
  have : (1 + |y - a| / s) * (1 + |y - b| / t) =
      1 + |y - a| / s + |y - b| / t + (|y - a| / s) * (|y - b| / t) := by ring
  rw [this]; linarith

/-- One-dimensional correlation bound. -/
lemma e03_one_dim (A a b s t : ℝ) (hA : 0 < A) (hs : 0 < s) (hst : s ≤ t)
    (f g : ℝ → ℂ) (hf : ∀ y, ‖f y‖ ≤ A * s ^ (-(1/2:ℝ)) * (1 + |y - a| / s) ^ (-40:ℤ))
    (hg : ∀ y, ‖g y‖ ≤ A * t ^ (-(1/2:ℝ)) * (1 + |y - b| / t) ^ (-40:ℤ)) :
    ∫ y, ‖f y‖ * ‖g y‖ ≤
      A ^ 2 * s ^ (-(1/2:ℝ)) * t ^ (-(1/2:ℝ)) * (1 + |a - b| / t) ^ (-38:ℤ) * (s * e03K) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  set c := A ^ 2 * s ^ (-(1/2:ℝ)) * t ^ (-(1/2:ℝ)) * (1 + |a - b| / t) ^ (-38:ℤ) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ 1 + |a - b| / t := by positivity
    positivity
  rw [← e03_scaled_integral a s hs, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ by positivity)
    ((e03_scaled_integrable a s hs).const_mul c) (Eventually.of_forall fun y ↦ ?_)
  have hp : 0 < 1 + |y - a| / s := by positivity
  have hq : 0 < 1 + |y - b| / t := by positivity
  have e2 : (1 + |y - a| / s) ^ (-(2:ℝ)) = (1 + |y - a| / s) ^ (-2:ℤ) := by
    rw [show (-(2:ℝ)) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]
  simp only
  rw [e2]
  have hpt := e03_pointwise a b s t y hs hst
  calc ‖f y‖ * ‖g y‖
      ≤ (A * s ^ (-(1/2:ℝ)) * (1 + |y - a| / s) ^ (-40:ℤ)) *
        (A * t ^ (-(1/2:ℝ)) * (1 + |y - b| / t) ^ (-40:ℤ)) :=
        mul_le_mul (hf y) (hg y) (norm_nonneg _) (by positivity)
    _ = A ^ 2 * s ^ (-(1/2:ℝ)) * t ^ (-(1/2:ℝ)) *
        ((1 + |y - a| / s) ^ (-40:ℤ) * (1 + |y - b| / t) ^ (-40:ℤ)) := by ring
    _ ≤ A ^ 2 * s ^ (-(1/2:ℝ)) * t ^ (-(1/2:ℝ)) *
        ((1 + |a - b| / t) ^ (-38:ℤ) * (1 + |y - a| / s) ^ (-2:ℤ)) := by
        gcongr
    _ = c * (1 + |y - a| / s) ^ (-2:ℤ) := by rw [hc]; ring

/-- The decay profile `(1+x)^{-36}`. -/
def e04f (x : ℝ) : ℝ := (1 + x) ^ (-36:ℤ)

lemma e04f_eq (x : ℝ) : e04f x = ((1 + x) ^ 36)⁻¹ := by
  rw [e04f, show (-36:ℤ) = -((36:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]

lemma e04f_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ e04f x := by
  rw [e04f_eq]; positivity

lemma e04f_le_tel (N : ℕ) : e04f (N : ℝ) ≤ 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 2) := by
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e : 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 2) = 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    field_simp; ring
  rw [e, e04f_eq, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + (N : ℝ)) ^ 2 ≤ (1 + (N : ℝ)) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

lemma e04_partial (N : ℕ) : ∑ m ∈ Finset.range N, e04f (m : ℝ) ≤ 2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := e04f_le_tel n
    push_cast
    have e : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e]
    linarith

/-- The constant bounding `∑_m (1+m)^{-36}` over any finite set. -/
def e04Sm : ℝ := 2

lemma e04Sm_nonneg : 0 ≤ e04Sm := by norm_num [e04Sm]

lemma e04_finsum (A : Finset ℕ) : ∑ m ∈ A, e04f (m : ℝ) ≤ e04Sm := by
  have hsub : A ⊆ Finset.range (A.sup id + 1) := by
    intro m hm
    rw [Finset.mem_range]
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    omega
  calc _ ≤ ∑ m ∈ Finset.range (A.sup id + 1), e04f (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ e04f_nonneg (Nat.cast_nonneg _))
    _ ≤ 2 - 2 / (((A.sup id + 1 : ℕ) : ℝ) + 1) := e04_partial _
    _ ≤ e04Sm := by
      rw [e04Sm]
      have : 0 ≤ 2 / (((A.sup id + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith

lemma e05_prof_int : Integrable (fun z : Plane ↦ (1 + ‖z‖) ^ (-(3:ℝ))) :=
  integrable_one_add_norm (by simp; norm_num)

def e05K : ℝ := ∫ z : Plane, (1 + ‖z‖) ^ (-(3:ℝ))

lemma e05_scaled_eq (a : Plane) (s : ℝ) (hs : 0 < s) (x : Plane) :
    (1 + ‖x - a‖ / s) ^ (-(3:ℝ)) = (fun z : Plane ↦ (1 + ‖z‖) ^ (-(3:ℝ))) (s⁻¹ • (x - a)) := by
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  rw [inv_mul_eq_div]

lemma e05_scaled_integrable (a : Plane) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x : Plane ↦ (1 + ‖x - a‖ / s) ^ (-(3:ℝ))) := by
  simp_rw [e05_scaled_eq a s hs]
  exact (e05_prof_int.comp_smul (inv_ne_zero hs.ne')).comp_sub_right a

lemma e05_scaled_integral (a : Plane) (s : ℝ) (hs : 0 < s) :
    ∫ x : Plane, (1 + ‖x - a‖ / s) ^ (-(3:ℝ)) = s ^ 2 * e05K := by
  simp_rw [e05_scaled_eq a s hs]
  rw [integral_sub_right_eq_self (fun x : Plane ↦ (1 + ‖s⁻¹ • x‖) ^ (-(3:ℝ))) a]
  rw [Measure.integral_comp_smul volume (fun z : Plane ↦ (1 + ‖z‖) ^ (-(3:ℝ))) s⁻¹]
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, e05K]
  rw [abs_of_pos (by positivity)]

lemma e05_K_nonneg : 0 ≤ e05K := integral_nonneg (fun z ↦ by positivity)

lemma e05_rpow3 (u : ℝ) (hu : 0 ≤ u) : u ^ (-(3:ℝ)) = (u ^ 3)⁻¹ := by
  rw [Real.rpow_neg hu]; norm_cast

lemma e05_pw (u v w : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hwuv : w ≤ u * v) :
    (u ^ 40)⁻¹ * (v ^ 40)⁻¹ ≤ (w ^ 5)⁻¹ * (u ^ 3)⁻¹ := by
  rw [← mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have h1 : w ^ 5 ≤ (u * v) ^ 5 := pow_le_pow_left₀ (by linarith) hwuv 5
  have h2 : u ^ 8 ≤ u ^ 40 := pow_le_pow_right₀ hu (by norm_num)
  have h3 : v ^ 5 ≤ v ^ 40 := pow_le_pow_right₀ hv (by norm_num)
  have hu0 : 0 ≤ u ^ 3 := by positivity
  calc w ^ 5 * u ^ 3 ≤ (u * v) ^ 5 * u ^ 3 := mul_le_mul_of_nonneg_right h1 hu0
    _ = u ^ 8 * v ^ 5 := by ring
    _ ≤ u ^ 40 * v ^ 40 := mul_le_mul h2 h3 (by positivity) (by positivity)

/-- Correlation of two packets with radial decay. -/
lemma e05_corr (A s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (a b : Plane)
    (f h : Plane → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ A * s⁻¹ * ((1 + ‖x - a‖ / s) ^ 40)⁻¹)
    (hh : ∀ x, ‖h x‖ ≤ A * t⁻¹ * ((1 + ‖x - b‖ / t) ^ 40)⁻¹) :
    ‖coeff f h‖ ≤ A ^ 2 * e05K * (s / t) * ((1 + ‖a - b‖ / t) ^ 5)⁻¹ := by
  have ht : 0 < t := hs.trans_le hst
  set W := ((1 + ‖a - b‖ / t) ^ 5)⁻¹ with hW
  set G : Plane → ℝ := fun x ↦ (A ^ 2 * s⁻¹ * t⁻¹ * W) * (1 + ‖x - a‖ / s) ^ (-(3:ℝ)) with hG
  have hGi : Integrable G := (e05_scaled_integrable a s hs).const_mul _
  have hbound : ∀ x, ‖f x * conj (h x)‖ ≤ G x := by
    intro x
    rw [norm_mul, Complex.norm_conj]
    have hu : 1 ≤ 1 + ‖x - a‖ / s := by have := norm_nonneg (x - a); have := div_nonneg this hs.le; linarith
    have hv : 1 ≤ 1 + ‖x - b‖ / t := by have := norm_nonneg (x - b); have := div_nonneg this ht.le; linarith
    have hw : 1 ≤ 1 + ‖a - b‖ / t := by have := norm_nonneg (a - b); have := div_nonneg this ht.le; linarith
    have hwuv : 1 + ‖a - b‖ / t ≤ (1 + ‖x - a‖ / s) * (1 + ‖x - b‖ / t) := by
      have htri : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
        calc ‖a - b‖ = ‖(x - b) - (x - a)‖ := by congr 1; abel
          _ ≤ ‖x - b‖ + ‖x - a‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have h1 : ‖x - a‖ / t ≤ ‖x - a‖ / s := div_le_div_of_nonneg_left (norm_nonneg _) hs hst
      have h2 : ‖a - b‖ / t ≤ ‖x - a‖ / t + ‖x - b‖ / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right htri ht.le
      have h3 : 0 ≤ ‖x - a‖ / s * (‖x - b‖ / t) := by positivity
      nlinarith
    have key := e05_pw _ _ _ hu hv hw hwuv
    rw [hG]; simp only
    rw [e05_rpow3 _ (by linarith)]
    have hf' := hf x
    have hh' := hh x
    calc ‖f x‖ * ‖h x‖ ≤ (A * s⁻¹ * ((1 + ‖x - a‖ / s) ^ 40)⁻¹) *
          (A * t⁻¹ * ((1 + ‖x - b‖ / t) ^ 40)⁻¹) :=
          mul_le_mul hf' hh' (norm_nonneg _) (le_trans (norm_nonneg _) hf')
      _ = (A ^ 2 * s⁻¹ * t⁻¹) * (((1 + ‖x - a‖ / s) ^ 40)⁻¹ * ((1 + ‖x - b‖ / t) ^ 40)⁻¹) := by ring
      _ ≤ (A ^ 2 * s⁻¹ * t⁻¹) * (W * ((1 + ‖x - a‖ / s) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  have := norm_integral_le_of_norm_le hGi (Eventually.of_forall hbound)
  unfold coeff
  refine this.trans (le_of_eq ?_)
  rw [hG]; simp only
  rw [integral_const_mul, e05_scaled_integral a s hs]
  field_simp

lemma ecp_d06_fourier2_eq (f : SchwartzMap Plane ℂ) :
    fourier2 (f : Plane → ℂ) = ((𝓕 f : SchwartzMap Plane ℂ) : Plane → ℂ) := by
  ext ξ
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold fourier2
  congr 1
  ext v
  rw [smul_eq_mul, mul_comm]
  congr 1
  unfold character
  congr 3
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

lemma e05_orth (f h : SchwartzMap Plane ℂ)
    (hdis : ∀ ξ, fourier2 f ξ = 0 ∨ fourier2 h ξ = 0) : coeff f h = 0 := by
  have hP := SchwartzMap.integral_inner_fourier_fourier h f
  have e1 : coeff (f : Plane → ℂ) h = ∫ x, inner ℂ (h x) (f x) := by
    unfold coeff
    congr 1
  rw [e1, ← hP]
  have : ∀ ξ, inner ℂ ((𝓕 h) ξ) ((𝓕 f) ξ) = 0 := by
    intro ξ
    rw [RCLike.inner_apply]
    have hf := congrFun (ecp_d06_fourier2_eq f) ξ
    have hh := congrFun (ecp_d06_fourier2_eq h) ξ
    rcases hdis ξ with h0 | h0
    · rw [← hf, h0, zero_mul]
    · rw [← hh, h0, map_zero, mul_zero]
  simp_rw [this]
  simp

lemma e05_cell_ext (I J : Cell) (h1 : I.k = J.k) (h2 : I.index = J.index) (h3 : I.grid = J.grid) :
    I = J := by
  obtain ⟨a, b, c⟩ := I; obtain ⟨a', b', c'⟩ := J
  simp only at h1 h2 h3; rw [h1, h2, h3]

lemma e05_tile_ext (p q : Tile) (h1 : p.I = q.I) (h2 : p.omega = q.omega)
    (h3 : p.coarse = q.coarse) (h4 : p.band = q.band) : p = q := by
  obtain ⟨a, b, c, d⟩ := p; obtain ⟨a', b', c', d'⟩ := q
  simp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]

lemma e05_cell_grid0 (ω : Cell) (h : ω.grid = 0) : ω = Cell.mk ω.k ω.index 0 :=
  e05_cell_ext _ _ rfl rfl h

lemma e05_center_mem_dilate (ω : Cell) : ω.center ∈ ω.dilate 7 := by
  simp only [Cell.dilate, mem_Ico]
  have : 0 < ω.length := pow2_pos _
  constructor <;> linarith

/-! Boundary-layer summation for an arbitrary top cube (a variant of the boundary-layer
sum for square tiles, with weight exponent 2, an arbitrary common grid, and one-sided gaps). -/

def e05bf (x : ℝ) : ℝ := ((1 + x) ^ 2)⁻¹

lemma e05bf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ e05bf x := by
  rw [e05bf]; positivity

lemma e05bf_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : e05bf y ≤ e05bf x := by
  rw [e05bf, e05bf]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

lemma e05bf_le_tel (N : ℕ) : e05bf (N : ℝ) ≤ 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 2) := by
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e : 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 2) = 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    field_simp; ring
  rw [e, e05bf, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma e05b_partial (N : ℕ) : ∑ m ∈ Finset.range N, e05bf (m : ℝ) ≤ 2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := e05bf_le_tel n
    push_cast
    have e : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e]
    linarith

/-- The constant bounding `∑_m (1+m)^{-36}` over any finite set. -/
def e05bSm : ℝ := 2

lemma e05bSm_nonneg : 0 ≤ e05bSm := by norm_num [e05bSm]

lemma e05b_finsum (A : Finset ℕ) : ∑ m ∈ A, e05bf (m : ℝ) ≤ e05bSm := by
  have hsub : A ⊆ Finset.range (A.sup id + 1) := by
    intro m hm
    rw [Finset.mem_range]
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    omega
  calc _ ≤ ∑ m ∈ Finset.range (A.sup id + 1), e05bf (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ e05bf_nonneg (Nat.cast_nonneg _))
    _ ≤ 2 - 2 / (((A.sup id + 1 : ℕ) : ℝ) + 1) := e05b_partial _
    _ ≤ e05bSm := by
      rw [e05bSm]
      have : 0 ≤ 2 / (((A.sup id + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith

/-- One-dimensional containment of half-open intervals. -/
lemma e05b_Ico_subset {a s b L : ℝ} (hs : 0 < s) (h : Ico a (a + s) ⊆ Ico b (b + L)) :
    b ≤ a ∧ a + s ≤ b + L := by
  have ha : a ∈ Ico b (b + L) := h ⟨le_rfl, by linarith⟩
  refine ⟨ha.1, ?_⟩
  by_contra hc
  push Not at hc
  have hm : max a (b + L) ∈ Ico a (a + s) := ⟨le_max_left _ _, max_lt (by linarith) hc⟩
  have := (h hm).2
  linarith [le_max_right a (b + L)]

def e05blg (R S : Cube 2) (i : Fin 2) : ℝ := (S.axis i).left - (R.axis i).left

def e05brg (R S : Cube 2) (i : Fin 2) : ℝ :=
  (R.axis i).left + R.side - ((S.axis i).left + S.side)

def e05bcL (R : Cube 2) (g : Fin 2 → Fin 3) (i : Fin 2) (k : ℤ) : ℝ :=
  (gridSign k : ℝ) * ((g i : ℕ) : ℝ) / 3 - (R.axis i).left / pow2 k

def e05bcR (R : Cube 2) (g : Fin 2 → Fin 3) (i : Fin 2) (k : ℤ) : ℝ :=
  ((R.axis i).left + R.side) / pow2 k - 1 - (gridSign k : ℝ) * ((g i : ℕ) : ℝ) / 3

lemma e05b_axis_left (S : Cube 2) (i : Fin 2) :
    (S.axis i).left = pow2 S.k * ((S.index i : ℝ) + gridSign S.k * ((S.grid i : ℕ) : ℝ) / 3) :=
  Cell.left_eq S.k (S.index i) (S.grid i)

lemma e05b_lform (R S : Cube 2) (g : Fin 2 → Fin 3) (hg : S.grid = g) (i : Fin 2) :
    e05blg R S i / S.side = ((1:ℤ) : ℝ) * (S.index i : ℝ) + e05bcL R g i S.k := by
  have hp := pow2_pos S.k
  rw [e05blg, e05bcL, e05b_axis_left S i, hg]
  simp only [Cube.side]
  field_simp
  push_cast
  ring

lemma e05b_rform (R S : Cube 2) (g : Fin 2 → Fin 3) (hg : S.grid = g) (i : Fin 2) :
    e05brg R S i / S.side = ((-1:ℤ) : ℝ) * (S.index i : ℝ) + e05bcR R g i S.k := by
  have hp := pow2_pos S.k
  rw [e05brg, e05bcR, e05b_axis_left S i, hg]
  simp only [Cube.side]
  field_simp
  push_cast
  ring

lemma e05b_gaps (R S : Cube 2) (hS : S.set ⊆ R.set) (i : Fin 2) :
    0 ≤ e05blg R S i ∧ 0 ≤ e05brg R S i := by
  have h := Cube.axis_subset_of_subset S R hS i
  have hs : 0 < pow2 (S.axis i).k := pow2_pos _
  rw [Cell.set_eq, Cell.set_eq] at h
  have := e05b_Ico_subset hs h
  simp only [e05blg, e05brg, Cube.side, Cube.axis] at this ⊢
  constructor <;> linarith [this.1, this.2]

lemma e05b_k_le (R S : Cube 2) (hS : S.set ⊆ R.set) : S.k ≤ R.k := by
  have h0 := e05b_gaps R S hS 0
  have h1 : 0 ≤ e05blg R S 0 + e05brg R S 0 := by linarith [h0.1, h0.2]
  apply Cube.k_le_of_side_le
  simp only [e05blg, e05brg] at h1
  linarith

lemma e05b_cube_ext (S S' : Cube 2) (i j : Fin 2) (hij : i ≠ j) (hk : S.k = S'.k)
    (hi : S.index i = S'.index i) (hj : S.index j = S'.index j) (hg : S.grid = S'.grid) :
    S = S' := by
  obtain ⟨k, n, g⟩ := S
  obtain ⟨k', n', g'⟩ := S'
  simp only at hk hi hj hg
  subst hk hg
  have : n = n' := by
    funext l
    fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases l <;> simp_all
  subst this; rfl

lemma e05b_floor_toNat_le {x : ℝ} (hx : 0 ≤ x) : ((⌊x⌋.toNat : ℕ) : ℝ) ≤ x := by
  have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have : ((⌊x⌋.toNat : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg h0
  calc ((⌊x⌋.toNat : ℕ) : ℝ) = (((⌊x⌋.toNat : ℕ) : ℤ) : ℝ) := by norm_cast
    _ = (⌊x⌋ : ℝ) := by rw [this]
    _ ≤ x := Int.floor_le x

/-- The generic one-sided boundary-layer sum. -/
lemma e05b_term (R : Cube 2) (Ssq : Finset (Cube 2)) (i j : Fin 2) (hij : i ≠ j) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (G H : Cube 2 → ℝ) (c d : ℤ → ℝ)
    (g : Fin 2 → Fin 3) (hgrid : ∀ S ∈ Ssq, S.grid = g) (hk : ∀ S ∈ Ssq, S.k ≤ R.k)
    (hG0 : ∀ S ∈ Ssq, 0 ≤ G S) (hH0 : ∀ S ∈ Ssq, 0 ≤ H S)
    (hHL : ∀ S ∈ Ssq, H S + S.side ≤ R.side)
    (hGf : ∀ S ∈ Ssq, G S / S.side = (ε : ℝ) * (S.index i : ℝ) + c S.k)
    (hHf : ∀ S ∈ Ssq, H S / S.side = ((1:ℤ) : ℝ) * (S.index j : ℝ) + d S.k) :
    ∑ S ∈ Ssq, S.vol * e05bf (G S / S.side) ≤ 2 * e05bSm * R.vol := by
  set κ : Cube 2 → ℕ × ℕ := fun S ↦ (⌊G S / S.side⌋.toNat, ⌊H S / S.side⌋.toNat) with hκ
  -- floors are affine in the index
  have floorG : ∀ S ∈ Ssq, ⌊G S / S.side⌋ = ε * S.index i + ⌊c S.k⌋ := by
    intro S hS
    rw [hGf S hS, show (ε : ℝ) * (S.index i : ℝ) = ((ε * S.index i : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast_add]
  have floorH : ∀ S ∈ Ssq, ⌊H S / S.side⌋ = 1 * S.index j + ⌊d S.k⌋ := by
    intro S hS
    rw [hHf S hS, show ((1:ℤ) : ℝ) * (S.index j : ℝ) = ((1 * S.index j : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast_add]
  have hS0 : ∀ S ∈ Ssq, 0 < S.side := fun S _ ↦ pow2_pos _
  have hinj : ∀ k : ℤ, Set.InjOn κ (Ssq.filter (fun S ↦ S.k = k) : Set (Cube 2)) := by
    intro k S hS S' hS' he
    simp only [Finset.coe_filter, mem_ofPred_eq] at hS hS'
    simp only [hκ, Prod.mk.injEq] at he
    have a0 := Int.floor_nonneg.mpr (div_nonneg (hG0 S hS.1) (hS0 S hS.1).le)
    have a1 := Int.floor_nonneg.mpr (div_nonneg (hG0 S' hS'.1) (hS0 S' hS'.1).le)
    have b0 := Int.floor_nonneg.mpr (div_nonneg (hH0 S hS.1) (hS0 S hS.1).le)
    have b1 := Int.floor_nonneg.mpr (div_nonneg (hH0 S' hS'.1) (hS0 S' hS'.1).le)
    have e1 : ⌊G S / S.side⌋ = ⌊G S' / S'.side⌋ := by omega
    have e2 : ⌊H S / S.side⌋ = ⌊H S' / S'.side⌋ := by omega
    rw [floorG S hS.1, floorG S' hS'.1, hS.2, hS'.2] at e1
    rw [floorH S hS.1, floorH S' hS'.1, hS.2, hS'.2] at e2
    have hi : S.index i = S'.index i := by
      rcases hε with h | h <;> subst h <;> linarith
    have hj : S.index j = S'.index j := by linarith
    exact e05b_cube_ext S S' i j hij (hS.2.trans hS'.2.symm) hi hj
      ((hgrid S hS.1).trans (hgrid S' hS'.1).symm)
  have hL := pow2_pos R.k
  -- per scale estimate
  have perScale : ∀ k ∈ Ssq.image Cube.k,
      ∑ S ∈ Ssq.filter (fun S ↦ S.k = k), S.vol * e05bf (G S / S.side) ≤
        e05bSm * pow2 R.k * pow2 k := by
    intro k hkmem
    obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp hkmem
    set k := S₀.k with hkdef
    have hkK : k ≤ R.k := hk S₀ hS₀
    set fib := Ssq.filter (fun S ↦ S.k = k) with hfib
    set M : ℕ := 2 ^ (R.k - k).toNat with hM
    have hMr : (M : ℝ) = pow2 R.k / pow2 k := by
      rw [hM]; push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), pow2, pow2,
        zpow_sub₀ (by norm_num)]
    have hpk := pow2_pos k
    set A : Finset ℕ := (fib.image κ).image Prod.fst with hA
    have step1 : ∑ S ∈ fib, S.vol * e05bf (G S / S.side) ≤
        ∑ S ∈ fib, pow2 k ^ 2 * e05bf ((κ S).1 : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      rw [hfib, Finset.mem_filter] at hS
      have hv : S.vol = pow2 k ^ 2 := by rw [Cube.vol, Cube.side, hS.2]
      rw [hv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact e05bf_anti (Nat.cast_nonneg _)
        (e05b_floor_toNat_le (div_nonneg (hG0 S hS.1) (hS0 S hS.1).le))
    have step2 : ∑ S ∈ fib, pow2 k ^ 2 * e05bf ((κ S).1 : ℝ) =
        pow2 k ^ 2 * ∑ p ∈ fib.image κ, e05bf (p.1 : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_image (f := fun p : ℕ × ℕ ↦ e05bf (p.1 : ℝ)) (hinj k)]
    have hsub : fib.image κ ⊆ A ×ˢ Finset.range M := by
      intro p hp
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_product]
      refine ⟨Finset.mem_image.mpr ⟨κ S, hp, rfl⟩, ?_⟩
      rw [hfib, Finset.mem_filter] at hS
      rw [Finset.mem_range]
      have hx := e05b_floor_toNat_le (div_nonneg (hH0 S hS.1) (hS0 S hS.1).le)
      have hlt : H S / S.side < (M : ℝ) := by
        rw [hMr, Cube.side, hS.2, div_lt_div_iff_of_pos_right hpk]
        have := hHL S hS.1
        rw [Cube.side, hS.2] at this
        simp only [Cube.side] at this
        linarith
      exact_mod_cast hx.trans_lt hlt
    have step3 : ∑ p ∈ fib.image κ, e05bf (p.1 : ℝ) ≤ ∑ p ∈ A ×ˢ Finset.range M, e05bf (p.1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ ↦ e05bf_nonneg (Nat.cast_nonneg _))
    have step4 : ∑ p ∈ A ×ˢ Finset.range M, e05bf (p.1 : ℝ) = (M : ℝ) * ∑ m ∈ A, e05bf (m : ℝ) := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      show ∑ _y ∈ Finset.range M, e05bf (m : ℝ) = _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have step5 : ∑ m ∈ A, e05bf (m : ℝ) ≤ e05bSm :=
      e05b_finsum A
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    calc _ ≤ _ := step1
      _ = _ := step2
      _ ≤ pow2 k ^ 2 * ((M : ℝ) * e05bSm) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ _ := step3
          _ = _ := step4
          _ ≤ _ := mul_le_mul_of_nonneg_left step5 hM0
      _ = e05bSm * pow2 R.k * pow2 k := by
        rw [hMr]; field_simp
  rw [← Finset.sum_fiberwise_of_maps_to (g := Cube.k) (t := Ssq.image Cube.k)
    (fun S hS ↦ Finset.mem_image_of_mem _ hS)]
  have hsum := sum_pow2_le_of_le (Ssq.image Cube.k) R.k (by
    intro k hkm
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hkm
    exact hk S hS)
  calc _ ≤ ∑ k ∈ Ssq.image Cube.k, e05bSm * pow2 R.k * pow2 k := Finset.sum_le_sum perScale
    _ = e05bSm * pow2 R.k * ∑ k ∈ Ssq.image Cube.k, pow2 k := by rw [Finset.mul_sum]
    _ ≤ e05bSm * pow2 R.k * (2 * pow2 R.k) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg e05bSm_nonneg hL.le)
    _ = 2 * e05bSm * R.vol := by rw [Cube.vol, Cube.side]; ring

def e05m (R S : Cube 2) : ℝ :=
  min (min (e05blg R S 0) (e05brg R S 0)) (min (e05blg R S 1) (e05brg R S 1))

lemma e05_weight (R S : Cube 2) (hS : S.set ⊆ R.set) :
    e05bf (e05m R S / S.side) ≤
      e05bf (e05blg R S 0 / S.side) + e05bf (e05brg R S 0 / S.side) +
      e05bf (e05blg R S 1 / S.side) + e05bf (e05brg R S 1 / S.side) := by
  have hs : 0 < S.side := pow2_pos _
  have g0 := e05b_gaps R S hS 0
  have g1 := e05b_gaps R S hS 1
  have n1 := e05bf_nonneg (div_nonneg g0.1 hs.le)
  have n2 := e05bf_nonneg (div_nonneg g0.2 hs.le)
  have n3 := e05bf_nonneg (div_nonneg g1.1 hs.le)
  have n4 := e05bf_nonneg (div_nonneg g1.2 hs.le)
  unfold e05m
  rcases min_choice (min (e05blg R S 0) (e05brg R S 0)) (min (e05blg R S 1) (e05brg R S 1))
    with h | h <;> rw [h]
  · rcases min_choice (e05blg R S 0) (e05brg R S 0) with h' | h' <;> rw [h'] <;> linarith
  · rcases min_choice (e05blg R S 1) (e05brg R S 1) with h' | h' <;> rw [h'] <;> linarith

lemma e05_boundary (P : Finset SquareTile) (R : Cube 2) (g : Fin 2 → Fin 3)
    (hPR : ∀ Q ∈ P, Q.square.grid = g ∧ Q.square.set ⊆ R.set)
    (hcard : ∀ S : Cube 2, (P.filter (fun Q ↦ Q.square = S)).card ≤ 7) :
    ∑ Q ∈ P, Q.square.vol * e05bf (e05m R Q.square / Q.square.side) ≤ 56 * e05bSm * R.vol := by
  set Ssq := P.image SquareTile.square with hSsq
  have hmem : ∀ S ∈ Ssq, S.grid = g ∧ S.set ⊆ R.set := by
    intro S hS
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hS
    exact hPR Q hQ
  set W : Cube 2 → ℝ := fun S ↦ S.vol * e05bf (e05m R S / S.side) with hW
  have hW0 : ∀ S ∈ Ssq, 0 ≤ W S := by
    intro S hS
    have : 0 < S.side := pow2_pos _
    have : 0 ≤ S.vol := by rw [Cube.vol]; positivity
    have g0 := e05b_gaps R S (hmem S hS).2 0
    have g1 := e05b_gaps R S (hmem S hS).2 1
    have hm0 : 0 ≤ e05m R S := le_min (le_min g0.1 g0.2) (le_min g1.1 g1.2)
    exact mul_nonneg this (e05bf_nonneg (div_nonneg hm0 (pow2_pos _).le))
  have stepA : ∑ Q ∈ P, W Q.square ≤ 7 * ∑ S ∈ Ssq, W S := by
    rw [Finset.sum_comp, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard S) (hW0 S hS)
  have stepB : ∑ S ∈ Ssq, W S ≤
      ∑ S ∈ Ssq, S.vol * e05bf (e05blg R S 0 / S.side) +
      ∑ S ∈ Ssq, S.vol * e05bf (e05brg R S 0 / S.side) +
      ∑ S ∈ Ssq, S.vol * e05bf (e05blg R S 1 / S.side) +
      ∑ S ∈ Ssq, S.vol * e05bf (e05brg R S 1 / S.side) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hv : 0 ≤ S.vol := by rw [Cube.vol]; exact pow_nonneg (pow2_pos _).le 2
    have := mul_le_mul_of_nonneg_left (e05_weight R S (hmem S hS).2) hv
    simp only [hW]
    linarith
  have hg : ∀ S ∈ Ssq, S.grid = g := fun S hS ↦ (hmem S hS).1
  have hk : ∀ S ∈ Ssq, S.k ≤ R.k := fun S hS ↦ e05b_k_le R S (hmem S hS).2
  have hl0 : ∀ i, ∀ S ∈ Ssq, 0 ≤ e05blg R S i := fun i S hS ↦ (e05b_gaps R S (hmem S hS).2 i).1
  have hr0 : ∀ i, ∀ S ∈ Ssq, 0 ≤ e05brg R S i := fun i S hS ↦ (e05b_gaps R S (hmem S hS).2 i).2
  have hHL : ∀ i, ∀ S ∈ Ssq, e05blg R S i + S.side ≤ R.side := by
    intro i S hS
    have := hr0 i S hS
    simp only [e05blg, e05brg] at this ⊢
    linarith
  have t1 := e05b_term R Ssq 0 1 (by decide) 1 (Or.inl rfl) (e05blg R · 0) (e05blg R · 1)
    (e05bcL R g 0) (e05bcL R g 1) g hg hk (hl0 0) (hl0 1) (hHL 1)
    (fun S hS ↦ e05b_lform R S g (hg S hS) 0) (fun S hS ↦ e05b_lform R S g (hg S hS) 1)
  have t2 := e05b_term R Ssq 0 1 (by decide) (-1) (Or.inr rfl) (e05brg R · 0) (e05blg R · 1)
    (e05bcR R g 0) (e05bcL R g 1) g hg hk (hr0 0) (hl0 1) (hHL 1)
    (fun S hS ↦ e05b_rform R S g (hg S hS) 0) (fun S hS ↦ e05b_lform R S g (hg S hS) 1)
  have t3 := e05b_term R Ssq 1 0 (by decide) 1 (Or.inl rfl) (e05blg R · 1) (e05blg R · 0)
    (e05bcL R g 1) (e05bcL R g 0) g hg hk (hl0 1) (hl0 0) (hHL 0)
    (fun S hS ↦ e05b_lform R S g (hg S hS) 1) (fun S hS ↦ e05b_lform R S g (hg S hS) 0)
  have t4 := e05b_term R Ssq 1 0 (by decide) (-1) (Or.inr rfl) (e05brg R · 1) (e05blg R · 0)
    (e05bcR R g 1) (e05bcL R g 0) g hg hk (hr0 1) (hl0 0) (hHL 0)
    (fun S hS ↦ e05b_rform R S g (hg S hS) 1) (fun S hS ↦ e05b_lform R S g (hg S hS) 0)
  have hgoal : ∑ Q ∈ P, Q.square.vol * e05bf (e05m R Q.square / Q.square.side) =
      ∑ Q ∈ P, W Q.square := rfl
  rw [hgoal]
  have := e05bSm_nonneg
  have hRv : 0 < R.vol := by rw [Cube.vol]; exact pow_pos (pow2_pos _) 2
  calc _ ≤ 7 * ∑ S ∈ Ssq, W S := stepA
    _ ≤ 7 * (8 * e05bSm * R.vol) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    _ = 56 * e05bSm * R.vol := by ring

lemma ecp_v02_set_eq {d : ℕ} (Q : Cube d) :
    Q.set = (WithLp.ofLp : X d → (Fin d → ℝ)) ⁻¹'
      (Set.pi univ fun i => Ico (Q.axis i).left ((Q.axis i).left + Q.side)) := by
  ext x
  simp only [Cube.set, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma ecp_v02_measurableSet {d : ℕ} (Q : Cube d) : MeasurableSet Q.set := by
  rw [ecp_v02_set_eq]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

lemma ecp_v02_volume {d : ℕ} (Q : Cube d) : volume Q.set = ENNReal.ofReal Q.vol := by
  rw [ecp_v02_set_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Cube.vol, ENNReal.ofReal_pow (show 0 ≤ Q.side from (pow2_pos _).le)]

lemma e05_norm_le_two (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  have h := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs] at h
  have h0 : 0 ≤ ‖x‖ := norm_nonneg _
  have : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [h]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num)).mp this

lemma e05_coord_le (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

lemma e05_center_coord (S : Cube 2) (i : Fin 2) : S.center i = (S.axis i).center := rfl

lemma e05_mem_near_center (S : Cube 2) (y : Plane) (hy : y ∈ S.set) : ‖y - S.center‖ ≤ S.side := by
  have hc : ∀ i, |y i - S.center i| ≤ S.side / 2 := by
    intro i
    have := hy i
    rw [e05_center_coord]
    simp only [Cell.set, Cell.center, mem_Ico] at this ⊢
    have hl : (S.axis i).length = S.side := rfl
    rw [hl] at this ⊢
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have := e05_norm_le_two (y - S.center)
  simp only [PiLp.sub_apply] at this
  linarith [hc 0, hc 1]

/-- Outside the top cube, the distance to the center of an inner cube is at least the gap. -/
lemma e05_gap_dist (R S : Cube 2) (hS : S.set ⊆ R.set) (y : Plane) (hy : y ∉ R.set) :
    e05m R S ≤ ‖y - S.center‖ := by
  simp only [Cube.set, Set.mem_ofPred_eq, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  have hco := e05_coord_le (y - S.center) i
  simp only [PiLp.sub_apply] at hco
  have g := e05b_gaps R S hS i
  have hs : 0 < S.side := pow2_pos _
  have hmi : e05m R S ≤ e05blg R S i ∧ e05m R S ≤ e05brg R S i := by
    unfold e05m
    fin_cases i
    · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [e05_center_coord] at hco
  simp only [Cell.set, mem_Ico, not_and_or, not_le, not_lt] at hi
  have hl : (S.axis i).length = S.side := rfl
  have hR : (R.axis i).length = R.side := rfl
  simp only [Cell.center, hl] at hco
  simp only [hR] at hi
  simp only [e05blg, e05brg] at hmi
  rcases hi with h | h
  · have : (S.axis i).left + S.side / 2 - y i ≤ |y i - ((S.axis i).left + S.side / 2)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [hmi.1]
  · have : y i - ((S.axis i).left + S.side / 2) ≤ |y i - ((S.axis i).left + S.side / 2)| :=
      le_abs_self _
    linarith [hmi.2]

/-- Disjoint small cubes outside a top cube: integral comparison. -/
lemma e05_outside_sum {ι : Type*} (t : Finset ι) (sq : ι → Cube 2) (R : Cube 2) (a : Plane)
    (s m : ℝ) (hs : 0 < s) (hm : 0 ≤ m) (ha : ∀ y ∉ R.set, m ≤ ‖y - a‖)
    (hdisj : Set.Pairwise (↑t) (Function.onFun Disjoint (fun i ↦ (sq i).set)))
    (hout : ∀ i ∈ t, Disjoint (sq i).set R.set) (hside : ∀ i ∈ t, (sq i).side ≤ s) :
    ∑ i ∈ t, (sq i).vol * ((1 + ‖(sq i).center - a‖ / s) ^ 5)⁻¹ ≤
      32 * e05K * s ^ 2 * e05bf (m / s) := by
  set H : Plane → ℝ := fun y ↦ (32 * e05bf (m / s)) * (1 + ‖y - a‖ / s) ^ (-(3:ℝ)) with hH
  have hHi : Integrable H := (e05_scaled_integrable a s hs).const_mul _
  have hH0 : ∀ y, 0 ≤ H y := fun y ↦ by
    have := e05bf_nonneg (div_nonneg hm hs.le)
    simp only [hH]; positivity
  have step1 : ∀ i ∈ t, (sq i).vol * ((1 + ‖(sq i).center - a‖ / s) ^ 5)⁻¹ ≤
      ∫ y in (sq i).set, H y := by
    intro i hi
    have hvol : (sq i).vol * ((1 + ‖(sq i).center - a‖ / s) ^ 5)⁻¹ =
        ∫ y in (sq i).set, ((1 + ‖(sq i).center - a‖ / s) ^ 5)⁻¹ := by
      rw [setIntegral_const, Measure.real, ecp_v02_volume, ENNReal.toReal_ofReal, smul_eq_mul]
      rw [Cube.vol]; positivity
    rw [hvol]
    have hfin : volume (sq i).set ≠ ⊤ := by rw [ecp_v02_volume]; exact ENNReal.ofReal_ne_top
    apply setIntegral_mono_on (integrableOn_const hfin) hHi.integrableOn (ecp_v02_measurableSet _)
    intro y hy
    have hyR : y ∉ R.set := fun h ↦ Set.disjoint_left.mp (hout i hi) hy h
    have hmy := ha y hyR
    have hnear := e05_mem_near_center (sq i) y hy
    have hsi := hside i hi
    set u := ‖y - a‖ / s with hu
    set v := ‖(sq i).center - a‖ / s with hv
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have huv : 1 + u ≤ 2 * (1 + v) := by
      have htri : ‖y - a‖ ≤ ‖y - (sq i).center‖ + ‖(sq i).center - a‖ := by
        calc ‖y - a‖ = ‖(y - (sq i).center) + ((sq i).center - a)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have : ‖y - a‖ / s ≤ 1 + ‖(sq i).center - a‖ / s := by
        rw [div_le_iff₀ hs, add_mul, one_mul, div_mul_cancel₀ _ hs.ne']; linarith
      linarith
    have hmu : m / s ≤ u := div_le_div_of_nonneg_right hmy hs.le
    simp only [hH]
    rw [e05_rpow3 _ (by linarith), ← hu, e05bf]
    -- ((1+v)^5)⁻¹ ≤ 32 * ((1+m/s)^2)⁻¹ * ((1+u)^3)⁻¹
    have h1 : (1 + u) ^ 5 ≤ 32 * (1 + v) ^ 5 := by
      have := pow_le_pow_left₀ (by linarith) huv 5
      calc (1 + u) ^ 5 ≤ (2 * (1 + v)) ^ 5 := this
        _ = 32 * (1 + v) ^ 5 := by ring
    have h2 : (1 + m / s) ^ 2 ≤ (1 + u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [show 32 * ((1 + m / s) ^ 2)⁻¹ * ((1 + u) ^ 3)⁻¹ =
      32 / ((1 + m / s) ^ 2 * (1 + u) ^ 3) by field_simp]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (1 + m / s) ^ 2 * (1 + u) ^ 3 ≤ (1 + u) ^ 5 := by
      calc (1 + m / s) ^ 2 * (1 + u) ^ 3 ≤ (1 + u) ^ 2 * (1 + u) ^ 3 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 + u) ^ 5 := by ring
    linarith
  calc _ ≤ ∑ i ∈ t, ∫ y in (sq i).set, H y := Finset.sum_le_sum step1
    _ = ∫ y in ⋃ i ∈ t, (sq i).set, H y :=
        (integral_biUnion_finset t (fun i _ ↦ ecp_v02_measurableSet _) hdisj
          (fun i _ ↦ hHi.integrableOn)).symm
    _ ≤ ∫ y, H y := setIntegral_le_integral hHi (Eventually.of_forall hH0)
    _ = 32 * e05K * s ^ 2 * e05bf (m / s) := by
        simp only [hH]
        rw [integral_const_mul, e05_scaled_integral a s hs]; ring

lemma e05_int_sum_half (B : Finset ℤ) (hB : (∀ m ∈ B, 0 ≤ m) ∨ (∀ m ∈ B, m < 0)) :
    ∑ m ∈ B, e05bf (|(m : ℝ)|) ≤ e05bSm := by
  have hinj : Set.InjOn Int.natAbs (B : Set ℤ) := by
    intro x hx y hy he
    simp only [Finset.mem_coe] at hx hy
    rcases hB with h | h
    · have := h x hx; have := h y hy; omega
    · have := h x hx; have := h y hy; omega
  have e : ∀ m : ℤ, e05bf (|(m : ℝ)|) = e05bf ((m.natAbs : ℕ) : ℝ) := by
    intro m; rw [Nat.cast_natAbs, Int.cast_abs]
  simp_rw [e]
  rw [← Finset.sum_image (f := fun n : ℕ ↦ e05bf (n : ℝ)) hinj]
  exact e05b_finsum _

lemma e05_int_sum (A : Finset ℤ) : ∑ m ∈ A, e05bf (|(m : ℝ)|) ≤ 2 * e05bSm := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun m ↦ 0 ≤ m)]
  have h1 := e05_int_sum_half (A.filter (fun m ↦ 0 ≤ m)) (Or.inl (fun m hm ↦ (Finset.mem_filter.mp hm).2))
  have h2 := e05_int_sum_half (A.filter (fun m ↦ ¬ 0 ≤ m))
    (Or.inr (fun m hm ↦ by have := (Finset.mem_filter.mp hm).2; omega))
  linarith

lemma e05_center_diff (S S' : Cube 2) (hk : S.k = S'.k) (hg : S.grid = S'.grid) (i : Fin 2) :
    S'.center i - S.center i = S.side * ((S'.index i : ℝ) - S.index i) := by
  rw [e05_center_coord, e05_center_coord]
  simp only [Cell.center, Cell.length, Cube.axis]
  rw [Cell.left_eq, Cell.left_eq, ← hk, ← hg]
  simp only [Cube.side]
  ring

lemma e05_cube_ext' (S S' : Cube 2) (hk : S.k = S'.k) (h0 : S.index 0 = S'.index 0)
    (h1 : S.index 1 = S'.index 1) (hg : S.grid = S'.grid) : S = S' := by
  obtain ⟨k, n, g⟩ := S
  obtain ⟨k', n', g'⟩ := S'
  simp only at hk h0 h1 hg
  subst hk hg
  have : n = n' := by funext l; fin_cases l <;> simp_all
  subst this; rfl

lemma e05_l2Sq_nonneg (f : Plane → ℂ) : 0 ≤ l2Sq f := integral_nonneg (fun x ↦ by positivity)

/-- The Hilbert-space core of the Bessel argument. -/
lemma e05_cs {ι : Type*} (T : Finset ι) (ψ : ι → SchwartzMap Plane ℂ) (g : Plane → ℂ)
    (hg : MemLp g 2 volume) :
    (∑ i ∈ T, ‖coeff g (ψ i)‖ ^ 2) ^ 2 ≤
      l2Sq g * ∑ i ∈ T, ∑ j ∈ T, ‖coeff g (ψ i)‖ * ‖coeff g (ψ j)‖ * ‖coeff (ψ i) (ψ j)‖ := by
  set c : ι → ℂ := fun i ↦ coeff g (ψ i) with hc
  set v : Plane → ℂ := fun x ↦ ∑ i ∈ T, c i * ψ i x with hv
  have hψ2 : ∀ i, MemLp (ψ i : Plane → ℂ) 2 volume := fun i ↦ (ψ i).memLp 2
  have hv2 : MemLp v 2 volume := memLp_finsetSum T (fun i _ ↦ (hψ2 i).const_mul (c i))
  set A0 := ∑ i ∈ T, ‖c i‖ ^ 2 with hA0
  -- (a) the coefficient of g against v is A0
  have ha : coeff g v = (A0 : ℂ) := by
    unfold coeff
    have e : ∀ x, g x * conj (v x) = ∑ i ∈ T, conj (c i) * (g x * conj (ψ i x)) := by
      intro x
      simp only [hv, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [e]
    rw [integral_finsetSum]
    · have : ∀ i ∈ T, ∫ x, conj (c i) * (g x * conj (ψ i x)) = (‖c i‖ ^ 2 : ℝ) := by
        intro i _
        rw [integral_const_mul]
        have : ∫ x, g x * conj (ψ i x) = c i := rfl
        rw [this, Complex.conj_mul']; push_cast; ring
      rw [Finset.sum_congr rfl this, hA0]; push_cast; rfl
    · intro i _
      exact (hg.integrable_mul (hψ2 i).star).const_mul _
  -- (b) Cauchy-Schwarz
  have hb : ‖coeff g v‖ ≤ Real.sqrt (l2Sq g) * Real.sqrt (l2Sq v) := by
    unfold coeff
    have h1 : ‖∫ x, g x * conj (v x)‖ ≤ ∫ x, ‖g x‖ * ‖v x‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext x; rw [norm_mul, Complex.norm_conj]
    have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
      (f := g) (g := v) (by simpa using hg) (by simpa using hv2)
    refine h1.trans (h2.trans (le_of_eq ?_))
    unfold l2Sq
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simp_rw [show ∀ x : Plane, ‖g x‖ ^ (2:ℝ) = ‖g x‖ ^ (2:ℕ) from fun x ↦ by norm_cast,
      show ∀ x : Plane, ‖v x‖ ^ (2:ℝ) = ‖v x‖ ^ (2:ℕ) from fun x ↦ by norm_cast]
  -- (c) expansion of the norm of v
  have hc' : l2Sq v ≤ ∑ i ∈ T, ∑ j ∈ T, ‖c i‖ * ‖c j‖ * ‖coeff (ψ i) (ψ j)‖ := by
    have hint : ∀ i j, Integrable (fun x ↦ ψ i x * conj (ψ j x)) volume := fun i j ↦
      (hψ2 i).integrable_mul (hψ2 j).star
    have hexp : ((l2Sq v : ℝ) : ℂ) =
        ∑ i ∈ T, ∑ j ∈ T, c i * conj (c j) * coeff (ψ i) (ψ j) := by
      unfold l2Sq
      rw [← integral_complex_ofReal]
      have e : ∀ x, ((‖v x‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ T, ∑ j ∈ T, c i * conj (c j) * (ψ i x * conj (ψ j x)) := by
        intro x
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [hv, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [e]
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _
        (fun j _ ↦ (hint i j).const_mul _))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ (hint i j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; rfl
    have : l2Sq v = ‖((l2Sq v : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (e05_l2Sq_nonneg v)]
    rw [this, hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have hA0n : 0 ≤ A0 := Finset.sum_nonneg fun i _ ↦ by positivity
  have hAeq : A0 = ‖coeff g v‖ := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0n]
  have hgl := e05_l2Sq_nonneg g
  have hvl := e05_l2Sq_nonneg v
  have key : A0 ^ 2 ≤ l2Sq g * l2Sq v := by
    have h := hb; rw [← hAeq] at h
    have := pow_le_pow_left₀ hA0n h 2
    rw [mul_pow, Real.sq_sqrt hgl, Real.sq_sqrt hvl] at this
    exact this
  exact key.trans (mul_le_mul_of_nonneg_left hc' hgl)

lemma e05_coeff_symm (f h : Plane → ℂ) : ‖coeff f h‖ = ‖coeff h f‖ := by
  unfold coeff
  have : ∫ x, h x * conj (f x) = conj (∫ x, f x * conj (h x)) := by
    rw [← integral_conj]; congr 1; ext x; simp [mul_comm]
  rw [this, Complex.norm_conj]

lemma e05_sq_disj (S S' : Cube 2) (hk : S.k = S'.k) (hg : S.grid = S'.grid) (hne : S ≠ S') :
    Disjoint S.set S'.set := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  have hi : ∀ i, S.index i = S'.index i := by
    intro i
    have a := hx i
    have b := hx' i
    have ea : S.axis i = Cell.mk S.k (S.index i) (S.grid i) := rfl
    have eb : S'.axis i = Cell.mk S.k (S'.index i) (S.grid i) := by
      simp only [Cube.axis, hk, hg]
    rw [ea] at a; rw [eb] at b
    exact Cell.index_unique _ _ _ _ _ a b
  exact e05_cube_ext' _ _ hk (hi 0) (hi 1) hg

lemma e05_side_le (Q Q' : SquareTile) (h : Q.vertical.I.k ≤ Q'.vertical.I.k) :
    Q.square.side ≤ Q'.square.side := by
  simp only [Cube.side, SquareTile.square, pow2]
  exact zpow_le_zpow_right₀ (by norm_num) h

lemma e05_mem_two (F : SquareForest) (Q : SquareTile) :
    Q ∈ F.twoMembers ↔ ∃ j, Q ∈ squareTwo (F.tiles j) (F.top j) := by
  simp [SquareForest.twoMembers, Finset.mem_biUnion]

lemma e05_two_sub (F : SquareForest) (j : Fin F.n) :
    squareTwo (F.tiles j) (F.top j) ⊆ F.members := by
  intro Q hQ
  simp only [squareTwo, Finset.mem_filter] at hQ
  simp only [SquareForest.members, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_univ _, hQ.1⟩

lemma e05_sqrt_vol (Q : SquareTile) : Real.sqrt Q.square.vol = Q.square.side := by
  rw [Cube.vol, Real.sqrt_sq (show (0:ℝ) ≤ Q.square.side from (pow2_pos _).le)]

/-! ### One energy level: greedy least-frequency selection with full removal -/
/-- Two-tree energy of a candidate top. -/
def e06en (w : SquareTile → ℝ) (S : Finset SquareTile) (t : SquareTop) : ℝ :=
  ∑ Q ∈ S.filter (fun Q ↦ Q.square.set ⊆ t.R.set ∧ t.freq ∈ Q.vertical.omega.dilate 7), w Q

def e06elig (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile) :
    Finset SquareTop :=
  Cand.filter (fun t ↦ thr * t.R.vol < e06en w S t)

def e06default : SquareTop := ⟨⟨0, fun _ ↦ 0, fun _ ↦ 0⟩, 0⟩

def e06tree (S : Finset SquareTile) (t : SquareTop) : Finset SquareTile :=
  S.filter (fun Q ↦ Q.square.set ⊆ t.R.set ∧ t.freq ∈ Q.vertical.coarse.set)

section greedy
variable (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile)

lemma e06en_mono {S S' : Finset SquareTile} (hw : ∀ Q, 0 ≤ w Q) (h : S ⊆ S') (t : SquareTop) :
    e06en w S t ≤ e06en w S' t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h) (fun Q _ _ ↦ hw Q)

lemma e06tree_nonempty (hthr : 0 ≤ thr)
    (h7 : ∀ Q ∈ S, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set)
    (S' : Finset SquareTile) (hS' : S' ⊆ S) (t : SquareTop) (ht : t ∈ e06elig w thr Cand S') :
    (e06tree S' t).Nonempty := by
  simp only [e06elig, Finset.mem_filter] at ht
  have hv : 0 ≤ t.R.vol := by rw [Cube.vol]; exact pow_nonneg (pow2_pos _).le 2
  have hpos : 0 < e06en w S' t := lt_of_le_of_lt (mul_nonneg hthr hv) ht.2
  unfold e06en at hpos
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  rw [Finset.mem_filter] at hQ
  exact ⟨Q, Finset.mem_filter.mpr ⟨hQ.1, hQ.2.1, h7 Q (hS' hQ.1) hQ.2.2⟩⟩

end greedy

section level
variable (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile)
variable (hw : ∀ Q, 0 ≤ w Q) (hthr : 0 ≤ thr)
  (h7 : ∀ Q ∈ S, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set)
include hw hthr h7

end level

/-- The cube of scale `k` in the grid of `Q` containing the lower-left corner of `Q`. -/
def e06anc (Q : SquareTile) (k : ℤ) : Cube 2 :=
  ⟨k, fun i ↦ ⌊(Q.square.axis i).left / pow2 k - gridSign k * ((Q.square.grid i : ℕ) : ℝ) / 3⌋,
    Q.square.grid⟩

lemma e06anc_corner (Q : SquareTile) (k : ℤ) :
    (WithLp.toLp 2 (fun i ↦ (Q.square.axis i).left) : Plane) ∈ (e06anc Q k).set := by
  intro i
  have e : (e06anc Q k).axis i = Cell.mk k ⌊(Q.square.axis i).left / pow2 k -
      gridSign k * ((Q.square.grid i : ℕ) : ℝ) / 3⌋ (Q.square.grid i) := rfl
  rw [e, Cell.mem_set_iff]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma e06anc_sub (Q : SquareTile) (k : ℤ) (hk : Q.square.k ≤ k) :
    Q.square.set ⊆ (e06anc Q k).set :=
  e02_cube_subset _ _ rfl hk _ (Cube.corner_mem _) (e06anc_corner Q k)

def e06left (Q : SquareTile) : ℝ := Q.vertical.omega.center - 7 * Q.vertical.omega.length / 2

lemma e06left_mem (Q : SquareTile) : e06left Q ∈ Q.vertical.omega.dilate 7 := by
  simp only [e06left, Cell.dilate, mem_Ico]
  have := pow2_pos Q.vertical.omega.k
  simp only [Cell.length] at *
  constructor <;> linarith

def e06Lefts (P : Finset SquareTile) : Finset ℝ := P.image e06left

def e06cubes (P : Finset SquareTile) (K : ℤ) : Finset (Cube 2) :=
  (P ×ˢ Finset.Icc 0 K).image (fun p ↦ e06anc p.1 p.2)

def e06cand (P : Finset SquareTile) (K : ℤ) : Finset SquareTop :=
  (e06cubes P K ×ˢ e06Lefts P).image (fun p ↦ (⟨p.1, p.2⟩ : SquareTop))

lemma e06cand_mem (P : Finset SquareTile) (K : ℤ) (Q Q' : SquareTile) (hQ : Q ∈ P) (hQ' : Q' ∈ P)
    (k : ℤ) (hk0 : 0 ≤ k) (hkK : k ≤ K) :
    (⟨e06anc Q k, e06left Q'⟩ : SquareTop) ∈ e06cand P K := by
  unfold e06cand
  rw [Finset.mem_image]
  refine ⟨(e06anc Q k, e06left Q'), ?_, rfl⟩
  rw [Finset.mem_product]
  exact ⟨Finset.mem_image.mpr ⟨(Q, k), Finset.mem_product.mpr ⟨hQ, Finset.mem_Icc.mpr ⟨hk0, hkK⟩⟩,
    rfl⟩, Finset.mem_image_of_mem _ hQ'⟩

/-- At most four same-scale ancestor cubes meet a cube. -/
lemma e06_card4 (R : Cube 2) (X : Finset SquareTile) (gr : Fin 2 → Fin 3)
    (hX : ∀ Q ∈ X, Q.square.set ⊆ R.set ∧ Q.square.grid = gr) :
    (X.image (fun Q ↦ e06anc Q R.k)).card ≤ 4 := by
  set L := pow2 R.k with hL
  have hLp : 0 < L := pow2_pos _
  set θ : Fin 2 → ℝ := fun i ↦ gridSign R.k * ((gr i : ℕ) : ℝ) / 3 with hθ
  set N : Fin 2 → ℤ := fun i ↦ ⌊(R.axis i).left / L - θ i⌋ with hN
  have hidx : ∀ Q ∈ X, ∀ i, (e06anc Q R.k).index i ∈ Finset.Icc (N i) (N i + 1) := by
    intro Q hQ i
    obtain ⟨hsub, hg⟩ := hX Q hQ
    have hc := hsub (Cube.corner_mem Q.square) i
    simp only [Cell.set, mem_Ico] at hc
    have hRl : (R.axis i).length = L := rfl
    rw [hRl] at hc
    simp only [e06anc, hg]
    set x := (Q.square.axis i).left
    have h1 : (R.axis i).left / L - θ i ≤ x / L - θ i := by
      have := div_le_div_of_nonneg_right hc.1 hLp.le; linarith
    have h2 : x / L - θ i < (R.axis i).left / L - θ i + 1 := by
      have : x / L < ((R.axis i).left + L) / L := div_lt_div_of_pos_right hc.2 hLp
      rw [add_div, div_self hLp.ne'] at this; linarith
    rw [Finset.mem_Icc]
    constructor
    · exact Int.floor_mono h1
    · have := Int.floor_mono h2.le
      rw [Int.floor_add_one] at this
      have hlt : ⌊x / L - θ i⌋ ≤ ⌊(R.axis i).left / L - θ i⌋ + 1 := this
      exact hlt
  set Y := X.image (fun Q ↦ e06anc Q R.k)
  have hinj : Set.InjOn (fun A : Cube 2 ↦ (A.index 0, A.index 1)) (Y : Set (Cube 2)) := by
    intro A hA B hB he
    simp only [Finset.mem_coe, Y, Finset.mem_image] at hA hB
    obtain ⟨Q, hQ, rfl⟩ := hA
    obtain ⟨Q', hQ', rfl⟩ := hB
    simp only [Prod.mk.injEq] at he
    exact e05_cube_ext' _ _ rfl he.1 he.2 (by
      simp only [e06anc]; rw [(hX Q hQ).2, (hX Q' hQ').2])
  have hmaps : ∀ A ∈ Y, (fun A : Cube 2 ↦ (A.index 0, A.index 1)) A ∈
      Finset.Icc (N 0) (N 0 + 1) ×ˢ Finset.Icc (N 1) (N 1 + 1) := by
    intro A hA
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_product.mpr ⟨hidx Q hQ 0, hidx Q hQ 1⟩
  calc Y.card ≤ (Finset.Icc (N 0) (N 0 + 1) ×ˢ Finset.Icc (N 1) (N 1 + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 4 := by
        rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
        have h0 : N 0 + 1 + 1 - N 0 = 2 := by ring
        have h1 : N 1 + 1 + 1 - N 1 = 2 := by ring
        rw [h0, h1]; rfl

/-! ### The dyadic sequence of energy levels -/

def e06thr (j : ℤ) : ℝ := pow2 j ^ 2 / 16

lemma e06thr_nonneg (j : ℤ) : 0 ≤ e06thr j := by unfold e06thr; positivity

lemma e06thr_succ (j : ℤ) : e06thr (j + 1) = (pow2 j / 2) ^ 2 := by
  unfold e06thr pow2
  rw [zpow_add_one₀ (by norm_num)]; ring

lemma e06thr_mono {i j : ℤ} (h : i ≤ j) : e06thr i ≤ e06thr j := by
  unfold e06thr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (pow2_pos _).le
  unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) h

section levels
variable (w : SquareTile → ℝ) (Cand : Finset SquareTop) (J0 : ℤ) (P : Finset SquareTile)
  (hw : ∀ Q, 0 ≤ w Q) (h7 : ∀ Q ∈ P, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set)

include hw h7

end levels

lemma e06_a_w (g : Plane → ℂ) (ψ : SquareTile → SchwartzMap Plane ℂ) (Q : SquareTile) :
    ‖squareCoeff g ψ Q‖ ^ 2 * Q.square.vol = ‖coeff g (ψ Q)‖ ^ 2 := by
  have hs : 0 < Q.square.side := pow2_pos _
  unfold squareCoeff
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Cube.vol]
  field_simp

lemma e06_pow2_ge_one {k : ℤ} (hk : 0 ≤ k) : 1 ≤ pow2 k := by
  unfold pow2; exact one_le_zpow₀ (by norm_num) hk

lemma e06_cand_vol (P : Finset SquareTile) (K : ℤ) (t : SquareTop) (ht : t ∈ e06cand P K) :
    1 ≤ t.R.vol := by
  unfold e06cand at ht
  obtain ⟨⟨A, l⟩, hp, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_product] at hp
  obtain ⟨⟨Q', k⟩, hq, hA⟩ := Finset.mem_image.mp hp.1
  simp only at hA
  subst hA
  have hk := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1
  show 1 ≤ pow2 k ^ 2
  have := e06_pow2_ge_one hk
  nlinarith

lemma e06_pow2_nat (n : ℕ) : pow2 (n : ℤ) = 2 ^ n := by
  unfold pow2; rw [zpow_natCast]

lemma e06_pow2_mono {i j : ℤ} (h : i ≤ j) : pow2 i ≤ pow2 j := by
  unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) h

lemma e06_J0 (T0 : ℝ) : ∃ J0 : ℤ, 0 ≤ J0 ∧ T0 ≤ e06thr (J0 + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 * T0) (one_lt_two : (1:ℝ) < 2)
  refine ⟨n, by positivity, ?_⟩
  have h1 : (2:ℝ) ^ n ≤ pow2 ((n : ℤ) + 1) := by
    rw [← e06_pow2_nat]; exact e06_pow2_mono (by omega)
  have h2 : 1 ≤ pow2 ((n : ℤ) + 1) := e06_pow2_ge_one (by omega)
  unfold e06thr
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

lemma e06_J1 (P : Finset SquareTile) (w : SquareTile → ℝ) (hw : ∀ Q, 0 ≤ w Q) (J0 : ℤ) :
    ∃ J1 : ℤ, J1 ≤ J0 ∧ ∀ Q ∈ P, w Q ≠ 0 → e06thr J1 * Q.square.vol < w Q := by
  by_cases hne : (P.filter (fun Q ↦ w Q ≠ 0)).Nonempty
  · obtain ⟨Q0, hQ0, hmin⟩ := Finset.exists_min_image _ (fun Q ↦ w Q / Q.square.vol) hne
    have hv : ∀ Q : SquareTile, 0 < Q.square.vol := fun Q ↦ by
      rw [Cube.vol]; exact pow_pos (pow2_pos _) 2
    have hm : 0 < w Q0 / Q0.square.vol := by
      have := (Finset.mem_filter.mp hQ0).2
      exact div_pos (lt_of_le_of_ne (hw Q0) (Ne.symm this)) (hv Q0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm (by norm_num : (1/2:ℝ) < 1)
    refine ⟨min J0 (-(n:ℤ)), min_le_left _ _, ?_⟩
    intro Q hQ hwQ
    have hp : pow2 (-(n:ℤ)) = (1/2) ^ n := by
      unfold pow2; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have h1 : e06thr (min J0 (-(n:ℤ))) ≤ e06thr (-(n:ℤ)) := e06thr_mono (min_le_right _ _)
    have h2 : e06thr (-(n:ℤ)) ≤ (1/2) ^ n := by
      unfold e06thr; rw [hp]
      have a : (0:ℝ) ≤ (1/2) ^ n := by positivity
      have b : ((1:ℝ)/2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have h3 := hmin Q (Finset.mem_filter.mpr ⟨hQ, hwQ⟩)
    have h4 : e06thr (min J0 (-(n:ℤ))) < w Q / Q.square.vol := by linarith
    rwa [lt_div_iff₀ (hv Q)] at h4
  · refine ⟨J0, le_rfl, fun Q hQ hwQ ↦ ?_⟩
    exact absurd ⟨Q, Finset.mem_filter.mpr ⟨hQ, hwQ⟩⟩ hne

lemma e06_K (P : Finset SquareTile) (T0 τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℤ, 0 ≤ K ∧ (∀ Q ∈ P, Q.square.k ≤ K) ∧ T0 ≤ 4 * τ * pow2 K ^ 2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T0 / (4 * τ)) (one_lt_two : (1:ℝ) < 2)
  set Sk := ∑ Q ∈ P, |Q.square.k| with hS
  have hS0 : 0 ≤ Sk := Finset.sum_nonneg fun Q _ ↦ abs_nonneg _
  refine ⟨n + Sk, by positivity, ?_, ?_⟩
  · intro Q hQ
    have : |Q.square.k| ≤ Sk :=
      Finset.single_le_sum (f := fun Q ↦ |Q.square.k|) (fun Q _ ↦ abs_nonneg _) hQ
    have := le_abs_self Q.square.k
    omega
  · have h1 : (2:ℝ) ^ n ≤ pow2 ((n:ℤ) + Sk) := by
      rw [← e06_pow2_nat]; exact e06_pow2_mono (by omega)
    have h2 : 1 ≤ pow2 ((n:ℤ) + Sk) := e06_pow2_ge_one (by omega)
    rw [div_lt_iff₀ (by positivity)] at hn
    have h3 : pow2 ((n:ℤ) + Sk) ≤ pow2 ((n:ℤ) + Sk) ^ 2 := by nlinarith
    have h4 : (2:ℝ) ^ n * (4 * τ) ≤ pow2 ((n:ℤ) + Sk) ^ 2 * (4 * τ) :=
      mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
    linarith

lemma e06_empty_members : (⟨0, Fin.elim0, Fin.elim0⟩ : SquareForest).members = ∅ := by
  simp [SquareForest.members]

lemma e06_empty_two : (⟨0, Fin.elim0, Fin.elim0⟩ : SquareForest).twoMembers = ∅ := by
  simp [SquareForest.twoMembers]

lemma e06_empty_cost : (⟨0, Fin.elim0, Fin.elim0⟩ : SquareForest).cost = 0 := by
  simp [SquareForest.cost]

lemma e06_two_sub_members (F : SquareForest) : F.twoMembers ⊆ F.members := by
  intro Q hQ
  simp only [SquareForest.twoMembers, SquareForest.members, Finset.mem_biUnion] at hQ ⊢
  obtain ⟨i, hi, hQ⟩ := hQ
  exact ⟨i, hi, (Finset.mem_filter.mp hQ).1⟩

lemma e06_inv_half (x : ℝ) (hx : 0 < x) : (x / 2) ^ (-2:ℤ) = 4 * x ^ (-2:ℤ) := by
  rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp
  ring

lemma e07_rpow2 (u : ℝ) (hu : 0 ≤ u) : u ^ (-(2:ℝ)) = (u ^ 2)⁻¹ := by
  rw [Real.rpow_neg hu]; norm_cast

lemma e07_K_nonneg : 0 ≤ e03K := integral_nonneg (fun z ↦ by positivity)

/-- One-dimensional correlation of packets with decay. -/
lemma e07_corr (A s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (a b : ℝ) (f h : ℝ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ A * (Real.sqrt s)⁻¹ * ((1 + |x - a| / s) ^ 40)⁻¹)
    (hh : ∀ x, ‖h x‖ ≤ A * (Real.sqrt t)⁻¹ * ((1 + |x - b| / t) ^ 40)⁻¹) :
    ‖coeff f h‖ ≤ A ^ 2 * e03K * (Real.sqrt s / Real.sqrt t) * ((1 + |a - b| / t) ^ 5)⁻¹ := by
  have ht : 0 < t := hs.trans_le hst
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hst' : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set W := ((1 + |a - b| / t) ^ 5)⁻¹ with hW
  set G : ℝ → ℝ := fun x ↦ (A ^ 2 * (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹ * W) *
    (1 + |x - a| / s) ^ (-(2:ℝ)) with hG
  have hGi : Integrable G := (e03_scaled_integrable a s hs).const_mul _
  have hbound : ∀ x, ‖f x * conj (h x)‖ ≤ G x := by
    intro x
    rw [norm_mul, Complex.norm_conj]
    have hu : 1 ≤ 1 + |x - a| / s := by have := div_nonneg (abs_nonneg (x - a)) hs.le; linarith
    have hv : 1 ≤ 1 + |x - b| / t := by have := div_nonneg (abs_nonneg (x - b)) ht.le; linarith
    have hw : 1 ≤ 1 + |a - b| / t := by have := div_nonneg (abs_nonneg (a - b)) ht.le; linarith
    have hwuv : 1 + |a - b| / t ≤ (1 + |x - a| / s) * (1 + |x - b| / t) := by
      have htri : |a - b| ≤ |x - a| + |x - b| := by
        calc |a - b| = |(x - b) - (x - a)| := by congr 1; ring
          _ ≤ |x - b| + |x - a| := abs_sub _ _
          _ = _ := add_comm _ _
      have h1 : |x - a| / t ≤ |x - a| / s := div_le_div_of_nonneg_left (abs_nonneg _) hs hst
      have h2 : |a - b| / t ≤ |x - a| / t + |x - b| / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right htri ht.le
      have h3 : 0 ≤ |x - a| / s * (|x - b| / t) := by positivity
      nlinarith
    have key := e05_pw _ _ _ hu hv hw hwuv
    have key2 : ((1 + |x - a| / s) ^ 3)⁻¹ ≤ ((1 + |x - a| / s) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hu (by norm_num))
    rw [hG]; simp only
    rw [e07_rpow2 _ (by linarith)]
    have hf' := hf x
    have hh' := hh x
    have hA2 : 0 ≤ A ^ 2 * (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹ := by positivity
    calc ‖f x‖ * ‖h x‖ ≤ (A * (Real.sqrt s)⁻¹ * ((1 + |x - a| / s) ^ 40)⁻¹) *
          (A * (Real.sqrt t)⁻¹ * ((1 + |x - b| / t) ^ 40)⁻¹) :=
          mul_le_mul hf' hh' (norm_nonneg _) (le_trans (norm_nonneg _) hf')
      _ = (A ^ 2 * (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹) *
          (((1 + |x - a| / s) ^ 40)⁻¹ * ((1 + |x - b| / t) ^ 40)⁻¹) := by ring
      _ ≤ (A ^ 2 * (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹) * (W * ((1 + |x - a| / s) ^ 2)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ hA2
          refine key.trans ?_
          exact mul_le_mul_of_nonneg_left key2 (by positivity)
      _ = _ := by ring
  have := norm_integral_le_of_norm_le hGi (Eventually.of_forall hbound)
  unfold coeff
  refine this.trans (le_of_eq ?_)
  rw [hG]; simp only
  rw [integral_const_mul, e03_scaled_integral a s hs]
  have e : (Real.sqrt s)⁻¹ * s = Real.sqrt s := by
    rw [inv_mul_eq_div, div_eq_iff hss.ne']; exact (Real.mul_self_sqrt hs.le).symm
  calc A ^ 2 * (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹ * W * (s * e03K)
      = A ^ 2 * ((Real.sqrt s)⁻¹ * s) * (Real.sqrt t)⁻¹ * W * e03K := by ring
    _ = _ := by rw [e, div_eq_mul_inv]; ring

lemma e07_orth (f h : SchwartzMap ℝ ℂ)
    (hdis : ∀ ξ, fourier1 f ξ = 0 ∨ fourier1 h ξ = 0) : coeff f h = 0 := by
  have hP := SchwartzMap.integral_inner_fourier_fourier h f
  have e1 : coeff (f : ℝ → ℂ) h = ∫ x, inner ℂ (h x) (f x) := by
    unfold coeff
    congr 1
  rw [e1, ← hP]
  have : ∀ ξ, inner ℂ ((𝓕 h) ξ) ((𝓕 f) ξ) = 0 := by
    intro ξ
    rw [RCLike.inner_apply]
    have hf : fourier1 f ξ = (𝓕 f) ξ := by rw [w08_fourier1_eq, SchwartzMap.fourier_coe]
    have hh : fourier1 h ξ = (𝓕 h) ξ := by rw [w08_fourier1_eq, SchwartzMap.fourier_coe]
    rcases hdis ξ with h0 | h0
    · rw [← hf, h0, zero_mul]
    · rw [← hh, h0, map_zero, mul_zero]
  simp_rw [this]
  simp

lemma e07_coeff_symm (f h : ℝ → ℂ) : ‖coeff f h‖ = ‖coeff h f‖ := by
  unfold coeff
  have : ∫ x, h x * conj (f x) = conj (∫ x, f x * conj (h x)) := by
    rw [← integral_conj]; congr 1; ext x; simp [mul_comm]
  rw [this, Complex.norm_conj]

lemma e07_l2Sq_nonneg (f : ℝ → ℂ) : 0 ≤ l2Sq f := integral_nonneg (fun x ↦ by positivity)

/-- The Hilbert-space core of the Bessel argument. -/
lemma e07_cs {ι : Type*} (T : Finset ι) (ψ : ι → SchwartzMap ℝ ℂ) (g : ℝ → ℂ)
    (hg : MemLp g 2 volume) :
    (∑ i ∈ T, ‖coeff g (ψ i)‖ ^ 2) ^ 2 ≤
      l2Sq g * ∑ i ∈ T, ∑ j ∈ T, ‖coeff g (ψ i)‖ * ‖coeff g (ψ j)‖ * ‖coeff (ψ i) (ψ j)‖ := by
  set c : ι → ℂ := fun i ↦ coeff g (ψ i) with hc
  set v : ℝ → ℂ := fun x ↦ ∑ i ∈ T, c i * ψ i x with hv
  have hψ2 : ∀ i, MemLp (ψ i : ℝ → ℂ) 2 volume := fun i ↦ (ψ i).memLp 2
  have hv2 : MemLp v 2 volume := memLp_finsetSum T (fun i _ ↦ (hψ2 i).const_mul (c i))
  set A0 := ∑ i ∈ T, ‖c i‖ ^ 2 with hA0
  -- (a) the coefficient of g against v is A0
  have ha : coeff g v = (A0 : ℂ) := by
    unfold coeff
    have e : ∀ x, g x * conj (v x) = ∑ i ∈ T, conj (c i) * (g x * conj (ψ i x)) := by
      intro x
      simp only [hv, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [e]
    rw [integral_finsetSum]
    · have : ∀ i ∈ T, ∫ x, conj (c i) * (g x * conj (ψ i x)) = (‖c i‖ ^ 2 : ℝ) := by
        intro i _
        rw [integral_const_mul]
        have : ∫ x, g x * conj (ψ i x) = c i := rfl
        rw [this, Complex.conj_mul']; push_cast; ring
      rw [Finset.sum_congr rfl this, hA0]; push_cast; rfl
    · intro i _
      exact (hg.integrable_mul (hψ2 i).star).const_mul _
  -- (b) Cauchy-Schwarz
  have hb : ‖coeff g v‖ ≤ Real.sqrt (l2Sq g) * Real.sqrt (l2Sq v) := by
    unfold coeff
    have h1 : ‖∫ x, g x * conj (v x)‖ ≤ ∫ x, ‖g x‖ * ‖v x‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext x; rw [norm_mul, Complex.norm_conj]
    have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
      (f := g) (g := v) (by simpa using hg) (by simpa using hv2)
    refine h1.trans (h2.trans (le_of_eq ?_))
    unfold l2Sq
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simp_rw [show ∀ x : ℝ, ‖g x‖ ^ (2:ℝ) = ‖g x‖ ^ (2:ℕ) from fun x ↦ by norm_cast,
      show ∀ x : ℝ, ‖v x‖ ^ (2:ℝ) = ‖v x‖ ^ (2:ℕ) from fun x ↦ by norm_cast]
  -- (c) expansion of the norm of v
  have hc' : l2Sq v ≤ ∑ i ∈ T, ∑ j ∈ T, ‖c i‖ * ‖c j‖ * ‖coeff (ψ i) (ψ j)‖ := by
    have hint : ∀ i j, Integrable (fun x ↦ ψ i x * conj (ψ j x)) volume := fun i j ↦
      (hψ2 i).integrable_mul (hψ2 j).star
    have hexp : ((l2Sq v : ℝ) : ℂ) =
        ∑ i ∈ T, ∑ j ∈ T, c i * conj (c j) * coeff (ψ i) (ψ j) := by
      unfold l2Sq
      rw [← integral_complex_ofReal]
      have e : ∀ x, ((‖v x‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ T, ∑ j ∈ T, c i * conj (c j) * (ψ i x * conj (ψ j x)) := by
        intro x
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [hv, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [e]
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _
        (fun j _ ↦ (hint i j).const_mul _))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ (hint i j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; rfl
    have : l2Sq v = ‖((l2Sq v : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (e07_l2Sq_nonneg v)]
    rw [this, hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have hA0n : 0 ≤ A0 := Finset.sum_nonneg fun i _ ↦ by positivity
  have hAeq : A0 = ‖coeff g v‖ := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0n]
  have hgl := e07_l2Sq_nonneg g
  have hvl := e07_l2Sq_nonneg v
  have key : A0 ^ 2 ≤ l2Sq g * l2Sq v := by
    have h := hb; rw [← hAeq] at h
    have := pow_le_pow_left₀ hA0n h 2
    rw [mul_pow, Real.sq_sqrt hgl, Real.sq_sqrt hvl] at this
    exact this
  exact key.trans (mul_le_mul_of_nonneg_left hc' hgl)

/-! ### One-dimensional forests and strong disjointness -/

structure e07Forest where
  n : ℕ
  top : Fin n → Top
  tiles : Fin n → Finset Tile

def e07two (P : Finset Tile) (q : Top) : Finset Tile :=
  P.filter (fun p ↦ q.freq ∈ p.omega.dilate 3)

def e07Forest.cost (F : e07Forest) : ℝ := ∑ i, (F.top i).I.length

def e07Forest.members (F : e07Forest) : Finset Tile := Finset.univ.biUnion F.tiles

def e07Forest.twoMembers (F : e07Forest) : Finset Tile :=
  Finset.univ.biUnion (fun i ↦ e07two (F.tiles i) (F.top i))

lemma e07_cell_k_le (I J : Cell) (h : I.set ⊆ J.set) : I.k ≤ J.k := by
  rw [Cell.set_eq, Cell.set_eq] at h
  have := e02_Ico_subset (pow2_pos _) h
  have h2 : pow2 I.k ≤ pow2 J.k := by linarith [this.1, this.2]
  unfold pow2 at h2
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h2

lemma e07_cell_subset (I J : Cell) (hg : I.grid = J.grid) (hk : I.k ≤ J.k) (x : ℝ)
    (hxI : x ∈ I.set) (hxJ : x ∈ J.set) : I.set ⊆ J.set := by
  rcases Cell.nested_aux I J hg hk with h | h
  · exact absurd (Set.disjoint_left.mp h hxI) (not_not.mpr hxJ)
  · exact h

/-! ### One-dimensional tile combinatorics -/

lemma e07_cell_disj (I J : Cell) (hk : I.k = J.k) (hg : I.grid = J.grid) (hne : I ≠ J) :
    Disjoint I.set J.set := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  have e1 : I = Cell.mk I.k I.index I.grid := rfl
  have e2 : J = Cell.mk I.k J.index I.grid := e05_cell_ext _ _ hk.symm rfl hg.symm
  rw [e1] at hx; rw [e2] at hx'
  exact e05_cell_ext _ _ hk (Cell.index_unique _ _ _ _ _ hx hx') hg

/-! ### One-dimensional Bessel ingredients -/

lemma e07_center_diff (I J : Cell) (hk : I.k = J.k) (hg : I.grid = J.grid) :
    J.center - I.center = I.length * ((J.index : ℝ) - I.index) := by
  have eI : I = Cell.mk I.k I.index I.grid := rfl
  have eJ : J = Cell.mk I.k J.index I.grid := e05_cell_ext _ _ hk.symm rfl hg.symm
  simp only [Cell.center, Cell.length]
  rw [eI, eJ, Cell.left_eq, Cell.left_eq]
  ring

def e07m (T I : Cell) : ℝ := min (I.left - T.left) (T.left + T.length - (I.left + I.length))

lemma e07_gaps (T I : Cell) (h : I.set ⊆ T.set) :
    0 ≤ I.left - T.left ∧ 0 ≤ T.left + T.length - (I.left + I.length) := by
  rw [Cell.set_eq, Cell.set_eq] at h
  have := e02_Ico_subset (pow2_pos _) h
  simp only [Cell.length]
  constructor <;> linarith [this.1, this.2]

lemma e07m_nonneg (T I : Cell) (h : I.set ⊆ T.set) : 0 ≤ e07m T I :=
  le_min (e07_gaps T I h).1 (e07_gaps T I h).2

lemma e07_gap_dist (T I : Cell) (hI : I.set ⊆ T.set) (y : ℝ) (hy : y ∉ T.set) :
    e07m T I ≤ |y - I.center| := by
  have g := e07_gaps T I hI
  have hs : 0 < I.length := pow2_pos _
  simp only [Cell.set, mem_Ico, not_and_or, not_le, not_lt] at hy
  simp only [Cell.center]
  rcases hy with h | h
  · have : I.left + I.length / 2 - y ≤ |y - (I.left + I.length / 2)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have := min_le_left (I.left - T.left) (T.left + T.length - (I.left + I.length))
    unfold e07m; linarith
  · have : y - (I.left + I.length / 2) ≤ |y - (I.left + I.length / 2)| := le_abs_self _
    have := min_le_right (I.left - T.left) (T.left + T.length - (I.left + I.length))
    unfold e07m; linarith

lemma e07_volume (I : Cell) : volume I.set = ENNReal.ofReal I.length := by
  rw [Cell.set, Real.volume_Ico]; ring_nf

lemma e07_outside_sum {ι : Type*} (t : Finset ι) (sq : ι → Cell) (T : Cell) (a : ℝ)
    (s m : ℝ) (hs : 0 < s) (hm : 0 ≤ m) (ha : ∀ y ∉ T.set, m ≤ |y - a|)
    (hdisj : Set.Pairwise (↑t) (Function.onFun Disjoint (fun i ↦ (sq i).set)))
    (hout : ∀ i ∈ t, Disjoint (sq i).set T.set) (hside : ∀ i ∈ t, (sq i).length ≤ s) :
    ∑ i ∈ t, (sq i).length * ((1 + |(sq i).center - a| / s) ^ 5)⁻¹ ≤
      32 * e03K * s * e05bf (m / s) := by
  set H : ℝ → ℝ := fun y ↦ (32 * e05bf (m / s)) * (1 + |y - a| / s) ^ (-(2:ℝ)) with hH
  have hHi : Integrable H := (e03_scaled_integrable a s hs).const_mul _
  have hH0 : ∀ y, 0 ≤ H y := fun y ↦ by
    have := e05bf_nonneg (div_nonneg hm hs.le)
    simp only [hH]; positivity
  have step1 : ∀ i ∈ t, (sq i).length * ((1 + |(sq i).center - a| / s) ^ 5)⁻¹ ≤
      ∫ y in (sq i).set, H y := by
    intro i hi
    have hvol : (sq i).length * ((1 + |(sq i).center - a| / s) ^ 5)⁻¹ =
        ∫ y in (sq i).set, ((1 + |(sq i).center - a| / s) ^ 5)⁻¹ := by
      rw [setIntegral_const, Measure.real, e07_volume, ENNReal.toReal_ofReal (show (0:ℝ) ≤ (sq i).length from (pow2_pos _).le),
        smul_eq_mul]
    rw [hvol]
    have hfin : volume (sq i).set ≠ ⊤ := by rw [e07_volume]; exact ENNReal.ofReal_ne_top
    apply setIntegral_mono_on (integrableOn_const hfin) hHi.integrableOn measurableSet_Ico
    intro y hy
    have hyT : y ∉ T.set := fun h ↦ Set.disjoint_left.mp (hout i hi) hy h
    have hmy := ha y hyT
    have hnear : |y - (sq i).center| ≤ (sq i).length := by
      simp only [Cell.set, Cell.center, mem_Ico] at hy ⊢
      have := pow2_pos (sq i).k
      simp only [Cell.length] at hy ⊢
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hsi := hside i hi
    set u := |y - a| / s with hu
    set v := |(sq i).center - a| / s with hv
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have huv : 1 + u ≤ 2 * (1 + v) := by
      have htri : |y - a| ≤ |y - (sq i).center| + |(sq i).center - a| := abs_sub_le _ _ _
      have : |y - a| / s ≤ 1 + |(sq i).center - a| / s := by
        rw [div_le_iff₀ hs, add_mul, one_mul, div_mul_cancel₀ _ hs.ne']; linarith
      linarith
    have hmu : m / s ≤ u := div_le_div_of_nonneg_right hmy hs.le
    simp only [hH]
    rw [e07_rpow2 _ (by linarith), ← hu, e05bf]
    have h1 : (1 + u) ^ 5 ≤ 32 * (1 + v) ^ 5 := by
      have := pow_le_pow_left₀ (by linarith) huv 5
      calc (1 + u) ^ 5 ≤ (2 * (1 + v)) ^ 5 := this
        _ = 32 * (1 + v) ^ 5 := by ring
    have h2 : (1 + m / s) ^ 2 ≤ (1 + u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [show 32 * ((1 + m / s) ^ 2)⁻¹ * ((1 + u) ^ 2)⁻¹ =
      32 / ((1 + m / s) ^ 2 * (1 + u) ^ 2) by field_simp]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (1 + m / s) ^ 2 * (1 + u) ^ 2 ≤ (1 + u) ^ 5 := by
      calc (1 + m / s) ^ 2 * (1 + u) ^ 2 ≤ (1 + u) ^ 2 * (1 + u) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 + u) ^ 4 := by ring
        _ ≤ (1 + u) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  calc _ ≤ ∑ i ∈ t, ∫ y in (sq i).set, H y := Finset.sum_le_sum step1
    _ = ∫ y in ⋃ i ∈ t, (sq i).set, H y :=
        (integral_biUnion_finset t (fun i _ ↦ measurableSet_Ico) hdisj
          (fun i _ ↦ hHi.integrableOn)).symm
    _ ≤ ∫ y, H y := setIntegral_le_integral hHi (Eventually.of_forall hH0)
    _ = 32 * e03K * s * e05bf (m / s) := by
        simp only [hH]
        rw [integral_const_mul, e03_scaled_integral a s hs]; ring

/-- One-sided one-dimensional boundary-layer sum. -/
lemma e07_term (T : Cell) (Isq : Finset Cell) (r : Fin 3) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (G : Cell → ℝ) (cf : ℤ → ℝ)
    (hgrid : ∀ I ∈ Isq, I.grid = r) (hk : ∀ I ∈ Isq, I.k ≤ T.k)
    (hG0 : ∀ I ∈ Isq, 0 ≤ G I)
    (hGf : ∀ I ∈ Isq, G I / I.length = (ε : ℝ) * (I.index : ℝ) + cf I.k) :
    ∑ I ∈ Isq, I.length * e05bf (G I / I.length) ≤ 2 * e05bSm * T.length := by
  set κ : Cell → ℕ := fun I ↦ ⌊G I / I.length⌋.toNat with hκ
  have floorG : ∀ I ∈ Isq, ⌊G I / I.length⌋ = ε * I.index + ⌊cf I.k⌋ := by
    intro I hI
    rw [hGf I hI, show (ε : ℝ) * (I.index : ℝ) = ((ε * I.index : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast_add]
  have hI0 : ∀ I ∈ Isq, 0 < I.length := fun I _ ↦ pow2_pos _
  have hinj : ∀ k : ℤ, Set.InjOn κ (Isq.filter (fun I ↦ I.k = k) : Set Cell) := by
    intro k I hI I' hI' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hI hI'
    simp only [hκ] at he
    have a0 := Int.floor_nonneg.mpr (div_nonneg (hG0 I hI.1) (hI0 I hI.1).le)
    have a1 := Int.floor_nonneg.mpr (div_nonneg (hG0 I' hI'.1) (hI0 I' hI'.1).le)
    have e1 : ⌊G I / I.length⌋ = ⌊G I' / I'.length⌋ := by omega
    rw [floorG I hI.1, floorG I' hI'.1, hI.2, hI'.2] at e1
    have hi : I.index = I'.index := by
      rcases hε with h | h <;> subst h <;> linarith
    exact e05_cell_ext _ _ (hI.2.trans hI'.2.symm) hi ((hgrid I hI.1).trans (hgrid I' hI'.1).symm)
  have perScale : ∀ k ∈ Isq.image Cell.k,
      ∑ I ∈ Isq.filter (fun I ↦ I.k = k), I.length * e05bf (G I / I.length) ≤ e05bSm * pow2 k := by
    intro k _
    set fib := Isq.filter (fun I ↦ I.k = k) with hfib
    have step1 : ∑ I ∈ fib, I.length * e05bf (G I / I.length) ≤
        ∑ I ∈ fib, pow2 k * e05bf ((κ I : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro I hI
      rw [hfib, Finset.mem_filter] at hI
      have hv : I.length = pow2 k := by rw [Cell.length, hI.2]
      exact mul_le_mul (le_of_eq hv) (e05bf_anti (Nat.cast_nonneg _)
        (e05b_floor_toNat_le (div_nonneg (hG0 I hI.1) (hI0 I hI.1).le)))
        (e05bf_nonneg (div_nonneg (hG0 I hI.1) (hI0 I hI.1).le)) (pow2_pos _).le
    have step2 : ∑ I ∈ fib, pow2 k * e05bf ((κ I : ℕ) : ℝ) =
        pow2 k * ∑ n ∈ fib.image κ, e05bf (n : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_image (f := fun n : ℕ ↦ e05bf (n : ℝ)) (hinj k)]
    calc _ ≤ _ := step1
      _ = _ := step2
      _ ≤ pow2 k * e05bSm := mul_le_mul_of_nonneg_left (e05b_finsum _) (pow2_pos _).le
      _ = e05bSm * pow2 k := by ring
  rw [← Finset.sum_fiberwise_of_maps_to (g := Cell.k) (t := Isq.image Cell.k)
    (fun I hI ↦ Finset.mem_image_of_mem _ hI)]
  have hsum := sum_pow2_le_of_le (Isq.image Cell.k) T.k (by
    intro k hkm
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hkm
    exact hk I hI)
  calc _ ≤ ∑ k ∈ Isq.image Cell.k, e05bSm * pow2 k := Finset.sum_le_sum perScale
    _ = e05bSm * ∑ k ∈ Isq.image Cell.k, pow2 k := by rw [Finset.mul_sum]
    _ ≤ e05bSm * (2 * pow2 T.k) := mul_le_mul_of_nonneg_left hsum e05bSm_nonneg
    _ = 2 * e05bSm * T.length := by rw [Cell.length]; ring

lemma e07_boundary (Ps : Finset Tile) (T : Cell) (r : Fin 3)
    (hPT : ∀ p ∈ Ps, p.I.grid = r ∧ p.I.set ⊆ T.set)
    (hcard : ∀ J : Cell, (Ps.filter (fun p ↦ p.I = J)).card ≤ 3) :
    ∑ p ∈ Ps, p.I.length * e05bf (e07m T p.I / p.I.length) ≤ 12 * e05bSm * T.length := by
  set Isq := Ps.image Tile.I with hIsq
  have hmem : ∀ I ∈ Isq, I.grid = r ∧ I.set ⊆ T.set := by
    intro I hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    exact hPT p hp
  set W : Cell → ℝ := fun I ↦ I.length * e05bf (e07m T I / I.length) with hW
  have hW0 : ∀ I ∈ Isq, 0 ≤ W I := by
    intro I hI
    have := pow2_pos I.k
    exact mul_nonneg (pow2_pos _).le
      (e05bf_nonneg (div_nonneg (e07m_nonneg T I (hmem I hI).2) (pow2_pos _).le))
  have stepA : ∑ p ∈ Ps, W p.I ≤ 3 * ∑ I ∈ Isq, W I := by
    rw [Finset.sum_comp, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I hI
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard I) (hW0 I hI)
  have hlg : ∀ I ∈ Isq, (I.left - T.left) / I.length =
      ((1:ℤ) : ℝ) * (I.index : ℝ) + (gridSign I.k * ((r : ℕ) : ℝ) / 3 - T.left / pow2 I.k) := by
    intro I hI
    have hp := pow2_pos I.k
    have eI : I = Cell.mk I.k I.index r := e05_cell_ext _ _ rfl rfl (hmem I hI).1
    have hl : I.left = pow2 I.k * (I.index + gridSign I.k * ((r : ℕ) : ℝ) / 3) := by
      conv_lhs => rw [eI]
      exact Cell.left_eq _ _ _
    rw [hl]; simp only [Cell.length]; field_simp; push_cast; ring
  have hrg : ∀ I ∈ Isq, (T.left + T.length - (I.left + I.length)) / I.length =
      ((-1:ℤ) : ℝ) * (I.index : ℝ) +
        ((T.left + T.length) / pow2 I.k - 1 - gridSign I.k * ((r : ℕ) : ℝ) / 3) := by
    intro I hI
    have hp := pow2_pos I.k
    have eI : I = Cell.mk I.k I.index r := e05_cell_ext _ _ rfl rfl (hmem I hI).1
    have hl : I.left = pow2 I.k * (I.index + gridSign I.k * ((r : ℕ) : ℝ) / 3) := by
      conv_lhs => rw [eI]
      exact Cell.left_eq _ _ _
    rw [hl]; simp only [Cell.length]; field_simp; push_cast; ring
  have hk : ∀ I ∈ Isq, I.k ≤ T.k := fun I hI ↦ e07_cell_k_le _ _ (hmem I hI).2
  have t1 := e07_term T Isq r 1 (Or.inl rfl) (fun I ↦ I.left - T.left)
    (fun k ↦ gridSign k * ((r : ℕ) : ℝ) / 3 - T.left / pow2 k)
    (fun I hI ↦ (hmem I hI).1) hk (fun I hI ↦ (e07_gaps T I (hmem I hI).2).1) hlg
  have t2 := e07_term T Isq r (-1) (Or.inr rfl) (fun I ↦ T.left + T.length - (I.left + I.length))
    (fun k ↦ (T.left + T.length) / pow2 k - 1 - gridSign k * ((r : ℕ) : ℝ) / 3)
    (fun I hI ↦ (hmem I hI).1) hk (fun I hI ↦ (e07_gaps T I (hmem I hI).2).2) hrg
  have stepB : ∑ I ∈ Isq, W I ≤
      ∑ I ∈ Isq, I.length * e05bf ((I.left - T.left) / I.length) +
      ∑ I ∈ Isq, I.length * e05bf ((T.left + T.length - (I.left + I.length)) / I.length) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro I hI
    have g := e07_gaps T I (hmem I hI).2
    have hs := pow2_pos I.k
    have hlen : 0 < I.length := pow2_pos _
    have n1 := e05bf_nonneg (div_nonneg g.1 hlen.le)
    have n2 := e05bf_nonneg (div_nonneg g.2 hlen.le)
    simp only [hW, e07m]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (pow2_pos _).le
    rcases min_choice (I.left - T.left) (T.left + T.length - (I.left + I.length)) with h | h <;>
      rw [h] <;> linarith
  have := e05bSm_nonneg
  calc ∑ p ∈ Ps, p.I.length * e05bf (e07m T p.I / p.I.length) = ∑ p ∈ Ps, W p.I := rfl
    _ ≤ 3 * ∑ I ∈ Isq, W I := stepA
    _ ≤ 3 * (2 * e05bSm * T.length + 2 * e05bSm * T.length) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    _ = 12 * e05bSm * T.length := by ring

lemma e07_mem_two (F : e07Forest) (p : Tile) :
    p ∈ F.twoMembers ↔ ∃ j, p ∈ e07two (F.tiles j) (F.top j) := by
  simp [e07Forest.twoMembers, Finset.mem_biUnion]

lemma e07_two_sub (F : e07Forest) (j : Fin F.n) : e07two (F.tiles j) (F.top j) ⊆ F.members := by
  intro p hp
  simp only [e07two, Finset.mem_filter] at hp
  simp only [e07Forest.members, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_univ _, hp.1⟩

lemma e07_len_le (p q : Tile) (h : p.I.k ≤ q.I.k) : p.I.length ≤ q.I.length := by
  simp only [Cell.length, pow2]
  exact zpow_le_zpow_right₀ (by norm_num) h

/-! ### One energy level: greedy least-frequency selection with full removal -/

/-- Two-tree energy of a candidate top. -/
def e07gen (w : Tile → ℝ) (S : Finset Tile) (t : Top) : ℝ :=
  ∑ Q ∈ S.filter (fun Q ↦ Q.I.set ⊆ t.I.set ∧ t.freq ∈ Q.omega.dilate 3), w Q

def e07gelig (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile) :
    Finset Top :=
  Cand.filter (fun t ↦ thr * t.I.length < e07gen w S t)

def e07gdefault : Top := ⟨⟨0, 0, 0⟩, 0⟩

def e07gtree (S : Finset Tile) (t : Top) : Finset Tile :=
  S.filter (fun Q ↦ Q.I.set ⊆ t.I.set ∧ t.freq ∈ Q.coarse.set)

section greedy
variable (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile)

lemma e07gen_mono {S S' : Finset Tile} (hw : ∀ Q, 0 ≤ w Q) (h : S ⊆ S') (t : Top) :
    e07gen w S t ≤ e07gen w S' t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h) (fun Q _ _ ↦ hw Q)

lemma e07gtree_nonempty (hthr : 0 ≤ thr)
    (h7 : ∀ Q ∈ S, Q.omega.dilate 3 ⊆ Q.coarse.set)
    (S' : Finset Tile) (hS' : S' ⊆ S) (t : Top) (ht : t ∈ e07gelig w thr Cand S') :
    (e07gtree S' t).Nonempty := by
  simp only [e07gelig, Finset.mem_filter] at ht
  have hv : 0 ≤ t.I.length := (pow2_pos _).le
  have hpos : 0 < e07gen w S' t := lt_of_le_of_lt (mul_nonneg hthr hv) ht.2
  unfold e07gen at hpos
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  rw [Finset.mem_filter] at hQ
  exact ⟨Q, Finset.mem_filter.mpr ⟨hQ.1, hQ.2.1, h7 Q (hS' hQ.1) hQ.2.2⟩⟩

end greedy

section level
variable (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile)
variable (hw : ∀ Q, 0 ≤ w Q) (hthr : 0 ≤ thr)
  (h7 : ∀ Q ∈ S, Q.omega.dilate 3 ⊆ Q.coarse.set)
include hw hthr h7

end level

lemma e07_pow2_ge_one {k : ℤ} (hk : 0 ≤ k) : 1 ≤ pow2 k := by
  unfold pow2; exact one_le_zpow₀ (by norm_num) hk

lemma e07_pow2_mono {i j : ℤ} (h : i ≤ j) : pow2 i ≤ pow2 j := by
  unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) h

def e07anc (p : Tile) (k : ℤ) : Cell :=
  ⟨k, ⌊p.I.left / pow2 k - gridSign k * ((p.I.grid : ℕ) : ℝ) / 3⌋, p.I.grid⟩

lemma e07anc_left (p : Tile) (k : ℤ) : p.I.left ∈ (e07anc p k).set := by
  rw [e07anc, Cell.mem_set_iff]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma e07_left_mem (I : Cell) : I.left ∈ I.set := by
  simp only [Cell.set, mem_Ico]
  exact ⟨le_rfl, by linarith [pow2_pos I.k, show I.length = pow2 I.k from rfl]⟩

lemma e07anc_sub (p : Tile) (k : ℤ) (hk : p.I.k ≤ k) : p.I.set ⊆ (e07anc p k).set :=
  e07_cell_subset _ _ rfl hk _ (e07_left_mem _) (e07anc_left p k)

def e07left (p : Tile) : ℝ := p.omega.center - 3 * p.omega.length / 2

lemma e07left_mem (p : Tile) : e07left p ∈ p.omega.dilate 3 := by
  simp only [e07left, Cell.dilate, mem_Ico]
  have := pow2_pos p.omega.k
  simp only [Cell.length] at *
  constructor <;> linarith

def e07Lefts (P : Finset Tile) : Finset ℝ := P.image e07left

def e07cells (P : Finset Tile) (K : ℤ) : Finset Cell :=
  (P ×ˢ Finset.Icc 0 K).image (fun x ↦ e07anc x.1 x.2)

def e07cand (P : Finset Tile) (K : ℤ) : Finset Top :=
  (e07cells P K ×ˢ e07Lefts P).image (fun x ↦ (⟨x.1, x.2⟩ : Top))

lemma e07cand_mem (P : Finset Tile) (K : ℤ) (p p' : Tile) (hp : p ∈ P) (hp' : p' ∈ P)
    (k : ℤ) (hk0 : 0 ≤ k) (hkK : k ≤ K) :
    (⟨e07anc p k, e07left p'⟩ : Top) ∈ e07cand P K := by
  unfold e07cand
  rw [Finset.mem_image]
  refine ⟨(e07anc p k, e07left p'), ?_, rfl⟩
  rw [Finset.mem_product]
  exact ⟨Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨hp, Finset.mem_Icc.mpr ⟨hk0, hkK⟩⟩,
    rfl⟩, Finset.mem_image_of_mem _ hp'⟩

lemma e07cand_len (P : Finset Tile) (K : ℤ) (t : Top) (ht : t ∈ e07cand P K) :
    1 ≤ t.I.length := by
  unfold e07cand at ht
  obtain ⟨⟨A, l⟩, hx, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_product] at hx
  obtain ⟨⟨p', k⟩, hq, hA⟩ := Finset.mem_image.mp hx.1
  simp only at hA
  subst hA
  exact e07_pow2_ge_one (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1

lemma e07_card2 (J : Cell) (X : Finset Tile) (r : Fin 3)
    (hX : ∀ p ∈ X, p.I.set ⊆ J.set ∧ p.I.grid = r) :
    (X.image (fun p ↦ e07anc p J.k)).card ≤ 2 := by
  set L := pow2 J.k with hL
  have hLp : 0 < L := pow2_pos _
  set θ : ℝ := gridSign J.k * ((r : ℕ) : ℝ) / 3 with hθ
  set N : ℤ := ⌊J.left / L - θ⌋ with hN
  have hidx : ∀ p ∈ X, (e07anc p J.k).index ∈ Finset.Icc N (N + 1) := by
    intro p hp
    obtain ⟨hsub, hg⟩ := hX p hp
    have hc := hsub (e07_left_mem p.I)
    simp only [Cell.set, mem_Ico] at hc
    have hJl : J.length = L := rfl
    rw [hJl] at hc
    simp only [e07anc, hg]
    set x := p.I.left
    have h1 : J.left / L - θ ≤ x / L - θ := by
      have := div_le_div_of_nonneg_right hc.1 hLp.le; linarith
    have h2 : x / L - θ < J.left / L - θ + 1 := by
      have : x / L < (J.left + L) / L := div_lt_div_of_pos_right hc.2 hLp
      rw [add_div, div_self hLp.ne'] at this; linarith
    rw [Finset.mem_Icc]
    constructor
    · exact Int.floor_mono h1
    · have := Int.floor_mono h2.le
      rw [Int.floor_add_one] at this
      exact this
  set Y := X.image (fun p ↦ e07anc p J.k)
  have hinj : Set.InjOn (fun A : Cell ↦ A.index) (Y : Set Cell) := by
    intro A hA B hB he
    simp only [Finset.mem_coe, Y, Finset.mem_image] at hA hB
    obtain ⟨p, hp, rfl⟩ := hA
    obtain ⟨p', hp', rfl⟩ := hB
    exact e05_cell_ext _ _ rfl he (by simp only [e07anc]; rw [(hX p hp).2, (hX p' hp').2])
  have hmaps : ∀ A ∈ Y, (fun A : Cell ↦ A.index) A ∈ Finset.Icc N (N + 1) := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA
    exact hidx p hp
  calc Y.card ≤ (Finset.Icc N (N + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 := by rw [Int.card_Icc]; have : N + 1 + 1 - N = 2 := by ring
                rw [this]; rfl

/-! ### The dyadic sequence of energy levels -/

def e07thr (j : ℤ) : ℝ := pow2 j ^ 2 / 16

lemma e07thr_nonneg (j : ℤ) : 0 ≤ e07thr j := by unfold e07thr; positivity

lemma e07thr_succ (j : ℤ) : e07thr (j + 1) = (pow2 j / 2) ^ 2 := by
  unfold e07thr pow2
  rw [zpow_add_one₀ (by norm_num)]; ring

lemma e07thr_mono {i j : ℤ} (h : i ≤ j) : e07thr i ≤ e07thr j := by
  unfold e07thr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (pow2_pos _).le
  unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) h

section levels
variable (w : Tile → ℝ) (Cand : Finset Top) (J0 : ℤ) (P : Finset Tile)
  (hw : ∀ Q, 0 ≤ w Q) (h7 : ∀ Q ∈ P, Q.omega.dilate 3 ⊆ Q.coarse.set)

include hw h7

end levels

lemma e07_pow2_nat (n : ℕ) : pow2 (n : ℤ) = 2 ^ n := by
  unfold pow2; rw [zpow_natCast]

lemma e07_J0 (T0 : ℝ) : ∃ J0 : ℤ, T0 ≤ e07thr (J0 + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 * T0) (one_lt_two : (1:ℝ) < 2)
  refine ⟨n, ?_⟩
  have h1 : (2:ℝ) ^ n ≤ pow2 ((n : ℤ) + 1) := by
    rw [← e07_pow2_nat]; exact e07_pow2_mono (by omega)
  have h2 : 1 ≤ pow2 ((n : ℤ) + 1) := e07_pow2_ge_one (by omega)
  unfold e07thr
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

lemma e07_K (P : Finset Tile) (T0 τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℤ, 0 ≤ K ∧ (∀ p ∈ P, p.I.k ≤ K) ∧ T0 ≤ 2 * τ * pow2 K := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T0 / (2 * τ)) (one_lt_two : (1:ℝ) < 2)
  set Sk := ∑ p ∈ P, |p.I.k| with hS
  have hS0 : 0 ≤ Sk := Finset.sum_nonneg fun p _ ↦ abs_nonneg _
  refine ⟨n + Sk, by positivity, ?_, ?_⟩
  · intro p hp
    have : |p.I.k| ≤ Sk :=
      Finset.single_le_sum (f := fun p ↦ |p.I.k|) (fun p _ ↦ abs_nonneg _) hp
    have := le_abs_self p.I.k
    omega
  · have h1 : (2:ℝ) ^ n ≤ pow2 ((n:ℤ) + Sk) := by
      rw [← e07_pow2_nat]; exact e07_pow2_mono (by omega)
    rw [div_lt_iff₀ (by positivity)] at hn
    have h4 : (2:ℝ) ^ n * (2 * τ) ≤ pow2 ((n:ℤ) + Sk) * (2 * τ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith

lemma e07_foldl_mem (p : Tile) (tops : List (Top × Finset Tile)) (acc : Finset Tile) :
    p ∈ tops.foldl (fun acc t ↦ acc ∪ t.2) acc ↔ p ∈ acc ∨ ∃ t ∈ tops, p ∈ t.2 := by
  induction tops generalizing acc with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

lemma e07_removed_mem (p : Tile) (tops : List (Top × Finset Tile)) :
    p ∈ removedBy tops ↔ ∃ t ∈ tops, p ∈ t.2 := by
  unfold removedBy
  rw [e07_foldl_mem]
  simp

def e07lst (F : e07Forest) : List (Top × Finset Tile) := List.ofFn (fun i ↦ (F.top i, F.tiles i))

lemma e07lst_cost (F : e07Forest) : coverCost (e07lst F) = F.cost := by
  unfold coverCost e07lst e07Forest.cost
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

lemma e07_cost_flat (g : ℕ → List (Top × Finset Tile)) (M : ℕ) :
    coverCost ((List.range M).flatMap g) = ∑ n ∈ Finset.range M, coverCost (g n) := by
  induction M with
  | zero => simp [coverCost]
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ← ih]
    simp [coverCost, List.map_append, List.sum_append]

lemma e07_inv_half (x : ℝ) (hx : 0 < x) : (x / 2) ^ (-2:ℤ) = 4 * x ^ (-2:ℤ) := by
  rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp
  ring

lemma e07_geo (e : ℝ) (he : 0 < e) (je : ℤ) (hje : e < 2 * pow2 je) (m : ℕ) :
    pow2 (je + m) ^ (-2:ℤ) ≤ 4 * e ^ (-2:ℤ) * (1/2) ^ m := by
  have hpm : pow2 (je + m) = pow2 je * 2 ^ m := by
    unfold pow2; rw [zpow_add₀ two_ne_zero, zpow_natCast]
  rw [hpm, show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hP : e / 2 < pow2 je := by linarith
  have hP0 := pow2_pos je
  have h2m : (1:ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have key : e ^ 2 * 2 ^ m / 4 ≤ (pow2 je * 2 ^ m) ^ 2 := by
    have h4 : (2:ℝ) ^ m ≤ (2 ^ m) ^ 2 := by nlinarith
    have h5 : e ^ 2 / 4 ≤ pow2 je ^ 2 := by nlinarith
    calc e ^ 2 * 2 ^ m / 4 = (e ^ 2 / 4) * 2 ^ m := by ring
      _ ≤ pow2 je ^ 2 * (2 ^ m) ^ 2 :=
          mul_le_mul h5 h4 (by positivity) (by positivity)
      _ = _ := by ring
  have e1 : 4 * (e ^ 2)⁻¹ * (1 / 2) ^ m = (e ^ 2 * 2 ^ m / 4)⁻¹ := by
    rw [one_div, inv_pow]; field_simp
  rw [e1]
  exact inv_anti₀ (by positivity) key

end RectangleFourierSum.Internal
