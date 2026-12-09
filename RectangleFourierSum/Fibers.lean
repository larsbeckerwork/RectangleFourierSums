module

public import RectangleFourierSum.Energy
public import RectangleFourierSum.Arithmetic

@[expose] public section
/-! # Fibers

The fiber decomposition: on each vertical slice the tiles form a one-dimensional
time-frequency configuration; frequency multiplicity and fiber tree estimates. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

def fiberCoeffs (r : Fin 3) (P : Finset SquareTile) (a : SquareTile → ℂ)
    (x : ℝ) (p : Tile) : ℂ :=
  if fiberSquare r x p ∈ P then (Real.sqrt p.I.length : ℂ)*a (fiberSquare r x p) else 0
def FiberCoverFor (U : ℝ → Finset Tile) (B : ℝ) : Prop :=
  ∃ tops : ℝ → List (Top × Finset Tile),
    (∀ x, TreeCover (U x) (tops x)) ∧
    (∀ p, MeasurableSet {x | p ∈ removedBy (tops x)}) ∧
    Measurable (fun x ↦ coverCost (tops x)) ∧ Integrable (fun x ↦ coverCost (tops x)) ∧
    (∫ x, coverCost (tops x)) ≤ B
def highRemoved (r : Fin 3) (P : Finset Tile) (D : EnergyLevels) (J : ℤ) (x : ℝ) : Finset Tile :=
  P.filter (fun p ↦ ∃ j : ℤ, J-6 ≤ j ∧ fiberSquare r x p ∈ D.layer j)
def levelUnder (D : EnergyLevels) (j : ℤ) (i : Fin (D.forest j).n) : Finset (Cube 2) :=
  ((D.layer j).filter (fun Q ↦ Q.square.set ⊆ ((D.forest j).top i).R.set ∧
    ((D.forest j).top i).freq ∈ Q.vertical.omega.dilate 7)).image SquareTile.square
def cubeWeight (D : EnergyLevels) (a : SquareTile → ℂ) (j : ℤ)
    (i : Fin (D.forest j).n) (R : Cube 2) : ℝ :=
  ∑ Q ∈ (D.layer j).filter (fun Q ↦ Q.square = R ∧
    ((D.forest j).top i).freq ∈ Q.vertical.omega.dilate 7), ‖a Q‖^2
def lowRemoved (P : Finset Tile) (D : EnergyLevels) (a : SquareTile → ℂ)
    (J : ℤ) (x : ℝ) : Finset Tile :=
  P.filter (fun p ↦ ∃ n : ℕ, 1 ≤ n ∧
    ∃ i : Fin (D.forest (J-6-n)).n, ∃ R ∈
      stoppingCubes (levelUnder D (J-6-n) i) ((D.forest (J-6-n)).top i).R
        (cubeWeight D a (J-6-n) i) ((pow2 J)^2/(8*(n:ℝ)^2)),
      x ∈ (R.axis 0).set ∧ p.I.set ⊆ (R.axis 1).set ∧
      ((D.forest (J-6-n)).top i).freq ∈ p.coarse.set)

lemma f01_mem_cellAt (r : Fin 3) (k : ℤ) (x : ℝ) : x ∈ (cellAt r k x).set := by
  have hp := pow2_pos k
  set u := x / pow2 k - (-1 : ℝ) ^ k * ((r : ℕ) : ℝ) / 3 with hu
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have hx : x = pow2 k * (u + (-1 : ℝ) ^ k * ((r : ℕ) : ℝ) / 3) := by
    rw [hu]; field_simp; ring
  simp only [Cell.set, Cell.left, Cell.length, cellAt, Set.mem_Ico]
  rw [← hu]
  constructor
  · rw [hx]
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  · nth_rewrite 1 [hx]
    nlinarith

lemma f01_left_mem (I : Cell) : I.left ∈ I.set := by
  have := pow2_pos I.k
  simp only [Cell.set, Cell.length, Set.mem_Ico]
  constructor <;> linarith

lemma f01_point_mem (C : Cube 2) (x z : ℝ) :
    point x z ∈ C.set ↔ x ∈ (C.axis 0).set ∧ z ∈ (C.axis 1).set := by
  simp [Cube.set, Fin.forall_fin_two, point]

lemma f01_axis0 (r : Fin 3) (x : ℝ) (p : Tile) :
    (fiberSquare r x p).square.axis 0 = cellAt r p.I.k x := rfl

lemma f01_axis1 (r : Fin 3) (x : ℝ) (p : Tile) :
    (fiberSquare r x p).square.axis 1 = p.I := rfl

/-- If the fiber square of `p` at `x` sits in `R`, then `x` lies in the first axis
of `R` and `p.I` in the second axis. -/
lemma f01_slice_geom (r : Fin 3) (x : ℝ) (p : Tile) (R : Cube 2)
    (h : (fiberSquare r x p).square.set ⊆ R.set) :
    x ∈ (R.axis 0).set ∧ p.I.set ⊆ (R.axis 1).set := by
  have key : ∀ z ∈ p.I.set, x ∈ (R.axis 0).set ∧ z ∈ (R.axis 1).set := by
    intro z hz
    apply (f01_point_mem R x z).1
    apply h
    rw [f01_point_mem, f01_axis0, f01_axis1]
    exact ⟨f01_mem_cellAt r p.I.k x, hz⟩
  exact ⟨(key _ (f01_left_mem p.I)).1, fun z hz ↦ (key z hz).2⟩

lemma f01_mem_foldl (p : Tile) (l : List (Top × Finset Tile)) (A : Finset Tile) :
    p ∈ l.foldl (fun acc t ↦ acc ∪ t.2) A ↔ p ∈ A ∨ ∃ t ∈ l, p ∈ t.2 := by
  induction l generalizing A with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

lemma f01_mem_removedBy (p : Tile) (l : List (Top × Finset Tile)) :
    p ∈ removedBy l ↔ ∃ t ∈ l, p ∈ t.2 := by
  rw [removedBy, f01_mem_foldl]; simp

lemma f01_cost {α : Type*} (l : List α) (A : α → Set ℝ) (g : α → Top)
    (h : α → Finset Tile) (x : ℝ) :
    coverCost ((l.filter (fun s ↦ decide (x ∈ A s))).map (fun s ↦ (g s, h s))) =
      (l.map (fun s ↦ (A s).indicator (fun _ ↦ (g s).I.length) x)).sum := by
  induction l with
  | nil => simp [coverCost]
  | cons s l ih =>
    unfold coverCost at ih ⊢
    by_cases hx : x ∈ A s
    · simp [hx]; simpa using ih
    · simp [hx]; simpa using ih

lemma f01_geom (S : Finset ℤ) (m : ℤ) (hS : ∀ j ∈ S, m ≤ j) :
    ∑ j ∈ S, (pow2 j) ^ (-2 : ℤ) ≤ (4 / 3) * (pow2 m) ^ (-2 : ℤ) := by
  have hw : ∀ n : ℕ, (pow2 (m + n)) ^ (-2 : ℤ) = (pow2 m) ^ (-2 : ℤ) * (1 / 4 : ℝ) ^ n := by
    intro n
    simp only [pow2]
    rw [← zpow_mul, ← zpow_mul, show (m + (n : ℤ)) * (-2) = m * (-2) + (-2) * n by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul (2 : ℝ) (-2) (n : ℤ), zpow_natCast]
    norm_num
  set f : ℤ → ℕ := fun j ↦ (j - m).toNat
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have h1 := hS a ha; have h2 := hS b hb
    simp only [f] at hab
    omega
  have hrw : ∀ j ∈ S, (pow2 j) ^ (-2 : ℤ) = (pow2 m) ^ (-2 : ℤ) * (1 / 4 : ℝ) ^ (f j) := by
    intro j hj
    rw [← hw]; congr 2
    have := hS j hj; simp only [f]; omega
  rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum,
    ← Finset.sum_image (f := fun n ↦ (1 / 4 : ℝ) ^ n) hinj]
  set N := (S.image f).sup id + 1
  have hsub : S.image f ⊆ Finset.range N := by
    intro n hn
    simp only [Finset.mem_range, N]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  have h1 : ∑ n ∈ S.image f, (1 / 4 : ℝ) ^ n ≤ ∑ n ∈ Finset.range N, (1 / 4 : ℝ) ^ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  have h2 : ∑ n ∈ Finset.range N, (1 / 4 : ℝ) ^ n ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num)]
    have : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
    have e : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = 4 / 3 * (1 - (1 / 4 : ℝ) ^ N) := by ring
    rw [e]; nlinarith
  have hpos : 0 ≤ (pow2 m) ^ (-2 : ℤ) := by have := pow2_pos m; positivity
  rw [mul_comm (4 / 3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hpos
  linarith

lemma f01_floor_meas (g : ℝ → ℝ) (hg : Measurable g) (S : Set ℤ) :
    MeasurableSet ((fun x ↦ ⌊g x⌋) ⁻¹' S) := by
  have : (fun x ↦ ⌊g x⌋) ⁻¹' S = ⋃ n ∈ S, g ⁻¹' Ico (n : ℝ) (n + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico, exists_prop]
    constructor
    · intro h; exact ⟨_, h, Int.floor_le _, Int.lt_floor_add_one _⟩
    · rintro ⟨n, hn, h1, h2⟩
      rw [Int.floor_eq_iff.2 ⟨h1, h2⟩]; exact hn
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable S) (fun n _ ↦ hg measurableSet_Ico)

lemma v05_sum_cube (L : Finset SquareTile) (S : Finset (Cube 2)) (φ : SquareTile → Prop)
    (f : SquareTile → ℝ) (g : Cube 2 → ℝ) :
    ∑ K ∈ S, (∑ T ∈ L.filter (fun T ↦ T.square = K ∧ φ T), f T) * g K =
      ∑ T ∈ L.filter (fun T ↦ T.square ∈ S ∧ φ T), f T * g T.square := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := L.filter (fun T ↦ T.square ∈ S ∧ φ T)) (t := S)
    (g := SquareTile.square) (fun T hT ↦ (Finset.mem_filter.1 hT).2.1)]
  refine Finset.sum_congr rfl (fun K hK ↦ ?_)
  rw [Finset.sum_mul]
  have : (L.filter (fun T ↦ T.square ∈ S ∧ φ T)).filter (fun T ↦ T.square = K) =
      L.filter (fun T ↦ T.square = K ∧ φ T) := by
    ext T; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h4, h3⟩; exact ⟨⟨h1, h4 ▸ hK, h3⟩, h4⟩
  rw [this]
  refine Finset.sum_congr rfl (fun T hT ↦ ?_)
  rw [(Finset.mem_filter.1 hT).2.1]

lemma v05_vol_nonneg (Q : Cube 2) : 0 ≤ Q.vol := pow_nonneg (pow2_pos _).le _

lemma v05_cubeWeight_nonneg (D : EnergyLevels) (a : SquareTile → ℂ) (j : ℤ)
    (i : Fin (D.forest j).n) (R : Cube 2) : 0 ≤ cubeWeight D a j i R :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

lemma v05_packing (D : EnergyLevels) (a : SquareTile → ℂ) (j : ℤ) (i : Fin (D.forest j).n)
    (hL : SquareEnergyBound (D.layer j) a (pow2 j)) :
    CarlesonPacking (levelUnder D j i) (cubeWeight D a j i) ((pow2 j)^2) := by
  intro R
  set q := (D.forest j).top i with hq
  have h1 := v05_sum_cube (D.layer j) ((levelUnder D j i).filter (fun Q ↦ Q.set ⊆ R.set))
    (fun T ↦ q.freq ∈ T.vertical.omega.dilate 7) (fun T ↦ ‖a T‖^2) Cube.vol
  calc ∑ Q ∈ (levelUnder D j i).filter (fun Q ↦ Q.set ⊆ R.set), cubeWeight D a j i Q * Q.vol
      = _ := h1
    _ ≤ ∑ T ∈ (D.layer j).filter (fun T ↦ T.square.set ⊆ R.set ∧
          q.freq ∈ T.vertical.omega.dilate 7), ‖a T‖^2 * T.square.vol := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro T hT
          simp only [Finset.mem_filter] at hT ⊢
          exact ⟨hT.1, hT.2.1.2, hT.2.2⟩
        · intro T _ _
          exact mul_nonneg (sq_nonneg _) (v05_vol_nonneg _)
    _ ≤ _ := hL R q.freq

lemma v05_LU_hg (P : Finset SquareTile) (D : EnergyLevels) (j : ℤ) (i : Fin (D.forest j).n)
    (hsub : D.layer j ⊆ P)
    (hgrid : ∀ i Q, Q ∈ P → Q.square.grid = ((D.forest j).top i).R.grid) :
    ∀ Q ∈ levelUnder D j i, Q.grid = ((D.forest j).top i).R.grid ∧
      Q.set ⊆ ((D.forest j).top i).R.set := by
  intro Q hQ
  simp only [levelUnder, Finset.mem_image, Finset.mem_filter] at hQ
  obtain ⟨T, ⟨hT, hTs, -⟩, rfl⟩ := hQ
  exact ⟨hgrid i T (hsub hT), hTs⟩

lemma v05_arith (B E : ℝ) (J : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ((pow2 J)^2/(8*(n:ℝ)^2))^(-2:ℤ) * ((Nat.factorial 2 : ℝ) * ((pow2 (J-6-n))^2)^2) *
      (B * (pow2 (J-6-n))^(-2:ℤ) * E) =
      B * E * (pow2 J)^(-2:ℤ) * ((n:ℝ)^4 * (1/4:ℝ)^n / 32) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : (0:ℝ) < (2:ℝ)^J := by positivity
  have hb : (0:ℝ) < (2:ℝ)^n := by positivity
  have h1 : pow2 (J-6-n) = (2:ℝ)^J / (64 * (2:ℝ)^n) := by
    unfold pow2
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num; ring
  have h4 : (1/4:ℝ)^n = 1 / ((2:ℝ)^n)^2 := by
    rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h1, h4]
  simp only [pow2, zpow_neg, zpow_ofNat]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Numerical facts for the stopping-square argument: the series `∑ j⁴ 4^{-j}` converges, and
    the explicit identities for `ε = 2^{-j} e/64`, `θ = e²/(8j²)`. -/
theorem v06c_stopping_square_numerics :
    Summable (fun j : ℕ ↦ ((j+1:ℕ):ℝ)^4*(4:ℝ)^(-((j+1:ℕ):ℤ))) ∧
    ∀ (e : ℝ) (j : ℕ), 0 < e → 1 ≤ j →
      let eps := (2:ℝ)^(-(j:ℤ))*e/64
      let θ := e^2/(8*(j:ℝ)^2)
      45*eps^2 ≤ 2*θ ∧ 2*eps^4/θ^2 = 128*(j:ℝ)^4/((64:ℝ)^4*(16:ℝ)^j) := by
  refine ⟨?_, ?_⟩
  · have h : Summable (fun n : ℕ ↦ (n:ℝ)^4 * (1/4:ℝ)^n) :=
      summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    convert h' using 1
    ext j
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  · intro e j he hj
    simp only
    have hy : (0:ℝ) < 2^j := by positivity
    have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hj2 : (j:ℝ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self
    rw [zpow_neg, zpow_natCast]
    constructor
    · have h4 : ((2:ℝ)^j)^2 ≥ (j:ℝ)^2 := by nlinarith
      have hj0 : (0:ℝ) < j := by linarith
      have eL : 45 * (((2:ℝ)^j)⁻¹ * e / 64)^2 = e^2 * (45 / (4096 * ((2:ℝ)^j)^2)) := by
        field_simp; ring
      have eR : 2 * (e^2 / (8 * (j:ℝ)^2)) = e^2 * (1 / (4 * (j:ℝ)^2)) := by
        field_simp; ring
      rw [eL, eR]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have h16 : (16:ℝ)^j = ((2:ℝ)^j)^4 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h16]
      field_simp
      ring

/-- Frequency multiplicity: finite subsets of all intervals satisfying the test have cardinal ≤ d. -/
theorem v06c_frequency_multiplicity (r : Fin 3) (k : ℤ) (ξ : ℝ) (d : ℕ)
    (ns : Finset ℤ)
    (hns : ∀ n ∈ ns, ξ ∈ (Cell.mk k n r).dilate d) : ns.card ≤ d := by
  have hp := pow2_pos k
  set z : ℝ := ξ / pow2 k - gridSign k * (r : ℕ) / 3 + ((d : ℝ) - 1) / 2
  have hsub : ns ⊆ Finset.Ioc (⌊z⌋ - d) ⌊z⌋ := by
    intro n hn
    have h := hns n hn
    simp only [Cell.dilate, Cell.center, Cell.length, Cell.left_eq, mem_Ico] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : (n : ℝ) ≤ z := by
      have : (n : ℝ) * pow2 k ≤ z * pow2 k := by simp only [z]; field_simp; linarith
      exact le_of_mul_le_mul_right this hp
    have e2 : z - d < n := by
      have : (z - d) * pow2 k < n * pow2 k := by simp only [z]; field_simp; linarith
      exact lt_of_mul_lt_mul_right this hp.le
    rw [Finset.mem_Ioc]
    constructor
    · have := Int.floor_le z
      have : ((⌊z⌋ - d : ℤ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast this
    · exact Int.le_floor.mpr e1
  calc ns.card ≤ (Finset.Ioc (⌊z⌋ - d) ⌊z⌋).card := Finset.card_le_card hsub
    _ = d := by simp

lemma v06_sum_cube (L : Finset SquareTile) (S : Finset (Cube 2)) (φ : SquareTile → Prop)
    (f : SquareTile → ℝ) (g : Cube 2 → ℝ) :
    ∑ K ∈ S, (∑ T ∈ L.filter (fun T ↦ T.square = K ∧ φ T), f T) * g K =
      ∑ T ∈ L.filter (fun T ↦ T.square ∈ S ∧ φ T), f T * g T.square := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := L.filter (fun T ↦ T.square ∈ S ∧ φ T)) (t := S)
    (g := SquareTile.square) (fun T hT ↦ (Finset.mem_filter.1 hT).2.1)]
  refine Finset.sum_congr rfl (fun K hK ↦ ?_)
  rw [Finset.sum_mul]
  have : (L.filter (fun T ↦ T.square ∈ S ∧ φ T)).filter (fun T ↦ T.square = K) =
      L.filter (fun T ↦ T.square = K ∧ φ T) := by
    ext T; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h4, h3⟩; exact ⟨⟨h1, h4 ▸ hK, h3⟩, h4⟩
  rw [this]
  refine Finset.sum_congr rfl (fun T hT ↦ ?_)
  rw [(Finset.mem_filter.1 hT).2.1]

lemma v06_cubeWeight_nonneg (D : EnergyLevels) (a : SquareTile → ℂ) (j : ℤ)
    (i : Fin (D.forest j).n) (R : Cube 2) : 0 ≤ cubeWeight D a j i R :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

lemma v06_LU_hg (P : Finset SquareTile) (D : EnergyLevels) (j : ℤ) (i : Fin (D.forest j).n)
    (hsub : D.layer j ⊆ P)
    (hgrid : ∀ i Q, Q ∈ P → Q.square.grid = ((D.forest j).top i).R.grid) :
    ∀ Q ∈ levelUnder D j i, Q.grid = ((D.forest j).top i).R.grid ∧
      Q.set ⊆ ((D.forest j).top i).R.set := by
  intro Q hQ
  simp only [levelUnder, Finset.mem_image, Finset.mem_filter] at hQ
  obtain ⟨T, ⟨hT, hTs, -⟩, rfl⟩ := hQ
  exact ⟨hgrid i T (hsub hT), hTs⟩

lemma v06_dil_sub (I : Cell) : I.dilate 3 ⊆ I.dilate 7 := by
  intro z hz
  have hL : 0 < I.length := pow2_pos _
  simp only [Cell.dilate, mem_Ico] at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

lemma v06_cell_ext (I I' : Cell) (h1 : I.k = I'.k) (h2 : I.index = I'.index)
    (h3 : I.grid = I'.grid) : I = I' := by
  cases I; cases I'; simp_all

lemma v06_cell_eq (I I' : Cell) (hk : I.k = I'.k) (hg : I.grid = I'.grid) (z : ℝ)
    (h : z ∈ I.set) (h' : z ∈ I'.set) : I = I' := by
  obtain ⟨k, n, g⟩ := I
  obtain ⟨k', n', g'⟩ := I'
  simp only at hk hg
  subst hk hg
  have := Cell.index_unique k g z n n' h h'
  subst this; rfl

lemma v06_tile_ext (p p' : Tile) (h1 : p.I = p'.I) (h2 : p.omega = p'.omega)
    (h3 : p.coarse = p'.coarse) (h4 : p.band = p'.band) : p = p' := by
  cases p; cases p'; simp_all

lemma v06_single (L : Finset SquareTile) (a : SquareTile → ℂ) (e : ℝ)
    (hL : SquareEnergyBound L a e) (Q : SquareTile) (hQ : Q ∈ L) : ‖a Q‖^2 ≤ e^2 := by
  have h := hL Q.square Q.vertical.omega.center
  have hl : 0 < Q.vertical.omega.length := pow2_pos _
  have hmem : Q ∈ L.filter (fun Q' ↦ Q'.square.set ⊆ Q.square.set ∧
      Q.vertical.omega.center ∈ Q'.vertical.omega.dilate 7) := by
    refine Finset.mem_filter.2 ⟨hQ, subset_rfl, ?_⟩
    simp only [Cell.dilate, mem_Ico]
    constructor <;> linarith
  have h2 := Finset.single_le_sum (f := fun Q ↦ ‖a Q‖^2 * Q.square.vol)
    (fun Q' _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (pow2_pos _).le _)) hmem
  have hv : 0 < Q.square.vol := pow_pos (pow2_pos _) _
  exact le_of_mul_le_mul_right (h2.trans h) hv

lemma v06_inv_sq (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, 1/(k:ℝ)^2 ≤ 2 - 1/(N:ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    have key : 1/((N:ℝ)+1)^2 ≤ 1/N - 1/((N:ℝ)+1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma v06_inv_sq_fin (Ns : Finset ℕ) (h : ∀ n ∈ Ns, 1 ≤ n) :
    ∑ n ∈ Ns, 1/(n:ℝ)^2 ≤ 2 := by
  rcases Ns.eq_empty_or_nonempty with he | hne
  · simp [he]
  set N := Ns.sup id with hN
  obtain ⟨m, hm⟩ := hne
  have hmN : m ≤ N := Finset.le_sup (f := id) hm
  have hN1 : 1 ≤ N := (h m hm).trans hmN
  have hsub : Ns ⊆ Finset.Icc 1 N := fun n hn ↦
    Finset.mem_Icc.2 ⟨h n hn, Finset.le_sup (f := id) hn⟩
  calc ∑ n ∈ Ns, 1/(n:ℝ)^2 ≤ ∑ n ∈ Finset.Icc 1 N, 1/(n:ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ 2 - 1/(N:ℝ) := v06_inv_sq N hN1
    _ ≤ 2 := by have : (0:ℝ) ≤ 1/(N:ℝ) := by positivity
                linarith

lemma v06_exists_point (S : Finset Tile) (Jc : Cell) (w : Tile → ℝ) (e2 : ℝ)
    (hS : ∀ p ∈ S, p.I.set ⊆ Jc.set)
    (h : e2 * Jc.length < ∑ p ∈ S, p.I.length * w p) :
    ∃ y ∈ Jc.set, e2 < ∑ p ∈ S, w p * ind p.I.set y := by
  by_contra hc
  push Not at hc
  have hJm : MeasurableSet Jc.set := measurableSet_Ico
  have hJl : 0 < Jc.length := pow2_pos _
  have hfin : volume Jc.set ≠ ∞ := by simp [Cell.set, Real.volume_Ico]
  set g : ℝ → ℝ := fun y ↦ ∑ p ∈ S, (p.I.set).indicator (fun _ ↦ w p) y with hg
  have hgeq : ∀ y, ∑ p ∈ S, w p * ind p.I.set y = g y := by
    intro y
    simp only [hg]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    by_cases hy : y ∈ p.I.set <;> simp [ind, hy]
  have hint1 : ∀ p ∈ S, IntegrableOn ((p.I.set).indicator (fun _ ↦ w p)) Jc.set := by
    intro p _
    exact (integrableOn_const hfin (by simp)).indicator measurableSet_Ico
  have hint : IntegrableOn g Jc.set := by
    simp only [hg]
    exact integrable_finsetSum _ hint1
  have hval : ∫ y in Jc.set, g y = ∑ p ∈ S, p.I.length * w p := by
    simp only [hg]
    rw [integral_finsetSum _ hint1]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [integral_indicator_const _ (show MeasurableSet p.I.set from measurableSet_Ico), Measure.real,
      Measure.restrict_apply (show MeasurableSet p.I.set from measurableSet_Ico), inter_eq_left.mpr (hS p hp)]
    have hl : 0 < p.I.length := pow2_pos _
    simp only [Cell.set, Real.volume_Ico, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  have hle : ∫ y in Jc.set, g y ≤ ∫ y in Jc.set, e2 :=
    setIntegral_mono_on hint (integrableOn_const hfin (by simp)) hJm
      (fun y hy ↦ (hgeq y) ▸ hc y hy)
  rw [hval, setIntegral_const, Measure.real] at hle
  simp only [Cell.set, Real.volume_Ico, smul_eq_mul] at hle
  rw [ENNReal.toReal_ofReal (by linarith)] at hle
  have : Jc.left + Jc.length - Jc.left = Jc.length := by ring
  rw [this] at hle
  linarith

lemma f08_mem_foldl (p : Tile) (L : List (Top × Finset Tile)) (acc : Finset Tile) :
    p ∈ L.foldl (fun acc t ↦ acc ∪ t.2) acc ↔ p ∈ acc ∨ ∃ t ∈ L, p ∈ t.2 := by
  induction L generalizing acc with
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

lemma f08_mem_removedBy (p : Tile) (L : List (Top × Finset Tile)) :
    p ∈ removedBy L ↔ ∃ t ∈ L, p ∈ t.2 := by
  unfold removedBy
  rw [f08_mem_foldl]
  simp

lemma f08_coverCost_append (L M : List (Top × Finset Tile)) :
    coverCost (L ++ M) = coverCost L + coverCost M := by
  unfold coverCost
  rw [List.map_append, List.sum_append]

lemma f08_energyBound_mono {P Q : Finset Tile} (h : P ⊆ Q) {b : Tile → ℂ} {e : ℝ}
    (hQ : EnergyBound Q b e) : EnergyBound P b e := by
  intro J ξ
  refine le_trans ?_ (hQ J ξ)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
    (fun _ _ _ ↦ by positivity)

lemma f09_coverCost_nonneg (L : List (Top × Finset Tile)) : 0 ≤ coverCost L := by
  unfold coverCost
  refine List.sum_nonneg (fun y hy ↦ ?_)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy
  unfold Cell.length pow2; positivity

/-- Exhaustion: removals valid on an increasing measurable exhaustion, with uniformly
bounded cost, glue (by a pointwise near-minimal selection) to one removal. -/
lemma f09_exhaust (P : Finset Tile) (b : ℝ → Tile → ℂ) (e K : ℝ) (hK : 0 ≤ K)
    (X : ℕ → Set ℝ) (hXm : ∀ M, MeasurableSet (X M)) (hXmono : Monotone X)
    (hXcov : ∀ x, ∃ M, x ∈ X M)
    (T : ℕ → ℝ → List (Top × Finset Tile))
    (hTm : ∀ M, Measurable (fun x ↦ coverCost (T M x)))
    (hTi : ∀ M, Integrable (fun x ↦ coverCost (T M x)))
    (hTcov : ∀ M x, TreeCover (removedBy (T M x)) (T M x))
    (hTms : ∀ M, ∀ p ∈ P, MeasurableSet {x | p ∈ removedBy (T M x)})
    (hTae : ∀ M, ∀ᵐ x ∂volume, x ∈ X M → EnergyBound (P \ removedBy (T M x)) (b x) e)
    (hTle : ∀ M, (∫ x, coverCost (T M x)) ≤ K) :
    FiberRemoval P b e (6*K) := by
  set f : ℕ → ℝ → ℝ := fun M x ↦ coverCost (T M x) with hfdef
  have hf0 : ∀ M x, 0 ≤ f M x := fun M x ↦ f09_coverCost_nonneg _
  set g : ℕ → ℝ → ℝ≥0∞ := fun M x ↦ if x ∈ X M then ENNReal.ofReal (f M x) else ⊤ with hgdef
  have hgm : ∀ M, Measurable (g M) := fun M ↦
    Measurable.ite (hXm M) (hTm M).ennreal_ofReal measurable_const
  set m : ℝ → ℝ≥0∞ := fun x ↦ ⨅ M, g M x with hmdef
  have hmm : Measurable m := Measurable.iInf hgm
  have hmint : ∫⁻ x, m x ≤ ENNReal.ofReal K := by
    have hpt : ∀ x, m x = ⨆ M, (X M).indicator m x := by
      intro x
      refine le_antisymm ?_ (iSup_le fun M ↦ indicator_le_self _ _ x)
      obtain ⟨M0, hM0⟩ := hXcov x
      exact le_iSup_of_le M0 (by rw [indicator_of_mem hM0])
    calc ∫⁻ x, m x = ∫⁻ x, ⨆ M, (X M).indicator m x := lintegral_congr hpt
      _ = ⨆ M, ∫⁻ x, (X M).indicator m x :=
          lintegral_iSup (fun M ↦ hmm.indicator (hXm M))
            (fun M N h x ↦ indicator_le_indicator_of_subset (hXmono h) (fun _ ↦ zero_le) x)
      _ ≤ ENNReal.ofReal K := by
          refine iSup_le fun M ↦ ?_
          calc ∫⁻ x, (X M).indicator m x ≤ ∫⁻ x, ENNReal.ofReal (f M x) := by
                refine lintegral_mono fun x ↦ ?_
                by_cases hx : x ∈ X M
                · rw [indicator_of_mem hx]
                  refine (iInf_le _ M).trans ?_
                  simp only [hgdef, ite_eq_left hx, le_refl]
                · rw [indicator_of_notMem hx]; exact zero_le
            _ = ENNReal.ofReal (∫ x, f M x) :=
                (ofReal_integral_eq_lintegral_ofReal (hTi M)
                  (Eventually.of_forall (hf0 M))).symm
            _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (hTle M)
  set w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (K * (1 + x^2)⁻¹) with hwdef
  have hwm : Measurable w :=
    (by fun_prop : Measurable fun x : ℝ ↦ K * (1 + x^2)⁻¹).ennreal_ofReal
  have hwint : ∫⁻ x, w x = ENNReal.ofReal (K * Real.pi) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul K)
      (Eventually.of_forall fun x ↦ by positivity), integral_const_mul,
      integral_univ_inv_one_add_sq]
  set S : ℕ → Set ℝ := fun M ↦
    {x | x ∈ X M ∧ ENNReal.ofReal (f M x) ≤ 2 * m x + w x} with hSdef
  have hSm : ∀ M, MeasurableSet (S M) := fun M ↦
    (hXm M).inter (measurableSet_le (hTm M).ennreal_ofReal
      ((measurable_const.mul hmm).add hwm))
  set Z : Set ℝ := ⋃ M, S M with hZdef
  have hZm : MeasurableSet Z := MeasurableSet.iUnion hSm
  have hzero : ∀ᵐ x ∂volume, ∀ M, K = 0 → f M x = 0 := by
    refine ae_all_iff.2 fun M ↦ ?_
    by_cases hK0 : K = 0
    · have h0 : ∫ x, f M x = 0 :=
        le_antisymm (hK0 ▸ hTle M) (integral_nonneg (hf0 M))
      have := (integral_eq_zero_iff_of_nonneg (fun x ↦ hf0 M x) (hTi M)).1 h0
      filter_upwards [this] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h ↦ absurd h hK0
  have hZ : ∀ᵐ x ∂volume, x ∈ Z := by
    filter_upwards [hzero] with x hx
    obtain ⟨M0, hM0⟩ := hXcov x
    by_cases hK0 : K = 0
    · refine mem_iUnion.2 ⟨M0, hM0, ?_⟩
      rw [hx M0 hK0, ENNReal.ofReal_zero]; exact zero_le
    · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      have hw : 0 < w x := ENNReal.ofReal_pos.2 (by positivity)
      have hmt : m x < ⊤ := lt_of_le_of_lt (iInf_le _ M0)
        (by simp only [hgdef, ite_eq_left hM0]; exact ENNReal.ofReal_lt_top)
      have hlt : m x < 2 * m x + w x := by
        calc m x < m x + w x := ENNReal.lt_add_right hmt.ne hw.ne'
          _ ≤ 2 * m x + w x := by
              gcongr
              rw [two_mul]; exact le_self_add
      obtain ⟨M, hM⟩ := iInf_lt_iff.1 hlt
      have hXM : x ∈ X M := by
        by_contra h
        simp only [hgdef, ite_eq_right h] at hM
        exact not_top_lt hM
      refine mem_iUnion.2 ⟨M, hXM, ?_⟩
      have : g M x = ENNReal.ofReal (f M x) := ite_eq_left hXM
      rw [← this]; exact hM.le
  set p : ℕ → ℝ → Prop := fun n x ↦ x ∈ S n ∨ (x ∉ Z ∧ n = 0) with hpdef
  have hp : ∀ x, ∃ n, p n x := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨hx, rfl⟩⟩
  have hpm : ∀ n, MeasurableSet {x | p n x} := fun n ↦
    (hSm n).union (hZm.compl.inter (MeasurableSet.const _))
  set N : ℝ → ℕ := fun x ↦ Nat.find (hp x) with hNdef
  have hcm : Measurable (fun x ↦ coverCost (T (N x) x)) :=
    Measurable.find (f := fun n x ↦ coverCost (T n x)) hTm hpm hp
  have hNS : ∀ x ∈ Z, x ∈ S (N x) := by
    intro x hx
    rcases Nat.find_spec (hp x) with h | h
    · exact h
    · exact absurd hx h.1
  have hlin : ∫⁻ x, ENNReal.ofReal (coverCost (T (N x) x)) ≤ ENNReal.ofReal (6 * K) := by
    calc ∫⁻ x, ENNReal.ofReal (coverCost (T (N x) x)) ≤ ∫⁻ x, (2 * m x + w x) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hZ] with x hx
          exact (hNS x hx).2
      _ = 2 * (∫⁻ x, m x) + ∫⁻ x, w x := by
          rw [lintegral_add_left (μ := (volume : Measure ℝ)) (f := fun x ↦ 2 * m x) (measurable_const.mul hmm), lintegral_const_mul (μ := (volume : Measure ℝ)) _ hmm]
      _ ≤ 2 * ENNReal.ofReal K + ENNReal.ofReal (K * Real.pi) := by
          rw [hwint]; gcongr
      _ = ENNReal.ofReal (2 * K + K * Real.pi) := by
          rw [ENNReal.ofReal_add (by linarith) (mul_nonneg hK Real.pi_pos.le), ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (6 * K) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [Real.pi_le_four]
  have hc0 : ∀ x, 0 ≤ coverCost (T (N x) x) := fun x ↦ f09_coverCost_nonneg _
  have hint : Integrable (fun x ↦ coverCost (T (N x) x)) := by
    refine ⟨hcm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hc0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨fun x ↦ T (N x) x, hcm, hint, fun x ↦ hTcov _ x, ?_, ?_, ?_⟩
  · intro q hq
    have hmeas : Measurable (fun x ↦ if q ∈ removedBy (T (N x) x) then (1:ℝ) else 0) :=
      Measurable.find (f := fun n x ↦ if q ∈ removedBy (T n x) then (1:ℝ) else 0)
        (fun n ↦ Measurable.ite (hTms n q hq) measurable_const measurable_const) hpm hp
    have : {x | q ∈ removedBy (T (N x) x)} =
        (fun x ↦ if q ∈ removedBy (T (N x) x) then (1:ℝ) else 0) ⁻¹' {1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs with h <;> simp [h]
    rw [this]; exact hmeas (measurableSet_singleton 1)
  · filter_upwards [hZ, ae_all_iff.2 hTae] with x hxZ hx
    exact hx (N x) (hNS x hxZ).1
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hc0) hcm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

end RectangleFourierSum.Internal
