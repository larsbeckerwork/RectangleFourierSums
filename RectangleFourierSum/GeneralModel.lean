module

public import RectangleFourierSum.Grids

@[expose] public section

/-! # Generalized tile model

Generalized tile classes: an orientation `σ = ±1`, a separation `c`, and lower
frequency intervals on one fixed shifted grid.  The original tile model is the case
`σ = 1`, integer `c`, grid `0`.

`finite_rational_separation_classes` produces finitely many separation classes: an
orientation `σ = ±1`, a
separation `c ∈ ⅓ℤ` with `512 ≤ c < 2048`, and lower frequency intervals
`ω - σ c / h` that are cells of one fixed shifted grid `a` (the "common nested
lower grid"). A fixed lower cell grid also fixes the parity of the admissible
scales whenever `a ≠ 0`.

The original model of `Definitions.lean` (`Universe`, `ValidTile`,
`Tile.lower`) is the case `σ = 1`, integer `c`, lower grid `0`;
`Universe.toGen` proves this.

Upper (`omega`) and coarse intervals keep their original grids. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-- The lower interval `ω - σ c / |I|`. -/
def Tile.lowerS (σ c : ℝ) (p : Tile) : Set ℝ :=
  {ξ | ξ + σ * c / p.I.length ∈ p.omega.set}

/-- `ValidTile` with an orientation: the reflected lower interval must also
    have its threefold dilate inside the coarse interval. -/
def ValidTileS (σ c : ℝ) (p : Tile) : Prop :=
  13 ≤ p.I.k ∧ p.omega.k = -p.I.k ∧ p.omega.grid = 0 ∧
  p.omega.set ⊆ Icc 1 4 ∧ p.coarse.k = 14 - p.I.k ∧
  p.omega.dilate 7 ⊆ p.coarse.set ∧
  {ξ | ξ + σ * c / p.I.length ∈ p.omega.dilate 3} ⊆ p.coarse.set

/-- A fixed separation class of `finite_rational_separation_classes`: orientation `σ`, rational separation `c`,
    and the common lower grid `a`. -/
def GenUniverse (σ c : ℝ) (a : Fin 3) (P : Finset Tile) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ 512 ≤ c ∧ c < 2048 ∧ (∃ z : ℤ, 3 * c = z) ∧
  (∀ p ∈ P, ValidTileS σ c p) ∧
  (∃ r s : Fin 3, ∀ p ∈ P, p.I.grid = r ∧ p.coarse.grid = s ∧ p.band = 0) ∧
  ∀ p ∈ P, ∃ n : ℤ, p.lowerS σ c = (Cell.mk p.omega.k n a).set

lemma Tile.lowerS_one (c : ℝ) (p : Tile) : p.lowerS 1 c = p.lower c := by
  ext ξ; simp [Tile.lowerS, Tile.lower]

lemma ValidTile.toS {c : ℝ} {p : Tile} (h : ValidTile c p) : ValidTileS 1 c p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, by simpa using h7⟩

/-- `c / |I| = c * |ω|` for a valid tile. -/
lemma div_I_length_eq {p : Tile} (hk : p.omega.k = -p.I.k) (c : ℝ) :
    c / p.I.length = c * p.omega.length := by
  show c / pow2 p.I.k = c * pow2 p.omega.k
  rw [hk]; unfold pow2; rw [zpow_neg, div_eq_mul_inv]

/-- The original model is the class `σ = 1`, integer `c`, lower grid `0`. -/
theorem Universe.toGen {c : ℝ} {P : Finset Tile} (h : Universe c P) :
    GenUniverse 1 c 0 P := by
  obtain ⟨hc1, hc2, ⟨z, hz⟩, hval, hgrid⟩ := h
  refine ⟨Or.inl rfl, hc1, hc2, ⟨3 * z, by rw [hz]; push_cast; ring⟩,
    fun p hp ↦ (hval p hp).toS, hgrid, fun p hp ↦ ?_⟩
  obtain ⟨-, hk, hg, -⟩ := hval p hp
  refine ⟨p.omega.index - z, ?_⟩
  have homega : p.omega = Cell.mk p.omega.k p.omega.index 0 := by
    cases hpo : p.omega; simp only [hpo] at hg; simp [hg]
  ext ξ
  simp only [Tile.lowerS, one_mul, mem_ofPred_eq, div_I_length_eq hk]
  rw [homega]
  simp only [Cell.set_eq, Cell.left_eq, mem_Ico, Fin.val_zero, Nat.cast_zero, mul_zero,
    zero_div, add_zero, Cell.length]
  rw [hz]; push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [pow2_pos p.omega.k]

/-! ### Two-tree frequency disjointness in the generalized model -/

/-- Two-tree frequency disjointness, generalized: for either orientation, the lower supports of a
    two-tree sit at signed distance `≈ c/|I|` below/above `ξ`, and distinct
    frequency cells have disjoint lower supports. -/
theorem two_tree_frequency_disjoint_gen (σ c ξ : ℝ) (a : Fin 3) (P : Finset Tile)
    (hP : GenUniverse σ c a P) (hξ : ∀ p ∈ P, ξ ∈ p.omega.dilate 7) :
    (∀ p ∈ P, ∀ η ∈ p.lowerS σ c,
      (c-4)/p.I.length ≤ σ*(ξ-η) ∧ σ*(ξ-η) ≤ (c+4)/p.I.length) ∧
    ∀ p ∈ P, ∀ q ∈ P, p.omega ≠ q.omega → Disjoint (p.lowerS σ c) (q.lowerS σ c) := by
  obtain ⟨hσ, hc1, hc2, -, hval, -, -⟩ := hP
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have cell_ext : ∀ I J : Cell, I.k = J.k → I.index = J.index → I.grid = J.grid → I = J := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2 h3
    simp only at h1 h2 h3
    rw [h1, h2, h3]
  have hlen : ∀ p ∈ P, p.omega.length = 1 / p.I.length := by
    intro p hp
    obtain ⟨-, hk, -⟩ := hval p hp
    simp only [Cell.length, pow2, hk, zpow_neg, one_div]
  -- the signed offset `σ * (ξ - η) - c/|I|` lies in `(-4/|I|, 4/|I|]`
  have part1 : ∀ p ∈ P, ∀ η ∈ p.lowerS σ c,
      (c-4)/p.I.length ≤ σ*(ξ-η) ∧ σ*(ξ-η) ≤ (c+4)/p.I.length := by
    intro p hp η hη
    have hL : 0 < p.I.length := pow2_pos _
    have hl := hlen p hp
    have hx := hξ p hp
    simp only [Tile.lowerS, mem_ofPred_eq, Cell.set, mem_Ico] at hη
    simp only [Cell.dilate, Cell.center, mem_Ico] at hx
    rw [hl] at hη hx
    set u := 1 / p.I.length
    have hu : 0 < u := by positivity
    have e0 : σ * c / p.I.length = σ * c * u := by simp only [u]; ring
    rw [e0] at hη
    -- ξ - η - σ c u ∈ (-4u, 4u]
    have d1 : -4*u < ξ - η - σ*c*u := by linarith [hη.2, hx.1]
    have d2 : ξ - η - σ*c*u ≤ 4*u := by linarith [hη.1, hx.2]
    have e1 : (c-4)/p.I.length = c*u - 4*u := by simp only [u]; ring
    have e2 : (c+4)/p.I.length = c*u + 4*u := by simp only [u]; ring
    rw [e1, e2]
    rcases hσ with rfl | rfl
    · constructor <;> linarith
    · constructor <;> linarith
  refine ⟨part1, ?_⟩
  intro p hp q hq hne
  rw [Set.disjoint_left]
  intro η hηp hηq
  obtain ⟨-, hpk, hpg, -⟩ := hval p hp
  obtain ⟨-, hqk, hqg, -⟩ := hval q hq
  have sep : ∀ p ∈ P, ∀ q ∈ P, p.I.k < q.I.k → η ∈ p.lowerS σ c → η ∈ q.lowerS σ c → False := by
    intro p hp q hq hlt hηp hηq
    have hle : p.I.length ≤ q.I.length / 2 := by
      simp only [Cell.length]
      rw [← pow2_sub_one]
      unfold pow2
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hLp : 0 < p.I.length := pow2_pos _
    have hLq : 0 < q.I.length := pow2_pos _
    have a := (part1 p hp η hηp).1
    have b := (part1 q hq η hηq).2
    have : 2*(c-4)/q.I.length ≤ (c-4)/p.I.length := by
      rw [div_le_div_iff₀ hLq hLp]; nlinarith
    have : (c+4)/q.I.length < 2*(c-4)/q.I.length := by
      rw [div_lt_div_iff_of_pos_right hLq]; linarith
    linarith
  rcases lt_trichotomy p.I.k q.I.k with hlt | heq | hgt
  · exact sep p hp q hq hlt hηp hηq
  · -- same scale: the lower supports are translates of distinct cells by one amount
    have hk' : p.omega.k = q.omega.k := by rw [hpk, hqk, heq]
    have hlen' : p.I.length = q.I.length := by simp [Cell.length, heq]
    have hidx : p.omega.index ≠ q.omega.index := by
      intro h; apply hne
      exact cell_ext _ _ hk' h (hpg.trans hqg.symm)
    simp only [Tile.lowerS, mem_ofPred_eq] at hηp hηq
    rw [hlen'] at hηp
    have hp' : p.omega = Cell.mk p.omega.k p.omega.index 0 := cell_ext _ _ rfl rfl hpg
    have hq' : q.omega = Cell.mk p.omega.k q.omega.index 0 := cell_ext _ _ hk'.symm rfl hqg
    rw [hp'] at hηp; rw [hq'] at hηq
    exact hidx (Cell.index_unique _ _ _ _ _ hηp hηq)
  · exact sep q hq p hp hgt hηq hηp

end RectangleFourierSum.Internal
