module

public import RectangleFourierSum.Discretization.PacketFrame

@[expose] public section

/-! # Generalized finite models and energy estimates

The generalized finite model, its four orientations, energy decompositions,
one- and two-dimensional Bessel bounds, and the general-curve remainder envelope.
Anisotropic dilation maps are shared by the tree and cone proofs. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform

namespace RectangleFourierSum.Internal.Discretization
open RectangleFourierSum.Internal.LpTorus
open RectangleFourierSum RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-! ### The generalized finite model -/

/-- The center of the oriented lower interval `ω - σc/|I|`. -/
def lowerCenterS (σ c : ℝ) (p : Tile) : ℝ := p.omega.center - σ * c / p.I.length

/-- `PacketFamily` for a generalized class: packets adapted at the oriented lower center
    with Fourier support in the oriented lower interval. -/
def GenPacketFamily (A σ c : ℝ) (a : Fin 3) (P : Finset Tile)
    (φ : Tile → SchwartzMap ℝ ℂ) : Prop :=
  GenUniverse σ c a P ∧ 0 < A ∧ ∀ p ∈ P,
    Adapted1 A p.I (lowerCenterS σ c p) (φ p) ∧ tsupport (fourier1 (φ p)) ⊆ p.lowerS σ c

/-- The finite model with vertical selector `N` (tile chosen by `N(x) ∈ ω_p`) and
    horizontal modulation `γ(N(x))`, held fixed while the coefficient is formed. -/
def genFiniteModel (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (P : Finset Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (N : Plane → ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∑ p ∈ P, if N x ∈ p.omega.set then
    coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length (γ (N x))) f
      (point (x 0) y)) (φ p) * ψ p (x 1)
  else 0

/-- The vertical Fourier-series phase `e^{π i ν |I| (N - c(ω))}` of
    `selector_cell_fourier_modes`. -/
def genFiniteModelMode (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (P : Finset Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (N : Plane → ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∑ p ∈ P, character ((ν : ℝ) * p.I.length * (N x - p.omega.center) / 2) *
    genFiniteModel Φ γ {p} φ ψ N f x

/-- `x ↦ (2^{e₀ℓ} x₁, 2^{e₁ℓ} x₂)`; `(e₀,e₁) = (1,2)` is `parabolicDilation`, and
    `(2,1)` is its coordinate interchange. -/
def anisoDilation (e₀ e₁ ell : ℤ) (x : Plane) : Plane :=
  point (pow2 (e₀ * ell) * x 0) (pow2 (e₁ * ell) * x 1)

/-- The multiband generalized model; mirrors `multibandModel` with the vertical selector
    rescaled by `2^{-e₁ℓ}`. -/
def genMultibandModel {n : ℕ} (ν : ℤ) (Φ : ℝ → ℂ) (γ : ℝ → ℝ) (e₀ e₁ : ℤ)
    (ell : Fin n → ℤ) (P : Fin n → Finset Tile) (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ)
    (f : Fin n → SchwartzMap Plane ℂ) (band : Plane → Fin n) (N : Plane → ℝ) (x : Plane) : ℂ :=
  let i := band x
  genFiniteModelMode ν Φ γ (P i) (φ i) (ψ i)
    (fun u ↦ pow2 (-(e₁ * ell i)) * N (anisoDilation e₀ e₁ (-ell i) u))
    (fun u ↦ f i (anisoDilation e₀ e₁ (-ell i) u)) (anisoDilation e₀ e₁ (ell i) x)

/-- `RestrictedModelBound` for the class `(σ, c, a)`, curve `γ`, dilation exponents
    `(e₀, e₁)`, and unit-band vertical selector range `[1, Nmax]`. -/
def GenRestrictedModelBound (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ)
    (Nmax B p p₀ C : ℝ) (Φ : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (F G : Set Plane),
    finitePositive F → finitePositive G →
    ((p < 2 ∧ volume F ≤ volume G) ∨ (2 < p ∧ volume G ≤ volume F)) →
    (∑ i, l2Sq (f i)) ≤ B * volumeR F →
    MemLp (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume →
    eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ≤
      ENNReal.ofReal B * (volume F) ^ (1/p₀) →
    ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G ∧ volume G / 2 ≤ volume G' ∧
      ∀ (ν : ℤ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile)
        (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (band : Plane → Fin n) (N : Plane → ℝ)
        (g : Plane → ℂ),
      (∀ i, GenPacketFamily A σ c a (P i) (φ i) ∧ GenPacketFamily A σ c a (P i) (ψ i)) →
      (∀ i, MeasurableSet {x | band x = i}) → Measurable N →
      (∀ x, pow2 (-(e₁ * ell (band x))) * N x ∈ Icc 1 Nmax) → Measurable g → dominated g G' →
      ‖coeff (genMultibandModel ν Φ γ e₀ e₁ ell P φ ψ f band N) g‖ ≤
        C * (1 + |(ν : ℝ)|) * (volumeR F) ^ (1/p) * (volumeR G) ^ (1 - 1/p)

/-- A curve orientation of `four_orientation_finite_model_bound`: `σ`, `γ`, band dilation exponents, and selector range. -/
structure Orientation where
  σ : ℝ
  γ : ℝ → ℝ
  e₀ : ℤ
  e₁ : ℤ
  Nmax : ℝ

/-- The four orientations `(1,√·)`, `(-1,-√·)` (original coordinates, `N ∈ [1,4]`) and
    `(1,(·)²)`, `(-1,-(·)²)` (interchanged coordinates, `N ∈ [1,2]`). -/
def orientations : List Orientation :=
  [⟨1, Real.sqrt, 1, 2, 4⟩, ⟨-1, fun N ↦ -Real.sqrt N, 1, 2, 4⟩,
   ⟨1, fun N ↦ N ^ 2, 2, 1, 2⟩, ⟨-1, fun N ↦ -N ^ 2, 2, 1, 2⟩]

/-- Uniform finite-model bounds for every class `(σ, c, a)` of
    `finite_rational_separation_classes` and every orientation in `orientations`. -/
def AllGenFiniteModelBounds (p p₀ : ℝ) : Prop :=
  ∀ o ∈ orientations, ∀ (A B c : ℝ) (a : Fin 3) (Φ : ℝ → ℂ), 0 < A → 0 < B →
    512 ≤ c → c < 2048 → smoothCompact Φ (Ioo (-8) 8) → (∀ u ∈ Icc (-4 : ℝ) 4, Φ u = 1) →
    ∃ C > 0, GenRestrictedModelBound A o.σ c a o.γ o.e₀ o.e₁ o.Nmax B p p₀ C Φ

lemma k10_ud (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) 5) : UniqueDiffWithinAt ℝ (Icc (1/2 : ℝ) 5) x :=
  uniqueDiffOn_Icc (by norm_num) x hx

lemma k10_sqrt_bounds (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) 5) :
    1/5 ≤ 1 / (2 * Real.sqrt x) ∧ 1 / (2 * Real.sqrt x) ≤ 10 := by
  obtain ⟨h1, h2⟩ := hx
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hup : Real.sqrt x ≤ 5/2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hlo : (1/20 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

lemma k10_curve_sqrt : OrientedCurve 1 Real.sqrt := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro x hx
    exact (Real.contDiffAt_sqrt (by linarith [hx.1])).contDiffWithinAt
  · intro x hx
    have hd : derivWithin Real.sqrt (Icc (1/2 : ℝ) 5) x = 1 / (2 * Real.sqrt x) :=
      ((Real.hasDerivAt_sqrt (by linarith [hx.1])).hasDerivWithinAt).derivWithin (k10_ud x hx)
    rw [hd, one_mul]; exact k10_sqrt_bounds x hx

lemma k10_curve_negsqrt : OrientedCurve (-1) (fun N ↦ -Real.sqrt N) := by
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · intro x hx
    exact (Real.contDiffAt_sqrt (by linarith [hx.1])).neg.contDiffWithinAt
  · intro x hx
    have hd : derivWithin (fun N ↦ -Real.sqrt N) (Icc (1/2 : ℝ) 5) x = -(1 / (2 * Real.sqrt x)) :=
      ((Real.hasDerivAt_sqrt (by linarith [hx.1])).neg.hasDerivWithinAt).derivWithin (k10_ud x hx)
    rw [hd, neg_one_mul, neg_neg]; exact k10_sqrt_bounds x hx

lemma k10_curve_sq : OrientedCurve 1 (fun N ↦ N ^ 2) := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · exact (contDiff_id.pow 2).contDiffOn
  · intro x hx
    have hd : derivWithin (fun N : ℝ ↦ N ^ 2) (Icc (1/2 : ℝ) 5) x = 2 * x := by
      have := ((hasDerivAt_pow 2 x).hasDerivWithinAt (s := Icc (1/2 : ℝ) 5)).derivWithin (k10_ud x hx)
      rw [this]; norm_num
    rw [hd]; obtain ⟨h1, h2⟩ := hx; constructor <;> linarith

lemma k10_curve_negsq : OrientedCurve (-1) (fun N ↦ -N ^ 2) := by
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · exact (contDiff_id.pow 2).neg.contDiffOn
  · intro x hx
    have hd : derivWithin (fun N : ℝ ↦ -N ^ 2) (Icc (1/2 : ℝ) 5) x = -(2 * x) := by
      have := ((hasDerivAt_pow 2 x).neg.hasDerivWithinAt (s := Icc (1/2 : ℝ) 5)).derivWithin (k10_ud x hx)
      rw [show (fun N : ℝ ↦ -N ^ 2) = -(fun N : ℝ ↦ N ^ 2) from rfl, this]; norm_num
    rw [hd]; obtain ⟨h1, h2⟩ := hx; constructor <;> linarith

/-- Each listed orientation satisfies the curve hypotheses `OrientedCurve`, has one of the
    two admissible exponent pairs, and its selector range lies in `[1,4]`. -/
theorem orientations_admissible : ∀ o ∈ orientations,
    OrientedCurve o.σ o.γ ∧ ((o.e₀ = 1 ∧ o.e₁ = 2) ∨ (o.e₀ = 2 ∧ o.e₁ = 1)) ∧
      1 ≤ o.Nmax ∧ o.Nmax ≤ 4 := by
  intro o ho
  simp only [orientations, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · exact ⟨k10_curve_sqrt, by norm_num⟩
  · exact ⟨k10_curve_negsqrt, by norm_num⟩
  · exact ⟨k10_curve_sq, by norm_num⟩
  · exact ⟨k10_curve_negsq, by norm_num⟩

/-- Helper: shrinking the selector range weakens the bound. -/
theorem genRestrictedModelBound_mono_range (A σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (e₀ e₁ : ℤ)
    (N₁ N₂ B p p₀ C : ℝ) (Φ : ℝ → ℂ) (hN : N₁ ≤ N₂)
    (h : GenRestrictedModelBound A σ c a γ e₀ e₁ N₂ B p p₀ C Φ) :
    GenRestrictedModelBound A σ c a γ e₀ e₁ N₁ B p p₀ C Φ := by
  intro n f F G hF hG hreg hl2 hmem henv
  obtain ⟨G', hG'm, hG'G, hG'v, hb⟩ := h n f F G hF hG hreg hl2 hmem henv
  refine ⟨G', hG'm, hG'G, hG'v, ?_⟩
  intro ν ell P φ ψ band N g hpk hband hN' hsel hg hdom
  exact hb ν ell P φ ψ band N g hpk hband hN'
    (fun x ↦ ⟨(hsel x).1, (hsel x).2.trans hN⟩) hg hdom

/-! ### Generalized energy and local-packing interfaces -/

/-- Square tile universe for a generalized class. -/
def GenSquareUniverse (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) : Prop :=
  GenUniverse σ c a (P.image SquareTile.vertical) ∧
  (∀ Q ∈ P, Q.horizontal.k = Q.vertical.I.k) ∧
  ∃ r : Fin 3, ∀ Q ∈ P, Q.horizontal.grid = r

/-- Square packet family for a generalized class: horizontal center `γ(c(ω))`,
    horizontal Fourier radius `Rw/|I|` (the fixed radius replacing 2600), and vertical
    support in the oriented lower interval. -/
def GenSquarePacketFamily (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P : Finset SquareTile)
    (ψ : SquareTile → SchwartzMap Plane ℂ) : Prop :=
  GenSquareUniverse σ c a P ∧ 0 < A ∧ ∀ Q ∈ P,
    Adapted2 A Q (point (γ Q.vertical.omega.center) (lowerCenterS σ c Q.vertical)) (ψ Q) ∧
    tsupport (fourier2 (ψ Q)) ⊆
      {ξ | |ξ 0 - γ Q.vertical.omega.center| ≤ Rw / Q.vertical.I.length ∧
        ξ 1 ∈ Q.vertical.lowerS σ c}

/-- Ordered selection of trees, with the top frequencies ordered by `σ` (greatest first
    when `σ = -1`). -/
def FullOrderedSelectionS (σ : ℝ) (P : Finset SquareTile) (F : SquareForest) : Prop :=
  (∀ i Q, Q ∈ P → Q.square.grid = (F.top i).R.grid) ∧
  (∀ i j, i ≤ j → σ * (F.top i).freq ≤ σ * (F.top j).freq) ∧
  ∀ i Q, Q ∈ F.tiles i ↔ Q ∈ P ∧ (∀ j, j < i → Q ∉ F.tiles j) ∧
    Q.square.set ⊆ (F.top i).R.set ∧ (F.top i).freq ∈ Q.vertical.coarse.set

/-- Strong disjointness of a forest, with the oriented lower intervals. -/
def StrongDisjointS (F : SquareForest) (σ c : ℝ) : Prop :=
  ∀ i j Q₁ Q₂, Q₁ ∈ squareTwo (F.tiles i) (F.top i) →
    Q₂ ∈ squareTwo (F.tiles j) (F.top j) → Q₁.vertical.I.k < Q₂.vertical.I.k →
    (Q₁.vertical.lowerS σ c ∩ Q₂.vertical.lowerS σ c).Nonempty →
    i ≠ j ∧ Disjoint Q₁.square.set (F.top j).R.set

/-- The reflected demodulated support `σ[-(c+4)/s, -(c-4)/s]`. -/
def reflSupport (σ c s : ℝ) : Set ℝ := {ξ | (c - 4) / s ≤ -(σ * ξ) ∧ -(σ * ξ) ≤ (c + 4) / s}

/-- The two-dimensional energy decomposition for generalized classes. -/
def K13_e06 : Prop :=
  ∀ (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ), OrientedCurve σ γ → ∃ C > 0,
    ∀ (P : Finset SquareTile) (ψ : SquareTile → SchwartzMap Plane ℂ) (g : Plane → ℂ),
    GenSquarePacketFamily A Rw σ c a γ P ψ → MemLp g 2 volume →
    ∃ D : EnergyLevels, EnergyLevelsSpec P (squareCoeff g ψ) (l2Sq g) C D

/-- The one-dimensional energy decomposition for generalized classes. -/
def K13_e07 : Prop :=
  ∀ (A σ c : ℝ) (a : Fin 3), ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (h : ℝ → ℂ) (e : ℝ),
    GenPacketFamily A σ c a P φ → MemLp h 2 volume → 0 < e →
    ∃ tops : List (Top × Finset Tile), TreeCover (removedBy tops) tops ∧
      coverCost tops ≤ C * e ^ (-2 : ℤ) * l2Sq h ∧
      EnergyBound (P \ removedBy tops) (fun p ↦ coeff h (φ p)) e

/-- Kernel bounds and Bessel inequality for one-dimensional packet kernels with reflected
    demodulated support. -/
def K13_v16a : Prop :=
  ∀ (A σ c : ℝ), 0 < A → (σ = 1 ∨ σ = -1) → 512 ≤ c → c < 2048 →
    ∃ C > 0, ∀ (P : Finset (Cube 1)) (φ : Cell → SchwartzMap ℝ ℂ), OneGrid P →
      (∀ Q ∈ P, Adapted1 A (Q.axis 0) 0 (φ (Q.axis 0)) ∧
        tsupport (fourier1 (φ (Q.axis 0))) ⊆ reflSupport σ c Q.side) →
      KernelBounds (packetKernel1 P φ) C ∧ KernelBessel (packetKernel1 P φ) C

/-- Kernel bounds and Bessel inequality for two-dimensional packet kernels with reflected
    support, uniformly over horizontal Schwartz kernels with
    bounded seminorms (no Fourier support condition at zero). -/
def K13_v16b : Prop :=
  ∀ (A σ c : ℝ), 0 < A → (σ = 1 ∨ σ = -1) → 512 ≤ c → c < 2048 →
    ∃ N₀ : ℕ, ∀ M : ℝ, ∃ C > 0, ∀ Φ : SchwartzMap ℝ ℂ,
      (∀ k n : ℕ, k ≤ N₀ → n ≤ N₀ → SchwartzMap.seminorm ℝ k n Φ ≤ M) →
      ∀ (P : Finset (Cube 2)) (E : Cube 2 → Set Plane) (φ : Cell → SchwartzMap ℝ ℂ),
        OneGrid P → (∀ Q ∈ P, E Q ⊆ Q.set) →
        (∀ Q ∈ P, Adapted1 A (Q.axis 1) 0 (φ (Q.axis 1)) ∧
          tsupport (fourier1 (φ (Q.axis 1))) ⊆ reflSupport σ c Q.side) →
        KernelBounds (packetKernel2 P E Φ φ) C ∧ KernelBessel (packetKernel2 P E Φ φ) C

/-- The active two-tree packet energy bound for generalized classes. -/
def K13_v17 : Prop :=
  ∀ (A σ c : ℝ) (a : Fin 3), ∃ C > 0,
    ∀ (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (q : Top)
      (h : ℝ → ℂ) (V : ℝ → ℝ) (U : Set ℝ) (lam : ℝ),
    GenPacketFamily A σ c a P φ → IsTwoTree P q → (∀ p ∈ P, p.I.grid = q.I.grid) →
    MemLp h 2 volume → LocallyIntegrable V volume → (∀ᵐ y ∂volume, ‖h y‖ ≤ V y) →
    0 < lam → volume {x | ENNReal.ofReal lam < maximal1 (fun y ↦ (V y : ℂ)) x} < ∞ →
    (∀ I ∈ badCells q.I.grid V lam, I.dilate 5 ⊆ U) →
    (∀ p ∈ P, ¬ p.I.set ⊆ U) →
      TopEnergyBound P q (fun p ↦ coeff h (φ p)) (C * lam)

/-- The fixed-frequency local remainder moment with reflected support, uniformly over
    horizontal Schwartz kernels with bounded seminorms. -/
def K13_v18 : Prop :=
  ∀ (A σ c : ℝ), 0 < A → (σ = 1 ∨ σ = -1) → 512 ≤ c → c < 2048 →
    ∃ N₀ : ℕ, ∀ M : ℝ, ∃ C > 0, ∀ Φ : SchwartzMap ℝ ℂ,
      (∀ k n : ℕ, k ≤ N₀ → n ≤ N₀ → SchwartzMap.seminorm ℝ k n Φ ≤ M) →
      ∀ (K : KernelFamily 2) (P : Finset (Cube 2)) (E : Cube 2 → Set Plane)
        (φ : Cell → SchwartzMap ℝ ℂ) (u : Plane → ℂ) (V : Plane → ℝ)
        (r : Fin 2 → Fin 3) (lam : ℝ),
      K = packetKernel2 P E Φ φ → (∀ Q ∈ P, Q.grid = r ∧ E Q ⊆ Q.set) →
      (∀ Q ∈ P, Adapted1 A (Q.axis 1) 0 (φ (Q.axis 1)) ∧
        tsupport (fourier1 (φ (Q.axis 1))) ⊆ reflSupport σ c Q.side) →
      MemLp u 2 volume → LocallyIntegrable V volume → (∀ᵐ x ∂volume, ‖u x‖ ≤ V x) →
      0 < lam → volume {x | ENNReal.ofReal lam < cubeMaximal V x} < ∞ →
      (∀ Q ∈ P, ∀ B ∈ maximalBadCubes r {x | ENNReal.ofReal lam < cubeMaximal V x},
        ¬ Q.set ⊆ B.dilate 5) →
      ∀ (R : Cube 2) (m : ℕ), 2 ≤ m →
        (∫ x in R.set, (positiveSum (P.filter (fun Q ↦ Q.set ⊆ R.set))
          (fun Q ↦ (K.realCoeff Q u) ^ 2) x) ^ (m - 1)) ≤
            (Nat.factorial (m - 1) : ℝ) * (C * lam ^ 2) ^ (m - 1) * R.vol

lemma k13e05_lower_nested (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile)
    (hP : GenSquareUniverse σ c a P)
    (Q Q' : SquareTile) (hQ : Q ∈ P) (hQ' : Q' ∈ P) (hk : Q.vertical.I.k ≤ Q'.vertical.I.k)
    (hne : (Q.vertical.lowerS σ c ∩ Q'.vertical.lowerS σ c).Nonempty) :
    Q'.vertical.lowerS σ c ⊆ Q.vertical.lowerS σ c := by
  have hm := Finset.mem_image_of_mem SquareTile.vertical hQ
  have hm' := Finset.mem_image_of_mem SquareTile.vertical hQ'
  obtain ⟨-, hk1, -⟩ := hP.1.2.2.2.2.1 _ hm
  obtain ⟨-, hk2, -⟩ := hP.1.2.2.2.2.1 _ hm'
  obtain ⟨n, hn⟩ := hP.1.2.2.2.2.2.2 _ hm
  obtain ⟨n', hn'⟩ := hP.1.2.2.2.2.2.2 _ hm'
  rw [hn, hn'] at hne ⊢
  rcases Cell.nested_aux (Cell.mk Q'.vertical.omega.k n' a) (Cell.mk Q.vertical.omega.k n a) rfl
      (by simp only; omega) with h | h
  · obtain ⟨x, hx1, hx2⟩ := hne
    exact absurd (Set.disjoint_left.mp h hx2) (not_not.mpr hx1)
  · exact h

lemma k13e05_same_scale_core (σ c : ℝ) (_a : Fin 3) (_P : Finset SquareTile)
    (Q Q' : SquareTile)
    (hk1 : Q.vertical.omega.k = -Q.vertical.I.k) (hg1 : Q.vertical.omega.grid = 0)
    (hk2 : Q'.vertical.omega.k = -Q'.vertical.I.k) (hg2 : Q'.vertical.omega.grid = 0)
    (hk : Q.vertical.I.k = Q'.vertical.I.k)
    (hne : (Q.vertical.lowerS σ c ∩ Q'.vertical.lowerS σ c).Nonempty) :
    Q.vertical.omega = Q'.vertical.omega := by
  obtain ⟨η, h1, h2⟩ := hne
  simp only [Tile.lowerS, Set.mem_ofPred_eq] at h1 h2
  have hL : Q'.vertical.I.length = Q.vertical.I.length := by
    simp only [Cell.length, hk]
  rw [hL] at h2
  have hωk : Q'.vertical.omega.k = Q.vertical.omega.k := by rw [hk1, hk2, hk]
  rw [e05_cell_grid0 _ hg1] at h1
  rw [e05_cell_grid0 _ hg2, hωk] at h2
  have := Cell.index_unique _ _ _ _ _ h1 h2
  exact e05_cell_ext _ _ hωk.symm this (hg1.trans hg2.symm)

lemma k13e05_universe_single (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile)
    (hP : GenSquareUniverse σ c a P) (Q : SquareTile) (hQ : Q ∈ P) :
    GenUniverse σ c a {Q.vertical} := by
  obtain ⟨⟨hσ, hc1, hc2, hz, hval, ⟨r, s, hrs⟩, hlow⟩, -, -⟩ := hP
  have hm : Q.vertical ∈ P.image SquareTile.vertical := Finset.mem_image_of_mem _ hQ
  refine ⟨hσ, hc1, hc2, hz, ?_, ⟨r, s, ?_⟩, ?_⟩
  · intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact hval _ hm
  · intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact hrs _ hm
  · intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact hlow _ hm

/-- Strong disjointness of a full ordered selection of square tiles for generalized classes. -/
theorem k13e05_strong (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) (F : SquareForest)
    (hP : GenSquareUniverse σ c a P) (hF : FullOrderedSelectionS σ P F) :
    StrongDisjointS F σ c := by
  obtain ⟨hgrid, hmono, hiff⟩ := hF
  intro i j Q₁ Q₂ hQ₁ hQ₂ hk ⟨η, hη₁, hη₂⟩
  simp only [squareTwo, Finset.mem_filter] at hQ₁ hQ₂
  obtain ⟨hQ₁i, hξ₁⟩ := hQ₁
  obtain ⟨hQ₂j, hξ₂⟩ := hQ₂
  obtain ⟨hQ₁P, hQ₁prev, hQ₁sub, hQ₁co⟩ := (hiff i Q₁).mp hQ₁i
  obtain ⟨hQ₂P, -, hQ₂sub, -⟩ := (hiff j Q₂).mp hQ₂j
  have hσ : σ = 1 ∨ σ = -1 := hP.1.1
  have hc1 : (512:ℝ) ≤ c := hP.1.2.1
  have e1 := (two_tree_frequency_disjoint_gen σ c (F.top i).freq a {Q₁.vertical}
    (k13e05_universe_single σ c a P hP Q₁ hQ₁P) (by simpa using hξ₁)).1 Q₁.vertical
    (Finset.mem_singleton_self _) η hη₁
  have e2 := (two_tree_frequency_disjoint_gen σ c (F.top j).freq a {Q₂.vertical}
    (k13e05_universe_single σ c a P hP Q₂ hQ₂P) (by simpa using hξ₂)).1 Q₂.vertical
    (Finset.mem_singleton_self _) η hη₂
  set L₁ := Q₁.vertical.I.length with hL₁
  set L₂ := Q₂.vertical.I.length with hL₂
  have hL₁p : 0 < L₁ := pow2_pos _
  have hL₂p : 0 < L₂ := pow2_pos _
  have hL : 2 * L₁ ≤ L₂ := by
    simp only [hL₁, hL₂, Cell.length, pow2]
    rw [← zpow_one_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    · exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsep : (c+4)/L₂ < (c-4)/L₁ := by
    rw [div_lt_div_iff₀ hL₂p hL₁p]; nlinarith
  have e11 := e1.1
  have e22 := e2.2
  have e21 := e2.1
  rw [mul_sub] at e11 e22 e21
  have hlt : σ * (F.top j).freq < σ * (F.top i).freq := by linarith
  have hji : j < i := by
    by_contra h; push Not at h
    linarith [hmono i j h]
  refine ⟨(ne_of_lt hji).symm, ?_⟩
  rw [Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  apply (hQ₁prev j hji)
  have hkR : Q₂.square.k ≤ (F.top j).R.k := e02_k_le _ _ hQ₂sub
  have hsubj : Q₁.square.set ⊆ (F.top j).R.set :=
    e02_cube_subset _ _ (hgrid j Q₁ hQ₁P)
      (by have : Q₁.square.k = Q₁.vertical.I.k := rfl
          have : Q₂.square.k = Q₂.vertical.I.k := rfl
          omega) x hx₁ hx₂
  have hv := hP.1.2.2.2.2.1 _ (Finset.mem_image_of_mem _ hQ₁P)
  obtain ⟨-, -, -, -, -, h7, h3⟩ := hv
  have hηco : η ∈ Q₁.vertical.coarse.set := by
    apply h3
    simp only [Tile.lowerS, Set.mem_ofPred_eq] at hη₁
    simp only [Set.mem_ofPred_eq]
    simp only [Cell.set, Cell.dilate, Cell.center, mem_Ico] at hη₁ ⊢
    have := pow2_pos Q₁.vertical.omega.k
    simp only [Cell.length] at hη₁ ⊢
    constructor <;> linarith [hη₁.1, hη₁.2]
  have hξco : (F.top i).freq ∈ Q₁.vertical.coarse.set := h7 hξ₁
  have hpos : 0 < (c-4)/L₂ := div_pos (by linarith) hL₂p
  have hηξ : σ * η < σ * (F.top j).freq := by linarith
  have hfco : (F.top j).freq ∈ Q₁.vertical.coarse.set := by
    simp only [Cell.set, mem_Ico] at hηco hξco ⊢
    rcases hσ with rfl | rfl
    · constructor <;> linarith [hηco.1, hξco.2]
    · constructor <;> linarith [hηco.2, hξco.1]
  refine (hiff j Q₁).mpr ⟨hQ₁P, fun j' hj' ↦ hQ₁prev j' (hj'.trans hji), hsubj, hfco⟩

/-- A tile of a square universe is determined by its square and its frequency cell. -/
lemma k13e05_inj (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (Q Q' : SquareTile)
    (hQ : Q ∈ P) (hQ' : Q' ∈ P) (hsq : Q.square = Q'.square)
    (hω : Q.vertical.omega = Q'.vertical.omega) : Q = Q' := by
  obtain ⟨⟨-, -, -, -, hval, ⟨r, s, hrs⟩, -⟩, hhk, rh, hrh⟩ := hP
  have hm : Q.vertical ∈ P.image SquareTile.vertical := Finset.mem_image_of_mem _ hQ
  have hm' : Q'.vertical ∈ P.image SquareTile.vertical := Finset.mem_image_of_mem _ hQ'
  obtain ⟨-, -, -, -, hco, h7, -⟩ := hval _ hm
  obtain ⟨-, -, -, -, hco', h7', -⟩ := hval _ hm'
  obtain ⟨hIg, hcg, hb⟩ := hrs _ hm
  obtain ⟨hIg', hcg', hb'⟩ := hrs _ hm'
  have hk : Q.vertical.I.k = Q'.vertical.I.k := congrArg Cube.k hsq
  have hi0 : Q.horizontal.index = Q'.horizontal.index := by
    have := congrArg (fun S : Cube 2 ↦ S.index 0) hsq; simpa [SquareTile.square] using this
  have hi1 : Q.vertical.I.index = Q'.vertical.I.index := by
    have := congrArg (fun S : Cube 2 ↦ S.index 1) hsq; simpa [SquareTile.square] using this
  have hI : Q.vertical.I = Q'.vertical.I := e05_cell_ext _ _ hk hi1 (hIg.trans hIg'.symm)
  have hH : Q.horizontal = Q'.horizontal :=
    e05_cell_ext _ _ (by rw [hhk Q hQ, hhk Q' hQ', hk]) hi0 ((hrh Q hQ).trans (hrh Q' hQ').symm)
  have hC : Q.vertical.coarse = Q'.vertical.coarse := by
    have x1 := h7 (e05_center_mem_dilate Q.vertical.omega)
    have x2 := h7' (e05_center_mem_dilate Q'.vertical.omega)
    rw [← hω] at x2
    have hck : Q.vertical.coarse.k = Q'.vertical.coarse.k := by rw [hco, hco', hk]
    have e1 : Q.vertical.coarse = Cell.mk Q.vertical.coarse.k Q.vertical.coarse.index s :=
      e05_cell_ext _ _ rfl rfl hcg
    have e2 : Q'.vertical.coarse = Cell.mk Q.vertical.coarse.k Q'.vertical.coarse.index s :=
      e05_cell_ext _ _ hck.symm rfl hcg'
    rw [e1] at x1; rw [e2] at x2
    have := Cell.index_unique _ _ _ _ _ x1 x2
    exact e05_cell_ext _ _ hck this (hcg.trans hcg'.symm)
  have hV : Q.vertical = Q'.vertical := e05_tile_ext _ _ hI hω hC (hb.trans hb'.symm)
  obtain ⟨h, v⟩ := Q; obtain ⟨h', v'⟩ := Q'
  simp only at hH hV; rw [hH, hV]

lemma k13e05_mult (σ c : ℝ) (a : Fin 3) (P Ps : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (hPs : Ps ⊆ P) (ξ : ℝ)
    (hξ : ∀ Q ∈ Ps, ξ ∈ Q.vertical.omega.dilate 7) (S : Cube 2) :
    (Ps.filter (fun Q ↦ Q.square = S)).card ≤ 7 := by
  have hval : ∀ Q ∈ P, ValidTileS σ c Q.vertical :=
    fun Q hQ ↦ hP.1.2.2.2.2.1 _ (Finset.mem_image_of_mem _ hQ)
  set len := pow2 (-S.k) with hlen
  have hl : 0 < len := pow2_pos _
  set N : ℤ := ⌊ξ / len + 3⌋ with hN
  have hω : ∀ Q ∈ Ps.filter (fun Q ↦ Q.square = S),
      Q.vertical.omega = Cell.mk (-S.k) Q.vertical.omega.index 0 := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    obtain ⟨-, hk, hg, -⟩ := hval Q (hPs hQ.1)
    have : Q.square.k = Q.vertical.I.k := rfl
    exact e05_cell_ext _ _ (by rw [hk, ← this, hQ.2]) rfl hg
  have hmaps : ∀ Q ∈ Ps.filter (fun Q ↦ Q.square = S),
      Q.vertical.omega.index ∈ Finset.Icc (N - 6) N := by
    intro Q hQ
    have hx := hξ Q (Finset.mem_filter.mp hQ).1
    rw [hω Q hQ] at hx
    simp only [Cell.dilate, Cell.center, Cell.length, mem_Ico] at hx
    rw [Cell.left_eq] at hx
    simp only [CharP.cast_eq_zero, mul_zero, zero_div, add_zero] at hx
    rw [← hlen] at hx
    set m := Q.vertical.omega.index
    have h1 : (m : ℝ) - 3 ≤ ξ / len := by
      rw [le_div_iff₀ hl]; nlinarith [hx.1]
    have h2 : ξ / len < m + 4 := by
      rw [div_lt_iff₀ hl]; nlinarith [hx.2]
    rw [Finset.mem_Icc]
    constructor
    · have := Int.floor_le (ξ / len + 3)
      rw [← hN] at this
      have : (N : ℝ) < m + 7 := by linarith
      have : N < m + 7 := by exact_mod_cast this
      omega
    · exact Int.le_floor.mpr (by linarith)
  have hinj : Set.InjOn (fun Q : SquareTile ↦ Q.vertical.omega.index)
      (Ps.filter (fun Q ↦ Q.square = S) : Set SquareTile) := by
    intro Q hQ Q' hQ' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hQ hQ'
    have hQf : Q ∈ Ps.filter (fun Q ↦ Q.square = S) := Finset.mem_filter.mpr hQ
    have hQf' : Q' ∈ Ps.filter (fun Q ↦ Q.square = S) := Finset.mem_filter.mpr hQ'
    apply k13e05_inj σ c a P hP Q Q' (hPs hQ.1) (hPs hQ'.1) (hQ.2.trans hQ'.2.symm)
    rw [hω Q hQf, hω Q' hQf']
    simp only at he; rw [he]
  calc (Ps.filter (fun Q ↦ Q.square = S)).card ≤ (Finset.Icc (N - 6) N).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 7 := by simp

lemma k13e05_sq_grid (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (Q Q' : SquareTile)
    (hQ : Q ∈ P) (hQ' : Q' ∈ P) : Q.square.grid = Q'.square.grid := by
  obtain ⟨⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩, -, rh, hrh⟩ := hP
  have h1 := (hrs _ (Finset.mem_image_of_mem _ hQ)).1
  have h2 := (hrs _ (Finset.mem_image_of_mem _ hQ')).1
  simp only [SquareTile.square]
  rw [hrh Q hQ, hrh Q' hQ', h1, h2]

/-- Row sums of the equal-scale, equal-frequency correlation weights are bounded. -/
lemma k13e05_lattice (σ c : ℝ) (a : Fin 3) (P Ps : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (hPs : Ps ⊆ P)
    (Q : SquareTile) (hQ : Q ∈ P) :
    ∑ Q' ∈ Ps.filter (fun Q' ↦ Q'.vertical.I.k = Q.vertical.I.k ∧
        Q'.vertical.omega = Q.vertical.omega),
      ((1 + ‖Q'.square.center - Q.square.center‖ / Q.square.side) ^ 5)⁻¹ ≤ 4 * e05bSm ^ 2 := by
  set Fl := Ps.filter (fun Q' ↦ Q'.vertical.I.k = Q.vertical.I.k ∧
        Q'.vertical.omega = Q.vertical.omega) with hFl
  set s := Q.square.side with hs_def
  have hs : 0 < s := pow2_pos _
  set κ : SquareTile → ℤ × ℤ := fun Q' ↦
    (Q'.square.index 0 - Q.square.index 0, Q'.square.index 1 - Q.square.index 1) with hκ
  have hmemF : ∀ Q' ∈ Fl, Q' ∈ P ∧ Q'.square.k = Q.square.k ∧ Q'.vertical.omega = Q.vertical.omega := by
    intro Q' hQ'
    rw [hFl, Finset.mem_filter] at hQ'
    exact ⟨hPs hQ'.1, hQ'.2.1, hQ'.2.2⟩
  have hinj : Set.InjOn κ (Fl : Set SquareTile) := by
    intro x hx y hy he
    simp only [Finset.mem_coe] at hx hy
    obtain ⟨hxP, hxk, hxω⟩ := hmemF x hx
    obtain ⟨hyP, hyk, hyω⟩ := hmemF y hy
    simp only [hκ, Prod.mk.injEq] at he
    apply k13e05_inj σ c a P hP x y hxP hyP _ (hxω.trans hyω.symm)
    exact e05_cube_ext' _ _ (hxk.trans hyk.symm) (by omega) (by omega)
      (k13e05_sq_grid σ c a P hP x y hxP hyP)
  set f : ℤ × ℤ → ℝ := fun p ↦ e05bf (|(p.1 : ℝ)|) * e05bf (|(p.2 : ℝ)|) with hf
  have hpt : ∀ Q' ∈ Fl, ((1 + ‖Q'.square.center - Q.square.center‖ / s) ^ 5)⁻¹ ≤ f (κ Q') := by
    intro Q' hQ'
    obtain ⟨hQ'P, hk, -⟩ := hmemF Q' hQ'
    have hg := k13e05_sq_grid σ c a P hP Q Q' hQ hQ'P
    set X := ‖Q'.square.center - Q.square.center‖ / s with hX
    have hX0 : 0 ≤ X := by positivity
    have hcoord : ∀ i, |((Q'.square.index i - Q.square.index i : ℤ) : ℝ)| ≤ X := by
      intro i
      have h1 := e05_coord_le (Q'.square.center - Q.square.center) i
      simp only [PiLp.sub_apply] at h1
      rw [e05_center_diff _ _ hk.symm hg i, abs_mul, abs_of_pos hs] at h1
      rw [hX, le_div_iff₀ hs]
      push_cast
      linarith
    have a0 := hcoord 0
    have a1 := hcoord 1
    simp only [hf, hκ, e05bf]
    set u := |((Q'.square.index 0 - Q.square.index 0 : ℤ) : ℝ)|
    set v := |((Q'.square.index 1 - Q.square.index 1 : ℤ) : ℝ)|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    have h1 : (1 + u) * (1 + v) ≤ (1 + X) ^ 2 := by nlinarith
    have h2 : (1 + X) ^ 4 ≤ (1 + X) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (1 + u) ^ 2 * (1 + v) ^ 2 = ((1 + u) * (1 + v)) ^ 2 := by ring
      _ ≤ ((1 + X) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (1 + X) ^ 4 := by ring
      _ ≤ _ := h2
  have hf0 : ∀ p, 0 ≤ f p := fun p ↦
    mul_nonneg (e05bf_nonneg (abs_nonneg _)) (e05bf_nonneg (abs_nonneg _))
  set A0 := (Fl.image κ).image Prod.fst
  set A1 := (Fl.image κ).image Prod.snd
  have hsub : Fl.image κ ⊆ A0 ×ˢ A1 := by
    intro p hp
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have := e05bSm_nonneg
  calc _ ≤ ∑ Q' ∈ Fl, f (κ Q') := Finset.sum_le_sum hpt
    _ = ∑ p ∈ Fl.image κ, f p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ A0 ×ˢ A1, f p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hf0 p)
    _ = (∑ m ∈ A0, e05bf (|(m : ℝ)|)) * ∑ m ∈ A1, e05bf (|(m : ℝ)|) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (2 * e05bSm) * (2 * e05bSm) :=
        mul_le_mul (e05_int_sum A0) (e05_int_sum A1)
          (Finset.sum_nonneg fun m _ ↦ e05bf_nonneg (abs_nonneg _)) (by linarith)
    _ = 4 * e05bSm ^ 2 := by ring

lemma k13e05_decay (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P : Finset SquareTile) (ψ : SquareTile → SchwartzMap Plane ℂ)
    (hfam : GenSquarePacketFamily A Rw σ c a γ P ψ) (Q : SquareTile) (hQ : Q ∈ P) (x : Plane) :
    ‖ψ Q x‖ ≤ A * Q.square.side⁻¹ * ((1 + ‖x - Q.square.center‖ / Q.square.side) ^ 40)⁻¹ := by
  have h := (hfam.2.2 Q hQ).1 0 (by norm_num) x
  rw [norm_iteratedFDeriv_zero, norm_mul] at h
  have hc : ∀ u, ‖character u‖ = 1 := by
    intro u; unfold character; exact Complex.norm_exp_ofReal_mul_I _
  rw [hc, one_mul] at h
  have hs : 0 < Q.square.side := pow2_pos _
  have e1 : Q.square.side ^ (-(1:ℝ) - ((0:ℕ):ℝ)) = Q.square.side⁻¹ := by
    rw [Nat.cast_zero, sub_zero, Real.rpow_neg_one]
  have e2 : (1 + ‖x - Q.square.center‖ / Q.square.side) ^ (-40:ℤ) =
      ((1 + ‖x - Q.square.center‖ / Q.square.side) ^ 40)⁻¹ := by
    rw [show (-40:ℤ) = -((40:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [e1, e2] at h
  exact h

lemma k13e05_orthQ (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P : Finset SquareTile) (ψ : SquareTile → SchwartzMap Plane ℂ)
    (hfam : GenSquarePacketFamily A Rw σ c a γ P ψ) (Q Q' : SquareTile) (hQ : Q ∈ P) (hQ' : Q' ∈ P)
    (hd : Disjoint (Q.vertical.lowerS σ c) (Q'.vertical.lowerS σ c)) :
    coeff (ψ Q) (ψ Q') = 0 := by
  apply e05_orth
  intro ξ
  by_contra hne
  push Not at hne
  have h1 := (hfam.2.2 Q hQ).2 (subset_tsupport _ hne.1)
  have h2 := (hfam.2.2 Q' hQ').2 (subset_tsupport _ hne.2)
  exact Set.disjoint_left.mp hd h1.2 h2.2

lemma k13e05_corrQ (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P : Finset SquareTile) (ψ : SquareTile → SchwartzMap Plane ℂ)
    (hfam : GenSquarePacketFamily A Rw σ c a γ P ψ) (Q Q' : SquareTile) (hQ : Q ∈ P) (hQ' : Q' ∈ P)
    (hle : Q.square.side ≤ Q'.square.side) :
    ‖coeff (ψ Q) (ψ Q')‖ ≤ A ^ 2 * e05K * (Q.square.side / Q'.square.side) *
      ((1 + ‖Q.square.center - Q'.square.center‖ / Q'.square.side) ^ 5)⁻¹ :=
  e05_corr A _ _ (pow2_pos _) hle _ _ _ _ (k13e05_decay A Rw σ c a γ P ψ hfam Q hQ)
    (k13e05_decay A Rw σ c a γ P ψ hfam Q' hQ')

lemma k13e05_same_scale_lower (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) (hP : GenSquareUniverse σ c a P)
    (Q Q' : SquareTile) (hQ : Q ∈ P) (hQ' : Q' ∈ P) (hk : Q.vertical.I.k = Q'.vertical.I.k)
    (hne : (Q.vertical.lowerS σ c ∩ Q'.vertical.lowerS σ c).Nonempty) :
    Q.vertical.omega = Q'.vertical.omega := by
  obtain ⟨-, hk1, hg1, -⟩ := hP.1.2.2.2.2.1 _ (Finset.mem_image_of_mem _ hQ)
  obtain ⟨-, hk2, hg2, -⟩ := hP.1.2.2.2.2.1 _ (Finset.mem_image_of_mem _ hQ')
  exact k13e05_same_scale_core σ c a P Q Q' hk1 hg1 hk2 hg2 hk hne

lemma k13e05_lower_sub (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) (hP : GenSquareUniverse σ c a P)
    (Q Q' : SquareTile) (hQ : Q ∈ P) (hQ' : Q' ∈ P) (hk : Q.vertical.I.k ≤ Q'.vertical.I.k)
    (hne : (Q.vertical.lowerS σ c ∩ Q'.vertical.lowerS σ c).Nonempty) :
    Q'.vertical.lowerS σ c ⊆ Q.vertical.lowerS σ c := by
  exact k13e05_lower_nested σ c a P hP Q Q' hQ hQ' hk hne

/-- Equal-scale part of the Gram sum. -/
lemma k13e05_diag (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P T : Finset SquareTile) (ψ : SquareTile → SchwartzMap Plane ℂ)
    (g : Plane → ℂ) (hfam : GenSquarePacketFamily A Rw σ c a γ P ψ) (hT : T ⊆ P) :
    ∑ Q ∈ T, ∑ Q' ∈ T, (if Q'.vertical.I.k = Q.vertical.I.k then
      ‖coeff g (ψ Q)‖ * ‖coeff g (ψ Q')‖ * ‖coeff (ψ Q) (ψ Q')‖ else 0) ≤
      A ^ 2 * e05K * (4 * e05bSm ^ 2) * ∑ Q ∈ T, ‖coeff g (ψ Q)‖ ^ 2 := by
  have hU : GenSquareUniverse σ c a P := hfam.1
  set K1 := A ^ 2 * e05K with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (sq_nonneg _) e05_K_nonneg
  set L := 4 * e05bSm ^ 2 with hL
  set cf : SquareTile → ℝ := fun Q ↦ ‖coeff g (ψ Q)‖ with hcf
  set cond : SquareTile → SquareTile → Prop := fun Q Q' ↦
    Q'.vertical.I.k = Q.vertical.I.k ∧ Q'.vertical.omega = Q.vertical.omega with hcond
  set W : SquareTile → SquareTile → ℝ := fun Q Q' ↦
    ((1 + ‖Q'.square.center - Q.square.center‖ / Q.square.side) ^ 5)⁻¹ with hW
  set H : SquareTile → SquareTile → ℝ := fun Q Q' ↦
    if cond Q Q' then cf Q ^ 2 / 2 * (K1 * W Q Q') else 0 with hH
  have hW0 : ∀ Q Q', 0 ≤ W Q Q' := fun Q Q' ↦ by
    simp only [hW]; have := pow2_pos Q.square.k
    have : 0 ≤ ‖Q'.square.center - Q.square.center‖ / Q.square.side := by
      unfold Cube.side; positivity
    positivity
  have hH0 : ∀ Q Q', 0 ≤ H Q Q' := fun Q Q' ↦ by
    simp only [hH]; split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg hK10 (hW0 _ _))
    · exact le_rfl
  have hpt : ∀ Q ∈ T, ∀ Q' ∈ T, (if Q'.vertical.I.k = Q.vertical.I.k then
      cf Q * cf Q' * ‖coeff (ψ Q) (ψ Q')‖ else 0) ≤ H Q Q' + H Q' Q := by
    intro Q hQ Q' hQ'
    split_ifs with hk
    · by_cases hω : Q'.vertical.omega = Q.vertical.omega
      · have hc1 : cond Q Q' := ⟨hk, hω⟩
        have hc2 : cond Q' Q := ⟨hk.symm, hω.symm⟩
        have hside : Q.square.side = Q'.square.side := by
          simp only [Cube.side, SquareTile.square, hk]
        have hG := k13e05_corrQ A Rw σ c a γ P ψ hfam Q Q' (hT hQ) (hT hQ') hside.le
        rw [hside, div_self (show Q'.square.side ≠ 0 from (pow2_pos _).ne'), mul_one] at hG
        have hG1 : ‖coeff (ψ Q) (ψ Q')‖ ≤ K1 * W Q Q' := by
          simp only [hW]; rw [norm_sub_rev, hside]; exact hG
        have hG2 : ‖coeff (ψ Q) (ψ Q')‖ ≤ K1 * W Q' Q := hG
        simp only [hH, ite_eq_left hc1, ite_eq_left hc2]
        have h0 : 0 ≤ ‖coeff (ψ Q) (ψ Q')‖ := norm_nonneg _
        have hcQ : 0 ≤ cf Q := norm_nonneg _
        have hcQ' : 0 ≤ cf Q' := norm_nonneg _
        have hamgm : cf Q * cf Q' ≤ cf Q ^ 2 / 2 + cf Q' ^ 2 / 2 := by
          nlinarith [sq_nonneg (cf Q - cf Q')]
        calc cf Q * cf Q' * ‖coeff (ψ Q) (ψ Q')‖
            ≤ (cf Q ^ 2 / 2 + cf Q' ^ 2 / 2) * ‖coeff (ψ Q) (ψ Q')‖ :=
              mul_le_mul_of_nonneg_right hamgm h0
          _ = cf Q ^ 2 / 2 * ‖coeff (ψ Q) (ψ Q')‖ + cf Q' ^ 2 / 2 * ‖coeff (ψ Q) (ψ Q')‖ := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hG1 (by positivity))
              (mul_le_mul_of_nonneg_left hG2 (by positivity))
      · have hd : Disjoint (Q.vertical.lowerS σ c) (Q'.vertical.lowerS σ c) := by
          rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
          intro hne
          exact hω (k13e05_same_scale_lower σ c a P hU Q Q' (hT hQ) (hT hQ') hk.symm hne).symm
        rw [k13e05_orthQ A Rw σ c a γ P ψ hfam Q Q' (hT hQ) (hT hQ') hd, norm_zero, mul_zero]
        exact add_nonneg (hH0 _ _) (hH0 _ _)
    · exact add_nonneg (hH0 _ _) (hH0 _ _)
  have hrow : ∀ Q ∈ T, ∑ Q' ∈ T, H Q Q' ≤ cf Q ^ 2 / 2 * (K1 * L) := by
    intro Q hQ
    have e : ∑ Q' ∈ T, H Q Q' = cf Q ^ 2 / 2 * K1 * ∑ Q' ∈ T.filter (cond Q), W Q Q' := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q' _ ↦ ?_
      simp only [hH]; split_ifs <;> ring
    rw [e]
    have hlat := k13e05_lattice σ c a P T hU hT Q (hT hQ)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlat hK10) (by positivity)
  calc _ ≤ ∑ Q ∈ T, ∑ Q' ∈ T, (H Q Q' + H Q' Q) :=
        Finset.sum_le_sum fun Q hQ ↦ Finset.sum_le_sum fun Q' hQ' ↦ hpt Q hQ Q' hQ'
    _ = ∑ Q ∈ T, ∑ Q' ∈ T, H Q Q' + ∑ Q ∈ T, ∑ Q' ∈ T, H Q' Q := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun Q _ ↦ Finset.sum_add_distrib
    _ = ∑ Q ∈ T, ∑ Q' ∈ T, H Q Q' + ∑ Q ∈ T, ∑ Q' ∈ T, H Q Q' := by
        rw [Finset.sum_comm (f := fun Q Q' ↦ H Q' Q)]
    _ ≤ ∑ Q ∈ T, cf Q ^ 2 / 2 * (K1 * L) + ∑ Q ∈ T, cf Q ^ 2 / 2 * (K1 * L) :=
        add_le_add (Finset.sum_le_sum hrow) (Finset.sum_le_sum hrow)
    _ = K1 * L * ∑ Q ∈ T, cf Q ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun Q _ ↦ by ring

/-- Pairwise disjointness of the small squares interacting with a fixed larger tile. -/
lemma k13e05_small_disj (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (F : SquareForest) (ψ : SquareTile → SchwartzMap Plane ℂ)
    (hfam : GenSquarePacketFamily A Rw σ c a γ F.members ψ)
    (htree : ∀ i, IsSquareTree (F.tiles i) (F.top i)) (hSD : StrongDisjointS F σ c)
    (Q2 : SquareTile) (hQ2 : Q2 ∈ F.members) :
    Set.Pairwise ((F.twoMembers.filter (fun Q1 ↦ Q1.vertical.I.k < Q2.vertical.I.k ∧
      (Q1.vertical.lowerS σ c ∩ Q2.vertical.lowerS σ c).Nonempty) : Set SquareTile))
      (Function.onFun Disjoint (fun Q : SquareTile ↦ Q.square.set)) := by
  have hU : GenSquareUniverse σ c a F.members := hfam.1
  intro Q1 hQ1 Q1' hQ1' hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hQ1 hQ1'
  obtain ⟨hT1, hk1, hm1⟩ := hQ1
  obtain ⟨hT1', hk1', hm1'⟩ := hQ1'
  obtain ⟨i1, hi1⟩ := (e05_mem_two F Q1).mp hT1
  obtain ⟨i1', hi1'⟩ := (e05_mem_two F Q1').mp hT1'
  have hP1 := e05_two_sub F i1 hi1
  have hP1' := e05_two_sub F i1' hi1'
  have s1 := k13e05_lower_sub σ c a _ hU Q1 Q2 hP1 hQ2 hk1.le hm1
  have s1' := k13e05_lower_sub σ c a _ hU Q1' Q2 hP1' hQ2 hk1'.le hm1'
  obtain ⟨η, -, hη⟩ := hm1
  have hcommon : (Q1.vertical.lowerS σ c ∩ Q1'.vertical.lowerS σ c).Nonempty := ⟨η, s1 hη, s1' hη⟩
  simp only [Function.onFun]
  rcases lt_trichotomy Q1.vertical.I.k Q1'.vertical.I.k with hlt | heq | hgt
  · have hsd := (hSD i1 i1' Q1 Q1' hi1 hi1' hlt hcommon).2
    have hsub := (htree i1' Q1' (Finset.mem_filter.mp hi1').1).1
    exact hsd.mono_right hsub
  · have hω := k13e05_same_scale_lower σ c a _ hU Q1 Q1' hP1 hP1' heq hcommon
    apply e05_sq_disj _ _ heq (k13e05_sq_grid σ c a _ hU Q1 Q1' hP1 hP1')
    intro hsq
    exact hne (k13e05_inj σ c a _ hU Q1 Q1' hP1 hP1' hsq hω)
  · have hcommon' : (Q1'.vertical.lowerS σ c ∩ Q1.vertical.lowerS σ c).Nonempty := by
      rw [Set.inter_comm]; exact hcommon
    have hsd := (hSD i1' i1 Q1' Q1 hi1' hi1 hgt hcommon').2
    have hsub := (htree i1 Q1 (Finset.mem_filter.mp hi1).1).1
    exact (hsd.mono_right hsub).symm

/-- Different-scale part of the Gram sum. -/
lemma k13e05_off (A Rw σ c eps : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (F : SquareForest) (ψ : SquareTile → SchwartzMap Plane ℂ)
    (g : Plane → ℂ) (hfam : GenSquarePacketFamily A Rw σ c a γ F.members ψ) (heps : 0 < eps)
    (htree : ∀ i, IsSquareTree (F.tiles i) (F.top i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (F.tiles i) (F.tiles j)) (hSD : StrongDisjointS F σ c)
    (hsmall : ∀ Q ∈ F.twoMembers, ‖coeff g (ψ Q)‖ ≤ eps * Real.sqrt Q.square.vol) :
    ∑ Q ∈ F.twoMembers, ∑ Q' ∈ F.twoMembers, (if Q.vertical.I.k < Q'.vertical.I.k then
      ‖coeff g (ψ Q)‖ * ‖coeff g (ψ Q')‖ * ‖coeff (ψ Q) (ψ Q')‖ else 0) ≤
      eps ^ 2 * (A ^ 2 * e05K) * (32 * e05K * (56 * e05bSm)) * F.cost := by
  have hU : GenSquareUniverse σ c a F.members := hfam.1
  set T := F.twoMembers with hT
  set K1 := A ^ 2 * e05K with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (sq_nonneg _) e05_K_nonneg
  have hTm : ∀ Q ∈ T, Q ∈ F.members := by
    intro Q hQ
    obtain ⟨j, hj⟩ := (e05_mem_two F Q).mp hQ
    exact e05_two_sub F j hj
  set two : Fin F.n → Finset SquareTile := fun j ↦ squareTwo (F.tiles j) (F.top j) with htwo
  set X : SquareTile → ℝ := fun Q2 ↦ ∑ Q1 ∈ T, (if Q1.vertical.I.k < Q2.vertical.I.k then
      ‖coeff g (ψ Q1)‖ * ‖coeff g (ψ Q2)‖ * ‖coeff (ψ Q1) (ψ Q2)‖ else 0) with hX
  rw [Finset.sum_comm]
  change ∑ Q2 ∈ T, X Q2 ≤ _
  have hpd : ((Finset.univ : Finset (Fin F.n)) : Set (Fin F.n)).PairwiseDisjoint two := by
    intro i _ j _ hij
    exact (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hTeq : T = Finset.univ.biUnion two := rfl
  rw [hTeq, Finset.sum_biUnion hpd]
  obtain ⟨⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩, -, rh, hrh⟩ := hU
  set gr : Fin 2 → Fin 3 := ![rh, r] with hgr
  -- per-tile bound
  have hX2 : ∀ j, ∀ Q2 ∈ two j, X Q2 ≤ eps ^ 2 * K1 * (32 * e05K * Q2.square.side ^ 2 *
      e05bf (e05m (F.top j).R Q2.square / Q2.square.side)) := by
    intro j Q2 hQ2
    have hQ2T : Q2 ∈ T := (e05_mem_two F Q2).mpr ⟨j, hQ2⟩
    have hQ2P := hTm Q2 hQ2T
    have hQ2sub : Q2.square.set ⊆ (F.top j).R.set :=
      (htree j Q2 (Finset.mem_filter.mp hQ2).1).1
    set s2 := Q2.square.side with hs2
    have hs2p : 0 < s2 := pow2_pos _
    set t := T.filter (fun Q1 ↦ Q1.vertical.I.k < Q2.vertical.I.k ∧
      (Q1.vertical.lowerS σ c ∩ Q2.vertical.lowerS σ c).Nonempty) with ht
    have step1 : X Q2 ≤ ∑ Q1 ∈ t, eps ^ 2 * K1 * (Q1.square.vol *
        ((1 + ‖Q1.square.center - Q2.square.center‖ / s2) ^ 5)⁻¹) := by
      rw [ht, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro Q1 hQ1
      have hQ1P := hTm Q1 hQ1
      split_ifs with h1 h2 h2
      · have hc1 := hsmall Q1 hQ1
        have hc2 := hsmall Q2 hQ2T
        rw [e05_sqrt_vol] at hc1 hc2
        have hside := e05_side_le Q1 Q2 h1.le
        have hG := k13e05_corrQ A Rw σ c a γ _ ψ hfam Q1 Q2 hQ1P hQ2P hside
        set W := ((1 + ‖Q1.square.center - Q2.square.center‖ / s2) ^ 5)⁻¹ with hW
        have hW0 : 0 ≤ W := by
          have : 0 ≤ ‖Q1.square.center - Q2.square.center‖ / s2 := by positivity
          positivity
        have hs1p : 0 < Q1.square.side := pow2_pos _
        calc ‖coeff g (ψ Q1)‖ * ‖coeff g (ψ Q2)‖ * ‖coeff (ψ Q1) (ψ Q2)‖
            ≤ (eps * Q1.square.side) * (eps * s2) * (K1 * (Q1.square.side / s2) * W) := by
              apply mul_le_mul (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)) hG
                (norm_nonneg _) (by positivity)
          _ = eps ^ 2 * K1 * (Q1.square.vol * W) := by
              rw [Cube.vol]; field_simp
      · have hd : Disjoint (Q1.vertical.lowerS σ c) (Q2.vertical.lowerS σ c) := by
          rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
          intro hne; exact h2 ⟨h1, hne⟩
        rw [k13e05_orthQ A Rw σ c a γ _ ψ hfam Q1 Q2 hQ1P hQ2P hd, norm_zero, mul_zero]
      · exfalso; exact h1 h2.1
      · exact le_rfl
    have hm0 : 0 ≤ e05m (F.top j).R Q2.square := by
      have g0 := e05b_gaps _ _ hQ2sub 0
      have g1 := e05b_gaps _ _ hQ2sub 1
      exact le_min (le_min g0.1 g0.2) (le_min g1.1 g1.2)
    have hout := e05_outside_sum t SquareTile.square (F.top j).R Q2.square.center s2
      (e05m (F.top j).R Q2.square) hs2p hm0
      (fun y hy ↦ e05_gap_dist _ _ hQ2sub y hy)
      (k13e05_small_disj A Rw σ c a γ F ψ hfam htree hSD Q2 hQ2P)
      (by
        intro Q1 hQ1
        rw [ht, Finset.mem_filter] at hQ1
        obtain ⟨i1, hi1⟩ := (e05_mem_two F Q1).mp hQ1.1
        exact (hSD i1 j Q1 Q2 hi1 hQ2 hQ1.2.1 hQ1.2.2).2)
      (by
        intro Q1 hQ1
        rw [ht, Finset.mem_filter] at hQ1
        exact e05_side_le Q1 Q2 hQ1.2.1.le)
    calc X Q2 ≤ _ := step1
      _ = eps ^ 2 * K1 * ∑ Q1 ∈ t, Q1.square.vol *
          ((1 + ‖Q1.square.center - Q2.square.center‖ / s2) ^ 5)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ eps ^ 2 * K1 * (32 * e05K * s2 ^ 2 * e05bf (e05m (F.top j).R Q2.square / s2)) :=
          mul_le_mul_of_nonneg_left hout (by positivity)
  -- per-tree bound
  have hj : ∀ j, ∑ Q2 ∈ two j, X Q2 ≤
      eps ^ 2 * K1 * (32 * e05K * (56 * e05bSm)) * (F.top j).R.vol := by
    intro j
    have hb := e05_boundary (two j) (F.top j).R gr
      (by
        intro Q hQ
        have hQP := e05_two_sub F j hQ
        refine ⟨?_, (htree j Q (Finset.mem_filter.mp hQ).1).1⟩
        have h1 := (hrs _ (Finset.mem_image_of_mem _ hQP)).1
        simp only [SquareTile.square, hgr]
        rw [hrh Q hQP, h1])
      (fun S ↦ k13e05_mult σ c a F.members (two j) hfam.1 (e05_two_sub F j) (F.top j).freq
        (fun Q hQ ↦ (Finset.mem_filter.mp hQ).2) S)
    calc ∑ Q2 ∈ two j, X Q2 ≤ ∑ Q2 ∈ two j, eps ^ 2 * K1 * (32 * e05K * Q2.square.side ^ 2 *
          e05bf (e05m (F.top j).R Q2.square / Q2.square.side)) := Finset.sum_le_sum (hX2 j)
      _ = eps ^ 2 * K1 * (32 * e05K) * ∑ Q2 ∈ two j, Q2.square.vol *
          e05bf (e05m (F.top j).R Q2.square / Q2.square.side) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q2 _ ↦ ?_
          rw [Cube.vol]; ring
      _ ≤ eps ^ 2 * K1 * (32 * e05K) * (56 * e05bSm * (F.top j).R.vol) :=
          mul_le_mul_of_nonneg_left hb (by have := e05_K_nonneg; positivity)
      _ = _ := by ring
  calc ∑ j, ∑ Q2 ∈ two j, X Q2 ≤ ∑ j, eps ^ 2 * K1 * (32 * e05K * (56 * e05bSm)) *
        (F.top j).R.vol := Finset.sum_le_sum fun j _ ↦ hj j
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- The Bessel inequality for selected square forests of a generalized packet family. -/
lemma k13e05_bessel (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) : ∃ C > 0,
    ∀ (F : SquareForest) (ψ : SquareTile → SchwartzMap Plane ℂ) (g : Plane → ℂ) (eps : ℝ),
    GenSquarePacketFamily A Rw σ c a γ F.members ψ → MemLp g 2 volume → 0 < eps →
    (∀ i, IsSquareTree (F.tiles i) (F.top i)) →
    (∀ i j, i ≠ j → Disjoint (F.tiles i) (F.tiles j)) → StrongDisjointS F σ c →
    (∀ Q ∈ F.twoMembers, ‖coeff g (ψ Q)‖ ≤ eps*Real.sqrt Q.square.vol) →
    eps^2/4*F.cost ≤ (∑ Q ∈ F.twoMembers, ‖coeff g (ψ Q)‖^2) →
    (∑ Q ∈ F.twoMembers, ‖coeff g (ψ Q)‖^2) ≤ C*l2Sq g ∧
      F.cost ≤ C*eps^(-2:ℤ)*l2Sq g := by
  set K1 := A ^ 2 * e05K with hK1
  set L := 4 * e05bSm ^ 2 with hL
  set B := 32 * e05K * (56 * e05bSm) with hB
  set M := K1 * L + 8 * (K1 * B) with hM
  have hK10 : 0 ≤ K1 := mul_nonneg (sq_nonneg _) e05_K_nonneg
  have hB0 : 0 ≤ B := by have := e05_K_nonneg; have := e05bSm_nonneg; positivity
  have hM0 : 0 ≤ M := by have := e05bSm_nonneg; positivity
  refine ⟨4 * M + 1, by positivity, ?_⟩
  intro F ψ g eps hfam hg heps htree hdisj hSD hsmall hlarge
  set T := F.twoMembers with hT
  set A0 := ∑ Q ∈ T, ‖coeff g (ψ Q)‖ ^ 2 with hA0
  have hA00 : 0 ≤ A0 := Finset.sum_nonneg fun Q _ ↦ by positivity
  have hTm : T ⊆ F.members := by
    intro Q hQ
    obtain ⟨j, hj⟩ := (e05_mem_two F Q).mp hQ
    exact e05_two_sub F j hj
  set t : SquareTile → SquareTile → ℝ := fun Q Q' ↦
    ‖coeff g (ψ Q)‖ * ‖coeff g (ψ Q')‖ * ‖coeff (ψ Q) (ψ Q')‖ with ht
  set S := ∑ Q ∈ T, ∑ Q' ∈ T, t Q Q' with hS
  set Seq := ∑ Q ∈ T, ∑ Q' ∈ T, (if Q'.vertical.I.k = Q.vertical.I.k then t Q Q' else 0)
  set Slt := ∑ Q ∈ T, ∑ Q' ∈ T, (if Q.vertical.I.k < Q'.vertical.I.k then t Q Q' else 0)
  set Sgt := ∑ Q ∈ T, ∑ Q' ∈ T, (if Q'.vertical.I.k < Q.vertical.I.k then t Q Q' else 0)
  have hsplit : S = Seq + Slt + Sgt := by
    rw [hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    rcases lt_trichotomy Q.vertical.I.k Q'.vertical.I.k with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega)]; ring
    · rw [ite_eq_left h.symm, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]; ring
  have hsym : Sgt = Slt := by
    simp only [Sgt, Slt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun Q' _ ↦ ?_
    split_ifs
    · simp only [ht]; rw [e05_coeff_symm (ψ Q') (ψ Q)]; ring
    · rfl
  have hdiag : Seq ≤ K1 * L * A0 := k13e05_diag A Rw σ c a γ F.members T ψ g hfam hTm
  have hoff : Slt ≤ eps ^ 2 * K1 * B * F.cost :=
    k13e05_off A Rw σ c eps a γ F ψ g hfam heps htree hdisj hSD hsmall
  have hcost : eps ^ 2 * F.cost ≤ 4 * A0 := by linarith
  have hSM : S ≤ M * A0 := by
    rw [hsplit, hsym]
    have : eps ^ 2 * K1 * B * F.cost = K1 * B * (eps ^ 2 * F.cost) := by ring
    have h2 : K1 * B * (eps ^ 2 * F.cost) ≤ K1 * B * (4 * A0) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hK10 hB0)
    rw [hM]
    nlinarith
  have hcs := e05_cs T ψ g hg
  have hgl := e05_l2Sq_nonneg g
  have hA0M : A0 ≤ M * l2Sq g := by
    rcases hA00.eq_or_lt with h | h
    · rw [← h]; positivity
    · have : A0 * A0 ≤ (M * l2Sq g) * A0 := by
        have h1 : A0 ^ 2 ≤ l2Sq g * S := hcs
        have h2 : l2Sq g * S ≤ l2Sq g * (M * A0) := mul_le_mul_of_nonneg_left hSM hgl
        nlinarith
      exact le_of_mul_le_mul_right this h
  constructor
  · calc A0 ≤ M * l2Sq g := hA0M
      _ ≤ (4 * M + 1) * l2Sq g := mul_le_mul_of_nonneg_right (by linarith) hgl
  · have he2 : eps ^ (-2:ℤ) = (eps ^ 2)⁻¹ := by
      rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [he2]
    have hep : 0 < eps ^ 2 := by positivity
    have : F.cost ≤ 4 * M * l2Sq g / eps ^ 2 := by
      rw [le_div_iff₀ hep]; nlinarith
    calc F.cost ≤ 4 * M * l2Sq g / eps ^ 2 := this
      _ ≤ (4 * M + 1) * (eps ^ 2)⁻¹ * l2Sq g := by
        rw [div_eq_mul_inv]
        have : 0 ≤ (eps ^ 2)⁻¹ * l2Sq g := by positivity
        nlinarith

def k13e05_pick (σ : ℝ) (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile) :
    SquareTop :=
  if h : (e06elig w thr Cand S).Nonempty then
    Classical.choose (Finset.exists_min_image _ (fun t : SquareTop ↦ σ * t.freq) h)
  else e06default

def k13e05_st (σ : ℝ) (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile) :
    ℕ → Finset SquareTile
  | 0 => S
  | i + 1 =>
    if (e06elig w thr Cand (k13e05_st σ w thr Cand S i)).Nonempty then
      k13e05_st σ w thr Cand S i \ e06tree (k13e05_st σ w thr Cand S i) (k13e05_pick σ w thr Cand (k13e05_st σ w thr Cand S i))
    else k13e05_st σ w thr Cand S i

section greedy
variable (σ : ℝ) (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile)

lemma k13e05_pick_spec (h : (e06elig w thr Cand S).Nonempty) :
    k13e05_pick σ w thr Cand S ∈ e06elig w thr Cand S ∧
      ∀ t ∈ e06elig w thr Cand S, σ * (k13e05_pick σ w thr Cand S).freq ≤ σ * t.freq := by
  unfold k13e05_pick
  rw [dite_eq_left h]
  exact Classical.choose_spec (Finset.exists_min_image _ (fun t : SquareTop ↦ σ * t.freq) h)

lemma k13e05_st_sub (i : ℕ) : k13e05_st σ w thr Cand S (i + 1) ⊆ k13e05_st σ w thr Cand S i := by
  simp only [k13e05_st]
  split_ifs
  · exact Finset.sdiff_subset
  · exact le_rfl

lemma k13e05_st_anti {i j : ℕ} (hij : i ≤ j) : k13e05_st σ w thr Cand S j ⊆ k13e05_st σ w thr Cand S i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (k13e05_st_sub σ w thr Cand S j).trans ih

lemma k13e05_st_subS (i : ℕ) : k13e05_st σ w thr Cand S i ⊆ S := k13e05_st_anti σ w thr Cand S (Nat.zero_le i)

lemma k13e05_terminates (_hw : ∀ Q, 0 ≤ w Q) (hthr : 0 ≤ thr)
    (h7 : ∀ Q ∈ S, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set) :
    ∃ i, ¬ (e06elig w thr Cand (k13e05_st σ w thr Cand S i)).Nonempty := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i, (k13e05_st σ w thr Cand S i).card + i ≤ S.card := by
    intro i
    induction i with
    | zero => simp [k13e05_st]
    | succ i ih =>
      have hne := hcon i
      have htr := e06tree_nonempty w thr Cand S hthr h7 _ (k13e05_st_subS σ w thr Cand S i) _
        (k13e05_pick_spec σ w thr Cand _ hne).1
      have : (k13e05_st σ w thr Cand S (i + 1)).card < (k13e05_st σ w thr Cand S i).card := by
        simp only [k13e05_st, ite_eq_left hne]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨Q, hQ⟩ := htr
        have hQs : Q ∈ k13e05_st σ w thr Cand S i := (Finset.mem_filter.mp hQ).1
        rw [← heq] at hQs
        exact (Finset.mem_sdiff.mp hQs).2 hQ
      omega
  have := key (S.card + 1)
  omega

end greedy

def k13e05_N (σ : ℝ) (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile) : ℕ :=
  if h : ∃ i, ¬ (e06elig w thr Cand (k13e05_st σ w thr Cand S i)).Nonempty then Nat.find h else 0

def k13e05_forest (σ : ℝ) (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile) :
    SquareForest :=
  ⟨k13e05_N σ w thr Cand S, fun i ↦ k13e05_pick σ w thr Cand (k13e05_st σ w thr Cand S i),
    fun i ↦ e06tree (k13e05_st σ w thr Cand S i) (k13e05_pick σ w thr Cand (k13e05_st σ w thr Cand S i))⟩

section level
variable (σ : ℝ) (w : SquareTile → ℝ) (thr : ℝ) (Cand : Finset SquareTop) (S : Finset SquareTile)
variable (hw : ∀ Q, 0 ≤ w Q) (hthr : 0 ≤ thr)
  (h7 : ∀ Q ∈ S, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set)
include hw hthr h7

lemma k13e05_N_lt {i : ℕ} (hi : i < k13e05_N σ w thr Cand S) :
    (e06elig w thr Cand (k13e05_st σ w thr Cand S i)).Nonempty := by
  have hex := k13e05_terminates σ w thr Cand S hw hthr h7
  unfold k13e05_N at hi; rw [dite_eq_left hex] at hi
  have := Nat.find_min hex hi
  push Not at this; exact this

lemma k13e05_N_spec : ¬ (e06elig w thr Cand (k13e05_st σ w thr Cand S (k13e05_N σ w thr Cand S))).Nonempty := by
  have hex := k13e05_terminates σ w thr Cand S hw hthr h7
  unfold k13e05_N; rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma k13e05_st_succ {i : ℕ} (hi : i < k13e05_N σ w thr Cand S) :
    k13e05_st σ w thr Cand S (i + 1) = k13e05_st σ w thr Cand S i \
      e06tree (k13e05_st σ w thr Cand S i) (k13e05_pick σ w thr Cand (k13e05_st σ w thr Cand S i)) := by
  simp only [k13e05_st, ite_eq_left (k13e05_N_lt σ w thr Cand S hw hthr h7 hi)]

lemma k13e05_mem_st {i : ℕ} (hi : i ≤ k13e05_N σ w thr Cand S) (Q : SquareTile) :
    Q ∈ k13e05_st σ w thr Cand S i ↔ Q ∈ S ∧ ∀ j < i,
      Q ∉ e06tree (k13e05_st σ w thr Cand S j) (k13e05_pick σ w thr Cand (k13e05_st σ w thr Cand S j)) := by
  induction i with
  | zero => simp [k13e05_st]
  | succ i ih =>
    have hi' : i < k13e05_N σ w thr Cand S := by omega
    rw [k13e05_st_succ σ w thr Cand S hw hthr h7 hi', Finset.mem_sdiff, ih (by omega)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h2 j h
      · subst h; exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j hj ↦ h2 j (by omega)⟩, h2 i (by omega)⟩

omit hw hthr h7 in
lemma k13e05_forest_tiles_sub (i : Fin (k13e05_forest σ w thr Cand S).n) :
    (k13e05_forest σ w thr Cand S).tiles i ⊆ k13e05_st σ w thr Cand S i := Finset.filter_subset _ _

lemma k13e05_forest_top_elig (i : Fin (k13e05_forest σ w thr Cand S).n) :
    (k13e05_forest σ w thr Cand S).top i ∈ e06elig w thr Cand (k13e05_st σ w thr Cand S i) :=
  (k13e05_pick_spec σ w thr Cand _ (k13e05_N_lt σ w thr Cand S hw hthr h7 i.isLt)).1

lemma k13e05_forest_full (hgrid : ∀ t ∈ Cand, ∀ Q ∈ S, Q.square.grid = t.R.grid) :
    FullOrderedSelectionS σ S (k13e05_forest σ w thr Cand S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i Q hQ
    have := k13e05_forest_top_elig σ w thr Cand S hw hthr h7 i
    exact hgrid _ (Finset.mem_filter.mp this).1 Q hQ
  · intro i j hij
    have hj := k13e05_forest_top_elig σ w thr Cand S hw hthr h7 j
    have hi := k13e05_pick_spec σ w thr Cand _ (k13e05_N_lt σ w thr Cand S hw hthr h7 i.isLt)
    apply hi.2
    simp only [e06elig, Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, lt_of_lt_of_le hj.2 (e06en_mono w hw (k13e05_st_anti σ w thr Cand S hij) _)⟩
  · intro i Q
    have hle : (i : ℕ) ≤ k13e05_N σ w thr Cand S := i.isLt.le
    show Q ∈ e06tree _ _ ↔ _
    rw [e06tree, Finset.mem_filter, k13e05_mem_st σ w thr Cand S hw hthr h7 hle]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, fun j hj ↦ h2 j hj, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, fun j hj ↦ h2 ⟨j, by omega⟩ hj⟩, h3, h4⟩

lemma k13e05_forest_disj (i j : Fin (k13e05_forest σ w thr Cand S).n) (hij : i ≠ j) :
    Disjoint ((k13e05_forest σ w thr Cand S).tiles i) ((k13e05_forest σ w thr Cand S).tiles j) := by
  have key : ∀ a b : Fin (k13e05_forest σ w thr Cand S).n, a < b →
      Disjoint ((k13e05_forest σ w thr Cand S).tiles a) ((k13e05_forest σ w thr Cand S).tiles b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro Q ha hb
    have hb' := k13e05_forest_tiles_sub σ w thr Cand S b hb
    rw [k13e05_mem_st σ w thr Cand S hw hthr h7 b.isLt.le] at hb'
    exact hb'.2 a hab ha
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma k13e05_forest_members :
    (k13e05_forest σ w thr Cand S).members = S \ k13e05_st σ w thr Cand S (k13e05_N σ w thr Cand S) := by
  ext Q
  simp only [SquareForest.members, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_sdiff, k13e05_mem_st σ w thr Cand S hw hthr h7 le_rfl]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨k13e05_st_subS σ w thr Cand S i (k13e05_forest_tiles_sub σ w thr Cand S i hi),
      fun h ↦ h.2 i i.isLt hi⟩
  · rintro ⟨h1, h2⟩
    push Not at h2
    obtain ⟨j, hj, hQ⟩ := h2 h1
    exact ⟨⟨j, hj⟩, hQ⟩

omit hw hthr h7 in
lemma k13e05_forest_tree (i : Fin (k13e05_forest σ w thr Cand S).n) :
    IsSquareTree ((k13e05_forest σ w thr Cand S).tiles i) ((k13e05_forest σ w thr Cand S).top i) := by
  intro Q hQ
  exact (Finset.mem_filter.mp hQ).2

lemma k13e05_forest_large :
    thr * (k13e05_forest σ w thr Cand S).cost ≤ ∑ Q ∈ (k13e05_forest σ w thr Cand S).twoMembers, w Q := by
  set F := k13e05_forest σ w thr Cand S
  have hpd : ((Finset.univ : Finset (Fin F.n)) : Set (Fin F.n)).PairwiseDisjoint
      (fun i ↦ squareTwo (F.tiles i) (F.top i)) := by
    intro i _ j _ hij
    exact (k13e05_forest_disj σ w thr Cand S hw hthr h7 i j hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [SquareForest.twoMembers, Finset.sum_biUnion hpd, SquareForest.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he := k13e05_forest_top_elig σ w thr Cand S hw hthr h7 i
  simp only [e06elig, Finset.mem_filter] at he
  refine le_trans he.2.le (le_of_eq ?_)
  unfold e06en
  congr 1
  ext Q
  simp only [squareTwo, Finset.mem_filter]
  show _ ↔ Q ∈ e06tree _ _ ∧ _
  rw [e06tree, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, h7 Q (k13e05_st_subS σ w thr Cand S i h1) h3⟩, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3⟩
    exact ⟨h1, h2, h3⟩

end level

lemma k13e05_cand_grid (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (K : ℤ) :
    ∀ t ∈ e06cand P K, ∀ Q ∈ P, Q.square.grid = t.R.grid := by
  intro t ht Q hQ
  unfold e06cand at ht
  obtain ⟨⟨A, l⟩, hp, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_product] at hp
  obtain ⟨⟨Q', k⟩, hq, hA⟩ := Finset.mem_image.mp hp.1
  simp only at hA
  subst hA
  exact k13e05_sq_grid σ c a P hP Q Q' hQ (Finset.mem_product.mp hq).1

lemma k13e05_k13 (σ c : ℝ) (a : Fin 3) (P : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (Q : SquareTile)
    (hQ : Q ∈ P) : 13 ≤ Q.square.k :=
  (hP.1.2.2.2.2.1 _ (Finset.mem_image_of_mem _ hQ)).1

lemma k13e05_single (σ c : ℝ) (a : Fin 3) (P S : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (hS : S ⊆ P)
    (w : SquareTile → ℝ) (hw : ∀ Q, 0 ≤ w Q) (thr : ℝ) (K : ℤ)
    (hno : ∀ t ∈ e06cand P K, e06en w S t ≤ thr * t.R.vol) (Q : SquareTile) (hQ : Q ∈ S)
    (hK : Q.square.k ≤ K) : w Q ≤ thr * Q.square.vol := by
  have hQP := hS hQ
  have ht := e06cand_mem P K Q Q hQP hQP Q.square.k (by linarith [k13e05_k13 σ c a P hP Q hQP]) hK
  have h1 := hno _ ht
  refine le_trans ?_ h1
  unfold e06en
  apply Finset.single_le_sum (f := w) (fun Q _ ↦ hw Q)
  rw [Finset.mem_filter]
  exact ⟨hQ, e06anc_sub Q _ le_rfl, e06left_mem Q⟩

/-- Non-eligibility of all candidates gives the Carleson bound for every cube and frequency. -/
lemma k13e05_bound (σ c : ℝ) (a : Fin 3) (P S : Finset SquareTile) (hP : GenSquareUniverse σ c a P) (hS : S ⊆ P)
    (w : SquareTile → ℝ) (hw : ∀ Q, 0 ≤ w Q) (thr : ℝ) (hthr : 0 ≤ thr) (K : ℤ)
    (hno : ∀ t ∈ e06cand P K, e06en w S t ≤ thr * t.R.vol)
    (hbig : ∑ Q ∈ P, w Q ≤ 4 * thr * pow2 K ^ 2) (R : Cube 2) (ξ : ℝ) :
    ∑ Q ∈ S.filter (fun Q ↦ Q.square.set ⊆ R.set ∧ ξ ∈ Q.vertical.omega.dilate 7), w Q ≤
      4 * thr * R.vol := by
  set X := S.filter (fun Q ↦ Q.square.set ⊆ R.set ∧ ξ ∈ Q.vertical.omega.dilate 7) with hXdef
  have hXP : X ⊆ P := (Finset.filter_subset _ _).trans hS
  have hRv : R.vol = pow2 R.k ^ 2 := rfl
  by_cases hK : K < R.k
  · calc ∑ Q ∈ X, w Q ≤ ∑ Q ∈ P, w Q :=
          Finset.sum_le_sum_of_subset_of_nonneg hXP (fun Q _ _ ↦ hw Q)
      _ ≤ 4 * thr * pow2 K ^ 2 := hbig
      _ ≤ 4 * thr * R.vol := by
          rw [hRv]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (pow2_pos _).le
          unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) hK.le
  push Not at hK
  rcases X.eq_empty_or_nonempty with hX | hX
  · rw [hX, Finset.sum_empty]
    have : 0 ≤ R.vol := by rw [hRv]; positivity
    positivity
  obtain ⟨Q0, hQ0⟩ := hX
  have hP' : GenSquareUniverse σ c a P := hP
  obtain ⟨⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩, -, rh, hrh⟩ := hP
  set gr : Fin 2 → Fin 3 := ![rh, r] with hgr
  have hgrid : ∀ Q ∈ P, Q.square.grid = gr := by
    intro Q hQ
    have h1 := (hrs _ (Finset.mem_image_of_mem _ hQ)).1
    simp only [SquareTile.square, hgr]
    rw [hrh Q hQ, h1]
  have hXmem : ∀ Q ∈ X, Q ∈ S ∧ Q.square.set ⊆ R.set ∧ ξ ∈ Q.vertical.omega.dilate 7 :=
    fun Q hQ ↦ Finset.mem_filter.mp hQ
  set Lξ := (e06Lefts P).filter (fun l ↦ l ≤ ξ) with hLξ
  have hleft_le : ∀ Q ∈ X, e06left Q ∈ Lξ := by
    intro Q hQ
    rw [hLξ, Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (hXP hQ), ?_⟩
    have := (hXmem Q hQ).2.2
    simp only [Cell.dilate, mem_Ico] at this
    simp only [e06left]; linarith [this.1]
  have hLne : Lξ.Nonempty := ⟨_, hleft_le Q0 hQ0⟩
  set ξ' := Lξ.max' hLne with hξ'
  have hξ'mem : ξ' ∈ Lξ := Finset.max'_mem _ _
  have hξ'le : ξ' ≤ ξ := (Finset.mem_filter.mp hξ'mem).2
  have hξ'in : ∀ Q ∈ X, ξ' ∈ Q.vertical.omega.dilate 7 := by
    intro Q hQ
    have h1 : e06left Q ≤ ξ' := Finset.le_max' _ _ (hleft_le Q hQ)
    have h2 := (hXmem Q hQ).2.2
    simp only [Cell.dilate, mem_Ico] at h2 ⊢
    simp only [e06left] at h1
    exact ⟨h1, lt_of_le_of_lt hξ'le h2.2⟩
  obtain ⟨Q', hQ'P, hQ'eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hξ'mem).1
  set anc' : SquareTile → Cube 2 := fun Q ↦ e06anc Q R.k with hanc'
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := X) (t := X.image anc') (g := anc')
    (fun Q hQ ↦ Finset.mem_image_of_mem anc' hQ) w).symm
  rw [hfib]
  have hinner : ∀ A ∈ X.image anc', ∑ Q ∈ X.filter (fun Q ↦ anc' Q = A), w Q ≤ thr * R.vol := by
    intro A hA
    obtain ⟨Q1, hQ1, rfl⟩ := Finset.mem_image.mp hA
    have hQ1P := hXP hQ1
    have hk13 := k13e05_k13 σ c a P hP' Q1 hQ1P
    have hkR : Q1.square.k ≤ R.k := e02_k_le _ _ (hXmem Q1 hQ1).2.1
    have ht : (⟨anc' Q1, ξ'⟩ : SquareTop) ∈ e06cand P K := by
      rw [← hQ'eq]
      exact e06cand_mem P K Q1 Q' hQ1P hQ'P R.k (by linarith) hK
    have h1 := hno _ ht
    have hvol : (⟨anc' Q1, ξ'⟩ : SquareTop).R.vol = R.vol := rfl
    rw [hvol] at h1
    refine le_trans ?_ h1
    unfold e06en
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun Q _ _ ↦ hw Q)
    intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    obtain ⟨hQS, hQR, -⟩ := hXmem Q hQ.1
    refine ⟨hQS, ?_, hξ'in Q hQ.1⟩
    show Q.square.set ⊆ (anc' Q1).set
    rw [← hQ.2]
    exact e06anc_sub Q R.k (e02_k_le _ _ hQR)
  have hcard := e06_card4 R X gr (fun Q hQ ↦ ⟨(hXmem Q hQ).2.1, hgrid Q (hXP hQ)⟩)
  have hRv0 : 0 ≤ thr * R.vol := mul_nonneg hthr (by rw [hRv]; positivity)
  calc ∑ A ∈ X.image anc', ∑ Q ∈ X.filter (fun Q ↦ anc' Q = A), w Q
      ≤ ∑ A ∈ X.image anc', thr * R.vol := Finset.sum_le_sum hinner
    _ = (X.image anc').card * (thr * R.vol) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (thr * R.vol) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hRv0
    _ = 4 * thr * R.vol := by ring

def k13e05_lvl (σ : ℝ) (w : SquareTile → ℝ) (Cand : Finset SquareTop) (J0 : ℤ) (P : Finset SquareTile) :
    ℕ → Finset SquareTile
  | 0 => P
  | n + 1 => k13e05_st σ w (e06thr (J0 - n)) Cand (k13e05_lvl σ w Cand J0 P n)
      (k13e05_N σ w (e06thr (J0 - n)) Cand (k13e05_lvl σ w Cand J0 P n))

def k13e05_F (σ : ℝ) (w : SquareTile → ℝ) (Cand : Finset SquareTop) (J0 : ℤ) (P : Finset SquareTile)
    (n : ℕ) : SquareForest :=
  k13e05_forest σ w (e06thr (J0 - n)) Cand (k13e05_lvl σ w Cand J0 P n)

section levels
variable (σ : ℝ) (w : SquareTile → ℝ) (Cand : Finset SquareTop) (J0 : ℤ) (P : Finset SquareTile)
  (hw : ∀ Q, 0 ≤ w Q) (h7 : ∀ Q ∈ P, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set)

lemma k13e05_lvl_sub (n : ℕ) : k13e05_lvl σ w Cand J0 P n ⊆ P := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (k13e05_st_subS σ _ _ _ _ _).trans ih

include hw h7

omit hw in
lemma k13e05_lvl_h7 (n : ℕ) : ∀ Q ∈ k13e05_lvl σ w Cand J0 P n,
    Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set :=
  fun Q hQ ↦ h7 Q (k13e05_lvl_sub σ w Cand J0 P n hQ)

lemma k13e05_lvl_succ (n : ℕ) :
    k13e05_lvl σ w Cand J0 P (n + 1) = k13e05_lvl σ w Cand J0 P n \ (k13e05_F σ w Cand J0 P n).members := by
  rw [k13e05_F, k13e05_forest_members σ _ _ _ _ hw (e06thr_nonneg _) (k13e05_lvl_h7 σ w Cand J0 P h7 n)]
  ext Q
  simp only [Finset.mem_sdiff]
  constructor
  · intro h
    have hsub := k13e05_st_subS σ w (e06thr (J0 - n)) Cand (k13e05_lvl σ w Cand J0 P n)
      (k13e05_N σ w (e06thr (J0 - n)) Cand (k13e05_lvl σ w Cand J0 P n))
    exact ⟨hsub h, fun h' ↦ h'.2 h⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨h1, h3⟩

lemma k13e05_F_sub (n : ℕ) : (k13e05_F σ w Cand J0 P n).members ⊆ k13e05_lvl σ w Cand J0 P n := by
  rw [k13e05_F, k13e05_forest_members σ _ _ _ _ hw (e06thr_nonneg _) (k13e05_lvl_h7 σ w Cand J0 P h7 n)]
  exact Finset.sdiff_subset

lemma k13e05_lvl_anti {n m : ℕ} (h : n ≤ m) : k13e05_lvl σ w Cand J0 P m ⊆ k13e05_lvl σ w Cand J0 P n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [k13e05_lvl_succ σ w Cand J0 P hw h7 m]
    exact Finset.sdiff_subset.trans ih

lemma k13e05_lvl_noelig (n : ℕ) : ∀ t ∈ Cand,
    e06en w (k13e05_lvl σ w Cand J0 P (n + 1)) t ≤ e06thr (J0 - n) * t.R.vol := by
  intro t ht
  have hs := k13e05_N_spec σ w (e06thr (J0 - n)) Cand (k13e05_lvl σ w Cand J0 P n) hw (e06thr_nonneg _)
    (k13e05_lvl_h7 σ w Cand J0 P h7 n)
  by_contra hcon
  push Not at hcon
  exact hs ⟨t, Finset.mem_filter.mpr ⟨ht, hcon⟩⟩

lemma k13e05_F_disj {n m : ℕ} (h : n ≠ m) :
    Disjoint (k13e05_F σ w Cand J0 P n).members (k13e05_F σ w Cand J0 P m).members := by
  have key : ∀ a b : ℕ, a < b →
      Disjoint (k13e05_F σ w Cand J0 P a).members (k13e05_F σ w Cand J0 P b).members := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro Q ha hb
    have h1 := k13e05_lvl_anti σ w Cand J0 P hw h7 (show a + 1 ≤ b by omega)
      (k13e05_F_sub σ w Cand J0 P hw h7 b hb)
    rw [k13e05_lvl_succ σ w Cand J0 P hw h7 a, Finset.mem_sdiff] at h1
    exact h1.2 ha
  rcases lt_or_gt_of_ne h with h' | h'
  · exact key n m h'
  · exact (key m n h').symm

lemma k13e05_cover (N : ℕ) (Q : SquareTile) (hQ : Q ∈ P) (hQN : Q ∉ k13e05_lvl σ w Cand J0 P (N + 1)) :
    ∃ n ≤ N, Q ∈ (k13e05_F σ w Cand J0 P n).members := by
  induction N with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [k13e05_lvl_succ σ w Cand J0 P hw h7 0, Finset.mem_sdiff] at hQN
    push Not at hQN
    exact hQN hQ
  | succ N ih =>
    by_cases h : Q ∈ k13e05_lvl σ w Cand J0 P (N + 1)
    · refine ⟨N + 1, le_rfl, ?_⟩
      rw [k13e05_lvl_succ σ w Cand J0 P hw h7 (N + 1), Finset.mem_sdiff] at hQN
      push Not at hQN
      exact hQN h
    · obtain ⟨n, hn, hm⟩ := ih h
      exact ⟨n, by omega, hm⟩

end levels

lemma k13e05_universe_mono (σ c : ℝ) (a : Fin 3) (P P' : Finset SquareTile) (hP : GenSquareUniverse σ c a P)
    (h : P' ⊆ P) : GenSquareUniverse σ c a P' := by
  obtain ⟨⟨h0, h1, h2, h3, hval, ⟨r, s, hrs⟩, hlow⟩, hk, rh, hrh⟩ := hP
  have himg : P'.image SquareTile.vertical ⊆ P.image SquareTile.vertical := Finset.image_subset_image h
  exact ⟨⟨h0, h1, h2, h3, fun p hp ↦ hval p (himg hp), ⟨r, s, fun p hp ↦ hrs p (himg hp)⟩,
    fun p hp ↦ hlow p (himg hp)⟩,
    fun Q hQ ↦ hk Q (h hQ), rh, fun Q hQ ↦ hrh Q (h hQ)⟩

lemma k13e05_family_mono (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) (P P' : Finset SquareTile) (ψ : SquareTile → SchwartzMap Plane ℂ)
    (hP : GenSquarePacketFamily A Rw σ c a γ P ψ) (h : P' ⊆ P) : GenSquarePacketFamily A Rw σ c a γ P' ψ :=
  ⟨k13e05_universe_mono σ c a P P' hP.1 h, hP.2.1, fun Q hQ ↦ hP.2.2 Q (h hQ)⟩

/-- The two-dimensional energy decomposition for generalized classes. The output
    specification includes all testing tops and coverage of nonzero coefficients. -/
lemma k13e05_energy (A Rw σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ) : ∃ C > 0,
    ∀ (P : Finset SquareTile) (ψ : SquareTile → SchwartzMap Plane ℂ) (g : Plane → ℂ),
    GenSquarePacketFamily A Rw σ c a γ P ψ → MemLp g 2 volume →
    ∃ D : EnergyLevels, EnergyLevelsSpec P (squareCoeff g ψ) (l2Sq g) C D := by
  obtain ⟨C0, hC0, hE05⟩ := k13e05_bessel A Rw σ c a γ
  refine ⟨4 * C0, by positivity, ?_⟩
  intro P ψ g hfam hg
  have hU := hfam.1
  set w : SquareTile → ℝ := fun Q ↦ ‖coeff g (ψ Q)‖ ^ 2 with hwdef
  have hw : ∀ Q, 0 ≤ w Q := fun Q ↦ by positivity
  have h7 : ∀ Q ∈ P, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set := fun Q hQ ↦
    (hU.1.2.2.2.2.1 _ (Finset.mem_image_of_mem _ hQ)).2.2.2.2.2.1
  have hgl := e05_l2Sq_nonneg g
  set T0 := ∑ Q ∈ P, w Q with hT0
  obtain ⟨J0, hJ00, hJ0⟩ := e06_J0 T0
  obtain ⟨J1, hJ10, hJ1⟩ := e06_J1 P w hw J0
  have hτ : 0 < e06thr J1 := by unfold e06thr; have := pow2_pos J1; positivity
  obtain ⟨K, hK0, hKk, hKbig⟩ := e06_K P T0 (e06thr J1) hτ
  set Cand := e06cand P K with hCand
  set N := (J0 - J1).toNat with hN
  have hgridC := k13e05_cand_grid σ c a P hU K
  have hlvlP : ∀ n, k13e05_lvl σ w Cand J0 P n ⊆ P := k13e05_lvl_sub σ w Cand J0 P
  -- non-eligibility at the start of every level
  have hno : ∀ n : ℕ, ∀ t ∈ Cand,
      e06en w (k13e05_lvl σ w Cand J0 P n) t ≤ e06thr (J0 - n + 1) * t.R.vol := by
    intro n t ht
    cases n with
    | zero =>
      have h1 : e06en w P t ≤ T0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun Q _ _ ↦ hw Q)
      have h2 := e06_cand_vol P K t ht
      have h3 := e06thr_nonneg (J0 + 1)
      simp only [Nat.cast_zero, sub_zero]
      show e06en w P t ≤ _
      nlinarith
    | succ m =>
      have := k13e05_lvl_noelig σ w Cand J0 P hw h7 m t ht
      have e : J0 - ((m + 1 : ℕ) : ℤ) + 1 = J0 - m := by push_cast; ring
      rw [e]; exact this
  have hbig : ∀ n : ℕ, n ≤ N + 1 → T0 ≤ 4 * e06thr (J0 - n + 1) * pow2 K ^ 2 := by
    intro n hn
    have : e06thr J1 ≤ e06thr (J0 - n + 1) := e06thr_mono (by omega)
    have : 0 ≤ pow2 K ^ 2 := by positivity
    nlinarith
  -- the Bessel bounds on every level in range
  have hE : ∀ n : ℕ, n ≤ N →
      (∑ Q ∈ (k13e05_F σ w Cand J0 P n).twoMembers, ‖coeff g (ψ Q)‖ ^ 2) ≤ C0 * l2Sq g ∧
      (k13e05_F σ w Cand J0 P n).cost ≤ C0 * (pow2 (J0 - n) / 2) ^ (-2:ℤ) * l2Sq g := by
    intro n hn
    set ℓ := J0 - (n : ℤ) with hℓ
    set S := k13e05_lvl σ w Cand J0 P n with hSdef
    have hS : S ⊆ P := hlvlP n
    have h7S : ∀ Q ∈ S, Q.vertical.omega.dilate 7 ⊆ Q.vertical.coarse.set :=
      fun Q hQ ↦ h7 Q (hS hQ)
    set F := k13e05_F σ w Cand J0 P n with hF
    have hFdef : F = k13e05_forest σ w (e06thr ℓ) Cand S := rfl
    have hmem : F.members ⊆ S := k13e05_F_sub σ w Cand J0 P hw h7 n
    have hfamF := k13e05_family_mono A Rw σ c a γ P F.members ψ hfam (hmem.trans hS)
    have hthr := e06thr_nonneg ℓ
    have hfull : FullOrderedSelectionS σ S F := by
      rw [hFdef]
      exact k13e05_forest_full σ w (e06thr ℓ) Cand S hw hthr h7S
        (fun t ht Q hQ ↦ hgridC t ht Q (hS hQ))
    have hSD := k13e05_strong σ c a S F (k13e05_universe_mono σ c a P S hU hS) hfull
    have htree : ∀ i, IsSquareTree (F.tiles i) (F.top i) := by
      rw [hFdef]; exact k13e05_forest_tree σ w (e06thr ℓ) Cand S
    have hdisj : ∀ i j, i ≠ j → Disjoint (F.tiles i) (F.tiles j) := by
      rw [hFdef]; exact k13e05_forest_disj σ w (e06thr ℓ) Cand S hw hthr h7S
    set eps := pow2 ℓ / 2 with heps
    have heps0 : 0 < eps := by have := pow2_pos ℓ; positivity
    have hsmall : ∀ Q ∈ F.twoMembers, ‖coeff g (ψ Q)‖ ≤ eps * Real.sqrt Q.square.vol := by
      intro Q hQ
      have hQS := hmem (e06_two_sub_members F hQ)
      have h1 := k13e05_single σ c a P S hU hS w hw (e06thr (ℓ + 1)) K (hno n) Q hQS (hKk Q (hS hQS))
      rw [e06thr_succ] at h1
      have hv : 0 ≤ Q.square.vol := by rw [Cube.vol]; positivity
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
        Real.sq_sqrt hv]
      exact h1
    have hlarge : eps ^ 2 / 4 * F.cost ≤ ∑ Q ∈ F.twoMembers, ‖coeff g (ψ Q)‖ ^ 2 := by
      have := k13e05_forest_large σ w (e06thr ℓ) Cand S hw hthr h7S
      rw [← hFdef] at this
      have e : eps ^ 2 / 4 = e06thr ℓ := by rw [heps]; unfold e06thr; ring
      rw [e]; exact this
    have := hE05 F ψ g eps hfamF hg heps0 htree hdisj hSD hsmall hlarge
    exact this
  -- the forests indexed by the integer level
  set empty : SquareForest := ⟨0, Fin.elim0, Fin.elim0⟩ with hempty
  set Fz : ℤ → SquareForest := fun j ↦
    if J1 ≤ j ∧ j ≤ J0 then k13e05_F σ w Cand J0 P (J0 - j).toNat else empty with hFz
  have hcase : ∀ j, (J1 ≤ j ∧ j ≤ J0 ∧ Fz j = k13e05_F σ w Cand J0 P (J0 - j).toNat) ∨ Fz j = empty := by
    intro j
    by_cases h : J1 ≤ j ∧ j ≤ J0
    · left; exact ⟨h.1, h.2, by simp only [hFz, ite_eq_left h]⟩
    · right; simp only [hFz, ite_eq_right h]
  have hlev : ∀ j, J1 ≤ j → j ≤ J0 → J0 - (((J0 - j).toNat : ℕ) : ℤ) = j := by
    intro j h1 h2; omega
  refine ⟨⟨fun j ↦ (Fz j).members, Fz⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- layers inside P
    intro j
    refine ⟨?_, rfl⟩
    show (Fz j).members ⊆ P
    rcases hcase j with ⟨-, -, he⟩ | he <;> rw [he]
    · exact (k13e05_F_sub σ w Cand J0 P hw h7 _).trans (hlvlP _)
    · rw [hempty, e06_empty_members]; exact Finset.empty_subset _
  · -- layers disjoint
    intro j k hjk
    show Disjoint (Fz j).members (Fz k).members
    rcases hcase j with ⟨hj1, hj2, he⟩ | he
    · rcases hcase k with ⟨hk1, hk2, he'⟩ | he'
      · rw [he, he']
        apply k13e05_F_disj σ w Cand J0 P hw h7
        omega
      · rw [he', hempty, e06_empty_members]; exact Finset.disjoint_empty_right _
    · rw [he, hempty, e06_empty_members]; exact Finset.disjoint_empty_left _
  · -- coverage of nonzero coefficients
    intro Q hQ haQ
    have hwQ : w Q ≠ 0 := by
      intro h0
      apply haQ
      have h1 := e06_a_w g ψ Q
      have hv : 0 < Q.square.vol := by rw [Cube.vol]; exact pow_pos (pow2_pos _) 2
      have : ‖squareCoeff g ψ Q‖ ^ 2 * Q.square.vol = 0 := by rw [h1]; exact h0
      have : ‖squareCoeff g ψ Q‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hv.ne'
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    have hnot : Q ∉ k13e05_lvl σ w Cand J0 P (N + 1) := by
      intro hQN
      have h1 := k13e05_single σ c a P _ hU (hlvlP (N + 1)) w hw _ K (hno (N + 1)) Q hQN (hKk Q hQ)
      have e : J0 - ((N + 1 : ℕ) : ℤ) + 1 = J1 := by push_cast; omega
      rw [e] at h1
      linarith [hJ1 Q hQ hwQ]
    obtain ⟨n, hn, hQn⟩ := k13e05_cover σ w Cand J0 P hw h7 N Q hQ hnot
    refine ⟨J0 - n, ?_⟩
    have hin : J1 ≤ J0 - n ∧ J0 - n ≤ J0 := by omega
    show Q ∈ (Fz (J0 - n)).members
    simp only [hFz, ite_eq_left hin]
    have : (J0 - (J0 - (n : ℤ))).toNat = n := by omega
    rw [this]; exact hQn
  · -- finitely many levels
    refine ⟨Finset.Icc J1 J0, fun j hj ↦ ?_⟩
    rw [Finset.mem_Icc] at hj
    show (Fz j).members = ∅
    simp only [hFz, ite_eq_right hj, hempty, e06_empty_members]
  · -- trees
    intro j
    show ∀ i, IsSquareTree ((Fz j).tiles i) ((Fz j).top i)
    rcases hcase j with ⟨-, -, he⟩ | he <;> rw [he]
    · exact k13e05_forest_tree σ w _ Cand _
    · intro i; exact Fin.elim0 i
  · -- disjoint trees
    intro j
    show ∀ i k, i ≠ k → Disjoint ((Fz j).tiles i) ((Fz j).tiles k)
    rcases hcase j with ⟨-, -, he⟩ | he <;> rw [he]
    · exact k13e05_forest_disj σ w _ Cand _ hw (e06thr_nonneg _) (fun Q hQ ↦ h7 Q (hlvlP _ hQ))
    · intro i; exact Fin.elim0 i
  · -- grids
    intro j
    show ∀ i Q, Q ∈ P → Q.square.grid = ((Fz j).top i).R.grid
    rcases hcase j with ⟨-, -, he⟩ | he <;> rw [he]
    · intro i Q hQ
      have := k13e05_forest_top_elig σ w _ Cand _ hw (e06thr_nonneg _) (fun Q hQ ↦ h7 Q (hlvlP _ hQ)) i
      exact hgridC _ (Finset.mem_filter.mp this).1 Q hQ
    · intro i; exact Fin.elim0 i
  · -- cost
    intro j
    show (Fz j).cost ≤ 4 * C0 * (pow2 j) ^ (-2:ℤ) * l2Sq g
    rcases hcase j with ⟨hj1, hj2, he⟩ | he <;> rw [he]
    · have h := (hE (J0 - j).toNat (by omega)).2
      rw [hlev j hj1 hj2, e06_inv_half _ (pow2_pos _)] at h
      linarith
    · rw [hempty, e06_empty_cost]
      have : 0 ≤ pow2 j ^ (-2:ℤ) := by have := pow2_pos j; positivity
      positivity
  · -- two-tree coefficient energy
    intro j
    show ∑ Q ∈ (Fz j).twoMembers, ‖squareCoeff g ψ Q‖ ^ 2 * Q.square.vol ≤ 4 * C0 * l2Sq g
    rcases hcase j with ⟨hj1, hj2, he⟩ | he <;> rw [he]
    · have h := (hE (J0 - j).toNat (by omega)).1
      simp_rw [e06_a_w]
      nlinarith [mul_nonneg hC0.le hgl]
    · rw [hempty, e06_empty_two, Finset.sum_empty]; positivity
  · -- inherited Carleson bounds
    intro j
    show SquareEnergyBound (Fz j).members (squareCoeff g ψ) (pow2 j)
    rcases hcase j with ⟨hj1, hj2, he⟩ | he <;> rw [he]
    · intro R ξ
      set n := (J0 - j).toNat with hn
      simp_rw [e06_a_w]
      have hsub := k13e05_F_sub σ w Cand J0 P hw h7 n
      have hb := k13e05_bound σ c a P (k13e05_lvl σ w Cand J0 P n) hU (hlvlP n) w hw _
        (e06thr_nonneg _) K (hno n) (hbig n (by omega)) R ξ
      have e : J0 - (n : ℤ) + 1 = j + 1 := by rw [hn, hlev j hj1 hj2]
      rw [e, e06thr_succ] at hb
      calc _ ≤ ∑ Q ∈ (k13e05_lvl σ w Cand J0 P n).filter
            (fun Q ↦ Q.square.set ⊆ R.set ∧ ξ ∈ Q.vertical.omega.dilate 7), w Q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
              (fun Q _ _ ↦ hw Q)
        _ ≤ _ := hb
        _ = pow2 j ^ 2 * R.vol := by ring
    · intro R ξ
      rw [hempty, e06_empty_members, Finset.filter_empty, Finset.sum_empty]
      have : 0 ≤ R.vol := by rw [Cube.vol]; positivity
      positivity

/-- The two-dimensional energy decomposition for generalized classes. -/
theorem k13_e06 : K13_e06 := by
  intro A Rw σ c a γ _
  exact k13e05_energy A Rw σ c a γ
lemma k13e07_decay (A σ c : ℝ) (a : Fin 3) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (hfam : GenPacketFamily A σ c a P φ) (p : Tile) (hp : p ∈ P) (x : ℝ) :
    ‖φ p x‖ ≤ A * (Real.sqrt p.I.length)⁻¹ * ((1 + |x - p.I.center| / p.I.length) ^ 40)⁻¹ := by
  have h := (hfam.2.2 p hp).1 0 (by norm_num) x
  rw [iteratedDeriv_zero] at h
  have hm : ‖modulation (-lowerCenterS σ c p) (φ p) x‖ = ‖φ p x‖ := by
    unfold modulation character
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hm] at h
  have hL : 0 < p.I.length := pow2_pos _
  have e1 : p.I.length ^ (-(1/2:ℝ) - ((0:ℕ):ℝ)) = (Real.sqrt p.I.length)⁻¹ := by
    rw [Nat.cast_zero, sub_zero, Real.rpow_neg hL.le, Real.sqrt_eq_rpow]
  have e2 : (1 + |x - p.I.center| / p.I.length) ^ (-(40:ℤ)) =
      ((1 + |x - p.I.center| / p.I.length) ^ 40)⁻¹ := by
    rw [zpow_neg, show (40:ℤ) = ((40:ℕ):ℤ) by norm_num, zpow_natCast]
  rw [e1, e2] at h
  exact h

lemma k13e07_orthP (A σ c : ℝ) (a : Fin 3) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (hfam : GenPacketFamily A σ c a P φ) (p q : Tile) (hp : p ∈ P) (hq : q ∈ P)
    (hd : Disjoint (p.lowerS σ c) (q.lowerS σ c)) : coeff (φ p) (φ q) = 0 := by
  apply e07_orth
  intro ξ
  by_contra hne
  push Not at hne
  have h1 := (hfam.2.2 p hp).2 (subset_tsupport _ hne.1)
  have h2 := (hfam.2.2 q hq).2 (subset_tsupport _ hne.2)
  exact Set.disjoint_left.mp hd h1 h2

lemma k13e07_corrP (A σ c : ℝ) (a : Fin 3) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (hfam : GenPacketFamily A σ c a P φ) (p q : Tile) (hp : p ∈ P) (hq : q ∈ P)
    (hle : p.I.length ≤ q.I.length) :
    ‖coeff (φ p) (φ q)‖ ≤ A ^ 2 * e03K * (Real.sqrt p.I.length / Real.sqrt q.I.length) *
      ((1 + |p.I.center - q.I.center| / q.I.length) ^ 5)⁻¹ :=
  e07_corr A _ _ (pow2_pos _) hle _ _ _ _ (k13e07_decay A σ c a P φ hfam p hp)
    (k13e07_decay A σ c a P φ hfam q hq)

def k13e07_Full (σ : ℝ) (P : Finset Tile) (F : e07Forest) : Prop :=
  (∀ i p, p ∈ P → p.I.grid = (F.top i).I.grid) ∧
  (∀ i j, i ≤ j → σ * (F.top i).freq ≤ σ * (F.top j).freq) ∧
  ∀ i p, p ∈ F.tiles i ↔ p ∈ P ∧ (∀ j, j < i → p ∉ F.tiles j) ∧
    p.I.set ⊆ (F.top i).I.set ∧ (F.top i).freq ∈ p.coarse.set

def k13e07_Strong (F : e07Forest) (σ c : ℝ) : Prop :=
  ∀ i j p₁ p₂, p₁ ∈ e07two (F.tiles i) (F.top i) → p₂ ∈ e07two (F.tiles j) (F.top j) →
    p₁.I.k < p₂.I.k → (p₁.lowerS σ c ∩ p₂.lowerS σ c).Nonempty →
    i ≠ j ∧ Disjoint p₁.I.set (F.top j).I.set

lemma k13e07_interval (σ c : ℝ) (_a : Fin 3) (p : Tile) (hσ : σ = 1 ∨ σ = -1)
    (hp : ValidTileS σ c p) (ξ η : ℝ)
    (hξ : ξ ∈ p.omega.dilate 3) (hη : η ∈ p.lowerS σ c) :
    (c - 2) / p.I.length ≤ σ * (ξ - η) ∧ σ * (ξ - η) ≤ (c + 2) / p.I.length := by
  obtain ⟨-, hk, -⟩ := hp
  have hL : 0 < p.I.length := pow2_pos _
  have hl : p.omega.length = 1 / p.I.length := by
    simp only [Cell.length, pow2, hk, zpow_neg, one_div]
  simp only [Tile.lowerS, Set.mem_ofPred_eq, Cell.set, mem_Ico] at hη
  simp only [Cell.dilate, Cell.center, mem_Ico] at hξ
  rw [hl] at hη hξ
  have e1 : (c - 2) / p.I.length = c / p.I.length - 2 * (1 / p.I.length) := by ring
  have e2 : (c + 2) / p.I.length = c / p.I.length + 2 * (1 / p.I.length) := by ring
  have e3 : σ * c / p.I.length = σ * (c / p.I.length) := by ring
  rw [e1, e2]
  rw [e3] at hη
  rcases hσ with rfl | rfl
  · constructor <;> nlinarith [hη.1, hη.2, hξ.1, hξ.2]
  · constructor <;> nlinarith [hη.1, hη.2, hξ.1, hξ.2]

lemma k13e07_strong (σ c : ℝ) (a : Fin 3) (P : Finset Tile) (F : e07Forest)
    (hP : GenUniverse σ c a P)
    (hF : k13e07_Full σ P F) : k13e07_Strong F σ c := by
  obtain ⟨hgrid, hmono, hiff⟩ := hF
  intro i j p₁ p₂ hp₁ hp₂ hk ⟨η, hη₁, hη₂⟩
  simp only [e07two, Finset.mem_filter] at hp₁ hp₂
  obtain ⟨hp₁i, hξ₁⟩ := hp₁
  obtain ⟨hp₂j, hξ₂⟩ := hp₂
  obtain ⟨hp₁P, hp₁prev, hp₁sub, hp₁co⟩ := (hiff i p₁).mp hp₁i
  obtain ⟨hp₂P, -, hp₂sub, -⟩ := (hiff j p₂).mp hp₂j
  have hσ : σ = 1 ∨ σ = -1 := hP.1
  have hc1 : (512:ℝ) ≤ c := hP.2.1
  have hv1 := hP.2.2.2.2.1 p₁ hp₁P
  have hv2 := hP.2.2.2.2.1 p₂ hp₂P
  have e1 := k13e07_interval σ c a p₁ hσ hv1 _ _ hξ₁ hη₁
  have e2 := k13e07_interval σ c a p₂ hσ hv2 _ _ hξ₂ hη₂
  set L₁ := p₁.I.length with hL₁
  set L₂ := p₂.I.length with hL₂
  have hL₁p : 0 < L₁ := pow2_pos _
  have hL₂p : 0 < L₂ := pow2_pos _
  have hL : 2 * L₁ ≤ L₂ := by
    simp only [hL₁, hL₂, Cell.length, pow2]
    rw [← zpow_one_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsep : (c + 2) / L₂ < (c - 2) / L₁ := by
    rw [div_lt_div_iff₀ hL₂p hL₁p]; nlinarith
  have hlt : σ * (F.top j).freq < σ * (F.top i).freq := by
    have := e1.1; have := e2.2; nlinarith
  have hji : j < i := by
    by_contra h; push Not at h
    linarith [hmono i j h]
  refine ⟨(ne_of_lt hji).symm, ?_⟩
  rw [Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  apply (hp₁prev j hji)
  have hkR : p₂.I.k ≤ (F.top j).I.k := e07_cell_k_le _ _ hp₂sub
  have hsubj : p₁.I.set ⊆ (F.top j).I.set :=
    e07_cell_subset _ _ (hgrid j p₁ hp₁P) (by omega) x hx₁ hx₂
  obtain ⟨-, -, -, -, -, h7, h3⟩ := hv1
  have hηco : η ∈ p₁.coarse.set := by
    apply h3
    simp only [Tile.lowerS, Set.mem_ofPred_eq] at hη₁
    simp only [Set.mem_ofPred_eq]
    simp only [Cell.set, Cell.dilate, Cell.center, mem_Ico] at hη₁ ⊢
    have := pow2_pos p₁.omega.k
    simp only [Cell.length] at hη₁ ⊢
    constructor <;> linarith [hη₁.1, hη₁.2]
  have h37 : p₁.omega.dilate 3 ⊆ p₁.omega.dilate 7 := by
    intro y hy
    simp only [Cell.dilate, mem_Ico] at hy ⊢
    have := pow2_pos p₁.omega.k
    simp only [Cell.length] at hy ⊢
    constructor <;> linarith [hy.1, hy.2]
  have hξco : (F.top i).freq ∈ p₁.coarse.set := h7 (h37 hξ₁)
  have hpos : 0 < (c - 2) / L₂ := div_pos (by linarith) hL₂p
  have hηξ : 0 < σ * ((F.top j).freq - η) := by linarith [e2.1]
  have hfco : (F.top j).freq ∈ p₁.coarse.set := by
    simp only [Cell.set, mem_Ico] at hηco hξco ⊢
    rcases hσ with h | h <;> rw [h] at hηξ hlt
    · exact ⟨by linarith [hηco.1], by linarith [hξco.2]⟩
    · exact ⟨by linarith [hξco.1], by linarith [hηco.2]⟩
  exact (hiff j p₁).mpr ⟨hp₁P, fun j' hj' ↦ hp₁prev j' (hj'.trans hji), hsubj, hfco⟩

/-! ### One-dimensional tile combinatorics -/

lemma k13e07_inj (σ c : ℝ) (a : Fin 3) (P : Finset Tile) (hP : GenUniverse σ c a P) (p q : Tile) (hp : p ∈ P)
    (hq : q ∈ P) (hI : p.I = q.I) (hω : p.omega = q.omega) : p = q := by
  obtain ⟨-, -, -, -, hval, ⟨r, s, hrs⟩, -⟩ := hP
  obtain ⟨-, -, -, -, hco, h7, -⟩ := hval p hp
  obtain ⟨-, -, -, -, hco', h7', -⟩ := hval q hq
  obtain ⟨-, hcg, hb⟩ := hrs p hp
  obtain ⟨-, hcg', hb'⟩ := hrs q hq
  have hC : p.coarse = q.coarse := by
    have x1 := h7 (e05_center_mem_dilate p.omega)
    have x2 := h7' (e05_center_mem_dilate q.omega)
    rw [← hω] at x2
    have hck : p.coarse.k = q.coarse.k := by rw [hco, hco', hI]
    have e1 : p.coarse = Cell.mk p.coarse.k p.coarse.index s := e05_cell_ext _ _ rfl rfl hcg
    have e2 : q.coarse = Cell.mk p.coarse.k q.coarse.index s := e05_cell_ext _ _ hck.symm rfl hcg'
    rw [e1] at x1; rw [e2] at x2
    have := Cell.index_unique _ _ _ _ _ x1 x2
    exact e05_cell_ext _ _ hck this (hcg.trans hcg'.symm)
  exact e05_tile_ext _ _ hI hω hC (hb.trans hb'.symm)

lemma k13e07_mult (σ c : ℝ) (a : Fin 3) (P Ps : Finset Tile) (hP : GenUniverse σ c a P) (hPs : Ps ⊆ P) (ξ : ℝ)
    (hξ : ∀ p ∈ Ps, ξ ∈ p.omega.dilate 3) (J : Cell) :
    (Ps.filter (fun p ↦ p.I = J)).card ≤ 3 := by
  have hval : ∀ p ∈ P, ValidTileS σ c p := hP.2.2.2.2.1
  set len := pow2 (-J.k) with hlen
  have hl : 0 < len := pow2_pos _
  set N : ℤ := ⌊ξ / len + 1⌋ with hN
  have hω : ∀ p ∈ Ps.filter (fun p ↦ p.I = J),
      p.omega = Cell.mk (-J.k) p.omega.index 0 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hk, hg, -⟩ := hval p (hPs hp.1)
    exact e05_cell_ext _ _ (by rw [hk, hp.2]) rfl hg
  have hmaps : ∀ p ∈ Ps.filter (fun p ↦ p.I = J),
      p.omega.index ∈ Finset.Icc (N - 2) N := by
    intro p hp
    have hx := hξ p (Finset.mem_filter.mp hp).1
    rw [hω p hp] at hx
    simp only [Cell.dilate, Cell.center, Cell.length, mem_Ico] at hx
    rw [Cell.left_eq] at hx
    simp only [CharP.cast_eq_zero, mul_zero, zero_div, add_zero] at hx
    rw [← hlen] at hx
    set m := p.omega.index
    have h1 : (m : ℝ) - 1 ≤ ξ / len := by
      rw [le_div_iff₀ hl]; nlinarith [hx.1]
    have h2 : ξ / len < m + 2 := by
      rw [div_lt_iff₀ hl]; nlinarith [hx.2]
    rw [Finset.mem_Icc]
    constructor
    · have := Int.floor_le (ξ / len + 1)
      rw [← hN] at this
      have : (N : ℝ) < m + 3 := by linarith
      have : N < m + 3 := by exact_mod_cast this
      omega
    · exact Int.le_floor.mpr (by linarith)
  have hinj : Set.InjOn (fun p : Tile ↦ p.omega.index)
      (Ps.filter (fun p ↦ p.I = J) : Set Tile) := by
    intro p hp q hq he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have hpf : p ∈ Ps.filter (fun p ↦ p.I = J) := Finset.mem_filter.mpr hp
    have hqf : q ∈ Ps.filter (fun p ↦ p.I = J) := Finset.mem_filter.mpr hq
    apply k13e07_inj σ c a P hP p q (hPs hp.1) (hPs hq.1) (hp.2.trans hq.2.symm)
    rw [hω p hpf, hω q hqf]
    simp only at he; rw [he]
  calc (Ps.filter (fun p ↦ p.I = J)).card ≤ (Finset.Icc (N - 2) N).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 3 := by simp

lemma k13e07_same_scale_lower (σ c : ℝ) (a : Fin 3) (P : Finset Tile) (hP : GenUniverse σ c a P)
    (p q : Tile) (hp : p ∈ P) (hq : q ∈ P) (hk : p.I.k = q.I.k)
    (hne : (p.lowerS σ c ∩ q.lowerS σ c).Nonempty) : p.omega = q.omega := by
  obtain ⟨-, hk1, hg1, -⟩ := hP.2.2.2.2.1 p hp
  obtain ⟨-, hk2, hg2, -⟩ := hP.2.2.2.2.1 q hq
  obtain ⟨η, h1, h2⟩ := hne
  by_contra hne'
  have hL : p.I.length = q.I.length := by simp only [Cell.length, hk]
  have hd := e07_cell_disj p.omega q.omega (by rw [hk1, hk2, hk]) (hg1.trans hg2.symm) hne'
  simp only [Tile.lowerS, Set.mem_ofPred_eq] at h1 h2
  rw [hL] at h1
  exact Set.disjoint_left.mp hd h1 h2

lemma k13e07_lower_sub (σ c : ℝ) (a : Fin 3) (P : Finset Tile) (hP : GenUniverse σ c a P)
    (p q : Tile) (hp : p ∈ P) (hq : q ∈ P) (hk : p.I.k ≤ q.I.k)
    (hne : (p.lowerS σ c ∩ q.lowerS σ c).Nonempty) : q.lowerS σ c ⊆ p.lowerS σ c := by
  obtain ⟨-, hk1, -⟩ := hP.2.2.2.2.1 p hp
  obtain ⟨-, hk2, -⟩ := hP.2.2.2.2.1 q hq
  obtain ⟨np, hnp⟩ := hP.2.2.2.2.2.2 p hp
  obtain ⟨nq, hnq⟩ := hP.2.2.2.2.2.2 q hq
  obtain ⟨η, h1, h2⟩ := hne
  rw [hnp] at h1 ⊢; rw [hnq] at h2 ⊢
  exact e07_cell_subset _ _ rfl (by show q.omega.k ≤ p.omega.k; omega) η h2 h1

lemma k13e07_lattice (σ c : ℝ) (a : Fin 3) (P Ps : Finset Tile) (hP : GenUniverse σ c a P) (hPs : Ps ⊆ P)
    (p : Tile) (hp : p ∈ P) :
    ∑ q ∈ Ps.filter (fun q ↦ q.I.k = p.I.k ∧ q.omega = p.omega),
      ((1 + |q.I.center - p.I.center| / p.I.length) ^ 5)⁻¹ ≤ 2 * e05bSm := by
  set Fl := Ps.filter (fun q ↦ q.I.k = p.I.k ∧ q.omega = p.omega) with hFl
  have hL : 0 < p.I.length := pow2_pos _
  have hP' : GenUniverse σ c a P := hP
  obtain ⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩ := hP
  have hmemF : ∀ q ∈ Fl, q ∈ P ∧ q.I.k = p.I.k ∧ q.omega = p.omega := by
    intro q hq
    rw [hFl, Finset.mem_filter] at hq
    exact ⟨hPs hq.1, hq.2.1, hq.2.2⟩
  have hgr : ∀ q ∈ P, q.I.grid = p.I.grid := fun q hq ↦ (hrs q hq).1.trans (hrs p hp).1.symm
  set κ : Tile → ℤ := fun q ↦ q.I.index - p.I.index with hκ
  have hinj : Set.InjOn κ (Fl : Set Tile) := by
    intro x hx y hy he
    simp only [Finset.mem_coe] at hx hy
    obtain ⟨hxP, hxk, hxω⟩ := hmemF x hx
    obtain ⟨hyP, hyk, hyω⟩ := hmemF y hy
    simp only [hκ] at he
    apply k13e07_inj σ c a P hP' x y hxP hyP _ (hxω.trans hyω.symm)
    exact e05_cell_ext _ _ (hxk.trans hyk.symm) (by omega) ((hgr x hxP).trans (hgr y hyP).symm)
  have hpt : ∀ q ∈ Fl, ((1 + |q.I.center - p.I.center| / p.I.length) ^ 5)⁻¹ ≤
      e05bf (|((κ q : ℤ) : ℝ)|) := by
    intro q hq
    obtain ⟨hqP, hk, -⟩ := hmemF q hq
    rw [e07_center_diff _ _ hk.symm (hgr q hqP).symm, abs_mul, abs_of_pos hL,
      mul_div_cancel_left₀ _ hL.ne']
    simp only [hκ, e05bf]
    push_cast
    set u := |(q.I.index : ℝ) - p.I.index|
    have hu : 0 ≤ u := abs_nonneg _
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ ∑ q ∈ Fl, e05bf (|((κ q : ℤ) : ℝ)|) := Finset.sum_le_sum hpt
    _ = ∑ m ∈ Fl.image κ, e05bf (|(m : ℝ)|) :=
        (Finset.sum_image (f := fun m : ℤ ↦ e05bf (|(m : ℝ)|)) hinj).symm
    _ ≤ 2 * e05bSm := e05_int_sum _

lemma k13e07_diag (A σ c : ℝ) (a : Fin 3) (P T : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (h : ℝ → ℂ) (hfam : GenPacketFamily A σ c a P φ) (hT : T ⊆ P) :
    ∑ p ∈ T, ∑ q ∈ T, (if q.I.k = p.I.k then
      ‖coeff h (φ p)‖ * ‖coeff h (φ q)‖ * ‖coeff (φ p) (φ q)‖ else 0) ≤
      A ^ 2 * e03K * (2 * e05bSm) * ∑ p ∈ T, ‖coeff h (φ p)‖ ^ 2 := by
  have hU : GenUniverse σ c a P := hfam.1
  set K1 := A ^ 2 * e03K with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (sq_nonneg _) e07_K_nonneg
  set L := 2 * e05bSm with hL
  set cf : Tile → ℝ := fun p ↦ ‖coeff h (φ p)‖ with hcf
  set cond : Tile → Tile → Prop := fun p q ↦ q.I.k = p.I.k ∧ q.omega = p.omega with hcond
  set W : Tile → Tile → ℝ := fun p q ↦ ((1 + |q.I.center - p.I.center| / p.I.length) ^ 5)⁻¹ with hW
  set H : Tile → Tile → ℝ := fun p q ↦ if cond p q then cf p ^ 2 / 2 * (K1 * W p q) else 0 with hH
  have hW0 : ∀ p q, 0 ≤ W p q := fun p q ↦ by
    simp only [hW]; have := pow2_pos p.I.k
    have : 0 ≤ |q.I.center - p.I.center| / p.I.length := by unfold Cell.length; positivity
    positivity
  have hH0 : ∀ p q, 0 ≤ H p q := fun p q ↦ by
    simp only [hH]; split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg hK10 (hW0 _ _))
    · exact le_rfl
  have hpt : ∀ p ∈ T, ∀ q ∈ T, (if q.I.k = p.I.k then
      cf p * cf q * ‖coeff (φ p) (φ q)‖ else 0) ≤ H p q + H q p := by
    intro p hp q hq
    split_ifs with hk
    · by_cases hω : q.omega = p.omega
      · have hc1 : cond p q := ⟨hk, hω⟩
        have hc2 : cond q p := ⟨hk.symm, hω.symm⟩
        have hside : p.I.length = q.I.length := by simp only [Cell.length, hk]
        have hG := k13e07_corrP A σ c a P φ hfam p q (hT hp) (hT hq) hside.le
        have hsq : Real.sqrt p.I.length / Real.sqrt q.I.length = 1 := by
          rw [hside, div_self (Real.sqrt_pos.mpr (show (0:ℝ) < q.I.length from pow2_pos _)).ne']
        rw [hsq, mul_one] at hG
        have hG1 : ‖coeff (φ p) (φ q)‖ ≤ K1 * W p q := by
          simp only [hW]; rw [abs_sub_comm, hside]; exact hG
        have hG2 : ‖coeff (φ p) (φ q)‖ ≤ K1 * W q p := hG
        simp only [hH, hc1, hc2, ite_true]
        have h0 : 0 ≤ ‖coeff (φ p) (φ q)‖ := norm_nonneg _
        have hcp : 0 ≤ cf p := norm_nonneg _
        have hcq : 0 ≤ cf q := norm_nonneg _
        have hamgm : cf p * cf q ≤ cf p ^ 2 / 2 + cf q ^ 2 / 2 := by
          nlinarith [sq_nonneg (cf p - cf q)]
        calc cf p * cf q * ‖coeff (φ p) (φ q)‖
            ≤ (cf p ^ 2 / 2 + cf q ^ 2 / 2) * ‖coeff (φ p) (φ q)‖ :=
              mul_le_mul_of_nonneg_right hamgm h0
          _ = cf p ^ 2 / 2 * ‖coeff (φ p) (φ q)‖ + cf q ^ 2 / 2 * ‖coeff (φ p) (φ q)‖ := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hG1 (by positivity))
              (mul_le_mul_of_nonneg_left hG2 (by positivity))
      · have hd : Disjoint (p.lowerS σ c) (q.lowerS σ c) := by
          rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
          intro hne
          exact hω (k13e07_same_scale_lower σ c a P hU p q (hT hp) (hT hq) hk.symm hne).symm
        rw [k13e07_orthP A σ c a P φ hfam p q (hT hp) (hT hq) hd, norm_zero, mul_zero]
        exact add_nonneg (hH0 _ _) (hH0 _ _)
    · exact add_nonneg (hH0 _ _) (hH0 _ _)
  have hrow : ∀ p ∈ T, ∑ q ∈ T, H p q ≤ cf p ^ 2 / 2 * (K1 * L) := by
    intro p hp
    have e : ∑ q ∈ T, H p q = cf p ^ 2 / 2 * K1 * ∑ q ∈ T.filter (cond p), W p q := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [hH]; split_ifs <;> ring
    rw [e]
    have hlat := k13e07_lattice σ c a P T hU hT p (hT hp)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlat hK10) (by positivity)
  calc _ ≤ ∑ p ∈ T, ∑ q ∈ T, (H p q + H q p) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpt p hp q hq
    _ = ∑ p ∈ T, ∑ q ∈ T, H p q + ∑ p ∈ T, ∑ q ∈ T, H q p := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_add_distrib
    _ = ∑ p ∈ T, ∑ q ∈ T, H p q + ∑ p ∈ T, ∑ q ∈ T, H p q := by
        rw [Finset.sum_comm (f := fun p q ↦ H q p)]
    _ ≤ ∑ p ∈ T, cf p ^ 2 / 2 * (K1 * L) + ∑ p ∈ T, cf p ^ 2 / 2 * (K1 * L) :=
        add_le_add (Finset.sum_le_sum hrow) (Finset.sum_le_sum hrow)
    _ = K1 * L * ∑ p ∈ T, cf p ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring

lemma k13e07_small_disj (A σ c : ℝ) (a : Fin 3) (F : e07Forest) (φ : Tile → SchwartzMap ℝ ℂ)
    (hfam : GenPacketFamily A σ c a F.members φ)
    (htree : ∀ i, IsTree (F.tiles i) (F.top i)) (hSD : k13e07_Strong F σ c)
    (p₂ : Tile) (hp₂ : p₂ ∈ F.members) :
    Set.Pairwise ((F.twoMembers.filter (fun p₁ ↦ p₁.I.k < p₂.I.k ∧
      (p₁.lowerS σ c ∩ p₂.lowerS σ c).Nonempty) : Set Tile))
      (Function.onFun Disjoint (fun p : Tile ↦ p.I.set)) := by
  have hU : GenUniverse σ c a F.members := hfam.1
  intro q hq q' hq' hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
  obtain ⟨hT1, hk1, hm1⟩ := hq
  obtain ⟨hT1', hk1', hm1'⟩ := hq'
  obtain ⟨i1, hi1⟩ := (e07_mem_two F q).mp hT1
  obtain ⟨i1', hi1'⟩ := (e07_mem_two F q').mp hT1'
  have hP1 := e07_two_sub F i1 hi1
  have hP1' := e07_two_sub F i1' hi1'
  have s1 := k13e07_lower_sub σ c a _ hU q p₂ hP1 hp₂ hk1.le hm1
  have s1' := k13e07_lower_sub σ c a _ hU q' p₂ hP1' hp₂ hk1'.le hm1'
  obtain ⟨η, -, hη⟩ := hm1
  have hcommon : (q.lowerS σ c ∩ q'.lowerS σ c).Nonempty := ⟨η, s1 hη, s1' hη⟩
  simp only [Function.onFun]
  rcases lt_trichotomy q.I.k q'.I.k with hlt | heq | hgt
  · have hsd := (hSD i1 i1' q q' hi1 hi1' hlt hcommon).2
    have hsub := (htree i1' q' (Finset.mem_filter.mp hi1').1).1
    exact hsd.mono_right hsub
  · have hω := k13e07_same_scale_lower σ c a _ hU q q' hP1 hP1' heq hcommon
    obtain ⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩ := hU
    apply e07_cell_disj _ _ heq ((hrs q hP1).1.trans (hrs q' hP1').1.symm)
    intro hI
    exact hne (k13e07_inj σ c a _ hfam.1 q q' hP1 hP1' hI hω)
  · have hcommon' : (q'.lowerS σ c ∩ q.lowerS σ c).Nonempty := by
      rw [Set.inter_comm]; exact hcommon
    have hsd := (hSD i1' i1 q' q hi1' hi1 hgt hcommon').2
    have hsub := (htree i1 q (Finset.mem_filter.mp hi1).1).1
    exact (hsd.mono_right hsub).symm

lemma k13e07_off (A σ c eps : ℝ) (a : Fin 3) (F : e07Forest) (φ : Tile → SchwartzMap ℝ ℂ)
    (h : ℝ → ℂ) (hfam : GenPacketFamily A σ c a F.members φ) (heps : 0 < eps)
    (htree : ∀ i, IsTree (F.tiles i) (F.top i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (F.tiles i) (F.tiles j)) (hSD : k13e07_Strong F σ c)
    (hsmall : ∀ p ∈ F.twoMembers, ‖coeff h (φ p)‖ ≤ eps * Real.sqrt p.I.length) :
    ∑ p ∈ F.twoMembers, ∑ q ∈ F.twoMembers, (if p.I.k < q.I.k then
      ‖coeff h (φ p)‖ * ‖coeff h (φ q)‖ * ‖coeff (φ p) (φ q)‖ else 0) ≤
      eps ^ 2 * (A ^ 2 * e03K) * (32 * e03K * (12 * e05bSm)) * F.cost := by
  have hU : GenUniverse σ c a F.members := hfam.1
  set T := F.twoMembers with hT
  set K1 := A ^ 2 * e03K with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (sq_nonneg _) e07_K_nonneg
  have hTm : ∀ p ∈ T, p ∈ F.members := by
    intro p hp
    obtain ⟨j, hj⟩ := (e07_mem_two F p).mp hp
    exact e07_two_sub F j hj
  set two : Fin F.n → Finset Tile := fun j ↦ e07two (F.tiles j) (F.top j) with htwo
  set X : Tile → ℝ := fun q ↦ ∑ p ∈ T, (if p.I.k < q.I.k then
      ‖coeff h (φ p)‖ * ‖coeff h (φ q)‖ * ‖coeff (φ p) (φ q)‖ else 0) with hX
  rw [Finset.sum_comm]
  change ∑ q ∈ T, X q ≤ _
  have hpd : ((Finset.univ : Finset (Fin F.n)) : Set (Fin F.n)).PairwiseDisjoint two := by
    intro i _ j _ hij
    exact (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hTeq : T = Finset.univ.biUnion two := rfl
  rw [hTeq, Finset.sum_biUnion hpd]
  obtain ⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩ := hU
  have hX2 : ∀ j, ∀ q ∈ two j, X q ≤ eps ^ 2 * K1 * (32 * e03K * q.I.length *
      e05bf (e07m (F.top j).I q.I / q.I.length)) := by
    intro j q hq
    have hqT : q ∈ T := (e07_mem_two F q).mpr ⟨j, hq⟩
    have hqP := hTm q hqT
    have hqsub : q.I.set ⊆ (F.top j).I.set := (htree j q (Finset.mem_filter.mp hq).1).1
    set s2 := q.I.length with hs2
    have hs2p : 0 < s2 := pow2_pos _
    set t := T.filter (fun p ↦ p.I.k < q.I.k ∧ (p.lowerS σ c ∩ q.lowerS σ c).Nonempty) with ht
    have step1 : X q ≤ ∑ p ∈ t, eps ^ 2 * K1 * (p.I.length *
        ((1 + |p.I.center - q.I.center| / s2) ^ 5)⁻¹) := by
      rw [ht, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p hp
      have hpP := hTm p hp
      split_ifs with h1 h2 h2
      · have hc1 := hsmall p hp
        have hc2 := hsmall q hqT
        have hside := e07_len_le p q h1.le
        have hG := k13e07_corrP A σ c a _ φ hfam p q hpP hqP hside
        set W := ((1 + |p.I.center - q.I.center| / s2) ^ 5)⁻¹ with hW
        have hW0 : 0 ≤ W := by
          have : 0 ≤ |p.I.center - q.I.center| / s2 := by positivity
          positivity
        have hs1p : 0 < p.I.length := pow2_pos _
        have hsq1 : 0 < Real.sqrt p.I.length := Real.sqrt_pos.mpr hs1p
        have hsq2 : 0 < Real.sqrt s2 := Real.sqrt_pos.mpr hs2p
        calc ‖coeff h (φ p)‖ * ‖coeff h (φ q)‖ * ‖coeff (φ p) (φ q)‖
            ≤ (eps * Real.sqrt p.I.length) * (eps * Real.sqrt s2) *
                (K1 * (Real.sqrt p.I.length / Real.sqrt s2) * W) := by
              apply mul_le_mul (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)) hG
                (norm_nonneg _) (by positivity)
          _ = eps ^ 2 * K1 * ((Real.sqrt p.I.length * Real.sqrt p.I.length) * W) := by
              field_simp
          _ = eps ^ 2 * K1 * (p.I.length * W) := by rw [Real.mul_self_sqrt hs1p.le]
      · have hd : Disjoint (p.lowerS σ c) (q.lowerS σ c) := by
          rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
          intro hne; exact h2 ⟨h1, hne⟩
        rw [k13e07_orthP A σ c a _ φ hfam p q hpP hqP hd, norm_zero, mul_zero]
      · exfalso; exact h1 h2.1
      · exact le_rfl
    have hm0 : 0 ≤ e07m (F.top j).I q.I := e07m_nonneg _ _ hqsub
    have hout := e07_outside_sum t Tile.I (F.top j).I q.I.center s2
      (e07m (F.top j).I q.I) hs2p hm0
      (fun y hy ↦ e07_gap_dist _ _ hqsub y hy)
      (k13e07_small_disj A σ c a F φ hfam htree hSD q hqP)
      (by
        intro p hp
        rw [ht, Finset.mem_filter] at hp
        obtain ⟨i1, hi1⟩ := (e07_mem_two F p).mp hp.1
        exact (hSD i1 j p q hi1 hq hp.2.1 hp.2.2).2)
      (by
        intro p hp
        rw [ht, Finset.mem_filter] at hp
        exact e07_len_le p q hp.2.1.le)
    calc X q ≤ _ := step1
      _ = eps ^ 2 * K1 * ∑ p ∈ t, p.I.length *
          ((1 + |p.I.center - q.I.center| / s2) ^ 5)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ eps ^ 2 * K1 * (32 * e03K * s2 * e05bf (e07m (F.top j).I q.I / s2)) :=
          mul_le_mul_of_nonneg_left hout (by positivity)
  have hj : ∀ j, ∑ q ∈ two j, X q ≤
      eps ^ 2 * K1 * (32 * e03K * (12 * e05bSm)) * (F.top j).I.length := by
    intro j
    have hb := e07_boundary (two j) (F.top j).I r
      (by
        intro p hp
        have hpP := e07_two_sub F j hp
        exact ⟨(hrs p hpP).1, (htree j p (Finset.mem_filter.mp hp).1).1⟩)
      (fun J ↦ k13e07_mult σ c a F.members (two j) hfam.1 (e07_two_sub F j) (F.top j).freq
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) J)
    calc ∑ q ∈ two j, X q ≤ ∑ q ∈ two j, eps ^ 2 * K1 * (32 * e03K * q.I.length *
          e05bf (e07m (F.top j).I q.I / q.I.length)) := Finset.sum_le_sum (hX2 j)
      _ = eps ^ 2 * K1 * (32 * e03K) * ∑ q ∈ two j, q.I.length *
          e05bf (e07m (F.top j).I q.I / q.I.length) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
      _ ≤ eps ^ 2 * K1 * (32 * e03K) * (12 * e05bSm * (F.top j).I.length) :=
          mul_le_mul_of_nonneg_left hb (by have := e07_K_nonneg; positivity)
      _ = _ := by ring
  calc ∑ j, ∑ q ∈ two j, X q ≤ ∑ j, eps ^ 2 * K1 * (32 * e03K * (12 * e05bSm)) *
        (F.top j).I.length := Finset.sum_le_sum fun j _ ↦ hj j
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- One-dimensional analogue of `k13e05_bessel`. -/
lemma k13e07_bessel (A σ c : ℝ) (a : Fin 3) : ∃ C > 0,
    ∀ (F : e07Forest) (φ : Tile → SchwartzMap ℝ ℂ) (h : ℝ → ℂ) (eps : ℝ),
    GenPacketFamily A σ c a F.members φ → MemLp h 2 volume → 0 < eps →
    (∀ i, IsTree (F.tiles i) (F.top i)) →
    (∀ i j, i ≠ j → Disjoint (F.tiles i) (F.tiles j)) → k13e07_Strong F σ c →
    (∀ p ∈ F.twoMembers, ‖coeff h (φ p)‖ ≤ eps * Real.sqrt p.I.length) →
    eps ^ 2 / 4 * F.cost ≤ (∑ p ∈ F.twoMembers, ‖coeff h (φ p)‖ ^ 2) →
    (∑ p ∈ F.twoMembers, ‖coeff h (φ p)‖ ^ 2) ≤ C * l2Sq h ∧
      F.cost ≤ C * eps ^ (-2:ℤ) * l2Sq h := by
  set K1 := A ^ 2 * e03K with hK1
  set L := 2 * e05bSm with hL
  set B := 32 * e03K * (12 * e05bSm) with hB
  set M := K1 * L + 8 * (K1 * B) with hM
  have hK10 : 0 ≤ K1 := mul_nonneg (sq_nonneg _) e07_K_nonneg
  have hB0 : 0 ≤ B := by have := e07_K_nonneg; have := e05bSm_nonneg; positivity
  have hM0 : 0 ≤ M := by have := e05bSm_nonneg; positivity
  refine ⟨4 * M + 1, by positivity, ?_⟩
  intro F φ h eps hfam hh heps htree hdisj hSD hsmall hlarge
  set T := F.twoMembers with hT
  set A0 := ∑ p ∈ T, ‖coeff h (φ p)‖ ^ 2 with hA0
  have hA00 : 0 ≤ A0 := Finset.sum_nonneg fun p _ ↦ by positivity
  have hTm : T ⊆ F.members := by
    intro p hp
    obtain ⟨j, hj⟩ := (e07_mem_two F p).mp hp
    exact e07_two_sub F j hj
  set t : Tile → Tile → ℝ := fun p q ↦
    ‖coeff h (φ p)‖ * ‖coeff h (φ q)‖ * ‖coeff (φ p) (φ q)‖ with ht
  set S := ∑ p ∈ T, ∑ q ∈ T, t p q with hS
  set Seq := ∑ p ∈ T, ∑ q ∈ T, (if q.I.k = p.I.k then t p q else 0)
  set Slt := ∑ p ∈ T, ∑ q ∈ T, (if p.I.k < q.I.k then t p q else 0)
  set Sgt := ∑ p ∈ T, ∑ q ∈ T, (if q.I.k < p.I.k then t p q else 0)
  have hsplit : S = Seq + Slt + Sgt := by
    rw [hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases lt_trichotomy p.I.k q.I.k with hpq | hpq | hpq
    · rw [ite_eq_right (by omega), ite_eq_left hpq, ite_eq_right (by omega)]; ring
    · rw [ite_eq_left hpq.symm, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hpq]; ring
  have hsym : Sgt = Slt := by
    simp only [Sgt, Slt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs
    · simp only [ht]; rw [e07_coeff_symm (φ q) (φ p)]; ring
    · rfl
  have hdiag : Seq ≤ K1 * L * A0 := k13e07_diag A σ c a F.members T φ h hfam hTm
  have hoff : Slt ≤ eps ^ 2 * K1 * B * F.cost :=
    k13e07_off A σ c eps a F φ h hfam heps htree hdisj hSD hsmall
  have hcost : eps ^ 2 * F.cost ≤ 4 * A0 := by linarith
  have hSM : S ≤ M * A0 := by
    rw [hsplit, hsym]
    have h2 : K1 * B * (eps ^ 2 * F.cost) ≤ K1 * B * (4 * A0) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hK10 hB0)
    rw [hM]
    nlinarith
  have hcs := e07_cs T φ h hh
  have hgl := e07_l2Sq_nonneg h
  have hA0M : A0 ≤ M * l2Sq h := by
    rcases hA00.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : A0 * A0 ≤ (M * l2Sq h) * A0 := by
        have h1 : A0 ^ 2 ≤ l2Sq h * S := hcs
        have h2 : l2Sq h * S ≤ l2Sq h * (M * A0) := mul_le_mul_of_nonneg_left hSM hgl
        nlinarith
      exact le_of_mul_le_mul_right this h0
  constructor
  · calc A0 ≤ M * l2Sq h := hA0M
      _ ≤ (4 * M + 1) * l2Sq h := mul_le_mul_of_nonneg_right (by linarith) hgl
  · have he2 : eps ^ (-2:ℤ) = (eps ^ 2)⁻¹ := by
      rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [he2]
    have hep : 0 < eps ^ 2 := by positivity
    have : F.cost ≤ 4 * M * l2Sq h / eps ^ 2 := by
      rw [le_div_iff₀ hep]; nlinarith
    calc F.cost ≤ 4 * M * l2Sq h / eps ^ 2 := this
      _ ≤ (4 * M + 1) * (eps ^ 2)⁻¹ * l2Sq h := by
        rw [div_eq_mul_inv]
        have : 0 ≤ (eps ^ 2)⁻¹ * l2Sq h := by positivity
        nlinarith

def k13e07_gpick (σ : ℝ) (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile) :
    Top :=
  if h : (e07gelig w thr Cand S).Nonempty then
    Classical.choose (Finset.exists_min_image _ (fun t : Top ↦ σ * t.freq) h)
  else e07gdefault

def k13e07_gst (σ : ℝ) (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile) :
    ℕ → Finset Tile
  | 0 => S
  | i + 1 =>
    if (e07gelig w thr Cand (k13e07_gst σ w thr Cand S i)).Nonempty then
      k13e07_gst σ w thr Cand S i \ e07gtree (k13e07_gst σ w thr Cand S i) (k13e07_gpick σ w thr Cand (k13e07_gst σ w thr Cand S i))
    else k13e07_gst σ w thr Cand S i

section greedy
variable (σ : ℝ) (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile)

lemma k13e07_gpick_spec (h : (e07gelig w thr Cand S).Nonempty) :
    k13e07_gpick σ w thr Cand S ∈ e07gelig w thr Cand S ∧
      ∀ t ∈ e07gelig w thr Cand S, σ * (k13e07_gpick σ w thr Cand S).freq ≤ σ * t.freq := by
  unfold k13e07_gpick
  rw [dite_eq_left h]
  exact Classical.choose_spec (Finset.exists_min_image _ (fun t : Top ↦ σ * t.freq) h)

lemma k13e07_gst_sub (i : ℕ) : k13e07_gst σ w thr Cand S (i + 1) ⊆ k13e07_gst σ w thr Cand S i := by
  simp only [k13e07_gst]
  split_ifs
  · exact Finset.sdiff_subset
  · exact le_rfl

lemma k13e07_gst_anti {i j : ℕ} (hij : i ≤ j) : k13e07_gst σ w thr Cand S j ⊆ k13e07_gst σ w thr Cand S i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (k13e07_gst_sub σ w thr Cand S j).trans ih

lemma k13e07_gst_subS (i : ℕ) : k13e07_gst σ w thr Cand S i ⊆ S := k13e07_gst_anti σ w thr Cand S (Nat.zero_le i)

lemma k13e07_g_terminates (_hw : ∀ Q, 0 ≤ w Q) (hthr : 0 ≤ thr)
    (h7 : ∀ Q ∈ S, Q.omega.dilate 3 ⊆ Q.coarse.set) :
    ∃ i, ¬ (e07gelig w thr Cand (k13e07_gst σ w thr Cand S i)).Nonempty := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i, (k13e07_gst σ w thr Cand S i).card + i ≤ S.card := by
    intro i
    induction i with
    | zero => simp [k13e07_gst]
    | succ i ih =>
      have hne := hcon i
      have htr := e07gtree_nonempty w thr Cand S hthr h7 _ (k13e07_gst_subS σ w thr Cand S i) _
        (k13e07_gpick_spec σ w thr Cand _ hne).1
      have : (k13e07_gst σ w thr Cand S (i + 1)).card < (k13e07_gst σ w thr Cand S i).card := by
        simp only [k13e07_gst, ite_eq_left hne]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨Q, hQ⟩ := htr
        have hQs : Q ∈ k13e07_gst σ w thr Cand S i := (Finset.mem_filter.mp hQ).1
        rw [← heq] at hQs
        exact (Finset.mem_sdiff.mp hQs).2 hQ
      omega
  have := key (S.card + 1)
  omega

end greedy

def k13e07_gN (σ : ℝ) (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile) : ℕ :=
  if h : ∃ i, ¬ (e07gelig w thr Cand (k13e07_gst σ w thr Cand S i)).Nonempty then Nat.find h else 0

def k13e07_gforest (σ : ℝ) (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile) :
    e07Forest :=
  ⟨k13e07_gN σ w thr Cand S, fun i ↦ k13e07_gpick σ w thr Cand (k13e07_gst σ w thr Cand S i),
    fun i ↦ e07gtree (k13e07_gst σ w thr Cand S i) (k13e07_gpick σ w thr Cand (k13e07_gst σ w thr Cand S i))⟩

section level
variable (σ : ℝ) (w : Tile → ℝ) (thr : ℝ) (Cand : Finset Top) (S : Finset Tile)
variable (hw : ∀ Q, 0 ≤ w Q) (hthr : 0 ≤ thr)
  (h7 : ∀ Q ∈ S, Q.omega.dilate 3 ⊆ Q.coarse.set)
include hw hthr h7

lemma k13e07_gN_lt {i : ℕ} (hi : i < k13e07_gN σ w thr Cand S) :
    (e07gelig w thr Cand (k13e07_gst σ w thr Cand S i)).Nonempty := by
  have hex := k13e07_g_terminates σ w thr Cand S hw hthr h7
  unfold k13e07_gN at hi; rw [dite_eq_left hex] at hi
  have := Nat.find_min hex hi
  push Not at this; exact this

lemma k13e07_gN_spec : ¬ (e07gelig w thr Cand (k13e07_gst σ w thr Cand S (k13e07_gN σ w thr Cand S))).Nonempty := by
  have hex := k13e07_g_terminates σ w thr Cand S hw hthr h7
  unfold k13e07_gN; rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma k13e07_gst_succ {i : ℕ} (hi : i < k13e07_gN σ w thr Cand S) :
    k13e07_gst σ w thr Cand S (i + 1) = k13e07_gst σ w thr Cand S i \
      e07gtree (k13e07_gst σ w thr Cand S i) (k13e07_gpick σ w thr Cand (k13e07_gst σ w thr Cand S i)) := by
  simp only [k13e07_gst, ite_eq_left (k13e07_gN_lt σ w thr Cand S hw hthr h7 hi)]

lemma k13e07_g_mem_st {i : ℕ} (hi : i ≤ k13e07_gN σ w thr Cand S) (Q : Tile) :
    Q ∈ k13e07_gst σ w thr Cand S i ↔ Q ∈ S ∧ ∀ j < i,
      Q ∉ e07gtree (k13e07_gst σ w thr Cand S j) (k13e07_gpick σ w thr Cand (k13e07_gst σ w thr Cand S j)) := by
  induction i with
  | zero => simp [k13e07_gst]
  | succ i ih =>
    have hi' : i < k13e07_gN σ w thr Cand S := by omega
    rw [k13e07_gst_succ σ w thr Cand S hw hthr h7 hi', Finset.mem_sdiff, ih (by omega)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h2 j h
      · subst h; exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j hj ↦ h2 j (by omega)⟩, h2 i (by omega)⟩

omit hw hthr h7 in
lemma k13e07_gforest_tiles_sub (i : Fin (k13e07_gforest σ w thr Cand S).n) :
    (k13e07_gforest σ w thr Cand S).tiles i ⊆ k13e07_gst σ w thr Cand S i := Finset.filter_subset _ _

lemma k13e07_gforest_top_elig (i : Fin (k13e07_gforest σ w thr Cand S).n) :
    (k13e07_gforest σ w thr Cand S).top i ∈ e07gelig w thr Cand (k13e07_gst σ w thr Cand S i) :=
  (k13e07_gpick_spec σ w thr Cand _ (k13e07_gN_lt σ w thr Cand S hw hthr h7 i.isLt)).1

lemma k13e07_gforest_full (hgrid : ∀ t ∈ Cand, ∀ Q ∈ S, Q.I.grid = t.I.grid) :
    k13e07_Full σ S (k13e07_gforest σ w thr Cand S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i Q hQ
    have := k13e07_gforest_top_elig σ w thr Cand S hw hthr h7 i
    exact hgrid _ (Finset.mem_filter.mp this).1 Q hQ
  · intro i j hij
    have hj := k13e07_gforest_top_elig σ w thr Cand S hw hthr h7 j
    have hi := k13e07_gpick_spec σ w thr Cand _ (k13e07_gN_lt σ w thr Cand S hw hthr h7 i.isLt)
    apply hi.2
    simp only [e07gelig, Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, lt_of_lt_of_le hj.2 (e07gen_mono w hw (k13e07_gst_anti σ w thr Cand S hij) _)⟩
  · intro i Q
    have hle : (i : ℕ) ≤ k13e07_gN σ w thr Cand S := i.isLt.le
    show Q ∈ e07gtree _ _ ↔ _
    rw [e07gtree, Finset.mem_filter, k13e07_g_mem_st σ w thr Cand S hw hthr h7 hle]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, fun j hj ↦ h2 j hj, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, fun j hj ↦ h2 ⟨j, by omega⟩ hj⟩, h3, h4⟩

lemma k13e07_gforest_disj (i j : Fin (k13e07_gforest σ w thr Cand S).n) (hij : i ≠ j) :
    Disjoint ((k13e07_gforest σ w thr Cand S).tiles i) ((k13e07_gforest σ w thr Cand S).tiles j) := by
  have key : ∀ a b : Fin (k13e07_gforest σ w thr Cand S).n, a < b →
      Disjoint ((k13e07_gforest σ w thr Cand S).tiles a) ((k13e07_gforest σ w thr Cand S).tiles b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro Q ha hb
    have hb' := k13e07_gforest_tiles_sub σ w thr Cand S b hb
    rw [k13e07_g_mem_st σ w thr Cand S hw hthr h7 b.isLt.le] at hb'
    exact hb'.2 a hab ha
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma k13e07_gforest_members :
    (k13e07_gforest σ w thr Cand S).members = S \ k13e07_gst σ w thr Cand S (k13e07_gN σ w thr Cand S) := by
  ext Q
  simp only [e07Forest.members, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_sdiff, k13e07_g_mem_st σ w thr Cand S hw hthr h7 le_rfl]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨k13e07_gst_subS σ w thr Cand S i (k13e07_gforest_tiles_sub σ w thr Cand S i hi),
      fun h ↦ h.2 i i.isLt hi⟩
  · rintro ⟨h1, h2⟩
    push Not at h2
    obtain ⟨j, hj, hQ⟩ := h2 h1
    exact ⟨⟨j, hj⟩, hQ⟩

omit hw hthr h7 in
lemma k13e07_gforest_tree (i : Fin (k13e07_gforest σ w thr Cand S).n) :
    IsTree ((k13e07_gforest σ w thr Cand S).tiles i) ((k13e07_gforest σ w thr Cand S).top i) := by
  intro Q hQ
  exact (Finset.mem_filter.mp hQ).2

lemma k13e07_gforest_large :
    thr * (k13e07_gforest σ w thr Cand S).cost ≤ ∑ Q ∈ (k13e07_gforest σ w thr Cand S).twoMembers, w Q := by
  set F := k13e07_gforest σ w thr Cand S
  have hpd : ((Finset.univ : Finset (Fin F.n)) : Set (Fin F.n)).PairwiseDisjoint
      (fun i ↦ e07two (F.tiles i) (F.top i)) := by
    intro i _ j _ hij
    exact (k13e07_gforest_disj σ w thr Cand S hw hthr h7 i j hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [e07Forest.twoMembers, Finset.sum_biUnion hpd, e07Forest.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he := k13e07_gforest_top_elig σ w thr Cand S hw hthr h7 i
  simp only [e07gelig, Finset.mem_filter] at he
  refine le_trans he.2.le (le_of_eq ?_)
  unfold e07gen
  congr 1
  ext Q
  simp only [e07two, Finset.mem_filter]
  show _ ↔ Q ∈ e07gtree _ _ ∧ _
  rw [e07gtree, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, h7 Q (k13e07_gst_subS σ w thr Cand S i h1) h3⟩, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3⟩
    exact ⟨h1, h2, h3⟩

end level

lemma k13e07_cand_grid (σ c : ℝ) (a : Fin 3) (P : Finset Tile) (hP : GenUniverse σ c a P) (K : ℤ) :
    ∀ t ∈ e07cand P K, ∀ p ∈ P, p.I.grid = t.I.grid := by
  intro t ht p hp
  unfold e07cand at ht
  obtain ⟨⟨A, l⟩, hx, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_product] at hx
  obtain ⟨⟨p', k⟩, hq, hA⟩ := Finset.mem_image.mp hx.1
  simp only at hA
  subst hA
  obtain ⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩ := hP
  exact (hrs p hp).1.trans (hrs p' (Finset.mem_product.mp hq).1).1.symm

lemma k13e07_k13 (σ c : ℝ) (a : Fin 3) (P : Finset Tile) (hP : GenUniverse σ c a P) (p : Tile) (hp : p ∈ P) :
    13 ≤ p.I.k := (hP.2.2.2.2.1 p hp).1

lemma k13e07_single (σ c : ℝ) (a : Fin 3) (P S : Finset Tile) (hP : GenUniverse σ c a P) (hS : S ⊆ P)
    (w : Tile → ℝ) (hw : ∀ p, 0 ≤ w p) (thr : ℝ) (K : ℤ)
    (hno : ∀ t ∈ e07cand P K, e07gen w S t ≤ thr * t.I.length) (p : Tile) (hp : p ∈ S)
    (hK : p.I.k ≤ K) : w p ≤ thr * p.I.length := by
  have hpP := hS hp
  have ht := e07cand_mem P K p p hpP hpP p.I.k (by linarith [k13e07_k13 σ c a P hP p hpP]) hK
  have h1 := hno _ ht
  refine le_trans ?_ h1
  unfold e07gen
  apply Finset.single_le_sum (f := w) (fun p _ ↦ hw p)
  rw [Finset.mem_filter]
  exact ⟨hp, e07anc_sub p _ le_rfl, e07left_mem p⟩

lemma k13e07_bound (σ c : ℝ) (a : Fin 3) (P S : Finset Tile) (hP : GenUniverse σ c a P) (hS : S ⊆ P)
    (w : Tile → ℝ) (hw : ∀ p, 0 ≤ w p) (thr : ℝ) (hthr : 0 ≤ thr) (K : ℤ)
    (hno : ∀ t ∈ e07cand P K, e07gen w S t ≤ thr * t.I.length)
    (hbig : ∑ p ∈ P, w p ≤ 2 * thr * pow2 K) (J : Cell) (ξ : ℝ) :
    ∑ p ∈ S.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), w p ≤
      2 * thr * J.length := by
  set X := S.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3) with hXdef
  have hXP : X ⊆ P := (Finset.filter_subset _ _).trans hS
  have hJl : J.length = pow2 J.k := rfl
  by_cases hK : K < J.k
  · calc ∑ p ∈ X, w p ≤ ∑ p ∈ P, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg hXP (fun p _ _ ↦ hw p)
      _ ≤ 2 * thr * pow2 K := hbig
      _ ≤ 2 * thr * J.length := by
          rw [hJl]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact e07_pow2_mono hK.le
  push Not at hK
  rcases X.eq_empty_or_nonempty with hX | hX
  · rw [hX, Finset.sum_empty]
    have : 0 ≤ J.length := (pow2_pos _).le
    positivity
  obtain ⟨p0, hp0⟩ := hX
  have hP' : GenUniverse σ c a P := hP
  obtain ⟨-, -, -, -, -, ⟨r, s, hrs⟩, -⟩ := hP
  have hXmem : ∀ p ∈ X, p ∈ S ∧ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3 :=
    fun p hp ↦ Finset.mem_filter.mp hp
  set Lξ := (e07Lefts P).filter (fun l ↦ l ≤ ξ) with hLξ
  have hleft_le : ∀ p ∈ X, e07left p ∈ Lξ := by
    intro p hp
    rw [hLξ, Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (hXP hp), ?_⟩
    have := (hXmem p hp).2.2
    simp only [Cell.dilate, mem_Ico] at this
    simp only [e07left]; linarith [this.1]
  have hLne : Lξ.Nonempty := ⟨_, hleft_le p0 hp0⟩
  set ξ' := Lξ.max' hLne with hξ'
  have hξ'mem : ξ' ∈ Lξ := Finset.max'_mem _ _
  have hξ'le : ξ' ≤ ξ := (Finset.mem_filter.mp hξ'mem).2
  have hξ'in : ∀ p ∈ X, ξ' ∈ p.omega.dilate 3 := by
    intro p hp
    have h1 : e07left p ≤ ξ' := Finset.le_max' _ _ (hleft_le p hp)
    have h2 := (hXmem p hp).2.2
    simp only [Cell.dilate, mem_Ico] at h2 ⊢
    simp only [e07left] at h1
    exact ⟨h1, lt_of_le_of_lt hξ'le h2.2⟩
  obtain ⟨p', hp'P, hp'eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hξ'mem).1
  set anc' : Tile → Cell := fun p ↦ e07anc p J.k with hanc'
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := X) (t := X.image anc') (g := anc')
    (fun p hp ↦ Finset.mem_image_of_mem anc' hp) w).symm
  rw [hfib]
  have hinner : ∀ A ∈ X.image anc', ∑ p ∈ X.filter (fun p ↦ anc' p = A), w p ≤
      thr * J.length := by
    intro A hA
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hA
    have hp1P := hXP hp1
    have hk13 := k13e07_k13 σ c a P hP' p1 hp1P
    have hkJ : p1.I.k ≤ J.k := e07_cell_k_le _ _ (hXmem p1 hp1).2.1
    have ht : (⟨anc' p1, ξ'⟩ : Top) ∈ e07cand P K := by
      rw [← hp'eq]
      exact e07cand_mem P K p1 p' hp1P hp'P J.k (by linarith) hK
    have h1 := hno _ ht
    have hlen : (⟨anc' p1, ξ'⟩ : Top).I.length = J.length := rfl
    rw [hlen] at h1
    refine le_trans ?_ h1
    unfold e07gen
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ hw p)
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpS, hpJ, -⟩ := hXmem p hp.1
    refine ⟨hpS, ?_, hξ'in p hp.1⟩
    show p.I.set ⊆ (anc' p1).set
    rw [← hp.2]
    exact e07anc_sub p J.k (e07_cell_k_le _ _ hpJ)
  have hcard := e07_card2 J X r (fun p hp ↦ ⟨(hXmem p hp).2.1, (hrs p (hXP hp)).1⟩)
  have hJv0 : 0 ≤ thr * J.length := mul_nonneg hthr (pow2_pos _).le
  calc ∑ A ∈ X.image anc', ∑ p ∈ X.filter (fun p ↦ anc' p = A), w p
      ≤ ∑ A ∈ X.image anc', thr * J.length := Finset.sum_le_sum hinner
    _ = (X.image anc').card * (thr * J.length) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (thr * J.length) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hJv0
    _ = 2 * thr * J.length := by ring

def k13e07_lvl (σ : ℝ) (w : Tile → ℝ) (Cand : Finset Top) (J0 : ℤ) (P : Finset Tile) :
    ℕ → Finset Tile
  | 0 => P
  | n + 1 => k13e07_gst σ w (e07thr (J0 - n)) Cand (k13e07_lvl σ w Cand J0 P n)
      (k13e07_gN σ w (e07thr (J0 - n)) Cand (k13e07_lvl σ w Cand J0 P n))

def k13e07_F (σ : ℝ) (w : Tile → ℝ) (Cand : Finset Top) (J0 : ℤ) (P : Finset Tile)
    (n : ℕ) : e07Forest :=
  k13e07_gforest σ w (e07thr (J0 - n)) Cand (k13e07_lvl σ w Cand J0 P n)

section levels
variable (σ : ℝ) (w : Tile → ℝ) (Cand : Finset Top) (J0 : ℤ) (P : Finset Tile)
  (hw : ∀ Q, 0 ≤ w Q) (h7 : ∀ Q ∈ P, Q.omega.dilate 3 ⊆ Q.coarse.set)

lemma k13e07_lvl_sub (n : ℕ) : k13e07_lvl σ w Cand J0 P n ⊆ P := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (k13e07_gst_subS _ _ _ _ _ _).trans ih

include hw h7

omit hw in
lemma k13e07_lvl_h7 (n : ℕ) : ∀ Q ∈ k13e07_lvl σ w Cand J0 P n,
    Q.omega.dilate 3 ⊆ Q.coarse.set :=
  fun Q hQ ↦ h7 Q (k13e07_lvl_sub σ w Cand J0 P n hQ)

lemma k13e07_lvl_succ (n : ℕ) :
    k13e07_lvl σ w Cand J0 P (n + 1) = k13e07_lvl σ w Cand J0 P n \ (k13e07_F σ w Cand J0 P n).members := by
  rw [k13e07_F, k13e07_gforest_members _ _ _ _ _ hw (e07thr_nonneg _) (k13e07_lvl_h7 σ w Cand J0 P h7 n)]
  ext Q
  simp only [Finset.mem_sdiff]
  constructor
  · intro h
    have hsub := k13e07_gst_subS σ w (e07thr (J0 - n)) Cand (k13e07_lvl σ w Cand J0 P n)
      (k13e07_gN σ w (e07thr (J0 - n)) Cand (k13e07_lvl σ w Cand J0 P n))
    exact ⟨hsub h, fun h' ↦ h'.2 h⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨h1, h3⟩

lemma k13e07_F_sub (n : ℕ) : (k13e07_F σ w Cand J0 P n).members ⊆ k13e07_lvl σ w Cand J0 P n := by
  rw [k13e07_F, k13e07_gforest_members _ _ _ _ _ hw (e07thr_nonneg _) (k13e07_lvl_h7 σ w Cand J0 P h7 n)]
  exact Finset.sdiff_subset

lemma k13e07_lvl_noelig (n : ℕ) : ∀ t ∈ Cand,
    e07gen w (k13e07_lvl σ w Cand J0 P (n + 1)) t ≤ e07thr (J0 - n) * t.I.length := by
  intro t ht
  have hs := k13e07_gN_spec σ w (e07thr (J0 - n)) Cand (k13e07_lvl σ w Cand J0 P n) hw (e07thr_nonneg _)
    (k13e07_lvl_h7 σ w Cand J0 P h7 n)
  by_contra hcon
  push Not at hcon
  exact hs ⟨t, Finset.mem_filter.mpr ⟨ht, hcon⟩⟩

lemma k13e07_cover (N : ℕ) (Q : Tile) (hQ : Q ∈ P) (hQN : Q ∉ k13e07_lvl σ w Cand J0 P (N + 1)) :
    ∃ n ≤ N, Q ∈ (k13e07_F σ w Cand J0 P n).members := by
  induction N with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [k13e07_lvl_succ σ w Cand J0 P hw h7 0, Finset.mem_sdiff] at hQN
    push Not at hQN
    exact hQN hQ
  | succ N ih =>
    by_cases h : Q ∈ k13e07_lvl σ w Cand J0 P (N + 1)
    · refine ⟨N + 1, le_rfl, ?_⟩
      rw [k13e07_lvl_succ σ w Cand J0 P hw h7 (N + 1), Finset.mem_sdiff] at hQN
      push Not at hQN
      exact hQN h
    · obtain ⟨n, hn, hm⟩ := ih h
      exact ⟨n, by omega, hm⟩

end levels

lemma k13e07_universe_mono (σ c : ℝ) (a : Fin 3) (P S : Finset Tile) (hU : GenUniverse σ c a P) (hS : S ⊆ P) :
    GenUniverse σ c a S := by
  obtain ⟨h0, h1, h2, h3, h4, ⟨r, s, h5⟩, h6⟩ := hU
  exact ⟨h0, h1, h2, h3, fun p hp ↦ h4 p (hS hp), ⟨r, s, fun p hp ↦ h5 p (hS hp)⟩,
    fun p hp ↦ h6 p (hS hp)⟩

lemma k13e07_family_mono (A σ c : ℝ) (a : Fin 3) (P S : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (h : GenPacketFamily A σ c a P φ) (hS : S ⊆ P) : GenPacketFamily A σ c a S φ :=
  ⟨k13e07_universe_mono σ c a P S h.1 hS, h.2.1, fun p hp ↦ h.2.2 p (hS hp)⟩

lemma k13e07_h3 (σ c : ℝ) (_a : Fin 3) (p : Tile) (hp : ValidTileS σ c p) : p.omega.dilate 3 ⊆ p.coarse.set := by
  refine subset_trans ?_ hp.2.2.2.2.2.1
  intro y hy
  simp only [Cell.dilate, mem_Ico] at hy ⊢
  have := pow2_pos p.omega.k
  simp only [Cell.length] at hy ⊢
  constructor <;> linarith [hy.1, hy.2]

/-- The one-dimensional energy decomposition for generalized classes. -/
theorem k13_e07 : K13_e07 := by
  intro A σ c a
  obtain ⟨C0, hC0, hB⟩ := k13e07_bessel A σ c a
  refine ⟨32 * C0, by positivity, ?_⟩
  intro P φ h e hfam hh he
  have hU := hfam.1
  set w : Tile → ℝ := fun p ↦ ‖coeff h (φ p)‖ ^ 2 with hwdef
  have hw : ∀ p, 0 ≤ w p := fun p ↦ by positivity
  have h7 : ∀ Q ∈ P, Q.omega.dilate 3 ⊆ Q.coarse.set := fun Q hQ ↦
    k13e07_h3 σ c a Q (hU.2.2.2.2.1 Q hQ)
  have hgl : 0 ≤ l2Sq h := integral_nonneg (fun x ↦ by positivity)
  obtain ⟨je, hje1, hje2⟩ : ∃ je : ℤ, pow2 je ≤ e ∧ e < 2 * pow2 je := by
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow he (one_lt_two : (1:ℝ) < 2)
    refine ⟨n, hn1, ?_⟩
    have : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [zpow_add_one₀ two_ne_zero]; ring
    unfold pow2; linarith
  set T0 := ∑ p ∈ P, w p with hT0
  obtain ⟨J0', hJ0'⟩ := e07_J0 T0
  set J0 := max J0' je with hJ0def
  have hJ0 : T0 ≤ e07thr (J0 + 1) := hJ0'.trans (e07thr_mono (by omega))
  have hτ : 0 < e07thr je := by unfold e07thr; have := pow2_pos je; positivity
  obtain ⟨K, hK0, hKk, hKbig⟩ := e07_K P T0 (e07thr je) hτ
  set Cand := e07cand P K with hCand
  set N := (J0 - je).toNat with hN
  have hJN : J0 - (N : ℤ) = je := by omega
  have hgridC := k13e07_cand_grid σ c a P hU K
  have hlvlP : ∀ n, k13e07_lvl σ w Cand J0 P n ⊆ P := k13e07_lvl_sub σ w Cand J0 P
  have hno : ∀ n : ℕ, ∀ t ∈ Cand,
      e07gen w (k13e07_lvl σ w Cand J0 P n) t ≤ e07thr (J0 - n + 1) * t.I.length := by
    intro n t ht
    cases n with
    | zero =>
      have h1 : e07gen w P t ≤ T0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun Q _ _ ↦ hw Q)
      have h2 := e07cand_len P K t ht
      have h3 := e07thr_nonneg (J0 + 1)
      simp only [Nat.cast_zero, sub_zero]
      show e07gen w P t ≤ _
      nlinarith
    | succ m =>
      have := k13e07_lvl_noelig σ w Cand J0 P hw h7 m t ht
      have e : J0 - ((m + 1 : ℕ) : ℤ) + 1 = J0 - m := by push_cast; ring
      rw [e]; exact this
  have hbig : ∀ n : ℕ, n ≤ N + 1 → T0 ≤ 2 * e07thr (J0 - n + 1) * pow2 K := by
    intro n hn
    have : e07thr je ≤ e07thr (J0 - n + 1) := e07thr_mono (by omega)
    have : 0 ≤ pow2 K := (pow2_pos K).le
    nlinarith
  have hE : ∀ n : ℕ, n ≤ N →
      (k13e07_F σ w Cand J0 P n).cost ≤ C0 * (pow2 (J0 - n) / 2) ^ (-2:ℤ) * l2Sq h := by
    intro n hn
    set ℓ := J0 - (n : ℤ) with hℓ
    set S := k13e07_lvl σ w Cand J0 P n with hSdef
    have hS : S ⊆ P := hlvlP n
    have h7S : ∀ Q ∈ S, Q.omega.dilate 3 ⊆ Q.coarse.set := fun Q hQ ↦ h7 Q (hS hQ)
    set F := k13e07_F σ w Cand J0 P n with hF
    have hFdef : F = k13e07_gforest σ w (e07thr ℓ) Cand S := rfl
    have hmem : F.members ⊆ S := k13e07_F_sub σ w Cand J0 P hw h7 n
    have hfamF := k13e07_family_mono A σ c a P F.members φ hfam (hmem.trans hS)
    have hthr := e07thr_nonneg ℓ
    have hfull : k13e07_Full σ S F := by
      rw [hFdef]
      exact k13e07_gforest_full σ w (e07thr ℓ) Cand S hw hthr h7S
        (fun t ht Q hQ ↦ hgridC t ht Q (hS hQ))
    have hSD := k13e07_strong σ c a S F (k13e07_universe_mono σ c a P S hU hS) hfull
    have htree : ∀ i, IsTree (F.tiles i) (F.top i) := by
      rw [hFdef]; exact k13e07_gforest_tree σ w (e07thr ℓ) Cand S
    have hdisj : ∀ i j, i ≠ j → Disjoint (F.tiles i) (F.tiles j) := by
      rw [hFdef]; exact k13e07_gforest_disj σ w (e07thr ℓ) Cand S hw hthr h7S
    set eps := pow2 ℓ / 2 with heps
    have heps0 : 0 < eps := by have := pow2_pos ℓ; positivity
    have hsmall : ∀ p ∈ F.twoMembers, ‖coeff h (φ p)‖ ≤ eps * Real.sqrt p.I.length := by
      intro p hp
      obtain ⟨j, hj⟩ := (e07_mem_two F p).mp hp
      have hpS := hmem (e07_two_sub F j hj)
      have h1 := k13e07_single σ c a P S hU hS w hw (e07thr (ℓ + 1)) K (hno n) p hpS (hKk p (hS hpS))
      rw [e07thr_succ] at h1
      have hv : 0 ≤ p.I.length := (pow2_pos _).le
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
        Real.sq_sqrt hv]
      exact h1
    have hlarge : eps ^ 2 / 4 * F.cost ≤ ∑ p ∈ F.twoMembers, ‖coeff h (φ p)‖ ^ 2 := by
      have := k13e07_gforest_large σ w (e07thr ℓ) Cand S hw hthr h7S
      rw [← hFdef] at this
      have e : eps ^ 2 / 4 = e07thr ℓ := by rw [heps]; unfold e07thr; ring
      rw [e]; exact this
    exact (hB F φ h eps hfamF hh heps0 htree hdisj hSD hsmall hlarge).2
  set tops := (List.range (N + 1)).flatMap (fun n ↦ e07lst (k13e07_F σ w Cand J0 P n)) with htops
  have hmemtops : ∀ n, n ≤ N → ∀ i : Fin (k13e07_F σ w Cand J0 P n).n,
      ((k13e07_F σ w Cand J0 P n).top i, (k13e07_F σ w Cand J0 P n).tiles i) ∈ tops := by
    intro n hn i
    exact List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩⟩
  refine ⟨tops, ⟨?_, fun p hp ↦ (e07_removed_mem p tops).mp hp⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, -, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
    exact k13e07_gforest_tree σ w _ Cand _ i
  · rw [htops, e07_cost_flat]
    simp_rw [e07lst_cost]
    have hterm : ∀ n ∈ Finset.range (N + 1), (k13e07_F σ w Cand J0 P n).cost ≤
        16 * C0 * e ^ (-2:ℤ) * l2Sq h * (1/2) ^ (N - n) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have h1 := hE n (by omega)
      rw [e07_inv_half _ (pow2_pos _)] at h1
      have hidx : J0 - (n : ℤ) = je + ((N - n : ℕ) : ℤ) := by omega
      have h2 := e07_geo e he je hje2 (N - n)
      rw [← hidx] at h2
      have h3 : C0 * (4 * pow2 (J0 - n) ^ (-2:ℤ)) * l2Sq h ≤
          C0 * (4 * (4 * e ^ (-2:ℤ) * (1/2) ^ (N - n))) * l2Sq h := by
        apply mul_le_mul_of_nonneg_right _ hgl
        apply mul_le_mul_of_nonneg_left _ hC0.le
        linarith
      linarith
    have hgs : ∑ n ∈ Finset.range (N + 1), ((1:ℝ)/2) ^ (N - n) ≤ 2 := by
      have := Finset.sum_range_reflect (fun m ↦ ((1:ℝ)/2) ^ m) (N + 1)
      simp only [Nat.add_sub_cancel] at this
      rw [this]; exact sum_geometric_two_le _
    have he2 : 0 ≤ e ^ (-2:ℤ) := by positivity
    calc ∑ n ∈ Finset.range (N + 1), (k13e07_F σ w Cand J0 P n).cost
        ≤ ∑ n ∈ Finset.range (N + 1), 16 * C0 * e ^ (-2:ℤ) * l2Sq h * (1/2) ^ (N - n) :=
          Finset.sum_le_sum hterm
      _ = 16 * C0 * e ^ (-2:ℤ) * l2Sq h * ∑ n ∈ Finset.range (N + 1), ((1:ℝ)/2) ^ (N - n) := by
          rw [Finset.mul_sum]
      _ ≤ 16 * C0 * e ^ (-2:ℤ) * l2Sq h * 2 :=
          mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = 32 * C0 * e ^ (-2:ℤ) * l2Sq h := by ring
  · intro J ξ
    have hsub : P \ removedBy tops ⊆ k13e07_lvl σ w Cand J0 P (N + 1) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      by_contra hn
      obtain ⟨n, hn, hm⟩ := k13e07_cover σ w Cand J0 P hw h7 N p hp.1 hn
      apply hp.2
      rw [e07_removed_mem]
      simp only [e07Forest.members, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
      obtain ⟨i, hi⟩ := hm
      exact ⟨_, hmemtops n hn i, hi⟩
    have hb := k13e07_bound σ c a P (k13e07_lvl σ w Cand J0 P (N + 1)) hU (hlvlP (N + 1)) w hw _
      (e07thr_nonneg _) K (hno (N + 1)) (hbig (N + 1) le_rfl) J ξ
    have hidx : J0 - ((N + 1 : ℕ) : ℤ) + 1 = je := by push_cast; omega
    rw [hidx] at hb
    have hJl : 0 ≤ J.length := (pow2_pos _).le
    have hfin : 2 * e07thr je * J.length ≤ e ^ 2 * J.length := by
      apply mul_le_mul_of_nonneg_right _ hJl
      unfold e07thr
      have := pow2_pos je
      nlinarith
    show ∑ p ∈ _, w p ≤ e ^ 2 * J.length
    calc _ ≤ ∑ p ∈ (k13e07_lvl σ w Cand J0 P (N + 1)).filter
          (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), w p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
            (fun Q _ _ ↦ hw Q)
      _ ≤ _ := hb
      _ ≤ _ := hfin
lemma k13v16_annuli (σ c : ℝ) (hc : 512 ≤ c) (I J : Cell) (hk : I.k < J.k) (f g : ℝ → ℂ)
    (hf : tsupport (fourier1 f) ⊆ reflSupport σ c I.length)
    (hg : tsupport (fourier1 g) ⊆ reflSupport σ c J.length) :
    ∀ ξ, fourier1 f ξ = 0 ∨ fourier1 g ξ = 0 := by
  intro ξ
  have hI : 0 < I.length := pow2_pos _
  have hJ2 : 2 * I.length ≤ J.length := by
    unfold Cell.length pow2
    rw [← zpow_one_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  by_cases hξ : ξ ∈ tsupport (fourier1 f)
  · right
    refine image_eq_zero_of_notMem_tsupport fun hξg => ?_
    have h1 := (hf hξ).1
    have h2 := (hg hξg).2
    have hJ : 0 < J.length := by linarith
    have : (c + 4) / J.length < (c - 4) / I.length := by
      rw [div_lt_div_iff₀ hJ hI]
      nlinarith
    linarith
  · left; exact image_eq_zero_of_notMem_tsupport hξ

def k13v16_Fam (A σ c : ℝ) (g : Fin 3) (S : Finset Cell) (ψ : Cell → SchwartzMap ℝ ℂ) : Prop :=
  ∀ I ∈ S, I.grid = g ∧ Adapted1 A I 0 (ψ I) ∧
    tsupport (fourier1 (ψ I)) ⊆ reflSupport σ c I.length

lemma k13v16_gram (A σ c : ℝ) (hA : 0 < A) (hc : 512 ≤ c) (g : Fin 3) (S : Finset Cell)
    (ψ : Cell → SchwartzMap ℝ ℂ) (hS : k13v16_Fam A σ c g S ψ) (I J : Cell) (hI : I ∈ S) (hJ : J ∈ S) :
    ‖∫ x, ψ I x * conj (ψ J x)‖ ≤ v16_gamma A I J := by
  obtain ⟨-, hIa, hIf⟩ := hS I hI
  obtain ⟨-, hJa, hJf⟩ := hS J hJ
  unfold v16_gamma
  split_ifs with hk
  · have hl : J.length = I.length := by rw [Cell.length, Cell.length, hk]
    have hs : 0 < I.length := pow2_pos _
    have hb := e03_one_dim A I.center J.center I.length I.length hA hs le_rfl (ψ I) (ψ J)
      (fun y => (v16_adapted_bounds hIa y).1) (fun y => by
        have := (v16_adapted_bounds hJa y).1; rwa [hl] at this)
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_mul, Complex.norm_conj]
    refine hb.trans ?_
    have hhalf := v16_half_powers I.length hs
    have hK : 0 ≤ e03K := integral_nonneg fun z ↦ by positivity
    have hp : 1 ≤ 1 + |I.center - J.center| / I.length := by
      have : 0 ≤ |I.center - J.center| / I.length := by positivity
      linarith
    have h38 : (1 + |I.center - J.center| / I.length) ^ (-38:ℤ) ≤
        (1 + |I.center - J.center| / I.length) ^ (-36:ℤ) :=
      zpow_le_zpow_right₀ hp (by norm_num)
    have hX : 0 ≤ (1 + |I.center - J.center| / I.length) ^ (-38:ℤ) := by positivity
    calc A ^ 2 * I.length ^ (-(1/2:ℝ)) * I.length ^ (-(1/2:ℝ)) *
          (1 + |I.center - J.center| / I.length) ^ (-38:ℤ) * (I.length * e03K)
        = A ^ 2 * e03K * (1 + |I.center - J.center| / I.length) ^ (-38:ℤ) *
            ((I.length ^ (-(1/2:ℝ)) * I.length ^ (-(1/2:ℝ))) * I.length) := by ring
      _ = A ^ 2 * e03K * (1 + |I.center - J.center| / I.length) ^ (-38:ℤ) := by
          rw [hhalf, inv_mul_cancel₀ hs.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h38 (by positivity)
  ·
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact (v16_orth (ψ I) (ψ J) (k13v16_annuli σ c hc I J hlt _ _ hIf hJf)).symm ▸ by simp
    · have := v16_orth (ψ I) (ψ J) (fun ξ => (k13v16_annuli σ c hc J I hgt _ _ hJf hIf ξ).symm)
      rw [this]; simp

lemma k13v16_synth (A σ c : ℝ) (hA : 0 < A) (hc : 512 ≤ c) (g : Fin 3) (S : Finset Cell)
    (ψ : Cell → SchwartzMap ℝ ℂ) (hS : k13v16_Fam A σ c g S ψ) (b : Cell → ℂ) :
    ∫ x, ‖∑ I ∈ S, b I * ψ I x‖ ^ 2 ≤
      (A ^ 2 * e03K * ((2 ^ 36 + 1) * e04Sm)) * ∑ I ∈ S, ‖b I‖ ^ 2 := by
  set Cg := A ^ 2 * e03K * ((2 ^ 36 + 1) * e04Sm)
  set F := fun x => ∑ I ∈ S, b I * ψ I x
  have hexp : ∀ x, ((‖F x‖ ^ 2 : ℝ) : ℂ) =
      ∑ I ∈ S, ∑ J ∈ S, (b I * conj (b J)) * (ψ I x * conj (ψ J x)) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul]; ring
  have hcast : ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) =
      ∑ I ∈ S, ∑ J ∈ S, (b I * conj (b J)) * ∫ x, ψ I x * conj (ψ J x) := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _
      (fun J _ => (v16_int_prod (ψ I) (ψ J)).const_mul _))]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finsetSum _ (fun J _ => (v16_int_prod (ψ I) (ψ J)).const_mul _)]
    exact Finset.sum_congr rfl fun J _ => integral_const_mul _ _
  have hgrid : ∀ J ∈ S, J.grid = g := fun J hJ => (hS J hJ).1
  have hγ0 := v16_gamma_nonneg A
  calc ∫ x, ‖F x‖ ^ 2 = ‖((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x => by positivity)]
    _ ≤ ∑ I ∈ S, ∑ J ∈ S, ‖b I‖ * ‖b J‖ * v16_gamma A I J := by
        rw [hcast]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J hJ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (k13v16_gram A σ c hA hc g S ψ hS I J hI hJ) (by positivity)
    _ ≤ ∑ I ∈ S, ∑ J ∈ S, ((‖b I‖ ^ 2 + ‖b J‖ ^ 2) / 2) * v16_gamma A I J := by
        refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hγ0 I J)
        nlinarith [sq_nonneg (‖b I‖ - ‖b J‖)]
    _ = ∑ I ∈ S, ‖b I‖ ^ 2 * ∑ J ∈ S, v16_gamma A I J := by
        have hsplit : ∑ I ∈ S, ∑ J ∈ S, ((‖b I‖ ^ 2 + ‖b J‖ ^ 2) / 2) * v16_gamma A I J =
            (1/2) * (∑ I ∈ S, ∑ J ∈ S, ‖b I‖ ^ 2 * v16_gamma A I J) +
            (1/2) * (∑ I ∈ S, ∑ J ∈ S, ‖b J‖ ^ 2 * v16_gamma A I J) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun J _ => ?_
          ring
        have hswap : ∑ I ∈ S, ∑ J ∈ S, ‖b J‖ ^ 2 * v16_gamma A I J =
            ∑ I ∈ S, ∑ J ∈ S, ‖b I‖ ^ 2 * v16_gamma A I J := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          rw [v16_gamma_symm]
        have hm : ∑ I ∈ S, ∑ J ∈ S, ‖b I‖ ^ 2 * v16_gamma A I J =
            ∑ I ∈ S, ‖b I‖ ^ 2 * ∑ J ∈ S, v16_gamma A I J :=
          Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
        rw [hsplit, hswap, hm]; ring
    _ ≤ ∑ I ∈ S, ‖b I‖ ^ 2 * Cg :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
          (v16_gamma_row A g S hgrid I) (by positivity)
    _ = Cg * ∑ I ∈ S, ‖b I‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

lemma k13v16_bessel1 (A σ c : ℝ) (hA : 0 < A) (hc : 512 ≤ c) (g : Fin 3) (S : Finset Cell)
    (ψ : Cell → SchwartzMap ℝ ℂ) (hS : k13v16_Fam A σ c g S ψ) (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    ∑ I ∈ S, ‖∫ x, f x * conj (ψ I x)‖ ^ 2 ≤
      (A ^ 2 * e03K * ((2 ^ 36 + 1) * e04Sm)) * ∫ x, ‖f x‖ ^ 2 := by
  set Cg := A ^ 2 * e03K * ((2 ^ 36 + 1) * e04Sm)
  have hK : 0 ≤ e03K := integral_nonneg fun z ↦ by positivity
  have hCg : 0 ≤ Cg := by have := e04Sm_nonneg; positivity
  set b := fun I => ∫ x, f x * conj (ψ I x)
  set F := fun x => ∑ I ∈ S, b I * ψ I x
  have hconj : ∀ I, MemLp (fun x => conj (ψ I x)) 2 volume := fun I =>
    ((ψ I).memLp 2).of_le (f := fun x => conj (ψ I x)) (Complex.continuous_conj.comp (ψ I).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => le_of_eq (Complex.norm_conj _))
  have hintf : ∀ I, Integrable (fun x => f x * conj (ψ I x)) := fun I =>
    hf.integrable_mul (hconj I)
  set Ssum := ∑ I ∈ S, ‖b I‖ ^ 2
  have hkey : ((Ssum : ℝ) : ℂ) = ∫ x, f x * conj (F x) := by
    have e : ∀ x, f x * conj (F x) = ∑ I ∈ S, conj (b I) * (f x * conj (ψ I x)) := by
      intro x
      simp only [F, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ (fun I _ => (hintf I).const_mul _)]
    simp_rw [integral_const_mul]
    simp only [Ssum]
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_comm, Complex.mul_conj']
  have hS0 : 0 ≤ Ssum := Finset.sum_nonneg fun I _ => by positivity
  have hFL2 : MemLp F 2 volume := memLp_finsetSum S (fun I _ => ((ψ I).memLp 2).const_mul (b I))
  have hsyn := k13v16_synth A σ c hA hc g S ψ hS b
  set Nf := ∫ x, ‖f x‖ ^ 2
  set NF := ∫ x, ‖F x‖ ^ 2
  have hCS : ∫ x, ‖f x‖ * ‖F x‖ ≤ √Nf * √NF := by
    have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun x => norm_nonneg (f x))
      (Eventually.of_forall fun x => norm_nonneg (F x))
      (by rw [ENNReal.ofReal_ofNat]; exact hf.norm)
      (by rw [ENNReal.ofReal_ofNat]; exact hFL2.norm)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at this
    convert this using 2
  have h1 : Ssum ≤ √Nf * √NF := by
    calc Ssum = ‖((Ssum : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
      _ = ‖∫ x, f x * conj (F x)‖ := by rw [hkey]
      _ ≤ ∫ x, ‖f x * conj (F x)‖ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ * ‖F x‖ := by simp_rw [norm_mul, Complex.norm_conj]
      _ ≤ _ := hCS
  have hNf : 0 ≤ Nf := integral_nonneg fun x => by positivity
  have hNF : NF ≤ Cg * Ssum := hsyn
  have h2 : Ssum ^ 2 ≤ Nf * (Cg * Ssum) := by
    have := pow_le_pow_left₀ hS0 h1 2
    rw [mul_pow, Real.sq_sqrt hNf, Real.sq_sqrt (integral_nonneg fun x => by positivity)] at this
    exact this.trans (mul_le_mul_of_nonneg_left hNF hNf)
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]; positivity
  · have : Ssum * Ssum ≤ (Cg * Nf) * Ssum := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-! ### 2D Bessel, uniform in the horizontal kernel -/

lemma k13v16_bessel2 (A σ c M : ℝ) (hA : 0 < A) (hc : 512 ≤ c) (hM : 0 < M) :
    ∃ B > 0, ∀ (Φ : SchwartzMap ℝ ℂ), (∀ u, ‖Φ u‖ ≤ M * (1 + |u|) ^ (-36:ℤ)) →
      ∀ (P : Finset (Cube 2)) (E : Cube 2 → Set Plane) (φ : Cell → SchwartzMap ℝ ℂ),
      OneGrid P → (∀ Q ∈ P, E Q ⊆ Q.set) →
      (∀ Q ∈ P, Adapted1 A (Q.axis 1) 0 (φ (Q.axis 1)) ∧
        tsupport (fourier1 (φ (Q.axis 1))) ⊆ reflSupport σ c Q.side) →
      KernelBessel (packetKernel2 P E Φ φ) B := by
  have hK : 0 ≤ e03K := integral_nonneg fun z ↦ by positivity
  have hS4 : 0 < e04Sm := by norm_num [e04Sm]
  set L : ℝ := (2 ^ 36 + 1) * e04Sm with hL_def
  set Cg : ℝ := A ^ 2 * e03K * L with hCg_def
  set D : ℝ := M * 2 ^ 36 with hD_def
  have hL0 : 0 ≤ L := by positivity
  have hCg0 : 0 ≤ Cg := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D ^ 2 * e03K * L * (Cg + 1) + 1, by positivity, ?_⟩
  intro Φ hΦ P E φ hP hE hφ v hv
  obtain ⟨r, hr⟩ := hP
  set w : ℝ × ℝ → ℂ := fun p => v (v16b_e p) with hw
  have hwm : AEStronglyMeasurable w :=
    hv.aestronglyMeasurable.comp_measurePreserving v16b_e_mp
  set a : Cell → ℝ → ℂ := fun I t => ∫ s, w (t, s) * conj (φ I s) with ha
  have ham : ∀ I, AEStronglyMeasurable (a I) := fun I =>
    AEStronglyMeasurable.integral_prod_right' (μ := volume) (ν := volume)
      (f := fun p : ℝ × ℝ => w p * conj (φ I p.2))
      (hwm.mul ((Complex.continuous_conj.comp ((φ I).continuous.comp continuous_snd)).aestronglyMeasurable))
  set ω : Cube 2 → ℝ → ℝ := fun Q t => (1 + |t - (Q.axis 0).center| / Q.side) ^ (-36:ℤ) with hω
  have hωm : ∀ Q, Measurable (ω Q) := fun Q => by
    simp only [ω, v16b_zpow36]
    fun_prop
  set Y : Cube 2 → ℝ≥0∞ := fun Q => ∫⁻ t, ENNReal.ofReal (ω Q t) * ‖a (Q.axis 1) t‖ₑ ^ 2 with hY
  set J : Cube 2 → ℝ≥0∞ := fun Q => ∫⁻ t, ENNReal.ofReal (ω Q t) * ‖a (Q.axis 1) t‖ₑ with hJ
  -- (i) the coefficient is controlled by the weighted line integral
  have hcoef : ∀ Q ∈ P, (packetKernel2 P E Φ φ).coefficient Q v ≤
      ENNReal.ofReal (D * (Q.side ^ (-(1/2:ℝ)) * Q.side⁻¹)) * J Q := by
    intro Q hQ
    refine iSup₂_le fun z hz => ?_
    have hzQ : z ∈ Q.set := hE Q hQ hz
    have hh : 0 < Q.side := pow2_pos _
    have hzc : |z 0 - (Q.axis 0).center| ≤ Q.side / 2 := by
      have h0 := hzQ 0
      simp only [Cell.set, mem_Ico] at h0
      have hl : (Q.axis 0).length = Q.side := rfl
      rw [hl] at h0
      rw [abs_le]; simp only [Cell.center]; rw [hl]; constructor <;> linarith [h0.1, h0.2]
    rw [ofReal_norm]
    refine (v16b_fubini (fun t => ((Q.side^(-(1/2:ℝ)):ℝ):ℂ) * dilation Q.side Φ (z 0 - t))
      (φ (Q.axis 1)) v).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ le_rfl
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := v16b_kernel_pt M Q.side (z 0) (Q.axis 0).center Φ hM hΦ hh hzc t
    refine this.trans (le_of_eq ?_)
    simp only [ω, D]
  -- (ii) weighted Cauchy–Schwarz
  have hJ2 : ∀ Q ∈ P, J Q ^ 2 ≤ ENNReal.ofReal (Q.side * e03K) * Y Q := fun Q hQ =>
    (v16b_cs (ω Q) (hωm Q) (a (Q.axis 1)) (ham _)).trans
      (mul_le_mul' (v16b_weight_int _ _ (pow2_pos _)) le_rfl)
  -- (iii) summing over cubes, Bessel on lines, Tonelli
  have hFam : k13v16_Fam A σ c (r 1) (P.image (fun Q => Q.axis 1)) φ := by
    intro I hI
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨by show Q.grid 1 = r 1; rw [hr Q hQ], (hφ Q hQ).1, (hφ Q hQ).2⟩
  have hbes : ∀ f : ℝ → ℂ, MemLp f 2 volume →
      ∑ I ∈ P.image (fun Q => Q.axis 1), ‖∫ x, f x * conj (φ I x)‖ ^ 2 ≤
        Cg * ∫ x, ‖f x‖ ^ 2 :=
    fun f hf => k13v16_bessel1 A σ c hA hc (r 1) _ φ hFam f hf
  have hsumY : ∑ Q ∈ P, Y Q ≤
      ENNReal.ofReal L * (ENNReal.ofReal (Cg + 1) * ENNReal.ofReal (l2Sq v)) := by
    simp only [Y]
    rw [← lintegral_finsetSum' (f := fun Q t => ENNReal.ofReal (ω Q t) * ‖a (Q.axis 1) t‖ₑ ^ 2) _ (fun Q _ =>
      ((hωm Q).ennreal_ofReal.aemeasurable).mul ((ham _).enorm.pow_const 2))]
    have hslice := AEStronglyMeasurable.prodMk_left (μ := volume) (ν := volume) hwm
    calc ∫⁻ t, ∑ Q ∈ P, ENNReal.ofReal (ω Q t) * ‖a (Q.axis 1) t‖ₑ ^ 2
        ≤ ∫⁻ t, ENNReal.ofReal L * (ENNReal.ofReal (Cg + 1) * ∫⁻ s, ‖w (t, s)‖ₑ ^ 2) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hslice] with t ht
          calc _ ≤ ENNReal.ofReal L * ∑ I ∈ P.image (fun Q => Q.axis 1), ‖a I t‖ₑ ^ 2 :=
                v16b_group_e P r hr (fun I => a I t) t
            _ ≤ _ := mul_le_mul' le_rfl (v16b_bessel_t _ φ Cg hCg0 hbes _ ht)
      _ = ENNReal.ofReal L * (ENNReal.ofReal (Cg + 1) * ∫⁻ t, ∫⁻ s, ‖w (t, s)‖ₑ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by rw [v16b_slices v hv]
  have hYfin : ∀ Q ∈ P, Y Q < ⊤ := fun Q hQ =>
    lt_of_le_of_lt (Finset.single_le_sum (f := Y) (fun Q _ => zero_le) hQ)
      (lt_of_le_of_lt hsumY (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)))
  have hfin : ∀ Q ∈ P, (packetKernel2 P E Φ φ).coefficient Q v < ⊤ := by
    intro Q hQ
    have hJt : J Q < ⊤ := by
      have h2 : J Q ^ 2 < ⊤ := lt_of_le_of_lt (hJ2 Q hQ)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hYfin Q hQ))
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      rw [hc] at h2
      simp at h2
    exact lt_of_le_of_lt (hcoef Q hQ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJt)
  have hcoef2 : ∀ Q ∈ P, (packetKernel2 P E Φ φ).coefficient Q v ^ 2 * ENNReal.ofReal Q.vol ≤
      ENNReal.ofReal (D ^ 2 * e03K) * Y Q := by
    intro Q hQ
    have hh : 0 < Q.side := pow2_pos _
    have hκ : 0 ≤ D * (Q.side ^ (-(1/2:ℝ)) * Q.side⁻¹) := by positivity
    calc (packetKernel2 P E Φ φ).coefficient Q v ^ 2 * ENNReal.ofReal Q.vol
        ≤ (ENNReal.ofReal (D * (Q.side ^ (-(1/2:ℝ)) * Q.side⁻¹)) * J Q) ^ 2 *
            ENNReal.ofReal Q.vol := by gcongr; exact hcoef Q hQ
      _ = ENNReal.ofReal ((D * (Q.side ^ (-(1/2:ℝ)) * Q.side⁻¹)) ^ 2) * J Q ^ 2 *
            ENNReal.ofReal Q.vol := by rw [mul_pow, ENNReal.ofReal_pow hκ]
      _ ≤ ENNReal.ofReal ((D * (Q.side ^ (-(1/2:ℝ)) * Q.side⁻¹)) ^ 2) *
            (ENNReal.ofReal (Q.side * e03K) * Y Q) * ENNReal.ofReal Q.vol := by
          gcongr; exact hJ2 Q hQ
      _ = ENNReal.ofReal ((D * (Q.side ^ (-(1/2:ℝ)) * Q.side⁻¹)) ^ 2 * (Q.side * e03K) * Q.vol) *
            Y Q := v16b_ofReal3 (by positivity) (by positivity) _
      _ = ENNReal.ofReal (D ^ 2 * e03K) * Y Q := by
          congr 2
          have hhalf := v16_half_powers Q.side hh
          have h1 : (Q.side ^ (-(1/2:ℝ)) * Q.side⁻¹) ^ 2 * Q.side * Q.side ^ 2 = 1 := by
            rw [mul_pow, sq (Q.side ^ (-(1/2:ℝ))), hhalf]; field_simp
          simp only [Cube.vol]
          linear_combination (D ^ 2 * e03K) * h1
  refine ⟨fun Q hQ => hfin Q hQ, ?_⟩
  change ∑ Q ∈ P, ((packetKernel2 P E Φ φ).realCoeff Q v) ^ 2 * Q.vol ≤ _
  have hl0 : 0 ≤ l2Sq v := integral_nonneg fun x => by positivity
  have hvol : ∀ Q : Cube 2, 0 ≤ Q.vol := fun Q => by
    have := pow2_pos Q.k; simp only [Cube.vol, Cube.side]; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun Q _ => mul_nonneg (by positivity) (hvol Q))]
  have hconv : ∀ Q ∈ P, ENNReal.ofReal (((packetKernel2 P E Φ φ).realCoeff Q v) ^ 2 * Q.vol) =
      (packetKernel2 P E Φ φ).coefficient Q v ^ 2 * ENNReal.ofReal Q.vol := fun Q hQ => by
    rw [ENNReal.ofReal_mul (by positivity), KernelFamily.realCoeff,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin Q hQ).ne]
  rw [Finset.sum_congr rfl hconv]
  calc ∑ Q ∈ P, (packetKernel2 P E Φ φ).coefficient Q v ^ 2 * ENNReal.ofReal Q.vol
      ≤ ∑ Q ∈ P, ENNReal.ofReal (D ^ 2 * e03K) * Y Q := Finset.sum_le_sum hcoef2
    _ = ENNReal.ofReal (D ^ 2 * e03K) * ∑ Q ∈ P, Y Q := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (D ^ 2 * e03K) *
        (ENNReal.ofReal L * (ENNReal.ofReal (Cg + 1) * ENNReal.ofReal (l2Sq v))) := by
        gcongr
    _ = ENNReal.ofReal (D ^ 2 * e03K * L * (Cg + 1) * l2Sq v) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ 2 * e03K * L * (Cg + 1)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ 2 * e03K * L),
          ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ 2 * e03K)]
        ring
    _ ≤ ENNReal.ofReal ((D ^ 2 * e03K * L * (Cg + 1) + 1) * l2Sq v) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### Uniform bounds from seminorms -/

lemma k13v16_semi (M : ℝ) (Φ : SchwartzMap ℝ ℂ)
    (h : ∀ k n : ℕ, k ≤ 36 → n ≤ 36 → SchwartzMap.seminorm ℝ k n Φ ≤ M)
    (n : ℕ) (hn : n ≤ 36) (t : ℝ) :
    ‖iteratedFDeriv ℝ n Φ t‖ ≤ (2 ^ 36 * |M| + 1) * (1 + |t|) ^ (-36:ℤ) := by
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((36:ℕ), n))
    (k := 36) (n := n) le_rfl le_rfl Φ t
  have h2 : (Finset.Iic ((36:ℕ), n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ ≤ |M| := by
    refine Seminorm.finset_sup_apply_le (abs_nonneg M) fun m hm => ?_
    have hm' := Finset.mem_Iic.mp hm
    exact (h m.1 m.2 (Prod.mk_le_mk.mp hm').1 ((Prod.mk_le_mk.mp hm').2.trans hn)).trans
      (le_abs_self M)
  rw [Real.norm_eq_abs, show (2:ℝ) ^ ((36:ℕ), n).1 = 2 ^ 36 from rfl] at h1
  have hp : 0 < (1 + |t|) ^ 36 := by positivity
  rw [v16b_zpow36, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  have : (2:ℝ) ^ 36 * |M| ≤ 2 ^ 36 * |M| + 1 := by linarith
  nlinarith

lemma k13v16_semi_bounds (M : ℝ) (Φ : SchwartzMap ℝ ℂ)
    (h : ∀ k n : ℕ, k ≤ 36 → n ≤ 36 → SchwartzMap.seminorm ℝ k n Φ ≤ M) :
    (∀ t, ‖Φ t‖ ≤ (2 ^ 36 * |M| + 1) * (1 + |t|) ^ (-36:ℤ)) ∧
    (∀ t, ‖Φ t‖ ≤ (2 ^ 36 * |M| + 1) * (1 + |t|) ^ (-20:ℤ) ∧
      ‖deriv Φ t‖ ≤ (2 ^ 36 * |M| + 1) * (1 + |t|) ^ (-20:ℤ)) := by
  have hM : 0 < 2 ^ 36 * |M| + 1 := by positivity
  have hmono : ∀ t : ℝ, (1 + |t|) ^ (-36:ℤ) ≤ (1 + |t|) ^ (-20:ℤ) := fun t =>
    zpow_le_zpow_right₀ (by linarith [abs_nonneg t]) (by norm_num)
  have h0 : ∀ t, ‖Φ t‖ ≤ (2 ^ 36 * |M| + 1) * (1 + |t|) ^ (-36:ℤ) := fun t => by
    have := k13v16_semi M Φ h 0 (by norm_num) t
    rwa [norm_iteratedFDeriv_zero] at this
  refine ⟨h0, fun t => ⟨(h0 t).trans (mul_le_mul_of_nonneg_left (hmono t) hM.le), ?_⟩⟩
  have := k13v16_semi M Φ h 1 (by norm_num) t
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (hmono t) hM.le)

/-- Kernel bounds for two-dimensional packet kernels with reflected support. -/
theorem k13_v16b : K13_v16b := by
  intro A σ c hA hσ hc hc'
  refine ⟨36, fun M => ?_⟩
  set M' : ℝ := 2 ^ 36 * |M| + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  obtain ⟨B, hB, hBes⟩ := k13v16_bessel2 A σ c M' hA hc hM'0
  refine ⟨max (2*A*M') B, lt_max_of_lt_right hB, fun Φ hΦ P E φ hP hE hφ => ⟨?_, ?_⟩⟩
  · have hb := (k13v16_semi_bounds M Φ hΦ).2
    refine v16_bounds_mono _ ?_ (le_max_left _ _)
    refine ⟨hP, fun Q hQ z hz => ?_⟩
    exact v16_kernel_bounds A M' hA hM'0 Φ hb Q (φ (Q.axis 1)) (hφ Q hQ).1 z (hE Q hQ hz)
  · exact v16_bessel_mono _ (hBes Φ (k13v16_semi_bounds M Φ hΦ).1 P E φ hP hE hφ)
      (le_max_right _ _)

/-! ### One-dimensional packet kernels with reflected support -/
def k13v16_e : ℝ ≃ᵐ X 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma k13v16_e_mp : MeasurePreserving k13v16_e volume volume := by
  have h1 := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  exact h2.comp h1

lemma k13v16_e0 (t : ℝ) : k13v16_e t 0 = t := rfl

lemma k13v16_cube_ext (Q Q' : Cube 1) (h0 : Q.axis 0 = Q'.axis 0) : Q = Q' := by
  obtain ⟨k, ι, g⟩ := Q
  obtain ⟨k', ι', g'⟩ := Q'
  simp only [Cube.axis, Cell.mk.injEq] at h0
  obtain ⟨hk, hi0, hg0⟩ := h0
  subst hk
  have hι : ι = ι' := funext fun i => by fin_cases i; assumption
  have hg : g = g' := funext fun i => by fin_cases i; assumption
  subst hι hg; rfl

lemma k13v16_pcd_le (Q : Cube 1) (y : X 1) :
    pointCubeDist y Q ≤ |y 0 - (Q.axis 0).center| := by
  set q : X 1 := WithLp.toLp 2 (fun _ => (Q.axis 0).center)
  have hq : q ∈ Q.set := by
    intro i
    fin_cases i
    show (Q.axis 0).center ∈ (Q.axis 0).set
    rw [Cell.set_eq]
    have hp := pow2_pos (Q.axis 0).k
    simp only [Cell.center, Cell.length, mem_Ico]
    constructor <;> linarith
  unfold pointCubeDist
  have hbdd : BddBelow {r | ∃ w ∈ Q.set, r = ⨆ i : Fin 1, |y i - w i|} :=
    ⟨0, by rintro r ⟨w, -, rfl⟩; exact supDist_nonneg y w⟩
  refine (csInf_le hbdd ⟨q, hq, rfl⟩).trans ?_
  refine ciSup_le fun i => ?_
  fin_cases i
  exact le_rfl

lemma k13v16_proj_norm : ‖(EuclideanSpace.proj 0 : X 1 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    simpa using PiLp.norm_apply_le y 0

lemma k13v16_coord_norm (c : ℂ) :
    ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp
        (EuclideanSpace.proj 0 : X 1 →L[ℝ] ℝ)‖ ≤ ‖c‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h1 : ‖(1 : ℝ →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have := k13v16_proj_norm
  calc ‖(1 : ℝ →L[ℝ] ℝ)‖ * ‖c‖ * ‖(EuclideanSpace.proj 0 : X 1 →L[ℝ] ℝ)‖
      ≤ 1 * ‖c‖ * 1 := by gcongr
    _ = ‖c‖ := by ring

lemma k13v16_kernel1_bounds (A : ℝ) (hA : 0 < A) (Q : Cube 1) (ψ : SchwartzMap ℝ ℂ)
    (hψ : Adapted1 A (Q.axis 0) 0 ψ) :
    let K : X 1 → ℂ := fun y ↦ ((Q.side^(-(1/2:ℝ)):ℝ):ℂ) * conj (ψ (y 0))
    Differentiable ℝ K ∧ ∀ y,
      ‖K y‖ ≤ A*Q.side^(-((1:ℕ):ℤ))*(1+pointCubeDist y Q/Q.side)^(-20:ℤ) ∧
      ‖fderiv ℝ K y‖ ≤ A*Q.side^(-((1:ℕ):ℤ)-1)*(1+pointCubeDist y Q/Q.side)^(-20:ℤ) := by
  intro K
  set h := Q.side with hhdef
  have hh : 0 < h := pow2_pos _
  set c := (Q.axis 0).center
  set a : ℂ := ((h^(-(1/2:ℝ)):ℝ):ℂ)
  set G : ℝ → ℂ := fun s => a * conj (ψ s)
  have hG : ∀ s, HasDerivAt G (a * conj (deriv ψ s)) s := fun s => by
    have := (Complex.conjCLE.hasFDerivAt (x := ψ s)).comp_hasDerivAt s
      (ψ.differentiableAt.hasDerivAt)
    exact (by simpa [Function.comp_def] using this : HasDerivAt (fun s => conj (ψ s))
      (conj (deriv ψ s)) s).const_mul a
  have hKd : ∀ y : X 1, HasFDerivAt K
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (a * conj (deriv ψ (y 0)))).comp
        (EuclideanSpace.proj 0 : X 1 →L[ℝ] ℝ)) y := fun y => by
    have h := (hG (y 0)).hasFDerivAt.comp y (EuclideanSpace.proj 0 : X 1 →L[ℝ] ℝ).hasFDerivAt
    exact h
  have ha : ‖a‖ = h ^ (-(1/2:ℝ)) := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (Real.rpow_pos_of_pos hh _)]
  have hdec : ∀ y : X 1, (1 + |y 0 - c| / h) ^ (-(40:ℤ)) ≤
      (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := fun y => by
    have := v16_decay_combine 0 _ _ h hh le_rfl (abs_nonneg _)
      (by have : Nonempty (Fin 1) := ⟨0⟩; exact pointCubeDist_nonneg y Q)
      (by simpa using k13v16_pcd_le Q y)
    simpa using this
  have hhalf := v16_half_powers h hh
  have hz1 : h ^ (-((1:ℕ):ℤ)) = h⁻¹ := by simp
  have hz2 : h ^ (-((1:ℕ):ℤ) - 1) = h⁻¹ * h⁻¹ := by
    rw [show -((1:ℕ):ℤ) - 1 = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, sq, mul_inv]
  refine ⟨fun y => (hKd y).differentiableAt, fun y => ⟨?_, ?_⟩⟩
  · show ‖a * conj (ψ (y 0))‖ ≤ _
    rw [norm_mul, ha, Complex.norm_conj]
    have e := (v16_adapted_bounds hψ (y 0)).1
    have hx : 0 ≤ (1 + |y 0 - c| / h) ^ (-(40:ℤ)) := by positivity
    calc h ^ (-(1/2:ℝ)) * ‖ψ (y 0)‖
        ≤ h ^ (-(1/2:ℝ)) * (A * h ^ (-(1/2:ℝ)) * (1 + |y 0 - c| / h) ^ (-(40:ℤ))) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _ = A * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * (1 + |y 0 - c| / h) ^ (-(40:ℤ)) := by ring
      _ ≤ A * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by
          gcongr; exact hdec y
      _ = _ := by rw [hhalf, hz1]
  · rw [(hKd y).fderiv]
    refine (k13v16_coord_norm _).trans ?_
    rw [norm_mul, ha, Complex.norm_conj]
    have e := (v16_adapted_bounds hψ (y 0)).2
    have hx : 0 ≤ (1 + |y 0 - c| / h) ^ (-(40:ℤ)) := by positivity
    calc h ^ (-(1/2:ℝ)) * ‖deriv ψ (y 0)‖
        ≤ h ^ (-(1/2:ℝ)) * (A * (h ^ (-(1/2:ℝ)) * h⁻¹) * (1 + |y 0 - c| / h) ^ (-(40:ℤ))) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _ = A * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * h⁻¹ * (1 + |y 0 - c| / h) ^ (-(40:ℤ)) := by
          ring
      _ ≤ A * (h ^ (-(1/2:ℝ)) * h ^ (-(1/2:ℝ))) * h⁻¹ * (1 + pointCubeDist y Q / h) ^ (-20:ℤ) := by
          gcongr; exact hdec y
      _ = _ := by rw [hhalf, hz2]; ring

lemma k13v16_coef1 (P : Finset (Cube 1)) (φ : Cell → SchwartzMap ℝ ℂ) (Q : Cube 1) (v : X 1 → ℂ) :
    (packetKernel1 P φ).coefficient Q v =
      ENNReal.ofReal (Q.side ^ (-(1/2:ℝ)) * ‖∫ t, v (k13v16_e t) * conj (φ (Q.axis 0) t)‖) := by
  have hpos : 0 < Q.side ^ (-(1/2:ℝ)) := Real.rpow_pos_of_pos (pow2_pos _) _
  unfold KernelFamily.coefficient packetKernel1
  simp only
  rw [iSup_singleton]
  congr 1
  rw [← k13v16_e_mp.integral_comp' (fun y : X 1 =>
    ((Q.side^(-(1/2:ℝ)):ℝ):ℂ) * conj (φ (Q.axis 0) (y 0)) * v y)]
  simp only [k13v16_e0]
  simp_rw [mul_assoc]
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos]
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

/-- Kernel bounds for one-dimensional packet kernels with reflected support. -/
theorem k13_v16a : K13_v16a := by
  intro A σ c hA hσ hc hc'
  have hK : 0 ≤ e03K := integral_nonneg fun z ↦ by positivity
  have hS4 : 0 < e04Sm := by norm_num [e04Sm]
  set Cg : ℝ := A ^ 2 * e03K * ((2 ^ 36 + 1) * e04Sm) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨max A (Cg + 1), lt_max_of_lt_left hA, fun P φ hP hφ => ⟨?_, ?_⟩⟩
  · refine ⟨hP, fun Q hQ z _ => ?_⟩
    obtain ⟨hd, hb⟩ := k13v16_kernel1_bounds A hA Q (φ (Q.axis 0)) (hφ Q hQ).1
    refine ⟨hd, fun y => ⟨(hb y).1.trans ?_, (hb y).2.trans ?_⟩⟩
    · have h1 : 0 ≤ Q.side ^ (-((1:ℕ):ℤ)) := zpow_nonneg (pow2_pos _).le _
      have h2 : 0 ≤ (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) :=
        zpow_nonneg (by have : Nonempty (Fin 1) := ⟨0⟩; have := pointCubeDist_nonneg y Q
                        have : 0 < Q.side := pow2_pos Q.k; positivity) _
      gcongr; exact le_max_left _ _
    · have h1 : 0 ≤ Q.side ^ (-((1:ℕ):ℤ)-1) := zpow_nonneg (pow2_pos _).le _
      have h2 : 0 ≤ (1 + pointCubeDist y Q / Q.side) ^ (-20:ℤ) :=
        zpow_nonneg (by have : Nonempty (Fin 1) := ⟨0⟩; have := pointCubeDist_nonneg y Q
                        have : 0 < Q.side := pow2_pos Q.k; positivity) _
      gcongr; exact le_max_left _ _
  · intro v hv
    obtain ⟨r, hr⟩ := hP
    set f : ℝ → ℂ := fun t => v (k13v16_e t) with hf
    have hfL : MemLp f 2 volume := hv.comp_measurePreserving k13v16_e_mp
    have hl : l2Sq v = ∫ t, ‖f t‖ ^ 2 := by
      unfold l2Sq
      exact (k13v16_e_mp.integral_comp' (fun y : X 1 => ‖v y‖ ^ 2)).symm
    refine ⟨fun Q _ => by rw [k13v16_coef1]; exact ENNReal.ofReal_lt_top, ?_⟩
    have hFam : k13v16_Fam A σ c (r 0) (P.image (fun Q => Q.axis 0)) φ := by
      intro I hI
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hI
      exact ⟨by show Q.grid 0 = r 0; rw [hr Q hQ], (hφ Q hQ).1, (hφ Q hQ).2⟩
    have hbes := k13v16_bessel1 A σ c hA hc (r 0) _ φ hFam f hfL
    have hterm : ∀ Q : Cube 1, ((packetKernel1 P φ).realCoeff Q v) ^ 2 * Q.vol =
        ‖∫ t, f t * conj (φ (Q.axis 0) t)‖ ^ 2 := by
      intro Q
      have hh : 0 < Q.side := pow2_pos _
      rw [KernelFamily.realCoeff, k13v16_coef1, ENNReal.toReal_ofReal (by positivity)]
      have hhalf := v16_half_powers Q.side hh
      simp only [Cube.vol, pow_one]
      rw [mul_pow, sq (Q.side ^ (-(1/2:ℝ))), hhalf]
      field_simp
      rfl
    have hinj : Set.InjOn (fun Q : Cube 1 => Q.axis 0) (P : Set (Cube 1)) :=
      fun Q _ Q' _ h => k13v16_cube_ext Q Q' h
    calc ∑ Q ∈ P, ((packetKernel1 P φ).realCoeff Q v) ^ 2 * Q.vol
        = ∑ I ∈ P.image (fun Q => Q.axis 0), ‖∫ t, f t * conj (φ I t)‖ ^ 2 := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun Q _ => hterm Q
      _ ≤ Cg * ∫ t, ‖f t‖ ^ 2 := hbes
      _ ≤ max A (Cg + 1) * l2Sq v := by
          rw [hl]
          have : 0 ≤ ∫ t, ‖f t‖ ^ 2 := integral_nonneg fun t => by positivity
          have : Cg ≤ max A (Cg + 1) := (by linarith : Cg ≤ Cg + 1).trans (le_max_right _ _)
          gcongr
lemma k13v17_tile_inj (σ c ξ : ℝ) (a : Fin 3) (P : Finset Tile) (hU : GenUniverse σ c a P)
    {p p' : Tile}
    (hp : p ∈ P) (hp' : p' ∈ P) (hI : p.I = p'.I) (hoff : v17_off ξ p = v17_off ξ p') :
    p = p' := by
  obtain ⟨-, -, -, -, hval, ⟨r, s, hrs⟩, -⟩ := hU
  obtain ⟨hk1, hok, hog, -, hck, hd7, -⟩ := hval p hp
  obtain ⟨hk1', hok', hog', -, hck', hd7', -⟩ := hval p' hp'
  obtain ⟨-, hcs, hb⟩ := hrs p hp
  obtain ⟨-, hcs', hb'⟩ := hrs p' hp'
  have hωk : p.omega.k = p'.omega.k := by rw [hok, hok', hI]
  have hlen : p.omega.length = p'.omega.length := by simp [Cell.length, hωk]
  have hω : p.omega = p'.omega := by
    refine v17_cell_ext hωk ?_ (by rw [hog, hog'])
    unfold v17_off at hoff; rw [hlen] at hoff; omega
  have hcoarse : p.coarse = p'.coarse := by
    have hck2 : p.coarse.k = p'.coarse.k := by rw [hck, hck', hI]
    refine v17_cell_ext hck2 ?_ (by rw [hcs, hcs'])
    have hl : 0 < p.omega.length := pow2_pos _
    have hmem : p.omega.center ∈ p.omega.dilate 7 := by
      constructor <;> linarith
    have m1 := hd7 hmem
    have m2 := hd7' (by rw [← hω]; exact hmem)
    have e1 : p.coarse = Cell.mk p.coarse.k p.coarse.index p.coarse.grid := rfl
    have e2 : p'.coarse = Cell.mk p.coarse.k p'.coarse.index p.coarse.grid :=
      v17_cell_ext hck2.symm rfl (by rw [hcs, hcs'])
    rw [e1] at m1; rw [e2] at m2
    exact Cell.index_unique _ _ _ _ _ m1 m2
  obtain ⟨I, ω, co, b⟩ := p
  obtain ⟨I', ω', co', b'⟩ := p'
  simp only at hI hω hcoarse hb hb'
  subst hI hω hcoarse
  rw [hb, hb']

lemma k13v17_tile_adm (A σ c : ℝ) (a : Fin 3) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (q : Top) (hP : GenPacketFamily A σ c a P φ) (htt : IsTwoTree P q) (p : Tile) (hp : p ∈ P) :
    Adapted1 (A * (1 + 2*Real.pi*2050)^40) p.I 0 (v17_mod (-q.freq) (φ p)) ∧
    tsupport (fourier1 (v17_mod (-q.freq) (φ p))) ⊆ reflSupport σ c p.I.length := by
  have hU0 := hP.1
  obtain ⟨hU, hA, hφ⟩ := hP
  obtain ⟨had, hsupp⟩ := hφ p hp
  obtain ⟨hσ, hc1, hc2, -, hval, -, -⟩ := hU
  obtain ⟨-, hok, -, -, -, -, -⟩ := hval p hp
  have hL : 0 < p.I.length := pow2_pos _
  set L := p.I.length with hLdef
  have hωlen : p.omega.length = L⁻¹ := by
    simp only [hLdef, Cell.length, pow2, hok, zpow_neg]
  refine ⟨?_, ?_⟩
  · refine v17_adapted A q.freq (lowerCenterS σ c p) hA.le p.I (φ p) had ?_
    obtain ⟨h1, h2⟩ := htt.2 p hp
    rw [hωlen] at h1 h2
    unfold lowerCenterS
    rw [← hLdef]
    have hcL : c / L ≤ 2048 * L⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hc2.le (inv_nonneg.2 hL.le)
    have hcL0 : 0 ≤ c / L := div_nonneg (by linarith) hL.le
    have e : 2050 / L = 2050 * L⁻¹ := div_eq_mul_inv _ _
    have hi : 0 < L⁻¹ := inv_pos.2 hL
    have hs : σ * c / L = c / L ∨ σ * c / L = -(c / L) := by
      rcases hσ with rfl | rfl
      · left; ring
      · right; ring
    rw [e, abs_le]
    rcases hs with hs | hs <;> rw [hs] <;> constructor <;> linarith
  · have h7 : ∀ p ∈ P, q.freq ∈ p.omega.dilate 7 := fun p hp =>
      v17_dilate_mono p.omega (by norm_num) (htt.2 p hp)
    intro ζ hζ
    have h1 : ζ + q.freq ∈ tsupport (fourier1 (φ p)) := v17_tsupport_mod q.freq (φ p) hζ
    have h2 := hsupp h1
    have h3 := (two_tree_frequency_disjoint_gen σ c q.freq a P
      hU0 h7).1 p hp _ h2
    rw [← hLdef] at h3
    have e : σ * (q.freq - (ζ + q.freq)) = -(σ * ζ) := by ring
    rw [e] at h3
    exact h3

/-- The active two-tree packet energy bound for generalized classes. -/
theorem k13_v17 : K13_v17 := by
  intro A σ c a
  by_cases hAc : 0 < A ∧ (σ = 1 ∨ σ = -1) ∧ 512 ≤ c ∧ c < 2048
  swap
  · refine ⟨1, one_pos, fun P φ q h V U lam hP _ _ _ _ _ _ _ _ _ => ?_⟩
    exact absurd ⟨hP.2.1, hP.1.1, hP.1.2.1, hP.1.2.2.1⟩ hAc
  obtain ⟨hA, hσ, hc, hc'⟩ := hAc
  have hA'pos : 0 < A * (1 + 2*Real.pi*2050)^40 := by positivity
  obtain ⟨C16, hC16, h16⟩ := k13_v16a _ σ c hA'pos hσ hc hc'
  obtain ⟨C15, hC15, h15⟩ :=
    local_packet_packing_and_moments (d := 1) (Or.inl rfl) C16 C16 hC16 hC16
  refine ⟨3 * C15 + 1, by positivity, ?_⟩
  intro P φ q h V U lam hP htt hgrid hh hV hdom hlam hfin hbad hact
  have hgnorm : ∀ t, ‖character (-q.freq * t) * h t‖ = ‖h t‖ := fun t => by
    rw [norm_mul, norm_character, one_mul]
  have hgL2 : MemLp (fun t => character (-q.freq * t) * h t) 2 volume := by
    refine hh.of_le ?_ (ae_of_all _ fun t => (hgnorm t).le)
    exact ((w05_char_smooth (-q.freq) 0).continuous.aestronglyMeasurable).mul
      hh.aestronglyMeasurable
  have huL2 : MemLp (fun y : X 1 => character (-q.freq * y 0) * h (y 0)) 2 volume :=
    hgL2.comp_measurePreserving Maximal.m02_E1_mp
  have hV' : LocallyIntegrable (fun y : X 1 => V (y 0)) volume := v17_locInt V hV
  have hdom' : ∀ᵐ y ∂(volume : Measure (X 1)),
      ‖character (-q.freq * y 0) * h (y 0)‖ ≤ V (y 0) := by
    have : ∀ᵐ t ∂volume, ‖character (-q.freq * t) * h t‖ ≤ V t := by
      filter_upwards [hdom] with t ht; rw [hgnorm]; exact ht
    exact Maximal.m02_E1_mp.quasiMeasurePreserving.ae this
  have hΩ : {x : X 1 | ENNReal.ofReal lam < cubeMaximal (fun y : X 1 => V (y 0)) x} =
      Maximal.m02E1 ⁻¹' {t | ENNReal.ofReal lam < maximal1 (fun y ↦ (V y:ℂ)) t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, v17_cubeMax_eq, v17_E_apply]
  have hfin' : volume {x : X 1 | ENNReal.ofReal lam <
      cubeMaximal (fun y : X 1 => V (y 0)) x} < ∞ := by
    rw [hΩ, Maximal.m02_E1_mp.measure_preimage_equiv]; exact hfin
  set r1 : Fin 1 → Fin 3 := fun _ => q.I.grid with hr1
  have hsepP : ∀ p ∈ P, ∀ R ∈ maximalBadCubes r1
      {x : X 1 | ENNReal.ofReal lam < cubeMaximal (fun y : X 1 => V (y 0)) x},
      ¬ (v17_cc p.I).set ⊆ R.dilate 5 := by
    intro p hp R hR hsub
    obtain ⟨hRg, hRs, hRmax⟩ := hR
    have hbadR : R.axis 0 ∈ badCells q.I.grid V lam := by
      refine ⟨?_, ?_, ?_⟩
      · show R.grid 0 = q.I.grid
        rw [hRg]
      · intro t ht
        have h1 : Maximal.m02E1.symm t ∈ R.set := by
          rw [v17_mem_cube, v17_symm_apply]; exact ht
        have h2 := hRs h1
        rw [hΩ] at h2
        simpa using h2
      · intro J hJ hJs
        apply hRmax (v17_cc J)
        · refine ⟨?_, ?_, ?_⟩
          · funext i; fin_cases i; exact hJ.1.symm
          · exact hJ.2.1
          · intro x hx
            rw [v17_mem_cube] at hx
            rw [v17_mem_cube, v17_cc_axis]; exact hJ.2.2 hx
        · intro x hx
          rw [v17_mem_cube, v17_cc_axis] at hx
          rw [hΩ]; exact hJs hx
    apply hact p hp
    intro t ht
    apply hbad _ hbadR
    have h1 : Maximal.m02E1.symm t ∈ (v17_cc p.I).set := by
      rw [v17_mem_cube, v17_symm_apply, v17_cc_axis]; exact ht
    have h2 := hsub h1
    rw [v17_mem_dilate, v17_symm_apply] at h2; exact h2
  have hU := hP.1
  have hoffmem : ∀ p ∈ P, v17_off q.freq p ∈ Finset.Icc (-1:ℤ) 1 := fun p hp =>
    v17_off_mem q.freq p (hU.2.2.2.2.1 p hp).2.2.1 (htt.2 p hp)
  have hclass : ∀ j : ℤ, ∀ J : Cell,
      ∑ p ∈ P.filter (fun p => v17_off q.freq p = j),
        (if p.I.set ⊆ J.set then ‖coeff h (φ p)‖^2 else 0) ≤ C15 * lam^2 * J.length := by
    intro j J
    set Pj := P.filter (fun p => v17_off q.freq p = j) with hPj
    have hinj : ∀ p ∈ Pj, ∀ p' ∈ Pj, p.I = p'.I → p = p' := by
      intro p hp p' hp' hI
      rw [hPj, Finset.mem_filter] at hp hp'
      exact k13v17_tile_inj σ c q.freq a P hU hp.1 hp'.1 hI (hp.2.trans hp'.2.symm)
    let ψ : Cell → SchwartzMap ℝ ℂ := fun I =>
      if hI : ∃ p ∈ Pj, p.I = I then v17_mod (-q.freq) (φ hI.choose) else 0
    have hψ : ∀ p ∈ Pj, ψ p.I = v17_mod (-q.freq) (φ p) := by
      intro p hp
      have hI : ∃ p' ∈ Pj, p'.I = p.I := ⟨p, hp, rfl⟩
      simp only [ψ, dite_eq_left hI]
      rw [hinj _ hI.choose_spec.1 p hp hI.choose_spec.2]
    set S := Pj.image (fun p => v17_cc p.I) with hS
    have hSgrid : ∀ Q ∈ S, Q.grid = r1 := by
      intro Q hQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
      funext i; exact hgrid p (Finset.mem_filter.mp hp).1
    have hSadm : ∀ Q ∈ S, Adapted1 (A * (1 + 2*Real.pi*2050)^40) (Q.axis 0) 0 (ψ (Q.axis 0)) ∧
        tsupport (fourier1 (ψ (Q.axis 0))) ⊆ reflSupport σ c Q.side := by
      intro Q hQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
      rw [v17_cc_axis, v17_cc_side, hψ p hp]
      exact k13v17_tile_adm A σ c a P φ q hP htt p (Finset.mem_filter.mp hp).1
    obtain ⟨hKb, hKB⟩ := h16 S ψ ⟨r1, hSgrid⟩ hSadm
    have hsepS : ∀ Q ∈ (packetKernel1 S ψ).cubes, ∀ R ∈ maximalBadCubes r1
        {x : X 1 | ENNReal.ofReal lam < cubeMaximal (fun y : X 1 => V (y 0)) x},
        ¬ Q.set ⊆ R.dilate 5 := by
      intro Q hQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
      exact hsepP p (Finset.mem_filter.mp hp).1
    have hpack := (h15 (packetKernel1 S ψ) r1 _ _ lam hKb hKB hSgrid huL2 hV' hdom' hlam
      hfin' hsepS).1 (v17_cc J)
    rw [v17_cc_vol] at hpack
    refine le_of_eq_of_le ?_ hpack
    rw [show (packetKernel1 S ψ).cubes = S from rfl, hS,
      Finset.sum_filter (s := Finset.image (fun p => v17_cc p.I) Pj)]
    rw [Finset.sum_image (fun p hp p' hp' he => hinj p hp p' hp' (v17_cc_inj he))]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [v17_cc_subset]
    split_ifs with hsub
    · exact (v17_term S ψ (v17_cc p.I) q.freq (φ p) h (by rw [v17_cc_axis, hψ p hp])).symm
    · rfl
  intro J _
  have hsum : ∑ p ∈ P.filter (fun p ↦ p.I.set ⊆ J.set), ‖coeff h (φ p)‖ ^ 2 =
      ∑ j ∈ Finset.Icc (-1:ℤ) 1, ∑ p ∈ P.filter (fun p => v17_off q.freq p = j),
        (if p.I.set ⊆ J.set then ‖coeff h (φ p)‖^2 else 0) := by
    rw [Finset.sum_filter]
    convert (Finset.sum_fiberwise_of_maps_to hoffmem _).symm
  rw [hsum]
  have hL : 0 < J.length := pow2_pos _
  calc _ ≤ ∑ j ∈ Finset.Icc (-1:ℤ) 1, C15 * lam^2 * J.length :=
        Finset.sum_le_sum fun j _ => hclass j J
    _ = (3 * C15) * lam^2 * J.length := by
        rw [Finset.sum_const]; simp; ring
    _ ≤ (3 * C15 + 1)^2 * lam^2 * J.length := by
        have : 3 * C15 ≤ (3 * C15 + 1)^2 := by nlinarith
        gcongr
    _ = ((3 * C15 + 1) * lam)^2 * J.length := by ring
/-- The fixed-frequency local remainder moment with reflected support, uniformly over
    horizontal Schwartz kernels with bounded seminorms. -/
theorem k13_v18 : K13_v18 := by
  intro A σ c hA hσ hc hc'
  obtain ⟨N₀, h16⟩ := k13_v16b A σ c hA hσ hc hc'
  refine ⟨N₀, fun M => ?_⟩
  obtain ⟨C₀, hC₀, h16M⟩ := h16 M
  obtain ⟨C, hC, h15⟩ := local_packet_packing_and_moments (d := 2) (Or.inr rfl) C₀ C₀ hC₀ hC₀
  refine ⟨C, hC, fun Φ hΦ => ?_⟩
  intro K P E φ u V r lam hK hPE hφ hu hV hdom hlam hfin hsep R m _
  subst hK
  obtain ⟨hKb, hKB⟩ := h16M Φ hΦ P E φ ⟨r, fun Q hQ => (hPE Q hQ).1⟩
    (fun Q hQ => (hPE Q hQ).2) hφ
  exact (h15 (packetKernel2 P E Φ φ) r u V lam hKb hKB (fun Q hQ => (hPE Q hQ).1) hu hV hdom
    hlam hfin hsep).2 R (m-1)

/-! ## Envelope: definitions -/

/-- Horizontal Fourier transform of `f`, paired vertically with `g`:
`â(η) = ∫ (𝓕_x f)(η, y) conj g(y) dy`. -/
def k14eAhat (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (η : ℝ) : ℂ :=
  ∫ y, fourier1 (fun v ↦ f (point v y)) η * conj (g y)

lemma k14e_e_smul (t : ℝ) (x : ℂ) : 𝐞 t • x = character t * x := by
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, l10_char_eq]

lemma k14e_H_tg (g : SchwartzMap ℝ ℂ) :
    (fun z : Plane => conj (g (z 1))).HasTemperateGrowth := by
  have h1 : (fun z : Plane => z 1).HasTemperateGrowth :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasTemperateGrowth
  have h2 := (g.hasTemperateGrowth).comp h1
  exact (Complex.conjCLE.hasTemperateGrowth).comp h2

def k14eH (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) : SchwartzMap Plane ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun z : Plane => conj (g (z 1))) f

lemma k14e_H_apply (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (z : Plane) :
    k14eH f g z = conj (g (z 1)) * f z := by
  unfold k14eH
  rw [SchwartzMap.smulLeftCLM_apply_apply (k14e_H_tg g), smul_eq_mul]

lemma k14e_ahat_eq (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (η : ℝ) :
    k14eAhat f g η = (𝓕 (k14eH f g)) (η • point 1 0) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp_rw [k14e_e_smul]
  have hmp := Maximal.m02_P_mp
  rw [← hmp.integral_comp' (fun z : Plane => character (-inner ℝ z (η • point 1 0)) * k14eH f g z),
    Measure.volume_eq_prod]
  have hpt : ∀ z : ℝ × ℝ, character (-inner ℝ (Maximal.m02P z) (η • point 1 0)) *
      k14eH f g (Maximal.m02P z) =
      conj (g z.2) * (f (point z.1 z.2) * character (-z.1 * η)) := by
    intro z
    rw [Maximal.m02_P_apply, k14e_H_apply]
    have hin : inner ℝ (point z.1 z.2) (η • point 1 0) = z.1 * η := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, point]; ring
    rw [hin]
    simp only [Maximal.m02_point1]
    ring_nf
  simp_rw [hpt]
  have hint : Integrable (fun z : ℝ × ℝ => conj (g z.2) * (f (point z.1 z.2) * character (-z.1 * η)))
      (volume.prod volume) := by
    have hHi : Integrable (fun z : ℝ × ℝ => k14eH f g (point z.1 z.2)) (volume.prod volume) := by
      have := (hmp.integrable_comp_emb Maximal.m02P.measurableEmbedding).mpr
        (k14eH f g).integrable
      rw [← Measure.volume_eq_prod]; exact this
    refine hHi.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · have hc : Continuous (fun z : ℝ × ℝ =>
          conj (g z.2) * (f (point z.1 z.2) * character (-z.1 * η))) := by
        refine (Complex.continuous_conj.comp (g.continuous.comp continuous_snd)).mul
          ((f.continuous.comp o03_point_cont).mul (continuous_character.comp (by fun_prop)))
      exact hc.aestronglyMeasurable
    · rw [k14e_H_apply, norm_mul, norm_mul, norm_mul, norm_character, mul_one]
      simp
  rw [integral_prod_symm _ hint]
  unfold k14eAhat
  congr 1; funext v
  show _ = ∫ u, conj (g v) * (f (point u v) * character (-u * η))
  rw [integral_const_mul, mul_comm]
  rfl

lemma k14e_ahat_smooth (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (k14eAhat f g) := by
  have e : k14eAhat f g = fun η => (𝓕 (k14eH f g)) (η • point 1 0) :=
    funext (k14e_ahat_eq f g)
  rw [e]
  exact ((𝓕 (k14eH f g)).smooth ⊤).comp (contDiff_id.smul contDiff_const)

/-! ### Fixed-frequency vertical Bessel inequality -/

/-- Packets with disjoint Fourier supports are orthogonal. -/
lemma k14e_orth (g h : SchwartzMap ℝ ℂ) (hd : ∀ ζ, fourier1 g ζ = 0 ∨ fourier1 h ζ = 0) :
    coeff h g = 0 := by
  have hP := SchwartzMap.integral_inner_fourier_fourier g h
  have e1 : ∀ x, inner ℂ (g x) (h x) = h x * conj (g x) := fun x => RCLike.inner_apply _ _
  simp_rw [e1] at hP
  unfold coeff
  rw [← hP]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ξ => ?_)
  simp only [Pi.zero_apply]
  rw [RCLike.inner_apply]
  have hg : (𝓕 g) ξ = fourier1 g ξ := by rw [SchwartzMap.fourier_coe, l10_fourier1_eq]
  have hh : (𝓕 h) ξ = fourier1 h ξ := by rw [SchwartzMap.fourier_coe, l10_fourier1_eq]
  rw [hg, hh]
  rcases hd ξ with h0 | h0 <;> simp [h0]

/-- Schur's test for a symmetric nonnegative matrix. -/
lemma k14e_schur {ι : Type*} (s : Finset ι) (G : ι → ι → ℝ) (hG0 : ∀ i j, 0 ≤ G i j)
    (hsym : ∀ i j, G i j = G j i)
    (M : ℝ) (hrow : ∀ i ∈ s, ∑ j ∈ s, G i j ≤ M) (c : ι → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * G i j ≤ M * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have h1 : ∀ i j, ‖c i‖ * ‖c j‖ * G i j ≤ (‖c i‖ ^ 2 * G i j + ‖c j‖ ^ 2 * G j i) / 2 := by
    intro i j; rw [hsym j i]; nlinarith [sq_nonneg (‖c i‖ - ‖c j‖), hG0 i j]
  have hX : ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ ^ 2 * G i j ≤ M * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have hY : ∑ i ∈ s, ∑ j ∈ s, ‖c j‖ ^ 2 * G j i = ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ ^ 2 * G i j :=
    Finset.sum_comm
  calc _ ≤ ∑ i ∈ s, ∑ j ∈ s, (‖c i‖ ^ 2 * G i j + ‖c j‖ ^ 2 * G j i) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (∑ i ∈ s, ∑ j ∈ s, ‖c i‖ ^ 2 * G i j + ∑ i ∈ s, ∑ j ∈ s, ‖c j‖ ^ 2 * G j i) / 2 := by
        simp only [← Finset.sum_div, ← Finset.sum_add_distrib]
    _ ≤ _ := by rw [hY]; linarith

lemma k14e_toLp_norm_sq {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    ‖hh.toLp h‖ ^ 2 = ∫ y, ‖h y‖ ^ 2 := by
  rw [Lp.norm_toLp, hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hI : 0 ≤ ∫ y, ‖h y‖ ^ 2 := integral_nonneg fun y => by positivity
  rw [show (2:ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt hI]

/-! ### Horizontal Plancherel and the global Bessel sum -/

lemma k14e_slice_exists (f : SchwartzMap Plane ℂ) (y : ℝ) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ u, g u = f (point u y) := by
  have hg : (fun u : ℝ => point u y).HasTemperateGrowth := by
    have e : (fun u : ℝ => point u y) = fun u =>
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (point 1 0)) u + point 0 y := by
      funext u; ext i; fin_cases i <;> simp [point]
    rw [e]
    exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)
  have hup : ∃ (k : ℕ) (C : ℝ), ∀ u : ℝ, ‖u‖ ≤ C * (1 + ‖point u y‖) ^ k := by
    refine ⟨1, 1, fun u => ?_⟩
    have h := o03_abs_le_norm u y
    have h2 : |u| ≤ ‖point u y‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (point u y))]
      exact Real.sqrt_le_sqrt h
    rw [Real.norm_eq_abs]; linarith
  exact ⟨SchwartzMap.compCLM ℂ hg hup f, fun u => rfl⟩

def k14eSlice (f : SchwartzMap Plane ℂ) (y : ℝ) : SchwartzMap ℝ ℂ :=
  (k14e_slice_exists f y).choose

lemma k14e_slice_apply (f : SchwartzMap Plane ℂ) (y u : ℝ) : k14eSlice f y u = f (point u y) :=
  (k14e_slice_exists f y).choose_spec u

lemma k14e_Fs_eq (f : SchwartzMap Plane ℂ) (y η : ℝ) :
    fourier1 (fun v ↦ f (point v y)) η = (𝓕 (k14eSlice f y)) η := by
  have : (fun v ↦ f (point v y)) = ⇑(k14eSlice f y) :=
    funext fun v => (k14e_slice_apply f y v).symm
  rw [this, SchwartzMap.fourier_coe, l10_fourier1_eq]

/-- Horizontal Plancherel: the partial Fourier transform is square integrable on `ℝ × ℝ`,
with total mass `‖f‖²`. -/
lemma k14e_G_int (f : SchwartzMap Plane ℂ) :
    Integrable (fun z : ℝ × ℝ => ‖fourier1 (fun v ↦ f (point v z.1)) z.2‖ ^ 2)
      (volume.prod volume) ∧
    ∫ η, ∫ y, ‖fourier1 (fun v ↦ f (point v y)) η‖ ^ 2 = l2Sq f := by
  have hplan : ∀ y, ∫ η, ‖fourier1 (fun v ↦ f (point v y)) η‖ ^ 2 = ∫ u, ‖f (point u y)‖ ^ 2 := by
    intro y
    simp_rw [k14e_Fs_eq]
    rw [SchwartzMap.integral_norm_sq_fourier]
    simp_rw [k14e_slice_apply]
  have hmp := Maximal.m02_P_mp
  have hf2 : Integrable (fun z : Plane => ‖f z‖ ^ 2) :=
    (f.memLp 2 volume).integrable_norm_pow (by norm_num)
  have hH : Integrable (fun z : ℝ × ℝ => ‖f (point z.1 z.2)‖ ^ 2) (volume.prod volume) :=
    (hmp.integrable_comp_emb Maximal.m02P.measurableEmbedding).mpr hf2
  have hGm : AEStronglyMeasurable
      (fun z : ℝ × ℝ => ‖fourier1 (fun v ↦ f (point v z.1)) z.2‖ ^ 2) (volume.prod volume) :=
    ((o03_G_cont f).norm.pow 2).aestronglyMeasurable
  have hGi : Integrable (fun z : ℝ × ℝ => ‖fourier1 (fun v ↦ f (point v z.1)) z.2‖ ^ 2)
      (volume.prod volume) := by
    rw [integrable_prod_iff hGm]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · simp_rw [k14e_Fs_eq]
      exact ((𝓕 (k14eSlice f y)).memLp 2 volume).integrable_norm_pow (by norm_num)
    · refine hH.integral_prod_right.congr (ae_of_all _ fun y => ?_)
      simp only [norm_pow, norm_norm]
      rw [hplan]
  refine ⟨hGi, ?_⟩
  rw [← integral_integral_swap (f := fun y η => ‖fourier1 (fun v ↦ f (point v y)) η‖ ^ 2) hGi]
  simp_rw [hplan]
  unfold l2Sq
  rw [← hmp.integral_comp' (fun z : Plane => ‖f z‖ ^ 2), Measure.volume_eq_prod]
  exact (integral_prod_symm (fun z : ℝ × ℝ => ‖f (point z.1 z.2)‖ ^ 2) hH).symm

lemma k14e_carl_meas (a : SchwartzMap ℝ ℂ) : Measurable (carleson1 a) := by
  have : LowerSemicontinuous (carleson1 a) := by
    unfold carleson1
    refine lowerSemicontinuous_iSup fun τ => Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_ofReal.comp (continuous_norm.comp
      (Hunt.h12_cont_int (Hunt.h12_int_bdd (Hunt.h12_fourier_int a)
        (Hunt.h12_hilbert_meas τ).aestronglyMeasurable (Hunt.h12_norm_hilbert τ))))
  exact this.measurable

/-- H5 (`L²` Carleson bound in integrable form). -/
lemma k14e_carl_L2 : ∃ C > 0, ∀ a : SchwartzMap ℝ ℂ,
    Integrable (fun y ↦ ((carleson1 a y).toReal) ^ 2) ∧
    ∫ y, ((carleson1 a y).toReal) ^ 2 ≤ C * ∫ y, ‖a y‖ ^ 2 := by
  obtain ⟨C, hC, hB⟩ := Hunt.carleson_bound_holds 2 (by norm_num)
  refine ⟨C ^ 2, by positivity, fun a => ?_⟩
  have hm := k14e_carl_meas a
  have h1 := hB a
  unfold nonnegativeLpNorm at h1
  rw [ENNReal.ofReal_ofNat] at h1
  have hsq := Maximal.m03_sq_eLpNorm (μ := volume) (f := (a : ℝ → ℂ))
    a.continuous.aestronglyMeasurable
  have hai : Integrable (fun y ↦ ‖a y‖ ^ 2) :=
    (a.memLp 2 volume).integrable_norm_pow (by norm_num)
  have he : ∫⁻ y, ENNReal.ofReal (‖a y‖ ^ 2) = ∫⁻ y, ‖a y‖ₑ ^ 2 := by
    congr 1; funext y; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hafin : ∫⁻ y, ‖a y‖ₑ ^ 2 ≠ ∞ := by
    rw [← he, ← ofReal_integral_eq_lintegral_ofReal hai (ae_of_all _ fun y => by positivity)]
    exact ENNReal.ofReal_ne_top
  have hL : ∫⁻ y, carleson1 a y ^ 2 ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ y, ‖a y‖ₑ ^ 2 := by
    have h2 : (∫⁻ y, carleson1 a y ^ (2:ℝ)) =
        ((∫⁻ y, carleson1 a y ^ (2:ℝ)) ^ (1/(2:ℝ))) ^ (2:ℝ) := by
      rw [← ENNReal.rpow_mul]; norm_num
    have h3 : ∫⁻ y, carleson1 a y ^ (2:ℝ) ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ y, ‖a y‖ₑ ^ (2:ℝ) := by
      rw [h2]
      calc _ ≤ (ENNReal.ofReal C * eLpNorm a 2 volume) ^ (2:ℝ) :=
            ENNReal.rpow_le_rpow h1 (by norm_num)
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq,
            ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num), Real.rpow_two]
    simpa only [ENNReal.rpow_two] using h3
  have hfin : ∫⁻ y, carleson1 a y ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hafin) hL
  have heq : (fun y ↦ ((carleson1 a y).toReal) ^ 2) = fun y ↦ ((carleson1 a y) ^ 2).toReal := by
    funext y; rw [ENNReal.toReal_pow]
  have hmeas : AEMeasurable (fun y ↦ carleson1 a y ^ 2) := (hm.pow_const 2).aemeasurable
  refine ⟨?_, ?_⟩
  · rw [heq]; exact integrable_toReal_of_lintegral_ne_top hmeas hfin
  · rw [heq, integral_toReal hmeas (ae_lt_top' hmeas hfin)]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by positivity)
      hai.aestronglyMeasurable, he]
    calc (∫⁻ y, carleson1 a y ^ 2).toReal ≤ (ENNReal.ofReal (C ^ 2) * ∫⁻ y, ‖a y‖ₑ ^ 2).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hafin) hL
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma k14e_carl_fin (a : SchwartzMap ℝ ℂ) : ∀ᵐ y, carleson1 a y < ∞ := by
  obtain ⟨C, hC, hB⟩ := Hunt.carleson_bound_holds 2 (by norm_num)
  have h1 := hB a
  unfold nonnegativeLpNorm at h1
  have hne : (∫⁻ y, carleson1 a y ^ (2:ℝ)) ≠ ∞ := by
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((a.memLp (ENNReal.ofReal 2) volume).eLpNorm_ne_top)) (top_le_iff.mp h1)
  have := ae_lt_top' ((k14e_carl_meas a).pow_const (2:ℝ)).aemeasurable hne
  filter_upwards [this] with y hy
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_rpow_of_pos (by norm_num)] at hy
  exact lt_irrefl _ hy

lemma k14e_wint : Integrable (fun v : ℝ ↦ 1 / (1 + |v|) ^ 10) := by
  refine integrable_inv_one_add_sq.mono'
    (Continuous.div continuous_const (by fun_prop) (fun v => by positivity)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h0 : 0 ≤ |v| := abs_nonneg v
  rw [Real.norm_of_nonneg (by positivity)]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  have : 1 + v ^ 2 ≤ (1 + |v|) ^ 2 := by nlinarith [sq_abs v]
  calc 1 + v ^ 2 ≤ (1 + |v|) ^ 2 := this
    _ ≤ (1 + |v|) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)

lemma k14e_wx_int (s x : ℝ) (hs : 0 < s) :
    Integrable (fun y : ℝ ↦ 1 / (s * (1 + |x - y| / s) ^ 10)) ∧
    ∫ y, 1 / (s * (1 + |x - y| / s) ^ 10) = ∫ v : ℝ, 1 / (1 + |v|) ^ 10 := by
  have e : (fun y : ℝ ↦ 1 / (s * (1 + |x - y| / s) ^ 10)) =
      fun y ↦ s⁻¹ * (fun v : ℝ ↦ 1 / (1 + |v|) ^ 10) ((x - y) / s) := by
    funext y
    show _ = s⁻¹ * (1 / (1 + |(x - y) / s|) ^ 10)
    rw [abs_div, abs_of_pos hs]
    field_simp
  rw [e]
  refine ⟨?_, ?_⟩
  · exact ((k14e_wint.comp_div hs.ne').comp_sub_left x).const_mul _
  · rw [integral_const_mul]
    rw [integral_sub_left_eq_self (fun y => (fun v : ℝ ↦ 1 / (1 + |v|) ^ 10) (y / s)) volume x]
    rw [Measure.integral_comp_div (fun v : ℝ ↦ 1 / (1 + |v|) ^ 10) s, abs_of_pos hs, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- Cauchy--Schwarz with a nonnegative weight, in AM--GM form. -/
lemma k14e_cs (k B : ℝ → ℝ) (hk : ∀ y, 0 ≤ k y) (hB : ∀ y, 0 ≤ B y) (hki : Integrable k)
    (hkB2 : Integrable (fun y ↦ k y * B y ^ 2)) :
    (∫ y, k y * B y) ^ 2 ≤ (∫ y, k y) * ∫ y, k y * B y ^ 2 := by
  set X := ∫ y, k y * B y
  set W := ∫ y, k y
  set J := ∫ y, k y * B y ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun y => mul_nonneg (hk y) (hB y)
  have hW0 : 0 ≤ W := integral_nonneg hk
  have hJ0 : 0 ≤ J := integral_nonneg fun y => mul_nonneg (hk y) (sq_nonneg _)
  have key : ∀ l > 0, 2 * X ≤ l * J + W / l := by
    intro l hl
    have hpt : ∀ y, k y * B y ≤ (l * (k y * B y ^ 2) + k y / l) / 2 := by
      intro y
      have h1 : 0 ≤ (l * B y - 1) ^ 2 := sq_nonneg _
      have h2 : 2 * B y ≤ l * B y ^ 2 + 1 / l := by
        rw [← sub_nonneg]
        have : l * B y ^ 2 + 1 / l - 2 * B y = (l * B y - 1) ^ 2 / l := by
          field_simp; ring
        rw [this]; positivity
      have := mul_le_mul_of_nonneg_left h2 (hk y)
      have e : k y / l = k y * (1 / l) := by ring
      rw [e]; nlinarith
    have hint : Integrable (fun y ↦ (l * (k y * B y ^ 2) + k y / l) / 2) :=
      ((hkB2.const_mul l).add (hki.div_const l)).div_const 2
    have := integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hk y) (hB y)) hint
      (ae_of_all _ hpt)
    rw [integral_div, integral_add (hkB2.const_mul l) (hki.div_const l), integral_const_mul,
      integral_div] at this
    linarith
  rcases hX0.lt_or_eq with hX | hX
  · rcases hJ0.lt_or_eq with hJ | hJ
    · have := key (X / J) (div_pos hX hJ)
      rw [div_mul_cancel₀ _ hJ.ne', div_div_eq_mul_div] at this
      have h3 : X ≤ W * J / X := by linarith
      rw [le_div_iff₀ hX] at h3
      nlinarith
    · exfalso
      have hW1 := key (W / X + 1) (by positivity)
      rw [← hJ, mul_zero, zero_add] at hW1
      have : W / (W / X + 1) < 2 * X := by
        rw [div_lt_iff₀ (by positivity)]
        have : W = W / X * X := by field_simp
        nlinarith
      linarith
  · rw [← hX]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg hW0 hJ0

/-- Pointwise Carleson envelope of the low-pass Hilbert multiplier (from
    `carleson_hilbert_and_smooth_truncation` and Cauchy--Schwarz). -/
lemma k14e_pointwise (Φ : ℝ → ℂ) (hΦ : smoothCompact Φ (Ioo (-8) 8)) :
    ∃ K > 0, ∀ (a : SchwartzMap ℝ ℂ) (s τ x : ℝ), 0 < s →
      ‖multiplier1 (lowHilbertSymbol Φ s τ) a x‖ ^ 2 ≤
        ∫ y, K * ((carleson1 a y).toReal) ^ 2 * (1 / (s * (1 + |x - y| / s) ^ 10)) := by
  obtain ⟨hΦd, hc, -⟩ := hΦ
  have hΦc : Continuous Φ := by simpa using (hΦd 0).continuous
  set ΦS : SchwartzMap ℝ ℂ := hc.toSchwartzMap (contDiff_infty.mpr hΦd)
  set ψS : SchwartzMap ℝ ℂ := 𝓕⁻ ΦS
  have hψ : (ψS : ℝ → ℂ) = 𝓕⁻ Φ := SchwartzMap.fourierInv_coe ΦS
  have hK1 : ∀ η, ∫ u, ψS u * character (-u * η) = Φ η := by
    intro η
    have hi : Integrable (𝓕 Φ) := by
      have : ((𝓕 ΦS : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 (ΦS : ℝ → ℂ) := SchwartzMap.fourier_coe ΦS
      rw [show (ΦS : ℝ → ℂ) = Φ from rfl] at this
      rw [← this]; exact (𝓕 ΦS).integrable
    have h := congrFun (hΦc.fourier_fourierInv_eq ΦS.integrable hi) η
    rw [← hψ, ← l10_fourier1_eq] at h
    exact h
  set A : ℝ := 2 ^ 10 * (Finset.Iic (10, 0)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) ψS
  have hdec : ∀ u, ‖ψS u‖ ≤ A * (1 / (1 + |u|) ^ 10) := by
    intro u
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (10, 0)) (k := 10) (n := 0)
      le_rfl le_rfl ψS u
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hpos : 0 < (1 + |u|) ^ 10 := by positivity
    rw [mul_one_div, le_div_iff₀ hpos, mul_comm]
    exact h
  have hA : 0 ≤ A := by
    have h0 := hdec 0
    simp only [abs_zero, add_zero, one_pow, div_one, mul_one] at h0
    exact (norm_nonneg _).trans h0
  set Wc : ℝ := ∫ v : ℝ, 1 / (1 + |v|) ^ 10
  have hWc : 0 ≤ Wc := integral_nonneg fun v => by positivity
  obtain ⟨Cc, -, hcarl⟩ := k14e_carl_L2
  refine ⟨(A + 1) ^ 2 * (Wc + 1), by positivity, fun a s τ x hs => ?_⟩
  set B : ℝ → ℝ := fun y ↦ (carleson1 a y).toReal
  set w : ℝ → ℝ := fun y ↦ 1 / (s * (1 + |x - y| / s) ^ 10)
  set H : ℝ → ℂ := fun z => multiplier1 (hilbertSymbol τ) a z
  have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
  obtain ⟨hwi, hwint⟩ := k14e_wx_int s x hs
  have hwb : ∀ y, w y ≤ 1 / s := fun y => by
    have h1 : 1 ≤ (1 + |x - y| / s) ^ 10 := one_le_pow₀ (by have h : 0 ≤ |x - y| / s := (by positivity); linarith)
    apply one_div_le_one_div_of_le hs
    nlinarith
  have hwc : Continuous w := by
    apply Continuous.div continuous_const (by fun_prop)
    intro y; positivity
  have hB2 : Integrable (fun y ↦ B y ^ 2) := (hcarl a).1
  have hwB2 : Integrable (fun y ↦ w y * B y ^ 2) := by
    refine (hB2.bdd_mul (c := 1 / s) hwc.aestronglyMeasurable (ae_of_all _ fun y => ?_))
    rw [Real.norm_of_nonneg (hw0 y)]; exact hwb y
  have hHB : ∀ᵐ y, ‖H y‖ ≤ B y := by
    filter_upwards [k14e_carl_fin a] with y hy
    have : ENNReal.ofReal ‖H y‖ ≤ carleson1 a y :=
      le_iSup (fun t : ℝ => ENNReal.ofReal ‖multiplier1 (hilbertSymbol t) a y‖) τ
    exact (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp this
  have hlow := Hunt.h12_low_eq a Φ ψS ψS.continuous ψS.integrable hK1 s τ x hs
  -- step 1: the norm bound
  have hstep : ‖multiplier1 (lowHilbertSymbol Φ s τ) a x‖ ≤ ∫ y, (A * w y) * B y := by
    rw [hlow]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_sub_left_eq_self _ volume x]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) ?_ ?_
    · refine (hwB2.const_mul (A / 2)).add ((hwi.const_mul (A / 2))) |>.mono' ?_ ?_
      · exact ((hwc.const_mul A).aestronglyMeasurable.mul
          (k14e_carl_meas a).ennreal_toReal.aestronglyMeasurable)
      · refine ae_of_all _ fun y => ?_
        have hB0 : 0 ≤ B y := ENNReal.toReal_nonneg
        rw [Real.norm_of_nonneg (by have := hw0 y; positivity)]
        have : B y ≤ (B y ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (B y - 1)]
        have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hA (hw0 y))
        calc _ ≤ _ := h2
          _ = _ := by simp only [Pi.add_apply]; ring
    · filter_upwards [hHB] with y hy
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
        norm_character, mul_one, sub_sub_cancel]
      have hd : ‖ψS ((x - y) / s)‖ ≤ A * (1 / (1 + |x - y| / s) ^ 10) := by
        have := hdec ((x - y) / s); rwa [abs_div, abs_of_pos hs] at this
      have hwy : s⁻¹ * (A * (1 / (1 + |x - y| / s) ^ 10)) = A * w y := by
        simp only [w]; field_simp
      calc s⁻¹ * ‖ψS ((x - y) / s)‖ * ‖H y‖
          ≤ s⁻¹ * (A * (1 / (1 + |x - y| / s) ^ 10)) * B y := by
            gcongr
      _ = A * w y * B y := by rw [hwy]
  -- step 2: Cauchy--Schwarz
  have hcs := k14e_cs (fun y => A * w y) B (fun y => mul_nonneg hA (hw0 y))
    (fun y => ENNReal.toReal_nonneg) (hwi.const_mul A)
    (by simpa [mul_assoc] using hwB2.const_mul A)
  have hX0 : 0 ≤ ∫ y, (A * w y) * B y :=
    integral_nonneg fun y => mul_nonneg (mul_nonneg hA (hw0 y)) ENNReal.toReal_nonneg
  calc ‖multiplier1 (lowHilbertSymbol Φ s τ) a x‖ ^ 2 ≤ (∫ y, (A * w y) * B y) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hstep 2
    _ ≤ (∫ y, A * w y) * ∫ y, A * w y * B y ^ 2 := hcs
    _ = (A * Wc) * (A * ∫ y, w y * B y ^ 2) := by
        rw [integral_const_mul, hwint]
        congr 1
        rw [← integral_const_mul]; congr 1; funext y; ring
    _ ≤ ((A + 1) ^ 2 * (Wc + 1)) * ∫ y, w y * B y ^ 2 := by
        have hI : 0 ≤ ∫ y, w y * B y ^ 2 := integral_nonneg fun y => mul_nonneg (hw0 y) (sq_nonneg _)
        have : A * Wc * A ≤ (A + 1) ^ 2 * (Wc + 1) := by nlinarith
        nlinarith
    _ = ∫ y, (A + 1) ^ 2 * (Wc + 1) * B y ^ 2 * w y := by
        rw [← integral_const_mul]; congr 1; funext y; ring

/-- The `L²` Carleson bound for Schwartz inputs in lintegral form. -/
lemma s04c_carl_lint : ∃ C > 0, ∀ a : SchwartzMap ℝ ℂ,
    ∫⁻ y, carleson1 a y ^ 2 ≤ ENNReal.ofReal C * ∫⁻ y, ‖a y‖ₑ ^ 2 := by
  obtain ⟨C, hC, hB⟩ := Hunt.carleson_bound_holds 2 (by norm_num)
  refine ⟨C ^ 2, by positivity, fun a => ?_⟩
  have h1 := hB a
  unfold nonnegativeLpNorm at h1
  rw [ENNReal.ofReal_ofNat] at h1
  have hsq := Maximal.m03_sq_eLpNorm (μ := volume) (f := (a : ℝ → ℂ))
    a.continuous.aestronglyMeasurable
  have h2 : (∫⁻ y, carleson1 a y ^ (2:ℝ)) =
      ((∫⁻ y, carleson1 a y ^ (2:ℝ)) ^ (1/(2:ℝ))) ^ (2:ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  have h3 : ∫⁻ y, carleson1 a y ^ (2:ℝ) ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ y, ‖a y‖ₑ ^ (2:ℝ) := by
    rw [h2]
    calc _ ≤ (ENNReal.ofReal C * eLpNorm a 2 volume) ^ (2:ℝ) :=
          ENNReal.rpow_le_rpow h1 (by norm_num)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq,
          ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num), Real.rpow_two]
  simpa only [ENNReal.rpow_two] using h3

/-- `∫⁻ ‖G‖² = ‖G‖²` for `G ∈ L²(ℝ)`. -/
lemma s04c_Lp_sq (G : Lp ℂ 2 (volume : Measure ℝ)) : ‖G‖ ^ 2 = ∫ z, ‖G z‖ ^ 2 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) G
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  rw [h]; norm_cast

lemma s04c_Lp_lintegral (G : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ z, ‖G z‖ₑ ^ 2 = ENNReal.ofReal (‖G‖ ^ 2) := by
  have h' := s04c_Lp_sq G
  have hi : Integrable (fun z ↦ ‖G z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
  rw [h', ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z ↦ by positivity)]
  refine lintegral_congr fun z ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The `L²` multiplier operator on `Lp`. -/
def s04cL (m : ℝ → ℂ) (F : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm (asL2R (fun ξ ↦ m ξ * (Lp.fourierTransformₗᵢ ℝ ℂ F) ξ))

lemma s04c_mult_eq (m f : ℝ → ℂ) : multiplierL2R m f = s04cL m (asL2R f) := rfl

lemma s04c_mult_memLp (m : ℝ → ℂ) (hm : Measurable m) (hm1 : ∀ ζ, ‖m ζ‖ ≤ 1)
    (H : Lp ℂ 2 (volume : Measure ℝ)) : MemLp (fun ξ ↦ m ξ * H ξ) 2 volume := by
  refine MemLp.of_le (Lp.memLp H) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable H)) ?_
  refine Eventually.of_forall fun ξ ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm1 ξ)

/-- Plancherel: the multiplier is an `L²` contraction on differences. -/
lemma s04c_L_sub (m : ℝ → ℂ) (hm : Measurable m) (hm1 : ∀ ζ, ‖m ζ‖ ≤ 1)
    (F G : Lp ℂ 2 (volume : Measure ℝ)) : ‖s04cL m F - s04cL m G‖ ≤ ‖F - G‖ := by
  set u := Lp.fourierTransformₗᵢ ℝ ℂ F
  set v := Lp.fourierTransformₗᵢ ℝ ℂ G
  have hu := s04c_mult_memLp m hm hm1 u
  have hv := s04c_mult_memLp m hm hm1 v
  have e1 : s04cL m F - s04cL m G = (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hu.toLp _ - hv.toLp _) := by
    unfold s04cL
    rw [w08_asL2R_of _ hu, w08_asL2R_of _ hv, map_sub]
  have e2 : ‖F - G‖ = ‖u - v‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rw [e1, LinearIsometryEquiv.norm_map, e2]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (hu.toLp _) (hv.toLp _), Lp.coeFn_sub u v, hu.coeFn_toLp,
    hv.coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, ← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm1 x)

lemma s04c_asL2R_schwartz (a : SchwartzMap ℝ ℂ) : asL2R (a : ℝ → ℂ) = a.toLp 2 := by
  rw [w08_asL2R_of _ (a.memLp 2)]
  rfl

/-- On Schwartz functions the `L²` multiplier agrees a.e. with `multiplier1`. -/
lemma s04c_schwartz_eq (m : ℝ → ℂ) (hm : Measurable m) (hm1 : ∀ ζ, ‖m ζ‖ ≤ 1)
    (a : SchwartzMap ℝ ℂ) :
    (multiplierL2R m a : ℝ → ℂ) =ᵐ[volume] multiplier1 m a := by
  set MF : ℝ → ℂ := fun ξ ↦ m ξ * 𝓕 (a : ℝ → ℂ) ξ with hMFdef
  have h1 : (Lp.fourierTransformₗᵢ ℝ ℂ (asL2R (a : ℝ → ℂ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (a : ℝ → ℂ) := by
    rw [s04c_asL2R_schwartz]
    have := SchwartzMap.toLp_fourier_eq (E := ℝ) (F := ℂ) a
    change (Lp.fourierTransformₗᵢ ℝ ℂ (a.toLp 2)) = _ at this
    rw [this]
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 a) 2 volume] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have hFi : Integrable (𝓕 (a : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 a).integrable
  have hMF1 : Integrable MF :=
    hFi.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hm1)
  have hMF2 : MemLp MF 2 := by
    have h2 : MemLp (𝓕 (a : ℝ → ℂ)) 2 := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 a).memLp 2
    refine h2.of_le (f := MF) (hm.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [MF, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm1 v)
  have hae : (fun ξ ↦ m ξ * (Lp.fourierTransformₗᵢ ℝ ℂ (asL2R (a : ℝ → ℂ)) : ℝ → ℂ) ξ)
      =ᵐ[volume] MF := by
    filter_upwards [h1] with ξ hξ; rw [hξ]
  have hasL2 : asL2R (fun ξ ↦ m ξ * (Lp.fourierTransformₗᵢ ℝ ℂ (asL2R (a : ℝ → ℂ)) :
      ℝ → ℂ) ξ) = hMF2.toLp MF := by
    rw [w08_asL2R_of _ (hMF2.ae_eq hae.symm)]
    exact MemLp.toLp_congr _ _ hae
  have hL := w08_L2inv_ae MF hMF1 hMF2
  have hL' : (multiplierL2R m a : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ MF := by
    unfold multiplierL2R; rw [hasL2]; exact hL
  filter_upwards [hL'] with x hx
  rw [hx]
  unfold multiplier1
  rw [l10_inverse1_eq, l10_fourier1_eq]

/-- The Carleson input `S04CarlesonInput` of the untruncated four-family removal. -/
theorem s04_carleson_input : S04CarlesonInput := by
  obtain ⟨C, hC, hcarl⟩ := s04c_carl_lint
  refine ⟨C, hC, fun a ha => ?_⟩
  set A : Lp ℂ 2 (volume : Measure ℝ) := ha.toLp a with hAdef
  -- Schwartz approximants
  have hdense := (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top)
  rw [Metric.denseRange_iff] at hdense
  have hex : ∀ n : ℕ, ∃ f : SchwartzMap ℝ ℂ, dist A (f.toLp 2 volume) < (1/2 : ℝ) ^ n := by
    intro n
    obtain ⟨f, hf⟩ := hdense A ((1/2 : ℝ) ^ n) (by positivity)
    exact ⟨f, by simpa using hf⟩
  choose f hf using hex
  have hfA : ∀ n, ‖(f n).toLp 2 volume - A‖ < (1/2 : ℝ) ^ n := by
    intro n; rw [← dist_eq_norm, dist_comm]; exact hf n
  -- the majorant
  set c : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ carleson1 (f n) x with hcdef
  have hcm : ∀ n, Measurable (c n) := fun n ↦ k14e_carl_meas (f n)
  set Lb : ℝ → ℝ≥0∞ := fun x ↦ liminf (fun n ↦ c n x) atTop with hLbdef
  have hLbm : Measurable Lb := Measurable.liminf hcm
  have hmono : Monotone (fun y : ℝ≥0∞ ↦ y ^ 2) := by
    intro y z h; dsimp only; gcongr
  have hsqlim : ∀ x, Lb x ^ 2 = liminf (fun n ↦ c n x ^ 2) atTop := by
    intro x
    exact hmono.map_liminf_of_continuousAt (fun n ↦ c n x)
      (ENNReal.continuous_pow 2).continuousAt
  -- norms of approximants converge
  have hconv : Tendsto (fun n ↦ (f n).toLp 2 volume) atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hfA n).le) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlint_f : ∀ n, ∫⁻ y, ‖(f n) y‖ₑ ^ 2 = ENNReal.ofReal (‖(f n).toLp 2 volume‖ ^ 2) := by
    intro n
    rw [← s04c_Lp_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (f n) 2 volume] with x hx
    rw [hx]
  have hlimR : Tendsto (fun n ↦ ENNReal.ofReal C * ∫⁻ y, ‖(f n) y‖ₑ ^ 2) atTop
      (𝓝 (ENNReal.ofReal C * ENNReal.ofReal (‖A‖ ^ 2))) := by
    simp_rw [hlint_f]
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact ENNReal.tendsto_ofReal ((hconv.norm).pow 2)
  have hFatou : ∫⁻ x, Lb x ^ 2 ≤ ENNReal.ofReal C * ENNReal.ofReal (‖A‖ ^ 2) := by
    simp_rw [hsqlim]
    calc ∫⁻ x, liminf (fun n ↦ c n x ^ 2) atTop
        ≤ liminf (fun n ↦ ∫⁻ x, c n x ^ 2) atTop :=
          lintegral_liminf_le' fun n ↦ ((hcm n).pow_const 2).aemeasurable
      _ ≤ liminf (fun n ↦ ENNReal.ofReal C * ∫⁻ y, ‖(f n) y‖ₑ ^ 2) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n ↦ hcarl (f n))
      _ = _ := hlimR.liminf_eq
  have hfin : ∫⁻ x, Lb x ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hFatou
  have hLbfin : ∀ᵐ x ∂volume, Lb x < ∞ := by
    filter_upwards [ae_lt_top' (hLbm.pow_const 2).aemeasurable hfin] with x hx
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h] at hx
    simp at hx
  have hl2 : l2Sq a = ‖A‖ ^ 2 := by
    rw [s04c_Lp_sq]
    unfold l2Sq
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx]
  have hBsq : (fun x ↦ (Lb x).toReal ^ 2) = fun x ↦ (Lb x ^ 2).toReal := by
    funext x; rw [ENNReal.toReal_pow]
  have hsqm : AEMeasurable (fun x ↦ Lb x ^ 2) := (hLbm.pow_const 2).aemeasurable
  refine ⟨fun x ↦ (Lb x).toReal, hLbm.ennreal_toReal, fun x ↦ ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · rw [hBsq]; exact integrable_toReal_of_lintegral_ne_top hsqm hfin
  · rw [hBsq, integral_toReal hsqm (ae_lt_top' hsqm hfin), hl2]
    calc (∫⁻ x, Lb x ^ 2).toReal ≤ (ENNReal.ofReal C * ENNReal.ofReal (‖A‖ ^ 2)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            hFatou
      _ = C * ‖A‖ ^ 2 := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_ofReal (by positivity)]
  · intro τ
    set m := hilbertSymbol τ
    have hm : Measurable m := Hunt.h12_hilbert_meas τ
    have hm1 : ∀ ξ, ‖m ξ‖ ≤ 1 := Hunt.h12_norm_hilbert τ
    have hasA : asL2R a = A := w08_asL2R_of a ha
    set g : ℕ → Lp ℂ 2 (volume : Measure ℝ) :=
      fun n ↦ multiplierL2R m (f n) - multiplierL2R m a with hgdef
    have hg : ∀ n, ‖g n‖ ≤ (1/2 : ℝ) ^ n := by
      intro n
      simp only [g, s04c_mult_eq, s04c_asL2R_schwartz, hasA]
      exact (s04c_L_sub m hm hm1 _ _).trans (hfA n).le
    have hsum : ∫⁻ x, ∑' n, ‖g n x‖ₑ ^ 2 ≠ ∞ := by
      rw [lintegral_tsum fun n ↦ ((Lp.stronglyMeasurable (g n)).measurable.enorm.pow_const
        2).aemeasurable]
      simp_rw [s04c_Lp_lintegral]
      have hle : ∀ n, ENNReal.ofReal (‖g n‖ ^ 2) ≤ ENNReal.ofReal ((1/4 : ℝ) ^ n) := by
        intro n
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖g n‖ ^ 2 ≤ ((1/2 : ℝ) ^ n) ^ 2 := by gcongr; exact hg n
          _ = (1/4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    have hsm : AEMeasurable (fun x ↦ ∑' n, ‖g n x‖ₑ ^ 2) :=
      (Measurable.tsum fun n ↦
        (Lp.stronglyMeasurable (g n)).measurable.enorm.pow_const 2).aemeasurable
    have hgsub : ∀ᵐ x ∂volume, ∀ n, g n x = multiplierL2R m (f n) x - multiplierL2R m a x := by
      rw [ae_all_iff]; intro n
      filter_upwards [Lp.coeFn_sub (multiplierL2R m (f n)) (multiplierL2R m a)] with x hx
      rw [hgdef]; simp only; rw [hx, Pi.sub_apply]
    have hsch : ∀ᵐ x ∂volume, ∀ n, multiplierL2R m (f n) x = multiplier1 m (f n) x := by
      rw [ae_all_iff]; intro n
      exact s04c_schwartz_eq m hm hm1 (f n)
    filter_upwards [ae_lt_top' hsm hsum, hgsub, hsch, hLbfin] with x hx1 hx2 hx3 hx4
    have t1 : Tendsto (fun n ↦ ‖g n x‖ₑ ^ 2) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx1.ne
    have t2 : Tendsto (fun n ↦ ‖g n x‖ₑ) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := ((2:ℕ) : ℝ)⁻¹)).tendsto 0).comp t1
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
      exact this.congr (fun n ↦ ENNReal.pow_rpow_inv_natCast two_ne_zero _)
    have t3 : Tendsto (fun n ↦ multiplierL2R m (f n) x) atTop (𝓝 (multiplierL2R m a x)) := by
      rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_enorm_tendsto_zero]
      simpa only [hx2] using t2
    have t4 : Tendsto (fun n ↦ ENNReal.ofReal ‖multiplierL2R m (f n) x‖) atTop
        (𝓝 (ENNReal.ofReal ‖multiplierL2R m a x‖)) :=
      ENNReal.tendsto_ofReal t3.norm
    have hle : ENNReal.ofReal ‖multiplierL2R m a x‖ ≤ Lb x := by
      rw [← t4.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      rw [hx3 n]
      exact le_iSup (fun τ : ℝ ↦ ENNReal.ofReal ‖multiplier1 (hilbertSymbol τ) (f n) x‖) τ
    calc ‖multiplierL2R m a x‖ = (ENNReal.ofReal ‖multiplierL2R m a x‖).toReal :=
          (ENNReal.toReal_ofReal (norm_nonneg _)).symm
      _ ≤ (Lb x).toReal := ENNReal.toReal_mono hx4.ne hle

lemma k14g_center_dilate3 (ω : Cell) : ω.center ∈ ω.dilate 3 := by
  simp only [Cell.dilate, mem_Ico]
  have : 0 < ω.length := pow2_pos _
  constructor <;> linarith

lemma k14g_part2 : ∀ (σ c : ℝ) (γ : ℝ → ℝ) (p : Tile) (N Nq : ℝ),
      OrientedCurve σ γ → ValidTileS σ c p → N ∈ p.omega.set → Nq ∈ p.omega.dilate 3 →
      p.I.length * |γ N - γ Nq| ≤ 20 ∧ p.I.length * |γ Nq - γ p.omega.center| ≤ 15 := by
  intro σ c γ p N Nq hγ hp hN hNq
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
  have hl1 := (hsub hlmem).1
  have hl4 := (hsub hlmem).2
  have hN' := hN
  simp only [Cell.set, mem_Ico] at hN'
  have hNq' := hNq
  simp only [Cell.dilate, Cell.center, mem_Ico] at hNq'
  have hNI : N ∈ Icc (1/2 : ℝ) 5 := ⟨by linarith [hN'.1], by linarith [hN'.2]⟩
  have hNqI : Nq ∈ Icc (1/2 : ℝ) 5 := ⟨by linarith [hNq'.1], by linarith [hNq'.2]⟩
  have hcI : p.omega.center ∈ Icc (1/2 : ℝ) 5 := by
    simp only [Cell.center]; constructor <;> linarith
  have l1 := k08_lip σ γ hγ Nq N hNqI hNI
  have l2 := k08_lip σ γ hγ p.omega.center Nq hcI hNqI
  have d1 : |N - Nq| ≤ 2 * p.omega.length := by
    rw [abs_le]; constructor <;> linarith [hN'.1, hN'.2, hNq'.1, hNq'.2]
  have d2 : |Nq - p.omega.center| ≤ 3 * p.omega.length / 2 := by
    simp only [Cell.center]; rw [abs_le]; constructor <;> linarith [hNq'.1, hNq'.2]
  constructor
  · calc p.I.length * |γ N - γ Nq| ≤ p.I.length * (10 * (2 * p.omega.length)) := by
          gcongr; linarith
      _ = 20 * (p.I.length * p.omega.length) := by ring
      _ = 20 := by rw [hsL]; ring
  · calc p.I.length * |γ Nq - γ p.omega.center| ≤ p.I.length * (10 * (3 * p.omega.length / 2)) := by
          gcongr; linarith
      _ = 15 * (p.I.length * p.omega.length) := by ring
      _ = 15 := by rw [hsL]; ring

lemma k14g_pow_gap (a b : ℤ) (h : pow2 a < 420 * pow2 b) : a < b + 9 := by
  by_contra hc
  push Not at hc
  have : pow2 (b + 9) ≤ pow2 a := by
    unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) hc
  have e : pow2 (b + 9) = 512 * pow2 b := by
    unfold pow2; rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have := pow2_pos b
  linarith

/-- The cell-summation step of the fixed-frequency Bernstein envelope, abstracted from the
    envelope. -/
lemma k14g_toB (P : Finset Tile) (G : Tile → ℝ → ℝ) (C₀ L : ℝ) (r : Fin 3)
    (V : Tile → ℝ → ℝ → ℝ) (hG0 : ∀ p y, 0 ≤ G p y) (hGi : ∀ p, Integrable (G p))
    (hGpt : ∀ p ∈ P, ∀ x : ℝ, ∀ ξ ∈ p.omega.dilate 3 ∩ Icc 1 4,
      V p x ξ ≤ ∫ y, G p y * (1 / (p.I.length * (1 + |x - y| / p.I.length)^10)))
    (hGsum : (∑ p ∈ P, ∫ y, G p y) ≤ C₀ * L) :
    ∃ B : Cell → Tile → ℝ,
      (∀ I p, 0 ≤ B I p) ∧
      (∀ p ∈ P, ∀ I : Cell, I.k = p.I.k → I.grid = r →
        ∀ x ∈ I.set, ∀ ξ ∈ p.omega.dilate 3 ∩ Icc 1 4, V p x ξ ≤ B I p) ∧
      ∀ S : Finset (Cell × Tile),
        (∀ z ∈ S, z.2 ∈ P ∧ z.1.k = z.2.I.k ∧ z.1.grid = r) →
        (∑ z ∈ S, z.1.length*B z.1 z.2) ≤ (2^10 * (4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2) * C₀) * L := by
  set K : ℝ := 4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1)^2 with hK
  have hsum : Summable (fun n : ℤ ↦ 1 / (|(n:ℝ)| + 1)^2) := w04c_b09_summable_int
  have hK1 : 4 ≤ K := by
    have := hsum.sum_le_tsum {0} (fun _ _ ↦ by positivity)
    simp only [Finset.sum_singleton, Int.cast_zero, abs_zero, zero_add, one_pow, div_one] at this
    rw [hK]; linarith
  set W : Cell → ℝ → ℝ := fun I y ↦ 2^10 / (I.length * (1 + |I.center - y| / I.length)^10)
    with hW
  have hWint : ∀ p I, Integrable (fun y ↦ G p y * W I y) := fun p I ↦
    r08_bdd_int (hGi p) (r08_weight_cont _ _ _ (r08_length_pos I))
      (r08_weight_bdd _ _ _ (r08_length_pos I) (by norm_num))
  refine ⟨fun I p ↦ ∫ y, G p y * W I y, fun I p ↦ ?_, ?_, ?_⟩
  · exact integral_nonneg fun y ↦ mul_nonneg (hG0 p y)
      (r08_weight_bdd _ _ _ (r08_length_pos I) (by norm_num) y).1
  · intro p hp I hk hr x hx ξ hξ
    have hlen : I.length = p.I.length := by simp [Cell.length, hk]
    refine (hGpt p hp x ξ hξ).trans ?_
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun y ↦ mul_nonneg (hG0 p y)
        (by have := r08_length_pos p.I; positivity)
    · exact hWint p I
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      apply mul_le_mul_of_nonneg_left _ (hG0 p y)
      simp only [hW]
      rw [← hlen]
      exact r08_weight_le (r08_length_pos I) (r08_center I hx)
  · intro S hS
    set V : Cell → ℝ → ℝ := fun I y ↦ 2^10 / (1 + |I.center - y| / I.length)^10 with hV
    have hstep1 : ∀ z ∈ S, z.1.length * (∫ y, G z.2 y * W z.1 y) = ∫ y, G z.2 y * V z.1 y := by
      intro z _
      rw [← integral_const_mul]
      congr 1; ext y
      have h0 := r08_length_pos z.1
      have h1 : 0 < (1 + |z.1.center - y| / z.1.length)^10 := by positivity
      simp only [hW, hV]
      field_simp
    rw [Finset.sum_congr rfl hstep1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := P) (fun z hz ↦ (hS z hz).1)]
    have hfib : ∀ p ∈ P, (∑ z ∈ S with z.2 = p, ∫ y, G z.2 y * V z.1 y) ≤
        2^10 * K * ∫ y, G p y := by
      intro p _
      set T := S.filter (fun z ↦ z.2 = p) with hTdef
      have hVint : ∀ z : Cell × Tile, Integrable (fun y ↦ G p y * V z.1 y) := by
        intro z
        have hcont : Continuous (fun y ↦ V z.1 y) := by
          simp only [hV]
          apply Continuous.div continuous_const (by fun_prop)
          intro y; have := r08_length_pos z.1; positivity
        refine r08_bdd_int (M := 2^10) (hGi p) hcont (fun y ↦ ⟨?_, ?_⟩)
        · simp only [hV]; have := r08_length_pos z.1; positivity
        · simp only [hV]
          have := r08_length_pos z.1
          have : 1 ≤ (1 + |z.1.center - y| / z.1.length)^10 :=
            one_le_pow₀ (by have : 0 ≤ |z.1.center - y| / z.1.length := by positivity
                            linarith)
          rw [div_le_iff₀ (by positivity)]; nlinarith
      calc (∑ z ∈ T, ∫ y, G z.2 y * V z.1 y) = ∑ z ∈ T, ∫ y, G p y * V z.1 y := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [(Finset.mem_filter.1 hz).2]
        _ = ∫ y, G p y * ∑ z ∈ T, V z.1 y := by
            rw [← integral_finsetSum _ (fun z _ ↦ hVint z)]
            congr 1; ext y; rw [Finset.mul_sum]
        _ ≤ ∫ y, G p y * (2^10 * K) := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun y ↦ mul_nonneg (hG0 p y)
                (Finset.sum_nonneg fun z _ ↦ by
                  simp only [hV]; have := r08_length_pos z.1; positivity)
            · exact (hGi p).mul_const _
            · refine Filter.Eventually.of_forall fun y ↦ ?_
              apply mul_le_mul_of_nonneg_left _ (hG0 p y)
              have hTk : ∀ z ∈ T, z.1.k = p.I.k ∧ z.1.grid = r := by
                intro z hz
                obtain ⟨hzS, hzp⟩ := Finset.mem_filter.1 hz
                obtain ⟨_, hk, hr⟩ := hS z hzS
                exact ⟨hzp ▸ hk, hr⟩
              have hinj : Set.InjOn Prod.fst (T : Set (Cell × Tile)) := by
                intro a ha b hb hab
                have ha2 := (Finset.mem_filter.1 ha).2
                have hb2 := (Finset.mem_filter.1 hb).2
                exact Prod.ext hab (ha2.trans hb2.symm)
              have hL := r08_lattice_sum T Prod.fst p.I.k r y hTk hinj
              have hrw : ∑ z ∈ T, V z.1 y =
                  2^10 * ∑ z ∈ T, 1 / (1 + |z.1.center - y| / pow2 p.I.k)^10 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro z hz
                have hlen : z.1.length = pow2 p.I.k := by
                  simp [Cell.length, (hTk z hz).1]
                simp only [hV, hlen]
                ring
              rw [hrw, ← hK] at *
              rw [hrw]
              nlinarith
        _ = 2^10 * K * ∫ y, G p y := by
            rw [integral_mul_const]; ring
    calc (∑ p ∈ P, ∑ z ∈ S with z.2 = p, ∫ y, G z.2 y * V z.1 y)
        ≤ ∑ p ∈ P, 2^10 * K * ∫ y, G p y := Finset.sum_le_sum hfib
      _ = 2^10 * K * ∑ p ∈ P, ∫ y, G p y := by rw [Finset.mul_sum]
      _ ≤ 2^10 * K * (C₀ * L) := by gcongr
      _ = 2^10 * K * C₀ * L := by ring
/-! ### The wider reproducing bump and the generalized localized coefficient -/

def k14gBump : ContDiffBump (0 : ℝ) := ⟨45, 46, by norm_num, by norm_num⟩

def k14gChi (u : ℝ) : ℂ := ((k14gBump : ℝ → ℝ) u : ℂ)

lemma k14g_chi_ne {u : ℝ} (h : k14gChi u ≠ 0) : |u| < 46 := by
  have h' : (k14gBump : ℝ → ℝ) u ≠ 0 := by
    intro h0; apply h; unfold k14gChi; rw [h0]; simp
  have hm : u ∈ Function.support (k14gBump : ℝ → ℝ) := h'
  rw [k14gBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
  exact hm

lemma k14g_chi_one (u : ℝ) (hu : |u| ≤ 45) : k14gChi u = 1 := by
  unfold k14gChi
  rw [k14gBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)]
  simp

lemma k14g_chi_norm (u : ℝ) : ‖k14gChi u‖ ≤ 1 := by
  unfold k14gChi
  rw [Complex.norm_real, Real.norm_of_nonneg (k14gBump.nonneg' u)]
  exact k14gBump.le_one

lemma k14g_smooth (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (s τ0 : ℝ) (hs : 0 < s) :
    ∃ b : SchwartzMap ℝ ℂ, ∀ η, b η = k14gChi (s * (η - τ0)) * k14eAhat f g η := by
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η : ℝ => k14gChi (s * (η - τ0))) := by
    unfold k14gChi
    exact Complex.ofRealCLM.contDiff.comp
      (k14gBump.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hcs : HasCompactSupport (fun η : ℝ => k14gChi (s * (η - τ0))) := by
    refine HasCompactSupport.intro (isCompact_closedBall τ0 (46 / s)) fun η hη => ?_
    by_contra hne
    apply hη
    rw [Metric.mem_closedBall, Real.dist_eq]
    have := k14g_chi_ne hne
    rw [abs_mul, abs_of_pos hs] at this
    rw [le_div_iff₀ hs]; linarith
  have hcs2 : HasCompactSupport (fun η : ℝ => k14gChi (s * (η - τ0)) * k14eAhat f g η) :=
    hcs.mul_right
  exact ⟨hcs2.toSchwartzMap (hχs.mul (k14e_ahat_smooth f g)), fun η => rfl⟩

def k14gB (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (s τ0 : ℝ) : SchwartzMap ℝ ℂ :=
  if hs : 0 < s then (k14g_smooth f g s τ0 hs).choose else 0

lemma k14g_B_apply (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (s τ0 : ℝ) (hs : 0 < s)
    (η : ℝ) : k14gB f g s τ0 η = k14gChi (s * (η - τ0)) * k14eAhat f g η := by
  unfold k14gB; simp only [hs, ↓reduceDIte]; exact (k14g_smooth f g s τ0 hs).choose_spec η

/-- The localized vertical packet coefficient centred at an arbitrary horizontal frequency. -/
def k14gAstar (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (s τ0 : ℝ) : SchwartzMap ℝ ℂ :=
  𝓕⁻ (k14gB f g s τ0)

lemma k14g_fourier_Astar (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (s τ0 : ℝ) :
    fourier1 (k14gAstar f g s τ0) = k14gB f g s τ0 := by
  unfold k14gAstar
  rw [l10_fourier1_eq, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

/-- Coefficient identity for a general bounded symbol supported at scale `s` near `τ0`. -/
lemma k14g_coeff (m : ℝ → ℂ) (hmm : Measurable m) (BΦ : ℝ) (hmb : ∀ ξ, ‖m ξ‖ ≤ BΦ)
    (f : SchwartzMap Plane ℂ) (g : SchwartzMap ℝ ℂ) (s τ0 : ℝ) (hs : 0 < s)
    (hsupp : ∀ ξ, m ξ ≠ 0 → |s * (ξ - τ0)| ≤ 45) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier m f (point x y)) g =
      multiplier1 m (k14gAstar f g s τ0) x := by
  have hBΦ0 : 0 ≤ BΦ := (norm_nonneg _).trans (hmb 0)
  have hR : multiplier1 m (k14gAstar f g s τ0) x =
      ∫ ξ, m ξ * k14eAhat f g ξ * character (x * ξ) := by
    show ∫ ξ, m ξ * fourier1 (k14gAstar f g s τ0) ξ * character (x * ξ) = _
    rw [k14g_fourier_Astar]
    congr 1; funext ξ
    rw [k14g_B_apply f g s τ0 hs, ← mul_assoc]
    by_cases h0 : m ξ = 0
    · simp [h0]
    · rw [k14g_chi_one _ (hsupp ξ h0), mul_one]
  rw [hR]
  unfold coeff
  simp_rw [o03_hm_eq]
  obtain ⟨Bf, hBf0, hBf⟩ := o03_fourier_bound f
  set F : ℝ → ℝ → ℂ := fun y ξ =>
    m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ) * conj (g y) with hFdef
  have hFm : Measurable (Function.uncurry F) := by
    have hc : Continuous (fun z : ℝ × ℝ => character (x * z.2)) :=
      continuous_character.comp (by fun_prop)
    have hg : Continuous (fun z : ℝ × ℝ => conj (g z.1)) :=
      Complex.continuous_conj.comp (g.continuous.comp continuous_fst)
    exact (((hmm.comp measurable_snd).mul (o03_G_cont f).measurable).mul hc.measurable).mul
      hg.measurable
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine Integrable.mono' ((o03_conj_int g).norm.mul_prod
      (integrable_inv_one_add_sq.const_mul (BΦ * Bf))) hFm.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry, F, norm_mul, norm_character, mul_one]
    have h1 := hmb z.2
    have h2 := hBf z.1 z.2
    have h3 := norm_nonneg (conj (g z.1))
    have h4 := norm_nonneg (fourier1 (fun v ↦ f (point v z.1)) z.2)
    calc ‖m z.2‖ * ‖fourier1 (fun v ↦ f (point v z.1)) z.2‖ * ‖conj (g z.1)‖
        ≤ BΦ * (Bf * (1 + z.2 ^ 2)⁻¹) * ‖conj (g z.1)‖ := by gcongr
      _ = ‖conj (g z.1)‖ * (BΦ * Bf * (1 + z.2 ^ 2)⁻¹) := by ring
  calc ∫ y, (∫ ξ, m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ)) * conj (g y)
      = ∫ y, ∫ ξ, F y ξ := by
        congr 1; funext y; rw [← integral_mul_const]
    _ = ∫ ξ, ∫ y, F y ξ := integral_integral_swap hFi
    _ = ∫ ξ, m ξ * k14eAhat f g ξ * character (x * ξ) := by
        congr 1; funext ξ
        unfold k14eAhat
        have e : ∀ y, F y ξ = (m ξ * character (x * ξ)) *
            (fourier1 (fun v ↦ f (point v y)) ξ * conj (g y)) := fun y => by
          simp only [F]; ring
        simp_rw [e]
        rw [integral_const_mul]; ring

/-! ### Multi-scale fixed-frequency Bessel inequality -/

lemma k14g_decay {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) {p : Tile} (hp : p ∈ P) (y : ℝ) :
    ‖φ p y‖ ≤ A * p.I.length ^ (-(1/2:ℝ)) * (1 + |y - p.I.center| / p.I.length) ^ (-40:ℤ) := by
  have h := (hP.2.2 p hp).1 0 (by norm_num) y
  rw [iteratedDeriv_zero] at h
  have hm : ‖modulation (-lowerCenterS σ c p) (φ p) y‖ = ‖φ p y‖ := by
    unfold modulation; rw [norm_mul, norm_character, one_mul]
  rw [hm] at h
  simpa using h

lemma k14g_act {A σ c : ℝ} {a : Fin 3} {γ : ℝ → ℝ} {P : Finset Tile}
    {φ : Tile → SchwartzMap ℝ ℂ} (hγ : OrientedCurve σ γ) (hP : GenPacketFamily A σ c a P φ)
    {p : Tile} (hp : p ∈ P) (η : ℝ) (hχ : k14gChi (p.I.length * (η - γ p.omega.center)) ≠ 0)
    (ζ : ℝ) (hζ : ζ ∈ p.lowerS σ c) :
    56 < p.I.length * (η - γ ζ) ∧ p.I.length * (η - γ ζ) < 20546 := by
  obtain ⟨-, hc, hc', -, hval, -, -⟩ := hP.1
  obtain ⟨h1, h2, -⟩ := k08_sep σ c γ p p.omega.center ζ hγ (hval p hp) hc hc'
    (k14g_center_dilate3 _) hζ
  have hd := k14g_chi_ne hχ
  set s := p.I.length with hsdef
  have hs : 0 < s := pow2_pos _
  have e1 : (c - 2) / 5 ≤ s * (γ p.omega.center - γ ζ) := by
    have := mul_le_mul_of_nonneg_left h1 hs.le
    rwa [show s * ((c - 2) / (5 * s)) = (c - 2) / 5 by field_simp] at this
  have e2 : s * (γ p.omega.center - γ ζ) ≤ 10 * (c + 2) := by
    have := mul_le_mul_of_nonneg_left h2 hs.le
    rwa [show s * (10 * (c + 2) / s) = 10 * (c + 2) by field_simp] at this
  obtain ⟨e3a, e3b⟩ := abs_lt.mp hd
  have key : s * (η - γ ζ) = s * (η - γ p.omega.center) + s * (γ p.omega.center - γ ζ) := by
    ring
  rw [key]; constructor <;> linarith

lemma k14g_scale {A σ c : ℝ} {a : Fin 3} {γ : ℝ → ℝ} {P : Finset Tile}
    {φ : Tile → SchwartzMap ℝ ℂ} (hγ : OrientedCurve σ γ) (hP : GenPacketFamily A σ c a P φ)
    {p q : Tile} (hp : p ∈ P) (hq : q ∈ P) (η : ℝ)
    (hχp : k14gChi (p.I.length * (η - γ p.omega.center)) ≠ 0)
    (hχq : k14gChi (q.I.length * (η - γ q.omega.center)) ≠ 0)
    (ζ : ℝ) (hζp : ζ ∈ p.lowerS σ c) (hζq : ζ ∈ q.lowerS σ c) : q.I.k ≤ p.I.k + 8 := by
  have h1 := k14g_act hγ hP hp η hχp ζ hζp
  have h2 := k14g_act hγ hP hq η hχq ζ hζq
  have hsp : 0 < p.I.length := pow2_pos _
  have hsq : 0 < q.I.length := pow2_pos _
  have hv : 0 < η - γ ζ := by
    by_contra hn; push Not at hn
    have : p.I.length * (η - γ ζ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsp.le hn
    linarith
  have : pow2 q.I.k < 420 * pow2 p.I.k := by
    show q.I.length < 420 * p.I.length
    by_contra hn; push Not at hn
    have := mul_le_mul_of_nonneg_right hn hv.le
    nlinarith
  have := k14g_pow_gap _ _ this
  omega

lemma k14g_inv_lip (σ : ℝ) (γ : ℝ → ℝ) (h : OrientedCurve σ γ) (x y : ℝ)
    (hx : x ∈ Icc (1/2 : ℝ) 5) (hy : y ∈ Icc (1/2 : ℝ) 5) : |y - x| ≤ 5 * |γ y - γ x| := by
  have hσabs : ∀ t : ℝ, |σ * t| = |t| := by
    intro t; rcases h.1 with rfl | rfl <;> simp
  rcases le_total x y with hxy | hxy
  · obtain ⟨h1, -⟩ := k08_mvt σ γ h x y hx hy hxy
    rw [← hσabs (γ y - γ x), abs_of_nonneg (by linarith : 0 ≤ y - x)]
    have := le_abs_self (σ * (γ y - γ x)); linarith
  · obtain ⟨h1, -⟩ := k08_mvt σ γ h y x hy hx hxy
    rw [abs_sub_comm, abs_sub_comm (γ y), ← hσabs (γ x - γ y),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    have := le_abs_self (σ * (γ x - γ y)); linarith

lemma k14g_window {A σ c : ℝ} {a : Fin 3} {γ : ℝ → ℝ} {P : Finset Tile}
    {φ : Tile → SchwartzMap ℝ ℂ} (hγ : OrientedCurve σ γ) (hP : GenPacketFamily A σ c a P φ)
    {p q : Tile} (hp : p ∈ P) (hq : q ∈ P) (η : ℝ)
    (hχp : k14gChi (p.I.length * (η - γ p.omega.center)) ≠ 0)
    (hχq : k14gChi (q.I.length * (η - γ q.omega.center)) ≠ 0) (hk : q.I.k ≤ p.I.k + 8) :
    q.omega.index - ⌊p.omega.center / pow2 (-q.I.k)⌋ ∈ Finset.Icc (-59112 : ℤ) 59112 := by
  obtain ⟨-, hc, hc', -, hval, -, -⟩ := hP.1
  obtain ⟨-, hkp, hgp, hsubp, -⟩ := hval p hp
  obtain ⟨-, hkq, hgq, hsubq, -⟩ := hval q hq
  have cen : ∀ ω : Cell, ω.grid = 0 → ω.set ⊆ Icc 1 4 →
      ω.center ∈ Icc (1/2 : ℝ) 5 ∧ ω.center = ω.length * (ω.index + 1/2) := by
    intro ω hg hs
    have hL : 0 < ω.length := pow2_pos _
    have hm : ω.center ∈ ω.set := by
      simp only [Cell.center, Cell.set, mem_Ico]; constructor <;> linarith
    have := hs hm
    refine ⟨⟨by linarith [this.1], by linarith [this.2]⟩, ?_⟩
    simp only [Cell.center, Cell.left, hg, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
      add_zero]
    ring
  obtain ⟨cpI, -⟩ := cen p.omega hgp hsubp
  obtain ⟨cqI, cqE⟩ := cen q.omega hgq hsubq
  have hLs : ∀ t : Tile, t.omega.k = -t.I.k → t.I.length * t.omega.length = 1 := by
    intro t ht; rw [Cell.length, Cell.length, ht]; unfold pow2
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))]
  have hLp := hLs p hkp
  have hLq := hLs q hkq
  have hLqpos : 0 < q.omega.length := pow2_pos _
  have hLppos : 0 < p.omega.length := pow2_pos _
  have close : ∀ t : Tile, t.I.length * t.omega.length = 1 → 0 < t.omega.length →
      k14gChi (t.I.length * (η - γ t.omega.center)) ≠ 0 →
      |η - γ t.omega.center| < 46 * t.omega.length := by
    intro t h1 h2 hχ
    have hd := k14g_chi_ne hχ
    have e : η - γ t.omega.center = t.omega.length * (t.I.length * (η - γ t.omega.center)) := by
      rw [← mul_assoc, mul_comm t.omega.length, h1, one_mul]
    rw [e, abs_mul, abs_of_pos h2, mul_comm 46]
    exact mul_lt_mul_of_pos_left hd h2
  have h256 : p.omega.length ≤ 256 * q.omega.length := by
    show pow2 p.omega.k ≤ 256 * pow2 q.omega.k
    rw [hkp, hkq]
    have : pow2 (-q.I.k + 8) = 256 * pow2 (-q.I.k) := by
      unfold pow2; rw [zpow_add₀ (by norm_num)]; norm_num; ring
    rw [← this]; unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hγc : |γ q.omega.center - γ p.omega.center| < 46 * 257 * q.omega.length := by
    have := close p hLp hLppos hχp
    have := close q hLq hLqpos hχq
    calc |γ q.omega.center - γ p.omega.center|
        ≤ |η - γ p.omega.center| + |η - γ q.omega.center| := by
          rw [show γ q.omega.center - γ p.omega.center =
            (η - γ p.omega.center) - (η - γ q.omega.center) by ring]
          exact abs_sub _ _
      _ < 46 * p.omega.length + 46 * q.omega.length := by linarith
      _ ≤ _ := by linarith
  have hω := k14g_inv_lip σ γ hγ p.omega.center q.omega.center cpI cqI
  have hdiff : |q.omega.center - p.omega.center| ≤ 59110 * q.omega.length := by linarith
  have hpow : pow2 (-q.I.k) = q.omega.length := by rw [← hkq]; rfl
  rw [hpow]
  have hpx : p.omega.center = (p.omega.center / q.omega.length) * q.omega.length := by
    field_simp
  rw [cqE, hpx] at hdiff
  have h2 : |((q.omega.index : ℝ) + 1/2) - p.omega.center / q.omega.length| ≤ 59110 := by
    have : q.omega.length * (↑q.omega.index + 1 / 2) -
        p.omega.center / q.omega.length * q.omega.length =
        q.omega.length * (((q.omega.index : ℝ) + 1/2) - p.omega.center / q.omega.length) := by
      ring
    rw [this, abs_mul, abs_of_pos hLqpos] at hdiff
    exact le_of_mul_le_mul_left (by linarith) hLqpos
  have f1 := Int.floor_le (p.omega.center / q.omega.length)
  have f2 := Int.lt_floor_add_one (p.omega.center / q.omega.length)
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have u1 : ((q.omega.index - ⌊p.omega.center / q.omega.length⌋ : ℤ) : ℝ) ≤ 59112 := by
    push_cast; linarith
  have u2 : (-59112 : ℝ) ≤ ((q.omega.index - ⌊p.omega.center / q.omega.length⌋ : ℤ) : ℝ) := by
    push_cast; linarith
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast u2, by exact_mod_cast u1⟩

lemma k14g_tile_inj {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) {p q : Tile} (hp : p ∈ P) (hq : q ∈ P) (hI : p.I = q.I)
    (hω : p.omega = q.omega) : p = q := by
  obtain ⟨-, -, -, -, hval, ⟨r, s, hrs⟩, -⟩ := hP.1
  obtain ⟨-, -, -, -, hco, h7, -⟩ := hval p hp
  obtain ⟨-, -, -, -, hco', h7', -⟩ := hval q hq
  obtain ⟨-, hcg, hb⟩ := hrs p hp
  obtain ⟨-, hcg', hb'⟩ := hrs q hq
  have hC : p.coarse = q.coarse := by
    have x1 := h7 (e05_center_mem_dilate p.omega)
    have x2 := h7' (e05_center_mem_dilate q.omega)
    rw [← hω] at x2
    have hck : p.coarse.k = q.coarse.k := by rw [hco, hco', hI]
    have e1 : p.coarse = Cell.mk p.coarse.k p.coarse.index s := e05_cell_ext _ _ rfl rfl hcg
    have e2 : q.coarse = Cell.mk p.coarse.k q.coarse.index s := e05_cell_ext _ _ hck.symm rfl hcg'
    rw [e1] at x1; rw [e2] at x2
    have := Cell.index_unique _ _ _ _ _ x1 x2
    exact e05_cell_ext _ _ hck this (hcg.trans hcg'.symm)
  exact e05_tile_ext _ _ hI hω hC (hb.trans hb'.symm)

lemma k14g_rp (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    s ^ (-(1/2:ℝ)) * t ^ (-(1/2:ℝ)) * s ≤ 1 := by
  have ht : 0 < t := hs.trans_le hst
  rw [Real.rpow_neg hs.le, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have ht' : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hle : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
  have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  have e : (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹ * s = Real.sqrt s / Real.sqrt t := by
    calc (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹ * s
        = (Real.sqrt s)⁻¹ * (Real.sqrt t)⁻¹ * (Real.sqrt s * Real.sqrt s) := by rw [hss]
      _ = Real.sqrt s / Real.sqrt t := by field_simp
  rw [e]; exact (div_le_one ht').mpr hle

lemma k14g_powcmp (X Y : ℝ) (hX : 1 ≤ X) (hY : 0 < Y) (hYX : Y ≤ 256 * X) :
    X ^ (-38:ℤ) ≤ 2 ^ 80 * (1 / Y ^ 10) := by
  have h1 : X ^ (-38:ℤ) ≤ 1 / X ^ 10 := by
    rw [zpow_neg, one_div]; apply inv_anti₀ (by positivity)
    exact_mod_cast pow_le_pow_right₀ hX (by norm_num : 10 ≤ 38)
  have h2 : 1 / X ^ 10 ≤ 2 ^ 80 * (1 / Y ^ 10) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc Y ^ 10 ≤ (256 * X) ^ 10 := pow_le_pow_left₀ hY.le hYX 10
      _ = 2 ^ 80 * X ^ 10 := by ring
  linarith

lemma k14g_corr {A σ c : ℝ} {a : Fin 3} {P : Finset Tile} {φ : Tile → SchwartzMap ℝ ℂ}
    (hP : GenPacketFamily A σ c a P φ) {p q : Tile} (hp : p ∈ P) (hq : q ∈ P)
    (hk : p.I.k ≤ q.I.k + 8) :
    ‖coeff (φ q) (φ p)‖ ≤
      A ^ 2 * e03K * 2 ^ 80 * (1 / (1 + |q.I.center - p.I.center| / pow2 q.I.k) ^ 10) := by
  have hA : 0 < A := hP.2.1
  have hK0 : 0 ≤ e03K := integral_nonneg fun z => by positivity
  have hsp : 0 < p.I.length := pow2_pos _
  have hsq : 0 < q.I.length := pow2_pos _
  have h256 : p.I.length ≤ 256 * q.I.length := by
    show pow2 p.I.k ≤ 256 * pow2 q.I.k
    have : pow2 (q.I.k + 8) = 256 * pow2 q.I.k := by
      unfold pow2; rw [zpow_add₀ (by norm_num)]; norm_num; ring
    rw [← this]; unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) hk
  have hbase : ‖coeff (φ q) (φ p)‖ ≤ ∫ y, ‖φ p y‖ * ‖φ q y‖ := by
    unfold coeff
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext y; rw [norm_mul, Complex.norm_conj, mul_comm]
  have hD0 : 0 ≤ |q.I.center - p.I.center| := abs_nonneg _
  have hY : 0 < 1 + |q.I.center - p.I.center| / pow2 q.I.k := by
    have := pow2_pos q.I.k; positivity
  rcases le_total q.I.length p.I.length with hle | hle
  · have h1 := e03_one_dim A q.I.center p.I.center q.I.length p.I.length hA hsq hle (φ q) (φ p)
      (k14g_decay hP hq) (k14g_decay hP hp)
    have hr := k14g_rp _ _ hsq hle
    have hX : 1 ≤ 1 + |q.I.center - p.I.center| / p.I.length := by
      have : 0 ≤ |q.I.center - p.I.center| / p.I.length := by positivity
      linarith
    have hc := k14g_powcmp _ _ hX hY (by
      show 1 + |q.I.center - p.I.center| / q.I.length ≤
        256 * (1 + |q.I.center - p.I.center| / p.I.length)
      have : |q.I.center - p.I.center| / q.I.length ≤
          256 * (|q.I.center - p.I.center| / p.I.length) := by
        rw [mul_div_assoc', div_le_div_iff₀ hsq hsp]
        nlinarith [mul_le_mul_of_nonneg_left h256 hD0]
      linarith)
    have hint : ∫ y, ‖φ p y‖ * ‖φ q y‖ = ∫ y, ‖φ q y‖ * ‖φ p y‖ := by
      congr 1; funext y; ring
    have hX0 : 0 ≤ A ^ 2 * e03K * (1 + |q.I.center - p.I.center| / p.I.length) ^ (-38:ℤ) :=
      mul_nonneg (mul_nonneg (by positivity) hK0) (zpow_nonneg (by linarith) _)
    calc ‖coeff (φ q) (φ p)‖ ≤ ∫ y, ‖φ q y‖ * ‖φ p y‖ := hint ▸ hbase
      _ ≤ _ := h1
      _ = A ^ 2 * e03K * (1 + |q.I.center - p.I.center| / p.I.length) ^ (-38:ℤ) *
            (q.I.length ^ (-(1/2:ℝ)) * p.I.length ^ (-(1/2:ℝ)) * q.I.length) := by ring
      _ ≤ A ^ 2 * e03K * (1 + |q.I.center - p.I.center| / p.I.length) ^ (-38:ℤ) * 1 :=
          mul_le_mul_of_nonneg_left hr hX0
      _ ≤ A ^ 2 * e03K * (2 ^ 80 * (1 / (1 + |q.I.center - p.I.center| / pow2 q.I.k) ^ 10)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity) hK0)
      _ = _ := by ring
  · have h1 := e03_one_dim A p.I.center q.I.center p.I.length q.I.length hA hsp hle (φ p) (φ q)
      (k14g_decay hP hp) (k14g_decay hP hq)
    have hr := k14g_rp _ _ hsp hle
    have hX : 1 ≤ 1 + |p.I.center - q.I.center| / q.I.length := by
      have : 0 ≤ |p.I.center - q.I.center| / q.I.length := by positivity
      linarith
    have hc := k14g_powcmp _ _ hX hY (by
      show 1 + |q.I.center - p.I.center| / q.I.length ≤
        256 * (1 + |p.I.center - q.I.center| / q.I.length)
      rw [abs_sub_comm]; linarith)
    have hX0 : 0 ≤ A ^ 2 * e03K * (1 + |p.I.center - q.I.center| / q.I.length) ^ (-38:ℤ) :=
      mul_nonneg (mul_nonneg (by positivity) hK0) (zpow_nonneg (by linarith) _)
    calc ‖coeff (φ q) (φ p)‖ ≤ ∫ y, ‖φ p y‖ * ‖φ q y‖ := hbase
      _ ≤ _ := h1
      _ = A ^ 2 * e03K * (1 + |p.I.center - q.I.center| / q.I.length) ^ (-38:ℤ) *
            (p.I.length ^ (-(1/2:ℝ)) * q.I.length ^ (-(1/2:ℝ)) * p.I.length) := by ring
      _ ≤ A ^ 2 * e03K * (1 + |p.I.center - q.I.center| / q.I.length) ^ (-38:ℤ) * 1 :=
          mul_le_mul_of_nonneg_left hr hX0
      _ ≤ A ^ 2 * e03K * (2 ^ 80 * (1 / (1 + |q.I.center - p.I.center| / pow2 q.I.k) ^ 10)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity) hK0)
      _ = _ := by ring

/-- Multi-scale fixed-frequency Bessel inequality for a generalized packet class. -/
lemma k14g_fixed_bessel (A : ℝ) : ∃ CB > 0, ∀ (σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ)
    (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ),
    OrientedCurve σ γ → GenPacketFamily A σ c a P φ → ∀ (η : ℝ) (h : ℝ → ℂ), MemLp h 2 volume →
    ∑ p ∈ P, ‖k14gChi (p.I.length * (η - γ p.omega.center))‖ ^ 2 * ‖coeff h (φ p)‖ ^ 2 ≤
      CB * ∫ y, ‖h y‖ ^ 2 := by
  set Z : ℝ := 4 * ∑' n : ℤ, 1 / (|(n:ℝ)| + 1) ^ 2 with hZdef
  have hZ : 0 ≤ Z := mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity)
  have hK0 : 0 ≤ e03K := integral_nonneg fun z => by positivity
  set M : ℝ := (17 * 118225 : ℝ) * (A ^ 2 * e03K * 2 ^ 80 * Z) with hMdef
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M + 1, by linarith, fun σ c a γ P φ hγ hP η h hh => ?_⟩
  obtain ⟨-, -, -, -, hval, ⟨r, s0, hrs⟩, -⟩ := hP.1
  set S := P.filter (fun p => k14gChi (p.I.length * (η - γ p.omega.center)) ≠ 0) with hSdef
  have hstep1 : ∑ p ∈ P, ‖k14gChi (p.I.length * (η - γ p.omega.center))‖ ^ 2 *
      ‖coeff h (φ p)‖ ^ 2 ≤ ∑ p ∈ S, ‖coeff h (φ p)‖ ^ 2 := by
    rw [hSdef, Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hc
    · have h1 : ‖k14gChi (p.I.length * (η - γ p.omega.center))‖ ^ 2 ≤ 1 := by
        have := k14g_chi_norm (p.I.length * (η - γ p.omega.center))
        nlinarith [norm_nonneg (k14gChi (p.I.length * (η - γ p.omega.center)))]
      nlinarith [sq_nonneg ‖coeff h (φ p)‖]
    · push Not at hc; rw [hc]; simp
  set v : Tile → Lp ℂ 2 (volume : Measure ℝ) := fun p => ((φ p).memLp 2 volume).toLp (φ p)
  have hin : ∀ p, inner ℂ (v p) (hh.toLp h) = coeff h (φ p) := fun p => Hunt.h02_inner_toLp _ _
  have hvv : ∀ p q, inner ℂ (v p) (v q) = coeff (φ q) (φ p) := fun p q =>
    Hunt.h02_inner_toLp _ _
  have hrow : ∀ p0 ∈ S, ∑ q ∈ S, ‖inner ℂ (v p0) (v q)‖ ≤ M := by
    intro p0 hp0S
    have hp0 : p0 ∈ P := (Finset.mem_filter.mp hp0S).1
    have hχ0 := (Finset.mem_filter.mp hp0S).2
    simp_rw [hvv]
    set T := S.filter (fun q => coeff (φ q) (φ p0) ≠ 0) with hTdef
    have hsplit : ∑ q ∈ S, ‖coeff (φ q) (φ p0)‖ = ∑ q ∈ T, ‖coeff (φ q) (φ p0)‖ := by
      rw [hTdef]
      refine (Finset.sum_filter_of_ne fun q _ hne => ?_).symm
      intro h0; apply hne; rw [h0, norm_zero]
    rw [hsplit]
    have hT : ∀ q ∈ T, q ∈ P ∧ q.I.k ≤ p0.I.k + 8 ∧ p0.I.k ≤ q.I.k + 8 ∧
        q.omega.index - ⌊p0.omega.center / pow2 (-q.I.k)⌋ ∈ Finset.Icc (-59112 : ℤ) 59112 := by
      intro q hqT
      have a1 := Finset.mem_filter.mp hqT
      have hq : q ∈ P := (Finset.mem_filter.mp a1.1).1
      have hχq := (Finset.mem_filter.mp a1.1).2
      have hnd : ¬ ∀ ζ, fourier1 (φ p0) ζ = 0 ∨ fourier1 (φ q) ζ = 0 := fun hd =>
        a1.2 (k14e_orth _ _ hd)
      push Not at hnd
      obtain ⟨ζ, h1, h2⟩ := hnd
      have hz1 : ζ ∈ p0.lowerS σ c := (hP.2.2 p0 hp0).2 (subset_tsupport _ h1)
      have hz2 : ζ ∈ q.lowerS σ c := (hP.2.2 q hq).2 (subset_tsupport _ h2)
      have hk1 := k14g_scale hγ hP hp0 hq η hχ0 hχq ζ hz1 hz2
      have hk2 := k14g_scale hγ hP hq hp0 η hχq hχ0 ζ hz2 hz1
      exact ⟨hq, hk1, hk2, k14g_window hγ hP hp0 hq η hχ0 hχq hk1⟩
    set g : Tile → ℤ × ℤ := fun q => (q.I.k, q.omega.index - ⌊p0.omega.center / pow2 (-q.I.k)⌋)
      with hg
    set Box := Finset.Icc (p0.I.k - 8) (p0.I.k + 8) ×ˢ Finset.Icc (-59112 : ℤ) 59112 with hBox
    have hmaps : ∀ q ∈ T, g q ∈ Box := by
      intro q hq
      obtain ⟨-, hk1, hk2, hw⟩ := hT q hq
      rw [Finset.mem_Icc] at hw
      simp only [hg, hBox, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hw⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ y ∈ Box, ∑ q ∈ T with g q = y, ‖coeff (φ q) (φ p0)‖ ≤
        A ^ 2 * e03K * 2 ^ 80 * Z := by
      intro y _
      have hFm : ∀ q ∈ T.filter (fun q => g q = y), q ∈ P ∧ p0.I.k ≤ q.I.k + 8 ∧ q.I.k = y.1 ∧
          q.omega.index = y.2 + ⌊p0.omega.center / pow2 (-y.1)⌋ := by
        intro q hq
        have a1 := Finset.mem_filter.mp hq
        obtain ⟨hqP, -, hk2, -⟩ := hT q a1.1
        have e := a1.2
        simp only [hg, Prod.ext_iff] at e
        obtain ⟨e1, e2⟩ := e
        refine ⟨hqP, hk2, e1, ?_⟩
        rw [← e1]; omega
      calc ∑ q ∈ T with g q = y, ‖coeff (φ q) (φ p0)‖
          ≤ ∑ q ∈ T with g q = y, A ^ 2 * e03K * 2 ^ 80 *
              (1 / (1 + |(Tile.I q).center - p0.I.center| / pow2 y.1) ^ 10) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hqP, hk2, e1, -⟩ := hFm q hq
            have := k14g_corr hP hp0 hqP hk2
            rwa [e1] at this
        _ = A ^ 2 * e03K * 2 ^ 80 * ∑ q ∈ T with g q = y,
              1 / (1 + |(Tile.I q).center - p0.I.center| / pow2 y.1) ^ 10 := by
            rw [Finset.mul_sum]
        _ ≤ A ^ 2 * e03K * 2 ^ 80 * Z := by
            gcongr
            refine r08_lattice_sum _ Tile.I y.1 r p0.I.center
              (fun q hq => ⟨(hFm q hq).2.2.1, (hrs q (hFm q hq).1).1⟩) ?_
            intro q hq q' hq' hI
            obtain ⟨hqP, -, e1, e2⟩ := hFm q hq
            obtain ⟨hqP', -, e1', e2'⟩ := hFm q' hq'
            obtain ⟨-, hkq, hgq, -⟩ := hval q hqP
            obtain ⟨-, hkq', hgq', -⟩ := hval q' hqP'
            refine k14g_tile_inj hP hqP hqP' hI
              (e05_cell_ext _ _ ?_ (e2.trans e2'.symm) (hgq.trans hgq'.symm))
            rw [hkq, hkq', e1, e1']
    have hcard : Box.card = 17 * 118225 := by
      rw [hBox, Finset.card_product, Int.card_Icc, Int.card_Icc,
        show p0.I.k + 8 + 1 - (p0.I.k - 8) = 17 by ring]
      rfl
    calc ∑ y ∈ Box, ∑ q ∈ T with g q = y, ‖coeff (φ q) (φ p0)‖
        ≤ ∑ y ∈ Box, A ^ 2 * e03K * 2 ^ 80 * Z := Finset.sum_le_sum hfib
      _ = Box.card * (A ^ 2 * e03K * 2 ^ 80 * Z) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M := by rw [hMdef, hcard]; push_cast; ring
  have hsym : ∀ p q, ‖inner ℂ (v p) (v q)‖ = ‖inner ℂ (v q) (v p)‖ := fun p q => by
    rw [← inner_conj_symm, RCLike.norm_conj]
  have hB := Hunt.h02_abs_bessel S v M hM0 (fun cc => k14e_schur S
    (fun p q => ‖inner ℂ (v p) (v q)‖) (fun _ _ => norm_nonneg _) hsym M hrow cc) (hh.toLp h)
  simp_rw [hin] at hB
  rw [k14e_toLp_norm_sq hh] at hB
  have hI0 : 0 ≤ ∫ y, ‖h y‖ ^ 2 := integral_nonneg fun y => by positivity
  calc _ ≤ ∑ p ∈ S, ‖coeff h (φ p)‖ ^ 2 := hstep1
    _ ≤ M * ∫ y, ‖h y‖ ^ 2 := hB
    _ ≤ (M + 1) * ∫ y, ‖h y‖ ^ 2 := by nlinarith

lemma k14g_bessel (A : ℝ) : ∃ C > 0, ∀ (σ c : ℝ) (a : Fin 3) (γ : ℝ → ℝ)
    (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ),
    OrientedCurve σ γ → GenPacketFamily A σ c a P φ →
    (∑ p ∈ P, ∫ y, ‖k14gAstar f (φ p) p.I.length (γ p.omega.center) y‖ ^ 2) ≤ C * l2Sq f := by
  obtain ⟨CB, hCB, hfb⟩ := k14g_fixed_bessel A
  refine ⟨CB, hCB, fun σ c a γ P φ f hγ hP => ?_⟩
  obtain ⟨hGi, hGtot⟩ := k14e_G_int f
  set h : ℝ → ℝ → ℂ := fun η y => fourier1 (fun v ↦ f (point v y)) η with hhdef
  have hpl : ∀ p ∈ P, ∫ y, ‖k14gAstar f (φ p) p.I.length (γ p.omega.center) y‖ ^ 2 =
      ∫ η, ‖k14gChi (p.I.length * (η - γ p.omega.center))‖ ^ 2 * ‖coeff (h η) (φ p)‖ ^ 2 := by
    intro p _
    have hs : 0 < p.I.length := r08_length_pos _
    unfold k14gAstar
    rw [← SchwartzMap.integral_norm_sq_fourier, FourierTransform.fourier_fourierInv_eq]
    congr 1; funext η
    rw [k14g_B_apply f (φ p) _ _ hs, norm_mul, mul_pow]
    rfl
  have hint : ∀ p ∈ P, Integrable (fun η =>
      ‖k14gChi (p.I.length * (η - γ p.omega.center))‖ ^ 2 * ‖coeff (h η) (φ p)‖ ^ 2) := by
    intro p _
    have hs : 0 < p.I.length := r08_length_pos _
    refine ((k14gB f (φ p) p.I.length (γ p.omega.center)).memLp 2 volume |>.integrable_norm_pow
      (by norm_num)).congr (ae_of_all _ fun η => ?_)
    simp only
    rw [k14g_B_apply f (φ p) _ _ hs, norm_mul, mul_pow]
    rfl
  have hR : Integrable (fun η => CB * ∫ y, ‖h η y‖ ^ 2) :=
    (hGi.integral_prod_right).const_mul CB
  have hae : ∀ᵐ η, MemLp (h η) 2 volume := by
    filter_upwards [hGi.prod_left_ae] with η hη
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr hη
    exact ((o03_G_cont f).comp (by fun_prop : Continuous fun y : ℝ => (y, η))).aestronglyMeasurable
  rw [Finset.sum_congr rfl hpl, ← integral_finsetSum P hint]
  calc ∫ η, ∑ p ∈ P, ‖k14gChi (p.I.length * (η - γ p.omega.center))‖ ^ 2 * ‖coeff (h η) (φ p)‖ ^ 2
      ≤ ∫ η, CB * ∫ y, ‖h η y‖ ^ 2 := by
        refine integral_mono_ae (integrable_finsetSum P hint) hR ?_
        filter_upwards [hae] with η hη
        exact hfb σ c a γ P φ hγ hP η (h η) hη
    _ = CB * l2Sq f := by rw [integral_const_mul, hGtot]

/-- The frozen curve frequency is within `15/s` of the tile's curve centre. -/
lemma k14g_tau_close (σ c : ℝ) (γ : ℝ → ℝ) (p : Tile) (hγ : OrientedCurve σ γ)
    (hp : ValidTileS σ c p) (ξ : ℝ) (hξ : ξ ∈ p.omega.dilate 3) :
    p.I.length * |γ ξ - γ p.omega.center| ≤ 15 := by
  have hlm : p.omega.left ∈ p.omega.set := by
    simp only [Cell.set, mem_Ico]; exact ⟨le_rfl, by have : 0 < p.omega.length := pow2_pos _; linarith⟩
  exact (k14g_part2 σ c γ p p.omega.left ξ hγ hp hlm hξ).2

/-! ### Smooth decoupling modes: kernel decay uniform in the seminorm bound -/

lemma k14g_pow10 (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 10 ≤ 2 ^ 10 * (1 + t ^ 10) := by
  rcases le_total t 1 with h | h
  · have h1 : (1 + t) ^ 10 ≤ 2 ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    have : 0 ≤ t ^ 10 := by positivity
    nlinarith
  · have h1 : (1 + t) ^ 10 ≤ (2 * t) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    have : (2 * t) ^ 10 = 2 ^ 10 * t ^ 10 := by ring
    nlinarith

lemma k14g_int_bd (g : ℝ → ℂ) (M : ℝ) (hM : ∀ u, ‖g u‖ ≤ M)
    (hs : ∀ u, g u ≠ 0 → u ∈ Icc (-29:ℝ) 29) : ∫ v, ‖g v‖ ≤ 58 * M := by
  have hpt : ∀ v, ‖g v‖ ≤ (Icc (-29:ℝ) 29).indicator (fun _ => M) v := by
    intro v
    by_cases hv : v ∈ Icc (-29:ℝ) 29
    · rw [indicator_of_mem hv]; exact hM v
    · rw [indicator_of_notMem hv]
      have : g v = 0 := by by_contra h; exact hv (hs v h)
      simp [this]
  have hint : Integrable ((Icc (-29:ℝ) 29).indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  calc ∫ v, ‖g v‖ ≤ ∫ v, (Icc (-29:ℝ) 29).indicator (fun _ => M) v :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint (ae_of_all _ hpt)
    _ = 58 * M := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const]
        simp; norm_num

lemma k14g_psi_dec (M : ℝ) (η : ℝ → ℂ) (hη : smoothCompact η (Icc (-29) 29))
    (hM : ∀ k ≤ 10, ∀ u, ‖iteratedDeriv k η u‖ ≤ M) (u : ℝ) :
    ‖𝓕⁻ η u‖ ≤ (2 ^ 10 * 116 * M) * (1 / (1 + |u|) ^ 10) := by
  obtain ⟨hd, hc, hts⟩ := hη
  have hcont : ∀ k : ℕ, Continuous (iteratedDeriv k η) := fun k =>
    (hd k).continuous_iteratedDeriv k le_rfl
  have hsupp : ∀ (k : ℕ) v, iteratedDeriv k η v ≠ 0 → v ∈ Icc (-29:ℝ) 29 := by
    intro k v hv
    apply hts
    rw [iteratedDeriv_eq_iteratedFDeriv] at hv
    have : iteratedFDeriv ℝ k η v ≠ 0 := fun h0 => hv (by simp [h0])
    exact support_iteratedFDeriv_subset k this
  have hint : ∀ k : ℕ, Integrable (iteratedDeriv k η) := fun k =>
    (hcont k).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc
      (fun v hv => by by_contra h; exact hv (hsupp k v h)))
  have key := Real.one_add_pow_mul_norm_fourier_le (n := 10) (hd 10) (fun k _ => hint k) (-u)
  have h0 : ∫ v, ‖η v‖ ≤ 58 * M := k14g_int_bd η M (fun v => by
    simpa using hM 0 (by norm_num) v) (fun v hv => by simpa using hsupp 0 v (by simpa using hv))
  have h10 : ∫ v, ‖iteratedDeriv 10 η v‖ ≤ 58 * M :=
    k14g_int_bd _ M (hM 10 le_rfl) (hsupp 10)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0 (by norm_num) 0)
  have hpi : ((2 * Real.pi) ^ 10)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact one_le_pow₀ this
  have hI10 : 0 ≤ ∫ v, ‖iteratedDeriv 10 η v‖ := integral_nonneg fun v => norm_nonneg _
  have hb : (1 + |u| ^ 10) * ‖𝓕⁻ η u‖ ≤ 116 * M := by
    rw [Real.fourierInv_eq_fourier_neg]
    rw [abs_neg] at key
    have : ((2 * Real.pi) ^ 10)⁻¹ * ∫ v, ‖iteratedDeriv 10 η v‖ ≤ 58 * M := by
      calc _ ≤ 1 * ∫ v, ‖iteratedDeriv 10 η v‖ :=
            mul_le_mul_of_nonneg_right hpi hI10
        _ ≤ 58 * M := by linarith
    linarith
  have hp := k14g_pow10 |u| (abs_nonneg u)
  have hpos : 0 < (1 + |u|) ^ 10 := by positivity
  rw [mul_one_div, le_div_iff₀ hpos]
  have hn := norm_nonneg (𝓕⁻ η u)
  calc ‖𝓕⁻ η u‖ * (1 + |u|) ^ 10 ≤ ‖𝓕⁻ η u‖ * (2 ^ 10 * (1 + |u| ^ 10)) :=
        mul_le_mul_of_nonneg_left hp hn
    _ = 2 ^ 10 * ((1 + |u| ^ 10) * ‖𝓕⁻ η u‖) := by ring
    _ ≤ 2 ^ 10 * (116 * M) := by linarith
    _ = 2 ^ 10 * 116 * M := by ring

/-- Convolution form of a smooth frequency cutoff at scale `s` around `N`. -/
lemma k14g_conv_eq (f : SchwartzMap ℝ ℂ) (Φ ψ : ℝ → ℂ) (hψc : Continuous ψ) (hψi : Integrable ψ)
    (hK1 : ∀ η, ∫ u, ψ u * character (-u * η) = Φ η) (s N x : ℝ) (hs : 0 < s) :
    multiplier1 (fun ξ ↦ Φ (s * (ξ - N))) f x =
      ∫ y, ((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψ (y / s) * f (x - y) := by
  set K : ℝ → ℂ := fun y => ((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψ (y / s) with hKdef
  have hKc : Continuous K := by
    simp only [K]
    exact (continuous_const.mul (continuous_character.comp (continuous_const.mul continuous_id))).mul
      (hψc.comp (continuous_id.div_const s))
  have hKn : ∀ y, ‖K y‖ = s⁻¹ * ‖ψ (y / s)‖ := by
    intro y
    simp only [K, norm_mul, norm_character, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), mul_one]
  have hKi : Integrable K :=
    Integrable.mono' ((hψi.comp_div hs.ne').norm.const_mul s⁻¹) hKc.aestronglyMeasurable
      (ae_of_all _ fun y => (hKn y).le)
  set F : ℝ → ℝ → ℂ := fun y ξ => K y * (fourier1 f ξ * character ((x - y) * ξ))
  have hFm : Measurable (Function.uncurry F) := by
    have hc : Continuous (fun p : ℝ × ℝ => character ((x - p.1) * p.2)) :=
      continuous_character.comp (by fun_prop)
    exact (hKc.measurable.comp measurable_fst).mul
      (((Hunt.h12_fourier_cont f).measurable.comp measurable_snd).mul hc.measurable)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine Integrable.mono' (hKi.norm.mul_prod (Hunt.h12_fourier_int f).norm)
      hFm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, F, norm_mul, norm_character, mul_one]
    exact le_rfl
  symm
  calc ∫ y, K y * f (x - y)
      = ∫ y, ∫ ξ, F y ξ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [F]
        rw [integral_const_mul, Hunt.h12_inversion]
    _ = ∫ ξ, ∫ y, F y ξ := integral_integral_swap hF
    _ = ∫ ξ, fourier1 f ξ * character (x * ξ) * Φ (s * (ξ - N)) := by
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        have hpt : ∀ y, F y ξ = fourier1 f ξ * character (x * ξ) *
            (K y * character (-y * ξ)) := by
          intro y
          simp only [F]
          rw [show (x - y) * ξ = x * ξ + -y * ξ by ring, ← character_mul]; ring
        simp_rw [hpt]
        rw [integral_const_mul, ← Hunt.h12_kernel_fourier Φ ψ hK1 s N ξ hs]
    _ = multiplier1 (fun ξ ↦ Φ (s * (ξ - N))) f x := by
        show _ = ∫ ξ, Φ (s * (ξ - N)) * fourier1 f ξ * character (x * ξ)
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        ring

/-! ### The generalized model bound and the four orientations -/

lemma k15c_pow2_mul (a b : ℤ) : pow2 a * pow2 b = pow2 (a + b) := by
  unfold pow2; rw [zpow_add₀ two_ne_zero]

lemma k15c_aniso_comp (e₀ e₁ a b : ℤ) (x : Plane) :
    anisoDilation e₀ e₁ a (anisoDilation e₀ e₁ b x) = anisoDilation e₀ e₁ (a + b) x := by
  ext i
  fin_cases i <;> simp [anisoDilation, point, ← mul_assoc, k15c_pow2_mul, mul_add]

lemma k15c_aniso_cancel (e₀ e₁ ell : ℤ) (x : Plane) :
    anisoDilation e₀ e₁ (-ell) (anisoDilation e₀ e₁ ell x) = x := by
  rw [k15c_aniso_comp]
  ext i
  fin_cases i <;> simp [anisoDilation, point, pow2]

lemma k15c_aniso_cancel' (e₀ e₁ ell : ℤ) (x : Plane) :
    anisoDilation e₀ e₁ ell (anisoDilation e₀ e₁ (-ell) x) = x := by
  have := k15c_aniso_cancel e₀ e₁ (-ell) x
  rwa [neg_neg] at this

/-- The anisotropic dilation as a linear map. -/
def k15c_lin (e₀ e₁ ell : ℤ) : Plane →ₗ[ℝ] Plane :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm : (Fin 2 → ℝ) →ₗ[ℝ] Plane) ∘ₗ
    Matrix.toLin' (Matrix.diagonal ![pow2 (e₀ * ell), pow2 (e₁ * ell)]) ∘ₗ
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.symm : Plane →ₗ[ℝ] (Fin 2 → ℝ))

lemma k15c_lin_apply (e₀ e₁ ell : ℤ) (u : Plane) :
    k15c_lin e₀ e₁ ell u = anisoDilation e₀ e₁ ell u := by
  ext i
  fin_cases i <;> simp [k15c_lin, anisoDilation, point]

/-- The Jacobian of `anisoDilation e₀ e₁ ell`. -/
def k15cJac (e₀ e₁ ell : ℤ) : ℝ := pow2 (e₀ * ell) * pow2 (e₁ * ell)

lemma k15c_jac_pos (e₀ e₁ ell : ℤ) : 0 < k15cJac e₀ e₁ ell :=
  mul_pos (pow2_pos _) (pow2_pos _)

lemma k15c_jac_neg (e₀ e₁ ell : ℤ) : k15cJac e₀ e₁ (-ell) = (k15cJac e₀ e₁ ell)⁻¹ := by
  unfold k15cJac pow2
  rw [mul_inv, ← zpow_neg, ← zpow_neg]; ring_nf

lemma k15c_lin_det (e₀ e₁ ell : ℤ) : LinearMap.det (k15c_lin e₀ e₁ ell) = k15cJac e₀ e₁ ell := by
  rw [k15c_lin, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two]
  simp [k15cJac]

lemma k15c_aniso_meas (e₀ e₁ ell : ℤ) : Measurable (anisoDilation e₀ e₁ ell) := by
  have hc : Continuous (⇑(k15c_lin e₀ e₁ ell) : Plane → Plane) :=
    LinearMap.continuous_of_finiteDimensional _
  have : (⇑(k15c_lin e₀ e₁ ell) : Plane → Plane) = anisoDilation e₀ e₁ ell :=
    funext fun u ↦ k15c_lin_apply _ _ _ u
  rw [← this]; exact hc.measurable

/-- The anisotropic dilation as a measurable equivalence. -/
def k15cE (e₀ e₁ ell : ℤ) : Plane ≃ᵐ Plane where
  toFun := anisoDilation e₀ e₁ ell
  invFun := anisoDilation e₀ e₁ (-ell)
  left_inv := k15c_aniso_cancel e₀ e₁ ell
  right_inv := k15c_aniso_cancel' e₀ e₁ ell
  measurable_toFun := k15c_aniso_meas e₀ e₁ ell
  measurable_invFun := k15c_aniso_meas e₀ e₁ (-ell)

lemma k15c_map (e₀ e₁ ell : ℤ) :
    Measure.map (k15cE e₀ e₁ ell) volume =
      ENNReal.ofReal (k15cJac e₀ e₁ ell)⁻¹ • (volume : Measure Plane) := by
  have hdet : LinearMap.det (k15c_lin e₀ e₁ ell) ≠ 0 := by
    rw [k15c_lin_det]; exact (k15c_jac_pos _ _ _).ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane) hdet
  have heq : (⇑(k15cE e₀ e₁ ell) : Plane → Plane) = (⇑(k15c_lin e₀ e₁ ell) : Plane → Plane) :=
    funext fun u ↦ (k15c_lin_apply _ _ _ u).symm
  rw [heq, hmap, k15c_lin_det, abs_of_pos (inv_pos.2 (k15c_jac_pos _ _ _))]

/-- Change of variables for arbitrary (not necessarily measurable) integrands. -/
lemma k15c_lintegral_comp (e₀ e₁ ell : ℤ) (H : Plane → ℝ≥0∞) :
    ∫⁻ x, H (anisoDilation e₀ e₁ ell x) =
      ENNReal.ofReal (k15cJac e₀ e₁ ell)⁻¹ * ∫⁻ u, H u := by
  have h := lintegral_map_equiv H (k15cE e₀ e₁ ell) (μ := volume)
  rw [k15c_map, lintegral_smul_measure] at h
  show ∫⁻ x, H (k15cE e₀ e₁ ell x) = _
  rw [← h]; rfl

/-- Volume of a rescaled set. -/
lemma k15c_vol_resc (e₀ e₁ ell : ℤ) (S : Set Plane) :
    volume {u | anisoDilation e₀ e₁ (-ell) u ∈ S} =
      ENNReal.ofReal (k15cJac e₀ e₁ ell) * volume S := by
  have h := (k15cE e₀ e₁ (-ell)).map_apply (μ := volume) S
  rw [k15c_map, Measure.smul_apply, k15c_jac_neg, inv_inv, smul_eq_mul] at h
  show volume (k15cE e₀ e₁ (-ell) ⁻¹' S) = _
  rw [← h]

/-- `l2Sq` of a rescaled function. -/
lemma k15c_l2_resc (e₀ e₁ ell : ℤ) (f : Plane → ℂ) :
    l2Sq (fun u ↦ f (anisoDilation e₀ e₁ (-ell) u)) = k15cJac e₀ e₁ ell * l2Sq f := by
  unfold l2Sq
  have h := integral_map_equiv (k15cE e₀ e₁ (-ell)) (fun u ↦ ‖f u‖ ^ 2) (μ := volume)
  rw [k15c_map, integral_smul_measure, k15c_jac_neg, inv_inv,
    ENNReal.toReal_ofReal (k15c_jac_pos _ _ _).le, smul_eq_mul] at h
  show ∫ u, ‖f (k15cE e₀ e₁ (-ell) u)‖ ^ 2 = _
  rw [← h]

/-- `D_ℓ` as a continuous linear equivalence. -/
def k15uCLE (e₀ e₁ ell : ℤ) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofLinearMap (k15c_lin e₀ e₁ ell) (k15c_lin e₀ e₁ (-ell))
    (LinearMap.ext fun u ↦ by
      simp [k15c_lin_apply, k15c_aniso_cancel'])
    (LinearMap.ext fun u ↦ by
      simp [k15c_lin_apply, k15c_aniso_cancel])).toContinuousLinearEquiv

lemma k15uCLE_apply (e₀ e₁ ell : ℤ) (u : Plane) :
    k15uCLE e₀ e₁ ell u = anisoDilation e₀ e₁ ell u :=
  k15c_lin_apply e₀ e₁ ell u

end RectangleFourierSum.Internal.Discretization
