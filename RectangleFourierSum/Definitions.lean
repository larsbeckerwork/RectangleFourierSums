module

public import RectangleFourierSum.Statements
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Basic definitions

Basic objects shared by the whole development: one-dimensional Fourier conventions,
the three shifted dyadic grids and their cells, tiles (spatial interval, frequency
interval, coarse interval), wave-packet families, and the finite tile universes. -/

/-!
The bound hypotheses below are explicit inequalities. Constants are quantified
before finite tile universes and inputs. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

/-- The Fourier character has unit norm. -/
lemma norm_character (u : ℝ) : ‖character u‖ = 1 := by
  unfold character
  exact Complex.norm_exp_ofReal_mul_I _

/-- Addition of phases becomes multiplication of characters. -/
lemma character_add (u v : ℝ) : character (u + v) = character u * character v := by
  unfold character
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma character_mul (u v : ℝ) : character u * character v = character (u + v) :=
  (character_add u v).symm

lemma continuous_character : Continuous character := by
  unfold character
  fun_prop

abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)
def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]
def pow2 (k : ℤ) : ℝ := (2 : ℝ) ^ k

lemma pow2_pos (k : ℤ) : 0 < pow2 k := by
  unfold pow2
  positivity

def volumeR {Y : Type*} [MeasureSpace Y] (S : Set Y) : ℝ :=
  (volume S).toReal
def l2Sq {Y : Type*} [MeasureSpace Y] (f : Y → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ 2
def coeff {Y : Type*} [MeasureSpace Y]
    (f g : Y → ℂ) : ℂ := ∫ x, f x * conj (g x)
def ind (S : Set ℝ) (x : ℝ) : ℝ := if x ∈ S then 1 else 0
def dominated {Y : Type*} (f : Y → ℂ) (S : Set Y) : Prop :=
  ∀ x, ‖f x‖ ≤ if x ∈ S then 1 else 0
def finitePositive {Y : Type*} [MeasureSpace Y] (S : Set Y) : Prop :=
  MeasurableSet S ∧ 0 < volume S ∧ volume S < ∞

structure Cell where
  k : ℤ
  index : ℤ
  grid : Fin 3
  deriving DecidableEq
instance Cell.instCountable : Countable Cell := by
  refine Function.Injective.countable (f := fun I : Cell ↦ (I.k, I.index, I.grid)) ?_
  rintro ⟨k, n, g⟩ ⟨k', n', g'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

def Cell.length (I : Cell) : ℝ := pow2 I.k
def Cell.left (I : Cell) : ℝ :=
  I.length * ((I.index : ℝ) + (-1 : ℝ) ^ I.k * (I.grid : ℕ) / 3)
def Cell.center (I : Cell) : ℝ := I.left + I.length / 2
def Cell.set (I : Cell) : Set ℝ := Ico I.left (I.left + I.length)
def Cell.dilate (I : Cell) (a : ℝ) : Set ℝ :=
  Ico (I.center - a * I.length / 2) (I.center + a * I.length / 2)
def Cell.childOf (I J : Cell) : Prop :=
  I.grid = J.grid ∧ I.k + 1 = J.k ∧ I.set ⊆ J.set
def cellAt (r : Fin 3) (k : ℤ) (x : ℝ) : Cell :=
  ⟨k, ⌊x / pow2 k - (-1 : ℝ) ^ k * (r : ℕ) / 3⌋, r⟩

structure Cube (d : ℕ) where
  k : ℤ
  index : Fin d → ℤ
  grid : Fin d → Fin 3
  deriving DecidableEq
instance Cube.instCountable (d : ℕ) : Countable (Cube d) := by
  refine Function.Injective.countable (f := fun Q : Cube d ↦ (Q.k, Q.index, Q.grid)) ?_
  rintro ⟨k, n, g⟩ ⟨k', n', g'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

def Cube.side {d : ℕ} (Q : Cube d) : ℝ := pow2 Q.k
def Cube.axis {d : ℕ} (Q : Cube d) (i : Fin d) : Cell := ⟨Q.k, Q.index i, Q.grid i⟩
def Cube.set {d : ℕ} (Q : Cube d) : Set (X d) := {x | ∀ i, x i ∈ (Q.axis i).set}
def Cube.dilate {d : ℕ} (Q : Cube d) (a : ℝ) : Set (X d) :=
  {x | ∀ i, x i ∈ (Q.axis i).dilate a}
def Cube.vol {d : ℕ} (Q : Cube d) : ℝ := Q.side ^ d
def Cube.center {d : ℕ} (Q : Cube d) : X d := WithLp.toLp 2 (fun i ↦ (Q.axis i).center)
def Cube.parentOf {d : ℕ} (Q R : Cube d) : Prop :=
  Q.grid = R.grid ∧ R.k + 1 = Q.k ∧ R.set ⊆ Q.set
def cubeDist {d : ℕ} (Q R : Cube d) : ℝ :=
  sInf {r | ∃ x ∈ Q.set, ∃ y ∈ R.set, r = ⨆ i : Fin d, |x i - y i|}
def pointCubeDist {d : ℕ} (x : X d) (Q : Cube d) : ℝ :=
  sInf {r | ∃ y ∈ Q.set, r = ⨆ i : Fin d, |x i - y i|}

structure Tile where
  I : Cell
  omega : Cell
  coarse : Cell
  band : ℤ
  deriving DecidableEq
instance Tile.instCountable : Countable Tile := by
  refine Function.Injective.countable (f := fun p : Tile ↦ (p.I, p.omega, p.coarse, p.band)) ?_
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

def Tile.lower (p : Tile) (c : ℝ) : Set ℝ :=
  {ξ | ξ + c / p.I.length ∈ p.omega.set}
def Tile.lowerCenter (p : Tile) (c : ℝ) : ℝ := p.omega.center - c / p.I.length
def Tile.le (p q : Tile) : Prop :=
  p.band = q.band ∧ p.I.set ⊆ q.I.set ∧ q.coarse.set ⊆ p.coarse.set
def ValidTile (c : ℝ) (p : Tile) : Prop :=
  13 ≤ p.I.k ∧ p.omega.k = -p.I.k ∧ p.omega.grid = 0 ∧
  p.omega.set ⊆ Icc 1 4 ∧ p.coarse.k = 14 - p.I.k ∧
  p.omega.dilate 7 ⊆ p.coarse.set ∧
  {ξ | ξ + c / p.I.length ∈ p.omega.dilate 3} ⊆ p.coarse.set
def Universe (c : ℝ) (P : Finset Tile) : Prop :=
  512 ≤ c ∧ c < 2048 ∧ (∃ z : ℤ, c = z) ∧ (∀ p ∈ P, ValidTile c p) ∧
  ∃ r s : Fin 3, ∀ p ∈ P, p.I.grid = r ∧ p.coarse.grid = s ∧ p.band = 0
structure Top where
  I : Cell
  freq : ℝ
def IsTree (P : Finset Tile) (q : Top) : Prop :=
  ∀ p ∈ P, p.I.set ⊆ q.I.set ∧ q.freq ∈ p.coarse.set
def IsTwoTree (P : Finset Tile) (q : Top) : Prop :=
  IsTree P q ∧ ∀ p ∈ P, q.freq ∈ p.omega.dilate 3
def twoPart (P : Finset Tile) (q : Top) : Finset Tile :=
  P.filter (fun p ↦ q.freq ∈ p.omega.dilate 3)
def onePart (P : Finset Tile) (q : Top) : Finset Tile :=
  P.filter (fun p ↦ q.freq ∉ p.omega.dilate 3)
def EnergyBound (P : Finset Tile) (b : Tile → ℂ) (e : ℝ) : Prop :=
  ∀ (J : Cell) (ξ : ℝ),
    ∑ p ∈ P.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), ‖b p‖ ^ 2
      ≤ e ^ 2 * J.length
def TopEnergyBound (P : Finset Tile) (q : Top) (b : Tile → ℂ) (e : ℝ) : Prop :=
  ∀ J : Cell, J.set ⊆ q.I.set →
    ∑ p ∈ P.filter (fun p ↦ p.I.set ⊆ J.set), ‖b p‖ ^ 2 ≤ e ^ 2 * J.length

structure SquareTile where
  horizontal : Cell
  vertical : Tile
  deriving DecidableEq
def SquareTile.square (Q : SquareTile) : Cube 2 :=
  ⟨Q.vertical.I.k, ![Q.horizontal.index, Q.vertical.I.index],
    ![Q.horizontal.grid, Q.vertical.I.grid]⟩
def fiberSquare (r : Fin 3) (x : ℝ) (p : Tile) : SquareTile :=
  ⟨cellAt r p.I.k x, p⟩
structure SquareTop where
  R : Cube 2
  freq : ℝ
def IsSquareTree (P : Finset SquareTile) (q : SquareTop) : Prop :=
  ∀ Q ∈ P, Q.square.set ⊆ q.R.set ∧ q.freq ∈ Q.vertical.coarse.set
def SquareEnergyBound (P : Finset SquareTile) (a : SquareTile → ℂ) (e : ℝ) : Prop :=
  ∀ (R : Cube 2) (ξ : ℝ),
    ∑ Q ∈ P.filter (fun Q ↦ Q.square.set ⊆ R.set ∧ ξ ∈ Q.vertical.omega.dilate 7),
      ‖a Q‖ ^ 2 * Q.square.vol ≤ e ^ 2 * R.vol

def fourier1 (f : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ y, f y * character (-y * ξ)
def inverse1 (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ ξ, f ξ * character (x * ξ)
def convolution (K f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, K (x-y) * f y
def dilation (h : ℝ) (K : ℝ → ℂ) (x : ℝ) : ℂ := (h⁻¹ : ℂ) * K (x/h)
def modulation (ξ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := character (ξ*x) * f x
def multiplier1 (m f : ℝ → ℂ) : ℝ → ℂ := inverse1 (fun ξ ↦ m ξ * fourier1 f ξ)
def smoothCompact (f : ℝ → ℂ) (S : Set ℝ) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r f) ∧ HasCompactSupport f ∧ tsupport f ⊆ S
def Adapted1 (A : ℝ) (I : Cell) (ξ : ℝ) (φ : ℝ → ℂ) : Prop :=
  ∀ r : ℕ, r ≤ 40 → ∀ x,
    ‖iteratedDeriv r (modulation (-ξ) φ) x‖ ≤
      A * I.length ^ (-(1/2 : ℝ) - r) * (1 + |x-I.center|/I.length) ^ (-(40 : ℤ))
def PacketFamily (A c : ℝ) (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ) : Prop :=
  Universe c P ∧ 0 < A ∧ ∀ p ∈ P,
    Adapted1 A p.I (p.lowerCenter c) (φ p) ∧ tsupport (fourier1 (φ p)) ⊆ p.lower c
def packetSynthesis (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (b : Tile → ℂ) (x : ℝ) : ℂ := ∑ p ∈ P, b p * φ p x
def selectedSynthesis (P : Finset Tile) (φ : Tile → SchwartzMap ℝ ℂ)
    (a : Tile → ℝ → ℂ) (N : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ p ∈ P, if N x ∈ p.omega.set then a p x * φ p x else 0
def TreeCover (P : Finset Tile) (tops : List (Top × Finset Tile)) : Prop :=
  (∀ t ∈ tops, IsTree t.2 t.1) ∧ ∀ p ∈ P, ∃ t ∈ tops, p ∈ t.2
def coverCost (tops : List (Top × Finset Tile)) : ℝ :=
  (tops.map (fun t ↦ t.1.I.length)).sum
def removedBy (tops : List (Top × Finset Tile)) : Finset Tile :=
  tops.foldl (fun acc t ↦ acc ∪ t.2) ∅
def FiberRemoval (P : Finset Tile) (b : ℝ → Tile → ℂ) (e B : ℝ) : Prop :=
  ∃ tops : ℝ → List (Top × Finset Tile),
    Measurable (fun x ↦ coverCost (tops x)) ∧
    Integrable (fun x ↦ coverCost (tops x)) ∧
    (∀ x, TreeCover (removedBy (tops x)) (tops x)) ∧
    (∀ p ∈ P, MeasurableSet {x | p ∈ removedBy (tops x)}) ∧
    (∀ᵐ x ∂volume, EnergyBound (P \ removedBy (tops x)) (b x) e) ∧
    (∫ x, coverCost (tops x)) ≤ B

def mass (p : Tile) (N : ℝ → ℝ) (G : Set ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Tile) (_ : p.le Q ∧ Q.I.grid = p.I.grid ∧
      Q.coarse.grid = p.coarse.grid ∧ Q.coarse.k = 14-Q.I.k) (r : ℕ),
    ENNReal.ofReal ((2 : ℝ) ^ (-(5*(r : ℤ)))) *
      volume ({x | N x ∈ Q.coarse.set} ∩ G ∩ Q.I.dilate ((2:ℝ)^r)) /
        ENNReal.ofReal (((2:ℝ)^r) * Q.I.length)
def MassBound (P : Finset Tile) (N : ℝ → ℝ) (G : Set ℝ) (μ : ℝ) : Prop :=
  ∀ p ∈ P, mass p N G ≤ ENNReal.ofReal μ
def maximal1 (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b) (_ : x ∈ Icc a b),
    (∫⁻ y in Icc a b, ENNReal.ofReal ‖f y‖) / ENNReal.ofReal (b-a)
def cubeMaximal {d : ℕ} (f : X d → ℝ) (x : X d) : ℝ≥0∞ :=
  ⨆ (a : X d) (h : ℝ) (_ : 0 < h) (_ : ∀ i, |x i-a i| ≤ h),
    (∫⁻ y in {y : X d | ∀ i, |y i-a i| ≤ h}, ENNReal.ofReal |f y|) /
      ENNReal.ofReal ((2*h)^d)
def strongMaximal (f : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  ⨆ (a : Plane) (b : Plane) (_ : ∀ i, a i < b i) (_ : ∀ i, x i ∈ Icc (a i) (b i)),
    (∫⁻ y in {y : Plane | ∀ i, y i ∈ Icc (a i) (b i)}, ENNReal.ofReal |f y|) /
      ENNReal.ofReal ((b 0-a 0)*(b 1-a 1))

def positiveSum {d : ℕ} (P : Finset (Cube d)) (w : Cube d → ℝ) (x : X d) : ℝ :=
  ∑ Q ∈ P, if x ∈ Q.set then w Q else 0
def CarlesonPacking {d : ℕ} (P : Finset (Cube d)) (w : Cube d → ℝ) (B : ℝ) : Prop :=
  ∀ R : Cube d, ∑ Q ∈ P.filter (fun Q ↦ Q.set ⊆ R.set), w Q * Q.vol ≤ B * R.vol
def OneGrid {d : ℕ} (P : Finset (Cube d)) : Prop :=
  ∃ r : Fin d → Fin 3, ∀ Q ∈ P, Q.grid = r
def ancestorSum {d : ℕ} (P : Finset (Cube d)) (w : Cube d → ℝ) (R : Cube d) : ℝ :=
  ∑ Q ∈ P.filter (fun Q ↦ R.set ⊆ Q.set), w Q
def stoppingCubes {d : ℕ} (P : Finset (Cube d)) (R₀ : Cube d)
    (w : Cube d → ℝ) (θ : ℝ) : Set (Cube d) :=
  {R | R.grid = R₀.grid ∧ R.set ⊆ R₀.set ∧ θ ≤ ancestorSum P w R ∧
    ∀ S : Cube d, S.grid = R₀.grid → R.set ⊂ S.set → S.set ⊆ R₀.set →
      ancestorSum P w S < θ}
def marcinkiewicz {d : ℕ} (B : Finset (Cube d)) (x : X d) : ℝ :=
  ∑ Q ∈ B, (Q.side / (pointCubeDist x Q + Q.side)) ^ (d+1)
def Active (U : Set Plane) (x : ℝ) (p : Tile) : Prop :=
  ¬ p.I.set ⊆ {y | point x y ∈ U}
/-- L2 multipliers use mathlib's unitary Fourier transform, not a possibly
    undefined ordinary Fourier integral of an arbitrary L2 function. -/
def asL2 {d : ℕ} (f : X d → ℂ) : Lp ℂ 2 (volume : Measure (X d)) :=
  if h : MemLp f 2 volume then h.toLp f else 0
def multiplierL2 {d : ℕ} (m : X d → ℂ) (f : Lp ℂ 2 (volume : Measure (X d))) :
    Lp ℂ 2 (volume : Measure (X d)) :=
  (Lp.fourierTransformₗᵢ (X d) ℂ).symm
    (asL2 (fun ξ ↦ m ξ * (Lp.fourierTransformₗᵢ (X d) ℂ f) ξ))

def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
def hilbertSymbol (τ ξ : ℝ) : ℂ := Complex.I * (realSign (ξ-τ) : ℂ)
def lowHilbertSymbol (Φ : ℝ → ℂ) (s τ ξ : ℝ) : ℂ := hilbertSymbol τ ξ * Φ (s*(ξ-τ))
def highHilbertSymbol (Φ : ℝ → ℂ) (s τ ξ : ℝ) : ℂ :=
  hilbertSymbol τ ξ - lowHilbertSymbol Φ s τ ξ
def horizontalMultiplier (m : ℝ → ℂ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  multiplier1 m (fun y ↦ f (point y (x 1))) (x 0)
def horizontalConvolution (K : ℝ → ℂ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  convolution K (fun y ↦ f (point y (x 1))) (x 0)
def remainderCoeff (Φ : ℝ → ℂ) (φ : Tile → SchwartzMap ℝ ℂ)
    (f : Plane → ℂ) (τ : ℝ) (p : Tile) (x : ℝ) : ℂ :=
  coeff (fun y ↦ horizontalMultiplier (lowHilbertSymbol Φ p.I.length τ) f (point x y)) (φ p)
def untruncatedCoeff (φ : Tile → SchwartzMap ℝ ℂ)
    (f : Plane → ℂ) (τ : ℝ) (p : Tile) (x : ℝ) : ℂ :=
  coeff (fun y ↦ horizontalMultiplier (hilbertSymbol τ) f (point x y)) (φ p)
def finiteModel (Φ : ℝ → ℂ) (P : Finset Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (t : Plane → ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∑ p ∈ P, if (t x)^2 ∈ p.omega.set then
    coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length (t x)) f (point (x 0) y)) (φ p) * ψ p (x 1)
  else 0

/-- The vertical Fourier-series phase; mode zero is the phase-free model. -/
def finiteModelMode (ν : ℤ) (Φ : ℝ → ℂ) (P : Finset Tile)
    (φ ψ : Tile → SchwartzMap ℝ ℂ) (t : Plane → ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∑ p ∈ P, character ((ν:ℝ)*p.I.length*((t x)^2-p.omega.center)/2) *
    finiteModel Φ {p} φ ψ t f x

end RectangleFourierSum.Internal
