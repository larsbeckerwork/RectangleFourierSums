module

public import RectangleFourierSum.Maximal
public import CarlesonLT.Auto.ModelOperator
public import CarlesonLT.Auto.AnisotropicCarleson
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # Carleson--Hunt

The one-dimensional Carleson--Hunt theorem (`L^p` boundedness of the Carleson
operator), derived from the Lacey--Thiele tree estimates of the `CarlesonLT` library.

The finite model is the one-dimensional instance (`n = 1`, `α = (1)`) of the
sibling-frequency model of `CarlesonLT.Auto.ModelOperator` (Roos, in `Upstream/CarlesonLT`).
Its objects are mirrored concretely on `ℝ` (instead of `EuclideanSpace ℝ (Fin 1)`):

* tiles `⟨k, ℓ, u⟩ : ℤ³`, `I_P = [2^k ℓ, 2^k (ℓ+1))`, `ω_P = [2^{-k} u, 2^{-k}(u+1))`;
* closed semi-tiles `ω_{P(r)}` (`Auto.Tile.semi`), used in the two-tree predicate,
  and the half-open selecting half `ω_P^+ = ω_{P(1)}` (`Auto.Tile.semiHO`, `r = 1`);
* the generator `φ` with `φ̂ = η₁` in the upstream convention `f̂(ξ) = ∫ f e^{-ixξ}`,
  and `φ_P = M_{c(ω_{P(0)})} T_{c(I_P)} D²_{2^k} φ` (`Auto.wavePhi`);
* the pairing `[f,g] = ∫ f ḡ` (`Auto.pairing` = `Internal.coeff`), linear in `f`;
* `energy` as defined by `Auto.energy` (a supremum over two-trees inside the collection);
  this quantity is also called "size".

All packet frequencies (tiles, `N`) are in the upstream `e^{-ixξ}` convention. The
target operator of `carleson_hunt_schwartz_target` and the Hilbert operators of
`carleson_hilbert_and_smooth_truncation` use the convention `exp(-2πixξ)` (`fourier1`,
`character`, `multiplier1`); `carleson_strong_model_averaging` contains the conversion. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate FourierTransform
namespace RectangleFourierSum.Internal.Hunt
open RectangleFourierSum.Internal.Maximal
attribute [local instance] Classical.propDecidable

/-! ## The one-dimensional sibling-frequency model -/

/-- A standard dyadic interval `[2^k ℓ, 2^k (ℓ+1))` (`Auto.DCube`, `n = 1`). -/
structure DInt where
  k : ℤ
  ℓ : ℤ
  deriving DecidableEq

def DInt.length (J : DInt) : ℝ := (2 : ℝ) ^ J.k
def DInt.set (J : DInt) : Set ℝ := Ico ((2 : ℝ) ^ J.k * J.ℓ) ((2 : ℝ) ^ J.k * (J.ℓ + 1))

/-- `Auto.Tile 1`: scale `k`, spatial position `ℓ`, frequency position `u`. -/
structure Tile1 where
  k : ℤ
  ℓ : ℤ
  u : ℤ
  deriving DecidableEq

def Tile1.I (P : Tile1) : DInt := ⟨P.k, P.ℓ⟩
/-- `ω_P = [2^{-k} u, 2^{-k}(u+1))`. -/
def Tile1.omega (P : Tile1) : Set ℝ :=
  Ico ((2 : ℝ) ^ (-P.k) * P.u) ((2 : ℝ) ^ (-P.k) * (P.u + 1))
/-- `c(I_P)`. -/
def Tile1.cI (P : Tile1) : ℝ := (2 : ℝ) ^ P.k * (P.ℓ + 1 / 2)
/-- `c(ω_P)`. -/
def Tile1.cω (P : Tile1) : ℝ := (2 : ℝ) ^ (-P.k) * (P.u + 1 / 2)
/-- `c(ω_{P(0)})`. -/
def Tile1.cω0 (P : Tile1) : ℝ := (2 : ℝ) ^ (-P.k) * (P.u + 1 / 4)
/-- Closed semi-tile `ω_{P(r)}` (`Auto.Tile.semi`). -/
def Tile1.semi (P : Tile1) (r : Fin 2) : Set ℝ :=
  Icc ((2 : ℝ) ^ (-P.k) * (P.u + (r : ℝ) / 2)) ((2 : ℝ) ^ (-P.k) * (P.u + ((r : ℝ) + 1) / 2))
/-- The selecting half `ω_P^+`: the half-open upper semi-tile (`Auto.Tile.semiHO`, `r = 1`). -/
def Tile1.upper (P : Tile1) : Set ℝ :=
  Ico ((2 : ℝ) ^ (-P.k) * (P.u + 1 / 2)) ((2 : ℝ) ^ (-P.k) * (P.u + 1))
/-- `Auto.Tile.le`: `I_P ⊆ I_Q` and `c(ω_Q) ∈ ω_P`. -/
def Tile1.le (P Q : Tile1) : Prop := P.I.set ⊆ Q.I.set ∧ Q.cω ∈ P.omega

/-- `Auto.IsTree`: every member is below the top; the top need not be a member. -/
def IsTree1 (top : Tile1) (T : Finset Tile1) : Prop := ∀ P ∈ T, P.le top
/-- `Auto.Is2Tree` with the selecting index `r = 1`. -/
def Is2Tree1 (top : Tile1) (T : Finset Tile1) : Prop :=
  IsTree1 top T ∧ ∀ P ∈ T, top.cω ∈ P.semi 1

/-- `Auto.eta1`: equal to one on `[-9/200, 9/200]`, supported in `(-1/20, 1/20)`. -/
def eta1 : ContDiffBump (0 : ℝ) := ⟨9 / 200, 1 / 20, by norm_num, by norm_num⟩
/-- `Auto.phi` in dimension one: `φ(x) = (2π)⁻¹ ∫ η₁(ξ) e^{ixξ} dξ`, so `φ̂ = η₁` in the
    upstream convention `f̂(ξ) = ∫ f(x) e^{-ixξ} dx`. -/
def phi (x : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) * ∫ ξ : ℝ, ((eta1 ξ : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * ξ : ℝ) : ℂ))
/-- `Auto.wavePhi` in dimension one:
    `φ_P(x) = e^{i x c(ω_{P(0)})} 2^{-k/2} φ((x - c(I_P)) / 2^k)`. -/
def wavePhi (P : Tile1) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x * P.cω0 : ℝ) : ℂ)) *
    ((((2 : ℝ) ^ P.k) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * phi ((x - P.cI) / (2 : ℝ) ^ P.k)

/-- The finite model sum `A_N f(x) = ∑_{P ∈ 𝒫} [f, φ_P] φ_P(x) 1_{ω_P^+}(N)`. -/
def modelSum (Ps : Finset Tile1) (N : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ P ∈ Ps, coeff f (wavePhi P) * wavePhi P x * (if N ∈ P.upper then 1 else 0)
/-- The finite model maximal operator `sup_N |A_N f(x)|` (dominates every selector). -/
def modelMaximal (Ps : Finset Tile1) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℝ, ENNReal.ofReal ‖modelSum Ps N f x‖
/-- The model form (eq:hunt-model)
    `B_𝒫(f,g) = ∑_P [f, φ_P] ∫ φ_P(x) 1_{ω_P^+}(N(x)) \overline{g(x)} dx`. -/
def modelForm (Ps : Finset Tile1) (N : ℝ → ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∑ P ∈ Ps, coeff f (wavePhi P) *
    ∫ x, wavePhi P x * (if N x ∈ P.upper then 1 else 0) * conj (g x)

/-- `S_T f(x) = (∑_{P ∈ T} |[f, φ_P]|² |I_P|⁻¹ 1_{I_P}(x))^{1/2}`. -/
def squareFn (T : Finset Tile1) (f : ℝ → ℂ) (x : ℝ) : ℝ :=
  Real.sqrt (∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 / P.I.length * ind P.I.set x)

/-- `Auto.energy` (also called "size"):
    `sup` over two-trees `T ⊆ S` with any top of `(|I_top|⁻¹ ∑_{P∈T} |[f,φ_P]|²)^{1/2}`. -/
def energy (f : ℝ → ℂ) (S : Finset Tile1) : ℝ≥0∞ :=
  ⨆ (top : Tile1) (T : Finset Tile1) (_ : T ⊆ S) (_ : Is2Tree1 top T),
    ENNReal.ofReal (Real.sqrt ((top.I.length)⁻¹ * ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2))

/-- `1_F` as a complex function. -/
def indC (F : Set ℝ) (y : ℝ) : ℂ := if y ∈ F then 1 else 0
/-- `Ω = {M 1_F > λ}` with the uncentered maximal function `maximal1`. -/
def exceptional (F : Set ℝ) (lam : ℝ) : Set ℝ :=
  {x | ENNReal.ofReal lam < maximal1 (indC F) x}

/-! ## The target operators -/

/-- `sup_N |∫_{-∞}^N f̂(ξ) e^{2πixξ} dξ|`, Fourier convention `exp(-2πixξ)`. -/
def oneSidedMaximal (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℝ, ENNReal.ofReal ‖∫ ξ in Iic N, fourier1 f ξ * character (x * ξ)‖

/-- Uncentered interval maximal function of an extended nonnegative function. -/
def maximalE (F : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b) (_ : x ∈ Icc a b),
    (∫⁻ y in Icc a b, F y) / ENNReal.ofReal (b - a)

/-! ### Elementary facts about `character` and the Fourier conventions -/

lemma h02_g_hasCompactSupport :
    HasCompactSupport (fun w : ℝ => ((eta1 ((2 * Real.pi) • w) : ℝ) : ℂ)) := by
  have h1 : HasCompactSupport (fun w : ℝ => (eta1 ((2 * Real.pi) • w) : ℝ)) :=
    eta1.hasCompactSupport.comp_smul (by positivity)
  exact h1.comp_left Complex.ofReal_zero

lemma h02_g_contDiff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℝ => ((eta1 ((2 * Real.pi) • w) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (eta1.contDiff.comp (contDiff_const_smul _))

/-- `w ↦ η₁(2π w)` as a Schwartz function. -/
def h02_gS : SchwartzMap ℝ ℂ := h02_g_hasCompactSupport.toSchwartzMap h02_g_contDiff

/-- `φ` as a Schwartz function. -/
def h02_phiS : SchwartzMap ℝ ℂ := 𝓕⁻ h02_gS

lemma h02_phi_eq (x : ℝ) : phi x = h02_phiS x := by
  have h1 : (h02_phiS : ℝ → ℂ) x = 𝓕⁻ (h02_gS : ℝ → ℂ) x := by
    rw [h02_phiS, SchwartzMap.fourierInv_coe]
  rw [h1, Real.fourierInv_eq']
  set G : ℝ → ℂ := fun ξ => ((eta1 ξ : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * ξ : ℝ) : ℂ))
  have h2 : (fun v : ℝ => Complex.exp ((↑(2 * Real.pi * inner ℝ v x) * Complex.I)) •
      (h02_gS : ℝ → ℂ) v) = fun v => G ((2 * Real.pi) * v) := by
    funext v
    have hg : (h02_gS : ℝ → ℂ) v = ((eta1 ((2 * Real.pi) • v) : ℝ) : ℂ) := rfl
    simp only [G, hg, smul_eq_mul]
    rw [mul_comm]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [h2, Measure.integral_comp_mul_left G (2 * Real.pi), phi]
  rw [abs_of_pos (by positivity), Complex.real_smul]
  simp only [G]; push_cast; ring

lemma h02_phi_continuous : Continuous phi := by
  have : phi = (h02_phiS : ℝ → ℂ) := funext h02_phi_eq
  rw [this]; exact h02_phiS.continuous

/-- Decay of order four of the generator. -/
lemma h02_phi_decay : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, ‖phi x‖ ≤ K * ((1 + |x|) ^ 4)⁻¹ := by
  set K0 := 2 ^ 4 * (Finset.Iic ((4, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) h02_phiS
  refine ⟨K0 + 1, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((4, 0) : ℕ × ℕ))
    (k := 4) (n := 0) le_rfl le_rfl h02_phiS x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have h' : (1 + |x|) ^ 4 * ‖h02_phiS x‖ ≤ K0 := h
  rw [h02_phi_eq, le_mul_inv_iff₀ (by positivity)]
  nlinarith [h', norm_nonneg (h02_phiS x), pow_pos (by positivity : (0:ℝ) < 1 + |x|) 4]

/-! ### Packet bounds -/

lemma h02_len_pos (J : DInt) : 0 < J.length := by unfold DInt.length; positivity

lemma h02_norm_wavePhi (P : Tile1) (y : ℝ) :
    ‖wavePhi P y‖ = (Real.sqrt P.I.length)⁻¹ * ‖phi ((y - P.cI) / P.I.length)‖ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ P.k := by positivity
  simp only [wavePhi, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  rfl

lemma h02_packet_decay : ∃ K : ℝ, 0 < K ∧ ∀ (P : Tile1) (y : ℝ),
    ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹ := by
  obtain ⟨K, hK, hdec⟩ := h02_phi_decay
  refine ⟨K, hK, fun P y => ?_⟩
  have hl := h02_len_pos P.I
  rw [h02_norm_wavePhi]
  have h1 := hdec ((y - P.cI) / P.I.length)
  rw [abs_div, abs_of_pos hl] at h1
  calc (Real.sqrt P.I.length)⁻¹ * ‖phi ((y - P.cI) / P.I.length)‖
      ≤ (Real.sqrt P.I.length)⁻¹ * (K * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

lemma h02_wavePhi_continuous (P : Tile1) : Continuous (wavePhi P) := by
  unfold wavePhi
  refine (Continuous.mul ?_ continuous_const).mul ?_
  · fun_prop
  · exact h02_phi_continuous.comp ((continuous_id.sub continuous_const).div_const _)

/-! ### The Calderón--Zygmund core -/

theorem h02_m03 (d : ℕ) :
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        [CompleteSpace H]
        (V : Lp ℂ 2 (volume : Measure (X d)) →L[ℂ] Lp H 2 (volume : Measure (X d)))
        (K : X d → X d → H) (A B : ℝ),
        ‖V‖ ≤ B → 0 ≤ A → StronglyMeasurable (Function.uncurry K) →
        KernelRepresents V K → HormanderInput ((d : ℝ) + 1) A K →
        ∀ f : X d → ℂ, MemLp f 2 volume → Integrable f → ∀ a : ℝ, 0 < a →
          volume {x | a < ‖(V (asL2 f) : X d → H) x‖} ≤
            ENNReal.ofReal (m03C d * (1 + A + B ^ 2) / a) * ∫⁻ y, ‖f y‖ₑ := by
  intro H _ _ _ _ V K A B hB hA hK hrep hH f hf2 hf1 a ha
  have hset : {x | a < ‖(V (asL2 f) : X d → H) x‖} =
      {x | ENNReal.ofReal a < ‖(V (asL2 f) : X d → H) x‖ₑ} := by
    ext x
    change a < ‖_‖ ↔ ENNReal.ofReal a < ‖_‖ₑ
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => ⟨h, ha.trans h⟩, fun h => h.1⟩
  rw [hset]
  exact m03_weak V K A B hB hA hK hrep hH f hf2 hf1 a ha

/-! ### Fourier representation of the packets -/

/-- The (Mathlib-convention) Fourier transform of `φ_P`. -/
def h02_G (P : Tile1) (w : ℝ) : ℂ :=
  ((Real.sqrt P.I.length : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * ((P.cI * (2 * Real.pi * w - P.cω0) : ℝ) : ℂ))) *
    ((eta1 (P.I.length * (2 * Real.pi * w - P.cω0)) : ℝ) : ℂ)

lemma h02_F_eq (P : Tile1) (y w : ℝ) :
    Complex.exp (↑(2 * Real.pi * inner ℝ (w + P.cω0 / (2 * Real.pi)) y) * Complex.I) •
      h02_G P (w + P.cω0 / (2 * Real.pi)) =
    (Complex.exp (Complex.I * ((y * P.cω0 : ℝ) : ℂ)) * ((Real.sqrt P.I.length : ℝ) : ℂ)) *
      (((eta1 (2 * Real.pi * P.I.length * w) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((y - P.cI) / P.I.length * (2 * Real.pi * P.I.length * w) : ℝ) : ℂ))) := by
  have hh : 0 < P.I.length := h02_len_pos _
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [h02_G, smul_eq_mul]
  have ha1 : 2 * Real.pi * (w + P.cω0 / (2 * Real.pi)) - P.cω0 = 2 * Real.pi * w := by
    field_simp; ring
  rw [ha1, show P.I.length * (2 * Real.pi * w) = 2 * Real.pi * P.I.length * w by ring]
  have hh' : ((P.I.length : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi' : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hexp : Complex.exp (↑(2 * Real.pi * inner ℝ (w + P.cω0 / (2 * Real.pi)) y) * Complex.I) *
      Complex.exp (-(Complex.I * ↑(P.cI * (2 * Real.pi * w)))) =
      Complex.exp (Complex.I * ↑(y * P.cω0)) *
        Complex.exp (Complex.I * ↑((y - P.cI) / P.I.length * (2 * Real.pi * P.I.length * w))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    field_simp
    ring
  linear_combination (((Real.sqrt P.I.length : ℝ) : ℂ) *
    ((eta1 (2 * Real.pi * P.I.length * w) : ℝ) : ℂ)) * hexp

lemma h02_wavePhi_eq (P : Tile1) (y : ℝ) : wavePhi P y = 𝓕⁻ (h02_G P) y := by
  have hh : 0 < P.I.length := h02_len_pos _
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.fourierInv_eq']
  set F : ℝ → ℂ := fun w => Complex.exp (↑(2 * Real.pi * inner ℝ w y) * Complex.I) • h02_G P w
    with hF
  rw [← integral_add_right_eq_self F (P.cω0 / (2 * Real.pi))]
  set g : ℝ → ℂ := fun v => ((eta1 v : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((y - P.cI) / P.I.length * v : ℝ) : ℂ)) with hg
  set E : ℂ := Complex.exp (Complex.I * ((y * P.cω0 : ℝ) : ℂ)) *
    ((Real.sqrt P.I.length : ℝ) : ℂ) with hE
  have e1 : (fun w => F (w + P.cω0 / (2 * Real.pi))) =
      fun w => E * g ((2 * Real.pi * P.I.length) * w) := by
    funext w
    simp only [hF, hg, hE]
    exact h02_F_eq P y w
  rw [e1, Measure.integral_comp_mul_left (fun v => E * g v), integral_const_mul,
    abs_of_pos (by positivity), Complex.real_smul]
  have hs : 0 < Real.sqrt P.I.length := Real.sqrt_pos.2 hh
  have hrp : ((2 : ℝ) ^ P.k) ^ (-(1 / 2 : ℝ)) = (Real.sqrt P.I.length)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; rfl
  simp only [wavePhi, phi, hrp, hE, hg]
  have hsq : (Real.sqrt P.I.length) * (Real.sqrt P.I.length) = P.I.length :=
    Real.mul_self_sqrt hh.le
  have hcs : ((Real.sqrt P.I.length : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hch : ((P.I.length : ℝ) : ℂ) =
      ((Real.sqrt P.I.length : ℝ) : ℂ) * ((Real.sqrt P.I.length : ℝ) : ℂ) := by
    exact_mod_cast hsq.symm
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hlen : (2 : ℝ) ^ P.k = P.I.length := rfl
  rw [hlen]
  push_cast
  rw [hch]
  field_simp

lemma h02_eta1_ne_zero {x : ℝ} (h : eta1 x ≠ 0) : |x| < 1 / 20 := by
  have : x ∈ Function.support eta1 := h
  rw [eta1.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
  exact this

lemma h02_G_ne_zero {P : Tile1} {w : ℝ} (h : h02_G P w ≠ 0) :
    |P.I.length * (2 * Real.pi * w - P.cω0)| < 1 / 20 := by
  apply h02_eta1_ne_zero
  intro h0
  apply h
  simp [h02_G, h0]

lemma h02_G_hasCompactSupport (P : Tile1) : HasCompactSupport (h02_G P) := by
  have hh := h02_len_pos P.I
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine HasCompactSupport.intro (K := Icc ((P.cω0 - 1 / P.I.length) / (2 * Real.pi))
    ((P.cω0 + 1 / P.I.length) / (2 * Real.pi))) isCompact_Icc fun w hw => ?_
  by_contra hne
  apply hw
  have h1 := h02_G_ne_zero hne
  rw [abs_mul, abs_of_pos hh] at h1
  have h2 : |2 * Real.pi * w - P.cω0| ≤ 1 / P.I.length := by
    rw [le_div_iff₀ hh]; nlinarith [abs_nonneg (2 * Real.pi * w - P.cω0)]
  have h3 := abs_le.1 h2
  constructor
  · rw [div_le_iff₀ hpi]; linarith [h3.1]
  · rw [le_div_iff₀ hpi]; linarith [h3.2]

lemma h02_G_contDiff (P : Tile1) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h02_G P) := by
  unfold h02_G
  have haff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℝ => 2 * Real.pi * w - P.cω0) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  refine (contDiff_const.mul ?_).mul ?_
  · refine Complex.contDiff_exp.comp ?_
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul haff))).neg
  · exact Complex.ofRealCLM.contDiff.comp (eta1.contDiff.comp (contDiff_const.mul haff))

def h02_GS (P : Tile1) : SchwartzMap ℝ ℂ :=
  (h02_G_hasCompactSupport P).toSchwartzMap (h02_G_contDiff P)

def h02_PhiS (P : Tile1) : SchwartzMap ℝ ℂ := 𝓕⁻ (h02_GS P)

lemma h02_PhiS_eq (P : Tile1) : (h02_PhiS P : ℝ → ℂ) = wavePhi P := by
  funext y
  rw [h02_PhiS, SchwartzMap.fourierInv_coe, h02_wavePhi_eq]
  rfl

lemma h02_fourier_PhiS (P : Tile1) : 𝓕 (h02_PhiS P) = h02_GS P := by
  rw [h02_PhiS, FourierInvPair.fourier_fourierInv_eq]

/-- Packets with disjoint Fourier supports are orthogonal. -/
lemma h02_orth (P Q : Tile1) (h : ∀ w, h02_G P w = 0 ∨ h02_G Q w = 0) :
    coeff (wavePhi P) (wavePhi Q) = 0 := by
  have e := SchwartzMap.integral_inner_fourier_fourier (h02_PhiS Q) (h02_PhiS P)
  rw [h02_fourier_PhiS, h02_fourier_PhiS] at e
  unfold coeff
  have e2 : (fun x => wavePhi P x * conj (wavePhi Q x)) =
      fun x => inner ℂ ((h02_PhiS Q) x) ((h02_PhiS P) x) := by
    funext x
    rw [← h02_PhiS_eq, ← h02_PhiS_eq, RCLike.inner_apply, mul_comm]
  rw [e2, ← e]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
  change inner ℂ (h02_G Q w) (h02_G P w) = 0
  rw [RCLike.inner_apply]
  rcases h w with h0 | h0 <;> simp [h0]

lemma h02_set_eq_cell (k ℓ : ℤ) :
    Ico ((2 : ℝ) ^ k * ℓ) ((2 : ℝ) ^ k * (ℓ + 1)) = (Cell.mk k ℓ 0).set := by
  simp only [Cell.set, Cell.left, Cell.length, pow2]
  (congr 1 <;> simp); ring

/-- In a two-tree, a coarser tile's frequency interval lies in the upper half of a finer
    tile's frequency interval. -/
lemma h02_omega_upper {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) {P Q : Tile1}
    (hP : P ∈ T) (hQ : Q ∈ T) (hk : Q.k < P.k) :
    (2 : ℝ) ^ (-Q.k) * (Q.u + 1 / 2) ≤ (2 : ℝ) ^ (-P.k) * P.u := by
  have hωP := (h2.1 P hP).2
  have hωQ := (h2.1 Q hQ).2
  have hsQ := h2.2 Q hQ
  simp only [Tile1.omega, mem_Ico] at hωP hωQ
  simp only [Tile1.semi, mem_Icc] at hsQ
  norm_num at hsQ
  simp only [← zpow_neg] at hsQ
  have hup : top.cω ∈ (Cell.mk (-Q.k - 1) (2 * Q.u + 1) 0).set := by
    rw [← h02_set_eq_cell]
    have e1 : (2 : ℝ) ^ (-Q.k - 1) = (2 : ℝ) ^ (-Q.k) / 2 := by
      rw [zpow_sub₀ (by norm_num), zpow_one]
    rw [e1]; push_cast
    constructor <;> nlinarith [hsQ.1, hωQ.2]
  have hin : top.cω ∈ (Cell.mk (-P.k) P.u 0).set := by
    rw [← h02_set_eq_cell]; exact hωP
  rcases Cell.nested_aux ⟨-P.k, P.u, 0⟩ ⟨-Q.k - 1, 2 * Q.u + 1, 0⟩ rfl (by simp; omega)
    with hd | hs
  · exact absurd hup (Set.disjoint_left.1 hd hin)
  · have hl : (2 : ℝ) ^ (-P.k) * P.u ∈ (Cell.mk (-P.k) P.u 0).set := by
      rw [← h02_set_eq_cell]
      have : (0 : ℝ) < (2 : ℝ) ^ (-P.k) := by positivity
      exact ⟨le_rfl, by nlinarith⟩
    have := hs hl
    rw [← h02_set_eq_cell] at this
    have e1 : (2 : ℝ) ^ (-Q.k - 1) = (2 : ℝ) ^ (-Q.k) / 2 := by
      rw [zpow_sub₀ (by norm_num), zpow_one]
    rw [e1] at this; push_cast at this
    nlinarith [this.1]

lemma h02_G_bounds {P : Tile1} {w : ℝ} (h : h02_G P w ≠ 0) :
    (2 : ℝ) ^ (-P.k) * (P.u + 1 / 5) < 2 * Real.pi * w ∧
      2 * Real.pi * w < (2 : ℝ) ^ (-P.k) * (P.u + 3 / 10) := by
  have h1 := abs_lt.1 (h02_G_ne_zero h)
  have hp : (2 : ℝ) ^ P.k * (2 : ℝ) ^ (-P.k) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-P.k) := by positivity
  have hlen : P.I.length = (2 : ℝ) ^ P.k := rfl
  have hc : P.I.length * (2 * Real.pi * w - P.cω0) =
      (2 : ℝ) ^ P.k * (2 * Real.pi * w) - (P.u + 1 / 4) := by
    simp only [hlen, Tile1.cω0]; linear_combination (-((P.u : ℝ) + 1 / 4)) * hp
  rw [hc] at h1
  set ζ := 2 * Real.pi * w
  have e : ζ = (2 : ℝ) ^ (-P.k) * ((2 : ℝ) ^ P.k * ζ) := by
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-P.k)), hp, one_mul]
  constructor
  · rw [e]; apply mul_lt_mul_of_pos_left _ hpos; linarith [h1.1]
  · rw [e]; apply mul_lt_mul_of_pos_left _ hpos; linarith [h1.2]

lemma h02_tree_orth {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) {P Q : Tile1}
    (hP : P ∈ T) (hQ : Q ∈ T) (hk : P.k ≠ Q.k) :
    coeff (wavePhi P) (wavePhi Q) = 0 := by
  apply h02_orth
  intro w
  by_contra hc
  push Not at hc
  have bP := h02_G_bounds hc.1
  have bQ := h02_G_bounds hc.2
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · have := h02_omega_upper h2 hQ hP hlt
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-Q.k) := by positivity
    have hpos' : (0 : ℝ) < (2 : ℝ) ^ (-P.k) := by positivity
    nlinarith [bP.2, bQ.1]
  · have := h02_omega_upper h2 hP hQ hlt
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-Q.k) := by positivity
    have hpos' : (0 : ℝ) < (2 : ℝ) ^ (-P.k) := by positivity
    nlinarith [bP.1, bQ.2]

/-! ### The two-tree Bessel inequality -/

lemma h02_integrable_w2 : Integrable (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

/-- `∫ (1+|t|)^{-2}`. -/
def h02_I2 : ℝ := ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹

lemma h02_I2_nonneg : 0 ≤ h02_I2 := integral_nonneg fun t => by positivity

lemma h02_integral_w2 (a h : ℝ) (hh : 0 < h) :
    ∫ y : ℝ, ((1 + |y - a| / h) ^ 2)⁻¹ = h * h02_I2 := by
  have e : (fun y : ℝ => ((1 + |y - a| / h) ^ 2)⁻¹) =
      fun y => (fun t : ℝ => ((1 + |t / h|) ^ 2)⁻¹) (y - a) := by
    funext y; show _ = ((1 + |(y - a) / h|) ^ 2)⁻¹; rw [abs_div, abs_of_pos hh]
  rw [e, integral_sub_right_eq_self (fun t : ℝ => ((1 + |t / h|) ^ 2)⁻¹) a,
    Measure.integral_comp_div (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) h, abs_of_pos hh, smul_eq_mul]
  rfl

lemma h02_integrable_w2_shift (a h : ℝ) (hh : 0 < h) :
    Integrable (fun y : ℝ => ((1 + |y - a| / h) ^ 2)⁻¹) := by
  have h1 := (h02_integrable_w2.comp_div hh.ne').comp_sub_right a
  refine h1.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [abs_div, abs_of_pos hh]

lemma h02_w_prod (s t D : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hD0 : 0 ≤ D) (hD : D ≤ s + t) :
    ((1 + s) ^ 4)⁻¹ * ((1 + t) ^ 4)⁻¹ ≤ ((1 + D) ^ 2)⁻¹ * ((1 + s) ^ 2)⁻¹ := by
  rw [← mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have h1 : 1 + D ≤ (1 + s) * (1 + t) := by nlinarith
  have h2 : (1 + D) ^ 2 ≤ ((1 + s) * (1 + t)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
  have h4 : 0 ≤ (1 + s) ^ 2 := by positivity
  calc (1 + D) ^ 2 * (1 + s) ^ 2 ≤ ((1 + s) * (1 + t)) ^ 2 * ((1 + s) ^ 2 * (1 + t) ^ 2) :=
        mul_le_mul h2 (le_mul_of_one_le_right h4 h3) h4 (by positivity)
    _ = (1 + s) ^ 4 * (1 + t) ^ 4 := by ring

lemma h02_same_scale_coeff (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (P Q : Tile1) (hk : P.k = Q.k) :
    ‖coeff (wavePhi P) (wavePhi Q)‖ ≤ K ^ 2 * h02_I2 * ((1 + |(P.ℓ : ℝ) - Q.ℓ|) ^ 2)⁻¹ := by
  have hh : 0 < P.I.length := h02_len_pos _
  have hlQ : Q.I.length = P.I.length := by simp [DInt.length, Tile1.I, hk]
  set h := P.I.length with hhd
  set D := |(P.ℓ : ℝ) - Q.ℓ| with hD
  have hDa : |P.cI - Q.cI| / h = D := by
    have : P.cI - Q.cI = h * ((P.ℓ : ℝ) - Q.ℓ) := by
      simp only [Tile1.cI, hhd, DInt.length, Tile1.I, hk]; ring
    rw [this, abs_mul, abs_of_pos hh, hD]; field_simp
  have hs : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have hspos : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  unfold coeff
  have hbound : ∀ y, ‖wavePhi P y * conj (wavePhi Q y)‖ ≤
      K ^ 2 * h⁻¹ * ((1 + D) ^ 2)⁻¹ * ((1 + |y - P.cI| / h) ^ 2)⁻¹ := by
    intro y
    rw [norm_mul, RCLike.norm_conj]
    have h1 := hK P y
    have h2 := hK Q y
    rw [hlQ] at h2
    have hsP : 0 ≤ |y - P.cI| / h := by positivity
    have hsQ : 0 ≤ |y - Q.cI| / h := by positivity
    have htri : D ≤ |y - P.cI| / h + |y - Q.cI| / h := by
      rw [← hDa, ← add_div]
      apply div_le_div_of_nonneg_right _ hh.le
      calc |P.cI - Q.cI| = |(y - Q.cI) - (y - P.cI)| := by ring_nf
        _ ≤ |y - Q.cI| + |y - P.cI| := abs_sub _ _
        _ = _ := by ring
    have hw := h02_w_prod _ _ D hsP hsQ (abs_nonneg _) htri
    calc ‖wavePhi P y‖ * ‖wavePhi Q y‖
        ≤ (K * (Real.sqrt h)⁻¹ * ((1 + |y - P.cI| / h) ^ 4)⁻¹) *
            (K * (Real.sqrt h)⁻¹ * ((1 + |y - Q.cI| / h) ^ 4)⁻¹) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K ^ 2 * h⁻¹ * (((1 + |y - P.cI| / h) ^ 4)⁻¹ * ((1 + |y - Q.cI| / h) ^ 4)⁻¹) := by
          have hinv : (Real.sqrt h)⁻¹ * (Real.sqrt h)⁻¹ = h⁻¹ := by rw [← mul_inv, hs]
          rw [← hinv]; ring
      _ ≤ K ^ 2 * h⁻¹ * (((1 + D) ^ 2)⁻¹ * ((1 + |y - P.cI| / h) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le
    ((h02_integrable_w2_shift P.cI h hh).const_mul (K ^ 2 * h⁻¹ * ((1 + D) ^ 2)⁻¹))
    (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul, h02_integral_w2 _ _ hh]
  field_simp

/-- Bessel's inequality from a Schur bound on the Gram matrix. -/
lemma h02_abs_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    (s : Finset ι) (v : ι → E) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ c : ι → ℂ, ∑ P ∈ s, ∑ Q ∈ s, ‖c P‖ * ‖c Q‖ * ‖inner ℂ (v P) (v Q)‖ ≤
      M * ∑ P ∈ s, ‖c P‖ ^ 2) (f : E) :
    ∑ P ∈ s, ‖inner ℂ (v P) f‖ ^ 2 ≤ M * ‖f‖ ^ 2 := by
  set c : ι → ℂ := fun P => inner ℂ (v P) f with hc
  set g : E := ∑ P ∈ s, c P • v P with hg
  set S := ∑ P ∈ s, ‖c P‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun P _ => sq_nonneg _
  have h1 : inner ℂ g f = (S : ℂ) := by
    rw [hg, sum_inner, hS]
    push_cast
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [inner_smul_left, Complex.conj_mul']
  have h2 : ‖g‖ ^ 2 ≤ M * S := by
    have e : ‖g‖ ^ 2 = (inner ℂ g g).re := by
      exact @norm_sq_eq_re_inner ℂ _ _ _ _ g
    rw [e]
    have e2 : inner ℂ g g = ∑ P ∈ s, ∑ Q ∈ s, conj (c P) * c Q * inner ℂ (v P) (v Q) := by
      rw [hg, sum_inner]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [inner_smul_left, inner_smul_right]; ring
    rw [e2]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun P _ => norm_sum_le _ _) ?_
    refine le_trans (le_of_eq ?_) (hM c)
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  have h3 : S ≤ ‖g‖ * ‖f‖ := by
    have : S = (inner ℂ g f).re := by rw [h1]; simp
    rw [this]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases hS0.lt_or_eq with hpos | h0
  · have h4 : S ^ 2 ≤ M * S * ‖f‖ ^ 2 := by
      calc S ^ 2 ≤ (‖g‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ hS0 h3 2
        _ = ‖g‖ ^ 2 * ‖f‖ ^ 2 := by ring
        _ ≤ M * S * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    nlinarith
  · rw [← h0]; positivity

lemma h02_summable : Summable (fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹) := by
  have h1 : Summable (fun m : ℤ => 1 / (m : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 (by norm_num)
  have h2 : Summable (fun m : ℤ => if m = 0 then (1 : ℝ) else 0) :=
    (hasSum_single 0 fun m hm => ite_eq_right_iff.2 (fun h => absurd h hm)).summable
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h1.add h2)
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ite_false, add_zero]
    have hm' : (0 : ℝ) < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
    rw [one_div, show ((m : ℝ)) ^ 2 = |(m : ℝ)| ^ 2 from (sq_abs _).symm]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm'.le (by linarith) 2)

/-- `∑_{m ∈ ℤ} (1+|m|)^{-2}`. -/
def h02_S0 : ℝ := ∑' m : ℤ, ((1 + |(m : ℝ)|) ^ 2)⁻¹

lemma h02_S0_nonneg : 0 ≤ h02_S0 := tsum_nonneg fun m => by positivity

lemma h02_same_scale_eq {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) {P Q : Tile1}
    (hP : P ∈ T) (hQ : Q ∈ T) (hk : P.k = Q.k) (hl : P.ℓ = Q.ℓ) : P = Q := by
  have hωP := (h2.1 P hP).2
  have hωQ := (h2.1 Q hQ).2
  obtain ⟨k1, l1, u1⟩ := P
  obtain ⟨k2, l2, u2⟩ := Q
  simp only at hk hl
  subst hk; subst hl
  simp only [Tile1.omega] at hωP hωQ
  rw [h02_set_eq_cell] at hωP hωQ
  have hu := Cell.index_unique (-k1) 0 _ u1 u2 hωP hωQ
  subst hu; rfl

lemma h02_gram (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) (c : Tile1 → ℂ) :
    ∑ P ∈ T, ∑ Q ∈ T, ‖c P‖ * ‖c Q‖ * ‖coeff (wavePhi Q) (wavePhi P)‖ ≤
      (K ^ 2 * h02_I2 * h02_S0) * ∑ P ∈ T, ‖c P‖ ^ 2 := by
  set a : Tile1 → Tile1 → ℝ := fun P Q =>
    if P.k = Q.k then K ^ 2 * h02_I2 * ((1 + |(P.ℓ : ℝ) - Q.ℓ|) ^ 2)⁻¹ else 0 with ha
  have ha0 : ∀ P Q, 0 ≤ a P Q := fun P Q => by
    simp only [ha]; split_ifs
    · have := h02_I2_nonneg; positivity
    · exact le_rfl
  have hsymm : ∀ P Q, a P Q = a Q P := fun P Q => by
    simp only [ha, eq_comm (a := P.k), abs_sub_comm (P.ℓ : ℝ)]
  have hle : ∀ P ∈ T, ∀ Q ∈ T, ‖coeff (wavePhi Q) (wavePhi P)‖ ≤ a P Q := by
    intro P hP Q hQ
    simp only [ha]
    split_ifs with hk
    · rw [abs_sub_comm]; exact h02_same_scale_coeff K hK0 hK Q P hk.symm
    · rw [h02_tree_orth h2 hQ hP (Ne.symm hk), norm_zero]
  have hrow : ∀ P ∈ T, ∑ Q ∈ T, a P Q ≤ K ^ 2 * h02_I2 * h02_S0 := by
    intro P hP
    have e : ∑ Q ∈ T, a P Q = K ^ 2 * h02_I2 *
        ∑ Q ∈ T.filter (fun Q ↦ P.k = Q.k), ((1 + |(P.ℓ : ℝ) - Q.ℓ|) ^ 2)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by have := h02_I2_nonneg; positivity)
    have hinj : Set.InjOn (fun Q : Tile1 => Q.ℓ - P.ℓ) (T.filter (fun Q ↦ P.k = Q.k)) := by
      intro Q1 hQ1 Q2 hQ2 h
      have h1 := Finset.mem_filter.1 hQ1
      have h2' := Finset.mem_filter.1 hQ2
      exact h02_same_scale_eq h2 h1.1 h2'.1 (h1.2.symm.trans h2'.2) (by simpa using h)
    have e2 : ∑ Q ∈ T.filter (fun Q ↦ P.k = Q.k), ((1 + |(P.ℓ : ℝ) - Q.ℓ|) ^ 2)⁻¹ =
        ∑ m ∈ (T.filter (fun Q ↦ P.k = Q.k)).image (fun Q : Tile1 => Q.ℓ - P.ℓ),
          ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun Q _ => ?_
      push_cast; rw [abs_sub_comm]
    rw [e2]
    exact h02_summable.sum_le_tsum _ fun m _ => by positivity
  calc ∑ P ∈ T, ∑ Q ∈ T, ‖c P‖ * ‖c Q‖ * ‖coeff (wavePhi Q) (wavePhi P)‖
      ≤ ∑ P ∈ T, ∑ Q ∈ T, (‖c P‖ ^ 2 / 2 * a P Q + ‖c Q‖ ^ 2 / 2 * a P Q) := by
        refine Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun Q hQ => ?_
        have h1 := hle P hP Q hQ
        have h3 : ‖c P‖ * ‖c Q‖ ≤ ‖c P‖ ^ 2 / 2 + ‖c Q‖ ^ 2 / 2 := by
          nlinarith [sq_nonneg (‖c P‖ - ‖c Q‖)]
        calc ‖c P‖ * ‖c Q‖ * ‖coeff (wavePhi Q) (wavePhi P)‖ ≤ ‖c P‖ * ‖c Q‖ * a P Q :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (‖c P‖ ^ 2 / 2 + ‖c Q‖ ^ 2 / 2) * a P Q :=
              mul_le_mul_of_nonneg_right h3 (ha0 P Q)
          _ = _ := by ring
    _ = ∑ P ∈ T, ‖c P‖ ^ 2 * ∑ Q ∈ T, a P Q := by
        rw [Finset.sum_congr rfl fun P _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun P Q => ‖c Q‖ ^ 2 / 2 * a P Q)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hsymm Q P]; ring
    _ ≤ ∑ P ∈ T, ‖c P‖ ^ 2 * (K ^ 2 * h02_I2 * h02_S0) :=
        Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hrow P hP) (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun P _ => by ring

lemma h02_inner_toLp {g h : ℝ → ℂ} (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    inner ℂ (hg.toLp g) (hh.toLp h) = coeff h g := by
  rw [L2.inner_def]
  unfold coeff
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with a h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

lemma h02_memLp_wavePhi (P : Tile1) : MemLp (wavePhi P) 2 volume := by
  rw [← h02_PhiS_eq]; exact (h02_PhiS P).memLp 2

/-- The two-tree Bessel inequality. -/
lemma h02_bessel : ∃ M : ℝ, 0 ≤ M ∧ ∀ (top : Tile1) (T : Finset Tile1), Is2Tree1 top T →
    ∀ f : ℝ → ℂ, MemLp f 2 volume →
      ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 ≤ M * (eLpNorm f 2 volume).toReal ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := h02_packet_decay
  refine ⟨K ^ 2 * h02_I2 * h02_S0, by have := h02_I2_nonneg; have := h02_S0_nonneg; positivity,
    fun top T h2 f hf => ?_⟩
  have h := h02_abs_bessel T (fun P => (h02_memLp_wavePhi P).toLp (wavePhi P))
    (K ^ 2 * h02_I2 * h02_S0) (by have := h02_I2_nonneg; have := h02_S0_nonneg; positivity)
    (fun c => by
      simp only [h02_inner_toLp]
      exact h02_gram K hK0 hK h2 c) (hf.toLp f)
  simp only [h02_inner_toLp, Lp.norm_toLp] at h
  exact h

/-! ### The vector-valued operator on `X 1` -/

lemma h02_norm_exp_neg (r : ℝ) : ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (r : ℂ)) = Complex.I * ((-r : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

/-- The demodulated packet `e^{-iξt} φ_P(t)`. -/
def h02_psi (ξ : ℝ) (P : Tile1) (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((t * ξ : ℝ) : ℂ))) * wavePhi P t

lemma h02_norm_psi (ξ : ℝ) (P : Tile1) (t : ℝ) : ‖h02_psi ξ P t‖ = ‖wavePhi P t‖ := by
  rw [h02_psi, norm_mul, h02_norm_exp_neg, one_mul]

lemma h02_psi_continuous (ξ : ℝ) (P : Tile1) : Continuous (h02_psi ξ P) := by
  unfold h02_psi
  exact (Complex.continuous_exp.comp (by fun_prop)).mul (h02_wavePhi_continuous P)

lemma h02_memLp_psi (ξ : ℝ) (P : Tile1) : MemLp (h02_psi ξ P) 2 volume := by
  refine (h02_memLp_wavePhi P).of_le (h02_psi_continuous ξ P).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [h02_norm_psi]

lemma h02_memLp_psiE (ξ : ℝ) (P : Tile1) :
    MemLp (fun x : X 1 => h02_psi ξ P (m02E1 x)) 2 volume :=
  (h02_memLp_psi ξ P).comp_measurePreserving m02_E1_mp

/-- The output vector `u_P(x) = |I_P|^{-1/2} 1_{I_P}(x) e_P`. -/
def h02_u (T : Finset Tile1) (P : T) (x : X 1) : EuclideanSpace ℂ T :=
  (m02E1 ⁻¹' (P : Tile1).I.set).indicator
    (fun _ => EuclideanSpace.single P (((Real.sqrt (P : Tile1).I.length)⁻¹ : ℝ) : ℂ)) x

lemma h02_measurableSet_pre (P : Tile1) : MeasurableSet (m02E1 ⁻¹' P.I.set) :=
  m02E1.measurable measurableSet_Ico

lemma h02_volume_pre (P : Tile1) : volume (m02E1 ⁻¹' P.I.set) = ENNReal.ofReal P.I.length := by
  have hm : MeasurableSet P.I.set := measurableSet_Ico
  rw [m02_E1_mp.measure_preimage hm.nullMeasurableSet]
  simp only [DInt.set, Real.volume_Ico, DInt.length, Tile1.I]
  congr 1; ring

lemma h02_memLp_u (T : Finset Tile1) (P : T) : MemLp (h02_u T P) 2 volume := by
  unfold h02_u
  exact memLp_indicator_const 2 (h02_measurableSet_pre P).nullMeasurableSet _
    (Or.inr (by rw [h02_volume_pre]; exact ENNReal.ofReal_ne_top))

/-- The operator `V F = ∑_P ⟪ψ_P, F⟫ u_P`. -/
def h02_V (T : Finset Tile1) (ξ : ℝ) :
    Lp ℂ 2 (volume : Measure (X 1)) →L[ℂ] Lp (EuclideanSpace ℂ T) 2 (volume : Measure (X 1)) :=
  ∑ P : T, (innerSL ℂ ((h02_memLp_psiE ξ P).toLp _)).smulRight ((h02_memLp_u T P).toLp _)

lemma h02_V_apply (T : Finset Tile1) (ξ : ℝ) (F : Lp ℂ 2 (volume : Measure (X 1))) :
    h02_V T ξ F = ∑ P : T, inner ℂ ((h02_memLp_psiE ξ P).toLp _) F •
      (h02_memLp_u T P).toLp _ := by
  simp [h02_V, ContinuousLinearMap.smulRight_apply]

lemma h02_inner_u (T : Finset Tile1) (P Q : T) :
    inner ℂ ((h02_memLp_u T P).toLp (h02_u T P)) ((h02_memLp_u T Q).toLp (h02_u T Q)) =
      if P = Q then 1 else 0 := by
  rw [L2.inner_def]
  have e : ∀ᵐ x ∂(volume : Measure (X 1)),
      inner ℂ (((h02_memLp_u T P).toLp (h02_u T P) : X 1 → EuclideanSpace ℂ T) x)
        (((h02_memLp_u T Q).toLp (h02_u T Q) : X 1 → EuclideanSpace ℂ T) x) =
      if P = Q then (m02E1 ⁻¹' (P : Tile1).I.set).indicator
        (fun _ => (((P : Tile1).I.length)⁻¹ : ℂ)) x else 0 := by
    filter_upwards [(h02_memLp_u T P).coeFn_toLp, (h02_memLp_u T Q).coeFn_toLp] with x h1 h2
    rw [h1, h2]
    unfold h02_u
    by_cases hPQ : P = Q
    · subst hPQ
      simp only [ite_true]
      by_cases hx : x ∈ m02E1 ⁻¹' (P : Tile1).I.set
      · rw [indicator_of_mem hx, indicator_of_mem hx,
          EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_left rfl]
        have hl := h02_len_pos (P : Tile1).I
        have hs : Real.sqrt (P : Tile1).I.length * Real.sqrt (P : Tile1).I.length =
            (P : Tile1).I.length := Real.mul_self_sqrt hl.le
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, hs]; push_cast; ring
      · simp [indicator_of_notMem hx]
    · simp only [hPQ, ite_false]
      by_cases hx : x ∈ m02E1 ⁻¹' (P : Tile1).I.set
      · rw [indicator_of_mem hx]
        by_cases hy : x ∈ m02E1 ⁻¹' (Q : Tile1).I.set
        · rw [indicator_of_mem hy, EuclideanSpace.inner_single_left,
            PiLp.single_apply, ite_eq_right hPQ, mul_zero]
        · rw [indicator_of_notMem hy, inner_zero_right]
      · rw [indicator_of_notMem hx, inner_zero_left]
  rw [integral_congr_ae e]
  split_ifs
  · rw [integral_indicator_const _ (h02_measurableSet_pre _), Measure.real, h02_volume_pre,
      ENNReal.toReal_ofReal (h02_len_pos _).le]
    have hl := h02_len_pos (P : Tile1).I
    have hl' : (((P : Tile1).I.length : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    rw [Complex.real_smul]
    simp [hl']
  · simp

lemma h02_norm_sum_u (T : Finset Tile1) (c : T → ℂ) :
    ‖∑ P : T, c P • (h02_memLp_u T P).toLp (h02_u T P)‖ ^ 2 = ∑ P : T, ‖c P‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, h02_inner_u]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

lemma h02_coeFn_sum {E : Type*} [NormedAddCommGroup E] {ι : Type*} (s : Finset ι)
    (F : ι → Lp E 2 (volume : Measure (X 1))) :
    ((∑ i ∈ s, F i : Lp E 2 (volume : Measure (X 1))) : X 1 → E) =ᵐ[volume]
      fun x => ∑ i ∈ s, (F i : X 1 → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 volume
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

lemma h02_V_coeFn (T : Finset Tile1) (ξ : ℝ) (F : Lp ℂ 2 (volume : Measure (X 1))) :
    (h02_V T ξ F : X 1 → EuclideanSpace ℂ T) =ᵐ[volume]
      fun x => ∑ P : T, inner ℂ ((h02_memLp_psiE ξ P).toLp _) F • h02_u T P x := by
  rw [h02_V_apply]
  have hP : ∀ᵐ x ∂(volume : Measure (X 1)), ∀ P : T,
      ((inner ℂ ((h02_memLp_psiE ξ P).toLp _) F • (h02_memLp_u T P).toLp (h02_u T P) :
        Lp (EuclideanSpace ℂ T) 2 volume) : X 1 → EuclideanSpace ℂ T) x =
      inner ℂ ((h02_memLp_psiE ξ P).toLp _) F • h02_u T P x := by
    rw [ae_all_iff]
    intro P
    filter_upwards [Lp.coeFn_smul (inner ℂ ((h02_memLp_psiE ξ P).toLp _) F)
      ((h02_memLp_u T P).toLp (h02_u T P)), (h02_memLp_u T P).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [h02_coeFn_sum Finset.univ (fun P : T =>
    inner ℂ ((h02_memLp_psiE ξ P).toLp _) F • (h02_memLp_u T P).toLp (h02_u T P)), hP]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun P _ => h2 P

lemma h02_inner_psi (ξ : ℝ) (P : Tile1) (F : Lp ℂ 2 (volume : Measure (X 1))) :
    inner ℂ ((h02_memLp_psiE ξ P).toLp _) F =
      ∫ x, (F : X 1 → ℂ) x * conj (h02_psi ξ P (m02E1 x)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(h02_memLp_psiE ξ P).coeFn_toLp] with x h1
  rw [h1, RCLike.inner_apply, mul_comm]

/-- The vector kernel `K(x,y) = ∑_P \overline{ψ_P(y)} u_P(x)`. -/
def h02_K (T : Finset Tile1) (ξ : ℝ) (x y : X 1) : EuclideanSpace ℂ T :=
  ∑ P : T, conj (h02_psi ξ P (m02E1 y)) • h02_u T P x

lemma h02_wavePhi_integrable (P : Tile1) : Integrable (wavePhi P) := by
  rw [← h02_PhiS_eq]; exact (h02_PhiS P).integrable

lemma h02_psiE_integrable (ξ : ℝ) (P : Tile1) :
    Integrable (fun x : X 1 => h02_psi ξ P (m02E1 x)) := by
  have h : Integrable (h02_psi ξ P) :=
    (h02_wavePhi_integrable P).norm.mono' (h02_psi_continuous ξ P).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [h02_norm_psi])
  exact (m02_E1_mp.integrable_comp_emb m02E1.measurableEmbedding).mpr h

lemma h02_u_measurable (T : Finset Tile1) (P : T) : Measurable (h02_u T P) :=
  measurable_const.indicator (h02_measurableSet_pre _)

lemma h02_K_stronglyMeasurable (T : Finset Tile1) (ξ : ℝ) :
    StronglyMeasurable (Function.uncurry (h02_K T ξ)) := by
  refine Measurable.stronglyMeasurable ?_
  have e : Function.uncurry (h02_K T ξ) = fun p : X 1 × X 1 =>
      ∑ P : T, conj (h02_psi ξ P (m02E1 p.2)) • h02_u T P p.1 := by
    funext p; rfl
  rw [e]
  refine Finset.measurable_sum _ fun P _ => ?_
  exact (Complex.continuous_conj.measurable.comp
    ((h02_psi_continuous ξ P).measurable.comp (m02E1.measurable.comp measurable_snd))).smul
    ((h02_u_measurable T P).comp measurable_fst)

lemma h02_K_represents (T : Finset Tile1) (ξ : ℝ) :
    KernelRepresents (h02_V T ξ) (h02_K T ξ) := by
  intro f hf ⟨M, hM⟩ hcs
  have hf2 : MemLp f 2 volume :=
    hcs.memLp_of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)
  have hint : ∀ P : T, Integrable (fun y : X 1 => f y * conj (h02_psi ξ P (m02E1 y))) := by
    intro P
    have h := ((h02_psiE_integrable ξ P).norm).const_mul M
    refine h.mono' (hf.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp (h02_psi_continuous ξ P)).aestronglyMeasurable.comp_measurable
        m02E1.measurable)) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  have hKe : ∀ x y, f y • h02_K T ξ x y =
      ∑ P : T, (f y * conj (h02_psi ξ P (m02E1 y))) • h02_u T P x := by
    intro x y
    simp only [h02_K, Finset.smul_sum, smul_smul]
  filter_upwards [h02_V_coeFn T ξ (asL2 f)] with x hx _
  refine ⟨?_, ?_⟩
  · simp only [hKe]
    exact integrable_finsetSum _ fun P _ => (hint P).smul_const _
  · rw [hx]
    simp only [hKe]
    rw [integral_finsetSum _ fun P _ => (hint P).smul_const _]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [integral_smul_const, h02_inner_psi, m03_asL2_eq hf2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with y hy
    rw [hy]

/-! ### Derivative bounds and the input-variable Hörmander condition -/

lemma h02_schwartz_decay (g : SchwartzMap ℝ ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, ‖g x‖ ≤ K * ((1 + |x|) ^ 4)⁻¹ := by
  set K0 := 2 ^ 4 * (Finset.Iic ((4, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  refine ⟨K0 + 1, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((4, 0) : ℕ × ℕ))
    (k := 4) (n := 0) le_rfl le_rfl g x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have h' : (1 + |x|) ^ 4 * ‖g x‖ ≤ K0 := h
  rw [le_mul_inv_iff₀ (by positivity)]
  nlinarith [h', norm_nonneg (g x), pow_pos (by positivity : (0:ℝ) < 1 + |x|) 4]

lemma h02_psi_eq (ξ : ℝ) (P : Tile1) (t : ℝ) :
    h02_psi ξ P t = Complex.exp (Complex.I * ((t * (P.cω0 - ξ) : ℝ) : ℂ)) *
      ((((Real.sqrt P.I.length)⁻¹ : ℝ) : ℂ) * h02_phiS ((t - P.cI) / P.I.length)) := by
  have hrp : ((2 : ℝ) ^ P.k) ^ (-(1 / 2 : ℝ)) = (Real.sqrt P.I.length)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; rfl
  unfold h02_psi wavePhi
  rw [hrp, h02_phi_eq]
  have hlen : (2 : ℝ) ^ P.k = P.I.length := rfl
  rw [hlen]
  have he : Complex.exp (-(Complex.I * ((t * ξ : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((t * P.cω0 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * (P.cω0 - ξ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination ((((Real.sqrt P.I.length)⁻¹ : ℝ) : ℂ) *
    h02_phiS ((t - P.cI) / P.I.length)) * he

lemma h02_psi_deriv : ∃ Kd : ℝ, 0 < Kd ∧ ∀ (ξ : ℝ) (P : Tile1),
    |P.cω0 - ξ| ≤ 1 / P.I.length → ∀ t : ℝ, DifferentiableAt ℝ (h02_psi ξ P) t ∧
      ‖deriv (h02_psi ξ P) t‖ ≤
        Kd * (Real.sqrt P.I.length)⁻¹ * (P.I.length)⁻¹ * ((1 + |t - P.cI| / P.I.length) ^ 4)⁻¹ := by
  obtain ⟨K1, hK1, hd1⟩ := h02_schwartz_decay h02_phiS
  obtain ⟨K2, hK2, hd2⟩ := h02_schwartz_decay (SchwartzMap.derivCLM ℝ ℂ h02_phiS)
  refine ⟨K1 + K2, by positivity, fun ξ P hξ t => ?_⟩
  have hh := h02_len_pos P.I
  set h := P.I.length with hhd
  set β := P.cω0 - ξ with hβ
  set σ := (Real.sqrt h)⁻¹ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set a := P.cI
  have hE : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) * (Complex.I * ((1 * β : ℝ) : ℂ))) t := by
    have h1 : HasDerivAt (fun t : ℝ => ((t * β : ℝ) : ℂ)) ((1 * β : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).mul_const β).ofReal_comp
    exact (h1.const_mul Complex.I).cexp
  have hg : HasDerivAt (fun t : ℝ => (t - a) / h) (1 / h) t :=
    ((hasDerivAt_id t).sub_const a).div_const h
  have hΦ : HasDerivAt (fun t : ℝ => h02_phiS ((t - a) / h))
      ((1 / h) • deriv h02_phiS ((t - a) / h)) t :=
    (h02_phiS.differentiableAt.hasDerivAt).scomp t hg
  have hprod : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) *
      (((σ : ℝ) : ℂ) * h02_phiS ((t - a) / h)))
      (Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) * (Complex.I * ((1 * β : ℝ) : ℂ)) *
        (((σ : ℝ) : ℂ) * h02_phiS ((t - a) / h)) +
        Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) *
          (((σ : ℝ) : ℂ) * ((1 / h) • deriv h02_phiS ((t - a) / h)))) t :=
    hE.mul (hΦ.const_mul ((σ : ℝ) : ℂ))
  have hfun : h02_psi ξ P = fun t : ℝ => Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) *
      (((σ : ℝ) : ℂ) * h02_phiS ((t - a) / h)) := funext fun t => h02_psi_eq ξ P t
  rw [hfun]
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.deriv]
  have hw1 := hd1 ((t - a) / h)
  have hw2 := hd2 ((t - a) / h)
  rw [SchwartzMap.derivCLM_apply] at hw2
  rw [abs_div, abs_of_pos hh] at hw1 hw2
  set w := ((1 + |t - a| / h) ^ 4)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hβ' : |β| ≤ h⁻¹ := by rw [← one_div]; exact hξ
  have hnE : ‖Complex.exp (Complex.I * ((t * β : ℝ) : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  calc ‖Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) * (Complex.I * ((1 * β : ℝ) : ℂ)) *
        (((σ : ℝ) : ℂ) * h02_phiS ((t - a) / h)) +
        Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) *
          (((σ : ℝ) : ℂ) * ((1 / h) • deriv h02_phiS ((t - a) / h)))‖
      ≤ |β| * (σ * ‖h02_phiS ((t - a) / h)‖) +
          σ * (h⁻¹ * ‖deriv h02_phiS ((t - a) / h)‖) := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_smul, hnE, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_mul, abs_of_nonneg hσ0, one_div, abs_inv, abs_of_pos hh]
    _ ≤ h⁻¹ * (σ * (K1 * w)) + σ * (h⁻¹ * (K2 * w)) := by
        gcongr
    _ = (K1 + K2) * σ * h⁻¹ * w := by ring

lemma h02_min_ineq (h d : ℝ) (hh : 0 < h) (hd : 0 < d) :
    (h ^ 4 * (1 + d / h) ^ 8)⁻¹ ≤ (d ^ 4)⁻¹ * min (d / h) (h / d) := by
  rcases le_total h d with hle | hle
  · rw [min_eq_right (by rw [div_le_div_iff₀ hd hh]; nlinarith)]
    have h1 : d ^ 8 / h ^ 4 ≤ h ^ 4 * (1 + d / h) ^ 8 := by
      have : (d / h) ^ 8 ≤ (1 + d / h) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 8
      calc d ^ 8 / h ^ 4 = h ^ 4 * (d / h) ^ 8 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    calc (h ^ 4 * (1 + d / h) ^ 8)⁻¹ ≤ (d ^ 8 / h ^ 4)⁻¹ := inv_anti₀ (by positivity) h1
      _ = h ^ 4 / d ^ 8 := by rw [inv_div]
      _ ≤ (d ^ 4)⁻¹ * (h / d) := by
          rw [div_le_iff₀ (by positivity)]
          have : h ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ hh.le hle 3
          have e : (d ^ 4)⁻¹ * (h / d) * d ^ 8 = h * d ^ 3 := by field_simp
          rw [e]
          nlinarith [pow_pos hh 3]
  · rw [min_eq_left (by rw [div_le_div_iff₀ hh hd]; nlinarith)]
    have h1 : h ^ 4 ≤ h ^ 4 * (1 + d / h) ^ 8 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by have := div_pos hd hh; linarith))
    calc (h ^ 4 * (1 + d / h) ^ 8)⁻¹ ≤ (h ^ 4)⁻¹ := inv_anti₀ (by positivity) h1
      _ ≤ (d ^ 4)⁻¹ * (d / h) := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have : d ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ hd.le hle 3
          have e : (d ^ 4)⁻¹ * (d / h) * h ^ 4 = h ^ 3 / d ^ 3 := by field_simp
          rw [e, one_le_div (by positivity)]; exact this

lemma h02_tile_eq {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) {P Q : Tile1}
    (hP : P ∈ T) (hQ : Q ∈ T) {x : ℝ} (hxP : x ∈ P.I.set) (hxQ : x ∈ Q.I.set)
    (hk : P.k = Q.k) : P = Q := by
  refine h02_same_scale_eq h2 hP hQ hk ?_
  simp only [Tile1.I, DInt.set] at hxP hxQ
  rw [h02_set_eq_cell] at hxP hxQ
  rw [hk] at hxP
  exact Cell.index_unique Q.k 0 x P.ℓ Q.ℓ hxP hxQ

lemma h02_xi_close {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) {P : Tile1}
    (hP : P ∈ T) : |P.cω0 - top.cω| ≤ 1 / P.I.length := by
  have hωP := (h2.1 P hP).2
  have hsP := h2.2 P hP
  simp only [Tile1.omega, mem_Ico] at hωP
  simp only [Tile1.semi, mem_Icc] at hsP
  norm_num at hsP
  simp only [← zpow_neg] at hsP
  have hp : (2 : ℝ) ^ (-P.k) = 1 / P.I.length := by
    rw [zpow_neg, one_div]; rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-P.k) := by positivity
  rw [← hp, Tile1.cω0, abs_le]
  constructor <;> nlinarith [hsP.1, hωP.2]

/-! ### Pointwise structure of the vector kernel -/

lemma h02_inner_u_pt (T : Finset Tile1) (P Q : T) (x : X 1) :
    inner ℂ (h02_u T P x) (h02_u T Q x) =
      if P = Q then ((((P : Tile1).I.length)⁻¹ * ind (P : Tile1).I.set (m02E1 x) : ℝ) : ℂ)
      else 0 := by
  unfold h02_u
  by_cases hPQ : P = Q
  · subst hPQ
    simp only [ite_true]
    by_cases hx : x ∈ m02E1 ⁻¹' (P : Tile1).I.set
    · have hx' : m02E1 x ∈ (P : Tile1).I.set := hx
      rw [indicator_of_mem hx, EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_left rfl,
        ind, ite_eq_left hx', mul_one]
      have hl := h02_len_pos (P : Tile1).I
      have hs : Real.sqrt (P : Tile1).I.length * Real.sqrt (P : Tile1).I.length =
          (P : Tile1).I.length := Real.mul_self_sqrt hl.le
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, hs]
    · have hx' : m02E1 x ∉ (P : Tile1).I.set := hx
      rw [indicator_of_notMem hx, inner_zero_left, ind, ite_eq_right hx']
      simp
  · simp only [hPQ, ite_false]
    by_cases hx : x ∈ m02E1 ⁻¹' (P : Tile1).I.set
    · rw [indicator_of_mem hx]
      by_cases hy : x ∈ m02E1 ⁻¹' (Q : Tile1).I.set
      · rw [indicator_of_mem hy, EuclideanSpace.inner_single_left,
          PiLp.single_apply, ite_eq_right hPQ, mul_zero]
      · rw [indicator_of_notMem hy, inner_zero_right]
    · rw [indicator_of_notMem hx, inner_zero_left]

lemma h02_norm_sum_u_pt (T : Finset Tile1) (c : T → ℂ) (x : X 1) :
    ‖∑ P : T, c P • h02_u T P x‖ ^ 2 =
      ∑ P : T, ‖c P‖ ^ 2 / (P : Tile1).I.length * ind (P : Tile1).I.set (m02E1 x) := by
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, h02_inner_u_pt]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← mul_assoc, Complex.conj_mul', RCLike.re_to_complex, Complex.re_mul_ofReal]
  norm_cast
  ring

lemma h02_K_diff (T : Finset Tile1) (ξ : ℝ) (x y c : X 1) :
    h02_K T ξ x y - h02_K T ξ x c =
      ∑ P : T, (conj (h02_psi ξ P (m02E1 y)) - conj (h02_psi ξ P (m02E1 c))) • h02_u T P x := by
  simp only [h02_K, ← Finset.sum_sub_distrib, sub_smul]

lemma h02_dist (x c : X 1) : dist x c = |m02E1 x - m02E1 c| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq, abs_abs]; rfl

lemma h02_arith (Kd σ h s q : ℝ) (hσ : σ ^ 2 = h⁻¹) :
    (Kd * σ * h⁻¹ * (16 * (q ^ 4)⁻¹) * (s / 2)) ^ 2 / h = 64 * Kd ^ 2 * s ^ 2 * (h ^ 4 * q ^ 8)⁻¹ := by
  have e : (Kd * σ * h⁻¹ * (16 * (q ^ 4)⁻¹) * (s / 2)) ^ 2 / h =
      64 * Kd ^ 2 * s ^ 2 * σ ^ 2 * (h ^ 3 * q ^ 8)⁻¹ := by ring
  rw [e, hσ]; ring

/-- Per-tile difference bound (mean value theorem plus the derivative bound). -/
lemma h02_tile_bound (Kd ξ : ℝ) (P : Tile1)
    (hder : ∀ t : ℝ, DifferentiableAt ℝ (h02_psi ξ P) t ∧ ‖deriv (h02_psi ξ P) t‖ ≤
        Kd * (Real.sqrt P.I.length)⁻¹ * (P.I.length)⁻¹ * ((1 + |t - P.cI| / P.I.length) ^ 4)⁻¹)
    (hKd : 0 < Kd) (s yv cv xv : ℝ) (hs : 0 < s) (hy : |yv - cv| ≤ s / 2)
    (hd : 2 * s < |xv - cv|) (hx : xv ∈ P.I.set) :
    ‖h02_psi ξ P yv - h02_psi ξ P cv‖ ^ 2 / P.I.length ≤
      64 * Kd ^ 2 * s ^ 2 * (|xv - cv| ^ 4)⁻¹ *
        min (|xv - cv| / P.I.length) (P.I.length / |xv - cv|) := by
  have hxa : |xv - P.cI| ≤ P.I.length / 2 := by
    simp only [DInt.set, Tile1.I, mem_Ico] at hx
    simp only [Tile1.cI, DInt.length, Tile1.I]
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hh := h02_len_pos P.I
  obtain ⟨h, hhd⟩ : ∃ h, h = P.I.length := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a, a = P.cI := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = |xv - cv| := ⟨_, rfl⟩
  rw [← hhd, ← had] at hder
  rw [← hhd, ← had] at hxa
  rw [← hhd] at hh
  rw [← hhd, ← hdd]
  have hd0 : 0 < d := by rw [hdd]; linarith
  have hq : 0 < 1 + d / h := by positivity
  have hbound : ∀ t ∈ uIcc cv yv, ‖deriv (h02_psi ξ P) t‖ ≤
      Kd * (Real.sqrt h)⁻¹ * h⁻¹ * (16 * ((1 + d / h) ^ 4)⁻¹) := by
    intro t ht
    have htc : |t - cv| ≤ s / 2 := (abs_sub_left_of_mem_uIcc ht).trans hy
    have hta : d - h / 2 - s / 2 ≤ |t - a| := by
      have h1 := abs_sub_le xv a cv
      have h2 := abs_sub_le a t cv
      rw [abs_sub_comm a t] at h2
      rw [hdd]; linarith
    have key : 0 ≤ h + 2 * |t - a| - d := by linarith
    have hge : (1 + d / h) / 2 ≤ 1 + |t - a| / h := by
      have e : 1 + |t - a| / h - (1 + d / h) / 2 = (h + 2 * |t - a| - d) / (2 * h) := by
        field_simp; ring
      have : 0 ≤ (h + 2 * |t - a| - d) / (2 * h) := div_nonneg key (by positivity)
      linarith
    have hw : ((1 + |t - a| / h) ^ 4)⁻¹ ≤ 16 * ((1 + d / h) ^ 4)⁻¹ := by
      have h1 : ((1 + d / h) / 2) ^ 4 ≤ (1 + |t - a| / h) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hge 4
      calc ((1 + |t - a| / h) ^ 4)⁻¹ ≤ (((1 + d / h) / 2) ^ 4)⁻¹ := inv_anti₀ (by positivity) h1
        _ = 16 * ((1 + d / h) ^ 4)⁻¹ := by rw [div_pow, inv_div]; ring
    refine (hder t).2.trans ?_
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hder t).1) hbound
    (convex_uIcc cv yv) left_mem_uIcc right_mem_uIcc
  have hC0 : 0 ≤ Kd * (Real.sqrt h)⁻¹ * h⁻¹ * (16 * ((1 + d / h) ^ 4)⁻¹) := by positivity
  have hB : ‖h02_psi ξ P yv - h02_psi ξ P cv‖ ≤
      Kd * (Real.sqrt h)⁻¹ * h⁻¹ * (16 * ((1 + d / h) ^ 4)⁻¹) * (s / 2) := by
    refine hmvt.trans ?_
    rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hy hC0
  have hσ2 : ((Real.sqrt h)⁻¹) ^ 2 = h⁻¹ := by rw [inv_pow, Real.sq_sqrt hh.le]
  calc ‖h02_psi ξ P yv - h02_psi ξ P cv‖ ^ 2 / h ≤
        (Kd * (Real.sqrt h)⁻¹ * h⁻¹ * (16 * ((1 + d / h) ^ 4)⁻¹) * (s / 2)) ^ 2 / h := by
        gcongr
    _ = 64 * Kd ^ 2 * s ^ 2 * (h ^ 4 * (1 + d / h) ^ 8)⁻¹ := h02_arith _ _ _ _ _ hσ2
    _ ≤ 64 * Kd ^ 2 * s ^ 2 * ((d ^ 4)⁻¹ * min (d / h) (h / d)) :=
        mul_le_mul_of_nonneg_left (h02_min_ineq h d hh hd0) (by positivity)
    _ = _ := by ring

/-- Pointwise bound for the kernel difference far from the cube. -/
lemma h02_K_bound {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) (Kd : ℝ) (hKd : 0 < Kd)
    (hder : ∀ (ξ : ℝ) (P : Tile1), |P.cω0 - ξ| ≤ 1 / P.I.length → ∀ t : ℝ,
      DifferentiableAt ℝ (h02_psi ξ P) t ∧ ‖deriv (h02_psi ξ P) t‖ ≤
        Kd * (Real.sqrt P.I.length)⁻¹ * (P.I.length)⁻¹ * ((1 + |t - P.cI| / P.I.length) ^ 4)⁻¹)
    (s : ℝ) (hs : 0 < s) (x y c : X 1) (hy : |m02E1 y - m02E1 c| ≤ s / 2)
    (hd : 2 * s < |m02E1 x - m02E1 c|) :
    ‖h02_K T top.cω x y - h02_K T top.cω x c‖ ≤
      16 * Kd * s * ((|m02E1 x - m02E1 c|) ^ 2)⁻¹ := by
  obtain ⟨d, hdd⟩ : ∃ d, d = |m02E1 x - m02E1 c| := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hdd]; linarith
  rw [← hdd]
  have hsq : ‖h02_K T top.cω x y - h02_K T top.cω x c‖ ^ 2 ≤ (16 * Kd * s * (d ^ 2)⁻¹) ^ 2 := by
    rw [h02_K_diff, h02_norm_sum_u_pt]
    calc ∑ P : T, ‖conj (h02_psi top.cω P (m02E1 y)) - conj (h02_psi top.cω P (m02E1 c))‖ ^ 2 /
          (P : Tile1).I.length * ind (P : Tile1).I.set (m02E1 x)
        ≤ ∑ P ∈ Finset.univ.filter (fun P : T => m02E1 x ∈ (P : Tile1).I.set),
            64 * Kd ^ 2 * s ^ 2 * (d ^ 4)⁻¹ *
              min (d / pow2 (P : Tile1).k) (pow2 (P : Tile1).k / d) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hx : m02E1 x ∈ (P : Tile1).I.set
          · rw [ind, ite_eq_left hx, mul_one, ite_eq_left hx, ← map_sub, RCLike.norm_conj]
            have hb := h02_tile_bound Kd top.cω P (hder top.cω P (h02_xi_close h2 P.2)) hKd s
              _ _ _ hs hy hd hx
            rw [← hdd] at hb
            exact hb
          · rw [ind, ite_eq_right hx, mul_zero, ite_eq_right hx]
      _ = 64 * Kd ^ 2 * s ^ 2 * (d ^ 4)⁻¹ *
            ∑ k ∈ (Finset.univ.filter (fun P : T => m02E1 x ∈ (P : Tile1).I.set)).image
              (fun P : T => (P : Tile1).k), min (d / pow2 k) (pow2 k / d) := by
          rw [Finset.mul_sum, Finset.sum_image]
          intro P hP Q hQ hk
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hP hQ
          exact Subtype.ext (h02_tile_eq h2 P.2 Q.2 hP hQ hk)
      _ ≤ 64 * Kd ^ 2 * s ^ 2 * (d ^ 4)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left (sum_min_dyadic_le _ d hd0) (by positivity)
      _ = (16 * Kd * s * (d ^ 2)⁻¹) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

lemma h02_far_ineq (Kd s d : ℝ) (hKd : 0 ≤ Kd) (hs : 0 < s) (hd : 2 * s < d) :
    16 * Kd * s * (d ^ 2)⁻¹ ≤ 36 * Kd * s⁻¹ * ((1 + d / s) ^ 2)⁻¹ := by
  have hd0 : 0 < d := by linarith
  have e : 36 * Kd * s⁻¹ * ((1 + d / s) ^ 2)⁻¹ = 36 * Kd * s * ((s + d) ^ 2)⁻¹ := by
    have h1 : 1 + d / s = (s + d) / s := by field_simp
    rw [h1, div_pow, inv_div]
    field_simp
  rw [e]
  calc 16 * Kd * s * (d ^ 2)⁻¹ = (36 * Kd * s) * ((9 / 4 * d ^ 2)⁻¹) := by ring
    _ ≤ (36 * Kd * s) * ((s + d) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith)) (by positivity)
    _ = 36 * Kd * s * ((s + d) ^ 2)⁻¹ := rfl

/-- The input-variable Hörmander condition for the demodulated kernel. -/
lemma h02_hormander {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) (Kd : ℝ)
    (hKd : 0 < Kd)
    (hder : ∀ (ξ : ℝ) (P : Tile1), |P.cω0 - ξ| ≤ 1 / P.I.length → ∀ t : ℝ,
      DifferentiableAt ℝ (h02_psi ξ P) t ∧ ‖deriv (h02_psi ξ P) t‖ ≤
        Kd * (Real.sqrt P.I.length)⁻¹ * (P.I.length)⁻¹ * ((1 + |t - P.cI| / P.I.length) ^ 4)⁻¹) :
    HormanderInput (((1 : ℕ) : ℝ) + 1) (36 * Kd * h02_I2) (h02_K T top.cω) := by
  intro c s hs y hy
  have hy' : |m02E1 y - m02E1 c| ≤ s / 2 := hy 0
  have hmeas : MeasurableSet {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
      g = fun t => 36 * Kd * s⁻¹ * ((1 + |t - m02E1 c| / s) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg0 : ∀ t, 0 ≤ g t := fun t => by rw [hg]; positivity
  have hgi : Integrable g := by
    rw [hg]; exact (h02_integrable_w2_shift (m02E1 c) s hs).const_mul _
  have hpt : ∀ x ∈ {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c},
      ‖h02_K T top.cω x y - h02_K T top.cω x c‖ₑ ≤ ENNReal.ofReal (g (m02E1 x)) := by
    intro x hx
    have hd : 2 * s < |m02E1 x - m02E1 c| := by
      have h1 : (((1 : ℕ) : ℝ) + 1) * s < dist x c := hx
      rw [h02_dist] at h1; norm_num at h1; linarith
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((h02_K_bound h2 Kd hKd hder s hs x y c hy' hd).trans ?_)
    rw [hg]
    exact h02_far_ineq Kd s _ hKd.le hs hd
  calc ∫⁻ x in {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c},
        ‖h02_K T top.cω x y - h02_K T top.cω x c‖ₑ
      ≤ ∫⁻ x in {x : X 1 | (((1 : ℕ) : ℝ) + 1) * s < dist x c}, ENNReal.ofReal (g (m02E1 x)) :=
        setLIntegral_mono' hmeas hpt
    _ ≤ ∫⁻ x, ENNReal.ofReal (g (m02E1 x)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t, ENNReal.ofReal (g t) :=
        m02_E1_mp.lintegral_comp_emb m02E1.measurableEmbedding (fun t => ENNReal.ofReal (g t))
    _ = ENNReal.ofReal (∫ t, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)).symm
    _ = ENNReal.ofReal (36 * Kd * h02_I2) := by
        congr 1
        rw [hg, integral_const_mul, h02_integral_w2 _ _ hs]
        field_simp

/-! ### The `L²` bound for the operator -/

lemma h02_V_norm_sq (T : Finset Tile1) (ξ : ℝ) (F : Lp ℂ 2 (volume : Measure (X 1))) :
    ‖h02_V T ξ F‖ ^ 2 = ∑ P : T, ‖inner ℂ ((h02_memLp_psiE ξ P).toLp _) F‖ ^ 2 := by
  rw [h02_V_apply, h02_norm_sum_u]

lemma h02_inner_transfer (ξ : ℝ) (P : Tile1) (F : Lp ℂ 2 (volume : Measure (X 1))) :
    inner ℂ ((h02_memLp_psiE ξ P).toLp _) F =
      coeff (fun t => conj (Complex.exp (-(Complex.I * ((t * ξ : ℝ) : ℂ)))) *
        (F : X 1 → ℂ) (m02E1.symm t)) (wavePhi P) := by
  rw [h02_inner_psi]
  have e1 : ∫ x, (F : X 1 → ℂ) x * conj (h02_psi ξ P (m02E1 x)) =
      ∫ x, (F : X 1 → ℂ) (m02E1.symm (m02E1 x)) * conj (h02_psi ξ P (m02E1 x)) := by
    simp only [MeasurableEquiv.symm_apply_apply]
  have e2 := m02_E1_mp.integral_comp'
    (fun t => (F : X 1 → ℂ) (m02E1.symm t) * conj (h02_psi ξ P t))
  refine e1.trans (e2.trans ?_)
  unfold coeff h02_psi
  congr 1; funext t; rw [map_mul]; ring

lemma h02_transfer_memLp (ξ : ℝ) (F : Lp ℂ 2 (volume : Measure (X 1))) :
    MemLp (fun t => conj (Complex.exp (-(Complex.I * ((t * ξ : ℝ) : ℂ)))) *
        (F : X 1 → ℂ) (m02E1.symm t)) 2 volume ∧
      eLpNorm (fun t => conj (Complex.exp (-(Complex.I * ((t * ξ : ℝ) : ℂ)))) *
        (F : X 1 → ℂ) (m02E1.symm t)) 2 volume = eLpNorm F 2 volume := by
  have hmp := MeasurePreserving.symm m02E1 m02_E1_mp
  have hF' : MemLp (fun t => (F : X 1 → ℂ) (m02E1.symm t)) 2 volume :=
    (Lp.memLp F).comp_measurePreserving hmp
  have hn : ∀ t : ℝ, ‖conj (Complex.exp (-(Complex.I * ((t * ξ : ℝ) : ℂ)))) *
      (F : X 1 → ℂ) (m02E1.symm t)‖ = ‖(F : X 1 → ℂ) (m02E1.symm t)‖ := fun t => by
    rw [norm_mul, RCLike.norm_conj, h02_norm_exp_neg, one_mul]
  have hm : AEStronglyMeasurable (fun t => conj (Complex.exp (-(Complex.I * ((t * ξ : ℝ) : ℂ)))) *
      (F : X 1 → ℂ) (m02E1.symm t)) volume :=
    ((Complex.continuous_conj.comp (Complex.continuous_exp.comp
      (by fun_prop : Continuous fun t : ℝ => -(Complex.I * ((t * ξ : ℝ) : ℂ))))).aestronglyMeasurable).mul
      hF'.aestronglyMeasurable
  refine ⟨hF'.of_le hm (Eventually.of_forall fun t => (hn t).le), ?_⟩
  rw [eLpNorm_congr_norm_ae hm hF'.aestronglyMeasurable (Eventually.of_forall hn)]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F) hmp

lemma h02_V_norm {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ (top : Tile1) (T : Finset Tile1), Is2Tree1 top T → ∀ f : ℝ → ℂ, MemLp f 2 volume →
      ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 ≤ M * (eLpNorm f 2 volume).toReal ^ 2) :
    ‖h02_V T top.cω‖ ≤ Real.sqrt M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun F => ?_
  obtain ⟨hg, hgn⟩ := h02_transfer_memLp top.cω F
  have hb := hB top T h2 _ hg
  rw [hgn, ← Lp.norm_def, ← Finset.sum_coe_sort T] at hb
  have hsq : ‖h02_V T top.cω F‖ ^ 2 ≤ (Real.sqrt M * ‖F‖) ^ 2 := by
    rw [h02_V_norm_sq, mul_pow, Real.sq_sqrt hM]
    simp_rw [h02_inner_transfer]
    exact hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### Assembly -/

lemma h02_mod_id (r : ℝ) (z w : ℂ) :
    Complex.exp (-(Complex.I * (r : ℂ))) * z * conj (Complex.exp (-(Complex.I * (r : ℂ))) * w) =
      z * conj w := by
  have hn : Complex.exp (-(Complex.I * (r : ℂ))) * conj (Complex.exp (-(Complex.I * (r : ℂ)))) =
      1 := by
    rw [Complex.mul_conj', h02_norm_exp_neg]; simp
  rw [map_mul]; linear_combination (z * conj w) * hn

/-- The weak `(1,1)` bound for inputs in `L¹ ∩ L²` (same statement as `h02_weak_L2`). -/
theorem h02_weak_L2 :
    ∃ C > 0, ∀ (top : Tile1) (T : Finset Tile1), Is2Tree1 top T →
      ∀ f : ℝ → ℂ, MemLp f 2 volume → Integrable f → ∀ a : ℝ, 0 < a →
        volume {x | a < squareFn T f x} ≤ ENNReal.ofReal (C / a) * eLpNorm f 1 volume := by
  obtain ⟨M, hM, hB⟩ := h02_bessel
  obtain ⟨Kd, hKd, hder⟩ := h02_psi_deriv
  have hA : 0 ≤ 36 * Kd * h02_I2 := by have := h02_I2_nonneg; positivity
  refine ⟨m03C 1 * (1 + 36 * Kd * h02_I2 + M), mul_pos (m03C_pos 1) (by linarith), ?_⟩
  intro top T h2 f hf2 hf1 a ha
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ,
      E = fun t => Complex.exp (-(Complex.I * ((t * top.cω : ℝ) : ℂ))) := ⟨_, rfl⟩
  have hEn : ∀ t, ‖E t‖ = 1 := fun t => by rw [hE]; exact h02_norm_exp_neg _
  have hEm : Measurable E := by
    rw [hE]
    exact (Complex.continuous_exp.comp
      (by fun_prop : Continuous fun t : ℝ => -(Complex.I * ((t * top.cω : ℝ) : ℂ)))).measurable
  obtain ⟨ft, hft⟩ : ∃ ft : X 1 → ℂ, ft = fun x => E (m02E1 x) * f (m02E1 x) := ⟨_, rfl⟩
  have hfe2 : MemLp (fun x => f (m02E1 x)) 2 volume := hf2.comp_measurePreserving m02_E1_mp
  have hfe1 : Integrable (fun x => f (m02E1 x)) :=
    (m02_E1_mp.integrable_comp_emb m02E1.measurableEmbedding).mpr hf1
  have hnorm : ∀ x, ‖ft x‖ = ‖f (m02E1 x)‖ := fun x => by rw [hft, norm_mul, hEn, one_mul]
  have hftm : AEStronglyMeasurable ft volume := by
    rw [hft]; exact ((hEm.comp m02E1.measurable).aestronglyMeasurable).mul hfe2.aestronglyMeasurable
  have hft2 : MemLp ft 2 volume := hfe2.of_le hftm (Eventually.of_forall fun x => (hnorm x).le)
  have hft1 : Integrable ft := hfe1.mono hftm (Eventually.of_forall fun x => (hnorm x).le)
  have hinner : ∀ P : T,
      inner ℂ ((h02_memLp_psiE top.cω P).toLp _) (asL2 ft) = coeff f (wavePhi P) := by
    intro P
    rw [h02_inner_psi]
    have e1 : ∫ x, (asL2 ft : X 1 → ℂ) x * conj (h02_psi top.cω P (m02E1 x)) =
        ∫ x, f (m02E1 x) * conj (wavePhi P (m02E1 x)) := by
      refine integral_congr_ae ?_
      filter_upwards [m03_coe_asL2 hft2] with x hx
      rw [hx, hft, hE]
      simp only [h02_psi]
      exact h02_mod_id _ _ _
    exact e1.trans (m02_E1_mp.integral_comp' (fun t => f t * conj (wavePhi P t)))
  have hae : ∀ᵐ x ∂(volume : Measure (X 1)),
      ‖(h02_V T top.cω (asL2 ft) : X 1 → EuclideanSpace ℂ T) x‖ = squareFn T f (m02E1 x) := by
    filter_upwards [h02_V_coeFn T top.cω (asL2 ft)] with x hx
    rw [hx]
    simp_rw [hinner]
    rw [← Real.sqrt_sq (norm_nonneg _), h02_norm_sum_u_pt, squareFn, ← Finset.sum_coe_sort T]
  have hvol : volume {x : ℝ | a < squareFn T f x} =
      volume {x : X 1 | a < ‖(h02_V T top.cω (asL2 ft) : X 1 → EuclideanSpace ℂ T) x‖} := by
    rw [← m02_E1_mp.measure_preimage_equiv]
    refine measure_congr (eventuallyEqSet_iff.mpr (hae.mono fun x hx => ?_))
    simp only [mem_preimage, mem_ofPred_eq, hx]
  have hl : ∫⁻ y, ‖ft y‖ₑ = eLpNorm f 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm hf1.aestronglyMeasurable]
    have : ∀ y, ‖ft y‖ₑ = ‖f (m02E1 y)‖ₑ := fun y => by
      rw [← ofReal_norm, ← ofReal_norm, hnorm]
    simp_rw [this]
    exact m02_E1_mp.lintegral_comp_emb m02E1.measurableEmbedding (fun t => ‖f t‖ₑ)
  have hm := h02_m03 1 (EuclideanSpace ℂ T) (h02_V T top.cω) (h02_K T top.cω)
    (36 * Kd * h02_I2) (Real.sqrt M) (h02_V_norm h2 M hM hB) hA
    (h02_K_stronglyMeasurable T _) (h02_K_represents T _) (h02_hormander h2 Kd hKd hder)
    ft hft2 hft1 a ha
  rw [Real.sq_sqrt hM, hl] at hm
  rw [hvol]
  exact hm

/-! ### Extension from `L¹ ∩ L²` to `L¹` -/

lemma h02_coeff_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (φ : ℝ → ℂ) :
    coeff f φ = coeff g φ := by
  unfold coeff
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- Weak (1,1) for the square function of a finite two-tree, uniformly in the tree,
    its top, and (since subsets of two-trees are two-trees) deletions. -/
theorem carleson_tree_square_weak_one :
    ∃ C > 0, ∀ (top : Tile1) (T : Finset Tile1), Is2Tree1 top T →
      ∀ f : ℝ → ℂ, Integrable f → ∀ a : ℝ, 0 < a →
        volume {x | a < squareFn T f x} ≤ ENNReal.ofReal (C / a) * eLpNorm f 1 volume := by
  obtain ⟨C, hC, hW⟩ := h02_weak_L2
  obtain ⟨K, hK0, hK⟩ := h02_packet_decay
  refine ⟨C, hC, fun top T h2 f hf a ha => ?_⟩
  set f' := hf.1.mk f with hf'def
  have hff' : f =ᵐ[volume] f' := hf.1.ae_eq_mk
  have hf'm : Measurable f' := hf.1.stronglyMeasurable_mk.measurable
  have hf'i : Integrable f' := hf.congr hff'
  have hS : ∀ (U : Finset Tile1) x, squareFn U f x = squareFn U f' x := fun U x => by
    unfold squareFn
    simp only [h02_coeff_congr hff']
  have hL : eLpNorm f 1 volume = eLpNorm f' 1 volume := eLpNorm_congr_ae hff'
  simp only [hS, hL]
  -- truncations
  set Sn : ℕ → Set ℝ := fun n => {y | ‖f' y‖ ≤ n} ∩ Icc (-(n : ℝ)) n with hSn
  have hSm : ∀ n, MeasurableSet (Sn n) := fun n =>
    (measurableSet_le hf'm.norm measurable_const).inter measurableSet_Icc
  set g : ℕ → ℝ → ℂ := fun n => (Sn n).indicator f' with hg
  have hgm : ∀ n, Measurable (g n) := fun n => hf'm.indicator (hSm n)
  have hg2 : ∀ n, MemLp (g n) 2 volume := by
    intro n
    rw [hg, memLp_indicator_iff_restrict (hSm n).nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (Sn n)) := by
      refine isFiniteMeasure_restrict.2 ?_
      refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_right (s := {y | ‖f' y‖ ≤ n})))
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    exact MemLp.of_bound hf'm.aestronglyMeasurable n
      ((ae_restrict_iff' (hSm n)).2 (Eventually.of_forall fun y hy => hy.1))
  have hgi : ∀ n, Integrable (g n) := fun n => hf'i.indicator (hSm n)
  have hg1 : ∀ n, eLpNorm (g n) 1 volume ≤ eLpNorm f' 1 volume := fun n =>
    eLpNorm_indicator_le _ (hSm n).nullMeasurableSet
  -- pointwise convergence of the coefficients
  have hcoeff : ∀ P : Tile1, Tendsto (fun n => coeff (g n) (wavePhi P)) atTop
      (𝓝 (coeff f' (wavePhi P))) := by
    intro P
    have hφb : ∀ y, ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ := fun y => by
      have h1 := hK P y
      have hw : ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀
        have : 0 ≤ |y - P.cI| / P.I.length := div_nonneg (abs_nonneg _) (h02_len_pos _).le
        exact one_le_pow₀ (by linarith)
      have : 0 ≤ K * (Real.sqrt P.I.length)⁻¹ := by positivity
      nlinarith
    have hcφ : Continuous fun y => conj (wavePhi P y) :=
      Complex.continuous_conj.comp (h02_wavePhi_continuous P)
    unfold coeff
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖f' y‖ * (K * (Real.sqrt P.I.length)⁻¹))
      (fun n => (hgm n).aestronglyMeasurable.mul hcφ.aestronglyMeasurable)
      (hf'i.norm.mul_const _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_indicator_le_norm_self _ _) (hφb y) (norm_nonneg _)
        (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖f' y‖ |y|)
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hy : y ∈ Sn n := by
        refine ⟨?_, ?_⟩
        · show ‖f' y‖ ≤ n
          linarith [le_max_left ‖f' y‖ |y|]
        · have := abs_le.1 (show |y| ≤ n by linarith [le_max_right ‖f' y‖ |y|])
          exact ⟨this.1, this.2⟩
      simp only [hg, indicator_of_mem hy]
  have hsq : ∀ x, Tendsto (fun n => squareFn T (g n) x) atTop (𝓝 (squareFn T f' x)) := by
    intro x
    unfold squareFn
    refine Tendsto.sqrt (tendsto_finsetSum _ fun P _ => ?_)
    exact ((((hcoeff P).norm).pow 2).div_const _).mul_const _
  -- the limit argument
  set B : ℕ → Set ℝ := fun N => {x | ∀ n, N ≤ n → a < squareFn T (g n) x} with hB
  have hBmono : Monotone B := fun N M hNM x hx n hn => hx n (hNM.trans hn)
  have hsub : {x | a < squareFn T f' x} ⊆ ⋃ N, B N := by
    intro x hx
    have := (hsq x).eventually (lt_mem_nhds hx)
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    exact mem_iUnion.2 ⟨N, fun n hn => hN n hn⟩
  calc volume {x | a < squareFn T f' x} ≤ volume (⋃ N, B N) := measure_mono hsub
    _ = ⨆ N, volume (B N) := hBmono.measure_iUnion
    _ ≤ ENNReal.ofReal (C / a) * eLpNorm f' 1 volume := by
        refine iSup_le fun N => ?_
        calc volume (B N) ≤ volume {x | a < squareFn T (g N) x} :=
              measure_mono fun x hx => hx N le_rfl
          _ ≤ ENNReal.ofReal (C / a) * eLpNorm (g N) 1 volume :=
              hW top T h2 (g N) (hg2 N) (hgi N) a ha
          _ ≤ _ := mul_le_mul_right (hg1 N) _

lemma h03_g_hasCompactSupport :
    HasCompactSupport (fun w : ℝ => ((eta1 ((2 * Real.pi) • w) : ℝ) : ℂ)) := by
  have h1 : HasCompactSupport (fun w : ℝ => (eta1 ((2 * Real.pi) • w) : ℝ)) :=
    eta1.hasCompactSupport.comp_smul (by positivity)
  exact h1.comp_left Complex.ofReal_zero

lemma h03_g_contDiff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℝ => ((eta1 ((2 * Real.pi) • w) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (eta1.contDiff.comp (contDiff_const_smul _))

/-- `w ↦ η₁(2π w)` as a Schwartz function. -/
def h03_gS : SchwartzMap ℝ ℂ := h03_g_hasCompactSupport.toSchwartzMap h03_g_contDiff

/-- `φ` as a Schwartz function. -/
def h03_phiS : SchwartzMap ℝ ℂ := 𝓕⁻ h03_gS

lemma h03_phi_eq (x : ℝ) : phi x = h03_phiS x := by
  have h1 : (h03_phiS : ℝ → ℂ) x = 𝓕⁻ (h03_gS : ℝ → ℂ) x := by
    rw [h03_phiS, SchwartzMap.fourierInv_coe]
  rw [h1, Real.fourierInv_eq']
  set G : ℝ → ℂ := fun ξ => ((eta1 ξ : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * ξ : ℝ) : ℂ))
  have h2 : (fun v : ℝ => Complex.exp ((↑(2 * Real.pi * inner ℝ v x) * Complex.I)) •
      (h03_gS : ℝ → ℂ) v) = fun v => G ((2 * Real.pi) * v) := by
    funext v
    have hg : (h03_gS : ℝ → ℂ) v = ((eta1 ((2 * Real.pi) • v) : ℝ) : ℂ) := rfl
    simp only [G, hg, smul_eq_mul]
    rw [mul_comm]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [h2, Measure.integral_comp_mul_left G (2 * Real.pi), phi]
  rw [abs_of_pos (by positivity), Complex.real_smul]
  simp only [G]; push_cast; ring

lemma h03_phi_continuous : Continuous phi := by
  have : phi = (h03_phiS : ℝ → ℂ) := funext h03_phi_eq
  rw [this]; exact h03_phiS.continuous

/-- Decay of order four of the generator. -/
lemma h03_phi_decay : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, ‖phi x‖ ≤ K * ((1 + |x|) ^ 4)⁻¹ := by
  set K0 := 2 ^ 4 * (Finset.Iic ((4, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) h03_phiS
  refine ⟨K0 + 1, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((4, 0) : ℕ × ℕ))
    (k := 4) (n := 0) le_rfl le_rfl h03_phiS x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have h' : (1 + |x|) ^ 4 * ‖h03_phiS x‖ ≤ K0 := h
  rw [h03_phi_eq, le_mul_inv_iff₀ (by positivity)]
  nlinarith [h', norm_nonneg (h03_phiS x), pow_pos (by positivity : (0:ℝ) < 1 + |x|) 4]

/-! ### Packet bounds -/

lemma h03_len_pos (J : DInt) : 0 < J.length := by unfold DInt.length; positivity

lemma h03_norm_wavePhi (P : Tile1) (y : ℝ) :
    ‖wavePhi P y‖ = (Real.sqrt P.I.length)⁻¹ * ‖phi ((y - P.cI) / P.I.length)‖ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ P.k := by positivity
  simp only [wavePhi, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  rfl

lemma h03_packet_decay : ∃ K : ℝ, 0 < K ∧ ∀ (P : Tile1) (y : ℝ),
    ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹ := by
  obtain ⟨K, hK, hdec⟩ := h03_phi_decay
  refine ⟨K, hK, fun P y => ?_⟩
  have hl := h03_len_pos P.I
  rw [h03_norm_wavePhi]
  have h1 := hdec ((y - P.cI) / P.I.length)
  rw [abs_div, abs_of_pos hl] at h1
  calc (Real.sqrt P.I.length)⁻¹ * ‖phi ((y - P.cI) / P.I.length)‖
      ≤ (Real.sqrt P.I.length)⁻¹ * (K * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

lemma h03_wavePhi_continuous (P : Tile1) : Continuous (wavePhi P) := by
  unfold wavePhi
  refine (Continuous.mul ?_ continuous_const).mul ?_
  · fun_prop
  · exact h03_phi_continuous.comp ((continuous_id.sub continuous_const).div_const _)

lemma h03_wavePhi_integrable (P : Tile1) : Integrable (wavePhi P) := by
  have hl := h03_len_pos P.I
  have hφ : Integrable (fun y : ℝ => (h03_phiS : ℝ → ℂ) ((y - P.cI) / P.I.length)) := by
    have h1 := (h03_phiS.integrable (μ := volume)).comp_div hl.ne'
    exact h1.comp_sub_right P.cI
  refine Integrable.mono' (hφ.norm.const_mul (Real.sqrt P.I.length)⁻¹)
    (h03_wavePhi_continuous P).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [h03_norm_wavePhi, h03_phi_eq]

/-! ### Weighted averages controlled by a maximal-function witness -/

lemma h03_pt (c h y : ℝ) (hh : 0 < h) :
    ENNReal.ofReal (((1 + |y - c| / h) ^ 2)⁻¹) ≤
      ∑' r : ℕ, ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ r) *
        (Icc (c - 2 ^ r * h) (c + 2 ^ r * h)).indicator 1 y := by
  set t := |y - c| / h with ht
  have ht0 : 0 ≤ t := by positivity
  have hyc : |y - c| = t * h := by rw [ht]; field_simp
  by_cases ht1 : t ≤ 1
  · refine le_trans ?_ (ENNReal.le_tsum 0)
    have hy : y ∈ Icc (c - 2 ^ 0 * h) (c + 2 ^ 0 * h) := by
      simp only [pow_zero, one_mul, mem_Icc]
      have := abs_le.1 (show |y - c| ≤ h by rw [hyc]; nlinarith)
      constructor <;> linarith [this.1, this.2]
    rw [indicator_of_mem hy, Pi.one_apply, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have : 1 ≤ (1 + t) ^ 2 := by nlinarith
    have : ((1 + t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    simp only [pow_zero, mul_one]; linarith
  · push Not at ht1
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ht1.le (by norm_num : (1 : ℝ) < 2)
    refine le_trans ?_ (ENNReal.le_tsum (n + 1))
    have hy : y ∈ Icc (c - 2 ^ (n + 1) * h) (c + 2 ^ (n + 1) * h) := by
      have h2 : |y - c| ≤ 2 ^ (n + 1) * h := by rw [hyc]; nlinarith
      have := abs_le.1 h2
      simp only [mem_Icc]
      constructor <;> linarith [this.1, this.2]
    rw [indicator_of_mem hy, Pi.one_apply, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have e : 4 * (4⁻¹ : ℝ) ^ (n + 1) = ((2 ^ n) ^ 2)⁻¹ := by
      rw [← pow_mul, pow_succ, show (4 : ℝ)⁻¹ = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul]
      field_simp
      ring
    rw [e]
    apply inv_anti₀ (by positivity)
    nlinarith

lemma h03_weighted (f : ℝ → ℂ) (hf : Measurable f) (lam c h z : ℝ) (hh : 0 < h)
    (hlam : 0 ≤ lam) (hz : |z - c| ≤ h)
    (hwit : ∀ a b : ℝ, a < b → z ∈ Icc a b →
      ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ENNReal.ofReal (lam * (b - a))) :
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - c| / h) ^ 2)⁻¹) ≤
      ENNReal.ofReal (16 * lam * h) := by
  set B : ℕ → Set ℝ := fun r => Icc (c - 2 ^ r * h) (c + 2 ^ r * h) with hB
  set a : ℕ → ℝ := fun r => 4 * (4⁻¹ : ℝ) ^ r with ha
  have hmeasB : ∀ r, MeasurableSet (B r) := fun r => measurableSet_Icc
  calc ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - c| / h) ^ 2)⁻¹)
      ≤ ∫⁻ y, ∑' r : ℕ, ENNReal.ofReal (a r) * (B r).indicator (fun y => ‖f y‖ₑ) y := by
        refine lintegral_mono fun y => ?_
        calc ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - c| / h) ^ 2)⁻¹)
            ≤ ‖f y‖ₑ * ∑' r : ℕ, ENNReal.ofReal (a r) * (B r).indicator 1 y :=
              mul_le_mul_right (h03_pt c h y hh) _
          _ = ∑' r : ℕ, ENNReal.ofReal (a r) * (B r).indicator (fun y => ‖f y‖ₑ) y := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun r => ?_
              by_cases hy : y ∈ B r
              · simp [indicator_of_mem hy, mul_comm]
              · simp [indicator_of_notMem hy]
    _ = ∑' r : ℕ, ENNReal.ofReal (a r) * ∫⁻ y in B r, ‖f y‖ₑ := by
        rw [lintegral_tsum fun r => (((hf.enorm).indicator (hmeasB r)).const_mul _).aemeasurable]
        refine tsum_congr fun r => ?_
        rw [lintegral_const_mul _ ((hf.enorm).indicator (hmeasB r)), lintegral_indicator (hmeasB r)]
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (8 * lam * h) * (2⁻¹ : ℝ≥0∞) ^ r := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        have h2r : (0 : ℝ) < 2 ^ r := by positivity
        have hzr : z ∈ B r := by
          have := abs_le.1 hz
          have : h ≤ 2 ^ r * h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
          simp only [hB, mem_Icc]
          constructor <;> linarith [(abs_le.1 hz).1, (abs_le.1 hz).2]
        calc ENNReal.ofReal (a r) * ∫⁻ y in B r, ‖f y‖ₑ
            ≤ ENNReal.ofReal (a r) * ENNReal.ofReal (lam * ((c + 2 ^ r * h) - (c - 2 ^ r * h))) :=
              mul_le_mul_right (hwit _ _ (by nlinarith) hzr) _
          _ = ENNReal.ofReal (8 * lam * h) * (2⁻¹ : ℝ≥0∞) ^ r := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              have e : a r * (lam * ((c + 2 ^ r * h) - (c - 2 ^ r * h))) =
                  8 * lam * h * (2⁻¹ : ℝ) ^ r := by
                simp only [ha]
                rw [show (4 : ℝ)⁻¹ = 2⁻¹ * 2⁻¹ by norm_num, mul_pow]
                have : (2 : ℝ) ^ r * (2⁻¹ : ℝ) ^ r = 1 := by
                  rw [← mul_pow]; norm_num
                linear_combination (8 * lam * h * (2⁻¹ : ℝ) ^ r) * this
              rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (16 * lam * h) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          show (16 : ℝ) * lam * h = 8 * lam * h * 2 by ring,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 * lam * h by positivity), ENNReal.ofReal_ofNat]

/-! ### Dyadic bookkeeping -/

lemma h03_set_eq_cell (k ℓ : ℤ) :
    Ico ((2 : ℝ) ^ k * ℓ) ((2 : ℝ) ^ k * (ℓ + 1)) = (Cell.mk k ℓ 0).set := by
  simp only [Cell.set, Cell.left, Cell.length, pow2]
  (congr 1 <;> simp); ring

lemma h03_length_le {I K : DInt} (h : I.set ⊆ K.set) : I.length ≤ K.length := by
  have := measure_mono (μ := volume) h
  have e : ∀ J : DInt, volume J.set = ENNReal.ofReal J.length := fun J => by
    rw [DInt.set, Real.volume_Ico, DInt.length]; congr 1; ring
  rwa [e, e, ENNReal.ofReal_le_ofReal_iff (h03_len_pos K).le] at this

lemma h03_k_le {I K : DInt} (h : I.set ⊆ K.set) : I.k ≤ K.k := by
  have := h03_length_le h
  unfold DInt.length at this
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this

lemma h03_mem_bounds {J : DInt} {x : ℝ} (hx : x ∈ J.set) :
    (2 : ℝ) ^ J.k * J.ℓ ≤ x ∧ x < (2 : ℝ) ^ J.k * J.ℓ + J.length := by
  simp only [DInt.set, mem_Ico] at hx
  unfold DInt.length
  constructor <;> linarith [hx.1, hx.2]

lemma h03_cI_mem (P : Tile1) : P.cI ∈ P.I.set := by
  have h : (0 : ℝ) < (2 : ℝ) ^ P.k := by positivity
  simp only [Tile1.I, DInt.set, Tile1.cI, mem_Ico]
  constructor <;> nlinarith

lemma h03_abs_sub_le {J : DInt} {x y : ℝ} (hx : x ∈ J.set) (hy : y ∈ J.set) :
    |x - y| ≤ J.length := by
  have h1 := h03_mem_bounds hx
  have h2 := h03_mem_bounds hy
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Two members of a two-tree with a common point and a common scale coincide. -/
lemma h03_tile_eq {top : Tile1} {T : Finset Tile1} (h2 : Is2Tree1 top T) {P Q : Tile1}
    (hP : P ∈ T) (hQ : Q ∈ T) {x : ℝ} (hxP : x ∈ P.I.set) (hxQ : x ∈ Q.I.set)
    (hk : P.k = Q.k) : P = Q := by
  have hωP := (h2.1 P hP).2
  have hωQ := (h2.1 Q hQ).2
  obtain ⟨k1, l1, u1⟩ := P
  obtain ⟨k2, l2, u2⟩ := Q
  simp only at hk
  subst hk
  simp only [Tile1.I, DInt.set] at hxP hxQ
  rw [h03_set_eq_cell] at hxP hxQ
  have hl := Cell.index_unique k1 0 x l1 l2 hxP hxQ
  simp only [Tile1.omega] at hωP hωQ
  rw [show (2 : ℝ) ^ (-k1) * (u1 : ℝ) = (2 : ℝ) ^ (-k1) * u1 from rfl, h03_set_eq_cell] at hωP
  rw [h03_set_eq_cell] at hωQ
  have hu := Cell.index_unique (-k1) 0 _ u1 u2 hωP hωQ
  subst hl; subst hu; rfl

/-! ### Witnesses -/

lemma h03_witness (F : Set ℝ) (f : ℝ → ℂ) (hdom : dominated f F) (lam z : ℝ)
    (hz : maximal1 (indC F) z ≤ ENNReal.ofReal lam) :
    ∀ a b : ℝ, a < b → z ∈ Icc a b →
      ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ENNReal.ofReal (lam * (b - a)) := by
  intro a b hab hzab
  have havg : (∫⁻ y in Icc a b, ENNReal.ofReal ‖indC F y‖) / ENNReal.ofReal (b - a) ≤
      maximal1 (indC F) z := by
    unfold maximal1
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hzab le_rfl)))
  have hL0 : ENNReal.ofReal (b - a) ≠ 0 := by simpa using hab
  calc ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ∫⁻ y in Icc a b, ENNReal.ofReal ‖indC F y‖ := by
        refine lintegral_mono fun y => ?_
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have := hdom y
        by_cases hy : y ∈ F <;> simp_all [indC]
    _ = (∫⁻ y in Icc a b, ENNReal.ofReal ‖indC F y‖) / ENNReal.ofReal (b - a) *
          ENNReal.ofReal (b - a) := (ENNReal.div_mul_cancel hL0 ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal lam * ENNReal.ofReal (b - a) := mul_le_mul_left (havg.trans hz) _
    _ = ENNReal.ofReal (lam * (b - a)) := by
        rw [ENNReal.ofReal_mul' (by linarith)]

lemma h03_exists_witness (F : Set ℝ) (lam : ℝ) (P : Tile1)
    (h : ¬ P.I.set ⊆ exceptional F lam) :
    ∃ z ∈ P.I.set, maximal1 (indC F) z ≤ ENNReal.ofReal lam := by
  rw [Set.not_subset] at h
  obtain ⟨z, hz, hz'⟩ := h
  exact ⟨z, hz, not_lt.1 hz'⟩

/-! ### Coefficient bounds -/

lemma h03_coeff_enorm (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (g : ℝ → ℂ) (P : Tile1) :
    ‖coeff g (wavePhi P)‖ₑ ≤ ENNReal.ofReal (K * (Real.sqrt P.I.length)⁻¹) *
      ∫⁻ y, ‖g y‖ₑ * ENNReal.ofReal (((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹) := by
  unfold coeff
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hs : 0 ≤ K * (Real.sqrt P.I.length)⁻¹ := by positivity
  calc ‖g y * conj (wavePhi P y)‖ₑ = ENNReal.ofReal (‖g y‖ * ‖wavePhi P y‖) := by
        rw [← ofReal_norm, norm_mul, RCLike.norm_conj]
    _ ≤ ENNReal.ofReal (‖g y‖ * (K * (Real.sqrt P.I.length)⁻¹ *
          ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK P y) (norm_nonneg _))
    _ = _ := by
        rw [show ‖g y‖ * (K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
            = (K * (Real.sqrt P.I.length)⁻¹) * (‖g y‖ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
            by ring, ENNReal.ofReal_mul hs, ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm]

lemma h03_singleton (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (f : ℝ → ℂ) (hf : Measurable f) (lam : ℝ) (hlam : 0 ≤ lam) (P : Tile1) (z : ℝ)
    (hzP : z ∈ P.I.set)
    (hwit : ∀ a b : ℝ, a < b → z ∈ Icc a b →
      ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ENNReal.ofReal (lam * (b - a))) :
    ‖coeff f (wavePhi P)‖ ≤ 16 * K * lam * Real.sqrt P.I.length := by
  have hl := h03_len_pos P.I
  have hs : 0 < Real.sqrt P.I.length := Real.sqrt_pos.2 hl
  have h1 := h03_coeff_enorm K hK0 hK f P
  have h2 : ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹) ≤
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - P.cI| / P.I.length) ^ 2)⁻¹) := by
    refine lintegral_mono fun y => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have ht : 1 ≤ 1 + |y - P.cI| / P.I.length := by
      have : 0 ≤ |y - P.cI| / P.I.length := by positivity
      linarith
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ ht (by norm_num))
  have h3 := h03_weighted f hf lam P.cI P.I.length z hl hlam
    ((h03_abs_sub_le hzP (h03_cI_mem P)).trans le_rfl) hwit
  have h4 : ‖coeff f (wavePhi P)‖ₑ ≤
      ENNReal.ofReal (K * (Real.sqrt P.I.length)⁻¹ * (16 * lam * P.I.length)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul_right (h2.trans h3) _)
  have e : K * (Real.sqrt P.I.length)⁻¹ * (16 * lam * P.I.length) =
      16 * K * lam * Real.sqrt P.I.length := by
    calc K * (Real.sqrt P.I.length)⁻¹ * (16 * lam * P.I.length)
        = K * (Real.sqrt P.I.length)⁻¹ *
          (16 * lam * (Real.sqrt P.I.length * Real.sqrt P.I.length)) := by
          rw [Real.mul_self_sqrt hl.le]
      _ = _ := by field_simp
  rw [e, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4

/-! ### The far part -/

/-- The closed triple `3J`. -/
def h03_three (J : DInt) : Set ℝ :=
  Icc ((2 : ℝ) ^ J.k * J.ℓ - J.length) ((2 : ℝ) ^ J.k * J.ℓ + 2 * J.length)

lemma h03_mem_three {J : DInt} {x : ℝ} (hx : x ∈ J.set) : x ∈ h03_three J := by
  have h := h03_mem_bounds hx
  have := h03_len_pos J
  simp only [h03_three, mem_Icc]
  constructor <;> linarith [h.1, h.2]

lemma h03_far_dist {J : DInt} {c y : ℝ} (hc : c ∈ J.set) (hy : y ∉ h03_three J) :
    J.length ≤ |y - c| := by
  have h := h03_mem_bounds hc
  simp only [h03_three, mem_Icc, not_and_or, not_le] at hy
  rcases hy with hy | hy
  · rw [abs_sub_comm, abs_of_pos (by linarith [h.1])]; linarith [h.1]
  · rw [abs_of_pos (by linarith [h.2])]; linarith [h.2]

lemma h03_w_ineq (t h L : ℝ) (hh : 0 < h) (hhL : h ≤ L) (htL : L ≤ t) :
    ((1 + t / h) ^ 4)⁻¹ ≤ (h / L) ^ 2 * ((1 + t / L) ^ 2)⁻¹ := by
  have hL : 0 < L := lt_of_lt_of_le hh hhL
  have ht : 0 ≤ t := le_trans hL.le htL
  have a1 : L / h ≤ 1 + t / h := by
    have : L / h ≤ t / h := div_le_div_of_nonneg_right htL hh.le
    linarith
  have a2 : 1 + t / L ≤ 1 + t / h := by
    have : t / L ≤ t / h := div_le_div_of_nonneg_left ht hh hhL
    linarith
  have e : (h / L) ^ 2 * ((1 + t / L) ^ 2)⁻¹ = ((L / h) ^ 2 * (1 + t / L) ^ 2)⁻¹ := by
    rw [mul_inv, ← inv_pow (L / h) 2, inv_div]
  rw [e]
  apply inv_anti₀ (by positivity)
  rw [show (1 + t / h) ^ 4 = (1 + t / h) ^ 2 * (1 + t / h) ^ 2 by ring]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) a1 2)
    (pow_le_pow_left₀ (by positivity) a2 2) (by positivity) (by positivity)

lemma h03_far_coeff (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (f : ℝ → ℂ) (hf : Measurable f) (lam : ℝ) (hlam : 0 ≤ lam) (J : DInt) (z : ℝ)
    (hzJ : z ∈ J.set)
    (hwit : ∀ a b : ℝ, a < b → z ∈ Icc a b →
      ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ENNReal.ofReal (lam * (b - a)))
    (P : Tile1) (hPJ : P.I.set ⊆ J.set) :
    ‖coeff ((h03_three J)ᶜ.indicator f) (wavePhi P)‖ ≤
      16 * K * lam * P.I.length * Real.sqrt P.I.length / J.length := by
  have hl := h03_len_pos P.I
  have hJ := h03_len_pos J
  have hhJ : P.I.length ≤ J.length := h03_length_le hPJ
  have hcJ : P.cI ∈ J.set := hPJ (h03_cI_mem P)
  have h1 := h03_coeff_enorm K hK0 hK ((h03_three J)ᶜ.indicator f) P
  have h2 : ∫⁻ y, ‖(h03_three J)ᶜ.indicator f y‖ₑ *
        ENNReal.ofReal (((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹) ≤
      ENNReal.ofReal ((P.I.length / J.length) ^ 2) *
        ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - P.cI| / J.length) ^ 2)⁻¹) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ h03_three J
    · rw [indicator_of_notMem (by simpa using hy)]; simp
    · rw [indicator_of_mem (by simpa using hy)]
      have hw := h03_w_ineq |y - P.cI| P.I.length J.length hl hhJ (h03_far_dist hcJ hy)
      calc ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
          ≤ ‖f y‖ₑ * ENNReal.ofReal ((P.I.length / J.length) ^ 2 *
              ((1 + |y - P.cI| / J.length) ^ 2)⁻¹) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hw) _
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
  have h3 := h03_weighted f hf lam P.cI J.length z hJ hlam (h03_abs_sub_le hzJ hcJ) hwit
  have h4 : ‖coeff ((h03_three J)ᶜ.indicator f) (wavePhi P)‖ₑ ≤
      ENNReal.ofReal (K * (Real.sqrt P.I.length)⁻¹ *
        ((P.I.length / J.length) ^ 2 * (16 * lam * J.length))) := by
    have h5 := h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _)
    rwa [← ENNReal.ofReal_mul (show 0 ≤ (P.I.length / J.length) ^ 2 by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ K * (Real.sqrt P.I.length)⁻¹ by positivity)] at h5
  have e : K * (Real.sqrt P.I.length)⁻¹ * ((P.I.length / J.length) ^ 2 * (16 * lam * J.length))
      = 16 * K * lam * P.I.length * Real.sqrt P.I.length / J.length := by
    have hs : 0 < Real.sqrt P.I.length := Real.sqrt_pos.2 hl
    calc K * (Real.sqrt P.I.length)⁻¹ * ((P.I.length / J.length) ^ 2 * (16 * lam * J.length))
        = K * (Real.sqrt P.I.length)⁻¹ * (((Real.sqrt P.I.length * Real.sqrt P.I.length) /
            J.length) ^ 2 * (16 * lam * J.length)) := by
          rw [Real.mul_self_sqrt hl.le]
      _ = 16 * K * lam * (Real.sqrt P.I.length * Real.sqrt P.I.length) *
            Real.sqrt P.I.length / J.length := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt hl.le]
  rw [e, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4

lemma h03_far_square (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (f : ℝ → ℂ) (hf : Measurable f) (lam : ℝ) (hlam : 0 ≤ lam)
    (top : Tile1) (T : Finset Tile1) (h2 : Is2Tree1 top T) (J : DInt) (z : ℝ)
    (hzJ : z ∈ J.set)
    (hwit : ∀ a b : ℝ, a < b → z ∈ Icc a b →
      ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ENNReal.ofReal (lam * (b - a)))
    (x : ℝ) :
    squareFn (T.filter (fun P ↦ P.I.set ⊆ J.set)) ((h03_three J)ᶜ.indicator f) x ≤
      23 * K * lam := by
  have hJ := h03_len_pos J
  unfold squareFn
  rw [Real.sqrt_le_left (by positivity)]
  set TJ := T.filter (fun P ↦ P.I.set ⊆ J.set) with hTJ
  set A := TJ.filter (fun P ↦ x ∈ P.I.set) with hA
  set g : ℝ → ℂ := (h03_three J)ᶜ.indicator f with hg
  have hAmem : ∀ P ∈ A, P ∈ T ∧ P.I.set ⊆ J.set ∧ x ∈ P.I.set := by
    intro P hP
    have h1 := Finset.mem_filter.1 hP
    have h0 := Finset.mem_filter.1 h1.1
    exact ⟨h0.1, h0.2, h1.2⟩
  calc ∑ P ∈ TJ, ‖coeff g (wavePhi P)‖ ^ 2 / P.I.length * ind P.I.set x
      = ∑ P ∈ A, ‖coeff g (wavePhi P)‖ ^ 2 / P.I.length := by
        have hite : ∀ P ∈ TJ, ‖coeff g (wavePhi P)‖ ^ 2 / P.I.length * ind P.I.set x =
            if x ∈ P.I.set then ‖coeff g (wavePhi P)‖ ^ 2 / P.I.length else 0 := by
          intro P _; by_cases hx : x ∈ P.I.set <;> simp [ind, hx]
        rw [Finset.sum_congr rfl hite]
        exact (Finset.sum_filter _ _).symm
    _ ≤ ∑ P ∈ A, (16 * K * lam) ^ 2 / J.length * (2 : ℝ) ^ P.k := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨-, hPJ, -⟩ := hAmem P hP
        have hl := h03_len_pos P.I
        have hhJ : P.I.length ≤ J.length := h03_length_le hPJ
        have hc := h03_far_coeff K hK0 hK f hf lam hlam J z hzJ hwit P hPJ
        have hc2 : ‖coeff g (wavePhi P)‖ ^ 2 ≤
            (16 * K * lam * P.I.length * Real.sqrt P.I.length / J.length) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
        have e : (16 * K * lam * P.I.length * Real.sqrt P.I.length / J.length) ^ 2 /
            P.I.length = (16 * K * lam) ^ 2 * P.I.length ^ 2 / J.length ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hl.le]; field_simp
        have hle : (16 * K * lam) ^ 2 * P.I.length ^ 2 / J.length ^ 2 ≤
            (16 * K * lam) ^ 2 / J.length * P.I.length := by
          rw [div_le_iff₀ (by positivity)]
          have : (16 * K * lam) ^ 2 / J.length * P.I.length * J.length ^ 2 =
              (16 * K * lam) ^ 2 * P.I.length * J.length := by field_simp
          rw [this]
          have h0 : 0 ≤ (16 * K * lam) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hhJ (mul_nonneg h0 hl.le)]
        calc ‖coeff g (wavePhi P)‖ ^ 2 / P.I.length
            ≤ (16 * K * lam * P.I.length * Real.sqrt P.I.length / J.length) ^ 2 /
                P.I.length := div_le_div_of_nonneg_right hc2 hl.le
          _ ≤ _ := by rw [e]; exact hle
    _ = (16 * K * lam) ^ 2 / J.length * ∑ P ∈ A, (2 : ℝ) ^ P.k := by rw [Finset.mul_sum]
    _ ≤ (16 * K * lam) ^ 2 / J.length * (2 * J.length) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn Tile1.k A := by
          intro P hP Q hQ hk
          obtain ⟨hPT, -, hxP⟩ := hAmem P hP
          obtain ⟨hQT, -, hxQ⟩ := hAmem Q hQ
          exact h03_tile_eq h2 hPT hQT hxP hxQ hk
        rw [← Finset.sum_image (f := fun k : ℤ => (2 : ℝ) ^ k) hinj]
        have := sum_pow2_le_of_le (A.image Tile1.k) J.k (by
          intro k hk
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hk
          exact h03_k_le (hAmem P hP).2.1)
        simpa [pow2, DInt.length] using this
    _ ≤ (23 * K * lam) ^ 2 := by
        rw [show (16 * K * lam) ^ 2 / J.length * (2 * J.length) = 512 * (K * lam) ^ 2 by
          field_simp; ring]
        nlinarith [sq_nonneg (K * lam)]

/-! ### Sublinearity of the square function -/

lemma h03_squareFn_add (T : Finset Tile1) (f g1 g2 : ℝ → ℂ)
    (hsum : ∀ P ∈ T, coeff f (wavePhi P) = coeff g1 (wavePhi P) + coeff g2 (wavePhi P))
    (x : ℝ) : squareFn T f x ≤ squareFn T g1 x + squareFn T g2 x := by
  unfold squareFn
  set w : Tile1 → ℝ := fun P => ind P.I.set x / P.I.length with hw
  have hw0 : ∀ P, 0 ≤ w P := fun P => div_nonneg
    (by unfold ind; split_ifs <;> norm_num) (h03_len_pos _).le
  set a : Tile1 → ℝ := fun P => ‖coeff g1 (wavePhi P)‖
  set b : Tile1 → ℝ := fun P => ‖coeff g2 (wavePhi P)‖
  have e : ∀ (h : ℝ → ℂ), ∑ P ∈ T, ‖coeff h (wavePhi P)‖ ^ 2 / P.I.length * ind P.I.set x =
      ∑ P ∈ T, ‖coeff h (wavePhi P)‖ ^ 2 * w P := fun h =>
    Finset.sum_congr rfl fun P _ => by simp only [hw]; ring
  rw [e, e, e]
  set X := ∑ P ∈ T, a P ^ 2 * w P
  set Y := ∑ P ∈ T, b P ^ 2 * w P
  have hX : 0 ≤ X := Finset.sum_nonneg fun P _ => mul_nonneg (sq_nonneg _) (hw0 P)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun P _ => mul_nonneg (sq_nonneg _) (hw0 P)
  have hCS : ∑ P ∈ T, a P * b P * w P ≤ Real.sqrt X * Real.sqrt Y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun P => a P * Real.sqrt (w P))
      (fun P => b P * Real.sqrt (w P))
    have e1 : ∑ P ∈ T, a P * Real.sqrt (w P) * (b P * Real.sqrt (w P)) =
        ∑ P ∈ T, a P * b P * w P := Finset.sum_congr rfl fun P _ => by
      have := Real.mul_self_sqrt (hw0 P); linear_combination (a P * b P) * this
    have e2 : ∀ c : Tile1 → ℝ, ∑ P ∈ T, (c P * Real.sqrt (w P)) ^ 2 =
        ∑ P ∈ T, c P ^ 2 * w P := fun c => Finset.sum_congr rfl fun P _ => by
      rw [mul_pow, Real.sq_sqrt (hw0 P)]
    rw [e1, e2, e2] at h
    rw [← Real.sqrt_mul hX]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  have hle : ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 * w P ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := by
    calc ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 * w P
        ≤ ∑ P ∈ T, (a P + b P) ^ 2 * w P := by
          refine Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_right ?_ (hw0 P)
          rw [hsum P hP]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = X + 2 * ∑ P ∈ T, a P * b P * w P + Y := by
          simp only [X, Y, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun P _ => by ring
      _ ≤ X + 2 * (Real.sqrt X * Real.sqrt Y) + Y := by linarith
      _ = (Real.sqrt X + Real.sqrt Y) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]; ring
  calc Real.sqrt (∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 * w P)
      ≤ Real.sqrt ((Real.sqrt X + Real.sqrt Y) ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt X + Real.sqrt Y := Real.sqrt_sq (by positivity)

lemma h03_integrable_mul (g : ℝ → ℂ) (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) (P : Tile1) :
    Integrable (fun y => g y * conj (wavePhi P y)) :=
  Integrable.mono' (h03_wavePhi_integrable P).norm
    (hg.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp (h03_wavePhi_continuous P)).aestronglyMeasurable))
    (Eventually.of_forall fun y => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb y))

/-- A maximal-function witness localizes the square bound, and bounds each coefficient. -/
theorem carleson_local_tree_square_weak_one :
    ∃ C > 0, ∀ (top : Tile1) (T : Finset Tile1) (F : Set ℝ) (f : ℝ → ℂ) (lam : ℝ),
      Is2Tree1 top T → MeasurableSet F → Measurable f → dominated f F → 0 ≤ lam →
      (∀ P ∈ T, ¬ P.I.set ⊆ exceptional F lam) →
      (∀ (J : DInt) (a : ℝ), 0 < a →
        volume {x | x ∈ J.set ∧ a < squareFn (T.filter (fun P ↦ P.I.set ⊆ J.set)) f x} ≤
          ENNReal.ofReal (C * lam * J.length / a)) ∧
      ∀ P ∈ T, ‖coeff f (wavePhi P)‖ ≤ C * lam * Real.sqrt P.I.length := by
  obtain ⟨C2, hC2, hH02⟩ := carleson_tree_square_weak_one
  obtain ⟨K, hK0, hK⟩ := h03_packet_decay
  refine ⟨16 * K + 6 * C2 + 46 * K, by positivity, ?_⟩
  intro top T F f lam h2 hF hf hdom hlam hexc
  have hb1 : ∀ y, ‖f y‖ ≤ 1 := fun y => (hdom y).trans (by split_ifs <;> norm_num)
  refine ⟨fun J a ha => ?_, fun P hP => ?_⟩
  · have hJ := h03_len_pos J
    set TJ := T.filter (fun P ↦ P.I.set ⊆ J.set) with hTJ
    rcases TJ.eq_empty_or_nonempty with hE | ⟨P0, hP0⟩
    · have : {x | x ∈ J.set ∧ a < squareFn TJ f x} = ∅ := by
        ext x
        simp only [hE, squareFn, Finset.sum_empty, Real.sqrt_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_and]
        intro _; exact not_lt.2 ha.le
      rw [this, measure_empty]; exact bot_le
    have hP0' := Finset.mem_filter.1 hP0
    obtain ⟨z, hzP, hz⟩ := h03_exists_witness F lam P0 (hexc P0 hP0'.1)
    have hzJ : z ∈ J.set := hP0'.2 hzP
    have hwit := h03_witness F f hdom lam z hz
    set f1 := (h03_three J).indicator f with hf1
    set f2 := (h03_three J)ᶜ.indicator f with hf2
    have hm3 : MeasurableSet (h03_three J) := measurableSet_Icc
    have hf1m : Measurable f1 := hf.indicator hm3
    have hf2m : Measurable f2 := hf.indicator hm3.compl
    have hb : ∀ (s : Set ℝ) y, ‖s.indicator f y‖ ≤ 1 := fun s y => by
      by_cases hy : y ∈ s
      · rw [indicator_of_mem hy]; exact hb1 y
      · rw [indicator_of_notMem hy]; simp
    have hsum : ∀ P ∈ TJ, coeff f (wavePhi P) = coeff f1 (wavePhi P) + coeff f2 (wavePhi P) := by
      intro P _
      unfold coeff
      rw [← integral_add (h03_integrable_mul f1 hf1m (hb _) P)
        (h03_integrable_mul f2 hf2m (hb _) P)]
      congr 1; funext y
      rw [← add_mul]
      congr 1
      exact (congrFun (Set.indicator_self_add_compl (h03_three J) f) y).symm
    by_cases hsmall : a ≤ 2 * (23 * K * lam)
    · calc volume {x | x ∈ J.set ∧ a < squareFn TJ f x} ≤ volume J.set :=
            measure_mono fun x hx => hx.1
        _ = ENNReal.ofReal J.length := by
            rw [DInt.set, Real.volume_Ico, DInt.length]; congr 1; ring
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [le_div_iff₀ ha]
            have : a ≤ (16 * K + 6 * C2 + 46 * K) * lam := by nlinarith
            nlinarith
    · push Not at hsmall
      have hsub : {x | x ∈ J.set ∧ a < squareFn TJ f x} ⊆ {x | a / 2 < squareFn TJ f1 x} := by
        intro x hx
        have h1 := h03_squareFn_add TJ f f1 f2 hsum x
        have h3 := h03_far_square K hK0 hK f hf lam hlam top T h2 J z hzJ hwit x
        simp only [mem_ofPred_eq] at hx ⊢
        linarith [hx.2]
      have h2J : Is2Tree1 top TJ :=
        ⟨fun P hP => h2.1 P (Finset.mem_filter.1 hP).1,
          fun P hP => h2.2 P (Finset.mem_filter.1 hP).1⟩
      have hint : Integrable f1 := by
        rw [hf1, integrable_indicator_iff hm3]
        refine Integrable.mono' (g := fun _ => (1 : ℝ))
          (integrableOn_const (by
            rw [h03_three, Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          hf.aestronglyMeasurable (Eventually.of_forall hb1)
      have hL1 : eLpNorm f1 1 volume ≤ ENNReal.ofReal (lam * (3 * J.length)) := by
        rw [eLpNorm_one_eq_lintegral_enorm hf1m.aestronglyMeasurable, hf1]
        simp_rw [enorm_indicator_eq_indicator_enorm]
        rw [lintegral_indicator hm3, h03_three]
        have := hwit ((2 : ℝ) ^ J.k * J.ℓ - J.length) ((2 : ℝ) ^ J.k * J.ℓ + 2 * J.length)
          (by linarith) (h03_mem_three hzJ)
        convert this using 3; ring
      calc volume {x | x ∈ J.set ∧ a < squareFn TJ f x}
          ≤ volume {x | a / 2 < squareFn TJ f1 x} := measure_mono hsub
        _ ≤ ENNReal.ofReal (C2 / (a / 2)) * eLpNorm f1 1 volume :=
            hH02 top TJ h2J f1 hint (a / 2) (by positivity)
        _ ≤ ENNReal.ofReal (C2 / (a / 2)) * ENNReal.ofReal (lam * (3 * J.length)) :=
            mul_le_mul_right hL1 _
        _ = ENNReal.ofReal (6 * C2 * lam * J.length / a) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            apply div_le_div_of_nonneg_right _ ha.le
            have : 0 ≤ lam * J.length := by positivity
            nlinarith
  · obtain ⟨z, hzP, hz⟩ := h03_exists_witness F lam P (hexc P hP)
    have h1 := h03_singleton K hK0 hK f hf lam hlam P z hzP (h03_witness F f hdom lam z hz)
    have hs : 0 ≤ lam * Real.sqrt P.I.length := by positivity
    nlinarith

lemma h04_set_eq_cell (J : DInt) : J.set = (Cell.mk J.k J.ℓ 0).set := by
  simp only [DInt.set, Cell.set, Cell.left, Cell.length, pow2]
  (congr 1 <;> simp); ring

lemma h04_nested (I K : DInt) : Disjoint I.set K.set ∨ I.set ⊆ K.set ∨ K.set ⊆ I.set := by
  rw [h04_set_eq_cell I, h04_set_eq_cell K]
  rcases le_total I.k K.k with h | h
  · rcases Cell.nested_aux ⟨I.k, I.ℓ, 0⟩ ⟨K.k, K.ℓ, 0⟩ rfl h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rcases Cell.nested_aux ⟨K.k, K.ℓ, 0⟩ ⟨I.k, I.ℓ, 0⟩ rfl h with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr (Or.inr h')

lemma h04_length_pos (J : DInt) : 0 < J.length := by unfold DInt.length; positivity

lemma h04_volume (J : DInt) : volume J.set = ENNReal.ofReal J.length := by
  rw [DInt.set, Real.volume_Ico, DInt.length]; congr 1; ring

lemma h04_measurableSet (J : DInt) : MeasurableSet J.set := measurableSet_Ico

lemma h04_left_mem (J : DInt) : (2 : ℝ) ^ J.k * J.ℓ ∈ J.set := by
  have h := h04_length_pos J
  unfold DInt.length at h
  simp only [DInt.set, mem_Ico]
  constructor
  · exact le_refl _
  · nlinarith

lemma h04_nonempty (J : DInt) : J.set.Nonempty := ⟨_, h04_left_mem J⟩

lemma h04_length_le {I K : DInt} (h : I.set ⊆ K.set) : I.length ≤ K.length := by
  have := measure_mono (μ := volume) h
  rwa [h04_volume, h04_volume, ENNReal.ofReal_le_ofReal_iff (h04_length_pos K).le] at this

lemma h04_k_le {I K : DInt} (h : I.set ⊆ K.set) : I.k ≤ K.k := by
  have := h04_length_le h
  unfold DInt.length at this
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this

lemma h04_eq_of_subset {I K : DInt} (h : I.set ⊆ K.set) (hk : I.k = K.k) : I = K := by
  obtain ⟨x, hx⟩ := h04_nonempty I
  have hxK := h hx
  obtain ⟨k1, l1⟩ := I
  obtain ⟨k2, l2⟩ := K
  simp only at hk
  subst hk
  rw [h04_set_eq_cell] at hx hxK
  have := Cell.index_unique k1 0 x l1 l2 hx hxK
  subst this
  rfl

lemma h04_ind_eq (s : Set ℝ) : ind s = s.indicator (fun _ => (1 : ℝ)) := by
  funext x; simp [ind, Set.indicator]

lemma h04_ind_nonneg (s : Set ℝ) (x : ℝ) : 0 ≤ ind s x := by
  unfold ind; split_ifs <;> norm_num

lemma h04_integrable_ind (J : DInt) : Integrable (ind J.set) := by
  rw [h04_ind_eq]
  exact (integrable_indicator_iff (h04_measurableSet J)).2
    (integrableOn_const (by rw [h04_volume]; exact ENNReal.ofReal_ne_top))

lemma h04_integral_ind (J : DInt) : ∫ x, ind J.set x = J.length := by
  rw [h04_ind_eq]
  have := integral_indicator_one (μ := volume) (h04_measurableSet J)
  rw [show (fun _ : ℝ => (1 : ℝ)) = 1 from rfl, this, Measure.real, h04_volume,
    ENNReal.toReal_ofReal (h04_length_pos J).le]

/-! ### The finite first-crossing argument -/

/-- One stopping step: `Φ(J) ≤ c|J| + D|J|/2`, where `D` bounds every normalized energy. -/
lemma h04_step (S : Finset DInt) (b : DInt → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hb0 : ∀ I ∈ S, 0 ≤ b I)
    (hmeas : ∀ J : DInt, volume {x | c <
        ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * ind I.set x} ≤ volume J.set / 2)
    (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ K : DInt, ∑ I ∈ S.filter (fun I ↦ I.set ⊆ K.set), b I * I.length ≤ D * K.length)
    (J : DInt) :
    ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * I.length ≤
      c * J.length + D * (J.length / 2) := by
  set SJ := S.filter (fun I ↦ I.set ⊆ J.set) with hSJ
  have hSJS : ∀ I ∈ SJ, I ∈ S ∧ I.set ⊆ J.set := fun I hI => Finset.mem_filter.1 hI
  set a : DInt → ℝ := fun I => ∑ I' ∈ SJ.filter (fun I' ↦ I.set ⊆ I'.set), b I' with ha
  set Big := SJ.filter (fun I ↦ c < a I) with hBig
  set Small := SJ.filter (fun I ↦ ¬ c < a I) with hSmall
  set Mx := Big.filter (fun K ↦ ∀ I' ∈ Big, K.set ⊆ I'.set → I'.k ≤ K.k) with hMx
  have hsplit : ∑ I ∈ SJ, b I * I.length =
      ∑ I ∈ Big, b I * I.length + ∑ I ∈ Small, b I * I.length :=
    (Finset.sum_filter_add_sum_filter_not SJ _ _).symm
  -- the small part
  have hpt : ∀ x, ∑ I ∈ Small, b I * ind I.set x ≤ c * ind J.set x := by
    intro x
    by_cases hx : ∃ I ∈ Small, x ∈ I.set
    · obtain ⟨I1, hI1, hxI1⟩ := hx
      obtain ⟨I0, hI0, hmin⟩ := (Small.filter (fun I ↦ x ∈ I.set)).exists_min_image
        (fun I ↦ I.k) ⟨I1, Finset.mem_filter.2 ⟨hI1, hxI1⟩⟩
      rw [Finset.mem_filter] at hI0
      have hI0SJ := (Finset.mem_filter.1 hI0.1).1
      have hJx : ind J.set x = 1 := by
        simp [ind, (hSJS I0 hI0SJ).2 hI0.2]
      have hle : ∑ I ∈ Small, b I * ind I.set x ≤ a I0 := by
        calc ∑ I ∈ Small, b I * ind I.set x
            = ∑ I ∈ Small.filter (fun I ↦ x ∈ I.set), b I := by
              simp only [Finset.sum_filter, ind, mul_ite, mul_one, mul_zero]
          _ ≤ a I0 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro I hI
                rw [Finset.mem_filter] at hI
                have hISJ := (Finset.mem_filter.1 hI.1).1
                refine Finset.mem_filter.2 ⟨hISJ, ?_⟩
                rcases h04_nested I0 I with h | h | h
                · exact absurd hI.2 (Set.disjoint_left.1 h hI0.2)
                · exact h
                · have hk : I.k = I0.k :=
                    le_antisymm (h04_k_le h) (hmin I (Finset.mem_filter.2 hI))
                  rw [h04_eq_of_subset h hk]
              · intro I hI _
                exact hb0 I (Finset.mem_filter.1 (Finset.mem_filter.1 hI).1).1
      have hac : a I0 ≤ c := not_lt.1 (Finset.mem_filter.1 hI0.1).2
      rw [hJx]; linarith
    · push Not at hx
      have : ∑ I ∈ Small, b I * ind I.set x = 0 :=
        Finset.sum_eq_zero fun I hI => by simp [ind, hx I hI]
      rw [this]; exact mul_nonneg hc (h04_ind_nonneg _ _)
  have hsmall : ∑ I ∈ Small, b I * I.length ≤ c * J.length := by
    have hint : Integrable (fun x => ∑ I ∈ Small, b I * ind I.set x) :=
      integrable_finsetSum _ fun I _ => (h04_integrable_ind I).const_mul (b I)
    have h1 : ∑ I ∈ Small, b I * I.length = ∫ x, ∑ I ∈ Small, b I * ind I.set x := by
      rw [integral_finsetSum _ fun I _ => (h04_integrable_ind I).const_mul (b I)]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [integral_const_mul, h04_integral_ind]
    rw [h1, ← h04_integral_ind J, ← integral_const_mul]
    exact integral_mono hint ((h04_integrable_ind J).const_mul c) hpt
  -- the big part
  have hBigMax : ∀ I ∈ Big, ∃ K ∈ Mx, I.set ⊆ K.set := by
    intro I hI
    obtain ⟨K, hK, hKmax⟩ := (Big.filter (fun K ↦ I.set ⊆ K.set)).exists_max_image
      (fun K ↦ K.k) ⟨I, Finset.mem_filter.2 ⟨hI, subset_rfl⟩⟩
    rw [Finset.mem_filter] at hK
    exact ⟨K, Finset.mem_filter.2 ⟨hK.1, fun I' hI' hKI' =>
      hKmax I' (Finset.mem_filter.2 ⟨hI', hK.2.trans hKI'⟩)⟩, hK.2⟩
  have hgnn : ∀ I ∈ SJ, 0 ≤ b I * I.length := fun I hI =>
    mul_nonneg (hb0 I (hSJS I hI).1) (h04_length_pos I).le
  have hbig1 : ∑ I ∈ Big, b I * I.length ≤
      ∑ K ∈ Mx, ∑ I ∈ SJ.filter (fun I ↦ I.set ⊆ K.set), b I * I.length := by
    calc ∑ I ∈ Big, b I * I.length
        ≤ ∑ I ∈ Big, ∑ K ∈ Mx, (if I.set ⊆ K.set then b I * I.length else 0) := by
          refine Finset.sum_le_sum fun I hI => ?_
          obtain ⟨K, hK, hIK⟩ := hBigMax I hI
          have := Finset.single_le_sum (f := fun K => if I.set ⊆ K.set then b I * I.length else 0)
            (fun K' _ => by
              split_ifs
              · exact hgnn I (Finset.mem_filter.1 hI).1
              · exact le_refl 0) hK
          simpa [hIK] using this
      _ = ∑ K ∈ Mx, ∑ I ∈ Big.filter (fun I ↦ I.set ⊆ K.set), b I * I.length := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          exact (Finset.sum_filter _ _).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun K _ => ?_
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro I hI
            rw [Finset.mem_filter] at hI ⊢
            exact ⟨(Finset.mem_filter.1 hI.1).1, hI.2⟩
          · intro I hI _
            exact hgnn I (Finset.mem_filter.1 hI).1
  have hbig2 : ∀ K ∈ Mx, ∑ I ∈ SJ.filter (fun I ↦ I.set ⊆ K.set), b I * I.length ≤
      D * K.length := by
    intro K hK
    have hKJ : K.set ⊆ J.set :=
      (hSJS K (Finset.mem_filter.1 (Finset.mem_filter.1 hK).1).1).2
    have : SJ.filter (fun I ↦ I.set ⊆ K.set) = S.filter (fun I ↦ I.set ⊆ K.set) := by
      rw [hSJ, Finset.filter_filter]
      refine Finset.filter_congr fun I _ => ?_
      exact ⟨fun h => h.2, fun h => ⟨h.trans hKJ, h⟩⟩
    rw [this]; exact hD K
  have hdisj : (Mx : Set DInt).PairwiseDisjoint DInt.set := by
    intro K hK K' hK' hne
    have hKm := (Finset.mem_filter.1 hK).2
    have hK'm := (Finset.mem_filter.1 hK').2
    have hKB := (Finset.mem_filter.1 hK).1
    have hK'B := (Finset.mem_filter.1 hK').1
    rcases h04_nested K K' with h | h | h
    · exact h
    · exact absurd (h04_eq_of_subset h (le_antisymm (h04_k_le h) (hKm K' hK'B h))) hne
    · exact absurd (h04_eq_of_subset h (le_antisymm (h04_k_le h) (hK'm K hKB h))).symm hne
  have hsub : (⋃ K ∈ Mx, K.set) ⊆ {x | c < ∑ I ∈ SJ, b I * ind I.set x} := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨K, hK, hxK⟩ := hx
    have hKB := (Finset.mem_filter.1 hK).1
    have hlt : c < a K := (Finset.mem_filter.1 hKB).2
    have : a K ≤ ∑ I ∈ SJ, b I * ind I.set x := by
      calc a K = ∑ I ∈ SJ.filter (fun I' ↦ K.set ⊆ I'.set), b I * ind I.set x := by
            refine Finset.sum_congr rfl fun I hI => ?_
            have : x ∈ I.set := (Finset.mem_filter.1 hI).2 hxK
            simp [ind, this]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun I hI _ => mul_nonneg (hb0 I (hSJS I hI).1) (h04_ind_nonneg _ _)
    exact lt_of_lt_of_le hlt this
  have hvol : ∑ K ∈ Mx, volume K.set ≤ volume J.set / 2 := by
    rw [← measure_biUnion_finset hdisj fun K _ => h04_measurableSet K]
    exact (measure_mono hsub).trans (hmeas J)
  have hlen : ∑ K ∈ Mx, K.length ≤ J.length / 2 := by
    simp_rw [h04_volume] at hvol
    rw [← ENNReal.ofReal_sum_of_nonneg fun K _ => (h04_length_pos K).le,
      show ENNReal.ofReal J.length / 2 = ENNReal.ofReal (J.length / 2) by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat],
      ENNReal.ofReal_le_ofReal_iff (by linarith [h04_length_pos J])] at hvol
    exact hvol
  have hbig : ∑ I ∈ Big, b I * I.length ≤ D * (J.length / 2) := by
    calc ∑ I ∈ Big, b I * I.length ≤ ∑ K ∈ Mx, D * K.length :=
          hbig1.trans (Finset.sum_le_sum hbig2)
      _ = D * ∑ K ∈ Mx, K.length := by rw [Finset.mul_sum]
      _ ≤ D * (J.length / 2) := mul_le_mul_of_nonneg_left hlen hD0
  rw [hsplit]; linarith

/-- The abstract part of `local_weak_square_implies_size`, without the (redundant) singleton hypothesis. -/
theorem h04_abstract (S : Finset DInt) (b : DInt → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hb0 : ∀ I ∈ S, 0 ≤ b I)
    (hmeas : ∀ J : DInt, volume {x | c <
        ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * ind I.set x} ≤ volume J.set / 2)
    (J : DInt) :
    ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * I.length ≤ 2 * c * J.length := by
  have : Nonempty DInt := ⟨⟨0, 0⟩⟩
  set Φ : DInt → ℝ := fun J => ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * I.length with hΦ
  have hΦnn : ∀ J, 0 ≤ Φ J := fun J => Finset.sum_nonneg fun I hI =>
    mul_nonneg (hb0 I (Finset.mem_filter.1 hI).1) (h04_length_pos I).le
  set M := ∑ I ∈ S, b I
  have hR : ∀ J, Φ J / J.length ≤ M := by
    intro J
    rw [div_le_iff₀ (h04_length_pos J)]
    calc Φ J ≤ ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * J.length := by
          refine Finset.sum_le_sum fun I hI => ?_
          have h := Finset.mem_filter.1 hI
          exact mul_le_mul_of_nonneg_left (h04_length_le h.2) (hb0 I h.1)
      _ = (∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I) * J.length := by rw [Finset.sum_mul]
      _ ≤ M * J.length := by
          refine mul_le_mul_of_nonneg_right ?_ (h04_length_pos J).le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun I hI _ => hb0 I hI
  have hbdd : BddAbove (range fun J => Φ J / J.length) := ⟨M, by
    rintro _ ⟨J, rfl⟩; exact hR J⟩
  set D := ⨆ J, Φ J / J.length with hDdef
  have hD : ∀ J, Φ J / J.length ≤ D := fun J => le_ciSup hbdd J
  have hD' : ∀ K, Φ K ≤ D * K.length := fun K => by
    have := hD K; rwa [div_le_iff₀ (h04_length_pos K)] at this
  have hD0 : 0 ≤ D := (div_nonneg (hΦnn ⟨0, 0⟩) (h04_length_pos _).le).trans (hD _)
  have key := h04_step S b c hc hb0 hmeas D hD0 hD'
  have hDc : D ≤ c + D / 2 := by
    refine ciSup_le fun K => ?_
    rw [div_le_iff₀ (h04_length_pos K)]
    have := key K
    nlinarith
  calc Φ J ≤ D * J.length := hD' J
    _ ≤ 2 * c * J.length := mul_le_mul_of_nonneg_right (by linarith) (h04_length_pos J).le

/-! ### From `carleson_local_tree_square_weak_one` to the size bound -/

lemma h04_fiber (T : Finset Tile1) (g : Tile1 → ℝ) (w : DInt → ℝ) (J : DInt) :
    ∑ I ∈ (T.image Tile1.I).filter (fun I ↦ I.set ⊆ J.set),
        (∑ P ∈ T.filter (fun P ↦ P.I = I), g P) * w I =
      ∑ P ∈ T.filter (fun P ↦ P.I.set ⊆ J.set), g P * w P.I := by
  have hmaps : ∀ P ∈ T.filter (fun P ↦ P.I.set ⊆ J.set),
      Tile1.I P ∈ (T.image Tile1.I).filter (fun I ↦ I.set ⊆ J.set) := by
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨Finset.mem_image_of_mem _ hP.1, hP.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIJ := (Finset.mem_filter.1 hI).2
  rw [Finset.sum_mul, Finset.filter_filter]
  have hs : T.filter (fun P ↦ P.I = I) =
      T.filter (fun P ↦ P.I.set ⊆ J.set ∧ P.I = I) := by
    refine Finset.filter_congr fun P _ => ?_
    exact ⟨fun h => ⟨h ▸ hIJ, h⟩, fun h => h.2⟩
  rw [hs]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2.2]

/-- Local weak square bounds imply a Carleson (size) bound; explicit constant
    `2(A²+B)` in the abstract part, and its consequence for the active collection of
    `carleson_local_tree_square_weak_one`. -/
theorem local_weak_square_implies_size :
    (∀ (S : Finset DInt) (b : DInt → ℝ) (A B lam : ℝ),
      (∀ I ∈ S, 0 ≤ b I) → (∀ I ∈ S, b I ≤ B * lam ^ 2) → 0 ≤ B →
      (∀ J : DInt, volume {x | A ^ 2 * lam ^ 2 <
          ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * ind I.set x} ≤ volume J.set / 2) →
      ∀ J : DInt, ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * I.length ≤
        2 * (A ^ 2 + B) * lam ^ 2 * J.length) ∧
    ∃ C > 0, ∀ (Ps : Finset Tile1) (F : Set ℝ) (f : ℝ → ℂ) (lam : ℝ),
      MeasurableSet F → Measurable f → dominated f F → 0 ≤ lam →
      (∀ P ∈ Ps, ¬ P.I.set ⊆ exceptional F lam) →
      energy f Ps ≤ ENNReal.ofReal (C * lam) := by
  refine ⟨?_, ?_⟩
  · intro S b A B lam hb0 _ hB hmeas J
    have h := h04_abstract S b (A ^ 2 * lam ^ 2) (by positivity) hb0 hmeas J
    have h2 : 0 ≤ B * lam ^ 2 * J.length := by
      have := h04_length_pos J; positivity
    nlinarith
  · obtain ⟨C, hC, hH03⟩ := carleson_local_tree_square_weak_one
    refine ⟨3 * C, by positivity, ?_⟩
    intro Ps F f lam hF hf hdom hlam hexc
    unfold energy
    refine iSup_le fun top => iSup_le fun T => iSup_le fun hT => iSup_le fun h2 => ?_
    obtain ⟨hloc, hsing⟩ := hH03 top T F f lam h2 hF hf hdom hlam
      (fun P hP => hexc P (hT hP))
    apply ENNReal.ofReal_le_ofReal
    rw [Real.sqrt_le_left (by positivity)]
    have htop := h04_length_pos top.I
    rcases hlam.lt_or_eq with hlam0 | hlam0
    · -- `λ > 0`: the abstract stopping argument
      set cP : Tile1 → ℝ := fun P => ‖coeff f (wavePhi P)‖ ^ 2 with hcP
      set S := T.image Tile1.I
      set b : DInt → ℝ := fun I => ∑ P ∈ T.filter (fun P ↦ P.I = I), cP P / P.I.length
      have hb0 : ∀ I ∈ S, 0 ≤ b I := fun I _ => Finset.sum_nonneg fun P _ =>
        div_nonneg (by positivity) (h04_length_pos _).le
      have hmeas : ∀ J : DInt, volume {x | (2 * C) ^ 2 * lam ^ 2 <
          ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * ind I.set x} ≤ volume J.set / 2 := by
        intro J
        have hfib : ∀ x, ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * ind I.set x =
            ∑ P ∈ T.filter (fun P ↦ P.I.set ⊆ J.set),
              ‖coeff f (wavePhi P)‖ ^ 2 / P.I.length * ind P.I.set x := fun x =>
          h04_fiber T (fun P => cP P / P.I.length) (fun I => ind I.set x) J
        have hsub : {x | (2 * C) ^ 2 * lam ^ 2 <
            ∑ I ∈ S.filter (fun I ↦ I.set ⊆ J.set), b I * ind I.set x} ⊆
            {x | x ∈ J.set ∧ 2 * C * lam <
              squareFn (T.filter (fun P ↦ P.I.set ⊆ J.set)) f x} := by
          intro x hx
          simp only [mem_ofPred_eq, hfib] at hx
          refine ⟨?_, ?_⟩
          · by_contra hxJ
            have : ∑ P ∈ T.filter (fun P ↦ P.I.set ⊆ J.set),
                ‖coeff f (wavePhi P)‖ ^ 2 / P.I.length * ind P.I.set x = 0 := by
              refine Finset.sum_eq_zero fun P hP => ?_
              have hxP : x ∉ P.I.set := fun h => hxJ ((Finset.mem_filter.1 hP).2 h)
              simp [ind, hxP]
            rw [this] at hx
            have : 0 ≤ (2 * C) ^ 2 * lam ^ 2 := by positivity
            linarith
          · unfold squareFn
            rw [Real.lt_sqrt (by positivity)]
            calc (2 * C * lam) ^ 2 = (2 * C) ^ 2 * lam ^ 2 := by ring
              _ < _ := hx
        calc _ ≤ _ := measure_mono hsub
          _ ≤ ENNReal.ofReal (C * lam * J.length / (2 * C * lam)) :=
              hloc J _ (by positivity)
          _ = volume J.set / 2 := by
              rw [h04_volume, show C * lam * J.length / (2 * C * lam) = J.length / 2 by
                field_simp, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
      have habs := h04_abstract S b ((2 * C) ^ 2 * lam ^ 2) (by positivity) hb0 hmeas top.I
      have hfib2 := h04_fiber T (fun P => cP P / P.I.length) (fun I => I.length) top.I
      have hall : T.filter (fun P ↦ P.I.set ⊆ top.I.set) = T :=
        Finset.filter_true_of_mem fun P hP => (h2.1 P hP).1
      have hsum : ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 ≤ 8 * C ^ 2 * lam ^ 2 * top.I.length := by
        have e : ∑ I ∈ S.filter (fun I ↦ I.set ⊆ top.I.set), b I * I.length =
            ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 := by
          rw [hfib2, hall]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [div_mul_cancel₀ _ (h04_length_pos _).ne']
        rw [← e]; nlinarith
      rw [inv_mul_le_iff₀ htop]
      nlinarith [sq_nonneg (C * lam)]
    · -- `λ = 0`: every coefficient vanishes
      subst hlam0
      have : ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun P hP => ?_
        have := hsing P hP
        simp only [mul_zero, zero_mul] at this
        have h0 : ‖coeff f (wavePhi P)‖ = 0 := le_antisymm this (norm_nonneg _)
        rw [h0]; norm_num
      rw [this]; simp

lemma h05_maximal1_univ_le (x : ℝ) : maximal1 (indC univ) x ≤ 1 := by
  unfold maximal1
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun _ => ?_
  have h1 : (fun y => ENNReal.ofReal ‖indC univ y‖) = fun _ => 1 := by
    funext y; simp [indC]
  rw [h1, setLIntegral_const, one_mul, Real.volume_Icc,
    ENNReal.div_self (by simpa using hab) ENNReal.ofReal_ne_top]

lemma h05_nonempty (J : DInt) : J.set.Nonempty := by
  refine ⟨(2 : ℝ) ^ J.k * J.ℓ, ?_⟩
  have h : (0 : ℝ) < (2 : ℝ) ^ J.k := by positivity
  simp only [DInt.set, mem_Ico]
  exact ⟨le_refl _, by nlinarith⟩

/-- Bounded inputs have size at most an absolute constant, for every finite collection. -/
theorem bounded_input_carleson_size :
    ∃ C > 0, ∀ f : ℝ → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      ∀ Ps : Finset Tile1, energy f Ps ≤ ENNReal.ofReal C := by
  obtain ⟨-, C, hC, h⟩ := local_weak_square_implies_size
  refine ⟨C, hC, fun f hf hb Ps => ?_⟩
  have hdom : dominated f univ := fun x => by simpa using hb x
  have hexc : ∀ P ∈ Ps, ¬ P.I.set ⊆ exceptional univ 1 := by
    intro P _ hsub
    obtain ⟨x, hx⟩ := h05_nonempty P.I
    have h1 := hsub hx
    simp only [exceptional, mem_ofPred_eq, ENNReal.ofReal_one] at h1
    exact absurd (h05_maximal1_univ_le x) (not_le.2 h1)
  simpa using h Ps univ f 1 MeasurableSet.univ hf hdom zero_le_one hexc

lemma h06_sqrt_eq (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Real.sqrt (B * A) = Real.sqrt (B / A) * A := by
  have : B * A = B / A * A ^ 2 := by field_simp
  rw [this, Real.sqrt_mul (div_pos hB hA).le, Real.sqrt_sq hA.le]

lemma h06_div_sqrt (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    B / Real.sqrt (B / A) = Real.sqrt (B / A) * A := by
  have hl : 0 < Real.sqrt (B / A) := Real.sqrt_pos.2 (div_pos hB hA)
  rw [div_eq_iff hl.ne']
  have h := Real.mul_self_sqrt (div_pos hB hA).le
  rw [show Real.sqrt (B / A) * A * Real.sqrt (B / A) = (Real.sqrt (B / A) * Real.sqrt (B / A)) * A by ring, h]
  field_simp

/-- The abstract balanced iteration: mass steps, energy steps and the residual tree bound
    give `∑_S x ≤ K ∑_n min(sA, 2^{-n} √(BA))`. -/
theorem h06_abstract {τ : Type*} [DecidableEq τ]
    (x : τ → ℝ) (En : Finset τ → ℝ≥0∞) (Mt : τ → ℝ≥0∞) (vol : τ → ℝ)
    (Cm Ce CT Mw A B s : ℝ) (hCm : 0 ≤ Cm) (hCe : 0 ≤ Ce) (hCT : 0 ≤ CT) (hMw : 0 < Mw)
    (hA : 0 < A) (hB : 0 < B) (hs : 0 ≤ s) (hvol : ∀ P, 0 ≤ vol P)
    (hmono : ∀ R R' : Finset τ, R' ⊆ R → En R' ≤ En R)
    (hmass0 : ∀ P, Mt P ≤ ENNReal.ofReal Mw)
    (hmstep : ∀ (R : Finset τ) (ε μ μ' : ℝ), 0 ≤ ε → 0 ≤ μ → 0 < μ' →
      En R ≤ ENNReal.ofReal ε → (∀ P ∈ R, Mt P ≤ ENNReal.ofReal μ) →
      ∃ R' ⊆ R, (∀ P ∈ R', Mt P ≤ ENNReal.ofReal μ') ∧
        ∑ P ∈ R, x P ≤ ∑ P ∈ R', x P + Cm * ε * μ * A / μ')
    (hestep : ∀ (R : Finset τ) (ε' μ : ℝ), 0 < ε' → 0 ≤ μ →
      En R ≤ ENNReal.ofReal (2 * ε') → (∀ P ∈ R, Mt P ≤ ENNReal.ofReal μ) →
      ∃ R' ⊆ R, En R' ≤ ENNReal.ofReal ε' ∧
        ∑ P ∈ R, x P ≤ ∑ P ∈ R', x P + Ce * μ * B / ε')
    (hres : ∀ (R : Finset τ) (ε μ : ℝ), 0 ≤ ε → 0 ≤ μ →
      En R ≤ ENNReal.ofReal ε → (∀ P ∈ R, Mt P ≤ ENNReal.ofReal μ) →
      ∑ P ∈ R, x P ≤ CT * ε * μ * ∑ P ∈ R, vol P)
    (S : Finset τ) (hS : En S ≤ ENNReal.ofReal s) :
    Summable (fun n : ℕ ↦ min (s * A) ((1 / 2 : ℝ) ^ n * Real.sqrt (B * A))) ∧
    ∑ P ∈ S, x P ≤ (2 * Ce * Mw + 4 * Cm + Ce * Mw) *
      ∑' n : ℕ, min (s * A) ((1 / 2 : ℝ) ^ n * Real.sqrt (B * A)) := by
  set lam : ℝ := Real.sqrt (B / A) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (div_pos hB hA)
  have hBl : B / lam = lam * A := h06_div_sqrt A B hA hB
  have hsq : Real.sqrt (B * A) = lam * A := h06_sqrt_eq A B hA hB
  set X : Finset τ → ℝ := fun R ↦ ∑ P ∈ R, x P with hX
  set e : ℕ → ℝ := fun n ↦ min s ((1 / 2 : ℝ) ^ n * lam) with he
  set μ : ℕ → ℝ := fun n ↦ Mw * (1 / 4 : ℝ) ^ n with hμ
  set c : ℕ → ℝ := fun n ↦ min (s * A) ((1 / 2 : ℝ) ^ n * Real.sqrt (B * A)) with hc
  have hce : ∀ n, c n = e n * A := by
    intro n
    simp only [hc, he, hsq, min_mul_of_nonneg _ _ hA.le]
    ring_nf
  have he0 : ∀ n, 0 ≤ e n := fun n => le_min hs (by positivity)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by rw [hce]; exact mul_nonneg (he0 n) hA.le
  have hcs : Summable c := by
    refine Summable.of_nonneg_of_le hc0 (fun n => min_le_right _ _) ?_
    exact (summable_geometric_two).mul_right _
  refine ⟨hcs, ?_⟩
  set T : ℝ := ∑' n, c n with hT
  have hT0 : 0 ≤ T := tsum_nonneg hc0
  -- stage 0: halving the energy down to `lam`
  have hhalf : ∀ j : ℕ, ∀ R : Finset τ, En R ≤ ENNReal.ofReal (lam * 2 ^ j) →
      (∀ P ∈ R, Mt P ≤ ENNReal.ofReal Mw) →
      ∃ R' ⊆ R, En R' ≤ ENNReal.ofReal lam ∧
        X R ≤ X R' + Ce * Mw * (B / lam) * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i := by
    intro j
    induction j with
    | zero =>
      intro R hR _
      exact ⟨R, subset_rfl, by simpa using hR, by simp⟩
    | succ j ih =>
      intro R hR hRm
      have h2 : En R ≤ ENNReal.ofReal (2 * (lam * 2 ^ j)) := by
        rw [show 2 * (lam * 2 ^ j) = lam * 2 ^ (j + 1) by ring]; exact hR
      obtain ⟨R1, hR1, hE1, hX1⟩ := hestep R (lam * 2 ^ j) Mw (by positivity) hMw.le h2 hRm
      obtain ⟨R', hR', hE', hX'⟩ := ih R1 hE1 (fun P hP => hRm P (hR1 hP))
      refine ⟨R', hR'.trans hR1, hE', ?_⟩
      rw [Finset.sum_range_succ]
      have : Ce * Mw * B / (lam * 2 ^ j) = Ce * Mw * (B / lam) * (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow]; field_simp
      have hX1' : X R ≤ X R1 + Ce * Mw * B / (lam * 2 ^ j) := hX1
      have hX'' : X R1 ≤ X R' + Ce * Mw * (B / lam) *
          ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i := hX'
      rw [this] at hX1'
      linarith
  have hstage0 : ∃ R ⊆ S, En R ≤ ENNReal.ofReal (e 0) ∧ (∀ P ∈ R, Mt P ≤ ENNReal.ofReal (μ 0)) ∧
      X S ≤ X R + 2 * Ce * Mw * c 0 := by
    have hm0 : ∀ P ∈ S, Mt P ≤ ENNReal.ofReal (μ 0) := fun P _ => by simpa [hμ] using hmass0 P
    rcases le_or_gt s lam with hsl | hsl
    · refine ⟨S, subset_rfl, ?_, hm0, ?_⟩
      · have : e 0 = s := by simp [he, hsl]
        rw [this]; exact hS
      · have := hc0 0
        have : 0 ≤ 2 * Ce * Mw * c 0 := by positivity
        linarith
    · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (s / lam) (by norm_num : (1 : ℝ) < 2)
      have hj' : s ≤ lam * 2 ^ j := by
        rw [div_lt_iff₀ hlam0] at hj; linarith
      obtain ⟨R, hR, hER, hXR⟩ := hhalf j S (hS.trans (ENNReal.ofReal_le_ofReal hj'))
        (fun P _ => hmass0 P)
      have he0' : e 0 = lam := by simp [he, hsl.le]
      refine ⟨R, hR, by rw [he0']; exact hER, fun P hP => hm0 P (hR hP), ?_⟩
      have hgs : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le j
      have hc0' : c 0 = lam * A := by rw [hce, he0']
      rw [hBl] at hXR
      have : Ce * Mw * (lam * A) * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i ≤
          Ce * Mw * (lam * A) * 2 := mul_le_mul_of_nonneg_left hgs (by positivity)
      rw [hc0']; linarith
  -- the induction over stages
  set K2 : ℝ := 4 * Cm + Ce * Mw with hK2
  have hstage : ∀ n : ℕ, ∃ R ⊆ S, En R ≤ ENNReal.ofReal (e n) ∧
      (∀ P ∈ R, Mt P ≤ ENNReal.ofReal (μ n)) ∧
      X S ≤ X R + 2 * Ce * Mw * c 0 + K2 * ∑ j ∈ Finset.range n, c j := by
    intro n
    induction n with
    | zero =>
      obtain ⟨R, hR, h1, h2, h3⟩ := hstage0
      exact ⟨R, hR, h1, h2, by simpa using h3⟩
    | succ n ih =>
      obtain ⟨R, hR, hER, hMR, hXR⟩ := ih
      have hμpos : ∀ k, 0 < μ k := fun k => by simp only [hμ]; positivity
      obtain ⟨R1, hR1, hM1, hX1⟩ := hmstep R (e n) (μ n) (μ (n + 1)) (he0 n) (hμpos n).le
        (hμpos (n + 1)) hER hMR
      have hcost1 : Cm * e n * μ n * A / μ (n + 1) = 4 * Cm * c n := by
        rw [hce]; simp only [hμ, pow_succ]; field_simp
      have hE1 : En R1 ≤ ENNReal.ofReal (e n) := (hmono R R1 hR1).trans hER
      -- energy reduction
      have hlen : e (n + 1) ≤ e n := by
        simp only [he]
        refine min_le_min le_rfl ?_
        rw [pow_succ]
        have : 0 ≤ (1 / 2 : ℝ) ^ n * lam := by positivity
        nlinarith
      obtain ⟨R2, hR2, hE2, hX2⟩ : ∃ R2 ⊆ R1, En R2 ≤ ENNReal.ofReal (e (n + 1)) ∧
          X R1 ≤ X R2 + Ce * Mw * c n := by
        rcases eq_or_lt_of_le hlen with heq | hlt
        · refine ⟨R1, subset_rfl, by rw [heq]; exact hE1, ?_⟩
          have : 0 ≤ Ce * Mw * c n := mul_nonneg (mul_nonneg hCe hMw.le) (hc0 n)
          linarith
        · have hval : e (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * lam := by
            simp only [he] at hlt ⊢
            rcases min_choice s ((1 / 2 : ℝ) ^ (n + 1) * lam) with h | h
            · rw [h] at hlt; exact absurd hlt (not_lt.2 (min_le_left _ _))
            · exact h
          have hpos : 0 < e (n + 1) := by rw [hval]; positivity
          have h2e : e n ≤ 2 * e (n + 1) := by
            rw [hval]
            refine (min_le_right _ _).trans (le_of_eq ?_)
            rw [pow_succ]; ring
          obtain ⟨R2, hR2, hE2, hX2⟩ := hestep R1 (e (n + 1)) (μ (n + 1)) hpos
            (hμpos (n + 1)).le (hE1.trans (ENNReal.ofReal_le_ofReal h2e)) hM1
          refine ⟨R2, hR2, hE2, ?_⟩
          have hcost : Ce * μ (n + 1) * B / e (n + 1) = Ce * Mw * (e (n + 1) * A) := by
            rw [hval]
            have h4 : (1 / 4 : ℝ) ^ (n + 1) = ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            simp only [hμ, h4]
            have hh : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
            have : B = lam * A * lam := by
              have := hBl; field_simp at this; linarith
            rw [this]; field_simp
          have hle : Ce * Mw * (e (n + 1) * A) ≤ Ce * Mw * c n := by
            rw [hce]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hA.le)
              (mul_nonneg hCe hMw.le)
          have hX2' : X R1 ≤ X R2 + Ce * μ (n + 1) * B / e (n + 1) := hX2
          linarith
      refine ⟨R2, hR2.trans (hR1.trans hR), hE2, fun P hP => hM1 P (hR2 hP), ?_⟩
      rw [Finset.sum_range_succ]
      have hX1' : X R ≤ X R1 + Cm * e n * μ n * A / μ (n + 1) := hX1
      rw [hcost1] at hX1'
      have : K2 * (∑ j ∈ Finset.range n, c j + c n) =
          K2 * ∑ j ∈ Finset.range n, c j + 4 * Cm * c n + Ce * Mw * c n := by
        simp only [hK2]; ring
      rw [this]
      linarith
  -- passage to the limit
  set V : ℝ := ∑ P ∈ S, vol P with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun P _ => hvol P
  have hbound : ∀ n : ℕ, X S - (2 * Ce * Mw + K2) * T ≤ CT * lam * Mw * V * (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨R, hR, hER, hMR, hXR⟩ := hstage n
    have hres' := hres R (e n) (μ n) (he0 n) (by simp only [hμ]; positivity) hER hMR
    have hVR : ∑ P ∈ R, vol P ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg hR fun P _ _ => hvol P
    have hen : e n ≤ (1 / 2 : ℝ) ^ n * lam := min_le_right _ _
    have hμn : μ n ≤ Mw := by
      simp only [hμ]
      have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have h1 : CT * e n * μ n * ∑ P ∈ R, vol P ≤ CT * ((1 / 2 : ℝ) ^ n * lam) * Mw * V := by
      have hVR0 : 0 ≤ ∑ P ∈ R, vol P := Finset.sum_nonneg fun P _ => hvol P
      have hμ0 : 0 ≤ μ n := by simp only [hμ]; positivity
      gcongr
    have hsumT : ∑ j ∈ Finset.range n, c j ≤ T := hcs.sum_le_tsum _ (fun j _ => hc0 j)
    have hc0T : c 0 ≤ T := hcs.le_tsum 0 (fun j _ => hc0 j)
    have hK20 : 0 ≤ K2 := by simp only [hK2]; positivity
    have : K2 * ∑ j ∈ Finset.range n, c j ≤ K2 * T := mul_le_mul_of_nonneg_left hsumT hK20
    have : 2 * Ce * Mw * c 0 ≤ 2 * Ce * Mw * T :=
      mul_le_mul_of_nonneg_left hc0T (by positivity)
    have : CT * ((1 / 2 : ℝ) ^ n * lam) * Mw * V = CT * lam * Mw * V * (1 / 2 : ℝ) ^ n := by ring
    nlinarith
  have hlim : X S - (2 * Ce * Mw + K2) * T ≤ 0 := by
    have ht : Tendsto (fun n : ℕ ↦ CT * lam * Mw * V * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (CT * lam * Mw * V)
      simpa using this
    exact ge_of_tendsto ht (Eventually.of_forall hbound)
  have : X S ≤ (2 * Ce * Mw + K2) * T := by linarith
  simpa [hK2, add_assoc] using this

/-! ### Transport between `ℝ` and `Auto.Rn 1` -/

/-- `x ↦ (x)` as a measurable equivalence `ℝ ≃ᵐ ℝ¹`. -/
def h06ι : ℝ ≃ᵐ Auto.Rn 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma h06ι_apply (x : ℝ) (i : Fin 1) : h06ι x i = x := rfl

lemma h06ι_mp : MeasurePreserving h06ι volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 1))

lemma h06_inner (x y : ℝ) : (inner ℝ (h06ι x) (h06ι y) : ℝ) = x * y := by
  simp [PiLp.inner_apply, h06ι_apply, mul_comm]

/-- The tile map. -/
def h06τ (P : Tile1) : Auto.Tile 1 := ⟨P.k, fun _ => P.ℓ, fun _ => P.u⟩

/-- Inverse of the tile map. -/
def h06τinv (Q : Auto.Tile 1) : Tile1 := ⟨Q.k, Q.ℓ 0, Q.u 0⟩

lemma h06τ_inv (Q : Auto.Tile 1) : h06τ (h06τinv Q) = Q := by
  ext i
  · rfl
  · simp [h06τ, h06τinv, Subsingleton.elim i 0]
  · simp [h06τ, h06τinv, Subsingleton.elim i 0]

lemma h06τ_inj : Function.Injective h06τ := by
  intro P Q h
  have hk : P.k = Q.k := congrArg Auto.Tile.k h
  have hl : P.ℓ = Q.ℓ := congrFun (congrArg Auto.Tile.ℓ h) 0
  have hu : P.u = Q.u := congrFun (congrArg Auto.Tile.u h) 0
  cases P; cases Q; simp_all

abbrev h06α : Fin 1 → ℕ := fun _ => 1

abbrev h06r : Fin 1 → Fin 2 := fun _ => 1

lemma h06_absA : Auto.absA h06α = 1 := by simp [Auto.absA]

lemma h06_side (k : ℤ) (i : Fin 1) : Auto.side h06α k i = (2 : ℝ) ^ k := by
  simp [Auto.side]

lemma h06_eta : (Auto.eta1 : ContDiffBump (0 : ℝ)) = eta1 := by
  unfold Auto.eta1 eta1
  congr 1 <;> norm_num [Auto.b0, Auto.b1]

lemma h06_phi (z : ℝ) : (Auto.phi : Auto.Rn 1 → ℂ) (h06ι z) = phi z := by
  rw [h02_phi_eq]
  have h1 : (Auto.phi : Auto.Rn 1 → ℂ) (h06ι z) =
      𝓕⁻ (Auto.phiHatScaled : Auto.Rn 1 → ℂ) (h06ι z) := by
    rw [Auto.phi, SchwartzMap.fourierInv_coe]
  have h2 : (h02_phiS : ℝ → ℂ) z = 𝓕⁻ (h02_gS : ℝ → ℂ) z := by
    rw [h02_phiS, SchwartzMap.fourierInv_coe]
  rw [h1, h2, Real.fourierInv_eq', Real.fourierInv_eq', ← h06ι_mp.integral_comp']
  congr 1; ext t
  have hg : (h02_gS : ℝ → ℂ) t = ((eta1 ((2 * Real.pi) • t) : ℝ) : ℂ) := rfl
  have hp : (Auto.phiHatScaled : Auto.Rn 1 → ℂ) (h06ι t) =
      Auto.phiHat ((2 * Real.pi) • h06ι t) := rfl
  rw [hg, hp, Auto.phiHat, h06_inner, Fin.prod_univ_one, h06_eta]
  simp [h06ι_apply, smul_eq_mul, mul_comm]

lemma h06_cω0 (P : Tile1) : Auto.Tile.cω0 h06α (h06τ P) = h06ι P.cω0 := by
  ext i; simp [Auto.Tile.cω0, h06_side, h06τ, h06ι_apply, Tile1.cω0]

lemma h06_cI (P : Tile1) : Auto.Tile.cI h06α (h06τ P) = h06ι P.cI := by
  ext i; simp [Auto.Tile.cI, h06_side, h06τ, h06ι_apply, Tile1.cI]

lemma h06_cω (P : Tile1) : Auto.Tile.cω h06α (h06τ P) = h06ι P.cω := by
  ext i; simp [Auto.Tile.cω, h06_side, h06τ, h06ι_apply, Tile1.cω]

lemma h06_wavePhi (P : Tile1) (x : ℝ) :
    Auto.wavePhi h06α (h06τ P) (h06ι x) = wavePhi P x := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ P.k := by positivity
  have hdil : Auto.dil h06α ((2 : ℝ) ^ (h06τ P).k)⁻¹ (h06ι x - h06ι P.cI) =
      h06ι ((x - P.cI) / (2 : ℝ) ^ P.k) := by
    ext i; simp [Auto.dil, h06ι_apply, h06τ, div_eq_inv_mul]
  simp only [Auto.wavePhi, Auto.modul, Auto.transl, Auto.dilOp, h06_cω0, h06_cI, h06_inner,
    hdil, h06_phi, h06_absA]
  rw [wavePhi]
  simp only [h06τ]
  rw [mul_assoc]
  congr 4
  push_cast; ring

lemma h06_wavePsi (N y : Auto.Rn 1) (Q : Auto.Tile 1) :
    Auto.wavePsi h06α (fun _ => (1 : ℂ)) N Q y = Auto.wavePhi h06α Q y := by
  have hα : ∀ i, 1 ≤ h06α i := fun _ => le_rfl
  rw [Auto.fhat_inversion (Auto.continuous_wavePhi h06α Q) (Auto.integrable_wavePhi h06α hα Q)
    (Auto.integrable_fhat_wavePhi h06α Q) y]
  simp only [Auto.wavePsi, one_mul]

lemma h06_coeff (f : ℝ → ℂ) (P : Tile1) :
    Auto.pairing (fun y => f (h06ι.symm y)) (Auto.wavePhi h06α (h06τ P)) =
      coeff f (wavePhi P) := by
  rw [Auto.pairing, coeff, ← h06ι_mp.integral_comp']
  congr 1; ext x
  rw [MeasurableEquiv.symm_apply_apply, h06_wavePhi]

lemma h06_mem_I (P : Tile1) (y : Auto.Rn 1) :
    y ∈ (h06τ P).I.toSet h06α ↔ y 0 ∈ P.I.set := by
  simp [Auto.DCube.toSet, Auto.Tile.I, h06τ, h06_side, Fin.forall_fin_one, DInt.set, Tile1.I]

lemma h06_mem_ω (P : Tile1) (y : Auto.Rn 1) :
    y ∈ (h06τ P).ω.toSet h06α ↔ y 0 ∈ P.omega := by
  simp [Auto.DCube.toSet, Auto.Tile.ω, h06τ, h06_side, Fin.forall_fin_one, Tile1.omega]

lemma h06_mem_semi (P : Tile1) (y : Auto.Rn 1) :
    y ∈ (h06τ P).semi h06α h06r ↔ y 0 ∈ P.semi 1 := by
  simp [Auto.Tile.semi, h06τ, h06_side, Fin.forall_fin_one, Tile1.semi]

lemma h06_mem_semiHO (P : Tile1) (y : Auto.Rn 1) :
    y ∈ (h06τ P).semiHO h06α h06r ↔ y 0 ∈ P.upper := by
  simp [Auto.Tile.semiHO, h06τ, h06_side, Fin.forall_fin_one, Tile1.upper]

lemma h06_le {P Q : Tile1} (h : Auto.Tile.le h06α (h06τ P) (h06τ Q)) : P.le Q := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have := h.1 ((h06_mem_I P (h06ι x)).2 hx)
    exact (h06_mem_I Q (h06ι x)).1 this
  · have := h.2
    rw [h06_cω, h06_mem_ω] at this
    exact this

lemma h06_vol (P : Tile1) : Auto.Tile.vol h06α (h06τ P) = P.I.length := by
  simp [Auto.Tile.vol, h06_absA, h06τ, DInt.length, Tile1.I]

lemma h06_energy (f : ℝ → ℂ) (S : Finset Tile1) :
    Auto.energy h06α h06r (fun y => f (h06ι.symm y)) (S.image h06τ) ≤ energy f S := by
  unfold Auto.energy
  refine iSup_le fun top' => iSup_le fun T' => iSup_le fun hT' => iSup_le fun h2 => ?_
  set top := h06τinv top'
  have htop : h06τ top = top' := h06τ_inv top'
  set T := S.filter (fun P => h06τ P ∈ T')
  have hTT : T.image h06τ = T' := by
    ext Q; constructor
    · intro hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
      exact (Finset.mem_filter.1 hP).2
    · intro hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 (hT' hQ)
      exact Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨hP, hQ⟩, rfl⟩
  have h2T : Is2Tree1 top T := by
    refine ⟨fun P hP => ?_, fun P hP => ?_⟩
    · have hPT : h06τ P ∈ T' := (Finset.mem_filter.1 hP).2
      have := h2.1 _ hPT
      rw [← htop] at this
      exact h06_le this
    · have hPT : h06τ P ∈ T' := (Finset.mem_filter.1 hP).2
      have := h2.2 _ hPT
      rw [← htop, h06_cω, h06_mem_semi] at this
      exact this
  have hsum : ∑ P ∈ T', ‖Auto.pairing (fun y => f (h06ι.symm y)) (Auto.wavePhi h06α P)‖ ^ 2 =
      ∑ P ∈ T, ‖coeff f (wavePhi P)‖ ^ 2 := by
    rw [← hTT, Finset.sum_image (fun P _ Q _ h => h06τ_inj h)]
    simp only [h06_coeff]
  rw [hsum, ← htop, h06_vol]
  exact le_iSup_of_le top (le_iSup_of_le T (le_iSup_of_le (Finset.filter_subset _ _)
    (le_iSup_of_le h2T le_rfl)))

lemma h06_dual (N : ℝ → ℝ) (G : Set ℝ) (g : ℝ → ℂ) (hN : Measurable N) (hG : MeasurableSet G)
    (hg : dominated g G) (P : Tile1) :
    Auto.dualTerm h06α (fun _ => (1 : ℂ)) h06r (fun y => h06ι (N (h06ι.symm y)))
      (h06ι.symm ⁻¹' G) (fun y => conj (g (h06ι.symm y))) (h06τ P) =
      ∫ x, wavePhi P x * (if N x ∈ P.upper then 1 else 0) * conj (g x) := by
  have hN' : Measurable (fun y => h06ι (N (h06ι.symm y))) :=
    h06ι.measurable.comp (hN.comp h06ι.symm.measurable)
  have hs : MeasurableSet (h06ι.symm ⁻¹' G ∩
      (fun y => h06ι (N (h06ι.symm y))) ⁻¹' ((h06τ P).semiHO h06α h06r)) :=
    (h06ι.symm.measurable hG).inter (hN' (Auto.measurableSet_semiHO h06α _ h06r))
  rw [Auto.dualTerm, ← integral_indicator hs, ← h06ι_mp.integral_comp']
  congr 1; ext x
  have hg0 : x ∉ G → g x = 0 := fun hx => by
    have := hg x; simp only [hx, ite_false] at this; exact norm_le_zero_iff.1 this
  by_cases hx : x ∈ G <;> by_cases hNx : N x ∈ P.upper
  · have hmem : h06ι x ∈ h06ι.symm ⁻¹' G ∩
        (fun y => h06ι (N (h06ι.symm y))) ⁻¹' ((h06τ P).semiHO h06α h06r) := by
      refine ⟨by simpa using hx, ?_⟩
      simp only [mem_preimage, MeasurableEquiv.symm_apply_apply, h06_mem_semiHO]
      exact hNx
    rw [indicator_of_mem hmem]
    simp only [MeasurableEquiv.symm_apply_apply, h06_wavePsi, h06_wavePhi, hNx, ite_true, mul_one]
  · have hmem : h06ι x ∉ h06ι.symm ⁻¹' G ∩
        (fun y => h06ι (N (h06ι.symm y))) ⁻¹' ((h06τ P).semiHO h06α h06r) := by
      intro h
      have := h.2
      simp only [mem_preimage, MeasurableEquiv.symm_apply_apply, h06_mem_semiHO] at this
      exact hNx this
    rw [indicator_of_notMem hmem]; simp [hNx]
  · have hmem : h06ι x ∉ h06ι.symm ⁻¹' G ∩
        (fun y => h06ι (N (h06ι.symm y))) ⁻¹' ((h06τ P).semiHO h06α h06r) := by
      intro h
      have := h.1
      simp only [mem_preimage, MeasurableEquiv.symm_apply_apply] at this
      exact hx this
    rw [indicator_of_notMem hmem]; simp [hg0 hx]
  · have hmem : h06ι x ∉ h06ι.symm ⁻¹' G ∩
        (fun y => h06ι (N (h06ι.symm y))) ⁻¹' ((h06τ P).semiHO h06α h06r) := by
      intro h
      have := h.1
      simp only [mem_preimage, MeasurableEquiv.symm_apply_apply] at this
      exact hx this
    rw [indicator_of_notMem hmem]; simp [hg0 hx]

lemma h06_zpow_eq (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

lemma h06_classM : Auto.ClassM h06α 5 (fun _ => (1 : ℂ)) :=
  ⟨⟨1, fun _ => by simp⟩, contDiffOn_const, fun _ _ _ _ => rfl⟩

lemma h06_hr : h06r ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

lemma h06_hν : 3 * Auto.absA h06α + 2 ≤ 5 := by rw [h06_absA]

lemma h06_l2 (F : Set ℝ) (f : ℝ → ℂ) (hF : finitePositive F) (hf : Measurable f)
    (hfd : dominated f F) :
    MemLp (fun y => f (h06ι.symm y)) 2 ∧
      (eLpNorm (fun y => f (h06ι.symm y)) 2 volume).toReal ^ 2 ≤ volumeR F := by
  have hfF : ∀ x, ‖f x‖ ≤ ‖F.indicator (fun _ => (1 : ℝ)) x‖ := by
    intro x
    have := hfd x
    by_cases hx : x ∈ F <;> simp [hx] at this ⊢ <;> exact this
  have hmemF : MemLp f 2 :=
    (memLp_indicator_const 2 hF.1.nullMeasurableSet (1 : ℝ) (Or.inr hF.2.2.ne)).of_le
      hf.aestronglyMeasurable (ae_of_all _ hfF)
  refine ⟨hmemF.comp_measurePreserving h06ι_mp.symm, ?_⟩
  have h1 : eLpNorm (fun y => f (h06ι.symm y)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable h06ι_mp.symm
  have h2 : eLpNorm f 2 volume ≤ volume F ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_mono hf.aestronglyMeasurable hfF).trans (le_of_eq ?_)
    rw [eLpNorm_indicator_const hF.1.nullMeasurableSet (by norm_num) (by norm_num)]
    simp
  have hFt : volume F ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF.2.2.ne
  have h3 : (eLpNorm f 2 volume).toReal ≤ Real.sqrt (volumeR F) := by
    rw [Real.sqrt_eq_rpow, volumeR, ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono hFt h2
  rw [h1]
  have h0 : 0 ≤ (eLpNorm f 2 volume).toReal := ENNReal.toReal_nonneg
  calc (eLpNorm f 2 volume).toReal ^ 2 ≤ Real.sqrt (volumeR F) ^ 2 := by gcongr
    _ = volumeR F := Real.sq_sqrt ENNReal.toReal_nonneg

/-- Balanced mass and energy selection. The series is summed in `ℝ≥0∞`; it converges. -/
theorem balanced_carleson_mass_energy_iteration :
    ∃ C > 0, ∀ (Ps : Finset Tile1) (N : ℝ → ℝ) (F G : Set ℝ) (f g : ℝ → ℂ) (s : ℝ),
      Measurable N → finitePositive F → finitePositive G →
      Measurable f → dominated f F → Measurable g → dominated g G →
      0 ≤ s → energy f Ps ≤ ENNReal.ofReal s →
      ENNReal.ofReal ‖modelForm Ps N f g‖ ≤
        ENNReal.ofReal C * ∑' n : ℕ, ENNReal.ofReal
          (min (s * volumeR G) ((2 : ℝ) ^ (-(n : ℤ)) * Real.sqrt (volumeR F * volumeR G))) := by
  have hα : ∀ i, 1 ≤ h06α i := fun _ => le_rfl
  have hn : (0 : ℕ) < 1 := one_pos
  have hν1 : (Auto.absA h06α : ℝ) < Auto.nu1 h06α := by unfold Auto.nu1; linarith
  set m : Auto.Rn 1 → ℂ := fun _ => 1 with hm_def
  have hm : Auto.ClassM h06α 5 m := h06_classM
  obtain ⟨Cm, hCm, hms⟩ := Auto.mass_step h06α hα hn h06_hr 5 h06_hν
  obtain ⟨Ce, hCe, hes⟩ := Auto.energy_step h06α hα hn h06_hr 5 h06_hν
  obtain ⟨CT, hCT, htr⟩ := Auto.tree_estimate h06α hα hn h06_hr 5 h06_hν
  set Nm : ℝ := (Auto.normM h06α 5 m).toReal with hNm_def
  have hNm : 0 ≤ Nm := ENNReal.toReal_nonneg
  set G0 : ℝ := ∫ z : Auto.Rn 1, (1 + Auto.rho h06α z) ^ (-(Auto.nu1 h06α)) with hG0
  set Mw : ℝ := max G0 0 + 1 with hMw_def
  have hMw : 0 < Mw := by positivity
  set K : ℝ := 2 * (Ce * Nm) * Mw + 4 * (Cm * Nm) + (Ce * Nm) * Mw with hK_def
  have hK : 0 ≤ K := by positivity
  refine ⟨K + 1, by positivity, ?_⟩
  intro Ps N F G f g s hN hF hG hf hfd hg hgd hs hEn
  -- transported data
  set f' : Auto.Rn 1 → ℂ := fun y => f (h06ι.symm y) with hf'
  set N' : Auto.Rn 1 → Auto.Rn 1 := fun y => h06ι (N (h06ι.symm y)) with hN'_def
  set E : Set (Auto.Rn 1) := h06ι.symm ⁻¹' G with hE_def
  set σ : Auto.Rn 1 → ℂ := fun y => conj (g (h06ι.symm y)) with hσ_def
  have hN' : Measurable N' := h06ι.measurable.comp (hN.comp h06ι.symm.measurable)
  have hE : MeasurableSet E := h06ι.symm.measurable hG.1
  have hvolE : volume E = volume G := h06ι_mp.symm.measure_preimage_equiv G
  have hEfin : volume E < ⊤ := by rw [hvolE]; exact hG.2.2
  have hAeq : (volume E).toReal = volumeR G := by rw [hvolE]; rfl
  have hA : 0 < volumeR G := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  have hB : 0 < volumeR F := ENNReal.toReal_pos hF.2.1.ne' hF.2.2.ne
  have hσm : Measurable σ := Complex.continuous_conj.measurable.comp (hg.comp h06ι.symm.measurable)
  have hσ1 : ∀ y, ‖σ y‖ ≤ 1 := by
    intro y
    simp only [hσ_def, Complex.norm_conj]
    refine (hgd _).trans ?_
    split_ifs <;> norm_num
  obtain ⟨hf'L, hf'n⟩ := h06_l2 F f hF hf hfd
  set x : Auto.Tile 1 → ℝ := fun Q =>
    ‖Auto.pairing f' (Auto.wavePhi h06α Q)‖ * ‖Auto.dualTerm h06α m h06r N' E σ Q‖ with hx_def
  obtain ⟨hcs, hmain⟩ := h06_abstract x (Auto.energy h06α h06r f')
    (Auto.massTile h06α (Auto.nu1 h06α) E N') (Auto.Tile.vol h06α)
    (Cm * Nm) (Ce * Nm) (CT * Nm) Mw (volumeR G) (volumeR F) s
    (mul_nonneg hCm hNm) (mul_nonneg hCe hNm) (mul_nonneg hCT hNm) hMw hA hB hs
    (fun P => (Auto.Tile.vol_pos h06α P).le)
    (fun R R' h => Auto.energy_mono h06α h06r f' h)
    (fun P => (Auto.massTile_le h06α hα hν1 E N' P).trans
      (ENNReal.ofReal_le_ofReal ((le_max_left G0 0).trans (le_add_of_nonneg_right zero_le_one))))
    (by
      intro R ε μ μ' hε hμ hμ' hER hMR
      obtain ⟨R', h1, h2, h3⟩ := hms m hm f' N' hN' E hE hEfin σ hσm hσ1 R ε μ μ' hε hμ hμ'
        hER hMR
      refine ⟨R', h1, h2, h3.trans (le_of_eq ?_)⟩
      rw [hAeq])
    (by
      intro R ε' μ hε' hμ hER hMR
      obtain ⟨R', h1, h2, h3⟩ := hes m hm f' hf'L N' hN' E hE hEfin σ hσm hσ1 R ε' μ hε' hμ
        hER hMR
      refine ⟨R', h1, h2, h3.trans ?_⟩
      have : Ce * Nm * μ * (eLpNorm f' 2 volume).toReal ^ 2 / ε' ≤
          Ce * Nm * μ * volumeR F / ε' := by
        gcongr
      exact add_le_add le_rfl this)
    (by
      intro R ε μ hε hμ hER hMR
      calc ∑ P ∈ R, x P ≤ ∑ P ∈ R, CT * Nm * ε * μ * Auto.Tile.vol h06α P := by
            refine Finset.sum_le_sum fun P hP => ?_
            have htree : Auto.IsTree h06α P {P} := fun Q hQ => by
              rw [Finset.mem_singleton.1 hQ]; exact Auto.Tile.le_refl h06α P
            have := htr m hm f' N' hN' E hE hEfin σ hσm hσ1 P {P} htree ε μ hε hμ
              ((Auto.energy_mono h06α h06r f' (Finset.singleton_subset_iff.2 hP)).trans hER)
              (fun Q hQ => by rw [Finset.mem_singleton.1 hQ]; exact hMR P hP)
            simpa [hx_def] using this
        _ = CT * Nm * ε * μ * ∑ P ∈ R, Auto.Tile.vol h06α P := by rw [Finset.mul_sum])
    (Ps.image h06τ) ((h06_energy f Ps).trans hEn)
  -- the model form is bounded by the transported sum
  have hform : ‖modelForm Ps N f g‖ ≤ ∑ Q ∈ Ps.image h06τ, x Q := by
    rw [Finset.sum_image (fun P _ Q _ h => h06τ_inj h)]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [norm_mul, hx_def]
    simp only
    rw [h06_coeff, h06_dual N G g hN hG.1 hgd P]
  set c : ℕ → ℝ := fun n => min (s * volumeR G) ((1 / 2 : ℝ) ^ n *
    Real.sqrt (volumeR F * volumeR G)) with hc_def
  have hc0 : ∀ n, 0 ≤ c n := fun n => le_min (mul_nonneg hs hA.le) (by positivity)
  have hcz : (fun n : ℕ => ENNReal.ofReal
      (min (s * volumeR G) ((2 : ℝ) ^ (-(n : ℤ)) * Real.sqrt (volumeR F * volumeR G)))) =
      fun n => ENNReal.ofReal (c n) := by
    funext n; rw [h06_zpow_eq]
  rw [hcz, ← ENNReal.ofReal_tsum_of_nonneg hc0 hcs, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hT0 : 0 ≤ ∑' n, c n := tsum_nonneg hc0
  calc ‖modelForm Ps N f g‖ ≤ K * ∑' n, c n := hform.trans hmain
    _ ≤ (K + 1) * ∑' n, c n := by nlinarith

lemma h07_zpow_eq (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

lemma h07_summable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n : ℕ ↦ min a ((2 : ℝ) ^ (-(n : ℤ)) * b)) := by
  refine Summable.of_nonneg_of_le (fun n => le_min ha.le (by positivity))
    (fun n => min_le_right _ _) ?_
  simp_rw [h07_zpow_eq]
  exact (summable_geometric_two).mul_right b

/-- The balanced sum has only a logarithmic loss (`log_+ = max 0 log`). -/
theorem balanced_geometric_log_sum :
    ∃ C > 0, ∀ a b : ℝ, 0 < a → 0 < b →
      Summable (fun n : ℕ ↦ min a ((2 : ℝ) ^ (-(n : ℤ)) * b)) ∧
      ∑' n : ℕ, min a ((2 : ℝ) ^ (-(n : ℤ)) * b) ≤
        C * a * (1 + max 0 (Real.log (b / a))) := by
  refine ⟨3, by norm_num, fun a b ha hb => ⟨h07_summable a b ha hb, ?_⟩⟩
  set f : ℕ → ℝ := fun n ↦ min a ((2 : ℝ) ^ (-(n : ℤ)) * b) with hf
  have hs : Summable f := h07_summable a b ha hb
  set L : ℝ := Real.log (b / a) / Real.log 2 with hL
  set m : ℕ := ⌈L⌉₊ with hm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); norm_num at this ⊢; linarith
  have hba : 0 < b / a := div_pos hb ha
  -- `b / a ≤ 2 ^ m`
  have hpow : b / a ≤ (2 : ℝ) ^ m := by
    have h1 : L ≤ (m : ℝ) := Nat.le_ceil L
    have h2 : Real.log (b / a) ≤ m * Real.log 2 := by
      rw [hL, div_le_iff₀ hlog2] at h1; exact h1
    have h3 : Real.log (b / a) ≤ Real.log ((2 : ℝ) ^ m) := by
      rw [Real.log_pow]; exact h2
    exact (Real.log_le_log_iff hba (by positivity)).1 h3
  have hbm : (1 / 2 : ℝ) ^ m * b ≤ a := by
    have : b ≤ 2 ^ m * a := by rwa [div_le_iff₀ ha] at hpow
    rw [one_div, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  -- `m ≤ 1 + 2 max 0 log`
  have hmle : (m : ℝ) ≤ 1 + 2 * max 0 (Real.log (b / a)) := by
    have hL0 : L ≤ 2 * max 0 (Real.log (b / a)) := by
      rcases le_total (Real.log (b / a)) 0 with h | h
      · have : L ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hlog2.le
        have : 0 ≤ max 0 (Real.log (b / a)) := le_max_left _ _
        linarith
      · rw [hL, div_le_iff₀ hlog2]
        have hmx : max 0 (Real.log (b / a)) = Real.log (b / a) := max_eq_right h
        rw [hmx]; nlinarith
    rcases le_or_gt L 0 with h | h
    · have : m = 0 := Nat.ceil_eq_zero.2 h
      rw [this]; simp only [Nat.cast_zero]
      have : 0 ≤ max 0 (Real.log (b / a)) := le_max_left _ _
      linarith
    · have := Nat.ceil_lt_add_one h.le
      linarith
  -- split the sum
  rw [← hs.sum_add_tsum_nat_add m]
  have hfirst : ∑ i ∈ Finset.range m, f i ≤ m * a := by
    calc ∑ i ∈ Finset.range m, f i ≤ ∑ _i ∈ Finset.range m, a :=
          Finset.sum_le_sum fun i _ => min_le_left _ _
      _ = m * a := by simp
  have htail : ∑' n : ℕ, f (n + m) ≤ 2 * a := by
    have hle : ∀ n : ℕ, f (n + m) ≤ (1 / 2 : ℝ) ^ n * a := by
      intro n
      refine (min_le_right _ _).trans ?_
      rw [h07_zpow_eq, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbm (by positivity)
    have hgs : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * a) :=
      summable_geometric_two.mul_right a
    calc ∑' n : ℕ, f (n + m) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * a :=
          Summable.tsum_le_tsum hle ((summable_nat_add_iff m).2 hs) hgs
      _ = 2 * a := by rw [tsum_mul_right, tsum_geometric_two]
  have hM : 0 ≤ max 0 (Real.log (b / a)) := le_max_left _ _
  have : (m : ℝ) * a ≤ (1 + 2 * max 0 (Real.log (b / a))) * a :=
    mul_le_mul_of_nonneg_right hmle ha.le
  nlinarith

/-- Distinct tiles with the same spatial interval have disjoint selecting halves. -/
lemma h08_upper_unique {P P' : Tile1} (hI : P.I = P'.I) {y : ℝ} (hy : y ∈ P.upper)
    (hy' : y ∈ P'.upper) : P = P' := by
  obtain ⟨k, l, u⟩ := P
  obtain ⟨k', l', u'⟩ := P'
  simp only [Tile1.I, DInt.mk.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  simp only [Tile1.upper, mem_Ico] at hy hy'
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
  have h1 : (u : ℝ) < u' + 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h2 : (u' : ℝ) < u + 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h1' : u < u' + 1 := by exact_mod_cast h1
  have h2' : u' < u + 1 := by exact_mod_cast h2
  have : u = u' := by omega
  subst this; rfl

lemma h08_fiber_le_one (Q : Finset Tile1) (I : DInt) (y : ℝ) :
    ∑ P ∈ Q.filter (fun P ↦ P.I = I), (if y ∈ P.upper then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  by_cases h : ∃ P0 ∈ Q.filter (fun P ↦ P.I = I), y ∈ P0.upper
  · obtain ⟨P0, hP0, hy0⟩ := h
    rw [Finset.sum_eq_single P0]
    · simp [hy0]
    · intro P hP hne
      have hy : y ∉ P.upper := by
        intro hy
        exact hne (h08_upper_unique (((Finset.mem_filter.1 hP).2).trans
          ((Finset.mem_filter.1 hP0).2).symm) hy hy0)
      simp [hy]
    · intro h; exact absurd hP0 h
  · push Not at h
    rw [Finset.sum_eq_zero fun P hP => by simp [h P hP]]
    exact zero_le_one

/-- Coefficient bound from a witness at distance at most `h' ≥ |I_P|`. -/
lemma h08_coeff_gen (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (f : ℝ → ℂ) (hf : Measurable f) (lam : ℝ) (hlam : 0 ≤ lam) (P : Tile1) (z h' : ℝ)
    (hh' : P.I.length ≤ h') (hz : |z - P.cI| ≤ h')
    (hwit : ∀ a b : ℝ, a < b → z ∈ Icc a b →
      ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ENNReal.ofReal (lam * (b - a))) :
    ‖coeff f (wavePhi P)‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * (16 * lam * h') := by
  have hl := h04_length_pos P.I
  have hh'0 : 0 < h' := hl.trans_le hh'
  have h1 := h03_coeff_enorm K hK0 hK f P
  have h2 : ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹) ≤
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (((1 + |y - P.cI| / h') ^ 2)⁻¹) := by
    refine lintegral_mono fun y => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have ht0 : 0 ≤ |y - P.cI| / h' := by positivity
    have ht : |y - P.cI| / h' ≤ |y - P.cI| / P.I.length :=
      div_le_div_of_nonneg_left (abs_nonneg _) hl hh'
    have hA : 1 ≤ 1 + |y - P.cI| / P.I.length := by linarith
    calc ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹ ≤ ((1 + |y - P.cI| / P.I.length) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ hA (by norm_num))
      _ ≤ ((1 + |y - P.cI| / h') ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have h3 := h03_weighted f hf lam P.cI h' z hh'0 hlam hz hwit
  have h4 : ‖coeff f (wavePhi P)‖ₑ ≤
      ENNReal.ofReal (K * (Real.sqrt P.I.length)⁻¹ * (16 * lam * h')) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul_right (h2.trans h3) _)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4

lemma h08_coeff (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (F : Set ℝ) (f : ℝ → ℂ) (hf : Measurable f) (hdom : dominated f F) (lam : ℝ)
    (hlam : 0 ≤ lam) (P : Tile1) (z R : ℝ) (hR : 1 ≤ R)
    (hz : maximal1 (indC F) z ≤ ENNReal.ofReal lam) (hzc : |z - P.cI| ≤ R * P.I.length) :
    ‖coeff f (wavePhi P)‖ ≤ 16 * K * min 1 (lam * R) * Real.sqrt P.I.length := by
  have hl := h04_length_pos P.I
  have hs : 0 < Real.sqrt P.I.length := Real.sqrt_pos.2 hl
  have hss : Real.sqrt P.I.length * Real.sqrt P.I.length = P.I.length := Real.mul_self_sqrt hl.le
  have hfar := h08_coeff_gen K hK0 hK f hf lam hlam P z (R * P.I.length)
    (le_mul_of_one_le_left hl.le hR) hzc (h03_witness F f hdom lam z hz)
  have hfb : ∀ y, ‖f y‖ ≤ 1 := fun y => (hdom y).trans (by split_ifs <;> norm_num)
  have hwit1 : ∀ a b : ℝ, a < b → P.cI ∈ Icc a b →
      ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ENNReal.ofReal (1 * (b - a)) := by
    intro a b _ _
    calc ∫⁻ y in Icc a b, ‖f y‖ₑ ≤ ∫⁻ _ in Icc a b, 1 :=
          lintegral_mono fun y => by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hfb y)
      _ = ENNReal.ofReal (1 * (b - a)) := by
          rw [setLIntegral_const, one_mul, Real.volume_Icc, one_mul]
  have hnear := h08_coeff_gen K hK0 hK f hf 1 zero_le_one P P.cI P.I.length le_rfl
    (by simp; exact hl.le) hwit1
  set s := Real.sqrt P.I.length with hs_def
  have e1 : K * s⁻¹ * (16 * lam * (R * P.I.length)) = 16 * K * (lam * R) * s := by
    rw [← hss]; field_simp
  have e2 : K * s⁻¹ * (16 * 1 * P.I.length) = 16 * K * 1 * s := by
    rw [← hss]; field_simp
  rw [e1] at hfar
  rw [e2] at hnear
  rcases le_total 1 (lam * R) with h | h
  · rw [min_eq_left h]; exact hnear
  · rw [min_eq_right h]; exact hfar

/-- The dual tail outside an interval at distance `μ h` from the centre. -/
lemma h08_tail (c h a b μ : ℝ) (hh : 0 < h) (hμ : 0 ≤ μ) (ha : a + μ * h ≤ c)
    (hb : c + μ * h ≤ b) :
    ∫⁻ x, ENNReal.ofReal (((1 + |x - c| / h) ^ 4)⁻¹) * (Ico a b)ᶜ.indicator 1 x ≤
      ENNReal.ofReal (16 * h * ((1 + μ) ^ 2)⁻¹) := by
  have hpt : ∀ x, ENNReal.ofReal (((1 + |x - c| / h) ^ 4)⁻¹) * (Ico a b)ᶜ.indicator 1 x ≤
      ENNReal.ofReal (((1 + μ) ^ 2)⁻¹) * (‖(1 : ℂ)‖ₑ *
        ENNReal.ofReal (((1 + |x - c| / h) ^ 2)⁻¹)) := by
    intro x
    by_cases hx : x ∈ Ico a b
    · simp [hx]
    · rw [indicator_of_mem (show x ∈ (Ico a b)ᶜ from hx), Pi.one_apply, mul_one, enorm_one,
        one_mul, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hd : μ * h ≤ |x - c| := by
        have hμh := mul_nonneg hμ hh.le
        simp only [mem_Ico, not_and_or, not_le, not_lt] at hx
        rcases hx with hx | hx
        · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have ht : μ ≤ |x - c| / h := by rw [le_div_iff₀ hh]; exact hd
      have h0 : 0 ≤ |x - c| / h := by positivity
      rw [← mul_inv, ← mul_pow]
      apply inv_anti₀ (by positivity)
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
  calc ∫⁻ x, ENNReal.ofReal (((1 + |x - c| / h) ^ 4)⁻¹) * (Ico a b)ᶜ.indicator 1 x
      ≤ ∫⁻ x, ENNReal.ofReal (((1 + μ) ^ 2)⁻¹) * (‖(1 : ℂ)‖ₑ *
          ENNReal.ofReal (((1 + |x - c| / h) ^ 2)⁻¹)) := lintegral_mono hpt
    _ = ENNReal.ofReal (((1 + μ) ^ 2)⁻¹) * ∫⁻ x, ‖(fun _ : ℝ => (1 : ℂ)) x‖ₑ *
          ENNReal.ofReal (((1 + |x - c| / h) ^ 2)⁻¹) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (((1 + μ) ^ 2)⁻¹) * ENNReal.ofReal (16 * 1 * h) := by
        gcongr
        refine h03_weighted (fun _ => (1 : ℂ)) measurable_const 1 c h c hh zero_le_one
          (by simp; exact hh.le) fun a b hab _ => ?_
        simp only [enorm_one, setLIntegral_const, one_mul, Real.volume_Icc]
        exact le_rfl
    _ = ENNReal.ofReal (16 * h * ((1 + μ) ^ 2)⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

lemma h08_sq_sum (n : ℕ) :
    ∑ m ∈ Finset.range n, ((1 + (m : ℝ)) ^ 2)⁻¹ ≤ (2 : ℝ) - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : ((1 + (n : ℝ)) ^ 2)⁻¹ ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

lemma h08_msum (n : ℕ) :
    ∑ m ∈ Finset.range n, ((1 + ((min m (n - 1 - m) : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 4 := by
  have hpt : ∀ m ∈ Finset.range n, ((1 + ((min m (n - 1 - m) : ℕ) : ℝ)) ^ 2)⁻¹ ≤
      ((1 + (m : ℝ)) ^ 2)⁻¹ + ((1 + ((n - 1 - m : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro m _
    have h1 : 0 ≤ ((1 + (m : ℝ)) ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ ((1 + ((n - 1 - m : ℕ) : ℝ)) ^ 2)⁻¹ := by positivity
    rcases le_total m (n - 1 - m) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  have hr : ∑ m ∈ Finset.range n, ((1 + ((n - 1 - m : ℕ) : ℝ)) ^ 2)⁻¹ =
      ∑ m ∈ Finset.range n, ((1 + (m : ℝ)) ^ 2)⁻¹ :=
    Finset.sum_range_reflect (fun m => ((1 + (m : ℝ)) ^ 2)⁻¹) n
  rw [hr]
  have := h08_sq_sum n
  have : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The maximal dyadic interval of `Ω` above `I`, with a witness outside `Ω` in its parent. -/
lemma h08_maximal (Ω : Set ℝ) (hΩ : volume Ω < ∞) (I : DInt) (hI : I.set ⊆ Ω) :
    ∃ J : DInt, I.set ⊆ J.set ∧ J.set ⊆ Ω ∧
      (∀ J' : DInt, J.set ⊆ J'.set → J'.set ⊆ Ω → J' = J) ∧
      ∃ z : ℝ, z ∉ Ω ∧ ∀ x ∈ J.set, |z - x| ≤ 2 * J.length := by
  set T : ℕ → Prop := fun j => ∃ J : DInt, J.k = I.k + j ∧ I.set ⊆ J.set ∧ J.set ⊆ Ω with hT
  have hbound : ∀ j, T j → (2 : ℝ) ^ (I.k + j) ≤ (volume Ω).toReal := by
    rintro j ⟨J, hJk, _, hJΩ⟩
    have h1 := measure_mono (μ := volume) hJΩ
    rw [h04_volume, ENNReal.ofReal_le_iff_le_toReal hΩ.ne] at h1
    rw [← hJk]; exact h1
  have hex : ∃ j, ¬ T (j + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((volume Ω).toReal / (2 : ℝ) ^ I.k)
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, fun hTn => ?_⟩
    have h1 := hbound _ hTn
    have hp : (0 : ℝ) < (2 : ℝ) ^ I.k := by positivity
    rw [div_lt_iff₀ hp] at hn
    have e : (2 : ℝ) ^ (I.k + ((n + 1 : ℕ) : ℤ)) = 2 ^ n * 2 ^ I.k * 2 := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, pow_succ]; ring
    rw [e] at h1
    have : (0 : ℝ) < 2 ^ n * 2 ^ I.k := by positivity
    linarith
  have hT0 : T (Nat.find hex) := by
    by_cases h0 : Nat.find hex = 0
    · rw [h0]; exact ⟨I, by simp, subset_rfl, hI⟩
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have := Nat.find_min hex (show i < Nat.find hex by omega)
      rw [hi]; exact not_not.1 this
  obtain ⟨J, hJk, hIJ, hJΩ⟩ := hT0
  obtain ⟨m, hm⟩ := Cell.exists_parent J.k J.ℓ 0
  set Par : DInt := ⟨J.k + 1, m⟩ with hPar_def
  have hJPar : J.set ⊆ Par.set := by
    rw [h04_set_eq_cell J, h04_set_eq_cell Par]; exact hm
  have hPar : ¬ Par.set ⊆ Ω := by
    intro h
    refine Nat.find_spec hex ⟨Par, ?_, hIJ.trans hJPar, h⟩
    simp only [hPar_def, hJk]; push_cast; ring
  obtain ⟨z, hzP, hzΩ⟩ := not_subset.1 hPar
  refine ⟨J, hIJ, hJΩ, ?_, z, hzΩ, fun x hx => ?_⟩
  · intro J' hJJ' hJ'Ω
    have hk := h04_k_le hJJ'
    by_cases hk' : J'.k = J.k
    · exact (h04_eq_of_subset hJJ' hk'.symm).symm
    · exfalso
      have hlt : Par.k ≤ J'.k := by simp only [hPar_def]; omega
      rcases Cell.nested_aux (Cell.mk Par.k Par.ℓ 0) (Cell.mk J'.k J'.ℓ 0) rfl hlt with hd | hsub
      · rw [← h04_set_eq_cell, ← h04_set_eq_cell] at hd
        obtain ⟨x0, hx0⟩ := h04_nonempty J
        exact Set.disjoint_left.1 hd (hJPar hx0) (hJJ' hx0)
      · rw [← h04_set_eq_cell, ← h04_set_eq_cell] at hsub
        exact hPar (hsub.trans hJ'Ω)
  · have h1 := h03_abs_sub_le hzP (hJPar hx)
    have e : Par.length = 2 * J.length := by
      simp only [DInt.length, hPar_def]; rw [zpow_add_one₀ (by norm_num)]; ring
    rwa [e] at h1

/-- Position of a dyadic subinterval. -/
lemma h08_index (I J : DInt) (h : I.set ⊆ J.set) :
    ∃ r m : ℕ, J.k = I.k + r ∧ I.ℓ = 2 ^ r * J.ℓ + m ∧ m < 2 ^ r := by
  have hk := h04_k_le h
  obtain ⟨r, hr⟩ : ∃ r : ℕ, J.k = I.k + r := ⟨(J.k - I.k).toNat, by omega⟩
  have hx := h (h04_left_mem I)
  simp only [DInt.set, mem_Ico] at hx
  have hp : (0 : ℝ) < (2 : ℝ) ^ I.k := by positivity
  have e : (2 : ℝ) ^ J.k = (2 : ℝ) ^ I.k * 2 ^ r := by
    rw [hr, zpow_add₀ (by norm_num), zpow_natCast]
  rw [e] at hx
  have h1 : (2 : ℝ) ^ r * J.ℓ ≤ I.ℓ := by
    have := hx.1
    by_contra hc; push Not at hc; nlinarith
  have h2 : (I.ℓ : ℝ) < 2 ^ r * J.ℓ + 2 ^ r := by
    have := hx.2
    by_contra hc; push Not at hc; nlinarith
  have h1' : (2 : ℤ) ^ r * J.ℓ ≤ I.ℓ := by exact_mod_cast h1
  have h2' : I.ℓ < (2 : ℤ) ^ r * J.ℓ + 2 ^ r := by exact_mod_cast h2
  refine ⟨r, (I.ℓ - 2 ^ r * J.ℓ).toNat, hr, by omega, ?_⟩
  have : ((2 : ℕ) ^ r : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
  omega

lemma h08_cI_eq {P : Tile1} {I : DInt} (h : P.I = I) :
    P.cI = (2 : ℝ) ^ I.k * (I.ℓ + 1 / 2) := by rw [← h]; rfl

lemma h08_len_eq {P : Tile1} {I : DInt} (h : P.I = I) : P.I.length = I.length := by rw [h]

/-- The contribution of all tiles with a fixed spatial interval `I` below the maximal `J`. -/
lemma h08_perI (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ (P : Tile1) (y : ℝ),
      ‖wavePhi P y‖ ≤ K * (Real.sqrt P.I.length)⁻¹ * ((1 + |y - P.cI| / P.I.length) ^ 4)⁻¹)
    (F : Set ℝ) (f : ℝ → ℂ) (hf : Measurable f) (hdom : dominated f F) (lam : ℝ)
    (hlam0 : 0 < lam) (G : Set ℝ) (g : ℝ → ℂ) (hgdom : dominated g (G \ exceptional F lam))
    (N : ℝ → ℝ) (hN : Measurable N) (Q : Finset Tile1) (I J : DInt) (r m : ℕ)
    (hIJ : I.set ⊆ J.set) (hJΩ : J.set ⊆ exceptional F lam) (z : ℝ)
    (hz : z ∉ exceptional F lam) (hzJ : ∀ x ∈ J.set, |z - x| ≤ 2 * J.length)
    (hr : J.k = I.k + r) (hm : I.ℓ = 2 ^ r * J.ℓ + m) (hmlt : m < 2 ^ r) :
    ∑ P ∈ Q.filter (fun P ↦ P.I = I), ‖coeff f (wavePhi P)‖ₑ *
        ‖∫ x, wavePhi P x * (if N x ∈ P.upper then 1 else 0) * conj (g x)‖ₑ ≤
      ENNReal.ofReal (256 * K ^ 2 * J.length * (min 1 (2 * lam * 2 ^ r) * ((2 : ℝ) ^ r)⁻¹)) *
        ENNReal.ofReal (((1 + ((min m (2 ^ r - 1 - m) : ℕ) : ℝ)) ^ 2)⁻¹) := by
  set h : ℝ := I.length with hh_def
  have hh : 0 < h := h04_length_pos I
  set c : ℝ := (2 : ℝ) ^ I.k * (I.ℓ + 1 / 2) with hc_def
  set R : ℝ := 2 * 2 ^ r with hR_def
  have h2r : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hR : 1 ≤ R := by rw [hR_def]; linarith
  have hJlen : J.length = 2 ^ r * h := by
    simp only [DInt.length, hh_def, hr]; rw [zpow_add₀ (by norm_num), zpow_natCast]; ring
  set μ : ℕ := min m (2 ^ r - 1 - m) with hμ_def
  set W : ℝ := 16 * K * min 1 (lam * R) * Real.sqrt h with hW_def
  set A : ℝ := K * (Real.sqrt h)⁻¹ with hA_def
  set E : ℝ → ℝ≥0∞ := (J.set)ᶜ.indicator 1 with hE_def
  set ρ : ℝ → ℝ := fun x => ((1 + |x - c| / h) ^ 4)⁻¹ with hρ_def
  set D : Tile1 → ℝ → ℝ≥0∞ := fun P x => if N x ∈ P.upper then 1 else 0 with hD_def
  have hzw : maximal1 (indC F) z ≤ ENNReal.ofReal lam := not_lt.1 hz
  -- coefficient
  have hcoef : ∀ P ∈ Q.filter (fun P ↦ P.I = I), ‖coeff f (wavePhi P)‖ₑ ≤ ENNReal.ofReal W := by
    intro P hP
    have hPI := (Finset.mem_filter.1 hP).2
    have hcP : P.cI ∈ J.set := hIJ (hPI ▸ h03_cI_mem P)
    have hzc : |z - P.cI| ≤ R * P.I.length := by
      rw [h08_len_eq hPI]
      have := hzJ _ hcP
      rw [hJlen] at this
      rw [hR_def]; linarith
    have := h08_coeff K hK0 hK F f hf hdom lam hlam0.le P z R hR hzw hzc
    rw [h08_len_eq hPI] at this
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal this
  -- dual integral
  have hgE : ∀ x, ‖g x‖ₑ ≤ E x := by
    intro x
    by_cases hx : x ∈ J.set
    · have h1 := hgdom x
      have hx' : x ∉ G \ exceptional F lam := fun h' => h'.2 (hJΩ hx)
      rw [ite_eq_right hx'] at h1
      have : g x = 0 := norm_le_zero_iff.1 h1
      simp [this]
    · rw [hE_def, indicator_of_mem (show x ∈ (J.set)ᶜ from hx), Pi.one_apply]
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h1 := hgdom x
      split_ifs at h1 <;> linarith
  have hdual : ∀ P ∈ Q.filter (fun P ↦ P.I = I),
      ‖∫ x, wavePhi P x * (if N x ∈ P.upper then 1 else 0) * conj (g x)‖ₑ ≤
        ∫⁻ x, ENNReal.ofReal (A * ρ x) * D P x * E x := by
    intro P hP
    have hPI := (Finset.mem_filter.1 hP).2
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
    rw [enorm_mul, enorm_mul, RCLike.enorm_conj]
    refine mul_le_mul' (mul_le_mul' ?_ ?_) (hgE x)
    · rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have := hK P x
      rw [h08_len_eq hPI, h08_cI_eq hPI] at this
      exact this
    · simp only [hD_def]; split_ifs <;> simp
  have hmeas : ∀ P ∈ Q.filter (fun P ↦ P.I = I),
      Measurable (fun x => ENNReal.ofReal (A * ρ x) * D P x * E x) := by
    intro P _
    refine (Measurable.mul ?_ ?_).mul ?_
    · exact ENNReal.measurable_ofReal.comp (by fun_prop)
    · exact Measurable.ite (hN measurableSet_Ico) measurable_const measurable_const
    · exact measurable_const.indicator (h04_measurableSet J).compl
  -- the frequency sum
  have hsum : ∑ P ∈ Q.filter (fun P ↦ P.I = I), ‖coeff f (wavePhi P)‖ₑ *
        ‖∫ x, wavePhi P x * (if N x ∈ P.upper then 1 else 0) * conj (g x)‖ₑ ≤
      ENNReal.ofReal W * ∫⁻ x, ENNReal.ofReal (A * ρ x) * E x := by
    calc _ ≤ ∑ P ∈ Q.filter (fun P ↦ P.I = I),
          ENNReal.ofReal W * ∫⁻ x, ENNReal.ofReal (A * ρ x) * D P x * E x :=
          Finset.sum_le_sum fun P hP => mul_le_mul' (hcoef P hP) (hdual P hP)
      _ = ENNReal.ofReal W * ∫⁻ x, ∑ P ∈ Q.filter (fun P ↦ P.I = I),
            ENNReal.ofReal (A * ρ x) * D P x * E x := by
          rw [← Finset.mul_sum, lintegral_finsetSum _ hmeas]
      _ ≤ ENNReal.ofReal W * ∫⁻ x, ENNReal.ofReal (A * ρ x) * E x := by
          gcongr with x
          calc ∑ P ∈ Q.filter (fun P ↦ P.I = I), ENNReal.ofReal (A * ρ x) * D P x * E x
              = ENNReal.ofReal (A * ρ x) * E x *
                  ∑ P ∈ Q.filter (fun P ↦ P.I = I), D P x := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ => by ring
            _ ≤ ENNReal.ofReal (A * ρ x) * E x * 1 :=
                mul_le_mul_right (h08_fiber_le_one Q I (N x)) _
            _ = _ := mul_one _
  -- the tail
  have hμm : (μ : ℝ) ≤ m := by exact_mod_cast min_le_left _ _
  have hμm' : (μ : ℝ) + m + 1 ≤ 2 ^ r := by
    have h1 : μ ≤ 2 ^ r - 1 - m := min_le_right _ _
    have h2 : μ + m + 1 ≤ 2 ^ r := by omega
    exact_mod_cast h2
  have hp : (0 : ℝ) < (2 : ℝ) ^ I.k := by positivity
  have hJk : (2 : ℝ) ^ J.k = 2 ^ I.k * 2 ^ r := by
    rw [hr, zpow_add₀ (by norm_num), zpow_natCast]
  have hmR : (I.ℓ : ℝ) = 2 ^ r * J.ℓ + m := by exact_mod_cast hm
  have htail := h08_tail c h ((2 : ℝ) ^ J.k * J.ℓ) ((2 : ℝ) ^ J.k * (J.ℓ + 1)) μ hh
    (Nat.cast_nonneg _) (by
      rw [hJk, hc_def, hmR, hh_def]; simp only [DInt.length]; nlinarith)
    (by rw [hJk, hc_def, hmR, hh_def]; simp only [DInt.length]; nlinarith)
  have hint : ∫⁻ x, ENNReal.ofReal (A * ρ x) * E x =
      ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (ρ x) * E x := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine hsum.trans ?_
  rw [hint]
  calc ENNReal.ofReal W * (ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (ρ x) * E x)
      ≤ ENNReal.ofReal W * (ENNReal.ofReal A *
          ENNReal.ofReal (16 * h * ((1 + (μ : ℝ)) ^ 2)⁻¹)) := by
        gcongr
        exact htail
    _ = _ := by
        have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
        have hss : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
        have hW0 : 0 ≤ W := by
          rw [hW_def]
          have : 0 ≤ min 1 (lam * R) := le_min zero_le_one (mul_nonneg hlam0.le (by linarith))
          positivity
        have hA0 : 0 ≤ A := by rw [hA_def]; positivity
        have hY0 : 0 ≤ 256 * K ^ 2 * J.length * (min 1 (2 * lam * 2 ^ r) * ((2 : ℝ) ^ r)⁻¹) := by
          have := h04_length_pos J
          have : 0 ≤ min 1 (2 * lam * 2 ^ r) := le_min zero_le_one (by positivity)
          positivity
        rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul hY0]
        congr 1
        rw [hW_def, hA_def, hJlen, hR_def, show lam * (2 * 2 ^ r) = 2 * lam * 2 ^ r by ring]
        set s := Real.sqrt h
        rw [← hss]
        field_simp
        ring

lemma h08_geom (C7 : ℝ)
    (hH07 : ∀ a b : ℝ, 0 < a → 0 < b →
      Summable (fun n : ℕ ↦ min a ((2 : ℝ) ^ (-(n : ℤ)) * b)) ∧
      ∑' n : ℕ, min a ((2 : ℝ) ^ (-(n : ℤ)) * b) ≤ C7 * a * (1 + max 0 (Real.log (b / a))))
    (K L lam : ℝ) (hL : 0 ≤ L) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∑' r : ℕ, ENNReal.ofReal (256 * K ^ 2 * L * (min 1 (2 * lam * 2 ^ r) * ((2 : ℝ) ^ r)⁻¹)) *
        ENNReal.ofReal 4 ≤
      ENNReal.ofReal L *
        ENNReal.ofReal (2048 * K ^ 2 * C7 * lam * (1 + Real.log (1 / lam))) := by
  obtain ⟨hs, hle⟩ := hH07 lam 1 hlam0 one_pos
  have hlog0 : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by rw [le_div_iff₀ hlam0]; linarith)
  rw [max_eq_right hlog0] at hle
  set c : ℝ := 2048 * K ^ 2 * L with hc_def
  have hc : 0 ≤ c := by positivity
  set m : ℕ → ℝ := fun n ↦ min lam ((2 : ℝ) ^ (-(n : ℤ)) * 1) with hm_def
  have hm0 : ∀ n, 0 ≤ m n := fun n => le_min hlam0.le (by positivity)
  have hpt : ∀ r : ℕ, ENNReal.ofReal (256 * K ^ 2 * L * (min 1 (2 * lam * 2 ^ r) *
      ((2 : ℝ) ^ r)⁻¹)) * ENNReal.ofReal 4 ≤ ENNReal.ofReal (c * m r) := by
    intro r
    rw [← ENNReal.ofReal_mul (by
      have : 0 ≤ min 1 (2 * lam * 2 ^ r) := le_min zero_le_one (by positivity)
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hp : (0 : ℝ) < 2 ^ r := by positivity
    have e : (2 : ℝ) ^ (-(r : ℤ)) * 1 = ((2 : ℝ) ^ r)⁻¹ := by
      rw [zpow_neg, zpow_natCast, mul_one]
    have hmin : min 1 (2 * lam * 2 ^ r) * ((2 : ℝ) ^ r)⁻¹ ≤ 2 * m r := by
      simp only [hm_def, e]
      rw [min_mul_of_nonneg _ _ (by positivity), one_mul,
        mul_assoc, mul_inv_cancel₀ hp.ne', mul_one, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      rw [min_comm]
      exact min_le_min le_rfl (by linarith [inv_pos.2 hp])
    have hK2 : 0 ≤ 256 * K ^ 2 * L := by positivity
    calc 256 * K ^ 2 * L * (min 1 (2 * lam * 2 ^ r) * ((2 : ℝ) ^ r)⁻¹) * 4
        ≤ 256 * K ^ 2 * L * (2 * m r) * 4 := by gcongr
      _ = c * m r := by rw [hc_def]; ring
  calc _ ≤ ∑' r : ℕ, ENNReal.ofReal (c * m r) := ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal (∑' r : ℕ, c * m r) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hc (hm0 n)) (hs.mul_left c)).symm
    _ ≤ ENNReal.ofReal (c * (C7 * lam * (1 + Real.log (1 / lam)))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hle hc
    _ = _ := by
        rw [← ENNReal.ofReal_mul hL]; congr 1; rw [hc_def]; ring

/-- Tiles inside the exceptional set `Ω = {M 1_F > λ}` have summable tails, when the
    dual function vanishes on `Ω`. Stated in `ℝ≥0∞` so `|Ω| = ∞` is harmless. -/
theorem carleson_deep_tiles_tail :
    ∃ C > 0, ∀ (Ps : Finset Tile1) (N : ℝ → ℝ) (F G : Set ℝ) (f g : ℝ → ℂ) (lam : ℝ),
      0 < lam → lam ≤ 1 → Measurable N → MeasurableSet F → MeasurableSet G →
      Measurable f → dominated f F → Measurable g → dominated g (G \ exceptional F lam) →
      ENNReal.ofReal ‖modelForm (Ps.filter (fun P ↦ P.I.set ⊆ exceptional F lam)) N f g‖ ≤
        ENNReal.ofReal (C * lam * (1 + Real.log (1 / lam))) * volume (exceptional F lam) := by
  obtain ⟨K, hK0, hK⟩ := h03_packet_decay
  obtain ⟨C7, hC7, hH07⟩ := balanced_geometric_log_sum
  refine ⟨2048 * K ^ 2 * C7, by positivity, ?_⟩
  intro Ps N F G f g lam hlam0 hlam1 hN hFm hGm hf hdom hg hgdom
  set Ω := exceptional F lam with hΩ_def
  have hlog0 : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by rw [le_div_iff₀ hlam0]; linarith)
  set X : ℝ := 2048 * K ^ 2 * C7 * lam * (1 + Real.log (1 / lam)) with hX_def
  have hX : 0 < X := by positivity
  rcases eq_or_ne (volume Ω) ⊤ with hinf | hfin
  · rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hX).ne']; exact le_top
  have hΩ : volume Ω < ∞ := lt_top_iff_ne_top.2 hfin
  set Q := Ps.filter (fun P ↦ P.I.set ⊆ Ω) with hQ_def
  choose! Jf hIJ hJΩ hJmax zf hzΩ hzJ using
    fun (I : DInt) (hI : I.set ⊆ Ω) => h08_maximal Ω hΩ I hI
  choose! rf mf hrf hmf hmlt using
    fun (I : DInt) (hI : I.set ⊆ Ω) => h08_index I (Jf I) (hIJ I hI)
  set Y : DInt → ℕ → ℝ≥0∞ := fun J r => ENNReal.ofReal (256 * K ^ 2 * J.length *
    (min 1 (2 * lam * 2 ^ r) * ((2 : ℝ) ^ r)⁻¹)) with hY_def
  set φ : ℕ → ℕ → ℝ≥0∞ := fun r m =>
    ENNReal.ofReal (((1 + ((min m (2 ^ r - 1 - m) : ℕ) : ℝ)) ^ 2)⁻¹) with hφ_def
  set term : Tile1 → ℝ≥0∞ := fun P => ‖coeff f (wavePhi P)‖ₑ *
    ‖∫ x, wavePhi P x * (if N x ∈ P.upper then 1 else 0) * conj (g x)‖ₑ with hterm_def
  set S := Q.image Tile1.I with hS_def
  have hSΩ : ∀ I ∈ S, I.set ⊆ Ω := by
    intro I hI
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hI
    exact (Finset.mem_filter.1 hP).2
  -- Step A
  have hA : ENNReal.ofReal ‖modelForm Q N f g‖ ≤ ∑ P ∈ Q, term P := by
    rw [ofReal_norm]
    unfold modelForm
    exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => by rw [enorm_mul])
  -- Step B/C
  have hB : ∑ P ∈ Q, term P ≤ ∑ I ∈ S, Y (Jf I) (rf I) * φ (rf I) (mf I) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Tile1.I) (t := S)
      (fun P hP => Finset.mem_image_of_mem _ hP)]
    refine Finset.sum_le_sum fun I hI => ?_
    have hIΩ := hSΩ I hI
    exact h08_perI K hK0 hK F f hf hdom lam hlam0 G g hgdom N hN Q I (Jf I) (rf I) (mf I)
      (hIJ I hIΩ) (hJΩ I hIΩ) (zf I) (hzΩ I hIΩ) (hzJ I hIΩ) (hrf I hIΩ) (hmf I hIΩ)
      (hmlt I hIΩ)
  -- Step D
  set Jset := S.image Jf with hJset_def
  have hD : ∑ I ∈ S, Y (Jf I) (rf I) * φ (rf I) (mf I) ≤
      ∑ J ∈ Jset, ENNReal.ofReal J.length * ENNReal.ofReal X := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Jf) (t := Jset)
      (fun I hI => Finset.mem_image_of_mem _ hI)]
    refine Finset.sum_le_sum fun J _ => ?_
    set SJ := S.filter (fun I ↦ Jf I = J) with hSJ_def
    have hSJ : ∀ I ∈ SJ, I ∈ S ∧ Jf I = J := fun I hI => Finset.mem_filter.1 hI
    calc ∑ I ∈ SJ, Y (Jf I) (rf I) * φ (rf I) (mf I)
        = ∑ I ∈ SJ, Y J (rf I) * φ (rf I) (mf I) :=
          Finset.sum_congr rfl fun I hI => by rw [(hSJ I hI).2]
      _ = ∑ r ∈ SJ.image rf, ∑ I ∈ SJ.filter (fun I ↦ rf I = r), Y J (rf I) * φ (rf I) (mf I) :=
          (Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem _ hI) _).symm
      _ ≤ ∑ r ∈ SJ.image rf, Y J r * ENNReal.ofReal 4 := by
          refine Finset.sum_le_sum fun r _ => ?_
          set SJr := SJ.filter (fun I ↦ rf I = r) with hSJr_def
          have hSJr : ∀ I ∈ SJr, (I ∈ S ∧ Jf I = J) ∧ rf I = r := fun I hI =>
            ⟨hSJ I (Finset.mem_filter.1 hI).1, (Finset.mem_filter.1 hI).2⟩
          calc ∑ I ∈ SJr, Y J (rf I) * φ (rf I) (mf I)
              = Y J r * ∑ I ∈ SJr, φ r (mf I) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun I hI => by rw [(hSJr I hI).2]
            _ = Y J r * ∑ m ∈ SJr.image mf, φ r m := by
                rw [Finset.sum_image]
                intro I1 hI1 I2 hI2 heq
                obtain ⟨⟨hI1S, hJ1⟩, hr1⟩ := hSJr I1 hI1
                obtain ⟨⟨hI2S, hJ2⟩, hr2⟩ := hSJr I2 hI2
                have hΩ1 := hSΩ I1 hI1S
                have hΩ2 := hSΩ I2 hI2S
                have k1 := hrf I1 hΩ1
                have k2 := hrf I2 hΩ2
                have l1 := hmf I1 hΩ1
                have l2 := hmf I2 hΩ2
                rw [hJ1, hr1] at k1 l1
                rw [hJ2, hr2] at k2 l2
                have heq' : (mf I1 : ℤ) = mf I2 := by exact_mod_cast heq
                obtain ⟨a1, b1⟩ := I1
                obtain ⟨a2, b2⟩ := I2
                simp only [DInt.mk.injEq] at k1 k2 l1 l2 ⊢
                constructor
                · omega
                · rw [l1, l2, heq']
            _ ≤ Y J r * ∑ m ∈ Finset.range (2 ^ r), φ r m := by
                gcongr
                intro m hm
                obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hm
                obtain ⟨⟨hIS, _⟩, hr⟩ := hSJr I hI
                rw [Finset.mem_range, ← hr]
                exact hmlt I (hSΩ I hIS)
            _ ≤ Y J r * ENNReal.ofReal 4 := by
                gcongr
                rw [hφ_def]
                dsimp only
                rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
                exact ENNReal.ofReal_le_ofReal (h08_msum (2 ^ r))
      _ ≤ ∑' r : ℕ, Y J r * ENNReal.ofReal 4 := ENNReal.sum_le_tsum _
      _ ≤ ENNReal.ofReal J.length * ENNReal.ofReal X :=
          h08_geom C7 hH07 K J.length lam (h04_length_pos J).le hlam0 hlam1
  -- Step E
  have hE : ∑ J ∈ Jset, ENNReal.ofReal J.length * ENNReal.ofReal X ≤
      volume Ω * ENNReal.ofReal X := by
    rw [← Finset.sum_mul]
    gcongr
    have hdisj : (Jset : Set DInt).PairwiseDisjoint DInt.set := by
      intro J1 hJ1 J2 hJ2 hne
      obtain ⟨I1, hI1, rfl⟩ := Finset.mem_image.1 hJ1
      obtain ⟨I2, hI2, rfl⟩ := Finset.mem_image.1 hJ2
      have hΩ1 := hSΩ I1 hI1
      have hΩ2 := hSΩ I2 hI2
      rcases h04_nested (Jf I1) (Jf I2) with hd | hs | hs
      · exact hd
      · exact absurd (hJmax I1 hΩ1 (Jf I2) hs (hJΩ I2 hΩ2)).symm hne
      · exact absurd (hJmax I2 hΩ2 (Jf I1) hs (hJΩ I1 hΩ1)) hne
    calc ∑ J ∈ Jset, ENNReal.ofReal J.length = ∑ J ∈ Jset, volume J.set :=
          Finset.sum_congr rfl fun J _ => (h04_volume J).symm
      _ = volume (⋃ J ∈ Jset, J.set) :=
          (measure_biUnion_finset hdisj fun J _ => h04_measurableSet J).symm
      _ ≤ volume Ω := by
          apply measure_mono
          refine iUnion₂_subset fun J hJ => ?_
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hJ
          exact hJΩ I (hSΩ I hI)
  calc ENNReal.ofReal ‖modelForm Q N f g‖ ≤ volume Ω * ENNReal.ofReal X :=
        hA.trans (hB.trans (hD.trans hE))
    _ = ENNReal.ofReal X * volume Ω := mul_comm _ _

lemma h09_combo : ∃ C > 0, ∀ (Ps : Finset Tile1) (N : ℝ → ℝ) (F G : Set ℝ) (f g : ℝ → ℂ) (s : ℝ),
    Measurable N → finitePositive F → finitePositive G →
    Measurable f → dominated f F → Measurable g → dominated g G →
    0 < s → energy f Ps ≤ ENNReal.ofReal s →
    ‖modelForm Ps N f g‖ ≤ C * (s * volumeR G) *
      (1 + max 0 (Real.log (Real.sqrt (volumeR F * volumeR G) / (s * volumeR G)))) := by
  obtain ⟨C6, hC6, h6⟩ := balanced_carleson_mass_energy_iteration
  obtain ⟨C7, hC7, h7⟩ := balanced_geometric_log_sum
  refine ⟨C6 * C7, by positivity, ?_⟩
  intro Ps N F G f g s hN hF hG hf hdf hg hdg hs hen
  have hφ : 0 < volumeR F := ENNReal.toReal_pos hF.2.1.ne' hF.2.2.ne
  have hγ : 0 < volumeR G := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  have ha : 0 < s * volumeR G := mul_pos hs hγ
  have hb : 0 < Real.sqrt (volumeR F * volumeR G) := Real.sqrt_pos.2 (mul_pos hφ hγ)
  obtain ⟨hsum, hle⟩ := h7 _ _ ha hb
  have hnn : ∀ n : ℕ, 0 ≤ min (s * volumeR G)
      ((2 : ℝ) ^ (-(n : ℤ)) * Real.sqrt (volumeR F * volumeR G)) :=
    fun n => le_min ha.le (by positivity)
  have h1 := h6 Ps N F G f g s hN hF hG hf hdf hg hdg hs.le hen
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_mul hC6.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC6.le (tsum_nonneg hnn))] at h1
  calc _ ≤ _ := h1
    _ ≤ C6 * (C7 * (s * volumeR G) * (1 + max 0 (Real.log
          (Real.sqrt (volumeR F * volumeR G) / (s * volumeR G))))) :=
        mul_le_mul_of_nonneg_left hle hC6.le
    _ = _ := by ring

lemma h09_log (s A B : ℝ) (hs : 1 ≤ s) (hA : 0 < A) (hB : 0 < B) :
    max 0 (Real.log (Real.sqrt (A * B) / (s * B))) ≤ |Real.log (A / B)| := by
  have hsq : 0 < Real.sqrt (A * B) := Real.sqrt_pos.2 (mul_pos hA hB)
  have h1 : Real.log (Real.sqrt (A * B) / (s * B)) ≤ Real.log (Real.sqrt (A * B) / B) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hsq.le hB (by nlinarith))
  have h2 : Real.log (Real.sqrt (A * B) / B) = Real.log (A / B) / 2 := by
    rw [Real.log_div hsq.ne' hB.ne', Real.log_sqrt (mul_pos hA hB).le,
      Real.log_mul hA.ne' hB.ne', Real.log_div hA.ne' hB.ne']
    ring
  have h3 := le_abs_self (Real.log (A / B))
  have h4 := abs_nonneg (Real.log (A / B))
  refine max_le h4 ?_
  rw [h2] at h1
  linarith

lemma h09_log_swap (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    |Real.log (B / A)| = |Real.log (A / B)| := by
  rw [Real.log_div hB.ne' hA.ne', Real.log_div hA.ne' hB.ne', ← abs_neg]
  ring_nf

lemma h09_indC_measurable (F : Set ℝ) (hF : MeasurableSet F) : Measurable (indC F) :=
  Measurable.ite hF measurable_const measurable_const

lemma h09_lintegral_indC (F : Set ℝ) (hF : MeasurableSet F) :
    ∫⁻ y, ‖indC F y‖ₑ = volume F := by
  have : (fun y => ‖indC F y‖ₑ) = F.indicator 1 := by
    funext y
    unfold indC
    by_cases hy : y ∈ F <;> simp [hy]
  rw [this, lintegral_indicator_one hF]

/-- Major-subset logarithmic bound. `G'` may depend on `F, G, f` but is chosen before
    the finite collection, the selector, and `g`. -/
theorem carleson_major_subset_log_bound :
    ∃ C > 0, ∀ (F G : Set ℝ) (f : ℝ → ℂ), finitePositive F → finitePositive G →
      Measurable f → dominated f F →
      ∃ G' : Set ℝ, MeasurableSet G' ∧ G' ⊆ G ∧ volume G / 2 ≤ volume G' ∧
        ∀ (Ps : Finset Tile1) (N : ℝ → ℝ) (g : ℝ → ℂ), Measurable N →
          Measurable g → dominated g G' →
          ‖modelForm Ps N f g‖ ≤ C * min (volumeR F) (volumeR G) *
            (1 + |Real.log (volumeR F / volumeR G)|) := by
  obtain ⟨Cc, hCc, hcombo⟩ := h09_combo
  obtain ⟨-, C4, hC4, hH04⟩ := local_weak_square_implies_size
  obtain ⟨C5, hC5, hH05⟩ := bounded_input_carleson_size
  obtain ⟨C8, hC8, hH08⟩ := carleson_deep_tiles_tail
  obtain ⟨hMmeas, ⟨Cw, hCw, hweak⟩, -⟩ := Maximal.uncentered_and_strong_maximal_bounds.1
  set s5 : ℝ := max C5 1 with hs5_def
  set s4 : ℝ := max C4 1 with hs4_def
  set C0 : ℝ := 2 * Cw + 1 with hC0_def
  have hs5 : 1 ≤ s5 := le_max_right _ _
  have hs4 : 1 ≤ s4 := le_max_right _ _
  have hC0 : 1 ≤ C0 := by linarith
  set Ct : ℝ := Cc * s5 * C0 + C8 * Cw + Cc * s4 * C0 + 1 with hCt_def
  have hCt1 : Cc * s5 * C0 ≤ Ct := by
    have : 0 ≤ C8 * Cw := by positivity
    have : 0 ≤ Cc * s4 * C0 := by positivity
    linarith
  have hCt2 : C8 * Cw + Cc * s4 * C0 ≤ Ct := by
    have : 0 ≤ Cc * s5 * C0 := by positivity
    linarith
  refine ⟨Ct, by positivity, ?_⟩
  intro F G f hF hG hf hdom
  set φ : ℝ := volumeR F with hφ_def
  set γ : ℝ := volumeR G with hγ_def
  have hφ : 0 < φ := ENNReal.toReal_pos hF.2.1.ne' hF.2.2.ne
  have hγ : 0 < γ := ENNReal.toReal_pos hG.2.1.ne' hG.2.2.ne
  set L : ℝ := 1 + |Real.log (φ / γ)| with hL_def
  have hL : 1 ≤ L := by have := abs_nonneg (Real.log (φ / γ)); linarith
  have hm0 : 0 < min φ γ := lt_min hφ hγ
  have hmL : 0 ≤ min φ γ * L := by positivity
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => (hdom x).trans (by split_ifs <;> norm_num)
  by_cases hcase : γ ≤ C0 * φ
  · refine ⟨G, hG.1, subset_rfl, ENNReal.half_le_self, fun Ps N g hN hg hgdom => ?_⟩
    have hen : energy f Ps ≤ ENNReal.ofReal s5 :=
      (hH05 f hf hfb Ps).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h1 := hcombo Ps N F G f g s5 hN hF hG hf hdom hg hgdom (by positivity) hen
    have h2 := h09_log s5 φ γ hs5 hφ hγ
    have h3 : γ ≤ C0 * min φ γ := by
      rcases le_total φ γ with h | h
      · rw [min_eq_left h]; exact hcase
      · rw [min_eq_right h]; nlinarith
    calc ‖modelForm Ps N f g‖
        ≤ Cc * (s5 * γ) * (1 + max 0 (Real.log (Real.sqrt (φ * γ) / (s5 * γ)))) := h1
      _ ≤ Cc * (s5 * (C0 * min φ γ)) * L := by
          apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hCc.le
      _ = (Cc * s5 * C0) * (min φ γ * L) := by ring
      _ ≤ Ct * (min φ γ * L) := mul_le_mul_of_nonneg_right hCt1 hmL
      _ = Ct * min φ γ * L := by ring
  · push Not at hcase
    have hφγ : φ < γ := by nlinarith
    have hmin : min φ γ = φ := min_eq_left hφγ.le
    set lam : ℝ := C0 * φ / γ with hlam_def
    have hlam0 : 0 < lam := by positivity
    have hlam1 : lam ≤ 1 := by rw [hlam_def, div_le_one hγ]; exact hcase.le
    set Ω : Set ℝ := exceptional F lam with hΩ_def
    have hindm := h09_indC_measurable F hF.1
    have hΩm : MeasurableSet Ω := measurableSet_lt measurable_const (hMmeas (indC F) hindm)
    have hΩvol : volume Ω ≤ ENNReal.ofReal (Cw / lam * φ) := by
      have h := hweak (indC F) hindm lam hlam0
      rw [h09_lintegral_indC F hF.1, ← ENNReal.ofReal_toReal hF.2.2.ne,
        ← ENNReal.ofReal_mul (by positivity)] at h
      exact h
    have hCwe : Cw / lam * φ = Cw * γ / C0 := by
      rw [hlam_def]; field_simp
    have hΩhalf : Cw / lam * φ ≤ γ / 2 := by
      rw [hCwe, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hΩG : volume Ω ≤ volume G / 2 := by
      refine hΩvol.trans ((ENNReal.ofReal_le_ofReal hΩhalf).trans_eq ?_)
      rw [ENNReal.ofReal_div_of_pos (by norm_num), hγ_def, show volumeR G = (volume G).toReal from rfl, ENNReal.ofReal_toReal hG.2.2.ne,
        ENNReal.ofReal_ofNat]
    refine ⟨G \ Ω, hG.1.diff hΩm, sdiff_subset, ?_, fun Ps N g hN hg hgdom => ?_⟩
    · calc volume G / 2 = volume G - volume G / 2 := (ENNReal.sub_half hG.2.2.ne).symm
        _ ≤ volume G - volume Ω := tsub_le_tsub_left hΩG _
        _ ≤ volume (G \ Ω) := le_measure_sdiff
    have hgG : dominated g G := by
      intro x
      have h := hgdom x
      by_cases h1 : x ∈ G \ Ω
      · rw [ite_eq_left h1] at h; rw [ite_eq_left h1.1]; exact h
      · rw [ite_eq_right h1] at h; split_ifs <;> linarith
    have hsplit : modelForm Ps N f g =
        modelForm (Ps.filter (fun P ↦ P.I.set ⊆ Ω)) N f g +
          modelForm (Ps.filter (fun P ↦ ¬ P.I.set ⊆ Ω)) N f g := by
      unfold modelForm
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- the deep part
    have hlog1 : Real.log (1 / lam) ≤ |Real.log (φ / γ)| := by
      have h1 : 1 / lam ≤ γ / φ := by
        rw [hlam_def, one_div_div, div_le_div_iff₀ (by positivity) hφ]
        have := mul_pos hγ hφ
        nlinarith
      have h2 : Real.log (1 / lam) ≤ Real.log (γ / φ) := Real.log_le_log (by positivity) h1
      have h3 : Real.log (γ / φ) ≤ |Real.log (γ / φ)| := le_abs_self _
      rw [h09_log_swap φ γ hφ hγ] at h3
      linarith
    have hlog0 : 0 ≤ Real.log (1 / lam) :=
      Real.log_nonneg (by rw [le_div_iff₀ hlam0]; linarith)
    have hin : ‖modelForm (Ps.filter (fun P ↦ P.I.set ⊆ Ω)) N f g‖ ≤ C8 * Cw * φ * L := by
      have h8 := hH08 Ps N F G f g lam hlam0 hlam1 hN hF.1 hG.1 hf hdom hg hgdom
      have h9 := h8.trans (by gcongr : ENNReal.ofReal (C8 * lam * (1 + Real.log (1 / lam))) * volume Ω ≤
        ENNReal.ofReal (C8 * lam * (1 + Real.log (1 / lam))) * ENNReal.ofReal (Cw / lam * φ))
      rw [← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h9
      refine h9.trans ?_
      have e : C8 * lam * (1 + Real.log (1 / lam)) * (Cw / lam * φ) =
          C8 * Cw * φ * (1 + Real.log (1 / lam)) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    -- the outer part
    have hout : ‖modelForm (Ps.filter (fun P ↦ ¬ P.I.set ⊆ Ω)) N f g‖ ≤ Cc * s4 * C0 * φ * L := by
      have hen : energy f (Ps.filter (fun P ↦ ¬ P.I.set ⊆ Ω)) ≤ ENNReal.ofReal (s4 * lam) :=
        (hH04 _ F f lam hF.1 hf hdom hlam0.le fun P hP => (Finset.mem_filter.1 hP).2).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam0.le))
      have h1 := hcombo _ N F G f g (s4 * lam) hN hF hG hf hdom hg hgG (by positivity) hen
      have e : s4 * lam * γ = (s4 * C0) * φ := by rw [hlam_def]; field_simp
      rw [e, mul_comm φ γ] at h1
      have h2 := h09_log (s4 * C0) γ φ (by nlinarith) hγ hφ
      rw [h09_log_swap φ γ hφ hγ] at h2
      refine h1.trans ?_
      calc Cc * (s4 * C0 * φ) * (1 + max 0 (Real.log (Real.sqrt (γ * φ) / (s4 * C0 * φ))))
          ≤ Cc * (s4 * C0 * φ) * L :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Cc * s4 * C0 * φ * L := by ring
    rw [hsplit, hmin]
    calc ‖_ + _‖ ≤ ‖modelForm (Ps.filter (fun P ↦ P.I.set ⊆ Ω)) N f g‖ +
          ‖modelForm (Ps.filter (fun P ↦ ¬ P.I.set ⊆ Ω)) N f g‖ := norm_add_le _ _
      _ ≤ C8 * Cw * φ * L + Cc * s4 * C0 * φ * L := add_le_add hin hout
      _ = (C8 * Cw + Cc * s4 * C0) * (φ * L) := by ring
      _ ≤ Ct * (φ * L) := mul_le_mul_of_nonneg_right hCt2 (by positivity)
      _ = Ct * φ * L := by ring

lemma h10_scalar (q t : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    min t 1 * (1 + |Real.log t|) ≤ (1 + 1 / q + 1 / (1 - q)) * t ^ q := by
  have hq1' : 0 < 1 - q := by linarith
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have hid : (1 + 1 / q + 1 / (1 - q)) * t ^ q = t ^ q + t ^ q / q + t ^ q / (1 - q) := by
    field_simp
  rw [hid]
  have hA : 0 ≤ t ^ q / q := by positivity
  have hB : 0 ≤ t ^ q / (1 - q) := by positivity
  rcases le_total t 1 with h | h
  · rw [min_eq_left h, abs_of_nonpos (Real.log_nonpos ht.le h)]
    have h1 : Real.log t⁻¹ ≤ t⁻¹ ^ (1 - q) / (1 - q) :=
      Real.log_le_rpow_div (by positivity) hq1'
    rw [Real.log_inv] at h1
    have h2 : t * t⁻¹ ^ (1 - q) = t ^ q := by
      have e : t ^ q = t ^ ((1 : ℝ) - (1 - q)) := by ring_nf
      rw [e, Real.rpow_sub ht, Real.rpow_one, Real.inv_rpow ht.le, div_eq_mul_inv]
    have h3 : t ≤ t ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht h hq1.le
    have h4 : t * -Real.log t ≤ t ^ q / (1 - q) := by
      calc t * -Real.log t ≤ t * (t⁻¹ ^ (1 - q) / (1 - q)) := mul_le_mul_of_nonneg_left h1 ht.le
        _ = t ^ q / (1 - q) := by rw [mul_div_assoc', h2]
    nlinarith
  · rw [min_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
    have h1 : Real.log t ≤ t ^ q / q := Real.log_le_rpow_div ht.le hq0
    have h3 : 1 ≤ t ^ q := Real.one_le_rpow h hq0.le
    linarith

lemma h10_pow (p x y : ℝ) (hp : 1 < p) (hx : 0 < x) (hy : 0 < y) :
    min x y * (1 + |Real.log (x / y)|) ≤
      (1 + p + p / (p - 1)) * x ^ (1 / p) * y ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < 1 / p := by positivity
  have hq1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hmin : min x y = y * min (x / y) 1 := by
    rw [mul_min_of_nonneg _ _ hy.le, mul_one, mul_div_cancel₀ _ hy.ne']
  have hc : (1 + 1 / (1 / p) + 1 / (1 - 1 / p)) = 1 + p + p / (p - 1) := by
    field_simp
  calc min x y * (1 + |Real.log (x / y)|)
      = y * (min (x / y) 1 * (1 + |Real.log (x / y)|)) := by rw [hmin]; ring
    _ ≤ y * ((1 + 1 / (1 / p) + 1 / (1 - 1 / p)) * (x / y) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (h10_scalar _ _ hq0 hq1 (div_pos hx hy)) hy.le
    _ = _ := by
        rw [hc, Real.div_rpow hx.le hy.le, Real.rpow_sub hy, Real.rpow_one]
        have : 0 < y ^ (1 / p) := Real.rpow_pos_of_pos hy _
        field_simp

/-- Finitely many selector values represent every selector value. -/
lemma h10_rep (Ps : Finset Tile1) :
    ∃ D : Finset ℝ, ∀ N : ℝ, ∃ d ∈ D, ∀ P ∈ Ps, (N ∈ P.upper ↔ d ∈ P.upper) := by
  set lo : Tile1 → ℝ := fun P => (2 : ℝ) ^ (-P.k) * (P.u + 1 / 2) with hlo_def
  set hi : Tile1 → ℝ := fun P => (2 : ℝ) ^ (-P.k) * (P.u + 1) with hhi_def
  set Ends : Finset ℝ := Ps.image lo ∪ Ps.image hi with hEnds
  set m : ℝ := -(∑ e ∈ Ends, |e|) - 1 with hm_def
  have hm : ∀ e ∈ Ends, m < e := by
    intro e he
    have h1 : |e| ≤ ∑ e ∈ Ends, |e| :=
      Finset.single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he
    have h2 := neg_abs_le e
    linarith
  have hupper : ∀ (P : Tile1) (x : ℝ), x ∈ P.upper ↔ lo P ≤ x ∧ x < hi P := fun P x => Iff.rfl
  have hloE : ∀ P ∈ Ps, lo P ∈ Ends := fun P hP =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem lo hP)
  have hhiE : ∀ P ∈ Ps, hi P ∈ Ends := fun P hP =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem hi hP)
  refine ⟨insert m Ends, fun N => ?_⟩
  by_cases hS : (Ends.filter (· ≤ N)).Nonempty
  · have hdmem := Finset.max'_mem _ hS
    set d := (Ends.filter (· ≤ N)).max' hS
    rw [Finset.mem_filter] at hdmem
    have hdmax : ∀ e ∈ Ends, e ≤ N → e ≤ d := fun e he heN =>
      Finset.le_max' _ e (Finset.mem_filter.2 ⟨he, heN⟩)
    refine ⟨d, Finset.mem_insert_of_mem hdmem.1, fun P hP => ?_⟩
    rw [hupper, hupper]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hdmax _ (hloE P hP) h1, lt_of_le_of_lt hdmem.2 h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans hdmem.2, ?_⟩
      by_contra hc
      exact absurd (hdmax _ (hhiE P hP) (not_lt.1 hc)) (not_le.2 h2)
  · refine ⟨m, Finset.mem_insert_self _ _, fun P hP => ?_⟩
    rw [hupper, hupper]
    have h1 : N < lo P := by
      by_contra hc
      exact hS ⟨lo P, Finset.mem_filter.2 ⟨hloE P hP, not_lt.1 hc⟩⟩
    have h2 := hm _ (hloE P hP)
    constructor
    · rintro ⟨h, _⟩; linarith
    · rintro ⟨h, _⟩; linarith

/-- Restricted weak type `(p,p)` of the finite model maximal operator, `1 < p < ∞`,
    uniformly over the finite collection (the supremum over `N` covers every selector). -/
theorem carleson_model_all_restricted_exponents (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ (Ps : Finset Tile1) (F : Set ℝ) (f : ℝ → ℂ),
      MeasurableSet F → volume F < ∞ → Measurable f → dominated f F →
      ∀ a : ℝ, 0 < a →
        volume {x | ENNReal.ofReal a < modelMaximal Ps f x} ≤
          ENNReal.ofReal ((C / a) ^ p) * volume F := by
  obtain ⟨K, hK, hH09⟩ := carleson_major_subset_log_bound
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set Cp : ℝ := 1 + p + p / (p - 1) with hCp_def
  have hCp : 0 < Cp := by positivity
  refine ⟨2 * K * Cp, by positivity, ?_⟩
  intro Ps F f hFm hFfin hf hdom a ha
  set A : ℝ → ℝ → ℂ := fun N x => modelSum Ps N f x with hA
  obtain ⟨D, hD⟩ := h10_rep Ps
  have hAeq : ∀ N, ∃ d ∈ D, ∀ x, A N x = A d x := by
    intro N
    obtain ⟨d, hd, hdP⟩ := hD N
    refine ⟨d, hd, fun x => Finset.sum_congr rfl fun P hP => ?_⟩
    by_cases h : N ∈ P.upper
    · simp [h, (hdP P hP).1 h]
    · have h' : d ∉ P.upper := fun h'' => h ((hdP P hP).2 h'')
      simp [h, h']
  have hAc : ∀ N, Continuous (A N) := fun N =>
    continuous_finsetSum _ fun P _ =>
      (continuous_const.mul (h03_wavePhi_continuous P)).mul continuous_const
  set E : Set ℝ := {x | ENNReal.ofReal a < modelMaximal Ps f x} with hE_def
  have hE : ∀ x, x ∈ E ↔ ∃ d ∈ D, a < ‖A d x‖ := by
    intro x
    change ENNReal.ofReal a < ⨆ N : ℝ, ENNReal.ofReal ‖A N x‖ ↔ _
    constructor
    · intro h
      obtain ⟨N, hN⟩ := lt_iSup_iff.1 h
      obtain ⟨d, hd, hdx⟩ := hAeq N
      exact ⟨d, hd, by rw [← hdx x]; exact (ENNReal.ofReal_lt_ofReal_iff'.1 hN).1⟩
    · rintro ⟨d, _, h⟩
      exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨h, ha.trans h⟩)
        (le_iSup (fun N => ENNReal.ofReal ‖A N x‖) d)
  have hEm : MeasurableSet E := by
    have : E = ⋃ d ∈ D, {x | a < ‖A d x‖} := by
      ext x; rw [hE]; simp
    rw [this]
    exact Finset.measurableSet_biUnion D fun d _ =>
      measurableSet_lt measurable_const (hAc d).norm.measurable
  -- an integrable majorant
  set h : ℝ → ℝ := fun x => ∑ P ∈ Ps, ‖coeff f (wavePhi P)‖ * ‖wavePhi P x‖ with hh_def
  have hAle : ∀ N x, ‖A N x‖ ≤ h x := by
    intro N x
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
    rw [norm_mul, norm_mul]
    have : ‖(if N ∈ P.upper then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact mul_le_of_le_one_right (by positivity) this
  have hint : Integrable h :=
    integrable_finsetSum _ fun P _ => (h03_wavePhi_integrable P).norm.const_mul _
  have hEfin : volume E < ∞ := by
    have hsub : E ⊆ {x | ENNReal.ofReal a ≤ ENNReal.ofReal (h x)} := by
      intro x hx
      obtain ⟨d, _, h1⟩ := (hE x).1 hx
      exact ENNReal.ofReal_le_ofReal (h1.le.trans (hAle d x))
    calc volume E ≤ volume {x | ENNReal.ofReal a ≤ ENNReal.ofReal (h x)} := measure_mono hsub
      _ ≤ (∫⁻ x, ENNReal.ofReal (h x)) / ENNReal.ofReal a :=
          meas_ge_le_lintegral_div hint.1.aemeasurable.ennreal_ofReal
            (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.div_lt_top hint.lintegral_lt_top.ne (ENNReal.ofReal_pos.2 ha).ne'
  -- the null case
  rcases eq_or_ne (volume F) 0 with h0 | h0
  · have hc0 : ∀ P, coeff f (wavePhi P) = 0 := by
      intro P
      unfold coeff
      apply integral_eq_zero_of_ae
      have hae : ∀ᵐ x ∂volume, x ∉ F := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hae] with x hx
      have h1 := hdom x
      rw [ite_eq_right hx] at h1
      have h2 : f x = 0 := norm_le_zero_iff.1 h1
      simp [h2]
    have hE0 : E = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨d, _, h1⟩ := (hE x).1 hx
      have : A d x = 0 := by simp [hA, modelSum, hc0]
      rw [this, norm_zero] at h1
      exact absurd h1 (not_lt.2 ha.le)
    rw [hE0, measure_empty]; exact bot_le
  rcases eq_or_ne (volume E) 0 with hE0 | hE0
  · rw [hE0]; exact bot_le
  have hF : finitePositive F := ⟨hFm, pos_iff_ne_zero.2 h0, hFfin⟩
  have hEp : finitePositive E := ⟨hEm, pos_iff_ne_zero.2 hE0, hEfin⟩
  obtain ⟨G', hG'm, hG'sub, hG'vol, hG'⟩ := hH09 F E f hF hEp hf hdom
  -- the selector
  set S : ℝ → Set ℝ := fun d => {x | a < ‖A d x‖} ∩ ⋂ d' ∈ D.filter (· < d), {x | ‖A d' x‖ ≤ a}
    with hS_def
  have hSm : ∀ d, MeasurableSet (S d) := fun d =>
    (measurableSet_lt measurable_const (hAc d).norm.measurable).inter
      (Finset.measurableSet_biInter _ fun d' _ =>
        measurableSet_le (hAc d').norm.measurable measurable_const)
  have hSdisj : ∀ d1 d2 x, x ∈ S d1 → x ∈ S d2 → d1 ∈ D → d2 ∈ D → d1 = d2 := by
    intro d1 d2 x h1 h2 hd1 hd2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (mem_iInter₂.1 h2.2) d1 (Finset.mem_filter.2 ⟨hd1, hlt⟩)
      exact absurd (show a < ‖A d1 x‖ from h1.1) (not_lt.2 (show ‖A d1 x‖ ≤ a from this))
    · have := (mem_iInter₂.1 h1.2) d2 (Finset.mem_filter.2 ⟨hd2, hlt⟩)
      exact absurd (show a < ‖A d2 x‖ from h2.1) (not_lt.2 (show ‖A d2 x‖ ≤ a from this))
  have hScov : ∀ x ∈ E, ∃ d ∈ D, x ∈ S d := by
    intro x hx
    obtain ⟨d0, hd0, h0'⟩ := (hE x).1 hx
    have hT : (D.filter (fun d => a < ‖A d x‖)).Nonempty := ⟨d0, Finset.mem_filter.2 ⟨hd0, h0'⟩⟩
    have hmem := Finset.min'_mem _ hT
    rw [Finset.mem_filter] at hmem
    refine ⟨_, hmem.1, hmem.2, mem_iInter₂.2 fun d' hd' => ?_⟩
    rw [Finset.mem_filter] at hd'
    by_contra hc
    have := Finset.min'_le (D.filter (fun d => a < ‖A d x‖)) d' (Finset.mem_filter.2 ⟨hd'.1, not_le.1 (show ¬ ‖A d' x‖ ≤ a from hc)⟩)
    exact absurd hd'.2 (not_lt.2 this)
  set Nsel : ℝ → ℝ := fun x => ∑ d ∈ D, (S d).indicator (fun _ => d) x with hNsel_def
  have hNsel : ∀ d ∈ D, ∀ x ∈ S d, Nsel x = d := by
    intro d hd x hx
    rw [hNsel_def]
    dsimp only
    rw [Finset.sum_eq_single d (fun d' hd' hne => Set.indicator_of_notMem
      (fun hx' => hne (hSdisj d' d x hx' hx hd' hd)) _) (fun h => absurd hd h)]
    exact Set.indicator_of_mem hx _
  have hNm : Measurable Nsel :=
    Finset.measurable_sum D fun d _ => measurable_const.indicator (hSm d)
  set B : ℝ → ℂ := fun x => A (Nsel x) x with hB_def
  have hBig : ∀ x ∈ E, a < ‖B x‖ := by
    intro x hx
    obtain ⟨d, hd, hxS⟩ := hScov x hx
    simp only [hB_def, hNsel d hd x hxS]
    exact hxS.1
  have hite : ∀ P : Tile1, Measurable (fun x => if Nsel x ∈ P.upper then (1 : ℂ) else 0) :=
    fun P => Measurable.ite (hNm measurableSet_Ico) measurable_const measurable_const
  have hBm : Measurable B :=
    Finset.measurable_sum _ fun P _ =>
      (measurable_const.mul (h03_wavePhi_continuous P).measurable).mul (hite P)
  set g : ℝ → ℂ := fun x => if x ∈ G' then B x / (‖B x‖ : ℂ) else 0 with hg_def
  have hgm : Measurable g :=
    Measurable.ite hG'm (hBm.div (Complex.measurable_ofReal.comp hBm.norm)) measurable_const
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ G'
    · simp only [hg_def, ite_eq_left hx, norm_div, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    · simp [hg_def, hx]
  have hgdom : dominated g G' := by
    intro x
    by_cases hx : x ∈ G'
    · rw [ite_eq_left hx]; exact hgb x
    · simp [hg_def, hx]
  have hform := hG' Ps Nsel g hNm hgm hgdom
  -- compute the form
  have hterm : ∀ P ∈ Ps, Integrable (fun x => coeff f (wavePhi P) *
      (wavePhi P x * (if Nsel x ∈ P.upper then 1 else 0) * conj (g x))) := by
    intro P _
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (h03_wavePhi_integrable P).norm
      (((h03_wavePhi_continuous P).measurable.mul (hite P)).mul
        (Complex.continuous_conj.measurable.comp hgm)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h1 : ‖(if Nsel x ∈ P.upper then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    calc ‖wavePhi P x‖ * ‖(if Nsel x ∈ P.upper then (1 : ℂ) else 0)‖ * ‖g x‖
        ≤ ‖wavePhi P x‖ * 1 * 1 := by gcongr; exact hgb x
      _ = ‖wavePhi P x‖ := by ring
  have hpt : ∀ x, B x * conj (g x) = ((G'.indicator (fun x => ‖B x‖) x : ℝ) : ℂ) := by
    intro x
    by_cases hx : x ∈ G'
    · rw [Set.indicator_of_mem hx]
      simp only [hg_def, ite_eq_left hx]
      rcases eq_or_ne (B x) 0 with hb | hb
      · simp [hb]
      · have hn : (‖B x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
        rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
          Complex.normSq_eq_norm_sq, div_eq_iff hn]
        push_cast; ring
    · rw [Set.indicator_of_notMem hx]
      simp [hg_def, hx]
  have hBint : Integrable (fun x => ‖B x‖) :=
    Integrable.mono' hint hBm.norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hAle _ x)
  have hmf : modelForm Ps Nsel f g = ((∫ x in G', ‖B x‖ : ℝ) : ℂ) := by
    unfold modelForm
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hterm, ← integral_indicator hG'm, ← integral_complex_ofReal]
    congr 1
    funext x
    rw [← hpt x, hB_def]
    simp only [hA, modelSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have hG'fin : volume G' < ∞ := (measure_mono hG'sub).trans_lt hEfin
  have hnorm : ‖modelForm Ps Nsel f g‖ = ∫ x in G', ‖B x‖ := by
    rw [hmf, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg hG'm fun _ _ => norm_nonneg _)]
  have hlow : a * volumeR G' ≤ ∫ x in G', ‖B x‖ :=
    setIntegral_ge_of_const_le_real hG'm hG'fin.ne (fun x hx => (hBig x (hG'sub hx)).le)
      hBint.integrableOn
  -- real arithmetic
  set e : ℝ := volumeR E with he_def
  set φ : ℝ := volumeR F with hφ_def
  have he : 0 < e := ENNReal.toReal_pos hE0 hEfin.ne
  have hφ : 0 < φ := ENNReal.toReal_pos h0 hFfin.ne
  have hG'e : e ≤ 2 * volumeR G' := by
    have h1 := ENNReal.toReal_mono hG'fin.ne hG'vol
    rw [ENNReal.toReal_div] at h1
    simp only [ENNReal.toReal_ofNat] at h1
    change e / 2 ≤ volumeR G' at h1
    linarith
  have hpow := h10_pow p φ e hp hφ he
  have hmain : a * e ≤ 2 * K * Cp * φ ^ (1 / p) * e ^ (1 - 1 / p) := by
    have h1 : a * e ≤ 2 * ‖modelForm Ps Nsel f g‖ := by
      rw [hnorm]; nlinarith
    have h2 : ‖modelForm Ps Nsel f g‖ ≤ K * (Cp * φ ^ (1 / p) * e ^ (1 - 1 / p)) := by
      refine hform.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow hK.le
    nlinarith
  set q : ℝ := 1 / p with hq_def
  have hsplit : e = e ^ q * e ^ (1 - q) := by
    rw [← Real.rpow_add he]; simp
  have hpos : 0 < e ^ (1 - q) := Real.rpow_pos_of_pos he _
  have key : a * e ^ q ≤ 2 * K * Cp * φ ^ q := by
    have : a * e ^ q * e ^ (1 - q) ≤ 2 * K * Cp * φ ^ q * e ^ (1 - q) := by
      rw [mul_assoc, ← hsplit]; exact hmain
    exact le_of_mul_le_mul_right this hpos
  have key2 : e ^ q ≤ (2 * K * Cp / a) * φ ^ q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  have key3 : (e ^ q) ^ p ≤ ((2 * K * Cp / a) * φ ^ q) ^ p :=
    Real.rpow_le_rpow (by positivity) key2 hp0.le
  have hqp : q * p = 1 := by rw [hq_def]; field_simp
  rw [← Real.rpow_mul he.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hφ.le, hqp, Real.rpow_one, Real.rpow_one] at key3
  rw [← ENNReal.ofReal_toReal hEfin.ne, ← ENNReal.ofReal_toReal hFfin.ne,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key3

/-- Raising an `L^p` bound written with `1/p` powers to the `p`-th power. -/
lemma h11_pow_of_le {A B : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (h : A ^ (1 / p) ≤ B) : A ≤ B ^ p := by
  have h2 := ENNReal.rpow_le_rpow h hp.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2

/-- Jensen/Hölder: `(∫ f)^p ≤ μ(univ)^(p-1) ∫ f^p`. -/
lemma h11_jensen {X : Type*} [MeasurableSpace X] (μ : Measure X) {p : ℝ} (hp : 1 < p)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ p ≤ μ univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂μ := by
  have hpq : p.HolderConjugate (p.conjExponent) := Real.HolderConjugate.conjExponent hp
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hH
  have hp0 : 0 < p := by linarith
  have h2 := ENNReal.rpow_le_rpow hH hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h2
  have hq : 1 / p.conjExponent * p = p - 1 := by
    rw [Real.conjExponent]; field_simp
  rw [hq, mul_comm] at h2
  exact h2

/-! ### The angular factor in dimension one -/

lemma h11_theta_pos_eq_zero (ζ : Auto.Rn 1) (h : 0 < ζ 0) :
    Auto.thetaR h06α h06r ζ = 0 := by
  rw [Auto.thetaR_eq_integral]
  have : ∀ v : ℝ, Auto.gQ h06r (Auto.dil h06α ((2 : ℝ) ^ v) ζ) = 0 := by
    intro v
    by_contra hne
    have h1 := (Auto.gQ_support h06r hne).2 0 rfl
    rw [Auto.dil_apply] at h1
    have h2 : 0 < ((2 : ℝ) ^ v) ^ h06α 0 * ζ 0 := mul_pos (by positivity) h
    exact absurd (lt_of_lt_of_le h2 h1) (by norm_num)
  simp [this]

/-- The reference point `-1/2`. -/
def h11ξ0 : Auto.Rn 1 := h06ι (-1 / 2)

/-- The constant value of the angular factor on the negative half-line. -/
def h11θ0 : ℝ := Auto.thetaR h06α h06r h11ξ0

lemma h11_θ0_pos : 0 < h11θ0 := by
  refine Auto.thetaR_pos_of_mem_coneCube h06α (fun _ => le_rfl) h06_hr ?_
  rw [Auto.mem_coneCube_iff]
  intro i
  refine ⟨fun _ => ?_, fun h => by simp [h06r] at h⟩
  simp only [h11ξ0, h06ι_apply]
  norm_num

lemma h11_theta_neg_eq (ζ : Auto.Rn 1) (h : ζ 0 < 0) :
    Auto.thetaR h06α h06r ζ = h11θ0 := by
  have ht : 0 < -2 * ζ 0 := by linarith
  have hζ : ζ = Auto.dil h06α (-2 * ζ 0) h11ξ0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Auto.dil_apply, h11ξ0, h06ι_apply, pow_one]
    ring
  rw [hζ, Auto.thetaR_dil h06α h06r _ ht]
  rfl

/-! ### Schwartz functions on `ℝ` and on `ℝ¹` -/

/-- `h06ι` as a continuous linear equivalence. -/
def h11E : ℝ ≃L[ℝ] Auto.Rn 1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm

lemma h11E_apply (x : ℝ) : h11E x = h06ι x := rfl

/-- `g ∘ ι`. -/
def h11toR (g : SchwartzMap (Auto.Rn 1) ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ h11E g

lemma h11toR_apply (g : SchwartzMap (Auto.Rn 1) ℂ) (x : ℝ) : h11toR g x = g (h06ι x) := rfl

/-- `f ∘ ι⁻¹`. -/
def h11toRn (f : SchwartzMap ℝ ℂ) : SchwartzMap (Auto.Rn 1) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ h11E.symm f

lemma h11toRn_apply (f : SchwartzMap ℝ ℂ) (y : Auto.Rn 1) : h11toRn f y = f (h06ι.symm y) := rfl

lemma h11_lintegral_transfer (G : Auto.Rn 1 → ℝ≥0∞) :
    ∫⁻ x : ℝ, G (h06ι x) = ∫⁻ y, G y :=
  h06ι_mp.lintegral_comp_emb h06ι.measurableEmbedding G

/-! ### The finite model hypothesis controls the upstream model operator -/

instance h11_tile1Countable : Countable Tile1 := by
  have : Function.Injective (fun P : Tile1 => (P.k, P.ℓ, P.u)) := by
    intro P Q h
    cases P; cases Q
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1; subst h2; subst h3; rfl
  exact this.countable

/-- The tile map as an equivalence. -/
def h11τe : Tile1 ≃ Auto.Tile 1 where
  toFun := h06τ
  invFun := h06τinv
  left_inv P := by cases P; rfl
  right_inv := h06τ_inv

lemma h11_wavePhi_continuous (P : Tile1) : Continuous (wavePhi P) := by
  have : wavePhi P = fun x => Auto.wavePhi h06α (h06τ P) (h11E x) := by
    funext x; rw [h11E_apply, h06_wavePhi]
  rw [this]
  exact (Auto.continuous_wavePhi h06α _).comp h11E.continuous

lemma h11_modelSum_continuous (s : Finset Tile1) (c : ℝ) (f : ℝ → ℂ) :
    Continuous (fun x => modelSum s c f x) := by
  unfold modelSum
  exact continuous_finsetSum _ fun P _ =>
    (continuous_const.mul (h11_wavePhi_continuous P)).mul continuous_const

lemma h11_term (g : SchwartzMap (Auto.Rn 1) ℂ) (N : Auto.Rn 1) (x : ℝ) (P : Tile1) :
    Auto.pairing g (Auto.wavePhi h06α (h06τ P)) *
        Auto.wavePsi h06α (fun _ => (1 : ℂ)) N (h06τ P) (h06ι x) *
      ((h06τ P).semiHO h06α h06r).indicator (fun _ => (1 : ℂ)) N =
    coeff (h11toR g) (wavePhi P) * wavePhi P x * (if N 0 ∈ P.upper then 1 else 0) := by
  have hg : (fun y => h11toR g (h06ι.symm y)) = (g : Auto.Rn 1 → ℂ) := by
    funext y; simp [h11toR_apply]
  rw [← h06_coeff, hg, h06_wavePsi, h06_wavePhi]
  by_cases h : N 0 ∈ P.upper
  · rw [indicator_of_mem ((h06_mem_semiHO P N).2 h), ite_eq_left h]
  · rw [indicator_of_notMem (fun h' => h ((h06_mem_semiHO P N).1 h')), ite_eq_right h]

lemma h11_classM : Auto.ClassM h06α (Auto.absA h06α + 1) (fun _ => (1 : ℂ)) :=
  h06_classM.mono (by rw [h06_absA]; norm_num)

lemma h11_hasSum (g : SchwartzMap (Auto.Rn 1) ℂ) (N : Auto.Rn 1) (x : ℝ) :
    Tendsto (fun s : Finset Tile1 => modelSum s (N 0) (h11toR g) x) atTop
      (𝓝 (Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g (h06ι x))) := by
  obtain ⟨C0, -, hb⟩ := Auto.modelOpHO_summable_bound h06α (fun _ => le_rfl) h06_hr
  have hs := (hb _ h11_classM g g.integrable (Auto.integrable_fhat_schwartz g) N (h06ι x)).1
  have h2 := (h11τe.hasSum_iff).2 hs.hasSum
  have h3 : HasSum (fun P : Tile1 =>
      coeff (h11toR g) (wavePhi P) * wavePhi P x * (if N 0 ∈ P.upper then 1 else 0))
      (Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g (h06ι x)) := by
    have e1 : Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g (h06ι x) =
        ∑' Q : Auto.Tile 1, Auto.pairing g (Auto.wavePhi h06α Q) *
          Auto.wavePsi h06α (fun _ => (1 : ℂ)) N Q (h06ι x) *
          (Q.semiHO h06α h06r).indicator (fun _ => (1 : ℂ)) N := rfl
    rw [e1]
    convert h2 using 1
    funext P
    exact (h11_term g N x P).symm
  exact h3

lemma h11_eLpNorm_eq (f : ℝ → ℂ) (hf : Continuous f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]

lemma h11_model_Rn {p C : ℝ} (hp : 1 < p)
    (hyp : ∀ (Ps : Finset Tile1) (f : SchwartzMap ℝ ℂ),
        nonnegativeLpNorm volume p (modelMaximal Ps f) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (g : SchwartzMap (Auto.Rn 1) ℂ) (F : Finset (Auto.Rn 1)) :
    ∫⁻ z, (F.sup fun N => ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g z‖ₑ) ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ z, ‖g z‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  rcases F.eq_empty_or_nonempty with hF | hF
  · subst hF
    simp [ENNReal.zero_rpow_of_pos hp0]
  set g' := h11toR g
  have hgg : ∫⁻ x, ‖g' x‖ₑ ^ p = ∫⁻ z, ‖g z‖ₑ ^ p :=
    h11_lintegral_transfer (fun z => ‖g z‖ₑ ^ p)
  set S : Finset Tile1 → ℝ → ℝ≥0∞ := fun s x =>
    (F.sup fun N => ‖modelSum s (N 0) g' x‖ₑ) ^ p
  have hfin : ∀ s : Finset Tile1, ∫⁻ x, S s x ≤ ENNReal.ofReal C ^ p * ∫⁻ z, ‖g z‖ₑ ^ p := by
    intro s
    have h1 := h11_pow_of_le hp0 (hyp s g')
    rw [h11_eLpNorm_eq _ g'.continuous hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hgg] at h1
    refine le_trans (lintegral_mono fun x => ?_) h1
    refine ENNReal.rpow_le_rpow (Finset.sup_le fun N _ => ?_) hp0.le
    exact le_iSup_of_le (N 0) (by rw [ofReal_norm])
  have hSm : ∀ s, AEMeasurable (S s) := by
    intro s
    have hN : ∀ N ∈ F, Measurable fun x => ‖modelSum s (N 0) g' x‖ₑ := fun N _ =>
      (h11_modelSum_continuous s (N 0) g').measurable.enorm
    have e : (fun x => F.sup fun N => ‖modelSum s (N 0) g' x‖ₑ) =
        F.sup' hF (fun N x => ‖modelSum s (N 0) g' x‖ₑ) := by
      funext x; rw [Finset.sup'_apply, Finset.sup'_eq_sup]
    have hm : Measurable fun x => F.sup fun N => ‖modelSum s (N 0) g' x‖ₑ := by
      rw [e]; exact Finset.measurable_sup' hF hN
    exact (hm.pow_const p).aemeasurable
  have hpt : ∀ x, (F.sup fun N =>
      ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g (h06ι x)‖ₑ) ^ p ≤
      liminf (fun s => S s x) atTop := by
    intro x
    obtain ⟨N, hN, hmax⟩ := Finset.exists_mem_eq_sup F hF
      (fun N => ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g (h06ι x)‖ₑ)
    rw [hmax]
    have ht : Tendsto (fun s => ‖modelSum s (N 0) g' x‖ₑ ^ p) atTop
        (𝓝 (‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g (h06ι x)‖ₑ ^ p)) :=
      ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp (h11_hasSum g N x))
    rw [← ht.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun s => ?_)
    show ‖modelSum s (N 0) g' x‖ₑ ^ p ≤ (F.sup fun N => ‖modelSum s (N 0) g' x‖ₑ) ^ p
    exact ENNReal.rpow_le_rpow
      (Finset.le_sup (f := fun N : Auto.Rn 1 => ‖modelSum s (N 0) g' x‖ₑ) hN) hp0.le
  rw [← h11_lintegral_transfer]
  calc ∫⁻ x, (F.sup fun N =>
        ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g (h06ι x)‖ₑ) ^ p
      ≤ ∫⁻ x, liminf (fun s => S s x) atTop := lintegral_mono hpt
    _ ≤ liminf (fun s => ∫⁻ x, S s x) atTop := lintegral_liminf_le' hSm
    _ ≤ liminf (fun _ : Finset Tile1 => ENNReal.ofReal C ^ p * ∫⁻ z, ‖g z‖ₑ ^ p) atTop :=
        liminf_le_liminf (Eventually.of_forall hfin)
    _ = _ := liminf_const _

/-! ### The conjugated model operators on `L^p` -/

lemma h11_lintegral_dilOp (f : Auto.Rn 1 → ℂ) {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 < p) :
    ∫⁻ z, ‖Auto.dilOp h06α 2 t f z‖ₑ ^ p =
      ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) ^ p * (ENNReal.ofReal t * ∫⁻ z, ‖f z‖ₑ ^ p) := by
  have e : ∀ z, ‖Auto.dilOp h06α 2 t f z‖ₑ ^ p =
      ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) ^ p * ‖f (Auto.dil h06α t⁻¹ z)‖ₑ ^ p := by
    intro z
    simp only [Auto.dilOp, h06_absA, Nat.cast_one]
    rw [enorm_mul, ← ofReal_norm (((t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
  congr 1
  rw [Auto.lintegral_comp_dil h06α (inv_pos.mpr ht) (fun w => ‖f w‖ₑ ^ p), h06_absA, pow_one,
    inv_inv]

lemma h11_lintegral_transl_modul (f : Auto.Rn 1 → ℂ) (y η : Auto.Rn 1) (p : ℝ) :
    ∫⁻ z, ‖Auto.transl y (Auto.modul η f) z‖ₑ ^ p = ∫⁻ z, ‖f z‖ₑ ^ p := by
  have e : ∀ z, ‖Auto.transl y (Auto.modul η f) z‖ₑ ^ p = ‖f (z - y)‖ₑ ^ p := by
    intro z
    simp only [Auto.transl]
    rw [← ofReal_norm, Auto.norm_modul, ofReal_norm]
  simp_rw [e]
  exact lintegral_sub_right_eq_self (fun z => ‖f z‖ₑ ^ p) y

lemma h11_conj {p C : ℝ} (hp : 1 < p)
    (hyp : ∀ (Ps : Finset Tile1) (f : SchwartzMap ℝ ℂ),
        nonnegativeLpNorm volume p (modelMaximal Ps f) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (f : SchwartzMap (Auto.Rn 1) ℂ) (F : Finset (Auto.Rn 1)) (η y : Auto.Rn 1) (s : ℝ)
    (hgood : ∀ N ∈ F, Auto.dil h06α ((2 : ℝ) ^ (-s)) (η + N) ∉ Auto.gridBd h06α) :
    ∫⁻ x, (F.sup fun N => ‖Auto.transl (-y) (Auto.dilOp h06α 2 ((2 : ℝ) ^ (-s))
        (Auto.modelOp h06α h06r (fun _ => (1 : ℂ)) (Auto.dil h06α ((2 : ℝ) ^ (-s)) (η + N))
          (Auto.dilOp h06α 2 ((2 : ℝ) ^ s) (Auto.transl y (Auto.modul η f))))) x‖ₑ) ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hts : (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ := Real.rpow_neg (by norm_num) s
  have ht : 0 < (2 : ℝ) ^ s := by positivity
  rw [hts]
  simp only [hts] at hgood
  generalize (2 : ℝ) ^ s = t at ht hgood ⊢
  set g := Auto.schwartzDTM h06α ht y η f
  have hg : (g : Auto.Rn 1 → ℂ) = Auto.dilOp h06α 2 t (Auto.transl y (Auto.modul η f)) :=
    Auto.coe_schwartzDTM h06α ht y η f
  set a : Auto.Rn 1 → Auto.Rn 1 := fun N => Auto.dil h06α t⁻¹ (η + N)
  set u : ℝ := t⁻¹ ^ (-(1 : ℝ) / 2)
  have hu : 0 < u := by positivity
  set H : Auto.Rn 1 → ℝ≥0∞ := fun z =>
    (F.image a).sup fun N => ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) N g z‖ₑ
  have hpt : ∀ x, (F.sup fun N => ‖Auto.transl (-y) (Auto.dilOp h06α 2 t⁻¹
      (Auto.modelOp h06α h06r (fun _ => (1 : ℂ)) (Auto.dil h06α t⁻¹ (η + N))
        (Auto.dilOp h06α 2 t (Auto.transl y (Auto.modul η f))))) x‖ₑ) ^ p =
      ENNReal.ofReal u ^ p * H (Auto.dil h06α t (x + y)) ^ p := by
    intro x
    have hterm : ∀ N ∈ F, ‖Auto.transl (-y) (Auto.dilOp h06α 2 t⁻¹
        (Auto.modelOp h06α h06r (fun _ => (1 : ℂ)) (Auto.dil h06α t⁻¹ (η + N))
          (Auto.dilOp h06α 2 t (Auto.transl y (Auto.modul η f))))) x‖ₑ =
        ENNReal.ofReal u *
          ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) (a N) g (Auto.dil h06α t (x + y))‖ₑ := by
      intro N hN
      rw [← hg, Auto.modelOp_eq_modelOpHO h06α h06r _ (hgood N hN)]
      simp only [Auto.transl, Auto.dilOp, sub_neg_eq_add, inv_inv, h06_absA, Nat.cast_one]
      rw [enorm_mul, ← ofReal_norm ((u : ℝ) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg hu.le]
    rw [Finset.sup_congr rfl hterm]
    have hmono : Monotone (fun b : ℝ≥0∞ => ENNReal.ofReal u * b) := fun _ _ h => mul_le_mul_right h _
    have hsup : (F.sup fun N => ENNReal.ofReal u *
        ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) (a N) g (Auto.dil h06α t (x + y))‖ₑ) =
        ENNReal.ofReal u * F.sup fun N =>
          ‖Auto.modelOpHO h06α h06r (fun _ => (1 : ℂ)) (a N) g (Auto.dil h06α t (x + y))‖ₑ :=
      (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun b : ℝ≥0∞ => ENNReal.ofReal u * b)
        hmono (by simp)).symm
    rw [hsup, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    congr 2
    simp only [H, Finset.sup_image]
    rfl
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
    lintegral_add_right_eq_self (fun w => H (Auto.dil h06α t w) ^ p) y,
    Auto.lintegral_comp_dil h06α ht (fun w => H w ^ p), h06_absA, pow_one]
  have hmodel := h11_model_Rn hp hyp g (F.image a)
  have hgnorm : ∫⁻ z, ‖g z‖ₑ ^ p =
      ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) ^ p * (ENNReal.ofReal t * ∫⁻ z, ‖f z‖ₑ ^ p) := by
    rw [hg, h11_lintegral_dilOp _ ht hp0, h11_lintegral_transl_modul]
  rw [hgnorm] at hmodel
  have huc : ENNReal.ofReal u ^ p * ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) ^ p = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul hu.le]
    have : u * t ^ (-(1 : ℝ) / 2) = 1 := by
      simp only [u]
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
      norm_num
    rw [this, ENNReal.ofReal_one, ENNReal.one_rpow]
  have htt : ENNReal.ofReal (t⁻¹) * ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal u ^ p * (ENNReal.ofReal t⁻¹ * ∫⁻ w, H w ^ p)
      ≤ ENNReal.ofReal u ^ p * (ENNReal.ofReal t⁻¹ * (ENNReal.ofReal C ^ p *
          (ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) ^ p *
            (ENNReal.ofReal t * ∫⁻ z, ‖f z‖ₑ ^ p)))) := by
        gcongr
    _ = (ENNReal.ofReal u ^ p * ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) ^ p) *
          (ENNReal.ofReal t⁻¹ * ENNReal.ofReal t) * (ENNReal.ofReal C ^ p *
            ∫⁻ z, ‖f z‖ₑ ^ p) := by ring
    _ = _ := by rw [huc, htt, one_mul, one_mul]

/-! ### The averages on `L^p` -/

lemma h11_prod3 {μ1 μ2 : Measure (Auto.Rn 1)} {μ3 : Measure ℝ} [SFinite μ1] [SFinite μ2]
    [SFinite μ3] (Φ : Auto.Rn 1 × Auto.Rn 1 × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂(μ1.prod (μ2.prod μ3)) = ∫⁻ η, ∫⁻ y, ∫⁻ s, Φ (η, y, s) ∂μ3 ∂μ2 ∂μ1 := by
  rw [lintegral_prod _ hΦ.aemeasurable]
  refine lintegral_congr fun η => ?_
  exact lintegral_prod (fun y => Φ (η, y)) (hΦ.comp measurable_prodMk_left).aemeasurable

lemma h11_avg {p C : ℝ} (hp : 1 < p)
    (hyp : ∀ (Ps : Finset Tile1) (f : SchwartzMap ℝ ℂ),
        nonnegativeLpNorm volume p (modelMaximal Ps f) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (f : SchwartzMap (Auto.Rn 1) ℂ) (F : Finset (Auto.Rn 1)) (hF : F.Nonempty)
    (R : ℝ) (hR : 0 < R) (c : ℝ) (hc : ∀ N ∈ F, Auto.rho h06α N ≤ c) :
    ∫⁻ x, (F.sup fun N =>
        ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x R‖ₑ) ^ p ≤
      (ENNReal.ofReal (R ^ (-(2 * Auto.absA h06α : ℝ))) * volume (Auto.ballA h06α (R + c)) *
          volume (Auto.ballA h06α R)) ^ p *
        (ENNReal.ofReal C ^ p * ∫⁻ z, ‖f z‖ₑ ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hα : ∀ i, 1 ≤ h06α i := fun _ => le_rfl
  have hm' := h11_classM
  set K := ENNReal.ofReal C ^ p * ∫⁻ z, ‖f z‖ₑ ^ p
  set G : Auto.Rn 1 → Auto.Rn 1 → Auto.Rn 1 → ℝ → ℝ≥0∞ := fun x η y s =>
    F.sup fun N => ‖Auto.avgIntegrand h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x
      (η + N) y s‖ₑ
  have hGm : Measurable fun q : Auto.Rn 1 × Auto.Rn 1 × Auto.Rn 1 × ℝ =>
      G q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    have hN : ∀ N ∈ F, Measurable fun q : Auto.Rn 1 × Auto.Rn 1 × Auto.Rn 1 × ℝ =>
        ‖Auto.avgIntegrand h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) q.1 (q.2.1 + N)
          q.2.2.1 q.2.2.2‖ₑ := by
      intro N _
      have h := Auto.measurable_avgIntegrand h06α hα h06_hr hm' (Auto.schwartzModul (-N) f)
      rw [Auto.coe_schwartzModul] at h
      exact (h.comp (measurable_fst.prodMk ((measurable_snd.fst.add_const N).prodMk
        measurable_snd.snd))).enorm
    have e : (fun q : Auto.Rn 1 × Auto.Rn 1 × Auto.Rn 1 × ℝ => G q.1 q.2.1 q.2.2.1 q.2.2.2) =
        F.sup' hF (fun N q => ‖Auto.avgIntegrand h06α h06r (fun _ => (1 : ℂ))
          (Auto.modul (-N) f) q.1 (q.2.1 + N) q.2.2.1 q.2.2.2‖ₑ) := by
      funext q
      simp only [G]
      rw [Finset.sup'_apply, Finset.sup'_eq_sup]
    rw [e]
    exact Finset.measurable_sup' hF hN
  have hGx : ∀ x, Measurable fun q : Auto.Rn 1 × Auto.Rn 1 × ℝ => G x q.1 q.2.1 q.2.2 :=
    fun x => hGm.comp (f := fun q : Auto.Rn 1 × Auto.Rn 1 × ℝ => (x, q))
      (measurable_const.prodMk measurable_id)
  set c0 := ENNReal.ofReal (R ^ (-(2 * Auto.absA h06α : ℝ)))
  set B' := Auto.ballA h06α (R + c)
  set B := Auto.ballA h06α R
  set I := Set.Ioc (0 : ℝ) 1
  set ν : Measure (Auto.Rn 1 × Auto.Rn 1 × ℝ) :=
    (volume.restrict B').prod ((volume.restrict B).prod (volume.restrict I))
  have hc0 : 0 ≤ c := by
    obtain ⟨N, hN⟩ := hF
    exact (Auto.rho_nonneg h06α N).trans (hc N hN)
  have hνuniv : ν univ = volume B' * volume B := by
    simp only [ν]
    rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod]
    simp [I]
  have hB'v : volume B' = ENNReal.ofReal (2 ^ 1 * (R + c) ^ Auto.absA h06α) :=
    Auto.volume_ballA h06α hα (by linarith)
  have hBv : volume B = ENNReal.ofReal (2 ^ 1 * R ^ Auto.absA h06α) :=
    Auto.volume_ballA h06α hα hR.le
  have hν0 : ν univ ≠ 0 := by
    rw [hνuniv, hB'v, hBv, h06_absA]
    refine mul_ne_zero ?_ ?_ <;> simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le] <;>
      nlinarith
  have hνtop : ν univ ≠ ⊤ := by
    rw [hνuniv, hB'v, hBv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- pointwise bound by the average of `G`
  have hx : ∀ x, (F.sup fun N =>
      ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x R‖ₑ) ≤
      c0 * ∫⁻ q, G x q.1 q.2.1 q.2.2 ∂ν := by
    intro x
    rw [h11_prod3 (fun q => G x q.1 q.2.1 q.2.2)
      (hGx x)]
    refine Finset.sup_le fun N hN => (Auto.enorm_avgR_le h06α h06r _ _ x hR).trans ?_
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_indicator (Auto.measurableSet_ballA h06α R),
      ← lintegral_indicator (Auto.measurableSet_ballA h06α (R + c)),
      ← lintegral_add_right_eq_self _ N]
    refine lintegral_mono fun η => ?_
    by_cases hη : η + N ∈ B
    · have hη' : η ∈ B' := by
        have h1 := Auto.rho_add_le h06α hα (η + N) (-N)
        rw [add_neg_cancel_right, Auto.rho_neg] at h1
        have h2 : Auto.rho h06α (η + N) ≤ R := hη
        show Auto.rho h06α η ≤ R + c
        linarith [hc N hN]
      rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη']
      refine lintegral_mono fun y => lintegral_mono fun s => ?_
      exact Finset.le_sup (f := fun N : Auto.Rn 1 => ‖Auto.avgIntegrand h06α h06r
        (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x (η + N) y s‖ₑ) hN
    · rw [Set.indicator_of_notMem hη]
      exact bot_le
  -- Jensen
  have hJ : ∀ x, (c0 * ∫⁻ q, G x q.1 q.2.1 q.2.2 ∂ν) ^ p ≤
      c0 ^ p * (ν univ ^ (p - 1) * ∫⁻ q, G x q.1 q.2.1 q.2.2 ^ p ∂ν) := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    gcongr
    exact h11_jensen ν hp (hGx x).aemeasurable
  -- the bound for good parameters
  have hgood : ∀ᵐ η ∂(volume.restrict B'), ∫⁻ y in B, ∫⁻ s in I, ∫⁻ x, G x η y s ^ p ≤
      ∫⁻ y in B, ∫⁻ s in I, K := by
    refine ae_restrict_of_ae ?_
    filter_upwards [Auto.ae_shift_coord_ne_zero F] with η hη
    refine lintegral_mono fun y => lintegral_mono_ae ?_
    have hcount : {s : ℝ | ∃ N ∈ F, Auto.dil h06α ((2 : ℝ) ^ (-s)) (η + N) ∈
        Auto.gridBd h06α}.Countable := by
      have : {s : ℝ | ∃ N ∈ F, Auto.dil h06α ((2 : ℝ) ^ (-s)) (η + N) ∈ Auto.gridBd h06α} =
          ⋃ N ∈ (F : Set (Auto.Rn 1)),
            {s : ℝ | Auto.dil h06α ((2 : ℝ) ^ (-s)) (η + N) ∈ Auto.gridBd h06α} := by
        ext s; simp
      rw [this]
      exact F.countable_toSet.biUnion fun N hN => Auto.countable_bad_scales h06α hα (hη N hN)
    have hae : ∀ᵐ s : ℝ ∂volume, s ∉ {s : ℝ | ∃ N ∈ F, Auto.dil h06α ((2 : ℝ) ^ (-s)) (η + N) ∈
        Auto.gridBd h06α} :=
      measure_eq_zero_iff_ae_notMem.mp (hcount.measure_zero volume)
    filter_upwards [ae_restrict_of_ae hae] with s hs
    have hs' : ∀ N ∈ F, Auto.dil h06α ((2 : ℝ) ^ (-s)) (η + N) ∉ Auto.gridBd h06α :=
      fun N hN h => hs ⟨N, hN, h⟩
    have h := h11_conj hp hyp f F η y s hs'
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun x => ?_
    simp only [G]
    congr 1
    exact Finset.sup_congr rfl fun N _ => Auto.enorm_avgIntegrand_modul h06α h06r _ f N x η y s
  have hΦm : Measurable fun q : Auto.Rn 1 × Auto.Rn 1 × ℝ => ∫⁻ x, G x q.1 q.2.1 q.2.2 ^ p := by
    have h1 : Measurable fun z : Auto.Rn 1 × (Auto.Rn 1 × Auto.Rn 1 × ℝ) =>
        G z.1 z.2.1 z.2.2.1 z.2.2.2 ^ p := hGm.pow_const p
    exact h1.lintegral_prod_left'
  have hswap : ∫⁻ x, (∫⁻ q, G x q.1 q.2.1 q.2.2 ^ p ∂ν) =
      ∫⁻ q, (∫⁻ x, G x q.1 q.2.1 q.2.2 ^ p) ∂ν := by
    refine lintegral_lintegral_swap ?_
    exact (hGm.pow_const p).aemeasurable
  calc ∫⁻ x, (F.sup fun N =>
        ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x R‖ₑ) ^ p
      ≤ ∫⁻ x, c0 ^ p * (ν univ ^ (p - 1) * ∫⁻ q, G x q.1 q.2.1 q.2.2 ^ p ∂ν) :=
        lintegral_mono fun x => (ENNReal.rpow_le_rpow (hx x) hp0.le).trans (hJ x)
    _ = c0 ^ p * (ν univ ^ (p - 1) * ∫⁻ x, (∫⁻ q, G x q.1 q.2.1 q.2.2 ^ p ∂ν)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hνtop)]
    _ = c0 ^ p * (ν univ ^ (p - 1) *
          ∫⁻ η in B', ∫⁻ y in B, ∫⁻ s in I, ∫⁻ x, G x η y s ^ p) := by
        rw [hswap, h11_prod3 (fun q => ∫⁻ x, G x q.1 q.2.1 q.2.2 ^ p) hΦm]
    _ ≤ c0 ^ p * (ν univ ^ (p - 1) * ∫⁻ η in B', ∫⁻ y in B, ∫⁻ s in I, K) := by
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_ae hgood))
    _ = c0 ^ p * (ν univ ^ (p - 1) * (ν univ * K)) := by
        congr 2
        rw [hνuniv]
        simp only [lintegral_const, Measure.restrict_apply_univ, I, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_one]
        ring
    _ = (c0 * ν univ) ^ p * K := by
        have hpow : ν univ ^ (p - 1) * ν univ = ν univ ^ p := by
          have e1 : ν univ ^ (p - 1) * ν univ = ν univ ^ (p - 1) * ν univ ^ (1 : ℝ) := by
            rw [ENNReal.rpow_one]
          rw [e1, ← ENNReal.rpow_add _ _ hν0 hνtop, sub_add_cancel]
        rw [← mul_assoc (ν univ ^ (p - 1)), hpow, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        ring
    _ = _ := by rw [hνuniv, mul_assoc]

/-! ### The averaged operator: Fatou in the averaging limit -/

/-- The multiplier integral `∫ θ (M_{-N} f)^∧ e^{ix·}`. -/
def h11I (f : Auto.Rn 1 → ℂ) (N x : Auto.Rn 1) : ℂ :=
  ∫ ζ, (Auto.thetaR h06α h06r ζ : ℂ) * Auto.fhat (Auto.modul (-N) f) ζ *
    Complex.exp (Complex.I * ((inner ℝ x ζ : ℝ) : ℂ))

lemma h11_theta_Lp {p C : ℝ} (hp : 1 < p)
    (hyp : ∀ (Ps : Finset Tile1) (f : SchwartzMap ℝ ℂ),
        nonnegativeLpNorm volume p (modelMaximal Ps f) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (f : SchwartzMap (Auto.Rn 1) ℂ) (F : Finset (Auto.Rn 1)) (hF : F.Nonempty) :
    ∫⁻ x, (F.sup fun N => ‖h11I f N x‖ₑ) ^ p ≤
      ENNReal.ofReal (2 * Real.pi * 4) ^ p * (ENNReal.ofReal C ^ p * ∫⁻ z, ‖f z‖ₑ ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hα : ∀ i, 1 ≤ h06α i := fun _ => le_rfl
  have hm' := h11_classM
  set K := ENNReal.ofReal C ^ p * ∫⁻ z, ‖f z‖ₑ ^ p
  set c := F.sup' hF (Auto.rho h06α)
  have hc : ∀ N ∈ F, Auto.rho h06α N ≤ c := fun N hN => Finset.le_sup' (Auto.rho h06α) hN
  have hc0 : 0 ≤ c := by
    obtain ⟨N, hN⟩ := hF
    exact (Auto.rho_nonneg h06α N).trans (hc N hN)
  set κ := ENNReal.ofReal (((2 * Real.pi) ^ 1)⁻¹)
  have hκ0 : κ ≠ 0 := by
    simp only [κ, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hκinv : κ⁻¹ = ENNReal.ofReal ((2 * Real.pi) ^ 1) := by
    have hpi : (0 : ℝ) < (2 * Real.pi) ^ 1 := by positivity
    simp only [κ]
    rw [ENNReal.ofReal_inv_of_pos hpi, inv_inv]
  set g : ℕ → Auto.Rn 1 → ℝ≥0∞ := fun k x =>
    F.sup fun N => ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x ((k : ℝ) + 1)‖ₑ
  have hR : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim : ∀ N x, Tendsto (fun k : ℕ =>
      ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x ((k : ℝ) + 1)‖ₑ ^ p)
      atTop (𝓝 ((κ * ‖h11I f N x‖ₑ) ^ p)) := by
    intro N x
    have h := Auto.tendsto_avgRHO h06α hα h06_hr hm' (Auto.schwartzModul (-N) f) x
    rw [Auto.coe_schwartzModul] at h
    have e : Auto.avgRHO h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x =
        Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x :=
      funext fun R => (Auto.avgR_eq_avgRHO h06α hα h06r _ _ x R).symm
    rw [e] at h
    have h' := (continuous_enorm.tendsto _).comp (h.comp hR)
    rw [enorm_mul, Auto.enorm_twoPi_inv] at h'
    have hI : (∫ ζ, (Auto.thetaR h06α h06r ζ : ℂ) * (fun _ => (1 : ℂ)) ζ *
        Auto.fhat (Auto.modul (-N) f) ζ * Complex.exp (Complex.I * ((inner ℝ x ζ : ℝ) : ℂ))) =
        h11I f N x := by
      simp only [h11I, mul_one]
    rw [hI] at h'
    exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp h'
  have hpt : ∀ x, (F.sup fun N => ‖h11I f N x‖ₑ) ^ p ≤
      κ⁻¹ ^ p * liminf (fun k => g k x ^ p) atTop := by
    intro x
    obtain ⟨N, hN, hmax⟩ := Finset.exists_mem_eq_sup F hF (fun N => ‖h11I f N x‖ₑ)
    rw [hmax]
    have h1 : (κ * ‖h11I f N x‖ₑ) ^ p ≤ liminf (fun k => g k x ^ p) atTop := by
      rw [← (hlim N x).liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
      exact ENNReal.rpow_le_rpow (Finset.le_sup (f := fun N : Auto.Rn 1 =>
        ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x ((k : ℝ) + 1)‖ₑ) hN) hp0.le
    calc ‖h11I f N x‖ₑ ^ p = (κ⁻¹ * (κ * ‖h11I f N x‖ₑ)) ^ p := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 ENNReal.ofReal_ne_top, one_mul]
      _ = κ⁻¹ ^ p * (κ * ‖h11I f N x‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ ≤ _ := mul_le_mul' le_rfl h1
  have hgm : ∀ k, Measurable (fun x => g k x ^ p) := by
    intro k
    have hN : ∀ N ∈ F, Measurable fun x =>
        ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x ((k : ℝ) + 1)‖ₑ := by
      intro N _
      have h := Auto.measurable_avgR h06α hα h06_hr hm' (Auto.schwartzModul (-N) f)
        (R := (k : ℝ) + 1) (by positivity)
      rw [Auto.coe_schwartzModul] at h
      exact h.enorm
    have e : g k = F.sup' hF (fun N x =>
        ‖Auto.avgR h06α h06r (fun _ => (1 : ℂ)) (Auto.modul (-N) f) x ((k : ℝ) + 1)‖ₑ) := by
      funext x
      simp only [g]
      rw [Finset.sup'_apply, Finset.sup'_eq_sup]
    have : Measurable (g k) := by rw [e]; exact Finset.measurable_sup' hF hN
    exact this.pow_const p
  have hbound : ∀ k : ℕ, ∫⁻ x, g k x ^ p ≤
      (ENNReal.ofReal (((k : ℝ) + 1) ^ (-(2 * Auto.absA h06α : ℝ))) *
        volume (Auto.ballA h06α ((k : ℝ) + 1 + c)) * volume (Auto.ballA h06α ((k : ℝ) + 1))) ^ p
          * K :=
    fun k => h11_avg hp hyp f F hF ((k : ℝ) + 1) (by positivity) c hc
  have htend0 := Auto.tendsto_ball_ratio h06α hα hc0
  have htend1 := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp htend0
  have htend := ENNReal.Tendsto.mul_const htend1 (b := K)
    (Or.inl (by
      simp only [ne_eq]
      exact (ENNReal.rpow_pos_of_nonneg (by simp) hp0.le).ne'))
  calc ∫⁻ x, (F.sup fun N => ‖h11I f N x‖ₑ) ^ p
      ≤ ∫⁻ x, κ⁻¹ ^ p * liminf (fun k => g k x ^ p) atTop := lintegral_mono hpt
    _ = κ⁻¹ ^ p * ∫⁻ x, liminf (fun k => g k x ^ p) atTop := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le
          (by rw [hκinv]; exact ENNReal.ofReal_ne_top))]
    _ ≤ κ⁻¹ ^ p * liminf (fun k => ∫⁻ x, g k x ^ p) atTop :=
        mul_le_mul' le_rfl (lintegral_liminf_le' fun k => (hgm k).aemeasurable)
    _ ≤ κ⁻¹ ^ p * (ENNReal.ofReal (4 ^ 1) ^ p * K) := by
        refine mul_le_mul' le_rfl ?_
        rw [← htend.liminf_eq]
        exact liminf_le_liminf (Eventually.of_forall hbound)
    _ = _ := by
        rw [hκinv, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        norm_num

/-! ### Supremum over all frequencies -/

lemma h11_sup_Lp {p C : ℝ} (hp : 1 < p)
    (hyp : ∀ (Ps : Finset Tile1) (f : SchwartzMap ℝ ℂ),
        nonnegativeLpNorm volume p (modelMaximal Ps f) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (f : SchwartzMap (Auto.Rn 1) ℂ) :
    ∫⁻ x, (⨆ N, ‖h11I f N x‖ₑ) ^ p ≤
      ENNReal.ofReal (2 * Real.pi * 4) ^ p * (ENNReal.ofReal C ^ p * ∫⁻ z, ‖f z‖ₑ ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hα : ∀ i, 1 ≤ h06α i := fun _ => le_rfl
  set M : Auto.Rn 1 → ℂ := fun ζ => (Auto.thetaR h06α h06r ζ : ℂ)
  have hMc : ContinuousOn M {0}ᶜ := Auto.continuousOn_thetaR h06α hα h06_hr
  obtain ⟨Bθ, -, hBθ⟩ := Auto.bounded_of_homogeneous h06α hα hMc
    (fun ξ _ t ht => by simp only [M, Auto.thetaR_dil h06α h06r ξ ht])
  have hMm : Measurable M := measurable_of_continuousOn_compl_singleton 0 hMc
  set g : Auto.Rn 1 → Auto.Rn 1 → ℝ≥0∞ := fun N x => ‖h11I f N x‖ₑ
  have hgN : ∀ x, Continuous fun N => g N x := by
    intro x
    have e : (fun N => g N x) = fun N => ‖∫ ξ, Auto.fhat f ξ *
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * M (ξ - N)‖ₑ :=
      funext fun N => (Auto.enorm_carlesonIntegrand_eq M f x N).symm
    rw [e]
    exact continuous_enorm.comp (Auto.continuous_carlesonIntegrand (by norm_num) hBθ hMc f x)
  have hgx : ∀ N, Measurable (g N) := by
    intro N
    have h := Auto.continuous_fourierMult hBθ hMm (Auto.schwartzModul (-N) f)
    rw [Auto.coe_schwartzModul] at h
    exact (continuous_enorm.comp h).measurable
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Auto.Rn 1)
  have hDne : D.Nonempty := hDd.nonempty
  obtain ⟨e, he⟩ := hDc.exists_eq_range hDne
  set Fk : ℕ → Finset (Auto.Rn 1) := fun k => (Finset.range (k + 1)).image e
  have hFk : ∀ k, (Fk k).Nonempty := fun k =>
    Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ e
  have hsup : ∀ x, (⨆ N, g N x) = ⨆ k, (Fk k).sup fun N => g N x := by
    intro x
    rw [Auto.iSup_eq_iSup_dense (hgN x) hDd]
    apply le_antisymm
    · refine iSup₂_le fun N hN => ?_
      rw [he] at hN
      obtain ⟨j, rfl⟩ := hN
      exact le_iSup_of_le j (Finset.le_sup (f := fun N => g N x)
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩))
    · refine iSup_le fun k => Finset.sup_le fun N hN => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hN
      exact le_iSup₂ (f := fun N (_ : N ∈ D) => g N x) (e j) (by rw [he]; exact ⟨j, rfl⟩)
  set h : ℕ → Auto.Rn 1 → ℝ≥0∞ := fun k x => ((Fk k).sup fun N => g N x) ^ p
  have hpow : ∀ x, (⨆ N, g N x) ^ p = ⨆ k, h k x := by
    intro x
    rw [hsup x]
    exact Monotone.map_iSup_of_continuousAt (f := fun a : ℝ≥0∞ => a ^ p)
      ENNReal.continuous_rpow_const.continuousAt (ENNReal.monotone_rpow_of_nonneg hp0.le)
      (by rw [ENNReal.bot_eq_zero, ENNReal.zero_rpow_of_pos hp0])
  have hmono : Monotone h := by
    intro k l hkl x
    exact ENNReal.rpow_le_rpow (Finset.sup_mono (Finset.image_subset_image
      (Finset.range_subset_range.mpr (by omega)))) hp0.le
  have hmeas : ∀ k, Measurable (h k) := by
    intro k
    have e1 : (fun x => (Fk k).sup fun N => g N x) = (Fk k).sup' (hFk k) (fun N => g N) := by
      funext x; rw [Finset.sup'_apply, Finset.sup'_eq_sup]
    have : Measurable fun x => (Fk k).sup fun N => g N x := by
      rw [e1]; exact Finset.measurable_sup' (hFk k) fun N _ => hgx N
    exact this.pow_const p
  have e2 : (fun x => (⨆ N, ‖h11I f N x‖ₑ) ^ p) = fun x => ⨆ k, h k x := funext hpow
  rw [e2, lintegral_iSup hmeas hmono]
  exact iSup_le fun k => h11_theta_Lp hp hyp f (Fk k) (hFk k)

/-! ### Fourier conventions -/

lemma h11_fhat_transfer (f : SchwartzMap ℝ ℂ) (η : ℝ) :
    Auto.fhat (h11toRn f) (h06ι η) = fourier1 f (η / (2 * Real.pi)) := by
  unfold Auto.fhat fourier1
  rw [← h06ι_mp.integral_comp']
  congr 1; ext u
  rw [h11toRn_apply, MeasurableEquiv.symm_apply_apply, h06_inner, mul_comm]
  unfold character
  congr 2
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma h11_pointwise (f : SchwartzMap ℝ ℂ) (x N : ℝ) :
    ENNReal.ofReal ‖∫ ξ in Iic N, fourier1 f ξ * character (x * ξ)‖ ≤
      ENNReal.ofReal ((2 * Real.pi * h11θ0)⁻¹) *
        ‖h11I (h11toRn f) (h06ι (2 * Real.pi * N)) (h06ι x)‖ₑ := by
  have hθ := h11_θ0_pos
  have hπ : 0 < 2 * Real.pi := by positivity
  set F0 := h11toRn f
  set c := 2 * Real.pi * N
  set G0 : ℝ → ℂ := fun ξ => fourier1 f ξ * character (x * ξ)
  set g0 : ℝ → ℂ := fun η => fourier1 f (η / (2 * Real.pi)) *
    Complex.exp (Complex.I * ((x * η : ℝ) : ℂ))
  have hE := Auto.enorm_carlesonIntegrand_eq (fun ζ => (Auto.thetaR h06α h06r ζ : ℂ))
    (F0 : Auto.Rn 1 → ℂ) (h06ι x) (h06ι c)
  have hind : ∀ ξ, (Iio c).indicator g0 (2 * Real.pi * ξ) = (Iio N).indicator G0 ξ := by
    intro ξ
    by_cases h : ξ < N
    · have h' : 2 * Real.pi * ξ < c := mul_lt_mul_of_pos_left h hπ
      rw [indicator_of_mem (show 2 * Real.pi * ξ ∈ Iio c from h'),
        indicator_of_mem (show ξ ∈ Iio N from h)]
      simp only [g0, G0, character]
      rw [mul_div_cancel_left₀ ξ hπ.ne']
      congr 2
      push_cast; ring
    · have h' : ¬ (2 * Real.pi * ξ < c) := fun h2 => h (lt_of_mul_lt_mul_left h2 hπ.le)
      rw [indicator_of_notMem (show 2 * Real.pi * ξ ∉ Iio c from h'),
        indicator_of_notMem (show ξ ∉ Iio N from h)]
  have hsc := Measure.integral_comp_mul_left (fun η => (Iio c).indicator g0 η) (2 * Real.pi)
  have h2 : (∫ ξ, (Iio N).indicator G0 ξ) = |(2 * Real.pi)⁻¹| • ∫ η, (Iio c).indicator g0 η := by
    rw [← hsc]; congr 1; funext ξ; exact (hind ξ).symm
  have hmain : (∫ η, (Iio c).indicator g0 η) = ((2 * Real.pi : ℝ) : ℂ) * ∫ ξ in Iic N, G0 ξ := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio, h2,
      abs_of_pos (inv_pos.mpr hπ), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hπ.ne', Complex.ofReal_one, one_mul]
  have hJ : (∫ ξ, Auto.fhat F0 ξ * Complex.exp (Complex.I * ((inner ℝ (h06ι x) ξ : ℝ) : ℂ)) *
      (Auto.thetaR h06α h06r (ξ - h06ι c) : ℂ)) =
      ((2 * Real.pi * h11θ0 : ℝ) : ℂ) * ∫ ξ in Iic N, G0 ξ := by
    rw [← h06ι_mp.integral_comp']
    have hae : (fun η : ℝ => Auto.fhat F0 (h06ι η) *
        Complex.exp (Complex.I * ((inner ℝ (h06ι x) (h06ι η) : ℝ) : ℂ)) *
        (Auto.thetaR h06α h06r (h06ι η - h06ι c) : ℂ)) =ᵐ[volume]
        fun η => (h11θ0 : ℂ) * (Iio c).indicator g0 η := by
      have hne : ∀ᵐ η : ℝ ∂volume, η ∉ ({c} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton c)
      filter_upwards [hne] with η hη
      have hsub : (h06ι η - h06ι c) 0 = η - c := by simp [h06ι_apply]
      rw [h11_fhat_transfer, h06_inner]
      rcases lt_or_gt_of_ne (show η ≠ c from hη) with h | h
      · rw [h11_theta_neg_eq _ (by rw [hsub]; linarith),
          indicator_of_mem (show η ∈ Iio c from h)]
        simp only [g0]
        ring
      · rw [h11_theta_pos_eq_zero _ (by rw [hsub]; linarith),
          indicator_of_notMem (show η ∉ Iio c from not_lt.mpr h.le)]
        simp
    rw [integral_congr_ae hae, integral_const_mul, hmain]
    push_cast; ring
  have hI : ‖h11I F0 (h06ι c) (h06ι x)‖ₑ =
      ENNReal.ofReal (2 * Real.pi * h11θ0) * ENNReal.ofReal ‖∫ ξ in Iic N, G0 ξ‖ := by
    have : ‖h11I F0 (h06ι c) (h06ι x)‖ₑ =
        ‖((2 * Real.pi * h11θ0 : ℝ) : ℂ) * ∫ ξ in Iic N, G0 ξ‖ₑ := by
      rw [← hJ]; exact hE.symm
    rw [this, enorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- Uniform strong `L^p` bounds for the finite model (on Schwartz inputs) pass through
    the averaging identity to the one-sided Fourier maximal operator, up to a fixed factor
    `κ` (averaging normalization and Fourier convention), independent of `p` and `C`. -/
theorem carleson_strong_model_averaging :
    ∃ κ > 0, ∀ (p C : ℝ), 1 < p → 0 < C →
      (∀ (Ps : Finset Tile1) (f : SchwartzMap ℝ ℂ),
        nonnegativeLpNorm volume p (modelMaximal Ps f) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) →
      ∀ f : SchwartzMap ℝ ℂ,
        nonnegativeLpNorm volume p (oneSidedMaximal f) ≤
          ENNReal.ofReal (κ * C) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hθ := h11_θ0_pos
  refine ⟨4 / h11θ0, div_pos (by norm_num) hθ, ?_⟩
  intro p C hp hC hyp f
  have hp0 : 0 < p := by linarith
  set F0 := h11toRn f
  set A := ENNReal.ofReal ((2 * Real.pi * h11θ0)⁻¹)
  have hpt : ∀ x, oneSidedMaximal f x ≤ A * ⨆ N, ‖h11I F0 N (h06ι x)‖ₑ := by
    intro x
    refine iSup_le fun N => (h11_pointwise f x N).trans ?_
    exact mul_le_mul' le_rfl (le_iSup (fun N => ‖h11I F0 N (h06ι x)‖ₑ) _)
  have hF0 : ∫⁻ z, ‖F0 z‖ₑ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p := by
    rw [← h11_lintegral_transfer]
    simp [F0, h11toRn_apply]
  set X := ∫⁻ x, ‖f x‖ₑ ^ p
  have hint : ∫⁻ x, oneSidedMaximal f x ^ p ≤
      A ^ p * (ENNReal.ofReal (2 * Real.pi * 4) ^ p * (ENNReal.ofReal C ^ p * X)) := by
    calc ∫⁻ x, oneSidedMaximal f x ^ p
        ≤ ∫⁻ x, A ^ p * (⨆ N, ‖h11I F0 N (h06ι x)‖ₑ) ^ p := lintegral_mono fun x => by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          exact ENNReal.rpow_le_rpow (hpt x) hp0.le
      _ = A ^ p * ∫⁻ x, (⨆ N, ‖h11I F0 N (h06ι x)‖ₑ) ^ p :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      _ = A ^ p * ∫⁻ y, (⨆ N, ‖h11I F0 N y‖ₑ) ^ p := by
          rw [h11_lintegral_transfer (fun y => (⨆ N, ‖h11I F0 N y‖ₑ) ^ p)]
      _ ≤ _ := by
          have := h11_sup_Lp hp hyp F0
          rw [hF0] at this
          exact mul_le_mul' le_rfl this
  have hconst : A ^ p * (ENNReal.ofReal (2 * Real.pi * 4) ^ p * (ENNReal.ofReal C ^ p * X)) =
      ENNReal.ofReal (4 / h11θ0 * C) ^ p * X := by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 3
    field_simp
  unfold nonnegativeLpNorm
  rw [h11_eLpNorm_eq _ f.continuous hp0]
  have hp1 : (0 : ℝ) ≤ 1 / p := by positivity
  calc (∫⁻ x, oneSidedMaximal f x ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (4 / h11θ0 * C) ^ p * X) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (hint.trans_eq hconst) hp1
    _ = ENNReal.ofReal (4 / h11θ0 * C) * X ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one]

lemma h01_upper_eventually (P : Tile1) (N : ℝ) :
    ∀ᶠ y in 𝓝[>] N, (y ∈ P.upper ↔ N ∈ P.upper) := by
  unfold Tile1.upper
  set a := (2 : ℝ) ^ (-P.k) * (P.u + 1 / 2)
  set b := (2 : ℝ) ^ (-P.k) * (P.u + 1)
  by_cases h1 : N < a
  · filter_upwards [Ioo_mem_nhdsGT h1] with y hy
    have : ¬ a ≤ y := not_le.2 hy.2
    have : ¬ a ≤ N := not_le.2 h1
    simp only [mem_Ico]; tauto
  by_cases h2 : N < b
  · filter_upwards [Ioo_mem_nhdsGT h2] with y hy
    have h1' : a ≤ N := not_lt.1 h1
    simp only [mem_Ico]
    exact ⟨fun _ => ⟨h1', h2⟩, fun _ => ⟨h1'.trans hy.1.le, hy.2⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with y (hy : N < y)
    have h2' : b ≤ N := not_lt.1 h2
    simp only [mem_Ico]
    exact ⟨fun h => absurd h.2 (not_lt.2 (h2'.trans hy.le)), fun h => absurd h.2 (not_lt.2 h2')⟩

lemma h01_exists_rat (Ps : Finset Tile1) (N : ℝ) :
    ∃ q : ℚ, ∀ P ∈ Ps, ((q : ℝ) ∈ P.upper ↔ N ∈ P.upper) := by
  have h : ∀ᶠ y in 𝓝[>] N, ∀ P ∈ Ps, (y ∈ P.upper ↔ N ∈ P.upper) :=
    (Filter.eventually_all_finset Ps).2 fun P _ => h01_upper_eventually P N
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show N < b from hb)
  exact ⟨q, hsub ⟨hq1, hq2⟩⟩

lemma h01_modelSum_rat (Ps : Finset Tile1) (f : ℝ → ℂ) (x N : ℝ) :
    ∃ q : ℚ, modelSum Ps N f x = modelSum Ps q f x := by
  obtain ⟨q, hq⟩ := h01_exists_rat Ps N
  refine ⟨q, Finset.sum_congr rfl fun P hP => ?_⟩
  by_cases h : N ∈ P.upper
  · simp [h, (hq P hP).2 h]
  · simp [h, mt (hq P hP).1 h]

lemma h01_modelMaximal_eq (Ps : Finset Tile1) (f : ℝ → ℂ) (x : ℝ) :
    modelMaximal Ps f x = ⨆ q : ℚ, ENNReal.ofReal ‖modelSum Ps q f x‖ := by
  apply le_antisymm
  · refine iSup_le fun N => ?_
    obtain ⟨q, hq⟩ := h01_modelSum_rat Ps f x N
    rw [hq]; exact le_iSup (fun q : ℚ => ENNReal.ofReal ‖modelSum Ps q f x‖) q
  · exact iSup_le fun q => le_iSup (fun N : ℝ => ENNReal.ofReal ‖modelSum Ps N f x‖) (q : ℝ)

lemma h01_modelSum_continuous (Ps : Finset Tile1) (N : ℝ) (f : ℝ → ℂ) :
    Continuous (modelSum Ps N f) := by
  unfold modelSum
  exact continuous_finsetSum _ fun P _ =>
    (continuous_const.mul (h02_wavePhi_continuous P)).mul continuous_const

lemma h01_modelMaximal_measurable (Ps : Finset Tile1) (f : ℝ → ℂ) :
    Measurable (modelMaximal Ps f) := by
  have : modelMaximal Ps f = fun x => ⨆ q : ℚ, ENNReal.ofReal ‖modelSum Ps q f x‖ :=
    funext (h01_modelMaximal_eq Ps f)
  rw [this]
  exact Measurable.iSup fun q =>
    ENNReal.measurable_ofReal.comp (h01_modelSum_continuous Ps q f).measurable.norm

lemma h01_integrable_mul (g : ℝ → ℂ) (hg : Measurable g) (M : ℝ) (hM : ∀ y, ‖g y‖ ≤ M)
    (P : Tile1) : Integrable (fun y => g y * conj (wavePhi P y)) :=
  Integrable.mono' ((h02_wavePhi_integrable P).norm.const_mul M)
    (hg.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp (h02_wavePhi_continuous P)).aestronglyMeasurable))
    (Eventually.of_forall fun y => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))

lemma h01_modelSum_add (Ps : Finset Tile1) (N : ℝ) (f g : ℝ → ℂ) (x : ℝ)
    (hf : Measurable f) (hg : Measurable g) (Mf Mg : ℝ) (hMf : ∀ y, ‖f y‖ ≤ Mf)
    (hMg : ∀ y, ‖g y‖ ≤ Mg) :
    modelSum Ps N (f + g) x = modelSum Ps N f x + modelSum Ps N g x := by
  unfold modelSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have : coeff (f + g) (wavePhi P) = coeff f (wavePhi P) + coeff g (wavePhi P) := by
    unfold coeff
    rw [← integral_add (h01_integrable_mul f hf Mf hMf P) (h01_integrable_mul g hg Mg hMg P)]
    congr 1; funext y; simp [Pi.add_apply, add_mul]
  rw [this]; ring

lemma h01_modelSum_smul (Ps : Finset Tile1) (N : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    modelSum Ps N (fun y => c * f y) x = c * modelSum Ps N f x := by
  unfold modelSum coeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [mul_assoc]
  rw [integral_const_mul]; ring

/-- The model maximal operator transported to `X 1`. -/
def h01T (Ps : Finset Tile1) (g : X 1 → ℂ) (y : X 1) : ℝ≥0∞ :=
  modelMaximal Ps (fun t => g (h06ι t)) (h06ι.symm y)

lemma h01_bfs (g : X 1 → ℂ) (hg : BoundedFiniteSupport g) :
    Measurable (fun t => g (h06ι t)) ∧ ∃ M, ∀ t, ‖g (h06ι t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg.2.1
  exact ⟨hg.1.comp h06ι.measurable, M, fun t => hM _⟩

lemma h01_sublinear (Ps : Finset Tile1) : SublinearOn (h01T Ps) := by
  refine ⟨fun f _ => ((h01_modelMaximal_measurable Ps _).comp
    h06ι.symm.measurable).aemeasurable, ?_, ?_⟩
  · intro c f _
    refine ae_of_all _ fun y => ?_
    simp only [h01T]
    unfold modelMaximal
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun N => ?_
    rw [h01_modelSum_smul, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    simp
  · intro f g hf hg
    refine ae_of_all _ fun y => ?_
    obtain ⟨hfm, Mf, hMf⟩ := h01_bfs f hf
    obtain ⟨hgm, Mg, hMg⟩ := h01_bfs g hg
    simp only [h01T]
    refine iSup_le fun N => ?_
    have := h01_modelSum_add Ps N _ _ (h06ι.symm y) hfm hgm Mf Mg hMf hMg
    calc ENNReal.ofReal ‖modelSum Ps N (fun t => (f + g) (h06ι t)) (h06ι.symm y)‖
        = ENNReal.ofReal ‖modelSum Ps N (fun t => f (h06ι t)) (h06ι.symm y) +
            modelSum Ps N (fun t => g (h06ι t)) (h06ι.symm y)‖ := by rw [← this]; rfl
      _ ≤ ENNReal.ofReal ‖modelSum Ps N (fun t => f (h06ι t)) (h06ι.symm y)‖ +
            ENNReal.ofReal ‖modelSum Ps N (fun t => g (h06ι t)) (h06ι.symm y)‖ :=
          (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add
          (le_iSup (fun N => ENNReal.ofReal ‖modelSum Ps N (fun t => f (h06ι t)) (h06ι.symm y)‖) N)
          (le_iSup (fun N => ENNReal.ofReal ‖modelSum Ps N (fun t => g (h06ι t)) (h06ι.symm y)‖) N)

lemma h01_restricted (Ps : Finset Tile1) (q C : ℝ) (hq : 0 < q) (hC : 0 < C)
    (hH : ∀ (F : Set ℝ) (f : ℝ → ℂ), MeasurableSet F → volume F < ∞ → Measurable f →
      dominated f F → ∀ a : ℝ, 0 < a →
        volume {x | ENNReal.ofReal a < modelMaximal Ps f x} ≤
          ENNReal.ofReal ((C / a) ^ q) * volume F) :
    RestrictedWeak (h01T Ps) q C := by
  intro E h hE hEf hh hdom
  unfold weakLpNorm
  refine iSup_le fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have htpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
  have hset : {y : X 1 | (t : ℝ≥0∞) < h01T Ps h y} = h06ι.symm ⁻¹'
      {x | ENNReal.ofReal t < modelMaximal Ps (fun s => h (h06ι s)) x} := by
    ext y; simp [h01T, ENNReal.ofReal_coe_nnreal]
  have hvol : volume {y : X 1 | (t : ℝ≥0∞) < h01T Ps h y} =
      volume {x | ENNReal.ofReal t < modelMaximal Ps (fun s => h (h06ι s)) x} := by
    rw [hset]; exact h06ι_mp.symm.measure_preimage_equiv _
  have hF : volume (h06ι ⁻¹' E) = volume E := h06ι_mp.measure_preimage_equiv E
  have hb := hH (h06ι ⁻¹' E) (fun s => h (h06ι s)) (h06ι.measurable hE)
    (by rw [hF]; exact hEf) (hh.comp h06ι.measurable) (fun s => hdom (h06ι s)) t htpos
  rw [hvol, ← hF]
  calc (t : ℝ≥0∞) * volume {x | ENNReal.ofReal t < modelMaximal Ps (fun s => h (h06ι s)) x}
        ^ (1 / q)
      ≤ (t : ℝ≥0∞) * (ENNReal.ofReal ((C / t) ^ q) * volume (h06ι ⁻¹' E)) ^ (1 / q) := by
        gcongr
    _ = ENNReal.ofReal C * volume (h06ι ⁻¹' E) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one,
          ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp

lemma h01_schwartz_model (p K : ℝ) (hp : 1 < p) (Ps : Finset Tile1)
    (hJ : ∀ g : X 1 → ℂ, BoundedFiniteSupport g →
      nonnegativeLpNorm volume p (h01T Ps g) ≤
        ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal p) volume)
    (f : SchwartzMap ℝ ℂ) :
    nonnegativeLpNorm volume p (modelMaximal Ps f) ≤
      ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set fn : ℕ → ℝ → ℂ := fun n => (Icc (-(n : ℝ)) n).indicator f with hfn
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖f x‖ ≤ M :=
    ⟨_, fun x => f.toBoundedContinuousFunction.norm_coe_le_norm x⟩
  have hfm : Measurable f := f.continuous.measurable
  have hfnm : ∀ n, Measurable (fn n) := fun n => hfm.indicator measurableSet_Icc
  have hfnM : ∀ n x, ‖fn n x‖ ≤ M := fun n x => (norm_indicator_le_norm_self (s := Icc (-(n : ℝ)) n) (f := f) (a := x)).trans (hM x)
  set B := ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume with hB
  have hstep : ∀ n, ∫⁻ x, modelMaximal Ps (fn n) x ^ p ≤ B ^ p := by
    intro n
    set g : X 1 → ℂ := fun y => fn n (h06ι.symm y) with hg
    have hgb : BoundedFiniteSupport g := by
      refine ⟨(hfnm n).comp h06ι.symm.measurable, ⟨M, fun y => hfnM n _⟩, ?_⟩
      have hsub : Function.support g ⊆ h06ι.symm ⁻¹' Icc (-(n : ℝ)) n := by
        intro y hy
        by_contra hc
        exact hy (by simp only [g, fn]; exact indicator_of_notMem (s := Icc (-(n : ℝ)) n) hc (f : ℝ → ℂ))
      refine (measure_mono hsub).trans_lt ?_
      rw [h06ι_mp.symm.measure_preimage_equiv]
      exact measure_Icc_lt_top
    have h1 := hJ g hgb
    have hT : h01T Ps g = fun y => modelMaximal Ps (fn n) (h06ι.symm y) := by
      funext y; simp [h01T, g]
    have hI : ∫⁻ y, h01T Ps g y ^ p = ∫⁻ x, modelMaximal Ps (fn n) x ^ p := by
      rw [hT, ← h06ι_mp.lintegral_comp_emb h06ι.measurableEmbedding]
      simp
    have hE : eLpNorm g (ENNReal.ofReal p) volume = eLpNorm (fn n) (ENNReal.ofReal p) volume :=
      eLpNorm_comp_measurePreserving (hfnm n).aestronglyMeasurable h06ι_mp.symm
    have hE2 : eLpNorm (fn n) (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume :=
      eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet
    unfold nonnegativeLpNorm at h1
    rw [hI, hE] at h1
    have h2 : (∫⁻ x, modelMaximal Ps (fn n) x ^ p) ^ (1 / p) ≤ B :=
      h1.trans (mul_le_mul_right hE2 _)
    calc ∫⁻ x, modelMaximal Ps (fn n) x ^ p
        = ((∫⁻ x, modelMaximal Ps (fn n) x ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ B ^ p := ENNReal.rpow_le_rpow h2 hp0.le
  have conv : ∀ P, Tendsto (fun n => coeff (fn n) (wavePhi P)) atTop
      (𝓝 (coeff f (wavePhi P))) := by
    intro P
    unfold coeff
    refine tendsto_integral_of_dominated_convergence (fun y => M * ‖wavePhi P y‖)
      (fun n => (h01_integrable_mul _ (hfnm n) M (hfnM n) P).aestronglyMeasurable)
      ((h02_wavePhi_integrable P).norm.const_mul M) (fun n => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hfnM n y) (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|y|⌉₊] with n hn
      have h1 := Nat.le_ceil |y|
      have hn' : (⌈|y|⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      have hy : y ∈ Icc (-(n : ℝ)) n :=
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      simp [fn, indicator_of_mem hy]
  have convS : ∀ N x, Tendsto (fun n => modelSum Ps N (fn n) x) atTop
      (𝓝 (modelSum Ps N f x)) := by
    intro N x; unfold modelSum
    exact tendsto_finsetSum _ fun P _ => ((conv P).mul_const _).mul_const _
  have hpt : ∀ x, modelMaximal Ps f x ^ p ≤
      liminf (fun n => modelMaximal Ps (fn n) x ^ p) atTop := by
    intro x
    set L := liminf (fun n => modelMaximal Ps (fn n) x ^ p) atTop
    have hle : modelMaximal Ps f x ≤ L ^ (1 / p) := by
      refine iSup_le fun N => ?_
      have ht : Tendsto (fun n => ENNReal.ofReal ‖modelSum Ps N (fn n) x‖ ^ p) atTop
          (𝓝 (ENNReal.ofReal ‖modelSum Ps N f x‖ ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp
          ((ENNReal.continuous_ofReal.tendsto _).comp ((convS N x).norm))
      have h2 : ENNReal.ofReal ‖modelSum Ps N f x‖ ^ p ≤ L := by
        rw [← ht.liminf_eq]
        exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.rpow_le_rpow
          (le_iSup (fun N => ENNReal.ofReal ‖modelSum Ps N (fn n) x‖) N) hp0.le)
      calc ENNReal.ofReal ‖modelSum Ps N f x‖
          = (ENNReal.ofReal ‖modelSum Ps N f x‖ ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ L ^ (1 / p) := ENNReal.rpow_le_rpow h2 (by positivity)
    calc modelMaximal Ps f x ^ p ≤ (L ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hle hp0.le
      _ = L := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hint : ∫⁻ x, modelMaximal Ps f x ^ p ≤ B ^ p :=
    calc ∫⁻ x, modelMaximal Ps f x ^ p
        ≤ ∫⁻ x, liminf (fun n => modelMaximal Ps (fn n) x ^ p) atTop := lintegral_mono hpt
      _ ≤ liminf (fun n => ∫⁻ x, modelMaximal Ps (fn n) x ^ p) atTop :=
          lintegral_liminf_le fun n => (h01_modelMaximal_measurable Ps (fn n)).pow_const p
      _ ≤ B ^ p := liminf_le_of_frequently_le' (Frequently.of_forall hstep)
  unfold nonnegativeLpNorm
  calc (∫⁻ x, modelMaximal Ps f x ^ p) ^ (1 / p) ≤ (B ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The scalar Carleson--Hunt theorem for the one-sided Fourier maximal operator on
    Schwartz inputs, every `1 < p < ∞`; `C` depends only on `p`. -/
theorem carleson_hunt_schwartz_target (p : ℝ) (hp : 1 < p) :
    ∃ C > 0, ∀ f : SchwartzMap ℝ ℂ,
      nonnegativeLpNorm volume p (oneSidedMaximal f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  set q₀ := (1 + p) / 2 with hq₀
  set q₁ := p + 1 with hq₁
  have h0 : 1 < q₀ := by rw [hq₀]; linarith
  have h01 : q₀ < p := by rw [hq₀]; linarith
  have h1 : p < q₁ := by rw [hq₁]; linarith
  obtain ⟨C₀, hC₀, hR₀⟩ := carleson_model_all_restricted_exponents q₀ h0
  obtain ⟨C₁, hC₁, hR₁⟩ := carleson_model_all_restricted_exponents q₁ (by linarith)
  obtain ⟨C₂, hC₂, hJ⟩ := restricted_weak_interpolation_proof p q₀ q₁ h0 h01 h1
  obtain ⟨κ, hκ, hH11⟩ := carleson_strong_model_averaging
  have hK : 0 < C₂ * (C₀ + C₁) := by positivity
  refine ⟨κ * (C₂ * (C₀ + C₁)), by positivity, fun f => ?_⟩
  refine hH11 p (C₂ * (C₀ + C₁)) hp hK (fun Ps g => ?_) f
  refine h01_schwartz_model p _ hp Ps (fun g hg => ?_) g
  exact hJ 1 (h01T Ps) C₀ C₁ (h01_sublinear Ps) hC₀.le hC₁.le
    (h01_restricted Ps q₀ C₀ (by linarith) hC₀ (hR₀ Ps))
    (h01_restricted Ps q₁ C₁ (by linarith) hC₁ (hR₁ Ps)) g hg

lemma h12_fourier_int (f : SchwartzMap ℝ ℂ) : Integrable (fourier1 f) := by
  rw [l10_fourier1_eq, ← SchwartzMap.fourier_coe]
  exact (𝓕 f).integrable

lemma h12_fourier_cont (f : SchwartzMap ℝ ℂ) : Continuous (fourier1 f) := by
  rw [l10_fourier1_eq, ← SchwartzMap.fourier_coe]
  exact (𝓕 f).continuous

lemma h12_inversion (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∫ ξ, fourier1 f ξ * character (x * ξ) = f x := by
  have h := congrFun (f.continuous.fourierInv_fourier_eq f.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable)) x
  rw [← l10_fourier1_eq, ← l10_inverse1_eq] at h
  exact h

lemma h12_realSign_meas : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma h12_hilbert_meas (τ : ℝ) : Measurable (hilbertSymbol τ) := by
  unfold hilbertSymbol
  exact (Complex.measurable_ofReal.comp (h12_realSign_meas.comp
    (measurable_id.sub_const τ))).const_mul Complex.I

lemma h12_norm_hilbert (τ ξ : ℝ) : ‖hilbertSymbol τ ξ‖ ≤ 1 := by
  unfold hilbertSymbol realSign
  split_ifs <;> simp

lemma h12_int_bdd {g : ℝ → ℂ} {μ : Measure ℝ} (hg : Integrable g μ) {b : ℝ → ℂ}
    (hb : AEStronglyMeasurable b μ) {B : ℝ} (hB : ∀ ξ, ‖b ξ‖ ≤ B) :
    Integrable (fun ξ => b ξ * g ξ) μ :=
  Integrable.mono' (hg.norm.const_mul B) (hb.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun ξ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _))

/-- Continuity of `x ↦ ∫ g(ξ) e(xξ) dμ(ξ)` for integrable `g`. -/
lemma h12_cont_int {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ) :
    Continuous (fun x => ∫ ξ, g ξ * character (x * ξ) ∂μ) := by
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖) (fun x => ?_) (fun x => ?_)
    hg.norm (ae_of_all _ fun ξ => ?_)
  · exact hg.aestronglyMeasurable.mul
      (continuous_character.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun ξ => by rw [norm_mul, norm_character, mul_one]
  · exact continuous_const.mul (continuous_character.comp (continuous_id.mul continuous_const))

/-! ### Part (1): the modulated Hilbert maximal operator -/

lemma h12_hilbert_eq (f : SchwartzMap ℝ ℂ) (τ x : ℝ) :
    multiplier1 (hilbertSymbol τ) f x =
      Complex.I * f x - 2 * Complex.I * ∫ ξ in Iic τ, fourier1 f ξ * character (x * ξ) := by
  set g : ℝ → ℂ := fun ξ => fourier1 f ξ * character (x * ξ) with hgdef
  have hg : Integrable g := by
    have := h12_int_bdd (h12_fourier_int f)
      (continuous_character.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (B := 1) (fun ξ => (norm_character (x * ξ)).le)
    simpa [g, mul_comm] using this
  have hae : (fun ξ => hilbertSymbol τ ξ * fourier1 f ξ * character (x * ξ)) =ᵐ[volume]
      fun ξ => Complex.I * g ξ - 2 * Complex.I * (Iio τ).indicator g ξ := by
    have hne : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ τ := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with ξ hξ
    unfold hilbertSymbol realSign
    rcases lt_or_gt_of_ne hξ with h | h
    · have h1 : ¬ (0 < ξ - τ) := by linarith
      have h2 : ξ - τ < 0 := by linarith
      rw [ite_eq_right h1, ite_eq_left h2, indicator_of_mem (show ξ ∈ Iio τ from h)]
      simp only [g]; push_cast; ring
    · have h1 : 0 < ξ - τ := by linarith
      rw [ite_eq_left h1, indicator_of_notMem (show ξ ∉ Iio τ from fun h' => by
        simp at h'; linarith)]
      simp only [g]; push_cast; ring
  show ∫ ξ, hilbertSymbol τ ξ * fourier1 f ξ * character (x * ξ) = _
  rw [integral_congr_ae hae, integral_sub (hg.const_mul _)
    ((hg.indicator measurableSet_Iio).const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Iio, integral_Iic_eq_integral_Iio]
  simp only [g, h12_inversion]

lemma h12_carleson_le (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    carleson1 f x ≤ ‖f x‖ₑ + 2 * oneSidedMaximal f x := by
  refine iSup_le fun τ => ?_
  rw [h12_hilbert_eq]
  set J := ∫ ξ in Iic τ, fourier1 f ξ * character (x * ξ)
  have h1 : ‖Complex.I * f x - 2 * Complex.I * J‖ ≤ ‖f x‖ + 2 * ‖J‖ := by
    refine (norm_sub_le _ _).trans ?_
    simp
  calc ENNReal.ofReal ‖Complex.I * f x - 2 * Complex.I * J‖
      ≤ ENNReal.ofReal (‖f x‖ + 2 * ‖J‖) := ENNReal.ofReal_le_ofReal h1
    _ = ‖f x‖ₑ + 2 * ENNReal.ofReal ‖J‖ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ofReal_norm]; simp
    _ ≤ ‖f x‖ₑ + 2 * oneSidedMaximal f x := by
        gcongr
        exact le_iSup (fun N : ℝ => ENNReal.ofReal
          ‖∫ ξ in Iic N, fourier1 f ξ * character (x * ξ)‖) τ

lemma h12_oneSided_meas (f : SchwartzMap ℝ ℂ) : Measurable (oneSidedMaximal f) := by
  have : LowerSemicontinuous (oneSidedMaximal f) := by
    unfold oneSidedMaximal
    refine lowerSemicontinuous_iSup fun N => Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_ofReal.comp (continuous_norm.comp
      (h12_cont_int ((h12_fourier_int f).integrableOn (s := Iic N))))
  exact this.measurable

lemma h12_part1 (p : ℝ) (hp : 1 < p) : ∃ C > 0, CarlesonBound p C := by
  obtain ⟨C, hC, hH⟩ := carleson_hunt_schwartz_target p hp
  refine ⟨1 + 2 * C, by positivity, fun f => ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : (0 : ℝ) ≤ 1 / p := by positivity
  have hfm : Measurable fun x => ‖f x‖ₑ := f.continuous.measurable.enorm
  have hom := h12_oneSided_meas f
  have hE : eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      f.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have h2 : (∫⁻ x, (2 * oneSidedMaximal f x) ^ p) ^ (1 / p) =
      2 * nonnegativeLpNorm volume p (oneSidedMaximal f) := by
    unfold nonnegativeLpNorm
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)),
      ENNReal.mul_rpow_of_nonneg _ _ hp1, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  unfold nonnegativeLpNorm
  calc (∫⁻ x, carleson1 f x ^ p) ^ (1 / p)
      ≤ (∫⁻ x, ((fun x => ‖f x‖ₑ) + fun x => 2 * oneSidedMaximal f x) x ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (h12_carleson_le f x) hp0.le) hp1
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) + (∫⁻ x, (2 * oneSidedMaximal f x) ^ p) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le hfm.aemeasurable (hom.const_mul 2).aemeasurable hp.le
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume +
          2 * (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) := by
        rw [h2, hE]; gcongr; rw [← hE]; exact hH f
    _ = ENNReal.ofReal (1 + 2 * C) * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        ring

/-! ### Part (2): the kernel estimate -/

lemma h12_dyadic (u : ℝ) :
    ENNReal.ofReal (((1 + |u|)⁻¹) ^ 2) ≤
      ∑' n : ℕ, ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ n) *
        (Icc (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n)).indicator 1 u := by
  have hex : ∃ n : ℕ, |u| ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |u| (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  set n := Nat.find hex with hn
  have hspec : |u| ≤ (2 : ℝ) ^ n := Nat.find_spec hex
  refine le_trans ?_ (ENNReal.le_tsum n)
  rw [indicator_of_mem (show u ∈ Icc (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n) from abs_le.mp hspec),
    Pi.one_apply, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu0 : 0 ≤ |u| := abs_nonneg u
  rcases Nat.eq_zero_or_eq_succ_pred n with h0 | hs
  · rw [h0]
    have : ((1 + |u|)⁻¹) ^ 2 ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      exact inv_le_one_of_one_le₀ (by linarith)
    simp only [pow_zero, mul_one]; linarith
  · set m := n.pred
    have hlt : ¬ |u| ≤ (2 : ℝ) ^ m := Nat.find_min hex (by omega)
    push Not at hlt
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have hb : (1 + |u|)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := inv_anti₀ h2m (by linarith)
    have hq : (((2 : ℝ) ^ m)⁻¹) ^ 2 = (1 / 4 : ℝ) ^ m := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num
    rw [hs, pow_succ]
    calc ((1 + |u|)⁻¹) ^ 2 ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hb 2
      _ = 4 * ((1 / 4 : ℝ) ^ m * (1 / 4)) := by rw [hq]; ring

lemma h12_avg_le (G : ℝ → ℝ≥0∞) (a b x : ℝ) (hab : a < b) (hx : x ∈ Icc a b) :
    ∫⁻ y in Icc a b, G y ≤ ENNReal.ofReal (b - a) * maximalE G x := by
  have h : (∫⁻ y in Icc a b, G y) / ENNReal.ofReal (b - a) ≤ maximalE G x := by
    unfold maximalE
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))
  rw [ENNReal.div_le_iff (by simpa using hab) ENNReal.ofReal_ne_top] at h
  rwa [mul_comm]

lemma h12_kernel (G : ℝ → ℝ≥0∞) (hG : Measurable G) (A s x : ℝ) (hA : 0 ≤ A) (hs : 0 < s)
    (k : ℝ → ℝ≥0∞) (hk : ∀ y, k y ≤ ENNReal.ofReal (A * s⁻¹ * ((1 + |y / s|)⁻¹) ^ 2)) :
    ∫⁻ y, k y * G (x - y) ≤ ENNReal.ofReal (16 * A) * maximalE G x := by
  set c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (A * s⁻¹) * ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ n)
  set I : ℕ → Set ℝ := fun n => Icc (x - (2 : ℝ) ^ n * s) (x + (2 : ℝ) ^ n * s)
  have hpt : ∀ y, k y * G (x - y) ≤ ∑' n, c n * (I n).indicator G (x - y) := by
    intro y
    have hind : ∀ n, (Icc (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n)).indicator 1 (y / s) * G (x - y) =
        (I n).indicator G (x - y) := by
      intro n
      have hiff : y / s ∈ Icc (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n) ↔ x - y ∈ I n := by
        simp only [I, mem_Icc, le_div_iff₀ hs, div_le_iff₀ hs]
        constructor
        · rintro ⟨h1, h2⟩; constructor <;> linarith
        · rintro ⟨h1, h2⟩; constructor <;> linarith
      by_cases h : x - y ∈ I n
      · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (fun h' => h (hiff.mp h')), indicator_of_notMem h, zero_mul]
    calc k y * G (x - y)
        ≤ ENNReal.ofReal (A * s⁻¹) * ENNReal.ofReal (((1 + |y / s|)⁻¹) ^ 2) * G (x - y) := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]; exact hk y
      _ ≤ ENNReal.ofReal (A * s⁻¹) * (∑' n : ℕ, ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ n) *
            (Icc (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n)).indicator 1 (y / s)) * G (x - y) := by
          gcongr; exact h12_dyadic _
      _ = ∑' n, c n * (I n).indicator G (x - y) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun n => ?_
          rw [← hind n]; simp only [c]; ring
  have hmeas : ∀ n, AEMeasurable (fun y => c n * (I n).indicator G (x - y)) := fun n =>
    (((hG.indicator measurableSet_Icc).comp (measurable_const.sub measurable_id)).const_mul
      _).aemeasurable
  have hterm : ∀ n, ∫⁻ y, c n * (I n).indicator G (x - y) ≤
      ENNReal.ofReal (8 * A * (1 / 2 : ℝ) ^ n) * maximalE G x := by
    intro n
    have h2n : (0 : ℝ) < 2 ^ n * s := by positivity
    rw [lintegral_const_mul' _ _ (by simp [c, ENNReal.mul_ne_top]),
      lintegral_sub_left_eq_self (fun z => (I n).indicator G z) x,
      lintegral_indicator measurableSet_Icc]
    calc c n * ∫⁻ z in I n, G z
        ≤ c n * (ENNReal.ofReal (x + 2 ^ n * s - (x - 2 ^ n * s)) * maximalE G x) := by
          gcongr
          exact h12_avg_le G _ _ x (by linarith) ⟨by linarith, by linarith⟩
      _ = ENNReal.ofReal (8 * A * (1 / 2 : ℝ) ^ n) * maximalE G x := by
          simp only [c]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have h4 : (1 / 4 : ℝ) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by
            rw [← mul_pow]; norm_num
          have h1 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
          have h2 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
          calc A * s⁻¹ * (4 * (1 / 4 : ℝ) ^ n) * (x + 2 ^ n * s - (x - 2 ^ n * s))
              = 8 * A * (1 / 2) ^ n * ((1 / 2 : ℝ) ^ n * 2 ^ n) * (s⁻¹ * s) := by
                rw [h4]; ring
            _ = 8 * A * (1 / 2) ^ n := by rw [h1, h2]; ring
  have hsum : ∑' n : ℕ, ENNReal.ofReal (8 * A * (1 / 2 : ℝ) ^ n) = ENNReal.ofReal (16 * A) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_two).mul_left (8 * A)), tsum_mul_left, tsum_geometric_two]
    ring_nf
  calc ∫⁻ y, k y * G (x - y)
      ≤ ∫⁻ y, ∑' n, c n * (I n).indicator G (x - y) := lintegral_mono hpt
    _ = ∑' n, ∫⁻ y, c n * (I n).indicator G (x - y) := lintegral_tsum hmeas
    _ ≤ ∑' n, ENNReal.ofReal (8 * A * (1 / 2 : ℝ) ^ n) * maximalE G x :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (16 * A) * maximalE G x := by rw [ENNReal.tsum_mul_right, hsum]

lemma h12_maximalE_mono {F G : ℝ → ℝ≥0∞} (h : ∀ y, F y ≤ G y) (x : ℝ) :
    maximalE F x ≤ maximalE G x := by
  unfold maximalE
  gcongr with a b _ _
  exact h _

/-! ### Part (2): the convolution identity -/

lemma h12_int_symbol (f : SchwartzMap ℝ ℂ) {m : ℝ → ℂ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ ξ, ‖m ξ‖ ≤ B) (x : ℝ) :
    Integrable (fun ξ => m ξ * fourier1 f ξ * character (x * ξ)) := by
  refine Integrable.mono' ((h12_fourier_int f).norm.const_mul B)
    ((hm.mul (h12_fourier_cont f).measurable).mul
      (continuous_character.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_mul, norm_character, mul_one]
  exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)

lemma h12_kernel_fourier (Φ ψ : ℝ → ℂ)
    (hK1 : ∀ η, ∫ u, ψ u * character (-u * η) = Φ η) (s N ξ : ℝ) (hs : 0 < s) :
    ∫ y, ((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψ (y / s) * character (-y * ξ) =
      Φ (s * (ξ - N)) := by
  have hpt : ∀ y, ((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψ (y / s) * character (-y * ξ) =
      ((s⁻¹ : ℝ) : ℂ) * (fun u => ψ u * character (-u * (s * (ξ - N)))) (y / s) := by
    intro y
    have harg : N * y + -y * ξ = -(y / s) * (s * (ξ - N)) := by
      field_simp; ring
    calc ((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψ (y / s) * character (-y * ξ)
        = ((s⁻¹ : ℝ) : ℂ) * (ψ (y / s) * (character (N * y) * character (-y * ξ))) := by ring
      _ = _ := by rw [character_mul, harg]
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_div
    (fun u => ψ u * character (-u * (s * (ξ - N)))) s, hK1, abs_of_pos hs, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

lemma h12_low_eq (f : SchwartzMap ℝ ℂ) (Φ ψ : ℝ → ℂ) (hψc : Continuous ψ) (hψi : Integrable ψ)
    (hK1 : ∀ η, ∫ u, ψ u * character (-u * η) = Φ η) (s N x : ℝ) (hs : 0 < s) :
    multiplier1 (lowHilbertSymbol Φ s N) f x =
      ∫ y, ((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψ (y / s) *
        multiplier1 (hilbertSymbol N) f (x - y) := by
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
  set m := hilbertSymbol N
  set F : ℝ → ℝ → ℂ := fun y ξ => K y * (m ξ * fourier1 f ξ * character ((x - y) * ξ))
  have hFm : Measurable (Function.uncurry F) := by
    have hc : Continuous (fun p : ℝ × ℝ => character ((x - p.1) * p.2)) :=
      continuous_character.comp (by fun_prop)
    exact (hKc.measurable.comp measurable_fst).mul
      ((((h12_hilbert_meas N).comp measurable_snd).mul
        ((h12_fourier_cont f).measurable.comp measurable_snd)).mul hc.measurable)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine Integrable.mono' (hKi.norm.mul_prod (h12_fourier_int f).norm)
      hFm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, F, norm_mul, norm_character, mul_one]
    have := h12_norm_hilbert N p.2
    have h0 := norm_nonneg (K p.1)
    have h1 := norm_nonneg (fourier1 (⇑f) p.2)
    calc ‖K p.1‖ * (‖m p.2‖ * ‖fourier1 (⇑f) p.2‖)
        ≤ ‖K p.1‖ * (1 * ‖fourier1 (⇑f) p.2‖) := by gcongr
      _ = ‖K p.1‖ * ‖fourier1 (⇑f) p.2‖ := by ring
  symm
  calc ∫ y, K y * multiplier1 m f (x - y)
      = ∫ y, ∫ ξ, F y ξ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [F]
        rw [integral_const_mul]; rfl
    _ = ∫ ξ, ∫ y, F y ξ := integral_integral_swap hF
    _ = ∫ ξ, m ξ * fourier1 f ξ * character (x * ξ) * Φ (s * (ξ - N)) := by
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        have hpt : ∀ y, F y ξ = m ξ * fourier1 f ξ * character (x * ξ) *
            (K y * character (-y * ξ)) := by
          intro y
          simp only [F]
          rw [show (x - y) * ξ = x * ξ + -y * ξ by ring, ← character_mul]; ring
        simp_rw [hpt]
        rw [integral_const_mul, ← h12_kernel_fourier Φ ψ hK1 s N ξ hs]
    _ = multiplier1 (lowHilbertSymbol Φ s N) f x := by
        show _ = ∫ ξ, lowHilbertSymbol Φ s N ξ * fourier1 f ξ * character (x * ξ)
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        simp only [lowHilbertSymbol, m]; ring

lemma h12_high_eq (f : SchwartzMap ℝ ℂ) (Φ : ℝ → ℂ) (hΦc : Continuous Φ) {B : ℝ}
    (hB : ∀ ξ, ‖Φ ξ‖ ≤ B) (s N x : ℝ) :
    multiplier1 (highHilbertSymbol Φ s N) f x =
      multiplier1 (hilbertSymbol N) f x - multiplier1 (lowHilbertSymbol Φ s N) f x := by
  have h1 := h12_int_symbol f (h12_hilbert_meas N) (h12_norm_hilbert N) x
  have hlm : Measurable (lowHilbertSymbol Φ s N) := by
    show Measurable fun ξ => hilbertSymbol N ξ * Φ (s * (ξ - N))
    exact (h12_hilbert_meas N).mul (hΦc.measurable.comp
      (measurable_const.mul (measurable_id.sub_const N)))
  have h2 := h12_int_symbol f hlm (B := 1 * B) (fun ξ => by
    show ‖hilbertSymbol N ξ * Φ (s * (ξ - N))‖ ≤ 1 * B
    rw [norm_mul]
    exact mul_le_mul (h12_norm_hilbert N ξ) (hB _) (norm_nonneg _) zero_le_one) x
  show ∫ ξ, highHilbertSymbol Φ s N ξ * fourier1 f ξ * character (x * ξ) =
    (∫ ξ, hilbertSymbol N ξ * fourier1 f ξ * character (x * ξ)) -
      ∫ ξ, lowHilbertSymbol Φ s N ξ * fourier1 f ξ * character (x * ξ)
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [highHilbertSymbol]; ring

/-- The modulated Hilbert maximal operator `C_H f = sup_N |H^N f|` (`carleson1`,
    multiplier `i sgn(ξ - N)`) is bounded on every `L^p`, `1 < p < ∞`. For fixed smooth
    compactly supported `Φ`, the truncation `i sgn(ξ-N) Φ(s(ξ-N))` is pointwise bounded by
    `C_Φ M(C_H f)` and its complement by `C_H f + C_Φ M(C_H f)`, uniformly in `s > 0`, `N`. -/
theorem carleson_hilbert_and_smooth_truncation :
    (∀ p : ℝ, 1 < p → ∃ C > 0, CarlesonBound p C) ∧
    ∀ Φ : ℝ → ℂ, (∀ r : ℕ, ContDiff ℝ r Φ) → HasCompactSupport Φ →
      ∃ CΦ > 0, ∀ (f : SchwartzMap ℝ ℂ) (s N x : ℝ), 0 < s →
        ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol Φ s N) f x‖ ≤
            ENNReal.ofReal CΦ * maximalE (carleson1 f) x ∧
        ENNReal.ofReal ‖multiplier1 (highHilbertSymbol Φ s N) f x‖ ≤
            carleson1 f x + ENNReal.ofReal CΦ * maximalE (carleson1 f) x := by
  refine ⟨h12_part1, fun Φ hΦ hc => ?_⟩
  have hΦc : Continuous Φ := by simpa using (hΦ 0).continuous
  obtain ⟨B, hB⟩ := hΦc.bounded_above_of_compact_support hc
  set ΦS : SchwartzMap ℝ ℂ := hc.toSchwartzMap (contDiff_infty.mpr hΦ)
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
  set A : ℝ := 2 ^ 2 * (Finset.Iic (2, 0)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) ψS
  have hdec : ∀ u, ‖ψS u‖ ≤ A * ((1 + |u|)⁻¹) ^ 2 := by
    intro u
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0)
      le_rfl le_rfl ψS u
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hpos : 0 < (1 + |u|) ^ 2 := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact h
  have hA : 0 ≤ A := by
    have h0 := hdec 0
    simp only [abs_zero, add_zero, inv_one, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨16 * A + 1, by positivity, fun f s N x hs => ?_⟩
  set H : ℝ → ℂ := fun z => multiplier1 (hilbertSymbol N) f z
  have hHc : Continuous H := by
    have hg : Integrable (fun ξ => hilbertSymbol N ξ * fourier1 f ξ) :=
      h12_int_bdd (h12_fourier_int f) (h12_hilbert_meas N).aestronglyMeasurable
        (h12_norm_hilbert N)
    exact h12_cont_int hg
  have hHle : ∀ z, ‖H z‖ₑ ≤ carleson1 f z := fun z =>
    le_iSup_of_le N (by rw [ofReal_norm])
  have hlow : ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol Φ s N) f x‖ ≤
      ENNReal.ofReal (16 * A + 1) * maximalE (carleson1 f) x := by
    rw [h12_low_eq f Φ ψS ψS.continuous ψS.integrable hK1 s N x hs, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine le_trans (lintegral_mono fun y => (enorm_mul (((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψS (y / s)) (H (x - y))).le) ?_
    refine (h12_kernel (fun z => ‖H z‖ₑ) hHc.measurable.enorm A s x hA hs
      (fun y => ‖((s⁻¹ : ℝ) : ℂ) * character (N * y) * ψS (y / s)‖ₑ) ?_).trans ?_
    · intro y
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_mul, norm_character, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs), mul_one]
      calc s⁻¹ * ‖ψS (y / s)‖ ≤ s⁻¹ * (A * ((1 + |y / s|)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left (hdec _) (by positivity)
        _ = A * s⁻¹ * ((1 + |y / s|)⁻¹) ^ 2 := by ring
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
        (h12_maximalE_mono hHle x)
  refine ⟨hlow, ?_⟩
  rw [h12_high_eq f Φ hΦc hB s N x]
  calc ENNReal.ofReal ‖H x - multiplier1 (lowHilbertSymbol Φ s N) f x‖
      ≤ ENNReal.ofReal (‖H x‖ + ‖multiplier1 (lowHilbertSymbol Φ s N) f x‖) :=
        ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    _ = ‖H x‖ₑ + ENNReal.ofReal ‖multiplier1 (lowHilbertSymbol Φ s N) f x‖ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm]
    _ ≤ carleson1 f x + ENNReal.ofReal (16 * A + 1) * maximalE (carleson1 f) x :=
        add_le_add (hHle x) hlow

/-- Consequence of `carleson_hilbert_and_smooth_truncation`: the `L^p` Carleson bound
    `CarlesonBound p` for every `p > 1` (at `p = 2` it is the hypothesis of
    `quadrant_split_and_l2_maximal`). -/
theorem carleson_bound_holds : ∀ p : ℝ, 1 < p → ∃ C > 0, CarlesonBound p C :=
  carleson_hilbert_and_smooth_truncation.1

end RectangleFourierSum.Internal.Hunt
