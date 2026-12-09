module

public import RectangleFourierSum.Remainder
public import RectangleFourierSum.RoosReuse

@[expose] public section
/-! # Completion of the tree argument

Completion of the tree argument: combining the energy, fiber, packing and remainder
estimates into bounds for the finite model operators. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate NNReal FourierTransform
namespace RectangleFourierSum.Internal
attribute [local instance] Classical.propDecidable

lemma s01_sel {α : Type*} [DecidableEq α] (conf : α → α → Prop) (key : α → ℤ)
    (hrefl : ∀ a, conf a a) (hsymm : ∀ a b, conf a b → conf b a) (W : Finset α) :
    ∃ S ⊆ W, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ conf a b) ∧
      ∀ w ∈ W, ∃ w0 ∈ S, conf w w0 ∧ key w ≤ key w0 := by
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨w0, hw0, hmax⟩ := Finset.exists_max_image W key hne
    set W' := W.filter (fun a ↦ ¬ conf a w0) with hW'
    have hsub : W' ⊂ W := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have : w0 ∈ W' := h ▸ hw0
      simp [hW', hrefl] at this
    obtain ⟨S', hS'W, hS'p, hS'd⟩ := ih W' hsub
    refine ⟨insert w0 S', ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hw0
      · exact Finset.filter_subset _ _ (hS'W ha)
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with h1 | h1 <;> rcases Finset.mem_insert.mp hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · subst h1; have := hS'W h2
        simp only [hW', Finset.mem_filter] at this
        exact fun h ↦ this.2 (hsymm _ _ h)
      · subst h2; have := hS'W h1
        simp only [hW', Finset.mem_filter] at this
        exact this.2
      · exact hS'p a h1 b h2 hab
    · intro w hw
      by_cases hc : conf w w0
      · exact ⟨w0, Finset.mem_insert_self _ _, hc, hmax w hw⟩
      · obtain ⟨w1, hw1, h1, h2⟩ := hS'd w (by simp [hW', hw, hc])
        exact ⟨w1, Finset.mem_insert_of_mem hw1, h1, h2⟩

lemma s01_find_meas (A : ℕ → Set ℝ) (hA : ∀ n, MeasurableSet (A n)) (o : Option ℕ) :
    MeasurableSet {x | (if h : ∃ n, x ∈ A n then some (Nat.find h) else none) = o} := by
  cases o with
  | none =>
    have : {x | (if h : ∃ n, x ∈ A n then some (Nat.find h) else none) = (none : Option ℕ)} =
        (⋃ n, A n)ᶜ := by
      ext x; by_cases h : ∃ n, x ∈ A n <;> simp
    rw [this]; exact (MeasurableSet.iUnion hA).compl
  | some m =>
    have : {x | (if h : ∃ n, x ∈ A n then some (Nat.find h) else none) = some m} =
        A m ∩ ⋂ j ∈ Finset.range m, (A j)ᶜ := by
      ext x
      by_cases h : ∃ n, x ∈ A n
      · simp only [h, dite_true, Option.some.injEq, Nat.find_eq_iff, mem_ofPred_eq,
          mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
      · push Not at h
        simp only [not_exists.mpr h, dite_false, reduceCtorEq, mem_ofPred_eq, false_iff,
          mem_inter_iff, not_and]
        exact fun hm ↦ absurd hm (h m)
    rw [this]
    exact (hA m).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hA j).compl)

lemma s01_fiber_meas {β γ : Type*} [Countable β] (f : ℝ → β)
    (hf : ∀ b, MeasurableSet {x | f x = b}) (g : β → γ) (S : Set γ) :
    MeasurableSet {x | g (f x) ∈ S} := by
  have : {x | g (f x) ∈ S} = ⋃ b, {x | f x = b} ∩ {_x | g b ∈ S} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun b ↦ (hf b).inter (MeasurableSet.const _)

lemma s01_fiber_measurable {β γ : Type*} [Countable β] [MeasurableSpace γ] (f : ℝ → β)
    (hf : ∀ b, MeasurableSet {x | f x = b}) (g : β → γ) : Measurable (fun x ↦ g (f x)) :=
  fun S _ ↦ s01_fiber_meas f hf g S

lemma s01_pi_fiber {ι β : Type*} [Finite ι] (F : ℝ → ι → β)
    (hF : ∀ i b, MeasurableSet {x | F x i = b}) (v : ι → β) :
    MeasurableSet {x | F x = v} := by
  have : {x | F x = v} = ⋂ i, {x | F x i = v i} := by
    ext x; simp [funext_iff]
  rw [this]; exact MeasurableSet.iInter fun i ↦ hF i (v i)

lemma s01_cell_cover (I I0 : Cell) (r : ℕ) (hg : I.grid = I0.grid) (hk : I.k ≤ I0.k)
    (hint : (I.dilate ((2:ℝ)^r) ∩ I0.dilate ((2:ℝ)^r)).Nonempty) :
    ∃ j ∈ Finset.Icc (-(2^r:ℤ)) (2^r), I.set ⊆ (Cell.mk I0.k (I0.index + j) I0.grid).set := by
  set n : ℤ := ⌊I.left / pow2 I0.k - gridSign I0.k * (I0.grid : ℕ) / 3⌋ with hn_def
  have hn : I.left ∈ (Cell.mk I0.k n I0.grid).set :=
    (Cell.mem_set_iff _ _ _ _).mpr ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  set J : Cell := Cell.mk I0.k n I0.grid with hJ
  have hL : 0 < I.length := pow2_pos _
  have hL0 : 0 < I0.length := pow2_pos _
  have hLL : I.length ≤ I0.length := by
    unfold Cell.length pow2; exact zpow_le_zpow_right₀ (by norm_num) hk
  have hleft : I.left ∈ I.set := by
    rw [Cell.set_eq]; exact ⟨le_rfl, by linarith [pow2_pos I.k]⟩
  have hsub : I.set ⊆ J.set := by
    rcases Cell.nested_aux I J hg hk with h | h
    · exact absurd (Set.disjoint_left.mp h hleft) (not_not.mpr hn)
    · exact h
  have hJsub := hsub
  rw [Cell.set_eq, Cell.set_eq, Set.Ico_subset_Ico_iff (by linarith [pow2_pos I.k])] at hJsub
  have hJL : J.length = I0.length := rfl
  have hdiff : J.left - I0.left = I0.length * (n - I0.index) := by
    have := Cell.left_sub_left I0.k n I0.index I0.grid
    simpa [Cell.length] using this
  obtain ⟨y, hy1, hy2⟩ := hint
  simp only [Cell.dilate, Cell.center, mem_Ico] at hy1 hy2
  have ha : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  set a : ℝ := 2^r with ha_def
  have hm : (a-1)*I.length ≤ (a-1)*I0.length := mul_le_mul_of_nonneg_left hLL (by linarith)
  have hIk : pow2 I.k = I.length := rfl
  have hI0k : pow2 J.k = I0.length := rfl
  rw [hIk, hI0k] at hJsub
  have hup : (n - I0.index : ℝ) * I0.length < a * I0.length := by
    nlinarith [hJsub.1, hy1.2, hy2.1]
  have hlo : -a * I0.length < (n - I0.index : ℝ) * I0.length := by
    nlinarith [hJsub.2, hy1.1, hy2.2]
  have h1 : (n - I0.index : ℝ) < a := lt_of_mul_lt_mul_right hup hL0.le
  have h2 : -a < (n - I0.index : ℝ) := lt_of_mul_lt_mul_right hlo hL0.le
  refine ⟨n - I0.index, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    have e : a = ((2^r : ℤ) : ℝ) := by push_cast; rfl
    rw [e] at h1 h2
    constructor
    · have : (-(2^r:ℤ) : ℝ) < ((n - I0.index : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
    · have : ((n - I0.index : ℤ) : ℝ) < ((2^r:ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
  · simpa [hJ] using hsub

abbrev s01W := Cell × Cell × ℕ

@[instance_reducible] def s01Enc : Encodable s01W := Encodable.ofCountable _

def s01Pe : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma s01_Pe_mp : MeasurePreserving s01Pe :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

lemma s01_Pe_apply (p : ℝ × ℝ) : s01Pe p = point p.1 p.2 := rfl

lemma s01_point_meas (x : ℝ) : Measurable (fun y : ℝ ↦ point x y) :=
  s01Pe.measurable.comp measurable_prodMk_left

def s01Fib (G : Set Plane) (x : ℝ) : Set ℝ := {y | point x y ∈ G}

def s01Set (N : Plane → ℝ) (G : Set Plane) (x : ℝ) (I D : Cell) (r : ℕ) : Set ℝ :=
  {y | N (point x y) ∈ D.set} ∩ {y | point x y ∈ G} ∩ I.dilate ((2:ℝ)^r)

def s01Term (N : Plane → ℝ) (G : Set Plane) (x : ℝ) (I D : Cell) (r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(-(5*(r:ℤ)))) * volume (s01Set N G x I D r) /
    ENNReal.ofReal (((2:ℝ)^r) * I.length)

def s01Adm (p Q : Tile) : Prop :=
  p.le Q ∧ Q.I.grid = p.I.grid ∧ Q.coarse.grid = p.coarse.grid ∧ Q.coarse.k = 14-Q.I.k

def s01Mass (N : Plane → ℝ) (G : Set Plane) (x : ℝ) (p : Tile) : ℝ≥0∞ :=
  mass p (fun y ↦ N (point x y)) {y | point x y ∈ G}

lemma s01_mass_eq (N : Plane → ℝ) (G : Set Plane) (x : ℝ) (p : Tile) :
    s01Mass N G x p = ⨆ (Q : Tile) (_ : s01Adm p Q) (r : ℕ), s01Term N G x Q.I Q.coarse r := rfl

section meas
variable {N : Plane → ℝ} {G : Set Plane}

lemma s01_dilate_meas (I : Cell) (a : ℝ) : MeasurableSet (I.dilate a) := measurableSet_Ico

lemma s01_cellset_meas (I : Cell) : MeasurableSet I.set := measurableSet_Ico

lemma s01_set_meas (hN : Measurable N) (hG : MeasurableSet G) (x : ℝ) (I D : Cell) (r : ℕ) :
    MeasurableSet (s01Set N G x I D r) :=
  (((hN.comp (s01_point_meas x)) (s01_cellset_meas D)).inter
    ((s01_point_meas x) hG)).inter (s01_dilate_meas I _)

lemma s01_vol_meas (hN : Measurable N) (hG : MeasurableSet G) (I D : Cell) (r : ℕ) :
    Measurable (fun x ↦ volume (s01Set N G x I D r)) := by
  set E : Set (ℝ × ℝ) := s01Pe ⁻¹' ({z | N z ∈ D.set} ∩ G) ∩ {z | z.2 ∈ I.dilate ((2:ℝ)^r)}
  have hE : MeasurableSet E :=
    (s01Pe.measurable ((hN (s01_cellset_meas D)).inter hG)).inter
      (measurable_snd (s01_dilate_meas I _))
  have heq : ∀ x, s01Set N G x I D r = Prod.mk x ⁻¹' E := by
    intro x; ext y; simp [s01Set, E, s01_Pe_apply, and_assoc]
  simp_rw [heq]
  exact measurable_measure_prodMk_left hE

lemma s01_fib_meas (hG : MeasurableSet G) : Measurable (fun x ↦ volume (s01Fib G x)) := by
  have hE : MeasurableSet (s01Pe ⁻¹' G) := s01Pe.measurable hG
  have heq : ∀ x, s01Fib G x = Prod.mk x ⁻¹' (s01Pe ⁻¹' G) := fun x ↦ rfl
  simp_rw [heq]
  exact measurable_measure_prodMk_left hE

lemma s01_lint (hG : MeasurableSet G) : ∫⁻ x, volume (s01Fib G x) = volume G := by
  have hE : MeasurableSet (s01Pe ⁻¹' G) := s01Pe.measurable hG
  rw [← s01_Pe_mp.measure_preimage hG.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hE]
  rfl

lemma s01_ae_good (hG : MeasurableSet G) (hGf : volume G < ∞) :
    ∀ᵐ x ∂volume, volume (s01Fib G x) < ∞ :=
  ae_lt_top (s01_fib_meas hG) (by rw [s01_lint hG]; exact hGf.ne)

lemma s01_term_meas (hN : Measurable N) (hG : MeasurableSet G) (I D : Cell) (r : ℕ) :
    Measurable (fun x ↦ s01Term N G x I D r) :=
  ((s01_vol_meas hN hG I D r).const_mul _).div_const _

lemma s01_mass_meas (hN : Measurable N) (hG : MeasurableSet G) (p : Tile) :
    Measurable (fun x ↦ s01Mass N G x p) := by
  simp_rw [s01_mass_eq]
  exact Measurable.iSup fun Q ↦ Measurable.iSup fun _ ↦ Measurable.iSup fun r ↦
    s01_term_meas hN hG _ _ r

end meas

def s01thr (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^(-((k+1:ℕ):ℤ)))

def s01top (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^(-(k:ℤ)))

def s01Q (p : Tile) (w : s01W) : Tile := ⟨w.1, w.1, w.2.1, p.band⟩

def s01IsWit (N : Plane → ℝ) (G : Set Plane) (k : ℕ) (x : ℝ) (p : Tile) (w : s01W) : Prop :=
  s01Adm p (s01Q p w) ∧ s01thr k < s01Term N G x w.1 w.2.1 w.2.2

def s01WitN (N : Plane → ℝ) (G : Set Plane) (k : ℕ) (x : ℝ) (p : Tile) (n : ℕ) : Prop :=
  ∃ w, @Encodable.decode s01W s01Enc n = some w ∧ s01IsWit N G k x p w

def s01Def : s01W := (⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0)

def s01Wit (N : Plane → ℝ) (G : Set Plane) (k : ℕ) (x : ℝ) (p : Tile) : s01W :=
  ((if h : ∃ n, x ∈ {x | s01WitN N G k x p n} then some (Nat.find h) else none).bind
    (@Encodable.decode s01W s01Enc)).getD s01Def

lemma s01_wit_spec {N : Plane → ℝ} {G : Set Plane} {k : ℕ} {x : ℝ} {p : Tile}
    (h : ∃ w, s01IsWit N G k x p w) : s01IsWit N G k x p (s01Wit N G k x p) := by
  obtain ⟨w, hw⟩ := h
  have hex : ∃ n, x ∈ {x | s01WitN N G k x p n} :=
    ⟨@Encodable.encode _ s01Enc w, w, @Encodable.encodek _ s01Enc w, hw⟩
  obtain ⟨w', hd, hw'⟩ := Nat.find_spec hex
  unfold s01Wit
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  simp only [Option.bind_some, hd, Option.getD_some]
  exact hw'

lemma s01_exists_wit {N : Plane → ℝ} {G : Set Plane} {k : ℕ} {x : ℝ} {p : Tile}
    (h : s01thr k < s01Mass N G x p) : ∃ w, s01IsWit N G k x p w := by
  rw [s01_mass_eq] at h
  obtain ⟨Q, hQ⟩ := lt_iSup_iff.mp h
  obtain ⟨hadm, hQ⟩ := lt_iSup_iff.mp hQ
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp hQ
  refine ⟨(Q.I, Q.coarse, r), ?_, hr⟩
  obtain ⟨⟨_, hI, hc⟩, h1, h2, h3⟩ := hadm
  exact ⟨⟨rfl, hI, hc⟩, h1, h2, h3⟩

section meas2
variable {N : Plane → ℝ} {G : Set Plane}

lemma s01_isWit_meas (hN : Measurable N) (hG : MeasurableSet G) (k : ℕ) (p : Tile) (w : s01W) :
    MeasurableSet {x | s01IsWit N G k x p w} := by
  unfold s01IsWit
  simp only [ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (s01_term_meas hN hG _ _ _))

lemma s01_witN_meas (hN : Measurable N) (hG : MeasurableSet G) (k : ℕ) (p : Tile) (n : ℕ) :
    MeasurableSet {x | s01WitN N G k x p n} := by
  unfold s01WitN
  cases h : @Encodable.decode s01W s01Enc n with
  | none => simp
  | some w => simpa using s01_isWit_meas hN hG k p w

lemma s01_wit_meas (hN : Measurable N) (hG : MeasurableSet G) (k : ℕ) (p : Tile) (s : s01W) :
    MeasurableSet {x | s01Wit N G k x p = s} :=
  s01_fiber_meas (fun x ↦ if h : ∃ n, x ∈ {x | s01WitN N G k x p n} then some (Nat.find h) else none)
    (s01_find_meas _ (fun n ↦ s01_witN_meas hN hG k p n))
    (fun o ↦ (o.bind (@Encodable.decode s01W s01Enc)).getD s01Def) {s}

def s01Layer (P : Finset Tile) (N : Plane → ℝ) (G : Set Plane) (k : ℕ) (x : ℝ) : Finset Tile :=
  if volume (s01Fib G x) < ∞ then
    P.filter (fun p ↦ s01thr k < s01Mass N G x p ∧ s01Mass N G x p ≤ s01top k) else ∅

lemma s01_mem_layer {P : Finset Tile} {k : ℕ} {x : ℝ} {p : Tile} :
    p ∈ s01Layer P N G k x ↔ volume (s01Fib G x) < ∞ ∧ p ∈ P ∧
      s01thr k < s01Mass N G x p ∧ s01Mass N G x p ≤ s01top k := by
  unfold s01Layer; split_ifs with h <;> simp [h]

lemma s01_layer_meas (hN : Measurable N) (hG : MeasurableSet G) (P : Finset Tile) (k : ℕ)
    (p : Tile) : MeasurableSet {x | p ∈ s01Layer P N G k x} := by
  simp only [s01_mem_layer, ofPred_and]
  exact (measurableSet_lt (s01_fib_meas hG) measurable_const).inter ((MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const (s01_mass_meas hN hG p)).inter
      (measurableSet_le (s01_mass_meas hN hG p) measurable_const)))

def s01F (P : Finset Tile) (N : Plane → ℝ) (G : Set Plane) (k : ℕ) (x : ℝ) :
    ↥P → Bool × s01W :=
  fun p ↦ (decide (p.1 ∈ s01Layer P N G k x), s01Wit N G k x p.1)

lemma s01_F_meas (hN : Measurable N) (hG : MeasurableSet G) (P : Finset Tile) (k : ℕ)
    (v : ↥P → Bool × s01W) : MeasurableSet {x | s01F P N G k x = v} := by
  apply s01_pi_fiber
  intro p b
  have : {x | s01F P N G k x p = b} =
      {x | decide (p.1 ∈ s01Layer P N G k x) = b.1} ∩ {x | s01Wit N G k x p.1 = b.2} := by
    ext x; simp [s01F, Prod.ext_iff]
  rw [this]
  refine MeasurableSet.inter ?_ (s01_wit_meas hN hG k p.1 b.2)
  cases b.1
  · have e : {x | decide (p.1 ∈ s01Layer P N G k x) = false} = {x | p.1 ∈ s01Layer P N G k x}ᶜ := by
      ext; simp
    rw [e]; exact (s01_layer_meas hN hG P k p.1).compl
  · have e : {x | decide (p.1 ∈ s01Layer P N G k x) = true} = {x | p.1 ∈ s01Layer P N G k x} := by
      ext; simp
    rw [e]; exact s01_layer_meas hN hG P k p.1

end meas2

def s01WofF (P : Finset Tile) (v : ↥P → Bool × s01W) : Finset s01W :=
  (P.attach.filter (fun p ↦ (v p).1 = true)).image (fun p ↦ (v p).2)

lemma s01_mem_W {P : Finset Tile} {N : Plane → ℝ} {G : Set Plane} {k : ℕ} {x : ℝ} {w : s01W} :
    w ∈ s01WofF P (s01F P N G k x) ↔ ∃ p ∈ s01Layer P N G k x, s01Wit N G k x p = w := by
  simp only [s01WofF, s01F, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    decide_eq_true_eq, Subtype.exists]
  constructor
  · rintro ⟨p, -, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (s01_mem_layer.mp hp).2.1, hp, rfl⟩

def s01Conf (w w' : s01W) : Prop :=
  w.2.2 = w'.2.2 ∧ (w.1.dilate ((2:ℝ)^w.2.2) ∩ w'.1.dilate ((2:ℝ)^w'.2.2)).Nonempty ∧
    (w.2.1.set ∩ w'.2.1.set).Nonempty

lemma s01_center_mem (D : Cell) : D.center ∈ D.set := by
  rw [Cell.set_eq]; unfold Cell.center Cell.length
  constructor <;> linarith [pow2_pos D.k]

lemma s01_center_mem_dilate (D : Cell) (a : ℝ) (ha : 0 < a) : D.center ∈ D.dilate a := by
  unfold Cell.dilate
  have : 0 < a * D.length / 2 := by unfold Cell.length; have := pow2_pos D.k; positivity
  constructor <;> linarith

lemma s01_conf_refl (w : s01W) : s01Conf w w :=
  ⟨rfl, ⟨w.1.center, s01_center_mem_dilate _ _ (by positivity),
    s01_center_mem_dilate _ _ (by positivity)⟩, ⟨w.2.1.center, s01_center_mem _, s01_center_mem _⟩⟩

lemma s01_conf_symm (w w' : s01W) (h : s01Conf w w') : s01Conf w' w :=
  ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2.1, by rw [Set.inter_comm]; exact h.2.2⟩

def s01Sel (W : Finset s01W) : Finset s01W :=
  Classical.choose (s01_sel s01Conf (fun w ↦ w.1.k) s01_conf_refl s01_conf_symm W)

lemma s01_sel_spec (W : Finset s01W) :
    s01Sel W ⊆ W ∧ (∀ a ∈ s01Sel W, ∀ b ∈ s01Sel W, a ≠ b → ¬ s01Conf a b) ∧
      ∀ w ∈ W, ∃ w0 ∈ s01Sel W, s01Conf w w0 ∧ w.1.k ≤ w0.1.k :=
  Classical.choose_spec (s01_sel s01Conf (fun w ↦ w.1.k) s01_conf_refl s01_conf_symm W)

def s01MkTop (P : Finset Tile) (w0 : s01W) (j : ℤ) : Top × Finset Tile :=
  (⟨⟨w0.1.k, w0.1.index + j, w0.1.grid⟩, w0.2.1.center⟩,
    P.filter (fun p ↦ p.I.set ⊆ (Cell.mk w0.1.k (w0.1.index + j) w0.1.grid).set ∧
      w0.2.1.center ∈ p.coarse.set))

def s01Tops (P : Finset Tile) (W : Finset s01W) : List (Top × Finset Tile) :=
  ((s01Sel W).sigma (fun w0 ↦ Finset.Icc (-(2^w0.2.2:ℤ)) (2^w0.2.2))).toList.map
    (fun wj ↦ s01MkTop P wj.1 wj.2)

lemma s01_cost_eq (P : Finset Tile) (W : Finset s01W) :
    coverCost (s01Tops P W) = ∑ w0 ∈ s01Sel W, (2*2^w0.2.2+1) * w0.1.length := by
  unfold coverCost s01Tops
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun w0 _ ↦ ?_
  simp only [Function.comp, s01MkTop, Cell.length, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  congr 1
  have : (2^w0.2.2 + 1 - -(2^w0.2.2) : ℤ) = 2*2^w0.2.2+1 := by ring
  rw [this, show (2*2^w0.2.2+1 : ℤ) = ((2*2^w0.2.2+1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast; ring

lemma s01_treeCover {P : Finset Tile} {N : Plane → ℝ} {G : Set Plane} {k : ℕ} {r0 s0 : Fin 3}
    (hrs : ∀ p ∈ P, p.I.grid = r0 ∧ p.coarse.grid = s0 ∧ p.band = 0) (x : ℝ) :
    TreeCover (s01Layer P N G k x) (s01Tops P (s01WofF P (s01F P N G k x))) := by
  constructor
  · intro t ht
    simp only [s01Tops, List.mem_map] at ht
    obtain ⟨wj, -, rfl⟩ := ht
    intro p hp
    simp only [s01MkTop, Finset.mem_filter] at hp
    exact ⟨hp.2.1, hp.2.2⟩
  · intro p hp
    set W := s01WofF P (s01F P N G k x)
    have hpl := s01_mem_layer.mp hp
    have hpW : s01Wit N G k x p ∈ W := s01_mem_W.mpr ⟨p, hp, rfl⟩
    have hwit := s01_wit_spec (s01_exists_wit hpl.2.2.1)
    obtain ⟨hSW, -, hdom⟩ := s01_sel_spec W
    obtain ⟨w0, hw0S, hconf, hkey⟩ := hdom _ hpW
    obtain ⟨p0, hp0, hw0eq⟩ := s01_mem_W.mp (hSW hw0S)
    have hp0l := s01_mem_layer.mp hp0
    have hwit0 := s01_wit_spec (s01_exists_wit hp0l.2.2.1)
    rw [hw0eq] at hwit0
    set w := s01Wit N G k x p with hw
    obtain ⟨⟨-, hIp, hcp⟩, hg1, hg2, hg3⟩ := hwit.1
    obtain ⟨⟨-, -, -⟩, hg1', hg2', hg3'⟩ := hwit0.1
    simp only [s01Q] at hIp hcp hg1 hg2 hg3 hg1' hg2' hg3'
    have hp' := hrs p hpl.2.1
    have hp0' := hrs p0 hp0l.2.1
    obtain ⟨hr, hdil, hcoar⟩ := hconf
    have hgrid : w.1.grid = w0.1.grid := by rw [hg1, hg1', hp'.1, hp0'.1]
    rw [hr] at hdil
    obtain ⟨j, hj, hJ⟩ := s01_cell_cover w.1 w0.1 w0.2.2 hgrid hkey hdil
    have hcsub : w0.2.1.set ⊆ w.2.1.set := by
      rcases Cell.nested_aux w0.2.1 w.2.1 (by rw [hg2, hg2', hp'.2.1, hp0'.2.1]) (by omega)
        with h | h
      · obtain ⟨z, hz1, hz2⟩ := hcoar
        exact absurd h (Set.not_disjoint_iff.mpr ⟨z, hz2, hz1⟩)
      · exact h
    refine ⟨s01MkTop P w0 j, ?_, ?_⟩
    · simp only [s01Tops, List.mem_map, Finset.mem_toList, Finset.mem_sigma]
      exact ⟨⟨w0, j⟩, ⟨hw0S, hj⟩, rfl⟩
    · simp only [s01MkTop, Finset.mem_filter]
      exact ⟨hpl.2.1, hIp.trans hJ, hcp (hcsub (s01_center_mem _))⟩

lemma s01_geom (r : ℕ) : (2:ℝ)^(-(5*(r:ℤ))) = (1/32:ℝ)^r := by
  rw [zpow_neg, show (5*(r:ℤ)) = ((5*r : ℕ):ℤ) by push_cast; ring, zpow_natCast, pow_mul]
  rw [one_div, inv_pow]; norm_num

lemma s01_cost_one {N : Plane → ℝ} {G : Set Plane} {k : ℕ} {x : ℝ} {I D : Cell} {r : ℕ}
    (hfin : volume (s01Set N G x I D r) < ∞) (h : s01thr k < s01Term N G x I D r) :
    (2*2^r+1) * I.length ≤
      6 * 2^k * ((2:ℝ)^(-(5*(r:ℤ))) * (volume (s01Set N G x I D r)).toReal) := by
  set V := (volume (s01Set N G x I D r)).toReal
  have hL : 0 < I.length := pow2_pos _
  have hd : 0 < (2:ℝ)^r * I.length := by positivity
  have hb : 0 < (2:ℝ)^(-(5*(r:ℤ))) := by positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  unfold s01Term s01thr at h
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_div_of_pos hd] at h
  have h2 := ((ENNReal.ofReal_lt_ofReal_iff').mp h).1
  rw [lt_div_iff₀ hd] at h2
  have ha : (2:ℝ)^(-((k+1:ℕ):ℤ)) * 2^(k+1) = 1 := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have h3 : (2:ℝ)^r * I.length ≤ 2^(k+1) * ((2:ℝ)^(-(5*(r:ℤ))) * V) := by
    have hk : (0:ℝ) < 2^(k+1) := by positivity
    calc (2:ℝ)^r * I.length = 2^(k+1) * ((2:ℝ)^(-((k+1:ℕ):ℤ)) * ((2:ℝ)^r * I.length)) := by
          rw [← mul_assoc, mul_comm ((2:ℝ)^(k+1)), ha, one_mul]
      _ ≤ 2^(k+1) * ((2:ℝ)^(-(5*(r:ℤ))) * V) := by gcongr
  have h1 : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  calc (2*2^r+1) * I.length ≤ 3 * ((2:ℝ)^r * I.length) := by nlinarith
    _ ≤ 3 * (2^(k+1) * ((2:ℝ)^(-(5*(r:ℤ))) * V)) := by gcongr
    _ = 6 * 2^k * ((2:ℝ)^(-(5*(r:ℤ))) * V) := by ring

lemma s01_cost_le {P : Finset Tile} {N : Plane → ℝ} {G : Set Plane} {k : ℕ} {x : ℝ}
    (hN : Measurable N) (hG : MeasurableSet G) (hx : volume (s01Fib G x) < ∞) :
    coverCost (s01Tops P (s01WofF P (s01F P N G k x))) ≤
      7 * 2^k * (volume (s01Fib G x)).toReal := by
  set W := s01WofF P (s01F P N G k x)
  set S := s01Sel W
  obtain ⟨hSW, hpair, -⟩ := s01_sel_spec W
  set f : s01W → ℝ := fun w ↦ (2:ℝ)^(-(5*(w.2.2:ℤ))) *
    (volume (s01Set N G x w.1 w.2.1 w.2.2)).toReal with hf
  have hsub : ∀ w : s01W, s01Set N G x w.1 w.2.1 w.2.2 ⊆ s01Fib G x :=
    fun w y hy ↦ hy.1.2
  have hfin : ∀ w : s01W, volume (s01Set N G x w.1 w.2.1 w.2.2) < ∞ :=
    fun w ↦ (measure_mono (hsub w)).trans_lt hx
  have hone : ∀ w0 ∈ S, (2*2^w0.2.2+1) * w0.1.length ≤ 6 * 2^k * f w0 := by
    intro w0 hw0
    obtain ⟨p0, hp0, hw0eq⟩ := s01_mem_W.mp (hSW hw0)
    have hwit0 := s01_wit_spec (s01_exists_wit (s01_mem_layer.mp hp0).2.2.1)
    rw [hw0eq] at hwit0
    exact s01_cost_one (hfin w0) hwit0.2
  set R := S.image (fun w ↦ w.2.2)
  have hinner : ∀ r ∈ R, ∑ w ∈ S with w.2.2 = r, f w ≤
      (2:ℝ)^(-(5*(r:ℤ))) * (volume (s01Fib G x)).toReal := by
    intro r _
    have e : ∑ w ∈ S with w.2.2 = r, f w = (2:ℝ)^(-(5*(r:ℤ))) *
        ∑ w ∈ S with w.2.2 = r, (volume (s01Set N G x w.1 w.2.1 w.2.2)).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [hf]; rw [(Finset.mem_filter.mp hw).2]
    rw [e]
    gcongr
    rw [← ENNReal.toReal_sum (fun w _ ↦ (hfin w).ne)]
    refine ENNReal.toReal_mono hx.ne ?_
    rw [← measure_biUnion_finset]
    · exact measure_mono (Set.iUnion₂_subset fun w _ ↦ hsub w)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      rw [Function.onFun, Set.disjoint_left]
      intro y hya hyb
      apply hpair a ha.1 b hb.1 hab
      refine ⟨ha.2.trans hb.2.symm, ⟨y, hya.2, hyb.2⟩, ⟨_, hya.1.1, hyb.1.1⟩⟩
    · exact fun w _ ↦ s01_set_meas hN hG x _ _ _
  have hgeom : ∑ r ∈ R, (2:ℝ)^(-(5*(r:ℤ))) ≤ 32/31 := by
    simp_rw [s01_geom]
    have hs : Summable (fun r : ℕ ↦ (1/32:ℝ)^r) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ∑ r ∈ R, (1/32:ℝ)^r ≤ ∑' r : ℕ, (1/32:ℝ)^r :=
          hs.sum_le_tsum R (fun _ _ ↦ by positivity)
      _ = 32/31 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hGx : 0 ≤ (volume (s01Fib G x)).toReal := ENNReal.toReal_nonneg
  rw [s01_cost_eq]
  calc ∑ w0 ∈ S, (2*2^w0.2.2+1) * w0.1.length ≤ ∑ w0 ∈ S, 6 * 2^k * f w0 :=
        Finset.sum_le_sum hone
    _ = 6 * 2^k * ∑ r ∈ R, ∑ w ∈ S with w.2.2 = r, f w := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to
          (fun w hw ↦ Finset.mem_image_of_mem _ hw)]
    _ ≤ 6 * 2^k * ∑ r ∈ R, (2:ℝ)^(-(5*(r:ℤ))) * (volume (s01Fib G x)).toReal := by
        gcongr with r hr; exact hinner r hr
    _ = 6 * 2^k * ((∑ r ∈ R, (2:ℝ)^(-(5*(r:ℤ)))) * (volume (s01Fib G x)).toReal) := by
        rw [Finset.sum_mul]
    _ ≤ 6 * 2^k * ((32/31) * (volume (s01Fib G x)).toReal) := by gcongr
    _ ≤ 7 * 2^k * (volume (s01Fib G x)).toReal := by
        have : (0:ℝ) ≤ 2^k := by positivity
        nlinarith

lemma s01_cost_nonneg (P : Finset Tile) (W : Finset s01W) : 0 ≤ coverCost (s01Tops P W) := by
  rw [s01_cost_eq]
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (by positivity) (pow2_pos _).le

lemma s01_mass_le_one (N : Plane → ℝ) (G : Set Plane) (x : ℝ) (p : Tile) :
    s01Mass N G x p ≤ 1 := by
  rw [s01_mass_eq]
  refine iSup_le fun Q ↦ iSup_le fun _ ↦ iSup_le fun r ↦ ?_
  unfold s01Term
  have hd : 0 < (2:ℝ)^r * Q.I.length := mul_pos (by positivity) (pow2_pos _)
  have hV : volume (s01Set N G x Q.I Q.coarse r) ≤ ENNReal.ofReal ((2:ℝ)^r * Q.I.length) := by
    refine (measure_mono Set.inter_subset_right).trans (le_of_eq ?_)
    rw [Cell.dilate, Real.volume_Ico]; congr 1; ring
  have hb : ENNReal.ofReal ((2:ℝ)^(-(5*(r:ℤ)))) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  calc ENNReal.ofReal ((2:ℝ)^(-(5*(r:ℤ)))) * volume (s01Set N G x Q.I Q.coarse r) /
        ENNReal.ofReal ((2:ℝ)^r * Q.I.length)
      ≤ 1 * ENNReal.ofReal ((2:ℝ)^r * Q.I.length) / ENNReal.ofReal ((2:ℝ)^r * Q.I.length) :=
        ENNReal.div_le_div_right (mul_le_mul' hb hV) _
    _ = 1 := by
        rw [one_mul, ENNReal.div_self (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top]

lemma s01_exists_level {m : ℝ≥0∞} (hpos : 0 < m) (hle : m ≤ 1) :
    ∃ k, s01thr k < m ∧ m ≤ s01top k := by
  have hex : ∃ n, s01thr n < m := by
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt hpos.ne'
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    unfold s01thr
    rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, pow_succ]
    exact ENNReal.inv_le_inv.mpr (le_mul_of_one_le_right' (by norm_num))
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | j
  · simpa [s01top] using hle
  · have := Nat.find_min hex (show j < Nat.find hex by omega)
    push Not at this
    exact this

lemma s01_top_le_thr {j k : ℕ} (h : j < k) : s01top k ≤ s01thr j :=
  ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega))

def modeCoeff (η : ℤ → ℝ → ℂ) (φ : Tile → SchwartzMap ℝ ℂ)
    (f : Plane → ℂ) (n : ℤ) (τ : ℝ) (p : Tile) (x : ℝ) : ℂ :=
  coeff (fun y ↦ horizontalMultiplier (fun ξ ↦ η n (p.I.length*(ξ-τ))) f (point x y)) (φ p)
lemma o03_point0 (x y : ℝ) : (point x y) 0 = x := by simp [point]

lemma o03_point1 (x y : ℝ) : (point x y) 1 = y := by simp [point]

lemma o03_point_eq (u y : ℝ) : point u y = u • point 1 0 + y • point 0 1 := by
  ext i; fin_cases i <;> simp [point]

lemma o03_point_cont : Continuous (fun z : ℝ × ℝ ↦ point z.1 z.2) := by
  have : (fun z : ℝ × ℝ ↦ point z.1 z.2) = fun z ↦ z.1 • point 1 0 + z.2 • point 0 1 :=
    funext fun z ↦ o03_point_eq _ _
  rw [this]; fun_prop

lemma o03_abs_le_norm (u y : ℝ) : u ^ 2 ≤ ‖point u y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, o03_point0, o03_point1]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg y]

lemma o03_slice_decay (h : SchwartzMap Plane ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ y u : ℝ, ‖h (point u y)‖ ≤ C * (1 + u ^ 2)⁻¹ := by
  set S0 := SchwartzMap.seminorm ℝ 0 0 h
  set S2 := SchwartzMap.seminorm ℝ 2 0 h
  have hS0 : 0 ≤ S0 := apply_nonneg _ _
  have hS2 : 0 ≤ S2 := apply_nonneg _ _
  refine ⟨S0 + S2, by positivity, fun y u ↦ ?_⟩
  have h0 := SchwartzMap.norm_le_seminorm ℝ h (point u y)
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ h 2 (point u y)
  have hu := o03_abs_le_norm u y
  have hn := norm_nonneg (h (point u y))
  rw [le_mul_inv_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hu hn]

lemma o03_slice_hasDeriv (h : SchwartzMap Plane ℂ) (y u : ℝ) :
    HasDerivAt (fun v ↦ h (point v y)) (LineDeriv.lineDerivOp (point 1 0) h (point u y)) u := by
  have haff : HasDerivAt (fun v : ℝ ↦ v • point 1 0 + y • point 0 1) ((1:ℝ) • point 1 0) u :=
    ((hasDerivAt_id u).smul_const (point 1 0)).add_const _
  have hg : HasDerivAt (fun v ↦ point v y) (point 1 0) u := by
    have e : (fun v ↦ point v y) = fun v : ℝ ↦ v • point 1 0 + y • point 0 1 :=
      funext fun v ↦ o03_point_eq _ _
    rw [e]; simpa using haff
  exact (h.hasFDerivAt (point u y)).comp_hasDerivAt u hg

lemma o03_slice_deriv (h : SchwartzMap Plane ℂ) (y : ℝ) :
    deriv (fun v ↦ h (point v y)) = fun u ↦ LineDeriv.lineDerivOp (point 1 0) h (point u y) := by
  funext u; exact (o03_slice_hasDeriv h y u).deriv

lemma o03_slice_cont (h : SchwartzMap Plane ℂ) (y : ℝ) : Continuous (fun v ↦ h (point v y)) :=
  h.continuous.comp (o03_point_cont.comp (by fun_prop : Continuous fun v : ℝ ↦ (v, y)))

lemma o03_slice_int (h : SchwartzMap Plane ℂ) (y : ℝ) : Integrable (fun v ↦ h (point v y)) := by
  obtain ⟨C, hC, hb⟩ := o03_slice_decay h
  exact (integrable_inv_one_add_sq.const_mul C).mono' (o03_slice_cont h y).aestronglyMeasurable
    (Eventually.of_forall (fun u ↦ hb y u))

lemma o03_slice_L1 (h : SchwartzMap Plane ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ y, ∫ v, ‖h (point v y)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := o03_slice_decay h
  refine ⟨C * Real.pi, by positivity, fun y ↦ ?_⟩
  calc ∫ v, ‖h (point v y)‖ ≤ ∫ v, C * (1 + v ^ 2)⁻¹ :=
        integral_mono (o03_slice_int h y).norm (integrable_inv_one_add_sq.const_mul C) (fun u ↦ hb y u)
    _ = C * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

lemma o03_fourier1_le (G : ℝ → ℂ) (ξ : ℝ) : ‖fourier1 G ξ‖ ≤ ∫ v, ‖G v‖ := by
  unfold fourier1
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext v; rw [norm_mul, norm_character, mul_one]

lemma o03_fourier_bound (h : SchwartzMap Plane ℂ) :
    ∃ B, 0 ≤ B ∧ ∀ y ξ : ℝ, ‖fourier1 (fun v ↦ h (point v y)) ξ‖ ≤ B * (1 + ξ ^ 2)⁻¹ := by
  set h1 := LineDeriv.lineDerivOp (point 1 0) h
  set h2 := LineDeriv.lineDerivOp (point 1 0) h1
  obtain ⟨C0, hC0, hb0⟩ := o03_slice_L1 h
  obtain ⟨C2, hC2, hb2⟩ := o03_slice_L1 h2
  refine ⟨C0 + C2, by positivity, fun y ξ ↦ ?_⟩
  set F := fun v ↦ h (point v y)
  set F1 := fun v ↦ h1 (point v y)
  set F2 := fun v ↦ h2 (point v y)
  have hd1 : deriv F = F1 := o03_slice_deriv h y
  have hd2 : deriv F1 = F2 := o03_slice_deriv h1 y
  have e1 := Real.fourier_deriv (o03_slice_int h y)
    (fun u ↦ (o03_slice_hasDeriv h y u).differentiableAt) (by rw [hd1]; exact o03_slice_int h1 y)
  have e2 := Real.fourier_deriv (o03_slice_int h1 y)
    (fun u ↦ (o03_slice_hasDeriv h1 y u).differentiableAt) (by rw [hd2]; exact o03_slice_int h2 y)
  rw [hd1] at e1
  rw [hd2] at e2
  have key : 𝓕 F2 ξ = ((2 * Real.pi * Complex.I * ξ) * (2 * Real.pi * Complex.I * ξ)) * 𝓕 F ξ := by
    rw [e2]; simp only [smul_eq_mul]; rw [e1]; simp only [smul_eq_mul]; ring
  have nF : ‖𝓕 F ξ‖ ≤ C0 := by rw [← l03_fourier1_eq]; exact (o03_fourier1_le _ _).trans (hb0 y)
  have nF2 : ‖𝓕 F2 ξ‖ ≤ C2 := by rw [← l03_fourier1_eq]; exact (o03_fourier1_le _ _).trans (hb2 y)
  have hnorm : ‖𝓕 F2 ξ‖ = (4 * Real.pi ^ 2) * ξ ^ 2 * ‖𝓕 F ξ‖ := by
    rw [key, norm_mul, norm_mul]
    have : ‖2 * (Real.pi:ℂ) * Complex.I * ξ‖ = 2 * Real.pi * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
    rw [this]
    have h3 := sq_abs ξ
    calc 2 * Real.pi * |ξ| * (2 * Real.pi * |ξ|) * ‖𝓕 F ξ‖ = 4 * Real.pi ^ 2 * |ξ| ^ 2 * ‖𝓕 F ξ‖ := by ring
      _ = _ := by rw [h3]
  have hpi : (1:ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  rw [l03_fourier1_eq, le_mul_inv_iff₀ (by positivity)]
  have hn := norm_nonneg (𝓕 F ξ)
  have : ξ ^ 2 * ‖𝓕 F ξ‖ ≤ C2 := by
    calc ξ ^ 2 * ‖𝓕 F ξ‖ ≤ (4 * Real.pi ^ 2) * ξ ^ 2 * ‖𝓕 F ξ‖ := by
          have := mul_nonneg (sq_nonneg ξ) hn
          nlinarith
      _ ≤ C2 := hnorm ▸ nF2
  nlinarith

lemma o03_G_cont (h : SchwartzMap Plane ℂ) :
    Continuous (fun z : ℝ × ℝ ↦ fourier1 (fun v ↦ h (point v z.1)) z.2) := by
  obtain ⟨C, hC, hb⟩ := o03_slice_decay h
  unfold fourier1
  refine continuous_of_dominated (bound := fun v ↦ C * (1 + v ^ 2)⁻¹) (fun z ↦ ?_) (fun z ↦ ?_)
    (integrable_inv_one_add_sq.const_mul C) (Eventually.of_forall fun v ↦ ?_)
  · exact ((o03_slice_cont h z.1).mul (continuous_character.comp
      (by fun_prop : Continuous fun v : ℝ ↦ -v * z.2))).aestronglyMeasurable
  · exact Eventually.of_forall fun v ↦ by rw [norm_mul, norm_character, mul_one]; exact hb _ _
  · exact (h.continuous.comp (o03_point_cont.comp
      (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (v, z.1)))).mul
      (continuous_character.comp (by fun_prop : Continuous fun z : ℝ × ℝ ↦ -v * z.2))

/-! ### Linearity and dominated convergence of the multiplier coefficient -/

lemma o03_hm_eq (m : ℝ → ℂ) (f : SchwartzMap Plane ℂ) (x y : ℝ) :
    horizontalMultiplier m f (point x y) =
      ∫ ξ, m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ) := by
  simp only [horizontalMultiplier, multiplier1, inverse1, o03_point0, o03_point1]

lemma o03_inner_int (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (M : ℝ)
    (hM : ∀ ξ, ‖m ξ‖ ≤ M) (x y : ℝ) :
    Integrable (fun ξ ↦ m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ)) := by
  obtain ⟨B, hB, hFb⟩ := o03_fourier_bound f
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (integrable_inv_one_add_sq.const_mul (M * B)).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · exact (hm.aestronglyMeasurable.mul ((o03_G_cont f).comp
      (by fun_prop : Continuous fun ξ : ℝ ↦ (y, ξ))).aestronglyMeasurable).mul
      (continuous_character.comp (by fun_prop : Continuous fun ξ : ℝ ↦ x * ξ)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_character, mul_one, mul_assoc]
    exact mul_le_mul (hM ξ) (hFb y ξ) (norm_nonneg _) hM0

lemma o03_inner_meas (f : SchwartzMap Plane ℂ) (m : ℝ → ℂ) (hm : Measurable m) (x : ℝ) :
    AEStronglyMeasurable
      (fun y ↦ ∫ ξ, m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ)) := by
  have hs : StronglyMeasurable (fun z : ℝ × ℝ ↦
      m z.2 * fourier1 (fun v ↦ f (point v z.1)) z.2 * character (x * z.2)) :=
    (((hm.comp measurable_snd).mul (o03_G_cont f).measurable).mul
      (continuous_character.comp (by fun_prop : Continuous fun z : ℝ × ℝ ↦ x * z.2)).measurable).stronglyMeasurable
  exact (hs.integral_prod_right' (ν := volume)).aestronglyMeasurable

lemma o03_inner_bound (f : SchwartzMap Plane ℂ) : ∃ D, 0 ≤ D ∧
    ∀ (m : ℝ → ℂ), Measurable m → ∀ M, (∀ ξ, ‖m ξ‖ ≤ M) → ∀ x y : ℝ,
    ‖∫ ξ, m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ)‖ ≤ M * D := by
  obtain ⟨B, hB, hFb⟩ := o03_fourier_bound f
  refine ⟨B * Real.pi, by positivity, fun m hm M hM x y ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ ξ, ‖m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ)‖
      ≤ ∫ ξ, M * B * (1 + ξ ^ 2)⁻¹ := by
        refine integral_mono (o03_inner_int f m hm M hM x y).norm
          (integrable_inv_one_add_sq.const_mul (M * B)) (fun ξ ↦ ?_)
        simp only
        rw [norm_mul, norm_mul, norm_character, mul_one, mul_assoc]
        exact mul_le_mul (hM ξ) (hFb y ξ) (norm_nonneg _) hM0
    _ = M * (B * Real.pi) := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

lemma o03_conj_int (φ0 : SchwartzMap ℝ ℂ) : Integrable (fun y ↦ conj (φ0 y)) := by
  refine (φ0.integrable (μ := volume)).norm.mono'
    (Complex.continuous_conj.comp φ0.continuous).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  simp

lemma o03_outer_int (f : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ) (m : ℝ → ℂ)
    (hm : Measurable m) (M : ℝ) (hM : ∀ ξ, ‖m ξ‖ ≤ M) (x : ℝ) :
    Integrable (fun y ↦ horizontalMultiplier m f (point x y) * conj (φ0 y)) := by
  obtain ⟨D, hD, hb⟩ := o03_inner_bound f
  simp_rw [o03_hm_eq]
  exact (o03_conj_int φ0).bdd_mul (o03_inner_meas f m hm x)
    (Eventually.of_forall fun y ↦ hb m hm M hM x y)

lemma o03_K_sub (f : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ) (m1 m2 : ℝ → ℂ)
    (hm1 : Measurable m1) (hm2 : Measurable m2) (M1 M2 : ℝ)
    (hM1 : ∀ ξ, ‖m1 ξ‖ ≤ M1) (hM2 : ∀ ξ, ‖m2 ξ‖ ≤ M2) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier (fun ξ ↦ m1 ξ - m2 ξ) f (point x y)) φ0 =
      coeff (fun y ↦ horizontalMultiplier m1 f (point x y)) φ0 -
        coeff (fun y ↦ horizontalMultiplier m2 f (point x y)) φ0 := by
  unfold coeff
  rw [← integral_sub (o03_outer_int f φ0 m1 hm1 M1 hM1 x) (o03_outer_int f φ0 m2 hm2 M2 hM2 x)]
  congr 1; funext y
  beta_reduce
  simp only [o03_hm_eq]
  rw [← sub_mul,
    ← integral_sub (o03_inner_int f m1 hm1 M1 hM1 x y) (o03_inner_int f m2 hm2 M2 hM2 x y)]
  congr 2; funext ξ; ring

lemma o03_K_smul (f : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ) (c : ℂ) (m : ℝ → ℂ) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier (fun ξ ↦ c * m ξ) f (point x y)) φ0 =
      c * coeff (fun y ↦ horizontalMultiplier m f (point x y)) φ0 := by
  unfold coeff
  rw [← integral_const_mul]
  congr 1; funext y
  beta_reduce
  rw [o03_hm_eq, o03_hm_eq]
  have : (∫ ξ, c * m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ)) =
      c * ∫ ξ, m ξ * fourier1 (fun v ↦ f (point v y)) ξ * character (x * ξ) := by
    rw [← integral_const_mul]; congr 1; funext ξ; ring
  rw [this]; ring

lemma o03_K_hasSum (f : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ) (mn : ℤ → ℝ → ℂ)
    (m : ℝ → ℂ) (hmn : ∀ n, Measurable (mn n)) (w : ℤ → ℝ) (hw : Summable w)
    (hb : ∀ n ξ, ‖mn n ξ‖ ≤ w n) (hs : ∀ ξ, HasSum (fun n ↦ mn n ξ) (m ξ)) (x : ℝ) :
    HasSum (fun n ↦ coeff (fun y ↦ horizontalMultiplier (mn n) f (point x y)) φ0)
      (coeff (fun y ↦ horizontalMultiplier m f (point x y)) φ0) := by
  obtain ⟨B, hB, hFb⟩ := o03_fourier_bound f
  obtain ⟨D, hD, hDb⟩ := o03_inner_bound f
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ (norm_nonneg _).trans (hb n 0)
  unfold coeff
  simp_rw [o03_hm_eq]
  refine hasSum_integral_of_dominated_convergence (bound := fun n y ↦ w n * D * ‖φ0 y‖)
    (fun n ↦ (o03_inner_meas f (mn n) (hmn n) x).mul (o03_conj_int φ0).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_) ?_
    (Eventually.of_forall fun y ↦ ?_)
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hDb (mn n) (hmn n) (w n) (hb n) x y) (norm_nonneg _)
  · simpa [mul_assoc] using hw.mul_right (D * ‖φ0 y‖)
  · simp_rw [tsum_mul_right]
    exact (φ0.integrable (μ := volume)).norm.const_mul _
  · refine HasSum.mul_right _ ?_
    refine hasSum_integral_of_dominated_convergence
      (bound := fun n ξ ↦ w n * (B * (1 + ξ ^ 2)⁻¹))
      (fun n ↦ (o03_inner_int f (mn n) (hmn n) (w n) (hb n) x y).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun ξ ↦ ?_) (Eventually.of_forall fun ξ ↦ ?_) ?_
      (Eventually.of_forall fun ξ ↦ ?_)
    · rw [norm_mul, norm_mul, norm_character, mul_one]
      exact mul_le_mul (hb n ξ) (hFb y ξ) (norm_nonneg _) (hw0 n)
    · exact hw.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrable_inv_one_add_sq.const_mul B).const_mul _
    · exact ((hs ξ).mul_right _).mul_right _

lemma o03_summable_nat (k : ℕ) (hk : 1 < k) :
    Summable (fun n : ℕ ↦ (((n:ℝ) + 1) ^ k)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hk)
  refine h.congr fun n ↦ ?_
  simp

lemma o03_summable_int2 : Summable (fun n : ℤ ↦ (1+|n|:ℝ) ^ (-2:ℤ)) := by
  apply Summable.of_nat_of_neg
  · refine (o03_summable_nat 2 (by norm_num)).congr fun n ↦ ?_
    simp [zpow_neg, add_comm]
  · refine (o03_summable_nat 2 (by norm_num)).congr fun n ↦ ?_
    simp [zpow_neg, add_comm]

lemma o03_summable_int (s : ℤ) (hs : s ≤ -2) : Summable (fun n : ℤ ↦ (1+|n|:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) o03_summable_int2
  exact zpow_le_zpow_right₀ (by linarith [(by positivity : (0:ℝ) ≤ ((|n|:ℤ):ℝ))]) hs

/-! ### Symbols -/

lemma o03_realSign_meas : Measurable realSign := by
  unfold realSign
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma o03_hilb_meas (τ : ℝ) : Measurable (hilbertSymbol τ) := by
  unfold hilbertSymbol
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    (o03_realSign_meas.comp (measurable_id.sub_const τ)))

lemma o03_hilb_le (τ ξ : ℝ) : ‖hilbertSymbol τ ξ‖ ≤ 1 := by
  unfold hilbertSymbol realSign
  rw [norm_mul, Complex.norm_I, one_mul]
  split_ifs <;> simp

lemma o03_low_meas (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (s τ : ℝ) :
    Measurable (lowHilbertSymbol Φ s τ) := by
  unfold lowHilbertSymbol
  exact (o03_hilb_meas τ).mul (hΦ.comp (by fun_prop : Continuous fun ξ : ℝ ↦ s * (ξ - τ))).measurable

lemma o03_low_le (Φ : ℝ → ℂ) (CΦ : ℝ) (hC : ∀ u, ‖Φ u‖ ≤ CΦ) (s τ ξ : ℝ) :
    ‖lowHilbertSymbol Φ s τ ξ‖ ≤ CΦ := by
  unfold lowHilbertSymbol
  rw [norm_mul]
  calc ‖hilbertSymbol τ ξ‖ * ‖Φ (s * (ξ - τ))‖ ≤ 1 * CΦ :=
        mul_le_mul (o03_hilb_le τ ξ) (hC _) (norm_nonneg _) zero_le_one
    _ = CΦ := one_mul _

lemma o03_high_meas (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (s τ : ℝ) :
    Measurable (highHilbertSymbol Φ s τ) :=
  (o03_hilb_meas τ).sub (o03_low_meas Φ hΦ s τ)

lemma o03_high_le (Φ : ℝ → ℂ) (CΦ : ℝ) (hC : ∀ u, ‖Φ u‖ ≤ CΦ) (s τ ξ : ℝ) :
    ‖highHilbertSymbol Φ s τ ξ‖ ≤ 1 + CΦ :=
  (norm_sub_le _ _).trans (add_le_add (o03_hilb_le τ ξ) (o03_low_le Φ CΦ hC s τ ξ))

lemma o03_F1 (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (CΦ : ℝ) (hC : ∀ u, ‖Φ u‖ ≤ CΦ)
    (φ : Tile → SchwartzMap ℝ ℂ) (f : SchwartzMap Plane ℂ) (τ : ℝ) (p : Tile) (x : ℝ) :
    coeff (fun y ↦ horizontalMultiplier (highHilbertSymbol Φ p.I.length τ) f (point x y)) (φ p) =
      untruncatedCoeff φ f τ p x - remainderCoeff Φ φ f τ p x := by
  have e : highHilbertSymbol Φ p.I.length τ =
      fun ξ ↦ hilbertSymbol τ ξ - lowHilbertSymbol Φ p.I.length τ ξ := rfl
  rw [e, o03_K_sub f (φ p) _ _ (o03_hilb_meas τ) (o03_low_meas Φ hΦ _ τ) 1 CΦ (o03_hilb_le τ)
    (o03_low_le Φ CΦ hC _ τ) x]
  rfl

lemma o03_char_zero : character 0 = 1 := by unfold character; simp

/-! ### Energy bookkeeping -/

lemma o03_top_single {P : Finset Tile} {q : Top} {b : Tile → ℂ} {e : ℝ}
    (hE : TopEnergyBound P q b e) (he : 0 ≤ e) (hT : IsTree P q) {p : Tile} (hp : p ∈ P) :
    ‖b p‖ ≤ e * Real.sqrt p.I.length := by
  have h := hE p.I (hT p hp).1
  have hs : ‖b p‖ ^ 2 ≤ ∑ p' ∈ P.filter (fun p' ↦ p'.I.set ⊆ p.I.set), ‖b p'‖ ^ 2 :=
    Finset.single_le_sum (f := fun p' ↦ ‖b p'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_filter.2 ⟨hp, subset_refl _⟩)
  have hl : 0 ≤ p.I.length := (pow2_pos _).le
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt hl]
  linarith

lemma o03_top_sum {P : Finset Tile} {q : Top} {b : Tile → ℂ} {e : ℝ}
    (hE : TopEnergyBound P q b e) (hT : IsTree P q) :
    ∑ p ∈ P, ‖b p‖ ^ 2 ≤ e ^ 2 * q.I.length := by
  have h := hE q.I (subset_refl _)
  rwa [Finset.filter_true_of_mem (fun p hp ↦ (hT p hp).1)] at h

lemma o03_minkowski (S : Finset Tile) (a b : Tile → ℝ) (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (ha : ∑ p ∈ S, a p ^ 2 ≤ A ^ 2 * L) (hb : ∑ p ∈ S, b p ^ 2 ≤ B ^ 2 * L) :
    ∑ p ∈ S, (a p + b p) ^ 2 ≤ (A + B) ^ 2 * L := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt S a b
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL
  have h1 : Real.sqrt (∑ p ∈ S, a p ^ 2) ≤ A * Real.sqrt L := by
    rw [show A * Real.sqrt L = Real.sqrt (A ^ 2 * L) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]]
    exact Real.sqrt_le_sqrt ha
  have h2 : Real.sqrt (∑ p ∈ S, b p ^ 2) ≤ B * Real.sqrt L := by
    rw [show B * Real.sqrt L = Real.sqrt (B ^ 2 * L) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]]
    exact Real.sqrt_le_sqrt hb
  have h3 : Real.sqrt (∑ p ∈ S, a p ^ 2) * Real.sqrt (∑ p ∈ S, b p ^ 2) ≤
      (A * Real.sqrt L) * (B * Real.sqrt L) :=
    mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  have hexp : ∑ p ∈ S, (a p + b p) ^ 2 =
      ∑ p ∈ S, a p ^ 2 + 2 * ∑ p ∈ S, a p * b p + ∑ p ∈ S, b p ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hexp]
  have : (A * Real.sqrt L) * (B * Real.sqrt L) = A * B * L := by
    rw [show (A * Real.sqrt L) * (B * Real.sqrt L) = A * B * (Real.sqrt L * Real.sqrt L) by ring, hsq]
  nlinarith

lemma s03_shell_real (t : ℝ) (ht : 0 ≤ t) (m : ℕ) (hm : t ≤ 2^m) (hmin : ∀ j < m, ¬ t ≤ 2^j) :
    ((1+t)^40)⁻¹ ≤ (2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m := by
  rcases m with _ | j
  · simp only [pow_zero, mul_one]
    have : (1:ℝ) ≤ (1+t)^40 := one_le_pow₀ (by linarith)
    calc ((1+t)^40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ 2^40 := by norm_num
  · have hj : (2:ℝ)^j < t := lt_of_not_ge (hmin j (Nat.lt_succ_self j))
    have hpos : (0:ℝ) < 2^j := by positivity
    have e : (2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^(j+1) = (((2:ℝ)^j)^40)⁻¹ := by
      rw [inv_pow, show ((2:ℝ)^40)^(j+1) = 2^40 * ((2:ℝ)^j)^40 by
        rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf]
      field_simp
    rw [e]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le (by linarith) 40)

lemma s03_shell_pt (c ρ y : ℝ) (hρ : 0 < ρ) :
    ENNReal.ofReal (((1+|y-c|/ρ)^40)⁻¹) ≤ ∑' m : ℕ, ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) *
      (Icc (c - 2^m*ρ) (c + 2^m*ρ)).indicator 1 y := by
  set t := |y-c|/ρ
  have ht : 0 ≤ t := by positivity
  have hex : ∃ m : ℕ, t ≤ 2^m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
    exact ⟨m, hm.le⟩
  refine le_trans ?_ (ENNReal.le_tsum (Nat.find hex))
  have hm := Nat.find_spec hex
  have hy : y ∈ Icc (c - 2^(Nat.find hex)*ρ) (c + 2^(Nat.find hex)*ρ) := by
    have : |y - c| ≤ 2^(Nat.find hex) * ρ := by
      have := (div_le_iff₀ hρ).mp hm; linarith
    rw [abs_le] at this
    constructor <;> linarith
  rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
  exact ENNReal.ofReal_le_ofReal (s03_shell_real t ht _ hm (fun j hj ↦ Nat.find_min hex hj))

lemma s03_shell (W : ℝ → ℝ≥0∞) (hW : Measurable W) (c ρ : ℝ) (hρ : 0 < ρ) :
    ∫⁻ y, W y * ENNReal.ofReal (((1+|y-c|/ρ)^40)⁻¹) ≤
      ∑' m : ℕ, ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) *
        ∫⁻ y in Icc (c - 2^m*ρ) (c + 2^m*ρ), W y := by
  calc ∫⁻ y, W y * ENNReal.ofReal (((1+|y-c|/ρ)^40)⁻¹)
      ≤ ∫⁻ y, ∑' m : ℕ, W y * (ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) *
          (Icc (c - 2^m*ρ) (c + 2^m*ρ)).indicator 1 y) := by
        refine lintegral_mono fun y ↦ ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (s03_shell_pt c ρ y hρ) _
    _ = ∑' m : ℕ, ∫⁻ y, W y * (ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) *
          (Icc (c - 2^m*ρ) (c + 2^m*ρ)).indicator 1 y) := by
        refine lintegral_tsum fun m ↦ ?_
        exact (hW.mul (measurable_const.mul (measurable_const.indicator measurableSet_Icc))).aemeasurable
    _ = _ := by
        congr 1; funext m
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_const_mul _ (hW.indicator measurableSet_Icc)]
        congr 1; funext y
        by_cases hy : y ∈ Icc (c - 2^m*ρ) (c + 2^m*ρ)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one, mul_comm]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

lemma s03_max_le (f : ℝ → ℂ) (z a b : ℝ) (hab : a < b) (hz : z ∈ Icc a b) :
    ∫⁻ y in Icc a b, ENNReal.ofReal ‖f y‖ ≤ maximal1 f z * ENNReal.ofReal (b - a) := by
  have h : (∫⁻ y in Icc a b, ENNReal.ofReal ‖f y‖) / ENNReal.ofReal (b-a) ≤ maximal1 f z := by
    unfold maximal1
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hz le_rfl)))
  rwa [ENNReal.div_le_iff (by simpa using hab) ENNReal.ofReal_ne_top] at h

lemma s03_coef_lint (W : ℝ → ℝ≥0∞) (hW : Measurable W) (c ρ L M z : ℝ) (hρ : 0 < ρ)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hzc : |z - c| ≤ L)
    (hmax : ∀ a b, a < b → z ∈ Icc a b → ∫⁻ y in Icc a b, W y ≤ ENNReal.ofReal (M * (b - a))) :
    ∫⁻ y, W y * ENNReal.ofReal (((1+|y-c|/ρ)^40)⁻¹) ≤ ENNReal.ofReal (2^42 * M * (ρ + L)) := by
  refine (s03_shell W hW c ρ hρ).trans ?_
  set q : ℝ := ((2:ℝ)^39)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq]; apply inv_lt_one_of_one_lt₀; norm_num
  have hterm : ∀ m : ℕ, ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) *
      ∫⁻ y in Icc (c - 2^m*ρ) (c + 2^m*ρ), W y ≤ ENNReal.ofReal (2^41 * M * (ρ + L) * q^m) := by
    intro m
    have hR : (0:ℝ) < 2^m * ρ := by positivity
    set a := min (c - 2^m*ρ) z
    set b := max (c + 2^m*ρ) z
    have hab : a < b := by
      have : c - 2^m*ρ < c + 2^m*ρ := by linarith
      exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le this (le_max_left _ _))
    have hz : z ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    have hsub : Icc (c - 2^m*ρ) (c + 2^m*ρ) ⊆ Icc a b :=
      Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    have hlen : b - a ≤ 2 * 2^m * ρ + 2 * L := by
      rw [abs_le] at hzc
      have h1 : b ≤ c + 2^m*ρ + L := max_le (by linarith) (by linarith)
      have h2 : c - 2^m*ρ - L ≤ a := le_min (by linarith) (by linarith)
      linarith
    calc ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) * ∫⁻ y in Icc (c - 2^m*ρ) (c + 2^m*ρ), W y
        ≤ ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) * ENNReal.ofReal (M * (2 * 2^m * ρ + 2 * L)) := by
          gcongr
          calc ∫⁻ y in Icc (c - 2^m*ρ) (c + 2^m*ρ), W y ≤ ∫⁻ y in Icc a b, W y :=
                lintegral_mono_set hsub
            _ ≤ ENNReal.ofReal (M * (b - a)) := hmax a b hab hz
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
      _ = ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m * (M * (2 * 2^m * ρ + 2 * L))) := by
          exact (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (2^41 * M * (ρ + L) * q^m) := by
          apply ENNReal.ofReal_le_ofReal
          have e1 : (2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m * 2^m = 2^40 * q^m := by
            rw [hq, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
            field_simp
            rw [← pow_add]; congr 1; ring
          have e2 : (((2:ℝ)^40)⁻¹)^m ≤ q^m := by
            apply pow_le_pow_left₀ (by positivity)
            rw [hq]; apply inv_anti₀ (by positivity); norm_num
          have hqm : 0 ≤ q^m := pow_nonneg hq0 m
          have hpm : 0 ≤ (((2:ℝ)^40)⁻¹)^m := by positivity
          calc (2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m * (M * (2 * 2^m * ρ + 2 * L))
              = 2 * M * ρ * ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m * 2^m) +
                  2 * M * L * (2^40 * (((2:ℝ)^40)⁻¹)^m) := by ring
            _ ≤ 2 * M * ρ * (2^40 * q^m) + 2 * M * L * (2^40 * q^m) := by
                rw [e1]; gcongr
            _ = 2^41 * M * (ρ + L) * q^m := by ring
  calc ∑' m : ℕ, ENNReal.ofReal ((2:ℝ)^40 * (((2:ℝ)^40)⁻¹)^m) *
        ∫⁻ y in Icc (c - 2^m*ρ) (c + 2^m*ρ), W y
      ≤ ∑' m : ℕ, ENNReal.ofReal (2^41 * M * (ρ + L) * q^m) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m : ℕ, 2^41 * M * (ρ + L) * q^m) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _)).symm
    _ ≤ ENNReal.ofReal (2^42 * M * (ρ + L)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        have h2 : (1 - q)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          rw [hq]
          have : ((2:ℝ)^39)⁻¹ ≤ 1/2 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num
          linarith
        have : 0 ≤ 2^41 * M * (ρ + L) := by positivity
        calc 2^41 * M * (ρ + L) * (1 - q)⁻¹ ≤ 2^41 * M * (ρ + L) * 2 := by gcongr
          _ = 2^42 * M * (ρ + L) := by ring

lemma s03_decay {A : ℝ} {I : Cell} {ξ : ℝ} {φ : ℝ → ℂ} (h : Adapted1 A I ξ φ) (y : ℝ) :
    ‖φ y‖ ≤ A * I.length^(-(1/2:ℝ)) * ((1 + |y - I.center|/I.length)^40)⁻¹ := by
  have := h 0 (by norm_num) y
  simp only [iteratedDeriv_zero, modulation, norm_mul, character, Complex.norm_exp_ofReal_mul_I,
    one_mul, CharP.cast_eq_zero, sub_zero] at this
  exact this

lemma s03_alg (s L d : ℝ) (hs : 0 < s) (hsL : s ≤ L) (hLd : L ≤ d) :
    L / s * ((1 + d/s)^40)⁻¹ ≤ 2^40 * (s/L)^39 * ((1 + d/L)^40)⁻¹ := by
  have hL : 0 < L := hs.trans_le hsL
  have hd : 0 < d := hL.trans_le hLd
  have h1 : ((1 + d/s)^40)⁻¹ ≤ ((d/s)^40)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 40)
  have h2 : ((2*d/L)^40)⁻¹ ≤ ((1 + d/L)^40)⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : 1 ≤ d/L := (one_le_div hL).mpr hLd
    linarith [show 2*d/L = 2*(d/L) by ring]
  calc L / s * ((1 + d/s)^40)⁻¹ ≤ L / s * ((d/s)^40)⁻¹ := by gcongr
    _ = 2^40 * (s/L)^39 * ((2*d/L)^40)⁻¹ := by
        field_simp
    _ ≤ 2^40 * (s/L)^39 * ((1 + d/L)^40)⁻¹ := by gcongr

lemma s03_point0 (a b : ℝ) : (point a b) 0 = a := by simp [point]

lemma s03_point1 (a b : ℝ) : (point a b) 1 = b := by simp [point]

def s03J (U' : Set ℝ) (I : Cell) : Set ℝ := connectedComponentIn U' I.left

def s03L (U' : Set ℝ) (I : Cell) : ℝ := (volume (s03J U' I)).toReal

lemma s03_left_mem (I : Cell) : I.left ∈ I.set := by
  rw [Cell.set_eq]; exact ⟨le_rfl, by linarith [pow2_pos I.k]⟩

lemma s03_center_mem (D : Cell) : D.center ∈ D.set := by
  rw [Cell.set_eq]; unfold Cell.center Cell.length
  constructor <;> linarith [pow2_pos D.k]

lemma s03_center_mem_dilate (D : Cell) (a : ℝ) (ha : 0 < a) : D.center ∈ D.dilate a := by
  unfold Cell.dilate
  have : 0 < a * D.length / 2 := by unfold Cell.length; have := pow2_pos D.k; positivity
  constructor <;> linarith

section comp
variable {U' : Set ℝ} {I : Cell}

lemma s03_I_sub (hI : I.set ⊆ U') : I.set ⊆ s03J U' I :=
  (by rw [Cell.set_eq]; exact isPreconnected_Ico : IsPreconnected I.set).subset_connectedComponentIn
    (s03_left_mem I) hI

lemma s03_J_sub : s03J U' I ⊆ U' := connectedComponentIn_subset _ _

lemma s03_J_ord : (s03J U' I).OrdConnected := isPreconnected_connectedComponentIn.ordConnected

lemma s03_J_eq (hI : I.set ⊆ U') {y : ℝ} (hy : y ∈ I.set) :
    s03J U' I = connectedComponentIn U' y := connectedComponentIn_eq (s03_I_sub hI hy)

lemma s03_J_fin (hf : volume U' < ∞) : volume (s03J U' I) ≠ ∞ :=
  ((measure_mono s03_J_sub).trans_lt hf).ne

lemma s03_J_dist (hf : volume U' < ∞) {a b : ℝ} (ha : a ∈ s03J U' I) (hb : b ∈ s03J U' I) :
    |a - b| ≤ s03L U' I := by
  have hsub : uIcc a b ⊆ s03J U' I := s03_J_ord.uIcc_subset ha hb
  have := measure_mono (μ := volume) hsub
  rw [Real.volume_interval] at this
  rw [s03L, abs_sub_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal (s03_J_fin hf)).mp this

lemma s03_len_le (hf : volume U' < ∞) (hI : I.set ⊆ U') : I.length ≤ s03L U' I := by
  have := measure_mono (μ := volume) (s03_I_sub hI)
  rw [Cell.set_eq, Real.volume_Ico, add_sub_cancel_left] at this
  exact (ENNReal.ofReal_le_iff_le_toReal (s03_J_fin hf)).mp this

lemma s03_L_pos (hf : volume U' < ∞) (hI : I.set ⊆ U') : 0 < s03L U' I :=
  (pow2_pos I.k).trans_le (s03_len_le hf hI)

lemma s03_endpoint (hU : IsOpen U') (hf : volume U' < ∞) (hI : I.set ⊆ U') :
    ∃ z ∉ U', ∀ a ∈ s03J U' I, |z - a| ≤ s03L U' I := by
  set J := s03J U' I with hJ
  have hl : I.left ∈ J := s03_I_sub hI (s03_left_mem I)
  have hne : J.Nonempty := ⟨I.left, hl⟩
  have hbdd : BddAbove J := ⟨I.left + s03L U' I, fun a ha ↦ by
    have := s03_J_dist hf ha hl; rw [abs_le] at this; linarith⟩
  set z := sSup J
  have hle : ∀ a ∈ J, a ≤ z := fun a ha ↦ le_csSup hbdd ha
  refine ⟨z, ?_, ?_⟩
  · intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨b, hbJ, hb⟩ := exists_lt_of_lt_csSup hne (show z - ε < z by linarith)
    have hbz := hle b hbJ
    have hbball : b ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hS : IsPreconnected (J ∪ Metric.ball z ε) :=
      IsPreconnected.union b hbJ hbball isPreconnected_connectedComponentIn
        (convex_ball z ε).isPreconnected
    have hSU : J ∪ Metric.ball z ε ⊆ U' := union_subset s03_J_sub hball
    have hsub := hS.subset_connectedComponentIn (Or.inl hl) hSU
    have hz2 : z + ε/2 ∈ J := hsub (Or.inr (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith))
    linarith [hle _ hz2]
  · intro a ha
    rw [abs_of_nonneg (by linarith [hle a ha])]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨b, hbJ, hb⟩ := exists_lt_of_lt_csSup hne (show z - ε < z by linarith)
    have := s03_J_dist hf hbJ ha; rw [abs_le] at this; linarith

lemma s03_far (hf : volume U' < ∞) (hI : I.set ⊆ U') (x1 : ℝ)
    (hM : maximal1 (fun y ↦ if y ∈ U' then (1:ℂ) else 0) x1 ≤ 1/10) :
    8 * s03L U' I ≤ |x1 - I.center| := by
  by_contra hcon
  push Not at hcon
  set L := s03L U' I
  set c := I.center
  have hc : c ∈ s03J U' I := s03_I_sub hI (s03_center_mem I)
  have hL := s03_L_pos hf hI
  set a := min x1 c - L
  set b := max x1 c + L
  have hab : a < b := by
    have := min_le_max (a := x1) (b := c); simp only [a, b]; linarith
  have hx1 : x1 ∈ Icc a b := ⟨by simp only [a]; linarith [min_le_left x1 c],
    by simp only [b]; linarith [le_max_left x1 c]⟩
  have hJsub : s03J U' I ⊆ Icc a b := by
    intro j hj
    have := s03_J_dist hf hj hc
    rw [abs_le] at this
    exact ⟨by simp only [a]; linarith [min_le_right x1 c], by simp only [b]; linarith [le_max_right x1 c]⟩
  have hlen : b - a = |x1 - c| + 2 * L := by
    simp only [a, b]
    rcases le_total x1 c with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have h1 := s03_max_le (fun y ↦ if y ∈ U' then (1:ℂ) else 0) x1 a b hab hx1
  have h2 : ENNReal.ofReal L ≤ ∫⁻ y in Icc a b, ENNReal.ofReal ‖(if y ∈ U' then (1:ℂ) else 0)‖ := by
    calc ENNReal.ofReal L = volume (s03J U' I) := ENNReal.ofReal_toReal (s03_J_fin hf)
      _ = ∫⁻ y in Icc a b, (s03J U' I).indicator 1 y := by
          rw [lintegral_indicator_one s03_J_ord.measurableSet, Measure.restrict_apply
            s03_J_ord.measurableSet, inter_eq_left.mpr hJsub]
      _ ≤ _ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ s03J U' I
          · rw [indicator_of_mem hy, ite_eq_left (s03_J_sub hy)]; simp
          · rw [indicator_of_notMem hy]; exact zero_le
  have h3 : maximal1 (fun y ↦ if y ∈ U' then (1:ℂ) else 0) x1 * ENNReal.ofReal (b - a) ≤
      ENNReal.ofReal ((b - a)/10) := by
    calc _ ≤ (1/10 : ℝ≥0∞) * ENNReal.ofReal (b - a) := by gcongr
      _ = ENNReal.ofReal ((b - a)/10) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), one_div, ENNReal.div_eq_inv_mul]; simp
  have h4 := (h2.trans h1).trans h3
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h4
  linarith

end comp

lemma s03_cell_eq (I J : Cell) (hk : I.k = J.k) (hg : I.grid = J.grid) (x : ℝ)
    (hI : x ∈ I.set) (hJ : x ∈ J.set) : I = J := by
  obtain ⟨k, n, r⟩ := I
  obtain ⟨k', n', r'⟩ := J
  simp only at hk hg
  subst hk hg
  rw [Cell.index_unique k r x n n' hI hJ]

lemma s03_K_int (κ c L : ℝ) (hκ : 0 ≤ κ) (hL : 0 < L) :
    ∫⁻ x1, ENNReal.ofReal (κ * ((1 + |x1 - c|/L)^40)⁻¹) ≤ ENNReal.ofReal (2^42 * κ * L) := by
  have h := s03_coef_lint (fun _ ↦ 1) measurable_const c L 0 1 c hL le_rfl zero_le_one
    (by simp) (fun a b hab _ ↦ by
      rw [setLIntegral_const, Real.volume_Icc, one_mul, one_mul])
  simp only [one_mul, add_zero, mul_one] at h
  calc ∫⁻ x1, ENNReal.ofReal (κ * ((1 + |x1 - c|/L)^40)⁻¹)
      = ENNReal.ofReal κ * ∫⁻ x1, ENNReal.ofReal (((1 + |x1 - c|/L)^40)⁻¹) := by
        simp_rw [ENNReal.ofReal_mul hκ]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal κ * ENNReal.ofReal (2^42 * L) := by gcongr
    _ = ENNReal.ofReal (2^42 * κ * L) := by
        rw [← ENNReal.ofReal_mul hκ]; ring_nf

lemma s03_cells_sum {U' : Set ℝ} (hU : IsOpen U') (hf : volume U' < ∞) (cells : Finset Cell)
    (r0 : Fin 3) (hg : ∀ I ∈ cells, I.grid = r0) (hsub : ∀ I ∈ cells, I.set ⊆ U') :
    ∑ I ∈ cells, I.length * (I.length / s03L U' I)^38 ≤ 2 * (volume U').toReal := by
  have hpt : ∀ y, ∑ I ∈ cells, (I.set).indicator
      (fun _ ↦ ENNReal.ofReal ((I.length / s03L U' I)^38)) y ≤ U'.indicator (fun _ ↦ 2) y := by
    intro y
    by_cases hy : y ∈ U'
    · rw [indicator_of_mem hy]
      set Ly := (volume (connectedComponentIn U' y)).toReal
      set Cy := cells.filter (fun I ↦ y ∈ I.set)
      have hLy : ∀ I ∈ Cy, s03L U' I = Ly := by
        intro I hI
        rw [Finset.mem_filter] at hI
        rw [s03L, s03_J_eq (hsub I hI.1) hI.2]
      have e : ∑ I ∈ cells, (I.set).indicator
          (fun _ ↦ ENNReal.ofReal ((I.length / s03L U' I)^38)) y =
          ∑ I ∈ Cy, ENNReal.ofReal ((I.length / Ly)^38) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        by_cases hyI : y ∈ I.set
        · rw [indicator_of_mem hyI, ite_eq_left hyI, hLy I (Finset.mem_filter.mpr ⟨hI, hyI⟩)]
        · rw [indicator_of_notMem hyI, ite_eq_right hyI]
      rw [e, ← ENNReal.ofReal_sum_of_nonneg (fun I _ ↦ by positivity)]
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      apply ENNReal.ofReal_le_ofReal
      rcases Cy.eq_empty_or_nonempty with he | ⟨I0, hI0⟩
      · rw [he, Finset.sum_empty]; norm_num
      have hLpos : 0 < Ly := by
        rw [← hLy I0 hI0]
        exact s03_L_pos hf (hsub I0 (Finset.mem_filter.mp hI0).1)
      have hle : ∀ I ∈ Cy, I.length ≤ Ly := by
        intro I hI
        rw [← hLy I hI]; exact s03_len_le hf (hsub I (Finset.mem_filter.mp hI).1)
      calc ∑ I ∈ Cy, (I.length / Ly)^38 ≤ ∑ I ∈ Cy, I.length / Ly := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have h0 : 0 ≤ I.length / Ly := div_nonneg (pow2_pos _).le hLpos.le
            have h1 : I.length / Ly ≤ 1 := (div_le_one hLpos).mpr (hle I hI)
            exact pow_le_of_le_one h0 h1 (by norm_num)
        _ = ∑ k ∈ Cy.image (fun I ↦ I.k), pow2 k / Ly := by
            rw [Finset.sum_image]
            · rfl
            · intro I hI I' hI' hk
              rw [Finset.coe_filter] at hI hI'
              exact s03_cell_eq I I' hk (by rw [hg I hI.1, hg I' hI'.1]) y hI.2 hI'.2
        _ ≤ 2 := by
            apply sum_pow2_div_le _ Ly hLpos
            intro k hk
            obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hk
            exact hle I hI
    · rw [indicator_of_notMem hy]
      refine le_of_eq (Finset.sum_eq_zero fun I hI ↦ ?_)
      exact indicator_of_notMem (fun h ↦ hy (hsub I hI h)) _
  have hfin : (2:ℝ≥0∞) * volume U' ≠ ∞ := ENNReal.mul_ne_top (by simp) hf.ne
  have key : ENNReal.ofReal (∑ I ∈ cells, I.length * (I.length / s03L U' I)^38) ≤
      2 * volume U' := by
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun I ↦ I.length * (I.length / s03L U' I)^38)
      (fun I _ ↦ mul_nonneg (pow2_pos I.k).le (by positivity))]
    calc ∑ I ∈ cells, ENNReal.ofReal (I.length * (I.length / s03L U' I)^38)
        = ∑ I ∈ cells, ∫⁻ y, (I.set).indicator
            (fun _ ↦ ENNReal.ofReal ((I.length / s03L U' I)^38)) y := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [eq_comm, lintegral_indicator_const (s := I.set) measurableSet_Ico, Cell.set_eq, Real.volume_Ico,
            add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity), mul_comm]
          rfl
      _ = ∫⁻ y, ∑ I ∈ cells, (I.set).indicator
            (fun _ ↦ ENNReal.ofReal ((I.length / s03L U' I)^38)) y := by
          rw [lintegral_finsetSum]
          exact fun I _ ↦ measurable_const.indicator measurableSet_Ico
      _ ≤ ∫⁻ y, U'.indicator (fun _ ↦ 2) y := lintegral_mono hpt
      _ = 2 * volume U' := lintegral_indicator_const hU.measurableSet 2
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).mp key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

def s03Pe : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma s03_Pe_mp : MeasurePreserving s03Pe :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

lemma s03_point_meas (x : ℝ) : Measurable (fun y : ℝ ↦ point x y) :=
  s03Pe.measurable.comp measurable_prodMk_left

lemma s03_fib_meas {U : Set Plane} (hU : MeasurableSet U) :
    Measurable (fun x ↦ volume {y | point x y ∈ U}) := by
  have hE : MeasurableSet (s03Pe ⁻¹' U) := s03Pe.measurable hU
  have heq : ∀ x, {y | point x y ∈ U} = Prod.mk x ⁻¹' (s03Pe ⁻¹' U) := fun x ↦ rfl
  simp_rw [heq]
  exact measurable_measure_prodMk_left hE

lemma s03_lint {U : Set Plane} (hU : MeasurableSet U) :
    ∫⁻ x, volume {y | point x y ∈ U} = volume U := by
  have hE : MeasurableSet (s03Pe ⁻¹' U) := s03Pe.measurable hU
  rw [← s03_Pe_mp.measure_preimage hU.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hE]
  rfl

lemma s03_inactive {U : Set Plane} {x0 : ℝ} {p : Tile} (h : ¬ Active U x0 p) :
    p.I.set ⊆ {y | point x0 y ∈ U} := by
  unfold Active at h; exact not_not.mp h

def s04_toTops (T : List (Cell × ℚ × Finset Tile)) : List (Top × Finset Tile) :=
  T.map (fun t ↦ (⟨t.1, (t.2.1 : ℝ)⟩, t.2.2))

lemma s04_foldl_mem (l : List (Top × Finset Tile)) (acc : Finset Tile) (p : Tile) :
    p ∈ l.foldl (fun acc t ↦ acc ∪ t.2) acc ↔ p ∈ acc ∨ ∃ t ∈ l, p ∈ t.2 := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨t, ht, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨t, Or.inr ht, hp⟩
    · rintro (h | ⟨t, (rfl | ht), hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨t, ht, hp⟩

lemma s04_mem_removedBy (l : List (Top × Finset Tile)) (p : Tile) :
    p ∈ removedBy l ↔ ∃ t ∈ l, p ∈ t.2 := by
  unfold removedBy
  rw [s04_foldl_mem]
  simp

lemma s04_treeCover_iff (l : List (Top × Finset Tile)) :
    TreeCover (removedBy l) l ↔ ∀ t ∈ l, IsTree t.2 t.1 := by
  constructor
  · exact fun h ↦ h.1
  · exact fun h ↦ ⟨h, fun p hp ↦ (s04_mem_removedBy l p).1 hp⟩

lemma s04_cost_nonneg (l : List (Top × Finset Tile)) : 0 ≤ coverCost l := by
  unfold coverCost
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
  exact (zpow_pos (by norm_num) _).le

lemma s04_rat_freq (S : Finset Tile) (z : ℝ) (h : ∀ p ∈ S, z ∈ p.coarse.set) :
    ∃ q : ℚ, ∀ p ∈ S, (q : ℝ) ∈ p.coarse.set := by
  have hu : ∃ u > z, ∀ p ∈ S, u ≤ p.coarse.left + p.coarse.length := by
    induction S using Finset.induction_on with
    | empty => exact ⟨z + 1, by linarith, by simp⟩
    | insert a S ha ih =>
      obtain ⟨u, hu, hS⟩ := ih (fun p hp ↦ h p (Finset.mem_insert_of_mem hp))
      have hza := (h a (Finset.mem_insert_self a S)).2
      refine ⟨min u (a.coarse.left + a.coarse.length), lt_min hu hza, ?_⟩
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hS p hp)
  obtain ⟨u, hzu, hS⟩ := hu
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hzu
  refine ⟨q, fun p hp ↦ ⟨(h p hp).1.trans hq1.le, lt_of_lt_of_le hq2 (hS p hp)⟩⟩

lemma s04_canon (tops : List (Top × Finset Tile)) (h : TreeCover (removedBy tops) tops) :
    ∃ T : List (Cell × ℚ × Finset Tile), removedBy (s04_toTops T) = removedBy tops ∧
      coverCost (s04_toTops T) = coverCost tops ∧
      TreeCover (removedBy (s04_toTops T)) (s04_toTops T) := by
  let rq : Top × Finset Tile → ℚ := fun t ↦
    if hq : ∃ q : ℚ, ∀ p ∈ t.2, (q : ℝ) ∈ p.coarse.set then hq.choose else 0
  refine ⟨tops.map (fun t ↦ (t.1.I, rq t, t.2)), ?_, ?_, ?_⟩
  · ext p
    rw [s04_mem_removedBy, s04_mem_removedBy]
    simp [s04_toTops]
    exact ⟨fun ⟨b, ⟨a, h⟩, hp⟩ ↦ ⟨a, b, h, hp⟩, fun ⟨a, b, h, hp⟩ ↦ ⟨b, ⟨a, h⟩, hp⟩⟩
  · simp [s04_toTops, coverCost, Function.comp_def]
  · rw [s04_treeCover_iff]
    intro t ht
    simp only [s04_toTops, List.map_map, List.mem_map, Function.comp_apply] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hT := h.1 s hs
    have hex : ∃ q : ℚ, ∀ p ∈ s.2, (q : ℝ) ∈ p.coarse.set :=
      s04_rat_freq s.2 s.1.freq (fun p hp ↦ (hT p hp).2)
    intro p hp
    refine ⟨(hT p hp).1, ?_⟩
    show ((rq s : ℚ) : ℝ) ∈ p.coarse.set
    simp only [rq, dite_eq_left hex]
    exact hex.choose_spec p hp

/-! ### Measurable selection from a countable family -/

lemma s04_select {T : Type*} [Countable T] (d : T) (Good : ℝ → T → Prop)
    (hG : ∀ t, MeasurableSet {x | Good x t}) :
    ∃ sel : ℝ → T, (∀ x, (∃ t, Good x t) → Good x (sel x)) ∧
      (∀ x, (¬ ∃ t, Good x t) → sel x = d) ∧ ∀ S : Set T, MeasurableSet (sel ⁻¹' S) := by
  have : Nonempty T := ⟨d⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat T
  have hiff : ∀ x, (∃ t, Good x t) ↔ ∃ n, Good x (en n) := fun x ↦
    ⟨fun ⟨t, ht⟩ ↦ let ⟨n, hn⟩ := hen t; ⟨n, hn ▸ ht⟩, fun ⟨n, hn⟩ ↦ ⟨en n, hn⟩⟩
  let sel : ℝ → T := fun x ↦ if h : ∃ n, Good x (en n) then en (Nat.find h) else d
  refine ⟨sel, ?_, ?_, ?_⟩
  · intro x hx
    have h := (hiff x).1 hx
    simp only [sel, dite_eq_left h]
    exact Nat.find_spec h
  · intro x hx
    have h : ¬ ∃ n, Good x (en n) := fun h ↦ hx ((hiff x).2 h)
    simp only [sel, dite_eq_right h]
  · intro S
    let A : ℕ → Set ℝ := fun n ↦ {x | Good x (en n)} ∩ ⋂ m ∈ Finset.range n, {x | ¬ Good x (en m)}
    have hA : ∀ n, MeasurableSet (A n) := fun n ↦
      (hG _).inter (MeasurableSet.biInter (Finset.range n).countable_toSet
        (fun m _ ↦ (hG _).compl))
    have heq : sel ⁻¹' S = (⋃ n ∈ {n | en n ∈ S}, A n) ∪
        ({x | ∀ n, ¬ Good x (en n)} ∩ {_x | d ∈ S}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, exists_prop, A, Set.mem_iInter, Finset.mem_range]
      by_cases h : ∃ n, Good x (en n)
      · simp only [sel, dite_eq_left h]
        constructor
        · intro hS
          exact Or.inl ⟨Nat.find h, hS, Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩
        · rintro (⟨n, hS, hn, hmin⟩ | ⟨hno, _⟩)
          · have : Nat.find h = n := by
              rw [Nat.find_eq_iff]; exact ⟨hn, fun m hm ↦ hmin m hm⟩
            rw [this]; exact hS
          · exact absurd h (by push Not; exact hno)
      · simp only [sel, dite_eq_right h]
        push Not at h
        constructor
        · intro hd; exact Or.inr ⟨h, hd⟩
        · rintro (⟨n, _, hn, _⟩ | ⟨_, hd⟩)
          · exact absurd hn (h n)
          · exact hd
    rw [heq]
    refine (MeasurableSet.biUnion (Set.to_countable _) (fun n _ ↦ hA n)).union ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.const _)
    have : {x | ∀ n, ¬ Good x (en n)} = ⋂ n, {x | Good x (en n)}ᶜ := by ext; simp
    rw [this]
    exact MeasurableSet.iInter (fun n ↦ (hG _).compl)

lemma s04_energy_meas (P' : Finset Tile) (v : Tile → ℝ → ℂ) (hv : ∀ p, Measurable (v p))
    (e : ℝ) : MeasurableSet {x | EnergyBound P' (fun p ↦ v p x) e} := by
  have heq : {x | EnergyBound P' (fun p ↦ v p x) e} = ⋂ J : Cell,
      ⋂ F ∈ Set.range (fun ξ : ℝ ↦ P'.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3)),
        {x | ∑ p ∈ F, ‖v p x‖ ^ 2 ≤ e ^ 2 * J.length} := by
    ext x
    simp only [EnergyBound, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
  rw [heq]
  refine MeasurableSet.iInter (fun J ↦ ?_)
  have hc : (Set.range (fun ξ : ℝ ↦
      P'.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3))).Countable := by
    refine Set.Finite.countable (P'.powerset.finite_toSet.subset ?_)
    rintro F ⟨ξ, rfl⟩
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_filter]
    exact fun y hy ↦ hy.1
  refine MeasurableSet.biInter hc (fun F _ ↦ measurableSet_le ?_ measurable_const)
  exact Finset.measurable_sum _ (fun p _ ↦ ((hv p).norm.pow_const 2))

lemma s04_energy_congr (P' : Finset Tile) (b b' : Tile → ℂ) (e : ℝ)
    (h : ∀ p ∈ P', b p = b' p) : EnergyBound P' b e ↔ EnergyBound P' b' e := by
  unfold EnergyBound
  have : ∀ (J : Cell) (ξ : ℝ), ∑ p ∈ P'.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), ‖b p‖ ^ 2 =
      ∑ p ∈ P'.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), ‖b' p‖ ^ 2 :=
    fun J ξ ↦ Finset.sum_congr rfl (fun p hp ↦ by rw [h p (Finset.mem_filter.1 hp).1])
  simp only [this]

/-- From pointwise (in `x`) existence of covers to a measurable fiber removal. -/
lemma s04_removal_of_pointwise (P : Finset Tile) (b : ℝ → Tile → ℂ) (e : ℝ) (L : ℝ → ℝ)
    (hLm : Measurable L) (hL : Integrable L) (v : Tile → ℝ → ℂ) (hv : ∀ p, Measurable (v p))
    (hvb : ∀ᵐ x ∂volume, ∀ p ∈ P, v p x = b x p)
    (hex : ∀ᵐ x ∂volume, ∃ tops, TreeCover (removedBy tops) tops ∧ coverCost tops ≤ L x ∧
      EnergyBound (P \ removedBy tops) (b x) e) :
    FiberRemoval P b e (∫ x, L x) := by
  let Good : ℝ → List (Cell × ℚ × Finset Tile) → Prop := fun x T ↦
    TreeCover (removedBy (s04_toTops T)) (s04_toTops T) ∧ coverCost (s04_toTops T) ≤ L x ∧
      EnergyBound (P \ removedBy (s04_toTops T)) (fun p ↦ v p x) e
  have hG : ∀ T, MeasurableSet {x | Good x T} := by
    intro T
    refine (MeasurableSet.const _).inter ((measurableSet_le measurable_const hLm).inter ?_)
    exact s04_energy_meas _ v hv e
  obtain ⟨sel, hsel1, hsel2, hsel3⟩ := s04_select [] Good hG
  have hgood : ∀ᵐ x ∂volume, Good x (sel x) ∧ ∀ p ∈ P, v p x = b x p := by
    filter_upwards [hvb, hex] with x hvx hx
    refine ⟨hsel1 x ?_, hvx⟩
    obtain ⟨tops, h1, h2, h3⟩ := hx
    obtain ⟨T, hT1, hT2, hT3⟩ := s04_canon tops h1
    refine ⟨T, hT3, hT2 ▸ h2, ?_⟩
    rw [hT1]
    exact (s04_energy_congr _ _ _ e (fun p hp ↦ (hvx p (Finset.mem_sdiff.1 hp).1).symm)).1 h3
  have hmeas : Measurable (fun x ↦ coverCost (s04_toTops (sel x))) :=
    fun s _ ↦ hsel3 {T | coverCost (s04_toTops T) ∈ s}
  have hcost : ∀ᵐ x ∂volume, coverCost (s04_toTops (sel x)) ≤ L x := by
    filter_upwards [hgood] with x hx using hx.1.2.1
  have hint : Integrable (fun x ↦ coverCost (s04_toTops (sel x))) := by
    refine hL.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hcost] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (s04_cost_nonneg _)]
    exact hx
  refine ⟨fun x ↦ s04_toTops (sel x), hmeas, hint, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : ∃ T, Good x T
    · exact (hsel1 x h).1
    · show TreeCover (removedBy (s04_toTops (sel x))) (s04_toTops (sel x))
      rw [hsel2 x h]
      exact (s04_treeCover_iff _).2 (by simp [s04_toTops])
  · intro p _
    exact hsel3 {T | p ∈ removedBy (s04_toTops T)}
  · filter_upwards [hgood] with x hx
    exact (s04_energy_congr _ _ _ e (fun p hp ↦ hx.2 p (Finset.mem_sdiff.1 hp).1)).1 hx.1.2.2
  · exact integral_mono_ae hint hL hcost

/-- The Carleson input of the untruncated four-family removal: the L² Carleson theorem for the modulated Hilbert transforms
`H^τ` (multiplier `i sgn(ξ-τ)`) on L² inputs, written with an explicit measurable majorant of
`sup_τ |H^τ a|`. It follows from `carleson_hilbert_and_smooth_truncation` (`CarlesonBound 2`) by density. -/
def S04CarlesonInput : Prop :=
  ∃ C > 0, ∀ a : ℝ → ℂ, MemLp a 2 volume →
    ∃ B : ℝ → ℝ, Measurable B ∧ (∀ x, 0 ≤ B x) ∧ Integrable (fun x ↦ B x ^ 2) ∧
      (∫ x, B x ^ 2) ≤ C * l2Sq a ∧
      ∀ τ : ℝ, ∀ᵐ x ∂volume, ‖multiplierL2R (hilbertSymbol τ) a x‖ ≤ B x

/-! ### Combining four removals -/

lemma s04_minkowski (S : Finset Tile) (a b : Tile → ℝ) (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (ha : ∑ p ∈ S, a p ^ 2 ≤ A ^ 2 * L) (hb : ∑ p ∈ S, b p ^ 2 ≤ B ^ 2 * L) :
    ∑ p ∈ S, (a p + b p) ^ 2 ≤ (A + B) ^ 2 * L := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt S a b
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL
  have h1 : Real.sqrt (∑ p ∈ S, a p ^ 2) ≤ A * Real.sqrt L := by
    rw [show A * Real.sqrt L = Real.sqrt (A ^ 2 * L) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]]
    exact Real.sqrt_le_sqrt ha
  have h2 : Real.sqrt (∑ p ∈ S, b p ^ 2) ≤ B * Real.sqrt L := by
    rw [show B * Real.sqrt L = Real.sqrt (B ^ 2 * L) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]]
    exact Real.sqrt_le_sqrt hb
  have h3 : Real.sqrt (∑ p ∈ S, a p ^ 2) * Real.sqrt (∑ p ∈ S, b p ^ 2) ≤
      (A * Real.sqrt L) * (B * Real.sqrt L) :=
    mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  have hexp : ∑ p ∈ S, (a p + b p) ^ 2 =
      ∑ p ∈ S, a p ^ 2 + 2 * ∑ p ∈ S, a p * b p + ∑ p ∈ S, b p ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hexp]
  have : (A * Real.sqrt L) * (B * Real.sqrt L) = A * B * L := by
    rw [show (A * Real.sqrt L) * (B * Real.sqrt L) = A * B * (Real.sqrt L * Real.sqrt L) by ring, hsq]
  nlinarith

def s04_restrict (P : Finset Tile) (l : List (Top × Finset Tile)) : List (Top × Finset Tile) :=
  l.map (fun t ↦ (t.1, t.2.filter (· ∈ P)))

lemma s04_mem_restrict (P : Finset Tile) (l : List (Top × Finset Tile)) (p : Tile) :
    p ∈ removedBy (s04_restrict P l) ↔ p ∈ P ∧ p ∈ removedBy l := by
  rw [s04_mem_removedBy, s04_mem_removedBy]
  constructor
  · rintro ⟨t, ht, hp⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    have hp' := Finset.mem_filter.1 hp
    exact ⟨hp'.2, s, hs, hp'.1⟩
  · rintro ⟨hP, s, hs, hp⟩
    exact ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, Finset.mem_filter.2 ⟨hp, hP⟩⟩

lemma s04_cost_restrict (P : Finset Tile) (l : List (Top × Finset Tile)) :
    coverCost (s04_restrict P l) = coverCost l := by
  simp [s04_restrict, coverCost, Function.comp_def]

lemma s04_cost_append (l1 l2 : List (Top × Finset Tile)) :
    coverCost (l1 ++ l2) = coverCost l1 + coverCost l2 := by
  simp [coverCost]

lemma s04_tree_restrict (P : Finset Tile) (l : List (Top × Finset Tile))
    (h : ∀ t ∈ l, IsTree t.2 t.1) : ∀ t ∈ s04_restrict P l, IsTree t.2 t.1 := by
  intro t ht
  simp only [s04_restrict, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  intro p hp
  exact h s hs p (Finset.mem_filter.1 hp).1

lemma s04_energy_mono (P' Q : Finset Tile) (hPQ : P' ⊆ Q) (b : Tile → ℂ) (J : Cell) (ξ : ℝ) :
    ∑ p ∈ P'.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), ‖b p‖ ^ 2 ≤
      ∑ p ∈ Q.filter (fun p ↦ p.I.set ⊆ J.set ∧ ξ ∈ p.omega.dilate 3), ‖b p‖ ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hPQ)
    (fun _ _ _ ↦ sq_nonneg _)

/-! ### Slices of L² functions on the plane -/

lemma s04_H_memLp (G : Plane → ℂ) (hG : MemLp G 2 volume) :
    MemLp (fun z : ℝ × ℝ ↦ G (point z.1 z.2)) 2 volume :=
  hG.comp_measurePreserving w08_P_mp

lemma s04_H_sq_int (G : Plane → ℂ) (hG : MemLp G 2 volume) :
    Integrable (fun z : ℝ × ℝ ↦ ‖G (point z.1 z.2)‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (s04_H_memLp G hG).aestronglyMeasurable).1 (s04_H_memLp G hG)

lemma s04_slice_memLp (G : Plane → ℂ) (hG : MemLp G 2 volume) :
    ∀ᵐ x ∂volume, MemLp (fun y ↦ G (point x y)) 2 volume := by
  have h1 := (s04_H_sq_int G hG).prod_right_ae
  have h2 := (s04_H_memLp G hG).aestronglyMeasurable.prodMk_left
  filter_upwards [h1, h2] with x hx1 hx2
  exact (memLp_two_iff_integrable_sq_norm hx2).2 hx1

lemma s04_slice_l2 (G : Plane → ℂ) (hG : MemLp G 2 volume) :
    Integrable (fun x ↦ l2Sq (fun y ↦ G (point x y))) ∧
      ∫ x, l2Sq (fun y ↦ G (point x y)) = l2Sq G := by
  have hI := s04_H_sq_int G hG
  refine ⟨hI.integral_prod_left, ?_⟩
  unfold l2Sq
  rw [← integral_prod _ hI]
  have := w08_P_mp.integral_comp' (g := fun z : Plane ↦ ‖G z‖ ^ 2)
  rw [← this]
  rfl

lemma s04_slice_coeff_aesm (G : Plane → ℂ) (hG : MemLp G 2 volume) (φ0 : ℝ → ℂ)
    (hφ0 : Continuous φ0) : AEStronglyMeasurable (fun x ↦ coeff (fun y ↦ G (point x y)) φ0) := by
  unfold coeff
  have h : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ G (point z.1 z.2) * conj (φ0 z.2))
      (volume.prod volume) :=
    (s04_H_memLp G hG).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp (hφ0.comp continuous_snd)).aestronglyMeasurable)
  exact h.integral_prod_right'

/-! ### L² norms of the projections -/

lemma s04_l2Sq_Lp (F : Lp ℂ 2 (volume : Measure Plane)) : l2Sq (⇑F) = ‖F‖ ^ 2 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) F
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  rw [h]
  norm_cast

lemma s04_asL2_sq (f : SchwartzMap Plane ℂ) : ‖asL2 (f : Plane → ℂ)‖ ^ 2 = l2Sq (f : Plane → ℂ) := by
  rw [← s04_l2Sq_Lp, w08_asL2]
  unfold l2Sq
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [hx]

lemma s04_mult_memLp (m : Plane → ℂ) (hm : Measurable m) (hm1 : ∀ ζ, ‖m ζ‖ ≤ 1)
    (F : Lp ℂ 2 (volume : Measure Plane)) :
    MemLp (fun ξ ↦ m ξ * (Lp.fourierTransformₗᵢ Plane ℂ F) ξ) 2 volume := by
  set H := Lp.fourierTransformₗᵢ Plane ℂ F
  refine MemLp.of_le (Lp.memLp H) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable H)) ?_
  refine Eventually.of_forall fun ξ ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm1 ξ)

lemma s04_mult_norm (m : Plane → ℂ) (hm : Measurable m) (hm1 : ∀ ζ, ‖m ζ‖ ≤ 1)
    (F : Lp ℂ 2 (volume : Measure Plane)) :
    ‖multiplierL2 m F‖ = (eLpNorm (fun ξ ↦ m ξ * (Lp.fourierTransformₗᵢ Plane ℂ F) ξ) 2
      volume).toReal := by
  unfold multiplierL2
  rw [LinearIsometryEquiv.norm_map, asL2, dite_eq_left (s04_mult_memLp m hm hm1 F), Lp.norm_toLp]

lemma s04_mult_le (m : Plane → ℂ) (hm : Measurable m) (hm1 : ∀ ζ, ‖m ζ‖ ≤ 1)
    (F : Lp ℂ 2 (volume : Measure Plane)) : ‖multiplierL2 m F‖ ≤ ‖F‖ := by
  rw [s04_mult_norm m hm hm1 F]
  set H := Lp.fourierTransformₗᵢ Plane ℂ F
  have h1 : eLpNorm (fun ξ ↦ m ξ * H ξ) 2 volume ≤ eLpNorm H 2 volume := by
    refine eLpNorm_mono (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable H)) fun ξ ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm1 ξ)
  calc (eLpNorm (fun ξ ↦ m ξ * H ξ) 2 volume).toReal ≤ (eLpNorm H 2 volume).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top H) h1
    _ = ‖H‖ := (Lp.norm_def H).symm
    _ = ‖F‖ := LinearIsometryEquiv.norm_map _ _

/-! ### Continuity of the untruncated coefficient in the frequency -/

lemma s04_realSign_contAt (t : ℝ) (ht : t ≠ 0) : ContinuousAt realSign t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have : realSign =ᶠ[𝓝 t] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      have hu' : u < 0 := hu
      simp [realSign, hu', not_lt.2 hu'.le]
    exact (continuousAt_congr this).2 continuousAt_const
  · have : realSign =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      have hu' : 0 < u := hu
      simp [realSign, hu']
    exact (continuousAt_congr this).2 continuousAt_const

lemma s04_ae_ne (τ0 : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ τ0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have : {a : ℝ × ℝ | a.1 = τ0} = {τ0} ×ˢ (univ : Set ℝ) := by ext; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma s04_cont (f : SchwartzMap Plane ℂ) (φ0 : SchwartzMap ℝ ℂ) (x : ℝ) :
    Continuous (fun τ ↦ coeff (fun y ↦ horizontalMultiplier (hilbertSymbol τ) f (point x y)) φ0) := by
  have e : (fun τ ↦ coeff (fun y ↦ horizontalMultiplier (hilbertSymbol τ) f (point x y)) φ0) =
      fun τ ↦ w08T φ0 (fun p ↦ hilbertSymbol τ p.1 * 𝓕 (f : Plane → ℂ) (point p.1 p.2)) x := by
    funext τ
    exact w08_T1 f φ0 (hilbertSymbol τ) (w08_hilb_meas τ) (w08_hilb_bound τ) x
  rw [e]
  unfold w08T
  obtain ⟨hkc, hkb⟩ := w08_khat φ0 φ0.integrable
  set Cφ := ∫ v, ‖φ0 v‖
  rw [continuous_iff_continuousAt]
  intro τ0
  have hF2 := w08_F2_int f
  refine continuousAt_of_dominated (bound := fun p ↦ ‖𝓕 (f : Plane → ℂ) (point p.1 p.2)‖ * Cφ)
    (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ ?_) (hF2.norm.mul_const _) ?_
  · refine (((((w08_hilb_meas τ).comp measurable_fst).aestronglyMeasurable).mul hF2.1).mul
      ?_).mul ?_
    · exact (Complex.continuous_conj.comp (hkc.comp continuous_snd)).aestronglyMeasurable
    · exact (continuous_character.comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun p ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_character, mul_one, Complex.norm_conj]
    calc ‖hilbertSymbol τ p.1‖ * ‖𝓕 (f : Plane → ℂ) (point p.1 p.2)‖ * ‖fourier1 φ0 p.2‖
        ≤ 1 * ‖𝓕 (f : Plane → ℂ) (point p.1 p.2)‖ * Cφ := by
          gcongr
          · exact w08_hilb_bound τ p.1
          · exact hkb p.2
      _ = _ := by ring
  · filter_upwards [s04_ae_ne τ0] with p hp
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ continuousAt_const)
      continuousAt_const) continuousAt_const
    unfold hilbertSymbol
    refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
    show ContinuousAt (realSign ∘ fun τ : ℝ ↦ p.1 - τ) τ0
    exact ContinuousAt.comp (s04_realSign_contAt (p.1 - τ0) (sub_ne_zero.2 hp))
      (continuousAt_const.sub continuousAt_id)

/-! ### Weighted Cauchy--Schwarz and Young's inequality for `L¹ * L²` -/

lemma s04_cs {α : Type*} [MeasurableSpace α] (μ : Measure α) (u v : α → ℝ≥0∞)
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ a, u a * v a ∂μ) ^ 2 ≤ (∫⁻ a, u a ∂μ) * ∫⁻ a, u a * v a ^ 2 ∂μ := by
  have hpq : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hf : AEMeasurable (fun a ↦ u a ^ (1/2:ℝ)) μ := hu.pow_const _
  have hg : AEMeasurable (fun a ↦ u a ^ (1/2:ℝ) * v a) μ := (hu.pow_const _).mul hv
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
  have e1 : ∀ a, u a ^ (1/2:ℝ) * (u a ^ (1/2:ℝ) * v a) = u a * v a := by
    intro a
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ a, (u a ^ (1/2:ℝ)) ^ (2:ℝ) = u a := by
    intro a; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ a, (u a ^ (1/2:ℝ) * v a) ^ (2:ℝ) = u a * v a ^ 2 := by
    intro a
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  calc (∫⁻ a, u a * v a ∂μ) ^ 2
      ≤ ((∫⁻ a, u a ∂μ) ^ (1/2:ℝ) * (∫⁻ a, u a * v a ^ 2 ∂μ) ^ (1/2:ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ a, u a ∂μ) * ∫⁻ a, u a * v a ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

lemma s04_l2Sq_eq (g : ℝ → ℂ) (hg : AEStronglyMeasurable g) :
    l2Sq g = (∫⁻ x, ‖g x‖ₑ ^ 2).toReal := by
  unfold l2Sq
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ by positivity)
    (hg.norm.aemeasurable.pow_const 2).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma s04_memLp_of_lintegral (g : ℝ → ℂ) (hg : AEStronglyMeasurable g)
    (h : ∫⁻ x, ‖g x‖ₑ ^ 2 < ∞) : MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hg]
  refine ⟨hg.norm.pow 2, ?_⟩
  unfold HasFiniteIntegral
  convert h using 1
  refine lintegral_congr fun x ↦ ?_
  rw [enorm_pow, enorm_norm]

lemma s04_young (K : ℝ → ℂ) (hKc : Continuous K) (hK : Integrable K) (a : ℝ → ℂ)
    (ha : StronglyMeasurable a) (ha2 : MemLp a 2 volume) :
    MemLp (convolution K a) 2 volume ∧
      l2Sq (convolution K a) ≤ (∫ v, ‖K v‖) ^ 2 * l2Sq a := by
  set κ : ℝ≥0∞ := ∫⁻ v, ‖K v‖ₑ with hκ
  have hκ' : κ = ENNReal.ofReal (∫ v, ‖K v‖) := by
    rw [hκ, ofReal_integral_norm_eq_lintegral_enorm hK]
  have hκt : κ ≠ ∞ := by rw [hκ']; exact ENNReal.ofReal_ne_top
  have hjoint : StronglyMeasurable (fun z : ℝ × ℝ ↦ K (z.1 - z.2) * a z.2) :=
    ((hKc.comp (by fun_prop)).stronglyMeasurable).mul (ha.comp_measurable measurable_snd)
  have hcm : StronglyMeasurable (convolution K a) := by
    unfold convolution
    exact hjoint.integral_prod_right'
  have hKm : Measurable (fun v ↦ ‖K v‖ₑ) := hKc.measurable.enorm
  have ham : Measurable (fun v ↦ ‖a v‖ₑ) := ha.measurable.enorm
  have hpt : ∀ x, ‖convolution K a x‖ₑ ^ 2 ≤ κ * ∫⁻ y, ‖K (x - y)‖ₑ * ‖a y‖ₑ ^ 2 := by
    intro x
    have h1 : ‖convolution K a x‖ₑ ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖a y‖ₑ := by
      unfold convolution
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      congr 1; ext y; rw [enorm_mul]
    have h2 := s04_cs volume (fun y ↦ ‖K (x - y)‖ₑ) (fun y ↦ ‖a y‖ₑ)
      (hKm.comp (measurable_const.sub measurable_id)).aemeasurable ham.aemeasurable
    have h3 : ∫⁻ y, ‖K (x - y)‖ₑ = κ := lintegral_sub_left_eq_self (fun v ↦ ‖K v‖ₑ) x
    rw [h3] at h2
    calc ‖convolution K a x‖ₑ ^ 2 ≤ (∫⁻ y, ‖K (x - y)‖ₑ * ‖a y‖ₑ) ^ 2 := by gcongr
      _ ≤ _ := h2
  have hint : ∫⁻ x, ‖convolution K a x‖ₑ ^ 2 ≤ κ ^ 2 * ∫⁻ y, ‖a y‖ₑ ^ 2 := by
    calc ∫⁻ x, ‖convolution K a x‖ₑ ^ 2
        ≤ ∫⁻ x, κ * ∫⁻ y, ‖K (x - y)‖ₑ * ‖a y‖ₑ ^ 2 := lintegral_mono hpt
      _ = κ * ∫⁻ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖a y‖ₑ ^ 2 := by
          rw [lintegral_const_mul]
          exact Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
            ‖K (z.1 - z.2)‖ₑ * ‖a z.2‖ₑ ^ 2)
            ((hKm.comp (measurable_fst.sub measurable_snd)).mul ((ham.comp measurable_snd).pow_const 2))
      _ = κ * ∫⁻ y, ∫⁻ x, ‖K (x - y)‖ₑ * ‖a y‖ₑ ^ 2 := by
          rw [lintegral_lintegral_swap]
          exact ((hKm.comp (measurable_fst.sub measurable_snd)).mul
            ((ham.comp measurable_snd).pow_const 2)).aemeasurable
      _ = κ * ∫⁻ y, κ * ‖a y‖ₑ ^ 2 := by
          congr 1; refine lintegral_congr fun y ↦ ?_
          have hm1 : Measurable (fun x ↦ ‖K (x - y)‖ₑ) := hKm.comp (measurable_id.sub_const y)
          rw [lintegral_mul_const (‖a y‖ₑ ^ 2) hm1,
            lintegral_sub_right_eq_self (fun v ↦ ‖K v‖ₑ) y]
      _ = κ ^ 2 * ∫⁻ y, ‖a y‖ₑ ^ 2 := by
          rw [lintegral_const_mul _ (ham.pow_const 2)]; ring
  have ha2' : ∫⁻ y, ‖a y‖ₑ ^ 2 < ∞ := by
    have := (memLp_two_iff_integrable_sq_norm ha2.aestronglyMeasurable).1 ha2
    have h := this.2
    unfold HasFiniteIntegral at h
    convert h using 1
    refine lintegral_congr fun y ↦ ?_
    rw [enorm_pow, enorm_norm]
  have hfin : ∫⁻ x, ‖convolution K a x‖ₑ ^ 2 < ∞ :=
    hint.trans_lt (ENNReal.mul_lt_top (by finiteness) ha2')
  refine ⟨s04_memLp_of_lintegral _ hcm.aestronglyMeasurable hfin, ?_⟩
  rw [s04_l2Sq_eq _ hcm.aestronglyMeasurable, s04_l2Sq_eq _ ha2.aestronglyMeasurable]
  calc (∫⁻ x, ‖convolution K a x‖ₑ ^ 2).toReal ≤ (κ ^ 2 * ∫⁻ y, ‖a y‖ₑ ^ 2).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_lt_top (by finiteness) ha2').ne hint
    _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, hκ',
          ENNReal.toReal_ofReal (integral_nonneg fun v ↦ norm_nonneg _)]

/-! ### Greedy selection for a frequency-independent majorant -/

lemma s04_dil_sub (ω : Cell) : ω.dilate 3 ⊆ ω.dilate 7 := by
  intro ξ hξ
  have hl : 0 < ω.length := zpow_pos (by norm_num) _
  simp only [Cell.dilate, mem_Ico] at hξ ⊢
  constructor <;> linarith [hξ.1, hξ.2]

/-! ### Fixed-frequency Bessel bound for the Whitney coefficients -/

lemma s04_Lp_lintegral (G : Lp ℂ 2 (volume : Measure Plane)) :
    ∫⁻ z, ‖G z‖ₑ ^ 2 = ENNReal.ofReal (‖G‖ ^ 2) := by
  rw [← s04_l2Sq_Lp]
  unfold l2Sq
  have hi : Integrable (fun z ↦ ‖G z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z ↦ by positivity)]
  refine lintegral_congr fun z ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma s04_mult_lintegral (m : Plane → ℂ) (hm : Measurable m) (hm1 : ∀ ζ, ‖m ζ‖ ≤ 1)
    (F : Lp ℂ 2 (volume : Measure Plane)) :
    ∫⁻ z, ‖multiplierL2 m F z‖ₑ ^ 2 =
      ∫⁻ ζ, ‖m ζ * (Lp.fourierTransformₗᵢ Plane ℂ F) ζ‖ₑ ^ 2 := by
  have hh := s04_mult_memLp m hm hm1 F
  rw [s04_Lp_lintegral]
  have e1 : ‖multiplierL2 m F‖ = ‖hh.toLp _‖ := by
    unfold multiplierL2
    rw [LinearIsometryEquiv.norm_map, asL2, dite_eq_left hh]
  rw [e1, ← s04_Lp_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with z hz
  rw [hz]

lemma s04_plane_fubini (G : Plane → ℂ) (hG : StronglyMeasurable G) :
    ∫⁻ x, ∫⁻ y, ‖G (point x y)‖ₑ ^ 2 = ∫⁻ z, ‖G z‖ₑ ^ 2 := by
  have hm : Measurable (fun z : Plane ↦ ‖G z‖ₑ ^ 2) := hG.measurable.enorm.pow_const 2
  rw [← w08_P_mp.lintegral_comp hm]
  rw [Measure.volume_eq_prod]
  have := lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun z : ℝ × ℝ ↦ ‖G (w08P z)‖ₑ ^ 2) (hm.comp w08P.measurable).aemeasurable
  rw [this]
  rfl

lemma s04_weight_int (A s c : ℝ) (hA : 0 ≤ A) (hs : 0 < s) :
    ∫⁻ y, ENNReal.ofReal (A * s ^ (-(1/2:ℝ)) * (1 / (1 + |c - y| / s) ^ 10)) ≤
      ENNReal.ofReal (A * s ^ (-(1/2:ℝ)) * (s * Real.pi)) := by
  set B := A * s ^ (-(1/2:ℝ))
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ y, 1 / (1 + |c - y| / s) ^ 10 ≤ (1 + ((y - c) / s) ^ 2)⁻¹ := by
    intro y
    set t := |c - y| / s
    have ht : 0 ≤ t := by positivity
    have ht2 : ((y - c) / s) ^ 2 = t ^ 2 := by
      simp only [t, div_pow, ← sq_abs (y - c), abs_sub_comm y c]
    rw [ht2, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (1 + t) ^ 2 ≤ (1 + t) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hint : Integrable (fun y ↦ B * (1 + ((y - c) / s) ^ 2)⁻¹) := by
    have h1 := (integrable_inv_one_add_sq.comp_div hs.ne').comp_sub_right c
    exact h1.const_mul B
  have hval : ∫ y, B * (1 + ((y - c) / s) ^ 2)⁻¹ = B * (s * Real.pi) := by
    rw [integral_const_mul]
    congr 1
    have := integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ (1 + (u / s) ^ 2)⁻¹) c
    rw [this, Measure.integral_comp_div (fun v : ℝ ↦ (1 + v ^ 2)⁻¹) s,
      integral_univ_inv_one_add_sq, abs_of_pos hs, smul_eq_mul]
  calc ∫⁻ y, ENNReal.ofReal (B * (1 / (1 + |c - y| / s) ^ 10))
      ≤ ∫⁻ y, ENNReal.ofReal (B * (1 + ((y - c) / s) ^ 2)⁻¹) := by
        refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left (hpt y) hB
    _ = ENNReal.ofReal (∫ y, B * (1 + ((y - c) / s) ^ 2)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun y ↦ by positivity)).symm
    _ = _ := by rw [hval]

def s04W (A : ℝ) (p : Tile) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (A * p.I.length ^ (-(1/2:ℝ)) * (1 / (1 + |p.I.center - y| / p.I.length) ^ 10))

lemma s04_W_meas (A : ℝ) (p : Tile) : Measurable (s04W A p) := by
  unfold s04W
  refine Measurable.ennreal_ofReal ?_
  have hs : 0 < p.I.length := zpow_pos (by norm_num) _
  refine Continuous.measurable ?_
  refine continuous_const.mul (continuous_const.div (by fun_prop) (fun y ↦ by positivity))

/-! ### The fourth family: Carleson majorant and greedy removal -/

lemma s04_conv_sm (K : ℝ → ℂ) (hKc : Continuous K) (a : ℝ → ℂ) (ha : StronglyMeasurable a) :
    StronglyMeasurable (convolution K a) := by
  have hjoint : StronglyMeasurable (fun z : ℝ × ℝ ↦ K (z.1 - z.2) * a z.2) :=
    ((hKc.comp (by fun_prop)).stronglyMeasurable).mul (ha.comp_measurable measurable_snd)
  unfold convolution
  exact hjoint.integral_prod_right'

lemma s06_treeCover_mono {A L : Finset Tile} {T : List (Top × Finset Tile)}
    (hT : TreeCover A T) (h : L ⊆ A) : TreeCover L T :=
  ⟨hT.1, fun p hp ↦ hT.2 p (h hp)⟩

lemma s06_pow2_succ (j : ℤ) : pow2 (j+1) = 2 * pow2 j := by
  unfold pow2; rw [zpow_add₀ (by norm_num), zpow_one]; ring

lemma s06_pow2_mono {i j : ℤ} (h : i ≤ j) : pow2 i ≤ pow2 j := by
  unfold pow2; exact zpow_le_zpow_right₀ (by norm_num) h

lemma s07_coverCost_cons (t : Top × Finset Tile) (L : List (Top × Finset Tile)) :
    coverCost (t :: L) = t.1.I.length + coverCost L := by
  simp [coverCost]

lemma s07_coverCost_nonneg (L : List (Top × Finset Tile)) : 0 ≤ coverCost L := by
  induction L with
  | nil => simp [coverCost]
  | cons t L ih =>
    rw [s07_coverCost_cons]
    have : 0 ≤ t.1.I.length := (pow2_pos _).le
    linarith

lemma s07_isTree_mono {T T' : Finset Tile} {q : Top} (h : T' ⊆ T) (hT : IsTree T q) :
    IsTree T' q := fun p hp ↦ hT p (h hp)

def multibandModel {n : ℕ} (ν : ℤ) (Φ : ℝ → ℂ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile)
    (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (f : Fin n → SchwartzMap Plane ℂ)
    (band : Plane → Fin n) (t : Plane → ℝ) (x : Plane) : ℂ :=
  let i := band x
  finiteModelMode ν Φ (P i) (φ i) (ψ i)
    (fun u ↦ pow2 (-ell i)*t (parabolicDilation (-ell i) u))
    (fun u ↦ f i (parabolicDilation (-ell i) u)) (parabolicDilation (ell i) x)

def RestrictedModelBound (A c B p p₀ C : ℝ) (Φ : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SchwartzMap Plane ℂ) (F G : Set Plane),
    finitePositive F → finitePositive G →
    ((p < 2 ∧ volume F ≤ volume G) ∨ (2 < p ∧ volume G ≤ volume F)) →
    (∑ i, l2Sq (f i)) ≤ B*volumeR F →
    MemLp (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume →
    eLpNorm (exceptionalEnvelope f) (ENNReal.ofReal p₀) volume ≤ ENNReal.ofReal B*(volume F)^(1/p₀) →
    ∃ G' : Set Plane, MeasurableSet G' ∧ G' ⊆ G ∧ volume G/2 ≤ volume G' ∧
      ∀ (ν : ℤ) (ell : Fin n → ℤ) (P : Fin n → Finset Tile)
        (φ ψ : Fin n → Tile → SchwartzMap ℝ ℂ) (band : Plane → Fin n) (t : Plane → ℝ) (g : Plane → ℂ),
      (∀ i, PacketFamily A c (P i) (φ i) ∧ PacketFamily A c (P i) (ψ i)) →
      (∀ i, MeasurableSet {x | band x = i}) → Measurable t →
      (∀ x, pow2 (-ell (band x))*t x ∈ Icc 1 2) → Measurable g → dominated g G' →
      ‖coeff (multibandModel ν Φ ell P φ ψ f band t) g‖ ≤
        C*(1+|ν|:ℝ)*(volumeR F)^(1/p)*(volumeR G)^(1-1/p)

lemma s08_coord0_meas : Measurable (fun x : Plane ↦ x 0) := by fun_prop

lemma s08_coord1_meas : Measurable (fun x : Plane ↦ x 1) := by fun_prop

/-- Fubini for planar sets, via the measure-preserving `v07P`. -/
lemma s08_fubini {S : Set Plane} (hS : MeasurableSet S) :
    volume S = ∫⁻ x, volume {y | point x y ∈ S} := by
  have hE : MeasurableSet (v07P ⁻¹' S) := v07P.measurable hS
  rw [← v07_P_mp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hE]
  rfl

lemma s08_slice_meas {S : Set Plane} (hS : MeasurableSet S) (x : ℝ) :
    MeasurableSet {y | point x y ∈ S} :=
  (v07_point_meas_left x) hS

lemma s08_slice_vol_meas {S : Set Plane} (hS : MeasurableSet S) (a b : ℝ) :
    Measurable (fun x ↦ volume ({y | point x y ∈ S} ∩ Icc a b)) := by
  have hE : MeasurableSet (v07P ⁻¹' S ∩ (univ ×ˢ Icc a b)) :=
    (v07P.measurable hS).inter (MeasurableSet.univ.prod measurableSet_Icc)
  have heq : ∀ x, {y | point x y ∈ S} ∩ Icc a b = Prod.mk x ⁻¹' (v07P ⁻¹' S ∩ (univ ×ˢ Icc a b)) := by
    intro x; ext y; simp [v07_P_apply]
  simp_rw [heq]
  exact measurable_measure_prodMk_left hE

lemma s08_ind_enorm (U : Set Plane) (x y : ℝ) :
    ENNReal.ofReal ‖(if point x y ∈ U then (1:ℂ) else 0)‖ =
      ({y | point x y ∈ U} : Set ℝ).indicator 1 y := by
  by_cases h : point x y ∈ U <;> simp [h, Set.indicator]

lemma s08_avg_eq {U : Set Plane} (hU : MeasurableSet U) (x a b : ℝ) :
    (∫⁻ y in Icc a b, ENNReal.ofReal ‖(if point x y ∈ U then (1:ℂ) else 0)‖) =
      volume ({y | point x y ∈ U} ∩ Icc a b) := by
  simp_rw [s08_ind_enorm]
  rw [lintegral_indicator_one (s08_slice_meas hU x), Measure.restrict_apply (s08_slice_meas hU x)]

lemma s08_tenth : ENNReal.ofReal (1/10) = (1/10 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- The sliced maximal set is a countable union of measurable sets. -/
lemma s08_W_eq {U : Set Plane} (hU : MeasurableSet U) :
    {x : Plane | (1/10:ℝ≥0∞) < maximal1 (fun y ↦ if point (x 0) y ∈ U then (1:ℂ) else 0) (x 1)} =
      ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {x : Plane | x 1 ∈ Ioo (a:ℝ) b ∧
        ENNReal.ofReal (((b:ℝ)-a)/10) < volume ({y | point (x 0) y ∈ U} ∩ Icc (a:ℝ) b)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hx
    unfold maximal1 at hx
    simp only [lt_iSup_iff] at hx
    obtain ⟨a, b, hab, hxab, hlt⟩ := hx
    rw [s08_avg_eq hU] at hlt
    set m := volume ({y | point (x 0) y ∈ U} ∩ Icc a b) with hm
    have hmle : m ≤ ENNReal.ofReal (b-a) := by
      refine (measure_mono inter_subset_right).trans ?_
      rw [Real.volume_Icc]
    have hmfin : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmle
    have hba : 0 < b - a := sub_pos.2 hab
    have hlt' : (b-a)/10 < m.toReal := by
      have h1 : (1/10 : ℝ≥0∞) * ENNReal.ofReal (b-a) < m := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hba).ne') (Or.inl ENNReal.ofReal_ne_top)] at hlt
        exact hlt
      rw [← s08_tenth, ← ENNReal.ofReal_mul (by norm_num)] at h1
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hmfin).1 h1
      linarith
    set δ := 5*(m.toReal - (b-a)/10) with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨a', ha'1, ha'2⟩ := exists_rat_btwn (show a - δ < a by linarith)
    obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn (show b < b + δ by linarith)
    refine ⟨a', b', ?_, ⟨by linarith [hxab.1], by linarith [hxab.2]⟩, ?_⟩
    · exact_mod_cast (show (a':ℝ) < b' by linarith)
    · have hsub : m ≤ volume ({y | point (x 0) y ∈ U} ∩ Icc (a':ℝ) b') :=
        measure_mono (inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith)))
      refine lt_of_lt_of_le ?_ hsub
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hmfin]
      linarith
  · rintro ⟨a, b, hab, hxab, hlt⟩
    have hab' : (a:ℝ) < b := by exact_mod_cast hab
    have hba : 0 < (b:ℝ) - a := sub_pos.2 hab'
    unfold maximal1
    refine lt_of_lt_of_le ?_ (le_iSup_of_le (a:ℝ) (le_iSup_of_le (b:ℝ)
      (le_iSup_of_le hab' (le_iSup_of_le (Ioo_subset_Icc_self hxab) le_rfl))))
    rw [s08_avg_eq hU, ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hba).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← s08_tenth, ← ENNReal.ofReal_mul (by norm_num)]
    convert hlt using 2; ring

lemma s08_W_meas {U : Set Plane} (hU : MeasurableSet U) :
    MeasurableSet {x : Plane | (1/10:ℝ≥0∞) <
      maximal1 (fun y ↦ if point (x 0) y ∈ U then (1:ℂ) else 0) (x 1)} := by
  rw [s08_W_eq hU]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ ?_
  refine MeasurableSet.inter (s08_coord1_meas measurableSet_Ioo) ?_
  exact measurableSet_lt measurable_const ((s08_slice_vol_meas hU _ _).comp s08_coord0_meas)

/-- Weak (1,1) of the uncentered maximal function, integrated over slices. -/
lemma s08_W_vol : ∃ CM > 0, ∀ U : Set Plane, MeasurableSet U →
    volume {x : Plane | (1/10:ℝ≥0∞) <
      maximal1 (fun y ↦ if point (x 0) y ∈ U then (1:ℂ) else 0) (x 1)} ≤
      ENNReal.ofReal (10*CM) * volume U := by
  obtain ⟨CM, hCM, hweak⟩ := Maximal.m02_maximal1_bounds.2.1
  refine ⟨CM, hCM, fun U hU ↦ ?_⟩
  rw [s08_fubini (s08_W_meas hU), s08_fubini hU, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have hf : Measurable (fun y : ℝ ↦ if point x y ∈ U then (1:ℂ) else 0) :=
    Measurable.ite (s08_slice_meas hU x) measurable_const measurable_const
  have h := hweak _ hf (1/10) (by norm_num)
  have hset : {y | point x y ∈ {x : Plane | (1/10:ℝ≥0∞) <
      maximal1 (fun y ↦ if point (x 0) y ∈ U then (1:ℂ) else 0) (x 1)}} =
      {y | ENNReal.ofReal (1/10) < maximal1 (fun y ↦ if point x y ∈ U then (1:ℂ) else 0) y} := by
    ext y; simp
  have hint : (∫⁻ y, ‖(if point x y ∈ U then (1:ℂ) else 0)‖ₑ) = volume {y | point x y ∈ U} := by
    have : ∀ y, ‖(if point x y ∈ U then (1:ℂ) else 0)‖ₑ =
        ({y | point x y ∈ U} : Set ℝ).indicator 1 y := by
      intro y; by_cases hy : point x y ∈ U <;> simp [hy, Set.indicator]
    simp_rw [this]
    exact lintegral_indicator_one (s08_slice_meas hU x)
  rw [hset]
  refine h.trans (le_of_eq ?_)
  rw [hint]; congr 2; ring

/-- A planar box of prescribed volume. -/
lemma s08_box (s : ℝ) (hs : 0 < s) : ∃ G₀ : Set Plane, finitePositive G₀ ∧ volumeR G₀ = s := by
  refine ⟨v07P.symm ⁻¹' (Icc 0 s ×ˢ Icc 0 1), ?_⟩
  have hm : MeasurableSet (Icc (0:ℝ) s ×ˢ Icc (0:ℝ) 1) := measurableSet_Icc.prod measurableSet_Icc
  have hv : volume (v07P.symm ⁻¹' (Icc 0 s ×ˢ Icc 0 1)) = ENNReal.ofReal s := by
    rw [(v07_P_mp.symm v07P).measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  refine ⟨⟨v07P.symm.measurable hm, ?_, ?_⟩, ?_⟩
  · rw [hv]; exact ENNReal.ofReal_pos.2 hs
  · rw [hv]; exact ENNReal.ofReal_lt_top
  · rw [volumeR, hv, ENNReal.toReal_ofReal hs.le]

/-! ## Arithmetic assembly -/

lemma s08_power_identity (D F G p p₀ : ℝ) (hD : 0 < D) (hF : 0 < F) (hG : 0 < G)
    (hexp : (1 < p₀ ∧ p₀ < p ∧ p < 2) ∨ (2 < p ∧ p < p₀)) :
    (D*(F/G)^(1/p₀))^(1-2*((1/p-1/p₀)/(1-2/p₀)))*F^((1/p-1/p₀)/(1-2/p₀))*
        G^(1-(1/p-1/p₀)/(1-2/p₀)) =
      D^(1-2*((1/p-1/p₀)/(1-2/p₀)))*F^(1/p)*G^(1-1/p) := by
  have hA := alpha_range_and_identity p p₀ hexp
  simp only at hA
  obtain ⟨-, -, hid⟩ := hA
  set α := (1/p-1/p₀)/(1-2/p₀)
  have hFG : 0 < F/G := div_pos hF hG
  rw [Real.mul_rpow hD.le (Real.rpow_nonneg hFG.le _), ← Real.rpow_mul hFG.le,
    Real.div_rpow hF.le hG.le]
  have eF : F^(1/p₀*(1-2*α))*F^α = F^(1/p) := by
    rw [← Real.rpow_add hF]; congr 1; have : 1/p₀*(1-2*α) = (1-2*α)/p₀ := by ring
    linarith
  have eG : G^(1-α) / G^(1/p₀*(1-2*α)) = G^(1-1/p) := by
    rw [← Real.rpow_sub hG]; congr 1; have : 1/p₀*(1-2*α) = (1-2*α)/p₀ := by ring
    linarith
  have hG1 : 0 < G^(1/p₀*(1-2*α)) := Real.rpow_pos_of_pos hG _
  rw [← eF, ← eG]
  field_simp

end RectangleFourierSum.Internal
