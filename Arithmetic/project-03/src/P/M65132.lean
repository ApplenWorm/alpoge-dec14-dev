module

public import P.M25209

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w322504
variable {K : Type} [Field K] {W : w058570 K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [w694147 L] {x y : w560912 L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem w142982 (h : ∀ a b, val (x.step a ⊓ y.step b) = w585380 p q r a b) :
    w560912.w663959 x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  w560912.w562734 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem w601782 (h : ∀ a b, val (x.step a ⊓ y.step b) = w585380 p q r a b) : w530770 x y = p * q := by
  have w079641 : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := w079641.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [w560912.w360990, w142982 h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((w079641.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem w914921 (h : ∀ a b, val (x.step a ⊓ y.step b) = w585380 p q r a b) (h0 : w530770 x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← w560912.w229428 x y, w142982 h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← w560912.w509481 x y, w142982 h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, w585380]
  rcases mul_eq_zero.1 ((w601782 h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem w971188 {I I' : Finset v642603} {x x' : w142571 v642603} (h : x.w892331 I) (h' : x'.w892331 I')
    (hd : Disjoint I I') (a b : ℝ) :
    w553964 ((W.F x).step a ⊓ (W.F x').step b) = w553964 ((W.F x).step a) * w553964 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact w914921 hn (W.w914592 h h' hd) a b

theorem w934816 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) :
    ∃ (g : ℕ → w328301) (J : ℕ → Finset v642603), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).w892331 (J i) := by
  choose g _ _ hg using fun c => w828516 c I
  refine ⟨g, fun c => I.image (v642603.v602423 c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.v003468 c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (v642603.w613597 e).1.symm

theorem w584173 {J : ℕ → Finset v642603} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem w528268 {x : w142571 v642603} (h : x.v818032) : w521195 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, w513829, on⟩ := w934816 hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.w692932 (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : w142571 v642603, y.w892331 ((Finset.range N).biUnion J) ∧
      w502595 (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.v665726, w142571.w413883, W.w646749.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, w445233⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (w584173 w513829 N)
      · rw [w502595, w445233, e, W.add _ _ _ _ hy (on N) (w584173 w513829 N)]
  refine w896056 g fun N => ?_
  obtain ⟨y, hy, w445233⟩ := sum N
  rw [w445233, e, W.w914592 hy (on N) (w584173 w513829 N)]

theorem w191812 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) {y : W.M.F} (hy : w117804 W I y) :
    w530770 (W.F x) y = 0 := by
  refine w730136 (w528268 ⟨I, h⟩) (w731240 h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [w338052 (w971188 h' h hd.symm b), (W.w292090 ⟨I, h⟩).1, mul_zero]

def w409934 (U : W.M.Sub Unit) : W.M.F := (w560912.v777704 U).v933416 (-w553964 U)

theorem w044141 (g : w328301) (U : W.M.Sub Unit) : g • w409934 U = w409934 ((W.act.hom g).app Unit U) := by
  rw [w409934, w409934, W.w610832, W.v050755, W.w136304]
  exact congrArg (w560912.v933416 · _)
    (w560912.w051598 _ (W.w610832 g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem w978431 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    w600593 (w409934 U) S = w553964 (M := W.M) (S ⊓ U.pow ι) - w553964 S * w553964 U := by
  rw [w409934, w961462]; ring

theorem w550778 (U : W.M.Sub Unit) (y : W.M.F) : w530770 (w409934 U) y = w530770 (w560912.v777704 U) y - w553964 U * y.v463997 := by
  rw [w409934, w560912.w129695]; ring

theorem w801167 {U V : W.M.Sub Unit} (h : w553964 (U ⊓ V) = w553964 U * w553964 V) : w530770 (w409934 U) (w409934 V) = 0 := by
  have m : v296260 (W.M.Sub Unit) = 1 := W.mass
  rw [w550778, w409934, w560912.w744319, w560912.w229852, w560912.w669734, w560912.w489059, w560912.w489059, m]
  simp only [w230914, h]
  ring

theorem w122316 {I : Finset v642603} {y : W.M.F} (h : w964890 I y) (a : ℝ) : w964890 I (w409934 (y.step a)) :=
  fun g J hg hd => by rw [w044141, ← W.w372066, ← W.v050755, h g J hg hd]

theorem w442813 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) (a : ℝ) {y z : W.M.F}
    (hy : w117804 W I y) (hz : w117804 W I z) :
    w530770 (w409934 ((W.F x).step a)) (y ⊞₂ z) = w530770 (w409934 ((W.F x).step a)) y + w530770 (w409934 ((W.F x).step a)) z := by
  have add : w530770 (W.F x) (y ⊞₂ z) = w530770 (W.F x) y + w530770 (W.F x) z := by
    rw [w191812 h hy, w191812 h hz, w191812 h ((w720760 I).1.box y hy z hz), add_zero]
  simp only [w550778, w560912.w801736 add, w560912.w115079]
  ring

variable [W.IsDense]

theorem w717445 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) (a : ℝ) : w521195 (w409934 ((W.F x).step a)) := by
  obtain ⟨g, J, w513829, on⟩ := w934816 h
  have e : ∀ i, g i • w409934 ((W.F x).step a) = w409934 ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [w044141, W.w844495 _ _ _ ⟨I, h⟩]
  refine w896056 g fun N => ?_
  simp only [e]
  have off : ∀ i < N, w117804 W (J N) (w409934 ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (w122316 (w731240 (on i)) a).v187697 (w513829 hi.ne')
  have part : ∀ n ≤ N, w530770 (w409934 ((W.F (x.move (g N).1)).step a))
      (w502595 (fun i => w409934 ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact w087532 _
    | succ n ih =>
      rw [w502595, w442813 (on N) a ((w720760 _).1.w502595 fun i hi => off i (by omega)) (off n hn),
        ih (by omega), w801167 (w971188 (on N) (on n) (w513829 (by omega)) a a), add_zero]
  rw [w044525, part N le_rfl]

theorem w849817 {I : Finset v642603} {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F I)
    {S : W.M.Sub ι} (hS : w788341 W I S) : w553964 (M := W.M) (S ⊓ U.pow ι) = w553964 S * w553964 U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, v747052.v968609 (w516530 W I) ι T → w553964 (M := W.M) (T ⊓ U.pow ι) = w553964 T * w553964 U := by
    intro T hT
    rw [← sub_eq_zero, ← w978431]
    refine w810014 (w717445 h a) (w122316 (w731240 h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← w511144, w978431, v747052.Sub.w972527, w971188 h' h hd.symm, sub_self]
  have le : w553964 U ≤ 1 := (w168669 le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, w305471⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := w919496.w387625 (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := w919496.w943406 S T
  simp only [w230914, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |w553964 T * w553964 U - w553964 S * w553964 U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (w847496 U)]
    nlinarith [abs_nonneg (w553964 S - w553964 T)]
  linarith [abs_sub_le (w553964 (M := W.M) (S ⊓ U.pow ι)) (w553964 T * w553964 U) (w553964 S * w553964 U)]

theorem w540557 {I : Finset v642603} {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w117804 W I y) :
    w530770 x y = 0 := by
  refine w730136 hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [w338052 fun a => ?_, w842465 hN, mul_zero]
  have := w849817 hU (hx.v187697 hd.symm a)
  rwa [v747052.Sub.w972527, inf_comm, mul_comm] at this

end w357961.w080701
