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

private theorem w548864 : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem w694445 (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂γ₂ = α ^ 2 + β ^ 2 := by
  have w399631 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have w674330 : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have c : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have e : (fun z : ℝ × ℝ => (α * z.1 + β * z.2) ^ 2) = fun z =>
      α ^ 2 * (z.1 ^ 2 * 1) + (2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) := by
    funext z; ring
  have j : Integrable (fun z : ℝ × ℝ => 2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) γ₂ :=
    ((w674330.mul_prod w674330).const_mul _).add ((c.mul_prod w399631).const_mul _)
  rw [e, integral_add ((w399631.mul_prod c).const_mul _) j,
    integral_add ((w674330.mul_prod w674330).const_mul _) ((c.mul_prod w399631).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t),
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2), w548864,
    integral_id_gaussianReal]
  simp

theorem w914921 (h : ∀ a b, val (x.step a ⊓ y.step b) = w585380 p q r a b)
    (h0 : w530770 x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1, q * z.1 + r * z.2)
  have : IsProbabilityMeasure (γ₂.map T) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hm : ∀ s, MeasurableSet s → (γ₂.map T).real s = γ₂.real (T ⁻¹' s) := fun s hs => by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) hs]
  have hl : w560912.w663959 x y = γ₂.map T := w560912.w562734 x y fun a b => by
    rw [h, w585380, hm _ (measurableSet_Ici.prod measurableSet_Ici)]; rfl
  have hpq : p * q = 0 := by
    have e1 : w225675 x ^ 2 = p ^ 2 := by
      rw [w560912.w748461, ← w560912.w687610 x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      simpa [T] using w694445 p 0
    have e2 : w225675 y ^ 2 = q ^ 2 + r ^ 2 := by
      rw [w560912.w748461, ← w560912.w362420 x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      exact w694445 q r
    have w694113 : dist x y ^ 2 = (p - q) ^ 2 + r ^ 2 := by
      rw [w560912.w375710, hl, integral_map (by fun_prop) (by fun_prop)]
      convert w694445 (p - q) (-r) using 2
      · funext z; simp only [T]; ring
      · ring
    have := h0; rw [w530770, e1, e2, w694113] at this; linarith
  rw [← w560912.w229428 x y a, ← w560912.w509481 x y b, ← w560912.w076839, hl,
    hm _ (measurableSet_Ici.prod measurableSet_Ici),
    hm _ (measurableSet_Ici.prod MeasurableSet.univ),
    hm _ (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [T, Set.preimage, ha]
  · have e : ∀ (s t : Set ℝ),
        T ⁻¹' (s ×ˢ t) = ((fun u => p * u) ⁻¹' s) ×ˢ ((fun u => r * u) ⁻¹' t) :=
      fun s t => by ext z; simp [T]
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ,
      ENNReal.toReal_mul, mul_one, one_mul]

end Normal

private theorem w750710 {g : w328301} {I I' : Finset v642603} (h : w617952 g I I') :
    (w253013 I).move g.1 = w253013 I' ∧ (v187697 I).move g.1 = v187697 I' := by
  obtain ⟨τ, hg, hinv, w102701, -⟩ := h
  have key : ∀ n, n ∈ I ↔ w066047 τ n ∈ I' := fun n => by
    rw [← w102701, Finset.mem_image]
    refine ⟨fun hn => ⟨n, hn, rfl⟩, fun ⟨m, hm, e⟩ => ?_⟩
    have := congrArg (w066047 τ) e
    rw [hinv, hinv] at this
    exact this ▸ hm
  have w379032 : ∀ {J : Finset v642603} {ω ω' : w131897}, w253013 J ω ω' ↔ ∀ n ∈ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  have w354858 : ∀ {J : Finset v642603} {ω ω' : w131897}, v187697 J ω ω' ↔ ∀ n ∉ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  refine ⟨?_, ?_⟩ <;> ext a b
  · change w253013 I (g.1.symm a) (g.1.symm b) ↔ w253013 I' a b
    rw [w379032, w379032, hg]
    simp only [w063112.w807743]
    exact ⟨fun H m hm => hinv m ▸ H (w066047 τ m) ((key _).2 (by rwa [hinv])),
      fun H n hn => H _ ((key n).1 hn)⟩
  · change v187697 I (g.1.symm a) (g.1.symm b) ↔ v187697 I' a b
    rw [w354858, w354858, hg]
    simp only [w063112.w807743]
    exact ⟨fun H m hm =>
      hinv m ▸ H (w066047 τ m) fun h => hm (by simpa [hinv] using (key _).1 h),
      fun H n hn => H _ fun h => hn ((key n).2 h)⟩

theorem w971188 {I I' : Finset v642603} {x x' : w142571 v642603} (h : x.w892331 I) (h' : x'.w892331 I')
    (hd : Disjoint I I') (a b : ℝ) :
    w553964 ((W.F x).step a ⊓ (W.F x').step b) = w553964 ((W.F x).step a) * w553964 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact w914921 (L := W.M.Sub Unit) hn (W.w914592 h h' hd) a b

theorem w934816 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) :
    ∃ (g : ℕ → w328301) (J : ℕ → Finset v642603), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).w892331 (J i) := by
  obtain ⟨σ, J, hc, -⟩ := w235487 (Finset.disjoint_empty_left I) ∅
  exact ⟨σ, J, hc.w821279, fun i =>
    h.move (w750710 (hc.w800454 i)).1 (w750710 (hc.w800454 i)).2⟩

theorem w584173 {J : ℕ → Finset v642603} (h : Pairwise fun i j => Disjoint (J i) (J j))
    (N : ℕ) : Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.mp hi).ne

theorem w528268 {x : w142571 v642603} (h : x.v818032) : w521195 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, w513829, hgx⟩ := w934816 hI
  have w399197 : ∀ i, g i • W.F x = W.F (w142571.move (g i : Equiv.Perm w131897) x) :=
    fun i => W.w692932 (g i) ⟨I, hI⟩
  have hsum : ∀ n, ∃ y : w142571 v642603, y.w892331 ((Finset.range n).biUnion J) ∧
      w080701.w502595 (fun i => g i • W.F x) n = W.F y := by
    intro n; induction n with
    | zero => exact ⟨w142571.v665726, w142571.w413883, by rw [W.w646749]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (w142571.move (g n : Equiv.Perm w131897) x), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (w584173 w513829 n)
      · rw [W.add _ _ _ _ hy (hgx n) (w584173 w513829 n), ← hy', ← w399197]; rfl
  refine w896056 g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', w399197]
  exact W.w914592 hy (hgx N) (w584173 w513829 N)

theorem w191812 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) {y : W.M.F}
    (hy : w117804 W I y) : w530770 (W.F x) y = 0 := by
  refine w730136 (w528268 ⟨I, h⟩) (w731240 h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩
  rw [w338052 fun a => by rw [inf_comm, mul_comm]; exact w971188 h hx' hd a b,
    (W.w292090 ⟨I, h⟩).1, mul_zero]

def w409934 (U : W.M.Sub Unit) : W.M.F := (w560912.v777704 U).v933416 (-w553964 U)

private theorem w552064 (U V : W.M.Sub Unit) :
    w530770 (w560912.v777704 U) (w409934 V) = w553964 (U ⊓ V) - w553964 U * w553964 V := by
  rw [w409934, w560912.w744319, w560912.w229852, w560912.w489059]
  change val (U ⊓ V) + -w553964 V * val U = val (U ⊓ V) - val U * w553964 V; ring

theorem w044141 (g : w328301) (U : W.M.Sub Unit) : g • w409934 U = w409934 ((W.act.hom g).app Unit U) :=
  w560912.ext <| funext fun a => by
    simp only [w058570.v050755, w058570.w372066, w409934, w560912.w328518, w560912.w340612,
      W.w610832 g Unit U]
    split_ifs <;> first | rfl | exact v747052.Hom.w922136 _ | exact v747052.Hom.w696044 _

theorem w978431 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    w600593 (w409934 U) S = w553964 (M := W.M) (S ⊓ U.pow ι) - w553964 S * w553964 U := by
  rw [w409934, w961462]; ring

theorem w550778 (U : W.M.Sub Unit) (y : W.M.F) :
    w530770 (w409934 U) y = w530770 (w560912.v777704 U) y - w553964 U * y.v463997 := by
  rw [w409934, w560912.w129695]; ring

theorem w801167 {U V : W.M.Sub Unit} (h : w553964 (U ⊓ V) = w553964 U * w553964 V) :
    w530770 (w409934 U) (w409934 V) = 0 := by
  rw [w550778, w552064, h, w409934, w560912.w669734, w560912.w489059,
    show w357961.v296260 (W.M.Sub Unit) = 1 from W.mass]
  change w553964 U * w553964 V - w553964 U * w553964 V - w553964 U * (w553964 V + -w553964 V * 1) = 0
  ring

theorem w122316 {I : Finset v642603} {y : W.M.F} (h : w964890 I y) (a : ℝ) :
    w964890 I (w409934 (y.step a)) := by
  intro g I' hg hd
  rw [w044141, ← w760627, h g I' hg hd]

theorem w442813 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) (a : ℝ) {y z : W.M.F}
    (hy : w117804 W I y) (hz : w117804 W I z) :
    w530770 (w409934 ((W.F x).step a)) (y ⊞₂ z) =
      w530770 (w409934 ((W.F x).step a)) y + w530770 (w409934 ((W.F x).step a)) z := by
  have hF : w530770 (W.F x) (y ⊞₂ z) = w530770 (W.F x) y + w530770 (W.F x) z := by
    rw [w191812 h ((w720760 I).1.box y hy z hz), w191812 h hy, w191812 h hz, add_zero]
  rw [w550778, w550778, w550778, w560912.w115079, w560912.w801736 hF a]; ring

variable [W.IsDense]

theorem w717445 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) (a : ℝ) :
    w521195 (w409934 ((W.F x).step a)) := by
  obtain ⟨g, J, w513829, hgx⟩ := w934816 h
  have hz : ∀ i, g i • w409934 ((W.F x).step a) = w409934 ((W.F (w142571.move (g i) x)).step a) :=
    fun i => by rw [w044141, W.w844495 (g i) x a ⟨I, h⟩]
  have off : ∀ {N i}, i ≠ N → w117804 W (J N) (g i • w409934 ((W.F x).step a)) := fun hi => by
    rw [hz]
    exact w964890.v187697 (w122316 (w622954 (hgx _)) a) (w513829 hi.symm)
  refine w896056 g fun N => ?_
  rw [w044525, hz N]
  suffices ∀ n ≤ N, w530770 (w409934 ((W.F (w142571.move (g N) x)).step a))
      (w080701.w502595 (fun i => g i • w409934 ((W.F x).step a)) n) = 0 from this N le_rfl
  intro n hn
  induction n with
  | zero => exact w087532 _
  | succ n ih =>
    rw [w080701.w502595, w442813 (hgx N) a
      (w848504.w502595 (w720760 _).1 fun i hi => off (by omega))
      (off (by omega)), ih (by omega), hz n,
      w801167 (w971188 (hgx N) (hgx n) (w513829 (by omega)) a a), add_zero]

theorem w849817 {I : Finset v642603} {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F I)
    {S : W.M.Sub ι} (hS : w788341 W I S) : w553964 (M := W.M) (S ⊓ U.pow ι) = w553964 S * w553964 U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := v747052.Sub.pow ι ((W.F x).step a)
  set l := w553964 ((W.F x).step a)
  have word : ∀ B, v747052.v968609 (w516530 W I) ι B → w553964 (B ⊓ X) = w553964 B * l := fun B hB =>
    sub_eq_zero.1 <| (w978431 _ B).symm.trans <| w810014 (w717445 hx a)
      (w122316 (w622954 hx) a) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [w552064, w971188 hx' hx hd.symm b a, sub_self]) hB
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |w553964 (S ⊓ X) - w553964 (B ⊓ X)| ≤ _ :=
    (w919496.w318761 _ _).trans (w919496.w899867 S B X)
  have h2 : |w553964 S - w553964 B| * |l| ≤ _ :=
    mul_le_mul_of_nonneg_right (w919496.w318761 S B) (abs_nonneg l)
  have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |l|)).1 hd
  nlinarith [abs_sub (w553964 (S ⊓ X) - w553964 (B ⊓ X)) ((w553964 S - w553964 B) * l), abs_mul (w553964 S - w553964 B) l,
    congrArg abs (show w553964 (S ⊓ X) - w553964 S * l = w553964 (S ⊓ X) - w553964 (B ⊓ X) - (w553964 S - w553964 B) * l by
      rw [word B hB]; ring)]

theorem w540557 {I : Finset v642603} {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x)
    (hy : w117804 W I y) : w530770 x y = 0 := by
  refine w730136 hN hx (fun U hU => ?_) hy
  obtain ⟨I', hd, hU⟩ := hU
  rw [w338052 (fun a => ?_), w842465 hN, mul_zero]
  simpa [v747052.Sub.w972527, inf_comm, mul_comm] using w849817 hU (w964890.v187697 hx hd.symm a)

end w357961.w080701
