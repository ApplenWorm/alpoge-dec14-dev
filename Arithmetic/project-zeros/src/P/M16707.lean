module

public import P.M68708
import P.M31330
import P.M13889

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def w180619 (r : w879198 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : w879198 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    w461013 r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure w042823 (r : w879198 C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.w170130 u c₀
  kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : w051151 σ b ≤ r.v122109 ⟨pr 0, 0⟩ ⟨u, 0⟩

structure w266022 (r : w879198 C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.w173425 τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - w051151 σ b ≤ r.v122109 ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace w180619
variable {r : w879198 C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : w180619 r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : w256928 r)
include h hc hr

private theorem w196662 : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : w879198 _ _),
    w670103.w289150 r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem v433296 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.v122109 ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := w196662 h hc hr
  rw [← hr j, hC.v433296 j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem w072923 (j : J) (c b : ℝ) : ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * w051151 √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := w196662 h hc hr
  rw [hC.w072923, hs]

theorem w140036 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.v036057 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (w585380 p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := w196662 h hc hr
  exact hC.w140036 ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem w649708 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      w761973 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := w196662 h hc hr
  rw [hC.w649708 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem w898106 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      w761973 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := w196662 h hc hr
  rw [hC.w898106 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem w929360 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.v122109 ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := w196662 h hc hr
  rw [← hc j, hC.v433296 j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem w242760 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.v036057 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := w196662 h hc hr
  exact hC.w242760 ρ j hy c hε

omit h hc hr in
private theorem w001304 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.v036057 ⟨r₀, 0⟩ (pc j) c b :=
  (w256928.w048140 ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem w938980 (hs : r.w633124) (j : J) {b : ℝ} {u : C} (below : r.w170130 u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := w196662 h hc hr
  refine (w256928.w774388 ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', w549568, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between w549568
  have hK : ρ.M.w623087 atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    w670103.w330155 ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [w670103.w511969 hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (w256928.w115402 ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [w256928.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact w961244.w105734 ρ.M (l := atTop) <|
    ((w924590.w623087.v558824 (Eventually.of_forall hU)).v617940 hK).trans <|
      (w924590.w623087.v558824 (Eventually.of_forall fun _ => w670103.w241182)).trans
        (hC.w961459 ρ j c h1)

theorem w071578 (hs : r.w633124) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : w042823 r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.v036057 ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (w938980 h hc hr ρ hs j hu.below hu.kill c) (w001304 ρ j c b)
  refine le_antisymm hX (w961244.strict _ ?_)
  have w800715 : ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (w072923 h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.v287395 le_sup_left le_rfl))
    rw [w256928.w955926, w670103.w511969 hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at w800715
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.v287395 hX le_rfl).trans (w072923 h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem w880610 (hs : r.w633124) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.w173425 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (w256928.w048140 ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.w623087 atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    w670103.w330155 ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [w670103.w511969 hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.w623087 atTop (fun _ : ℝ => ρ.v036057 ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((w924590.w623087.v558824 (Eventually.of_forall fun _ => le_rfl)).v617940 hK).v479243
    (w924590.w623087.v558824 (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (w256928.w048140 ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have w592256 : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (w256928.w133585 ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [w256928.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact w961244.w105734 ρ.M (l := atTop) <|
    ((w924590.w623087.v558824 (Eventually.of_forall fun _ => h0)).v617940 hX).trans
      (w924590.w623087.v558824 (Eventually.of_forall fun y => w670103.w955784 (w592256 y)))

private theorem w905273 (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * w051151 √(G j j) b)) :
    ρ.M.w623087 (𝓝[>] b) (fun _ => Y) fun b' => ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * w051151 √(G j j) b - Real.exp c * w051151 √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * w051151 √(G j j) b)).sub
      ((w670103.w404047 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine w924590.w623087.w848808 (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact w670103.w464834 ρ.M.tow924590 (w001304 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (w670103.w779603 _ _)) (w072923 h hc hr ρ j c b')

theorem w943966 (hs : r.w633124) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : w266022 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => w880610 hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => w256928.w281881 ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have w592256 : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [w256928.high.eq_1] using
      w256928.w133585 ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := w670103.w957490 ρ.M.tow924590 w592256
  have h1 : r.v122109 ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using v433296 h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - w051151 √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [w256928.w955926, w670103.w511969 hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [w256928.w955926, h1] at e
  refine le_antisymm (w961244.w105734 ρ.M ((w905273 h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (w961244.w105734 ρ.M
    ((w905273 h hc hr ρ j hj hcb (w072923 h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((w924590.w823500 ρ.M.tow924590 (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [w924590.w616425, zero_add]; exact w924590.v287395 _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end w180619
end w357961.v174784
