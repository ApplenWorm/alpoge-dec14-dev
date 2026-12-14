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
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : w879198 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    w461013 r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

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
    w670103.w289150 r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', w667054, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨w667054, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem v433296 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.v122109 ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', w667821, -, sq, -⟩ := w196662 h hc hr
  rw [← hr j, w667821.v433296 j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem w072923 (j : J) (c b : ℝ) : ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * w051151 √(G j j) b) := by
  obtain ⟨q, ξ, r', w667821, -, -, norm⟩ := w196662 h hc hr
  rw [w667821.w072923, norm]

theorem w140036 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.v036057 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (w585380 p q s a b) := by
  obtain ⟨_, ξ, r', w667821, gram, sq, -⟩ := w196662 h hc hr
  exact w667821.w140036 ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem w649708 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      w761973 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', w667821, -, -, norm⟩ := w196662 h hc hr
  rw [w667821.w649708 j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem w898106 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      w761973 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', w667821, -, -, norm⟩ := w196662 h hc hr
  rw [w667821.w898106 j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem w929360 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.v122109 ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', w667821, -, sq, -⟩ := w196662 h hc hr
  rw [← hc j, w667821.v433296 j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem w242760 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.v036057 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', w667821, -⟩ := w196662 h hc hr
  exact w667821.w242760 ρ j hy c hε

omit h hc hr in
private theorem w001304 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.v036057 ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.w048140 _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem w938980 (hs : r.w633124) (j : J) {b : ℝ} {u : C} (below : r.w170130 u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', w667821, -⟩ := w196662 h hc hr
  refine (ρ.w774388 hs _ _ _ _).2 ?_
  rintro _ ⟨b'', w549568, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between w549568
  have w174628 : ρ.M.w623087 atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine w670103.w330155 ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [w670103.w511969 hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [w256928.low, univ_fin2] using ρ.w115402 below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.w105734 (((w924590.w623087.v558824 (.of_forall plain)).v617940 w174628).trans
    ((w924590.w623087.v558824 (.of_forall fun _ => w670103.w241182)).trans (w667821.w961459 ρ j c hb)))

theorem w071578 (hs : r.w633124) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : w042823 r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (w938980 h hc hr ρ hs j hu.below hu.kill c) (w001304 ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.v122109 ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.w899563, ρ.w955926, w670103.w511969 hs, sub_zero, hr]
  have w433116 := w670103.w464834 ρ.M.tow924590 le_sup_right le (w072923 h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (w670103.w720853 r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at w433116
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 w433116))

omit h hr in
private theorem w880610 (hs : r.w633124) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.w173425 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have w688782 : ∀ y ≥ (0 : ℝ), ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.w048140 _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using w688782 0 le_rfl
  have w174628 : ρ.M.w623087 atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine w670103.w330155 ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [w670103.w511969 hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [w256928.high, univ_fin2] using ρ.w133585 below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have w305471 : ρ.M.w623087 atTop (fun _ => ρ.v036057 ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (w924590.w623087.v558824 ((eventually_ge_atTop 0).mono w688782)).trans
      (((w924590.w623087.v558824 (.of_forall fun _ => le_rfl)).v617940 w174628).v479243 (.v558824 (.of_forall fun _ => le_rfl)))
  exact ρ.M.w105734 (((w924590.w623087.v558824 (.of_forall fun _ => plain)).v617940 w305471).trans
    (.v558824 (.of_forall fun y => w670103.w955784 (trace y))))

private theorem w905273 (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * w051151 √(G j j) b)) :
    ρ.M.w623087 (𝓝[>] b) (fun _ => Y) fun b' => ρ.v036057 ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((w670103.w404047 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * w051151 √(G j j) b)
  refine .w848808 (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact w670103.w464834 ρ.M.tow924590 (w001304 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (w670103.w779603 _ _)) (w072923 h hc hr ρ j c b')

theorem w943966 (hs : r.w633124) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : w266022 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => w880610 hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.w281881 ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * w051151 √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [w256928.high] using ρ.w133585 hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.v122109 ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using v433296 h hc hr j le_rfl c 0
    have split := w670103.w957490 ρ.M.tow924590 trace
    rw [ρ.w955926, ρ.w955926, plain, w670103.w511969 hs, sub_zero, ← hc j] at split
    rw [ρ.M.w899563, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (w670103.w720853 r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.w105734 ((w905273 h hc hr ρ j hj above len).trans (.v558824 (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.w105734 ((w905273 h hc hr ρ j hj mono (w072923 h hc hr ρ j c b).le).trans
      (.v558824 (eventually_mem_nhdsWithin.mono above))))

end w180619
end w357961.v174784
