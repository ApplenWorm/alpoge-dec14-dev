module

public import P.M35644

import P.M69934

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

open w903466

variable {K : Type} [Field K]
structure w098372 (W : w058570 K) where
  M : w322504.{0} K
  φ : M.tov747052.Hom W.M.tov747052
  w990904 : w322504.w289513 φ
  F : w142571 v642603 → M.F
  map_F : ∀ x : w142571 v642603, x.v818032 → w322504.w842033 φ (w990904 Unit) (F x) = W.F x
  act : w322504.w696799 (w354531 v642603) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace w098372
variable {W : w058570 K} (b : w098372 W)
theorem w454703 {x : w142571 v642603} (h : x.v818032) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem v439727 : Function.Injective (w322504.w842033 b.φ (b.w990904 Unit)) :=
  (w322504.w483992 _ _).injective
theorem v296260 : b.M.v296260 = 1 := b.w990904.v296260.symm.trans W.mass
theorem w844495 (g : w354531 v642603) (x : w142571 v642603) (a : ℝ) (h : x.v818032) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  w322504.w289513.v109856 b.w990904 <| by
    rw [b.map_act, b.w454703 h, W.w844495 g x a h, b.w454703 (w982588.move h g.2)]
theorem w670360 {x x' : w142571 v642603} (h : x.v818032) (h' : x'.v818032) (a a' : ℝ) :
    w322504.w553964 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      w322504.w553964 (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.w454703 h, ← b.w454703 h', ← v747052.Hom.w102243, b.w990904]
theorem v113546 : w159699 w142571.v818032 b.F := fun I x x' hx hx' => by
  simpa only [b.w670360 hx hx'] using W.chain I x x' hx hx'
theorem v666667 (x x' : w142571 v642603) (h : x.v818032) (h' : x'.v818032) : ∃ p q r, ∀ a a',
    w322504.w553964 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = w585380 p q r a a' := by
  simpa only [b.w670360 h h'] using W.normal x x' h h'
theorem v563462 (ξ : ℝ≥0) (x : w142571 v642603) (hξ : ξ ≠ 0) (h : x.v818032) :
    b.F (x.v563462 ξ) = ξ • b.F x := b.v439727 <| by
  rw [b.map_F _ (w982588.scale h (NNReal.coe_pos.2 hξ.bot_lt)), w322504.w919229,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset v642603) (x x' : w142571 v642603) (h : x.w892331 I) (h' : x'.w892331 I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.v439727 <| by
  rw [w322504.w127528, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset v642603) (x : w142571 v642603) (h : x.w892331 I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (w142571.F (w253013 I))) ⊞₂ b.F x := b.v439727 <| by
  rw [w322504.w127528, w322504.w919229, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, w142571.w861120 le_rfl⟩, W.lift ϱ I x h]
theorem w893645 {x x' : w142571 v642603} (h : x.v818032) (h' : x'.v818032) :
    dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (w322504.w483992 _ _).dist_eq]
theorem w453896 (ϱ : ℝ≥0) (I : Finset v642603) (x x' : w142571 v642603) (h : x.w892331 I)
    (h' : x'.w892331 I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.w893645 ⟨I, h.lift ϱ.coe_nonneg⟩ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.w453896 ϱ I x x' h h',
    b.w893645 ⟨I, h⟩ ⟨I, h'⟩]
theorem w612648 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → w142571 v642603}
    (h : ∀ i, (y i).v818032) (a : κ → ℝ) :
    w322504.w553964 (M := b.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((b.F (y i)).step (a i))) =
      w322504.w553964 (M := W.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.w990904 ρ, b.w990904.w962411]
  simp only [v747052.Hom.w294839, b.w454703 (h _)]
theorem v440608 {m : ℕ} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → w142571 v642603) (a : κ → ℝ) (h : ∀ i j, (x i j).w892331 (c.I j)) :
    w322504.w553964 (M := b.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      w322504.w553964 (M := b.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i)
        ((b.F (w142571.w849374 (List.ofFn (x i)))).step (a i))) :=
  (b.w612648 v (fun i => (c.w908295 (h i)).1) a).trans <| (W.power c v x a h).trans
    (b.w612648 v (fun i => (c.w908295 (h i)).2) a).symm
def v452872 : w058570 K where
  M := b.M
  mass := b.v296260
  F := b.F
  act := b.act.tow696799
  w610832 := b.act.w553964
  w844495 := b.w844495
  chain := b.v113546
  normal := b.v666667
  scale := b.v563462
  add := b.add
  lift := b.lift
  w453896 := b.w453896
  power := b.v440608
theorem v359029 (g : w354531 v642603) (y : b.v452872.M.F) :
    w322504.w842033 b.φ (b.w990904 Unit) (g • y) = g • w322504.w842033 b.φ (b.w990904 Unit) y :=
  w560912.ext (funext fun a => b.map_act g Unit (y.step a))
theorem w610432 : ∀ U ∈ W.v160903, ∃ V ∈ b.v452872.v160903, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ => ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.w454703 hx a⟩
theorem w112815 {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.w056596 W.v160903 ι) :
    b.v452872.M.w056596 b.v452872.v160903 ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := w322504.w718762 b.φ b.w610432 hB
    ⟨A', hA', (w322504.w346664 b.φ (b.w990904 ι) A A').symm.trans_lt (e ▸ hd)⟩
end w098372
theorem w171239 (W : w058570 K) :
    ∃ b : w098372 W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.w056596 W.v160903 ι := by
  classical
  have hF (x : w142571 v642603) (hx : x.v818032) :
      W.F x ∈ Set.range (w322504.w842033 (W.M.w831806 W.v160903) (w322504.w602670 Unit)) := by
    rw [w322504.w925450]; exact fun a => w322504.w684433 (v747052.v968609.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := w322504.w696799.w211147 (𝒰 := W.v160903) (⟨W.act, W.w610832⟩ : w322504.w696799 _ W.M)
    fun g U hU => w322504.w684433 (w058570.v968609.v089970 (v747052.v968609.gen hU) g)
  exact ⟨⟨W.M.gen W.v160903, W.M.w831806 W.v160903, w322504.w602670,
    fun x => if h : x.v818032 then (hF x h).choose else 0,
    fun x hx => by simpa [hx] using (hF x hx).choose_spec, act, hact⟩,
    fun ι _ => w322504.w242669⟩
end w357961.w080701
