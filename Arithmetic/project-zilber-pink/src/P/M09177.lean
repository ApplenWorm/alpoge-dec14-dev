module
public import P.M35644

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace w560912
variable {L L' : Type*} [w694147 L] [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def w063566 (x y : w560912 L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem w063566.v930172 {x y : w560912 L} (h : w063566 f x y) :
    dist (v470658 f w573381 ht x) (v470658 f w573381 ht y) = dist x y := by
  have e : w663959 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w663959 x y :=
    w562734 _ _ fun a b => by
      rw [w076839]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [w560912.w375710, w560912.w375710, e])

theorem w063566.w749858 {x y : w560912 L} (h : w063566 f x y) :
    v470658 f w573381 ht (x ⊞₂ y) = v470658 f w573381 ht x ⊞₂ v470658 f w573381 ht y :=
  w615912 f w573381 ht (h.v930172 w573381 ht)

include w573381 ht in
theorem w063566.v391426 {x y : w560912 L} (h : w063566 f x y) (t : ℝ≥0) : w063566 f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [v050755, w994537, ↓reduceIte, w683294]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, w573381]
    · rw [w309117 f w573381, bot_inf_eq, bot_inf_eq, w694147.val_bot, w694147.val_bot]
  · rw [w927538 t0]
    exact h _ b
end w560912

namespace w058570
variable {K K' : Type} [Field K] [Field K'] (A : w058570 K)

structure v660065 (N : w322504.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : w322504.w696799 (w354531 v642603) N) : Prop where
  w553964 : ∀ S, w322504.w553964 (f S) = w322504.w553964 S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : w142571 v642603, x.v818032 → x'.v818032 → w560912.w063566 f (A.F x) (A.F x')
  power : ∀ {m} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → w142571 v642603) (a : κ → ℝ), (∀ i j, (x i j).w892331 (c.I j)) →
    w322504.w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      w322504.w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => v r i)
        (f ((A.F (w142571.w849374 (List.ofFn (x i)))).step (a i))))

variable {A} {N : w322504.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : w322504.w696799 (w354531 v642603) N} (h : A.v660065 N f b)

def v660065.v452872 : w058570 K' where
  M := N
  mass := by
    show w322504.w553964 (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.w553964]
    exact A.mass
  F x := w560912.v470658 f h.w553964 h.top (A.F x)
  act := b.tow696799
  w610832 := b.w553964
  w844495 g x a hx := (h.act g _).trans (congrArg f (A.w844495 g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, w560912.w903514]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).w749858 h.w553964 h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, w142571.w861120 le_rfl⟩ ⟨I, hx⟩).v391426 h.w553964 h.top ϱ
    rw [A.lift ϱ I x hx, k.w749858 h.w553964 h.top, w560912.w903514]
  w453896 ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).v930172 h.w553964 h.top).trans
      ((A.w453896 ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).v930172 h.w553964 h.top).symm)
  power := h.power

end w058570

end w357961
