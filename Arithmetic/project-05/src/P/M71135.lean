module

public import P.M77111
public import P.M68071

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w284437
open w903466 w357961.w080701
variable {K : Type} [Field K] (W : w058570 K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem w150457 {Γ : Type} (Z : w131897 → Γ) : w501155 W l Z = l • w851296 W Z := rfl

omit [Field K] in
theorem w460177 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : w131897 → Γ} (h : w369767 E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (w069986 : Function.Surjective f) : w369767 fun ω => f (E ω) :=
  h.comp (w904530 (AddMonoidHom.mk' f add) w069986)

section w206550
variable {U V : w131897 → ZMod q}

theorem w008563 (h : w369767 U) : w903466.w225675 (w501155 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [w982186 W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem w082672 (h : w369767 (v908891 U V)) : w369767 (U + V) :=
  w460177 h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem w144218 (h : w369767 (v908891 U V)) : w501155 W l U ⊞₂ w501155 W l V = w501155 W l (v908891 U V) := by
  rw [w150457, w150457, w150457, (w878789 (w250976.1 h).2.2).1, w658576]

theorem w319942 (ho : Odd q) (h : w369767 (v908891 U V)) :
    w501155 W l (U - V) ⊞₂ w501155 W l (U + V) = w501155 W l U ⊞₂ w501155 W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have w405995 : w369767 (v908891 (U - V) (U + V)) := w460177 h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [w144218 W l w405995, w144218 W l h, w150457, w150457]
  exact congrArg _ (w715882 (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem w344137 {U' V' : w131897 → ZMod q} (h : w369767 (v908891 U V)) (h' : w369767 (v908891 U' V')) :
    w903466.w225675 (w881442 p (w501155 W l U') (w501155 W l (U' + V')) (w501155 W l V')) =
      w903466.w225675 (w881442 p (w501155 W l U) (w501155 W l (U + V)) (w501155 W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : w205776 g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : w205776 g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := w250976.1 h
  rw [← w848454 W g l hU.1, ← w848454 W g l hV.1, show w205776 g U + w205776 g V = w205776 g (U + V) from rfl,
    ← w848454 W g l (w082672 h).1, ← w696301, w903466.w225675, w903466.w225675, ← _root_.dist_smul g (w881442 p _ _ _), w834850]
end w206550

section w851305
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem w491779 (a : ℕ) : w851296 W (v724479 q a) = W.F (w142571.F (w253013 {v558972 q a})) :=
  congrArg (fun Y => W.F (w142571.F Y)) (w583069 hq a)

theorem w055611 (a : ℕ) : w560912.w880964 (w501155 W l (v724479 q a)) (l • w457746 W {v558972 q a}) := by
  rw [w150457, w491779 hq]
  exact (W.w562655 _).smul l

theorem w183244 {a b : ℕ} (h : a ≠ b) :
    w560912.w746031 (w501155 W l (v724479 q a)) (l • w457746 W {v558972 q a}) (w501155 W l (v724479 q b)) := by
  have hd : Disjoint ({v558972 q a} : Finset v642603) {v558972 q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have w990904 := W.w096182 w142571.w413883 (w142571.w861120 (Y := w253013 {v558972 q b}) le_rfl) hd
  rw [w142571.add_comm', w142571.w020905] at w990904
  rw [w150457, w150457, w491779 hq, w491779 hq]
  exact (W.w562655 _).w305559 ((W.w562655 _).w426290 w990904 l) l
end w851305

def v489398 (X Y Z : w131897 → ZMod q) : Fin 4 → Fin 4 → w131897 → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem w641631 (X Y Z : w131897 → ZMod q) (i j : Fin 4) : v489398 X Y Z i j = v489398 X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem w849853 (hq : 2 ≤ q) (ho : Odd q) {U V : w131897 → ZMod q} (h : w369767 (v908891 U V)) :
    w903466.w225675 (w881442 2 (w501155 W l U) (w501155 W l (U + V)) (w501155 W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have w405995 : w369767 fun ω (α : Fin 3) => v724479 q α ω := w750216 hq Fin.valEmbedding
  set X := v724479 q 0
  set Y := v724479 q 1
  set Z := v724479 q 2
  have p₀ : w369767 (v908891 (X - Z) (Y - X)) := w460177 w405995 (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : w369767 (v908891 (X - Z) (Y + Z)) := w460177 w405995 (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : w369767 (v908891 (Y - Z) (X + Z)) := w460177 w405995 (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : w369767 (v908891 (Y - X) (X + Z)) := w460177 w405995 (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have w742726 : w369767 (v908891 X Z) := w460177 w405995 (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have w522296 : w369767 (v908891 Y Z) := w460177 w405995 (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have w130497 : w369767 (v908891 Y X) := w460177 w405995 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := w344137 W l 2 h p₀
  have t₁ := w344137 W l 2 h p₁
  have t₂ := w344137 W l 2 h p₂
  have t₃ := w344137 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : w131897 → ZMod q}, w369767 (v908891 A B) → w903466.w225675 (w501155 W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => w008563 W l (w250976.1 h).1
  have snd : ∀ {A B : w131897 → ZMod q}, w369767 (v908891 A B) → w903466.w225675 (w501155 W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => w008563 W l (w250976.1 h).2.1
  have w775305 : ∀ {A B : w131897 → ZMod q}, w369767 (v908891 A B) → w903466.w530770 (w501155 W l A) (w501155 W l B) = 0 := fun h => by
    rw [w150457, w150457, w335579, (w878789 (w250976.1 h).2.2).2, mul_zero]
  have h₀ := w682657 2 (w055611 (W := W) l hq 0) (w055611 l hq 1) (w055611 l hq 2)
    (w183244 l hq (by decide)) (w183244 l hq (by decide)) (w183244 l hq (by decide))
    ((w903466.w044525 _ _).trans (w775305 w130497)) ((w903466.w044525 _ _).trans (w775305 w742726))
    ((w903466.w044525 _ _).trans (w775305 w522296))
  have count := w832196 W.mass (fun i j => w501155 W l (v489398 X Y Z i j)) fun i j => by rw [w641631]
  simp only [v489398, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, w319942 W l ho w742726, w319942 W l ho w522296, w319942 W l ho w130497,
    w661912 (w501155 W l Y) (w501155 W l X), h₀, w909958, w909958, w909958, w775305 w742726, w775305 w522296,
    w903466.w044525, w775305 w130497, fst w742726, fst w522296, snd w742726, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    w008563 W l (w082672 w130497)] at count
  linarith

end w357961.w075803.w284437
