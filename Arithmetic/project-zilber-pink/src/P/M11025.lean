module

public import P.M75846
public import P.M68071

namespace w357961.w534253.w357961.w075803
export _root_.w357961.w075803 (w832196)
end w357961.w534253.w357961.w075803
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803.w284437
open _root_.w357961 _root_.w357961.w075803
open w903466 w357961.w080701
open _root_.w357961.w080701
variable {K : Type} [Field K] (W : w058570 K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem w150457 {Γ : Type} (Z : w131897 → Γ) : w501155 W l Z = l • w851296 W Z := rfl
omit [Field K] in
theorem w460177 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : w131897 → Γ} (h : w369767 E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (w069986 : Function.Surjective f) : w369767 fun ω => f (E ω) :=
  h.comp (w904530 (AddMonoidHom.mk' f add) w069986)
section w206550
variable {U V : w131897 → ZMod q}

theorem w008563 (h : w369767 U) : w903466.w225675 (w501155 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [w982186 W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem w082672 (h : w369767 (v908891 U V)) : w369767 (U + V) :=
  w460177 h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem w144218 (h : w369767 (v908891 U V)) : w501155 W l U ⊞₂ w501155 W l V = w501155 W l (v908891 U V) := by
  rw [w150457, w150457, w150457, (w878789 (w250976.1 h).2.2).1, w658576]
theorem w319942 (ho : Odd q) (h : w369767 (v908891 U V)) :
    w501155 W l (U - V) ⊞₂ w501155 W l (U + V) = w501155 W l U ⊞₂ w501155 W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : w369767 (v908891 (U - V) (U + V)) := w460177 h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [w144218 W l h, w144218 W l h', w501155, w501155]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := v908891 U V x) (b := v908891 U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem w344137 {U' V' : w131897 → ZMod q} (h : w369767 (v908891 U V)) (h' : w369767 (v908891 U' V')) :
    w903466.w225675 (w881442 p (w501155 W l U') (w501155 W l (U' + V')) (w501155 W l V')) =
      w903466.w225675 (w881442 p (w501155 W l U) (w501155 W l (U + V)) (w501155 W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    w063112.w058781 h.1 h'.1 (w063112.w664926 h h')
  rw [show w205776 g U + w205776 g V = w205776 g (U + V) from rfl, ← w848454 W g l (w082672 h).1,
    ← w848454 W g l (w063112.w812984 h).1,
    ← w848454 W g l (w063112.w949131 h).1, ← w696301, w903466.w225675, w903466.w225675]
  exact (congrArg (dist _) (w834850 g).symm).trans (dist_smul g _ 0)
end w206550

section w851305
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem w491779 (a : ℕ) : w851296 W (v724479 q a) = W.F (w142571.F (w253013 {v558972 q a})) := by
  rw [w851296, w063112.w420725.1 (w583069 hq a)]
theorem w055611 (a : ℕ) : w560912.w880964 (w501155 W l (v724479 q a)) (l • w457746 W {v558972 q a}) := by
  rw [w150457, w491779 hq]
  exact (W.w562655 _).smul l
private theorem w880177 {a b : ℕ} (h : a ≠ b) :
    w903466.w530770 (w501155 W l (v724479 q a)) (w501155 W l (v724479 q b)) = 0 := by
  rw [w150457, w150457, w491779 hq, w491779 hq, w335579, W.w914592 (w142571.w861120 le_rfl)
    (w142571.w861120 le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem w183244 {a b : ℕ} (h : a ≠ b) :
    w560912.w746031 (w501155 W l (v724479 q a)) (l • w457746 W {v558972 q a}) (w501155 W l (v724479 q b)) := by
  rw [(w055611 l hq a).w584887, w880177 l hq h.symm, w150457, w491779 hq, w335579, w457746,
    W.w914592 (w142571.w861120 le_rfl) (w142571.w566887 le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end w851305

def v489398 (X Y Z : w131897 → ZMod q) : Fin 4 → Fin 4 → w131897 → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem w641631 (X Y Z : w131897 → ZMod q) (i j : Fin 4) : v489398 X Y Z i j = v489398 X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem w849853 (hq : 2 ≤ q) (ho : Odd q) {U V : w131897 → ZMod q} (h : w369767 (v908891 U V)) :
    w903466.w225675 (w881442 2 (w501155 W l U) (w501155 W l (U + V)) (w501155 W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : w369767 fun ω (α : Fin 3) => ![v724479 q 0, v724479 q 1, v724479 q 2] α ω := by
    convert w750216 hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := w682657 2 (w055611 (W := W) l hq 0) (w055611 l hq 1) (w055611 l hq 2)
    (w183244 l hq (by decide : 1 ≠ 0)) (w183244 l hq (by decide : 2 ≠ 0))
    (w183244 l hq (by decide : 2 ≠ 1)) (w880177 l hq (by decide : 0 ≠ 1))
    (w880177 l hq (by decide : 2 ≠ 0)) (w880177 l hq (by decide : 2 ≠ 1))
  have w951961 := w880177 (W := W) l hq (by decide : 0 ≠ 1)
  have w009440 := w880177 (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := w880177 (W := W) l hq (by decide : 1 ≠ 2)
  generalize v724479 q 0 = X at *
  generalize v724479 q 1 = Y at *
  generalize v724479 q 2 = Z at *
  have P₀ : w369767 (v908891 (X - Z) (Y - X)) := w460177 hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : w369767 (v908891 (X - Z) (Y + Z)) := w460177 hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : w369767 (v908891 (Y - Z) (X + Z)) := w460177 hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : w369767 (v908891 (Y - X) (X + Z)) := w460177 hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : w369767 (v908891 X Z) := w460177 hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : w369767 (v908891 Y Z) := w460177 hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : w369767 (v908891 Y X) := w460177 hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := w344137 W l 2 h P₀
  have e₁ := w344137 W l 2 h P₁
  have e₂ := w344137 W l 2 h P₂
  have e₃ := w344137 W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := w832196 W.mass (fun i j => w501155 W l (v489398 X Y Z i j))
    fun i j => congrArg (w501155 W l) (w641631 X Y Z i j)
  simp only [v489398, Matrix.cons_val] at c
  rw [w319942 W l ho A, w319942 W l ho B, w319942 W l ho C,
    w661912 (w501155 W l Y) (w501155 W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : w131897 → ZMod q} (hE : w369767 E) => w008563 W l hE
  linarith [w909958 (w501155 W l X) (w501155 W l Z), w909958 (w501155 W l Y) (w501155 W l Z),
    w909958 (w501155 W l X) (w501155 W l Y), n (w063112.w812984 A),
    n (w063112.w949131 A), n (w063112.w812984 B),
    n (w063112.w812984 P₀), n (w063112.w949131 P₀),
    n (w063112.w949131 P₁), n (w063112.w812984 P₂),
    n (w063112.w949131 P₂), n (w082672 C)]
end w357961.w534253.w357961.w075803.w284437
