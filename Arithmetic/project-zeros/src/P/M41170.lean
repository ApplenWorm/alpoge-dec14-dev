module

public import P.M12880
import P.M03889

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w011344
variable {A B : Type}

structure w725573 (e : v879065 A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace w725573
variable {e e' : v879065 A} {f : v879065 B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l}
  {ψ : B → ∀ l, f.X l}

private theorem w525304 (h : w725573 e φ) : w765066.w725573 e φ := ⟨h.one, h.zero, h.wt⟩

theorem w190328 (h : w725573 e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem w373349 (h : w725573 e φ) (h' : w725573 e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hw : e.w579066 ≤ e'.w579066)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) :
    e.w671985 e' :=
  w765066.w597003 h.w525304 h'.w525304 hd hφ hw

theorem v663963 (h : w725573 e φ) (g : B → A) : w725573 (e.v663963 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : w725573 e φ) (h' : w725573 f ψ) :
    w725573 (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) :=
  let H := h.w525304.mul h'.w525304
  ⟨H.one, H.zero, H.wt⟩

theorem v760593 [Fintype A] (h : w725573 e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (w501155 : ∀ p, A → M p) (q : Q → v297605) :
    w725573 (e.v760593 M w501155 q) fun ω => Sum.rec (φ ω) fun p => w501155 p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = w501155 p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

end w725573

theorem w451212 (I : Finset w656522) (j : ℕ) (x : w142571 w656522) (E : Finset ℝ) :
    w725573 (w936871 I j x E) fun ω => Option.rec ω fun e => ω.w501155 (x e) :=
  let H := w765066.w451212 I j x E
  ⟨H.one, H.zero, H.wt⟩

theorem w279931 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    w725573 (w890221 n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def w694117 [Fintype A] (e e' : v879065 A) : Prop := e.w151290 e' ∧ e'.w151290 e

theorem w694117.up [Fintype A] {e e' : v879065 A} (h : w694117 e e') (c : ℝ) :
    w694117 (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem w694117.mul [Fintype A] [Fintype B] {e e' : v879065 A} {f f' : v879065 B} (h : w694117 e e')
    (h' : w694117 f f') : w694117 (e.mul f) (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem w519740 [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → v879065 A} {a a' : ι → v879065 A} (hb : ∀ k, w694117 (b k) (b' k))
    (ha : ∀ i, w694117 (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (w482381 s b a m).ex F G = (w482381 s b' a' m).ex F G :=
  le_antisymm (w437336 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (w437336 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end w357961.v174784.w011344
