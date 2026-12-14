module

public import P.M12880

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
variable {e e' : v879065 A} {f : v879065 B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l} {ψ : B → ∀ l, f.X l}

theorem v764731 (h : w725573 e φ) (x) : e.v764731 x = e.w579066 := by simp [v879065.v764731, h.wt]

theorem w190328 (h : w725573 e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω := by
  by_contra hn
  exact hx (h.zero ω x hn)

theorem w373349 (h : w725573 e φ) (h' : w725573 e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (hw : e.w579066 ≤ e'.w579066)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) : e.w671985 e' := by
  classical
  let P : Finset v297605 := univ.image e.d ∪ univ.image e'.d
  let S : v324924 ℚ e.X e'.X e.d e'.d :=
    { Z := P
      place := Subtype.val
      p l := ⟨e.d l, mem_union_left _ (mem_image_of_mem _ (mem_univ l))⟩
      p' l := ⟨e'.d l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
      hp _ := rfl
      hp' _ := rfl
      A z x x' := if ∃ ω, (∀ l, e.d l = z → x l = φ ω l) ∧ ∀ l, e'.d l = z → x' l = φ' ω l then 1 else 0
      loc z x₁ x₂ x₁' x₂' h₁ h₂ := by
        refine if_congr (exists_congr fun ω => and_congr ?_ ?_) rfl rfl
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₁ l (Subtype.ext hl)]
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₂ l (Subtype.ext hl)] }
  refine Relation.ReflTransGen.single ⟨hd, S, fun ω x => ?_, fun _ _ _ _ _ => by rwa [h.v764731, h'.v764731]⟩
  rw [Finset.sum_eq_single (φ' ω) (fun x' _ hx' => by rw [h'.zero ω x' hx', mul_zero]) (by simp), h'.one, mul_one]
  by_cases hx : x = φ ω
  · rw [hx, h.one]
    exact (Finset.prod_eq_one fun z _ => ite_eq_left ⟨ω, fun _ _ => rfl, fun _ _ => rfl⟩).symm
  · rw [h.zero ω x hx]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    refine (Finset.prod_eq_zero (mem_univ (S.p l)) (ite_eq_right ?_)).symm
    rintro ⟨ω', h₁, h₂⟩
    exact hl ((h₁ l rfl).trans (hφ l ω ω' h₂).symm)

theorem v663963 (h : w725573 e φ) (g : B → A) : w725573 (e.v663963 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : w725573 e φ) (h' : w725573 f ψ) :
    w725573 (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) where
  one ω := by
    change e.T ω.1 (φ ω.1) * f.T ω.2 (ψ ω.2) = 1
    rw [h.one, h'.one, mul_one]
  zero ω z hz := by
    change e.T ω.1 (fun l => z (.inl l)) * f.T ω.2 (fun l => z (.inr l)) = 0
    by_contra hn
    refine hz (funext fun l => ?_)
    rcases l with l | l
    · exact congrFun (h.w190328 (left_ne_zero_of_mul hn)) l
    · exact congrFun (h'.w190328 (right_ne_zero_of_mul hn)) l
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, h'.wt l x]

theorem v760593 [Fintype A] (h : w725573 e φ) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (w501155 : ∀ p, A → M p) (q : Q → v297605) : w725573 (e.v760593 M w501155 q) fun ω => Sum.rec (φ ω) fun p => w501155 p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_contra hn
    simp only [v879065.v760593, ite_eq_right_iff, Classical.not_imp] at hn
    refine hz (funext fun l => ?_)
    rcases l with l | p
    · exact congrFun (h.w190328 hn.2) l
    · exact hn.1 p
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, rfl]

end w725573

theorem w451212 (I : Finset w656522) (j : ℕ) (x : w142571 w656522) (E : Finset ℝ) :
    w725573 (w936871 I j x E) fun ω => Option.rec ω fun e => ω.w501155 (x e) where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | e
    exacts [h.1, h.2 e])
  wt _ _ := rfl

theorem w279931 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    w725573 (w890221 n j ξ) fun ω => Option.rec ω ω where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | i
    exacts [h.1, h.2 i])
  wt _ _ := rfl

def w694117 [Fintype A] (e e' : v879065 A) : Prop := e.w151290 e' ∧ e'.w151290 e

theorem w694117.up [Fintype A] {e e' : v879065 A} (h : w694117 e e') (c : ℝ) : w694117 (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem w694117.mul [Fintype A] [Fintype B] {e e' : v879065 A} {f f' : v879065 B} (h : w694117 e e') (h' : w694117 f f') :
    w694117 (e.mul f) (e'.mul f') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem w519740 [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ} (hG : 0 < G)
    {b b' : κ → v879065 A} {a a' : ι → v879065 A} (hb : ∀ k, w694117 (b k) (b' k)) (ha : ∀ i, w694117 (a i) (a' i))
    (m : Matrix κ ι ℚ) : (w482381 s b a m).ex F G = (w482381 s b' a' m).ex F G :=
  le_antisymm (w437336 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (w437336 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end w357961.v174784.w011344
