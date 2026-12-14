module

public import P.M03255

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066

variable {A B ι κ : Type}

structure w725573 (e : v879065 A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : v879065 B) (φ : B → A) : v879065 A := { e with T := Function.extend φ e.T 0 }

private theorem w487195 {e : v879065 A} (h : ∀ l x, e.wt l x = 0) (x : ∀ l, e.X l) : e.v764731 x = e.w579066 := by
  simp [v879065.v764731, h]

open Classical in
private def w296601 (e : v879065 B) (e' : v879065 A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    v324924 ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset v297605)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem w162475 {e : v879065 B} {e' : v879065 A} {φ : B → A} (hφ : Function.Injective φ) {ψ : B → ∀ l, e.X l}
    (he : w725573 e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0) (w313712 : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (w829616 : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) → ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (w833458 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w579066 ≤ e'.w579066) : (push e φ).w671985 e' := by
  classical
  refine Relation.ReflTransGen.single ⟨hd, w296601 e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · have key : ∀ x', (∏ z, (w296601 e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 → ∃ β, α = φ β ∧ x' = ψ' β := by
      intro x' h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have h₀ := prod_ne_zero_iff.1 h₁ ⟨0, mem_insert_self _ _⟩ (mem_univ _)
      obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 h₀).1
      exact w829616 α x' β₀ h₂ hβ₀
    by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => by
        by_contra h
        obtain ⟨β', h₁, h₂⟩ := key x' h
        exact hx' (hφ h₁ ▸ h₂)]
      change Function.extend φ e.T 0 (φ β) x = _
      rw [hφ.extend_apply, w313712, mul_one]
      by_cases hx : x = ψ β
      · subst hx
        exact (he.one β).trans (prod_eq_one fun z _ => ite_eq_left ⟨β, fun l _ => rfl, fun _ _ => rfl⟩).symm
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        refine (he.zero β x hx).trans
          (prod_eq_zero (mem_univ ((w296601 e e' ψ ψ').p l)) (ite_eq_right ?_)).symm
        rintro ⟨β', h₁, h₂⟩
        exact hl ((h₁ l rfl).trans (w833458 l β β' h₂).symm)
    · change Function.extend φ e.T 0 α x = _
      rw [Function.extend_apply' _ _ _ hα]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_contra h
      obtain ⟨β, h₁, -⟩ := key x' h
      exact hα ⟨β, h₁.symm⟩
  · rw [w487195 (e := push e φ) he.wt, w487195 hwt]
    exact hw

theorem w475498 (e : v879065 A) : push e id = e := by
  unfold push
  rw [Function.extend_id]

theorem w725573.w371020 {e : v879065 A} {ψ} (h : w725573 e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem w597003 {e e' : v879065 A} {ψ ψ'} (he : w725573 e ψ) (w681963 : w725573 e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (w833458 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w579066 ≤ e'.w579066) : e.w671985 e' := by
  have := w162475 Function.injective_id he ψ' w681963.wt w681963.one
    (fun α _ _ h _ => ⟨α, rfl, w681963.w371020 h⟩) hd w833458 hw
  rwa [w475498] at this

namespace w725573
variable {e : v879065 A} {ψ : A → ∀ l, e.X l} {e' : v879065 B} {ψ' : B → ∀ l, e'.X l}

theorem v425603 (A : Type) [Fintype A] : w725573 (v879065.v425603 A) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right fun H => h (funext fun _ => H)
  wt _ _ := rfl

theorem up (h : w725573 e ψ) (c : ℝ) : w725573 (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem v388146 (h : w725573 e ψ) : w725573 e.v388146 ψ := ⟨h.one, h.zero, h.wt⟩
theorem v563462 (h : w725573 e ψ) (t : ℝ) : w725573 (e.v563462 t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem v663963 (h : w725573 e ψ) (f : B → A) : w725573 (e.v663963 f) fun β => ψ (f β) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : w725573 e ψ) (h' : w725573 e' ψ') :
    w725573 (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := by
    by_contra H
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 H
    refine hx (funext ?_)
    rintro (l | l)
    exacts [congrFun (h.w371020 h₁) l, congrFun (h'.w371020 h₂) l]
  wt := by
    rintro (l | l) x
    exacts [h.wt l x, h'.wt l x]

theorem v361912 {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, v879065 (A p)} {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, w725573 (e p) (ψ p)) : w725573 (v879065.v361912 e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one _
  zero ω x hx := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ l.1) ((h l.1).zero _ _ fun H => hl (congrFun H l.2))
  wt l x := (h l.1).wt l.2 x

end w725573

private theorem w499659 (a : ι → v879065 B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ) (i : ι) (β : B) :
    (v879065.w683382 fun i => push (a i) φ).T (i, φ β) = (v879065.w683382 a).T (i, β) := by
  funext z
  simp only [v879065.w683382, push, hφ.extend_apply]

private theorem w652688 (a : ι → v879065 B) [Fintype ι] {φ : B → A} (i : ι) {α : A} (hα : α ∉ Set.range φ) :
    (v879065.w683382 fun i => push (a i) φ).T (i, α) = 0 := by
  funext z
  simp only [v879065.w683382, push, Function.extend_apply' _ _ _ hα, w930260.w088085, Pi.zero_apply, ite_self, sum_const_zero]

theorem w710641 [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → v879065 B) (a : ι → v879065 B) (m : Matrix κ ι ℚ) :
    (w482381 s b a m).ex F G = Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (w482381 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  classical
  have hT : (w482381 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T = (w482381 s b a m).T := by
    funext z
    simp only [w482381, w930260.up, v796793, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun k _ => (Fintype.sum_of_injective φ hφ _ _ (fun α hα => ?_) fun β => ?_).symm
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact congrFun (w652688 b k hα) _
    · simp only [w499659 _ hφ]
      rfl
  have h : (w482381 s (fun k => push (b k) φ) (fun i => push (a i) φ) m) =
      ((w482381 s b a m).w488279 (w482381 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T).up
        (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [w482381, w930260.up, w930260.w488279, v796793, v879065.w683382, push]
    congr 1
    ring
  rw [h, hT, w930260.w079485, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

end w357961.v174784.w765066
