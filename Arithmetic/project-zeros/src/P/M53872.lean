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

theorem w162475 {e : v879065 B} {e' : v879065 A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : w725573 e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (w313712 : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (w829616 : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (w833458 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w579066 ≤ e'.w579066) : (push e φ).w671985 e' := by
  classical
  have key : ∀ α x x', (∏ z, (w296601 e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := by
    intro α x x' h
    obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    exact w829616 α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, w296601 e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), w313712, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        refine (prod_eq_one fun _ _ => ?_).symm
        exact if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine (prod_eq_zero (mem_univ ((w296601 e e' ψ ψ').p l)) ?_).symm
        simp only [w296601]
        refine if_neg ?_
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (w833458 l β β' h2).symm)
    · rw [show (push e φ).T α x = 0 from congrFun (Function.extend_apply' _ _ _ hα) x]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [v879065.v764731, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem w725573.w371020 {e : v879065 A} {ψ} (h : w725573 e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 fun w713276 => hx (h.zero ω x w713276)

theorem w597003 {e e' : v879065 A} {ψ ψ'} (he : w725573 e ψ) (w681963 : w725573 e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (w833458 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w579066 ≤ e'.w579066) : e.w671985 e' := by
  have := w162475 Function.injective_id he ψ' w681963.wt w681963.one
    (fun α _ _ hx _ => ⟨α, rfl, w681963.w371020 hx⟩) hd w833458 hw
  rwa [push, Function.extend_id] at this

namespace w725573
variable {e : v879065 A} {ψ : A → ∀ l, e.X l} {e' : v879065 B} {ψ' : B → ∀ l, e'.X l}

theorem v425603 (A : Type) [Fintype A] : w725573 (v879065.v425603 A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : w725573 e ψ) (c : ℝ) : w725573 (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem v388146 (h : w725573 e ψ) : w725573 e.v388146 ψ := ⟨h.one, h.zero, h.wt⟩
theorem v563462 (h : w725573 e ψ) (t : ℝ) : w725573 (e.v563462 t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem v663963 (h : w725573 e ψ) (f : B → A) : w725573 (e.v663963 f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : w725573 e ψ) (h' : w725573 e' ψ') :
    w725573 (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.w371020 (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.w371020 (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem v361912 {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, v879065 (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, w725573 (e p) (ψ p)) : w725573 (v879065.v361912 e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx := by
    obtain ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end w725573

private theorem w499659 (a : ι → v879065 B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ)
    (i : ι) (β : B) :
    (v879065.w683382 fun i => push (a i) φ).T (i, φ β) = (v879065.w683382 a).T (i, β) := by
  funext z
  simp only [v879065.w683382, push, hφ.extend_apply]

private theorem w652688 (a : ι → v879065 B) [Fintype ι] {φ : B → A} {p : ι × A}
    (hp : p ∉ Set.range (Prod.map id φ)) (z) : (v879065.w683382 fun i => push (a i) φ).T p z = 0 := by
  obtain ⟨i, α⟩ := p
  simp [v879065.w683382, push, Function.extend_apply' (f := φ) _ _ α fun ⟨β, h⟩ => hp ⟨(i, β), by simp [h]⟩,
    w930260.w088085]

theorem w710641 [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → v879065 B) (a : ι → v879065 B) (m : Matrix κ ι ℚ) :
    (w482381 s b a m).ex F G =
      Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (w482381 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := w482381 s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (w482381 s b a m).T := by
    funext z
    simp only [P', w482381, w930260.up, v796793]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (w652688 b h _)) _) fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (w652688 a h _)) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (congrFun (w499659 b hφ k β) _).symm) (congrFun (w499659 a hφ i α) _).symm
  have h : P' = ((w482381 s b a m).w488279 P'.T).up
      (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [P', w482381, w930260.up, w930260.w488279, v796793, v879065.w683382, push]
    congr 1
    ring
  rw [h, hT, w930260.w079485, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    one_mul]
  rfl

end w357961.v174784.w765066
