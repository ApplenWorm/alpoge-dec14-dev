module

public import P.M15760

@[expose] public section

namespace w357961.v810778.v518328
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : w049791}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (w468266 (Bool ⊕ R) w ⊕ Bool × L → F) → w654877} {c : J → Option (Bool × Fin τ) → F}

def w142759.w056814 (C : w142759 π) (α : J × w812906 (Bool ⊕ R) → F) (r : J × Bool) (μ : w468266 (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), v777704 (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def w142759.w078143 (C : w142759 π) (A : Bool → (w468266 (Bool ⊕ R) w ⊕ Bool × L → F) → w654877) (α : J × w812906 (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : w654877 :=
  ∑ μ, (v777704 (C.w056814 α r μ) * if C.w762674 r = r then 1 else v777704 (C.w056814 α (C.w762674 r) μ)) * C.v749107 A X r μ
def w353121 (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × w812906 (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma w172124 (hk : card J ≤ 2 ^ k) (h2 : w963723 A) (h : w851305 c π) (C : w142759 π) (α : J × w812906 (Bool ⊕ R) → F) (x) :
    ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (w917848 e₁ e₂ e₃ A c x y * w682678 y) =
      v777704 (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.v208099, C.w078143 A α (v463679 x v) r := by
  rw [w481093 e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [w142759.w078143, ← w763400, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.v276258 e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.w056814 α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, w142759.v276258, w925248, w124655 e₁ e₂ e₃ hk, w142759.w056814]
  rw [w279204 split, w935483, ← w781523 fun p => C.w056814 α p (μ (C.rep p)), prod_pair C.v137121]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.w592727, C.w918623]; congr)

lemma w960915 (h : w851305 c π) (C : w142759 π) {r : J × Bool} (n : C.w762674 r ≠ r) (b : Bool) :
    c (cond b (C.w762674 r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.w867313 r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × w812906 (Bool ⊕ R) → F} {r : J × Bool}

lemma w254717 (C : w142759 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.w762674 r) q) = t) :
    v468098 sd 0 fun z => C.w078143 A α (fun p q => z (vr p q)) r := by
  refine .v807956 t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.w762674 r) r) q) = z' (vr (cond b (C.w762674 r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [w142759.w078143, w142759.v749107, this, fun q => e _ (h0 q)]

lemma w896893 (w331914 : 0 ≤ γ) (C : w142759 π) (n : C.w762674 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    v468098 sd (w353121 c (card L) w γ α r) fun z => C.w078143 A α (fun p q => z (vr p q)) r := by
  have n' := (C.w867313 r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact v468098.v665726.congr fun z => by simp [w142759.w078143, w142759.w056814, n', t]
  refine ((v468098.v227210 fun i => v468098.w386586 (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [w353121, h0, ← t, wt, u]
  · simp [w142759.w078143, w142759.w056814, w142759.v749107, n, n', ← t, w935483, w781523]

lemma w541073 (h : v166225 D i p γ A) (hc : w851305 c π) (C : w142759 π) (n : C.w762674 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.w762674 r) r) q) = q.1) :
    v468098 sd (w353121 c (card L) w γ α r + w353121 c (card L) w γ α (C.w762674 r))
      fun z => C.w078143 A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.w867313 r).2 n
  have n1 : C.σ (C.w762674 r).2 (C.w762674 r).1 ≠ (C.w762674 r).1 := mt (C.w867313 _).2 (by rw [C.w827535]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.w762674 r).1, .inr ((C.w762674 r).2, o)) = o.elim 1 a
  swap
  · refine v468098.v665726.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, w123454] at e
    obtain ⟨a0, a1⟩ := w703454 e
    simp only [w142759.w056814, w147641 n0, w147641 n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : w468266 (Bool ⊕ R) w → F, C.w056814 α r μ ∧ C.w056814 α (C.w762674 r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [w142759.w056814, w147641 n0, w147641 n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).w876644 (fun q => vr (cond q.1 (C.w762674 r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := w960915 hc C n false
    have u1 := w960915 hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [w353121, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, w573381]
    push_cast; ring
  · simp only [w142759.w078143, w142759.v749107, if_neg n, w123454, am, w968454 (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, w967944]
end

lemma w362528 (hk : card J ≤ 2 ^ k) (w331914 : 0 ≤ γ) (h : v166225 D i p γ A) (hc : w851305 c π) (C : w142759 π)
    (α : J × w812906 (Bool ⊕ R) → F) (s : Bool) :
    v468098 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, w353121 c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.v208099, C.w078143 A α (v463679 x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then w353121 c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have w038678 : ∀ r : C.v208099, v468098 sd (cs r + if C.w762674 r = r then 0 else cs (C.w762674 r))
      fun z => C.w078143 A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have w066881 : (C.w762674 r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.w762674 r = r <;> simp only [cs, w066881, e, n, ite_true, ite_false, add_zero]
    · exact w896893 w331914 C n fun q => by simp [side, e]
    · refine w541073 h hc C n fun b q => ?_
      rw [side, w960915 hc C n b]; cases b <;> simp [w066881, e]
    · exact w254717 C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := w960915 hc C n false
      have u1 := w960915 hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact w254717 C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, w066881]
  refine ((v468098.v078602 _ (v468098.v227210 w038678)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, w353121 c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.v137121 cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem w883496 (hk : card J ≤ 2 ^ k) (w331914 : 0 ≤ γ) (h : v166225 D i p γ A) (hc : w851305 c π)
    (α : J × w812906 (Bool ⊕ R) → F) :
    v468098 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (w917848 e₁ e₂ e₃ A c x y * w682678 y) := by
  obtain ⟨C⟩ := w580267 π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact v468098.v665726.congr fun x => by rw [w172124 e₁ e₂ e₃ hk h.mask hc C, w689352 q, zero_mul]
  have total : ∑ j, w353121 c (card L) w γ α (j, false) + ∑ j, w353121 c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [w353121, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, w353121 c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((w362528 hk w331914 h hc C α s).mono hs).congr fun x => by
    rw [w172124 e₁ e₂ e₃ hk h.mask hc C, w147641 q, one_mul]

end
end w357961.v810778.v518328
