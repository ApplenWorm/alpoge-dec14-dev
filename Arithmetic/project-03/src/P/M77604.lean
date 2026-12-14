module

public import P.M54149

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace w142759
variable (C : w142759 π)
def w762674 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev v208099 := {p : J × Bool // ¬ C.w723876 p.2 p.1}
lemma w867313 (p : J × Bool) : C.w762674 p = p ↔ C.σ p.2 p.1 = p.1 := by simp [w762674, Prod.ext_iff]
lemma w827535 (p : J × Bool) : C.w762674 (C.w762674 p) = p := by simp [w762674, C.inv]
lemma v137121 (p : J × Bool) : C.w762674 (C.w762674 p) = p ∧ (C.w762674 p = p → ¬ C.w723876 p.2 p.1) ∧
    (C.w762674 p ≠ p → (¬ C.w723876 (C.w762674 p).2 (C.w762674 p).1 ↔ ¬ ¬ C.w723876 p.2 p.1)) :=
  ⟨C.w827535 p, fun h t => C.w347821 t ((C.w867313 p).1 h), fun h => not_congr (C.w674029 (mt (C.w867313 p).2 h))⟩
def rep (p : J × Bool) : C.v208099 :=
  if h : C.w723876 p.2 p.1 then ⟨C.w762674 p, fun t => (C.w674029 (C.w347821 h)).1 t h⟩ else ⟨p, h⟩
lemma w918623 (r : C.v208099) : C.rep r.1 = r := dif_neg r.2
lemma w592727 (p : J × Bool) : C.rep (C.w762674 p) = C.rep p := by
  have := C.v137121 p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma w435857 (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.w762674 p := by
  unfold rep; split_ifs <;> simp

lemma w328480 {V : Type} [Fintype V] (G : (J × Bool → V) → w654877) :
    ∑ m : J × Bool → V, v777704 (∀ p, m p = m (C.w762674 p)) * G m = ∑ μ : C.v208099 → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.v208099 → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.w918623] using congrFun e r
  · refine mul_eq_zero_of_left (w689352 fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.w435857 p with t | t <;> simp only [t, ← e]
  · rw [w147641 fun p => by simp only [C.w592727], one_mul]
end w142759

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (w468266 R w ⊕ Bool × L → F) → w654877) (c : J → Option (Bool × Fin τ) → F)

def w917848 (x : J × Bool × L → F) (y : (J × w812906 R) × w809348 R τ w → F) : w654877 :=
  ∏ j, w982008 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def v463679 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def w142759.v276258 (C : w142759 π) (m : J × Bool → w468266 R w → F) : (J × w812906 R) × w809348 R τ w → F :=
  v135461 e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def w142759.v749107 (C : w142759 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : w468266 R w → F) : w654877 :=
  if C.w762674 r = r then v777704 (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.w762674 r) r)))

def w963723 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma w636027 (h2 : w963723 A) {g g' m x} (h : w562050 A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [w562050, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (w506225 _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (w703454 h).1 (.inr (j, i))]

lemma w064535 (hk : card J ≤ 2 ^ k) (h : w851305 c π) (C : w142759 π) (y : (J × w812906 R) × w809348 R τ w → F)
    (m : J → Bool × w468266 R w → F) : (∀ j, w309818 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = v135461 e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.w080588 hk _ _)] using (C.w501155 C.a).2 rfl (π⁻¹ j)
  · simp [w142759.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem v233583 (hk : card J ≤ 2 ^ k) (h2 : w963723 A) (h : w851305 c π) (C : w142759 π) (x y) :
    w917848 e₁ e₂ e₃ A c x y * w682678 y = ∑ v, ∑ m : J × Bool → w468266 R w → F, v777704 (∀ p, m p = m (C.w762674 p)) *
      (v777704 (y = C.v276258 e₁ e₂ e₃ c m) *
        ∏ p, w562050 A (v777704 (C.w723876 p.2 p.1)) (v777704 (C.w723876 p.2 (C.σ p.2 p.1))) (m p) (v463679 x v p)) := by
  simp only [w917848, w982008, ← w763400, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← w058609]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, v272779, prod_mul_distrib, w781523] at n
    have ok := w703454 n.1.1
    obtain rfl : y = v135461 e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact w171431 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (w647255 _).trans (sum_congr rfl fun m _ => ?_)
  simp only [v272779, prod_mul_distrib, w781523, Sum.elim_inl, Sum.elim_inr, w064535 e₁ e₂ e₃ hk h C, C.w651210 hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change w682678 y * (v777704 (y = C.v276258 e₁ e₂ e₃ c m) * ∏ j, ∏ s, w562050 A _ _ (m (j, s)) (v463679 x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := w703454 (left_ne_zero_of_mul z)
  refine (w209336 e₁ e₂ e₃ hk h C _ fun s y j i t => w636027 h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (w279204 ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma w366120 (C : w142759 π) (μ : C.v208099 → w468266 R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, w562050 A (v777704 (C.w723876 p.2 p.1)) (v777704 (C.w723876 p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.v208099, C.v749107 A X r (μ r) := by
  rw [prod_pair C.v137121]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.w592727, C.w918623, w142759.v749107]
  by_cases n : C.w762674 r = r
  · simp [w562050, n, (C.w867313 _).1 n, r.2, funext_iff (α := L)]
  · have := (C.w674029 (mt (C.w867313 _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [w562050, w142759.w762674, r.2, this, mul_comm]

theorem w481093 (hk : card J ≤ 2 ^ k) (h2 : w963723 A) (h : w851305 c π) (C : w142759 π) (x)
    (G : ((J × w812906 R) × w809348 R τ w → F) → w654877) : ∑ y, G y * (w917848 e₁ e₂ e₃ A c x y * w682678 y) =
      ∑ v, ∑ μ : C.v208099 → w468266 R w → F, G (C.v276258 e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.v208099, C.v749107 A (v463679 x v) r (μ r) := by
  simp only [v233583 e₁ e₂ e₃ hk h2 h C, C.w328480, w366120, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), w967944]

lemma w434020 (hk : card J ≤ 2 ^ k) (h2 : w963723 A) (h : w851305 c π) (C : w142759 π) {x y}
    (n : w917848 e₁ e₂ e₃ A c x y * w682678 y ≠ 0) :
    ∃ m : J × Bool → w468266 R w → F, (∀ p, m p = m (C.w762674 p)) ∧ y = C.v276258 e₁ e₂ e₃ c m := by
  rw [v233583 e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, w703454 (left_ne_zero_of_mul n), w703454 (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma w684359 (C : w142759 π) (x : J × Bool × L → F) :
    (v777704 (∀ y i, x (y, false, i) = x (π y, true, i)) : w654877) =
      ∑ v, v777704 (∀ p i, v463679 x v p (false, i) = v463679 x v (C.w762674 p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, v463679, w142759.w762674, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (w828571 (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end w357961.v810778.v518328
