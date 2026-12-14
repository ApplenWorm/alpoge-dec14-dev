import P.M09462
import P.M02065

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w105176
open MvPolynomial Finset w399838.w060607 Matrix
open scoped Classical
variable {α β σ : Type} [v405338 ℂ α] [v405338 ℂ β] [Fintype σ] {R R' N : ℕ} {f g : α → ℂ} {a a' : α} {w w' : w864701.W}

def w682469 (R : ℕ) (f : α → ℂ) : Prop := ∃ P, v071449 R P ∧ ∀ a, f a = ev a P
theorem w682469.mono (h : w682469 R f) (l : R ≤ R') : w682469 R' f := h.imp fun _ h => ⟨w172116 h.1 l, h.2⟩
theorem w682469.co (l : 1 ≤ R) (j : v405338.ι ℂ α) : w682469 R fun a : α => v405338.e a j := ⟨X j, w913296 l j, fun _ => (eval_X j).symm⟩
theorem w682469.v665726 (l : 1 ≤ R) : w682469 R fun _ : α => 0 := ⟨C 0, w907492 (w031921 l), fun _ => (eval_C 0).symm⟩
theorem w682469.eq (h : w682469 R f) (h' : w682469 R g) (q : Eqv w864701 R w a w' a') : f a = g a ↔ f a' = g a' := by
  obtain ⟨P, p, e⟩ := h
  obtain ⟨Q, p', e'⟩ := h'
  rw [e a, e a', e' a, e' a']
  exact q P Q p p'
theorem w868810 (w296653 : K.w879633) (b : w524132 R) (n : v811181 ℂ α ≤ R) (n' : v811181 ℂ β ≤ R) {S : α × β → Prop} (h : w671894 R S) :
    w671894 (A 1 R) fun a => ∃ y, S (a, y) := fun w a w' a' q ⟨y, k⟩ => (w296653 α β R b n n' w a w' a' q y).imp fun _ e => h _ _ _ _ e k
variable (n : v811181 ℂ α ≤ R) (l : 2 ≤ R)
include n l
theorem w682469.mul (h : w682469 R f) (h' : w682469 R g) : w682469 (w857491^[8] R) fun a => f a * g a :=
  let ⟨P, p, e⟩ := h; let ⟨Q, p', e'⟩ := h'; ⟨P * Q, w234773 n p p' l, fun a => (congrArg₂ (· * ·) (e a) (e' a)).trans (map_mul (eval _) P Q).symm⟩
variable (n' : Fintype.card σ ≤ R) {v : α → σ → ℂ} (w573381 : ∀ j, w682469 R (v · j))
include n' w573381
theorem w682469.ev {T : MvPolynomial σ ℂ} (t : v071449 R T) : w682469 (w857491^[28] R) fun a => eval (v a) T := by
  choose P p e using w573381
  exact ⟨bind₁ P T, w012922 n n' l p t, fun a => ((eval₂Hom_bind₁ (RingHom.id ℂ) _ P T).trans
    (congrArg (eval₂Hom (RingHom.id ℂ) · T) (funext fun j => (e j a).symm))).symm⟩
theorem w682469.w455305 (k : N ≤ R) {c : α → (σ → Fin (N + 1)) → ℂ} (hc : ∀ m, w682469 R (c · m)) :
    w682469 (w857491^[28] R) fun a => eval (v a) (w455305 N (c a)) := by
  choose P p e using w573381
  choose Q p' e' using hc
  refine ⟨∑ m, Q m * ∏ j, P j ^ (m j).1, w530893 (R := w857491^[24] R) (le_trans ?_ (w761155 (k := 1) (by omega) R)) fun m _ =>
    w234773 (R := w857491^[16] R) (n.trans (w180749 _ _)) (w172116 (p' m) (w180749 _ _)) (w791833 (R := w857491^[8] R) (n.trans (w180749 _ _))
      (n'.trans (w180749 _ _)) fun j _ => ?_) (l.trans (w180749 _ _)), fun a => ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact v049081 (x := R) (by omega) (by omega)
  · simpa only [prod_const, card_range] using w791833 n (s := range (m j)) ((card_range _).trans_le (by omega)) fun _ _ => p j
  · simp only [w192487, w399838.ev, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X] at e e' ⊢
    simp only [e, e']
omit n l w573381 in
theorem v791575 (he : K.w841765) (b : w524132 R) {I : Ideal (MvPolynomial σ ℂ)} (h : I = Ideal.span {f ∈ I | f.totalDegree ≤ R}) (i : σ)
    {B : MvPolynomial σ ℂ} (m : 1 - X i * B ∈ I) : ∃ B, B.totalDegree ≤ A 2 R ∧ 1 - X i * B ∈ I := by
  obtain ⟨k, w456038, f, f1, f2⟩ := w083519 {f ∈ I | f.totalDegree ≤ R} fun f m => m.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (f2 (h.le m))
  have r := w214441 1 R
  have e : ∀ y : Option (Fin k) → MvPolynomial σ ℂ, ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ y) () =
      X i * y none + ∑ j, y (some j) * f j := fun y => by simp [mulVec, dotProduct, mul_comm]
  have e1 : ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ fun o => o.elim B g) () = 1 :=
    (e _).trans ((congrArg _ hg).trans (add_sub_cancel _ _))
  obtain ⟨y, w223984, y2⟩ := (he ℂ σ Unit (Option (Fin k)) (A 1 R) (of fun _ o => o.elim (X i) f) (le_trans b r) (n'.trans r) (by
    have := w456038.trans (v049081 (x := R) (by omega) (by omega))
    have := v032406 (w857491 R)
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (show _ ≤ w857491 (w857491 R) by nlinarith) (w461592 (k := 2) b)) (by
      rintro _ (_ | j)
      exacts [(totalDegree_X i).trans_le (le_trans (le_trans (by omega) (show 65536 ≤ R from b)) r), (f1 j).2.trans r])).2
    (fun o => o.elim B g) 0 fun _ => (congrArg totalDegree e1).trans_le totalDegree_one.le
  refine ⟨y none, (y2 none).trans_eq ((mul_one _).trans (w400815 1 1 R)), ?_⟩
  rw [← e1, ← w223984, e, add_sub_cancel_left]
  exact sum_mem fun j _ => I.mul_mem_left _ (f1 j).1

end w399838.Z.w105176
