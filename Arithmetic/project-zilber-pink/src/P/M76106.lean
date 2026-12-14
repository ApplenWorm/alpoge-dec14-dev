import P.M87340
import P.M25418
import P.M90223

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w909151
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open w399838.K MvPolynomial
variable {κ T T' : Type} [Fintype κ] [DecidableEq κ] {N d δ h r R : ℕ}
def v080706 (d : ℕ) (c : (κ → Fin N) → ℂ) : MvPolynomial κ ℂ :=
  ∑ μ, if ∑ i, (μ i : ℕ) = d then monomial (Finsupp.equivFunOnFinite.symm fun i => μ i) (c μ) else 0
theorem w203743 (c : (κ → Fin N) → ℂ) (x : κ → ℂ) : eval x (v080706 d c) = ∑ μ, if ∑ i, (μ i : ℕ) = d then c μ * ∏ i, x i ^ (μ i : ℕ) else 0 := by
  simp [v080706, apply_ite (eval x), eval_monomial, Finsupp.prod_pow]
theorem w045846 (d : ℕ) (c : (κ → Fin N) → ℂ) : (v080706 d c).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun μ _ => ?_
  split_ifs with e
  exacts [isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum] using e), isHomogeneous_zero _ _ _]
theorem w300576 {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous d) (l : d < N) : ∃ c : (κ → Fin N) → ℂ, v080706 d c = P := by
  refine ⟨fun μ => P.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i), MvPolynomial.ext _ _ fun ν => ?_⟩
  by_cases e : ν.degree = d
  · rw [v080706, coeff_sum, Finset.sum_eq_single (fun i => ⟨ν i, ((Finsupp.le_degree i ν).trans e.le).trans_lt l⟩) (fun μ _ n => ?_) (by simp)]
    · simp [← e, Finsupp.degree_eq_sum]
    · split_ifs
      exacts [(coeff_monomial _ _ _).trans (ite_eq_right fun a => n (funext fun i => Fin.ext (DFunLike.congr_fun a i))), rfl]
  · rw [hP.coeff_eq_zero e, (w045846 d _).coeff_eq_zero e]
theorem w395208 {s : Sc} {α : Type} [v405338 ℂ α] {i j k l : ℕ} {f : α → (κ → Fin N) → ℂ} {x : κ → ℂ} [u : v921748 ℂ s f i] [w779472 ℂ s x j]
    [w219439 s (Fintype.card κ) k] [w219439 s N l] : v921748 ℂ s (fun a => eval x (v080706 d (f a))) (max (max i j) (max k l) + 5) := by
  have : w219439 s (v811181 ℂ α) i := ⟨u.c⟩
  exact (inferInstance : v921748 ℂ s (fun a => ∑ μ, if ∑ i, (μ i : ℕ) = d then f a μ * ∏ i, x i ^ (μ i : ℕ) else 0) _).up.v694194 fun a => w203743 _ _
attribute [local instance] w395208
theorem w369883 {β : Type} [v405338 ℂ β] (b : w524132 R) (c : v811181 ℂ β ≤ R) {S : β → Prop} (h : w671894 R fun p : Unit × β => S p.2) {x : β} (m : S x) :
    (∃ x', S x' ∧ w436018 ℂ (A 3 R) x') ∧ ({x | S x}.Countable → w436018 ℂ (A 3 R) x) := by
  have u : ∀ R, v811181 ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le R.zero_le
  have k : ∀ x : β, w816339 ℂ (A 2 R) () x → w436018 ℂ (A 3 R) x := fun x a =>
    w541192 1 2 R ▸ w891315.w761550.1 Unit β _ (le_trans b (w214441 2 R)) (u _) (c.trans (w214441 2 R)) () x (·.elim) a
  exact (w419881.w180934 Unit β R b (u R) c _ h () () x m).imp (·.imp fun x a => ⟨a.1, k x a.2⟩) fun a n => k x (a n).1
variable (δ h) {n : Fin r → ℕ} (l : ∀ t, n t ≤ N) (x : T → κ → ℂ)
def w164460 (p : ((κ → Fin N) → ℂ) × (Fin r → (κ → Fin N) → ℂ) × (Fin r → Fin N → (κ → Fin N) → ℂ)) : Prop :=
  (¬∀ y, eval (x y) (v080706 δ p.1) = 0) ∧ (∀ a : Fin r → ℂ, (∀ y, ∑ t, a t * eval (x y) (v080706 (δ + h) (p.2.1 t)) = 0) → a = 0) ∧
    ∀ t y, eval (x y) (v080706 (δ + h) (p.2.1 t)) ^ n t + ∑ i : Fin (n t), eval (x y) (v080706 ((n t - i) * h) (p.2.2 t (i.castLE (l t)))) *
      eval (x y) (v080706 (δ + h) (p.2.1 t)) ^ (i : ℕ) * eval (x y) (v080706 δ p.1) ^ (n t - i) = 0
variable {δ h l x}
theorem w164460.v159054 {p} (s : w164460 δ h l x p) {x' : T' → κ → ℂ} (a : ∀ t, (δ + h) * n t ≤ N) (b : δ + h ≤ N)
    (e : ∀ j ≤ N, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → ((∀ y, eval (x y) P = 0) ↔ ∀ y, eval (x' y) P = 0)) : w164460 δ h l x' p := by
  refine ⟨mt (e _ (by omega) _ (w045846 _ _)).2 s.1, fun c k => s.2.1 c ?_, fun t => ?_⟩
  · simpa using (e _ b _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (w045846 (δ + h) (p.2.1 t)).C_mul (c t))).2 (by simpa using k)
  · simpa using (e _ (a t) _ (((w045846 (δ + h) (p.2.1 t)).pow (n t)).add (IsHomogeneous.sum Finset.univ (fun i : Fin (n t) =>
      v080706 ((n t - i) * h) (p.2.2 t (i.castLE (l t))) * v080706 (δ + h) (p.2.1 t) ^ (i : ℕ) * v080706 δ p.1 ^ (n t - i)) _ fun i _ => by
        convert ((w045846 _ _).mul ((w045846 _ _).pow _)).mul ((w045846 _ _).pow _) using 1
        obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
        rw [Nat.sub_eq_of_eq_add' e]
        conv_lhs => rw [e]
        ring))).1 (by simpa using s.2.2 t)
theorem w164460.w644784 {p} (s : w164460 δ h l x p) (b : w524132 R) (l1 : Fintype.card κ ≤ R) (w079641 : N ≤ R) (w166225 : r ≤ R) (a : ∀ y, w436018 ℂ R (x y)) :
    ∃ p, w164460 δ h l x p ∧ w436018 ℂ (A 63 R) p := by
  have := w419881.w303121.w975141 b
  have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : w219439 (w975141 b) N 0 := ⟨w079641⟩
  have : w219439 (w975141 b) r 0 := ⟨w166225⟩
  have : ∀ t, w219439 (w975141 b) (n t) 0 := fun t => ⟨(l t).trans w079641⟩
  have : ∀ y, w779472 ℂ (w975141 b) (x y) 0 := fun y => ⟨a y⟩
  exact w541192 3 60 R ▸ (w369883 ((w975141 b).w774495 60) (o097893 (w975141 b) _ 60) (by unfold w164460; exact w946645 (w975141 b) 60) s).1
theorem v485831 {n : ℕ} {c : Fin n → (κ → Fin N) → ℂ} {x : κ → ℂ} {e : Fin n → ℕ} {τ : ℂ} (b : w524132 R) (l1 : Fintype.card κ ≤ R) (w079641 : N ≤ R)
    (w166225 : n ≤ R) (a : w436018 ℂ R c) (a' : w436018 ℂ R x) (z : τ ^ n + ∑ i, eval x (v080706 (e i) (c i)) * τ ^ (i : ℕ) = 0) : w123946 (A 27 R) τ := by
  have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : w219439 (w975141 b) N 0 := ⟨w079641⟩
  have : w219439 (w975141 b) n 0 := ⟨w166225⟩
  have : w779472 ℂ (w975141 b) c 0 := ⟨a⟩
  have : w779472 ℂ (w975141 b) x 0 := ⟨a'⟩
  refine w541192 3 24 R ▸ (w369883 (S := fun τ : ℂ => τ ^ n + ∑ i, eval x (v080706 (e i) (c i)) * τ ^ (i : ℕ) = 0) ((w975141 b).w774495 24) (o097893 (w975141 b) _ 24)
    (w946645 (w975141 b) 24) z).2 (((Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt
      fun i => eval x (v080706 (e i) (c i)))).ne_zero).subset fun τ m => ?_).countable) ()
  simpa [Polynomial.eval_finset_sum] using m

end w399838.w561525.w909151
