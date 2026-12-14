module

public import P.M77604
public import P.M21893
public import P.M55284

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

structure v166225 (D i : ℕ) (p : w049791) (γ : ℝ) (A : Bool → (w468266 (Bool ⊕ R) w ⊕ Bool × L → F) → w654877) : Prop where
  mask : w963723 A
  w974096 : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → w573381 a ≤ 1
  w881442 : ∀ y : Bool × Bool × L → F, w279396 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, v777704 (w933563 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, v468098 (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * w573381 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def w361913 {T : Type} (y : (J × w812906 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma w159716 {a : Bool ⊕ R → F} (h : w573381 a ≤ 1) : ∃ t, ∀ t', w933563 a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : w573381 a = 2 := by simp [w573381, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases w506225 (a (.inl false)) with h0 | h0 <;> rcases w506225 (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [w933563, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [w933563, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [w933563, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma v166225.exp (h : v166225 D i p γ A) : v860484 D i p 1 0
    (fun y : Bool × Bool × L → F => v777704 (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : w468266 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (v860484.v122109 h.w881442).congr (fun _ => rfl) fun y n => ?_
  simp only [w968454 (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → w654877) (I : w599270 → w654877),
      ∑ t, I t * ∑ a, v777704 (w933563 a t) * S a = ∑ a, (∑ t, I t * v777704 (w933563 a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (v777704 ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := w159716 (h.w974096 _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (v777704 (_ = t)), w967944]
  simp only [(ht t).2 rfl _, w831236]

lemma w195922 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → w654877} {f' : X → B → w654877} {n : X → B → Bool → ℕ}
    (h : v860484 D i p u m f f' n) (r : X' → X) :
    v860484 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma w742343 (h : v166225 D i p γ A) (C : w142759 π) (r : J × Bool) : v860484 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      v777704 (∀ b k, X (cond b (C.w762674 r) r) (false, k) = X (cond (!b) (C.w762674 r) r) (true, k)))
    (fun X μ => C.v749107 A X r μ) fun _ μ b => if C.w762674 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.w762674 r = r
  · refine ((v860484.const (m := 0) (f := fun X : J × Bool → Bool × L → F => v777704 (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (w849728.v777704 _).f670928) fun _ => w345654 _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [w142759.v749107, n, ← mul_sum, w935483]
  · refine (w195922 h.exp fun X q => X (cond q.1 (C.w762674 r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [w142759.v749107, n, ite_false, Ne, not_false_eq_true, true_and]

lemma w729518 (C : w142759 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.v208099) b k, X (cond b (C.w762674 r) r) (false, k) = X (cond (!b) (C.w762674 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.w762674 p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.w435857 p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.w827535] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.w827535] using h (C.w762674 r)]

lemma w606896 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J × Bool → w468266 (Bool ⊕ R) w → F) (b) :
    w361913 (C.v276258 e₁ e₂ e₃ c m) b = #{p : J × Bool | C.w723876 p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [w142759.v276258, w124655 e₁ e₂ e₃ hk, w420628 e₁ e₂ e₃ hk, w831236, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.w347821 t])

lemma w196795 (hk : card J ≤ 2 ^ k) (C : w142759 π) (μ : C.v208099 → w468266 (Bool ⊕ R) w → F) (b) :
    w361913 (C.v276258 e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.v208099, if C.w762674 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [w606896 e₁ e₂ e₃ hk, card_filter, sum_pair C.v137121]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.w592727, C.w918623]
  by_cases n : C.w762674 r = r
  · simp [n, r.2]
  · have := (C.w674029 (mt (C.w867313 _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [w142759.w762674, this]

theorem w979611 (hk : card J ≤ 2 ^ k) (h : v166225 D i p γ A) (hc : w851305 c π) :
    v860484 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => v777704 (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => w917848 e₁ e₂ e₃ A c x y * w682678 y) fun _ y => w361913 y := by
  obtain ⟨C⟩ := w580267 π
  refine (((v860484.v227210 fun r : C.v208099 => w742343 h C r).v586620 (m' := card J * card L) (fun _ _ => 1) v463679
    (fun _ _ => w849728.v122109.f670928) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, w781523, w729518, w684359 C]
  · simp only [w481093 e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (w196795 e₁ e₂ e₃ hk C _)]

theorem w378996 (hk : card J ≤ 2 ^ k) (h : w963723 A) (hc : w851305 c π) {x y}
    (n : w917848 e₁ e₂ e₃ A c x y * w682678 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * w361913 y b := by
  obtain ⟨C⟩ := w580267 π
  obtain ⟨m, hm, rfl⟩ := w434020 e₁ e₂ e₃ hk h hc C n
  rw [w606896 e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.w762674 _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, w142759.v276258, w124655 e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := w703454 (left_ne_zero_of_mul_eq_one hr)
  rw [w147641 ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.w723876 r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.w762674 r, ⟨(C.w674029 ne).2 t, by rw [← hm]; exact hr⟩, C.w827535 r⟩

theorem w051390 (hk : card J ≤ 2 ^ k) (h : w963723 A) (hc : w851305 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    w917848 e₁ e₂ e₃ A c x y * w682678 y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := w580267 π
  refine ⟨fun j s => v777704 (C.w723876 s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := w434020 e₁ e₂ e₃ hk h hc C n
  exact w420628 e₁ e₂ e₃ hk C ..

end
end w357961.v810778.v518328
