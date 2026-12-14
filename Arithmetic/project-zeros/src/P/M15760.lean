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
  rcases w506225 (a (.inl true)) with h1 | h1 <;> rcases w506225 (a (.inl false)) with h0 | h0
  · exact ⟨none, fun t' => by rcases t' with _ | _ | _ <;> simp [w933563, Bool.forall_bool, h0, h1, v777704]⟩
  · exact ⟨some false, fun t' => by rcases t' with _ | _ | _ <;> simp [w933563, Bool.forall_bool, h0, h1, v777704]⟩
  · exact ⟨some true, fun t' => by rcases t' with _ | _ | _ <;> simp [w933563, Bool.forall_bool, h0, h1, v777704]⟩
  · have e : (Finset.univ.filter fun c : Bool => a (.inl c) = 1) = Finset.univ := by
      ext c; cases c <;> simp [h0, h1]
    simp [w573381, wt, e] at h

lemma v166225.exp (h : v166225 D i p γ A) : v860484 D i p 1 0
    (fun y : Bool × Bool × L → F => v777704 (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : w468266 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (v860484.v122109 h.w881442).congr (fun _ => rfl) fun y k => ?_
  rw [w968454]
  conv_rhs => enter [2, t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : w573381 a ≤ 1
  · obtain ⟨t0, w846707⟩ := w159716 hl
    have e1 : ∀ t, (v777704 (w933563 a t) : w654877) = v777704 (t = t0) := fun t => w279204 (w846707 t)
    have hn : (fun c => if a (.inl c) = 1 then 1 else 0 : Bool → ℕ) = fun c => if t0 = some c then 1 else 0 := by
      funext c
      have := (w846707 t0).2 rfl c
      rw [this]
      by_cases e : t0 = some c <;> simp [v777704, e]
    conv_rhs => rw [Finset.sum_eq_single t0 (fun t _ ht => by simp [e1, w689352 ht]) (by simp)]
    rw [e1, w147641 rfl, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact congrArg (fun f : Bool → ℕ => (v777704 (f = k) : w654877) * ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) hn
  · have hz : ∀ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q)) = 0 := fun θ =>
      Finset.prod_eq_zero (Finset.mem_univ true) (by
        by_contra w713276
        exact hl (h.w974096 true a θ _ w713276))
    simp only [hz, mul_zero, Finset.sum_const_zero]

lemma w195922 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → w654877} {f' : X → B → w654877} {n : X → B → Bool → ℕ}
    (h : v860484 D i p u m f f' n) (r : X' → X) :
    v860484 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := by
  exact fun x => h (r x)

lemma w742343 (h : v166225 D i p γ A) (C : w142759 π) (r : J × Bool) : v860484 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      v777704 (∀ b k, X (cond b (C.w762674 r) r) (false, k) = X (cond (!b) (C.w762674 r) r) (true, k)))
    (fun X μ => C.v749107 A X r μ) fun _ μ b => if C.w762674 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.w762674 r = r
  · have hc : v860484 D i p 0 0 (fun X : J × Bool → Bool × L → F =>
        v777704 (∀ b k, X (cond b (C.w762674 r) r) (false, k) = X (cond (!b) (C.w762674 r) r) (true, k)))
        (fun X (_ : Unit) => v777704 (∀ b k, X (cond b (C.w762674 r) r) (false, k) = X (cond (!b) (C.w762674 r) r) (true, k)))
        fun _ _ _ => 0 :=
      v860484.const (fun _ => (w849728.v777704 _).f670928) fun _ => by simpa using w345654 (D := D) _
    refine (hc.mono zero_le_one le_rfl).congr (fun _ => rfl) fun X k => ?_
    have hw : ∀ μ : w468266 (Bool ⊕ R) w → F,
        C.v749107 A X r μ = v777704 (μ = 0) * v777704 (∀ i, X r (false, i) = X r (true, i)) := fun μ => by
      simp only [w142759.v749107, hr, ↓reduceIte, w123454]
    simp only [hw, hr, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [w689352 hμ]; ring) (by simp)]
    simp
  · refine (w195922 h.exp fun (X : J × Bool → Bool × L → F) (q : Bool × Bool × L) =>
      X (cond q.1 (C.w762674 r) r) q.2).congr (fun X => rfl) fun X k => ?_
    simp only [w142759.v749107, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]

lemma w729518 (C : w142759 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.v208099) b k, X (cond b (C.w762674 r) r) (false, k) = X (cond (!b) (C.w762674 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.w762674 p) (true, k) := by
  constructor
  · intro H p k
    rcases C.w435857 p with hp | hp
    · simpa [hp] using H (C.rep p) false k
    · simpa [hp, C.w827535] using H (C.rep p) true k
  · intro H r b k
    cases b
    · exact H r k
    · simpa [C.w827535] using H (C.w762674 r) k

lemma w606896 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J × Bool → w468266 (Bool ⊕ R) w → F) (b) :
    w361913 (C.v276258 e₁ e₂ e₃ c m) b = #{p : J × Bool | C.w723876 p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  unfold w361913
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  simp only [w142759.v276258, w124655 e₁ e₂ e₃ hk, w420628 e₁ e₂ e₃ hk, Option.elim_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : C.w723876 q.2 q.1 := by
      by_contra hq
      simp [w689352 hq] at h2
    refine ⟨hq, ?_⟩
    simpa [w147641 (C.w347821 hq)] using h1
  · rintro ⟨hq, h1⟩
    simp [w147641 hq, w147641 (C.w347821 hq), h1]

lemma w196795 (hk : card J ≤ 2 ^ k) (C : w142759 π) (μ : C.v208099 → w468266 (Bool ⊕ R) w → F) (b) :
    w361913 (C.v276258 e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.v208099, if C.w762674 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  have hrep : ∀ q : J × Bool, C.w723876 q.2 q.1 → (C.rep q).1 = C.w762674 q := fun q hq => by
    simp [w142759.rep, hq]
  have w713276 : ∀ q : J × Bool, C.w723876 q.2 q.1 → C.w762674 q ≠ q := fun q hq e =>
    C.w347821 hq ((C.w867313 q).1 e)
  rw [w606896 e₁ e₂ e₃ hk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij' C.rep (fun r => C.w762674 r) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [hrep q hq.1, C.w827535]
    exact ⟨fun e => w713276 q hq.1 e.symm, hq.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    have hs : C.σ r.1.2 r.1.1 ≠ r.1.1 := fun e => hr.1 ((C.w867313 r.1).2 e)
    refine ⟨(C.w674029 hs).2 r.2, ?_⟩
    rw [C.w592727, C.w918623]
    exact hr.2
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    show C.w762674 (C.rep q).1 = q
    rw [hrep q hq.1, C.w827535]
  · intro r _
    rw [C.w592727, C.w918623]

theorem w979611 (hk : card J ≤ 2 ^ k) (h : v166225 D i p γ A) (hc : w851305 c π) :
    v860484 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => v777704 (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => w917848 e₁ e₂ e₃ A c x y * w682678 y) fun _ y => w361913 y := by
  obtain ⟨C⟩ := w580267 π
  have H := (v860484.v227210 fun r : C.v208099 => w742343 h C r.1).v586620 (fun _ (_ : J × L → F) => (1 : w654877))
    (fun x v => v463679 x v) (fun _ _ => w849728.v122109.f670928) (m' := card J * card L) fun _ => by
      simp [Fintype.card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x => ?_) fun x k => ?_
  · have := Fintype.card_le_of_injective (fun r : C.v208099 => r.1) Subtype.val_injective
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  · rw [w684359 C x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_mul, w781523, w279204 (w729518 C (v463679 x v))]
  · rw [w481093 e₁ e₂ e₃ hk h.mask hc C x (fun y => v777704 (w361913 y = k)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [one_mul, show (w361913 (C.v276258 e₁ e₂ e₃ c fun q => μ (C.rep q)) : Bool → ℕ) = _ from
      funext (w196795 e₁ e₂ e₃ hk C μ)]

theorem w378996 (hk : card J ≤ 2 ^ k) (h : w963723 A) (hc : w851305 c π) {x y}
    (n : w917848 e₁ e₂ e₃ A c x y * w682678 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * w361913 y b := by
  obtain ⟨C⟩ := w580267 π
  obtain ⟨m, hm, rfl⟩ := w434020 e₁ e₂ e₃ hk h hc C n
  rw [w606896 e₁ e₂ e₃ hk, wt]
  set S : Finset (J × Bool) := {q | C.w723876 q.2 q.1 ∧ m q (.inl (.inl b)) = 1} with hS
  calc _ ≤ #(S ∪ S.image C.w762674) := Finset.card_le_card fun r hr => ?_
    _ ≤ #S + #(S.image C.w762674) := Finset.card_union_le _ _
    _ ≤ #S + #S := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * #S := by ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, w142759.v276258, w124655 e₁ e₂ e₃ hk,
    Option.elim_some] at hr
  have hs : C.σ r.2 r.1 ≠ r.1 := fun e => by simp [e] at hr
  have hm1 : m r (.inl (.inl b)) = 1 := by simpa [w147641 hs] using hr
  rw [Finset.mem_union, Finset.mem_image]
  by_cases hro : C.w723876 r.2 r.1
  · exact Or.inl (by simp [hS, hro, hm1])
  · refine Or.inr ⟨C.w762674 r, ?_, C.w827535 r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(C.w674029 hs).2 hro, by rw [← hm r]; exact hm1⟩

theorem w051390 (hk : card J ≤ 2 ^ k) (h : w963723 A) (hc : w851305 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    w917848 e₁ e₂ e₃ A c x y * w682678 y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := w580267 π
  refine ⟨fun j s => v777704 (C.w723876 s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := w434020 e₁ e₂ e₃ hk h hc C n
  exact w420628 e₁ e₂ e₃ hk C _ j s o

end
end w357961.v810778.v518328
