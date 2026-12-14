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
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L]
  {k τ w D i : ℕ} {p : w049791} {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : Bool ⊕ R ↪ Fin w) {A : Bool → (w468266 (Bool ⊕ R) w ⊕ Bool × L → F) → w654877}
  {c : J → Option (Bool × Fin τ) → F}

def w142759.w056814 (C : w142759 π) (α : J × w812906 (Bool ⊕ R) → F) (r : J × Bool) (μ : w468266 (Bool ⊕ R) w → F) :
    Prop :=
  ∀ o : Option (Bool ⊕ R),
    v777704 (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def w142759.w078143 (C : w142759 π) (A : Bool → (w468266 (Bool ⊕ R) w ⊕ Bool × L → F) → w654877)
    (α : J × w812906 (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : w654877 :=
  ∑ μ, (v777704 (C.w056814 α r μ) * if C.w762674 r = r then 1 else v777704 (C.w056814 α (C.w762674 r) μ)) *
    C.v749107 A X r μ
def w353121 (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × w812906 (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma w172124 (hk : card J ≤ 2 ^ k) (h2 : w963723 A) (h : w851305 c π) (C : w142759 π)
    (α : J × w812906 (Bool ⊕ R) → F) (x) :
    ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (w917848 e₁ e₂ e₃ A c x y * w682678 y) =
      v777704 (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.v208099, C.w078143 A α (v463679 x v) r := by
  refine (w481093 e₁ e₂ e₃ hk h2 h C x fun y => v777704 (∀ j, y (j, .inl (.inl true)) = α j)).trans ?_
  have hc : ∀ μ : C.v208099 → w468266 (Bool ⊕ R) w → F,
      (v777704 (∀ j, C.v276258 e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) : w654877) =
        v777704 (∀ j b, c j none = α (j, .inl b)) * v777704 (∀ p, C.w056814 α p (μ (C.rep p))) := fun μ => by
    rw [w123454]
    exact w279204 (by
      simp only [w142759.w056814, w142759.v276258, Prod.forall, Sum.forall, w925248, w124655 e₁ e₂ e₃ hk C,
        forall_and])
  have e : ∀ μ : C.v208099 → w468266 (Bool ⊕ R) w → F, (v777704 (∀ p, C.w056814 α p (μ (C.rep p))) : w654877) =
      ∏ r : C.v208099, (v777704 (C.w056814 α r (μ r)) *
        if C.w762674 r = r then 1 else v777704 (C.w056814 α (C.w762674 r) (μ r))) :=
    fun μ => by
      rw [← w781523, prod_pair C.v137121]
      exact prod_congr (by ext; simp) fun r _ => by simp only [C.w592727, C.w918623]
  simp only [hc, e, mul_assoc, ← mul_sum, ← prod_mul_distrib, w142759.w078143]
  refine congrArg (v777704 (∀ j b, c j none = α (j, .inl b)) * ·) (sum_congr rfl fun v _ => ?_)
  exact w763400 fun (r : C.v208099) μ => v777704 (C.w056814 α r μ) *
    ((if C.w762674 r = r then 1 else v777704 (C.w056814 α (C.w762674 r) μ)) * C.v749107 A (v463679 x v) r μ)

lemma w960915 (h : w851305 c π) (C : w142759 π) {r : J × Bool} (n : C.w762674 r ≠ r) (b : Bool) :
    c (cond b (C.w762674 r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.w867313 r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · have e := C.fix r.2 _ (h.idle _ t)
    simp only [cond_true, w142759.w762674, C.inv] at e
    exact n' e.symm

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × w812906 (Bool ⊕ R) → F}
  {r : J × Bool}

lemma w254717 (C : w142759 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t)
    (h1 : ∀ q, sd (vr (C.w762674 r) q) = t) :
    v468098 sd 0 fun z => C.w078143 A α (fun p q => z (vr p q)) r := by
  refine v468098.v807956 t fun z z' H => ?_
  have e0 : ∀ q, z (vr r q) = z' (vr r q) := fun q => H _ (h0 q)
  have e1 : ∀ q, z (vr (C.w762674 r) q) = z' (vr (C.w762674 r) q) := fun q => H _ (h1 q)
  simp only [w142759.w078143, w142759.v749107, Fintype.prod_bool, cond_true, cond_false, e0, e1]

lemma w896893 (w331914 : 0 ≤ γ) (C : w142759 π) (n : C.w762674 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    v468098 sd (w353121 c (card L) w γ α r) fun z => C.w078143 A α (fun p q => z (vr p q)) r := by
  have hs : C.σ r.2 r.1 = r.1 := (C.w867313 r).1 n
  by_cases ha : ∀ o, α (r.1, .inr (r.2, o)) = 0
  · have w573381 : ∀ z : Λ → F, C.w078143 A α (fun p q => z (vr p q)) r =
        v777704 (∀ i, z (vr r (false, i)) = z (vr r (true, i))) := fun z => by
      simp [w142759.w078143, w142759.v749107, w142759.w056814, n, hs, ha, ← w123454]
    have w579066 : wt (fun o => α (r.1, .inr (r.2, o))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    have w247127 : wt (fun b => α (r.1, .inr (r.2, some (.inl b)))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    refine ((v468098.v227210 fun i => v468098.w386586 (sd := sd) (vr r (false, i)) (vr r (true, i))).mono
      ?_).congr fun z => by rw [w573381, ← w781523]
    by_cases hc : c r.1 none = 1 <;> simp [w353121, w579066, w247127, h0, hc] <;> positivity
  · push_neg at ha
    obtain ⟨o, ho⟩ := ha
    refine v468098.v665726.congr fun z => sum_eq_zero fun μ _ => ?_
    rw [w689352 (fun hA => ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]

lemma w541073 (h : v166225 D i p γ A) (hc : w851305 c π) (C : w142759 π) (n : C.w762674 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.w762674 r) r) q) = q.1) :
    v468098 sd (w353121 c (card L) w γ α r + w353121 c (card L) w γ α (C.w762674 r))
      fun z => C.w078143 A α (fun p q => z (vr p q)) r := by
  obtain ⟨a, ha⟩ : ∃ a : Bool ⊕ R → F, a = fun j => α (r.1, .inr (r.2, some j)) := ⟨_, rfl⟩
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.w867313 r).2 n
  have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
  by_cases hQ : (∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
      ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 a
  · obtain ⟨q0, w087246⟩ := hQ
    have w106705 : ∀ μ : w468266 (Bool ⊕ R) w → F,
        (C.w056814 α r μ ∧ C.w056814 α (C.w762674 r) μ) ↔ (fun j => μ (.inl j)) = a := fun μ => by
      simp only [w142759.w056814, w142759.w762674, n', n'', ne_eq, not_false_eq_true, w841908, one_mul, q0, w087246,
        and_self]
      exact ⟨fun H => funext fun j => H (some j), fun e o => by rw [e]⟩
    have w107972 : ∀ X : J × Bool → Bool × L → F, C.w078143 A α X r =
        ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) (X (cond b (C.w762674 r) r))) := fun X => by
      simp only [w142759.w078143, w142759.v749107, n, ↓reduceIte, w123454, w106705]
      rw [w968454]
      simp only [Sum.elim_inl, ← mul_sum]
      exact w967944 _ _
    have c0 : c r.1 none = 1 := w960915 hc C n false
    have c1 : c (C.σ r.2 r.1) none = 1 := w960915 hc C n true
    have wo : wt (fun o : Option (Bool ⊕ R) => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]
      exact congrArg (· + _) (if_pos rfl)
    refine (((h.cut a).w876644 (w020741 := sd) (fun q => vr (cond q.1 (C.w762674 r) r) q.2)
      fun q => h0 _ _).mono (le_of_eq ?_)).congr fun z => w107972 fun p q => z (vr p q)
    simp [w353121, w142759.w762674, c0, c1, q0, w087246, wo, w573381]
    ring
  · refine v468098.v665726.congr fun z => ?_
    simp only [w142759.w078143, n, ↓reduceIte]
    refine sum_eq_zero fun μ _ => ?_
    rw [w123454, w689352, zero_mul]
    rintro ⟨h1, h2⟩
    have w586492 : ∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'] using (h1 o).symm
    have g1 : ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'', w142759.w762674] using (h2 o).symm
    have w986238 : a = fun j => μ (.inl j) := by rw [ha]; exact funext fun j => w586492 (some j)
    exact hQ ⟨fun o => (w586492 o).trans (by rw [w986238]), fun o => (g1 o).trans (by rw [w986238])⟩
end

lemma w362528 (hk : card J ≤ 2 ^ k) (w331914 : 0 ≤ γ) (h : v166225 D i p γ A) (hc : w851305 c π)
    (C : w142759 π) (α : J × w812906 (Bool ⊕ R) → F) (s : Bool) :
    v468098 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (∑ j, w353121 c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.v208099, C.w078143 A α (v463679 x v) r := by
  obtain ⟨vr, w012822⟩ : ∃ vr : J × Bool → Bool × L → (J × Bool × L) ⊕ (J × L),
      ∀ p q, vr p q = if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) := ⟨_, fun _ _ => rfl⟩
  have w361782 : ∀ p q, Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s) (vr p q) =
        (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    rw [w012822]
    cases b <;> cases t <;> cases s <;> simp
  have w152338 : ∀ x v, v463679 x v = fun p q => Sum.elim x v (vr p q) := by
    intro x v; funext p q; simp only [v463679, w012822]; split_ifs <;> rfl
  have hb : ∀ r : C.v208099, v468098 (Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s))
      (if r.1.2 = s then w353121 c (card L) w γ α r +
        (if C.w762674 r = r then 0 else w353121 c (card L) w γ α (C.w762674 r)) else 0)
      fun z => C.w078143 A α (fun p q => z (vr p q)) r := by
    intro r
    by_cases n : C.w762674 r = r
    · by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_pos n, add_zero]
        exact w896893 w331914 C n fun q => by rw [w361782, if_pos ht]
      · rw [if_neg ht]
        exact w254717 C (t := decide (c r.1.1 none = 1) && r.1.2)
          (fun q => by rw [w361782, if_neg ht]) fun q => by rw [n, w361782, if_neg ht]
    · have a0 : c r.1.1 none = 1 := w960915 hc C n false
      have a1 : c (C.σ r.1.2 r.1.1) none = 1 := w960915 hc C n true
      by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_neg n]
        refine w541073 h hc C n fun b q => ?_
        subst ht
        cases b <;> simp [w361782, w142759.w762674, a0, a1]
      · rw [if_neg ht]
        exact w254717 C (t := r.1.2) (fun q => by simp [w361782, ht, a0])
          fun q => by simp [w361782, w142759.w762674, ht, a1]
  refine ((v468098.v078602 (fun q : J × L => decide (c q.1 none = 1) && !s) (v468098.v227210 hb)).mono
    (le_of_eq ?_)).congr fun x => by simp only [w152338]
  have hsum : ∑ j, w353121 c (card L) w γ α (j, s) =
      ∑ p : J × Bool, if p.2 = s then w353121 c (card L) w γ α p else 0 := by
    rw [Fintype.sum_prod_type]; simp
  rw [hsum, sum_pair C.v137121]
  refine sum_congr (by ext; simp) fun r _ => ?_
  have hm : (C.w762674 r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.w762674 r = r <;> simp [ht, n, hm]

theorem w883496 (hk : card J ≤ 2 ^ k) (w331914 : 0 ≤ γ) (h : v166225 D i p γ A) (hc : w851305 c π)
    (α : J × w812906 (Bool ⊕ R) → F) :
    v468098 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (w917848 e₁ e₂ e₃ A c x y * w682678 y) := by
  obtain ⟨C⟩ := w580267 π
  refine v468098.congr ?_ fun x => w172124 e₁ e₂ e₃ hk h.mask hc C α x
  by_cases hl : ∀ j b, c j none = α (j, .inl b)
  · simp only [w147641 hl, one_mul]
    have w361913 : ∀ {X : Type} [Fintype X] (f : X → F),
        (wt f : ℝ) = ∑ x, if f x = 1 then (1 : ℝ) else 0 := by
      intro X _ f
      rw [wt, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have w187560 : (wt α : ℝ) = ∑ j, (2 * (if c j none = 1 then 1 else 0 : ℝ) +
        wt (fun o => α (j, .inr (false, o))) + wt (fun o => α (j, .inr (true, o)))) := by
      simp only [w361913, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, ← hl]
      exact sum_congr rfl fun j _ => by ring
    have w850106 : (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) : ℝ) =
        ∑ j, ((wt fun b => α (j, .inr (false, some (.inl b))) : ℝ) +
          wt fun b => α (j, .inr (true, some (.inl b)))) := by
      simp only [w361913, Fintype.sum_prod_type, Fintype.sum_bool]
      exact sum_congr rfl fun j _ => by ring
    have hS : ∑ j, w353121 c (card L) w γ α (j, false) + ∑ j, w353121 c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
      rw [w361913 (c · none), w187560, w850106, ← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [w353121]; ring
    have := mul_nonneg w331914 (Nat.cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2)))))
    by_cases hs : ∑ j, w353121 c (card L) w γ α (j, false) ≤ ∑ j, w353121 c (card L) w γ α (j, true)
    · exact (w362528 hk w331914 h hc C α false).mono (by linarith)
    · exact (w362528 hk w331914 h hc C α true).mono (by linarith)
  · simp only [w689352 hl, zero_mul]
    exact v468098.v665726
end
end w357961.v810778.v518328
