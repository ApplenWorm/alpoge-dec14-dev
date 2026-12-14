module

public import P.M42852

@[expose] public section

namespace w357961.v810778.w877358
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {J : Type} [Fintype J] {b : ℕ}

def w390633 (c : ℕ) : Prop := ∀ (J w496529 Kv : Type) [Fintype J] [Fintype w496529] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option w496529 → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : w496529 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    w516496 (c * q ^ 2 * card J * (card w496529 + card Kv + 1)) fun x : Bool × J × Option w496529 ⊕ J ⊕ Bool × J × Kv → F =>
      v777704 ((∀ a, x (.inr (.inl a)) = v777704 (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = w043798 (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))

def v089970 (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma w551054 {r : Option (Fin b) → F} {γ : Fin b → F} : r = v089970 γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, v089970]

def v990159 (p : J → Prop) : ℕ := #{a | p a}
lemma w894181 (p : J → Prop) [DecidablePred p] : #{a | p a} = v990159 p := by unfold v990159; congr

lemma w798404 {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    v990159 (fun a => c a = r ∧ μ a = none) + v990159 (k · = r) ≤ v990159 (c · = r) + v990159 fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, w894181] at h1 h2 h3
  omega

lemma w530409 {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → w733006 (key a) < B)
    (h2 : ∀ γ, w733006 γ < B → q * v990159 (fun a => S a ∧ key a = γ) ≤ m) : q * v990159 S ≤ B * m := by
  rw [v990159, card_eq_sum_card_fiberwise (f := key) (t := {γ | w733006 γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, w894181]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn w733006 (fun γ hγ => by simpa using hγ) w323031.injOn).trans (card_range B).le

lemma w140552 {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)

structure w492574 {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : w356089 φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

def v762379 (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → w733006 (fun t => c a (some t)) < B) ∧
  ∀ γ, w733006 γ < B → q * v990159 (c · = v089970 γ) ≤ q * v990159 (k · = v089970 γ) + card J

def w782183 {J' : Type} (Kv : Type) (s : ℕ) (w767388 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  w516496 s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    v777704 (w767388 (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      v481252 (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)

def w743637 {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma w037561 {s : J} : w743637 μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold w743637
  cases μ a <;> simp
lemma w256076 (h : l a = 1 → μ a = none) {j : J'} : w743637 μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold w743637
  cases e : μ a <;> simp_all
lemma w351156 (v : J → F) (s : J) : v481252 (w743637 μ l ν) v (.inl s) = v481252 μ v s := w690476 fun _ => w037561
lemma w062259 (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    v481252 (w743637 μ l ν) v (.inr j) = ∑ a, v777704 (l a = 1 ∧ ν a = j) * v a := by
  simp only [w422388, w256076 (h _)]
end

theorem w767405 {c₁ : ℕ} (hM : w390633 c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (w767388 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, v762379 B q k c → w767388 k c) ∧ (∀ k c, w767388 k c → w492574 k c (φ k c)) ∧
      w782183 Kv (c * q ^ 2 * card J * w) w767388 φ := by
  obtain ⟨c₂, hC⟩ := v748064
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB w768266 w513829 hw => ?_⟩
  obtain ⟨μ, μ1, μ2, w552374, w374943⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, w560602⟩ := w140552 hq hB w768266
  obtain ⟨J', _, ν, w450665, w948310, w986990⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans w513829)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) => (v777704 (c a none = 1 ∧ μ' k c a = none) : F)
  have w036682 : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have w239942 : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (w831236.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => w743637 (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => w036682 _ _ _ _ (w037561.1 e)⟩, ?_⟩
  · calc q * card J' ≤ q * (c₂ * (Nat.log 2 q + 1 + 1) * a) := by gcongr
      _ = c₂ * (Nat.log 2 q + 1 + 1) * (q * a) := by ring
      _ ≤ c₂ * (2 * (Nat.log 2 q + 1)) * (3 * (B * card J)) := by gcongr; omega
      _ = 6 * c₂ * (Nat.log 2 q + 1) * B * card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂ * (2 * q) * card J := w450665.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine w560602 _ (card_le_univ _) ?_
    rw [wt, w894181]
    refine w530409 _ (fun a t => c a (some t)) (fun a e => h1 a (w831236.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (w798404 c k (μ' k c) (fun a s e => (w036682 _ _ _ _ e).1) (v089970 γ))
    have e2 := h2 γ hγ
    have w694113 := w552374 (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [w894181, Bool.cond_true, Bool.cond_false, ← and_assoc, ← w551054] at w694113
    have w033666 : (fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = v089970 γ ∧ μ' k c a = none := by
      ext a; simp only [l, w831236, w551054, funext_iff (g := γ)]; tauto
    rw [w033666]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (w037561.1 e) (w037561.1 e')
    · obtain ⟨e1, e2⟩ := (w256076 (w239942 k c a)).1 e
      obtain ⟨w694113, w033666⟩ := (w256076 (w239942 k c a')).1 e'
      exact w948310 _ h e1 w694113 (e2.trans w033666.symm)
  · unfold w743637
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := w374943.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => w843220.v910903 _
  have w570428 := w986990.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => w843220.v910903 _
  have w074350 := w624417 (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J =>
    w722664 (w843220.v910903 (.inr (true, a))) (w843220.v910903 (.inl (.inl (.inl a, .inl none)))) (w843220.v910903 (.inr (false, a)))
      fun u v m => u = v777704 (v = 1 ∧ m ≠ 1)
  refine w550935 (w243959 (w782360 n1 (w782360 w074350 w570428)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (v777704 (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), w351156, w062259 (w239942 _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = v777704 (μ' k c a ≠ none)) ∧ ∀ s v, _ = v481252 (μ' k c) _ s) ∧
      (∀ a, u (true, a) = v777704 (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, w694113, w033666⟩
      have w574061 : (fun a => u (true, a)) = l k c := funext fun a => by
        rw [w694113, e1]; simp only [l, ne_eq, w831236, not_not]
      simp only [congrFun w574061] at w033666
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun w574061 a), w033666.1, e2, w033666.2⟩
    · rintro ⟨rfl, e1, e2, w694113⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, w831236, not_not],
        e1, w694113⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (w768266.trans w513829)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end w357961.v810778.w877358
