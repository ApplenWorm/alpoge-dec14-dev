module

public import P.M08877

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma w632640 (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma w896645 (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma w606584 (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma w420489 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma w710985 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ w420489 h h'
lemma w206650 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (w647501 le_rfl le_rfl))
lemma w003977 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (w150855 h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact w632640 (by omega)
  | ((with_reducible apply w647501) <;> pb) | ((with_reducible apply w029762) <;> pb) | ((with_reducible apply w896645); pb))
syntax "w011662" : tactic
macro_rules | `(tactic| w011662) => `(tactic| first
  | with_reducible assumption | exact w606584 (by omega) | ((with_reducible apply w206650) <;> w011662)
  | ((with_reducible apply w420489); (case h' => pb); w011662) | ((with_reducible apply w710985); (case h' => pb); w011662))
macro "nb" : tactic => `(tactic| (apply w003977; (case h => w011662); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma w523590.le {g g' : (ι → F) → κ → F} (h : w523590 s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : w523590 s' g' := by
  rw [funext e]; exact w550935 h hs
lemma w523590.w876644 {g : (ι → F) → κ → F} (h : w523590 s g) (r : ι → R) : w523590 s fun x => g fun i => x (r i) :=
  w609473 h (Sum.map r id)
lemma w523590.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : w523590 s g) (h' : w523590 s' f) :
    w523590 (card κ + (s + s')) fun x => f (g x) :=
  w523590.use (h.w876644 (R := ι ⊕ R) .inl)
    (w609473 h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma w523590.v361912 [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, w523590 s (g j)) :
    w523590 (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  w987486 (w624417 fun j => w609473 (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma w523590.v923614 [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, w523590 s fun x (_ : Unit) => g x k) :
    w523590 (card κ * s) g :=
  w987486 (w624417 fun k => w609473 (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma w523590.w061929 [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    w523590 (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  w550935 (w609473 (w322075 (κ ⊕ Unit) fun y => v777704 ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma w523590.v844889 {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : w523590 (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => v844889 (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  w987486 (w709088 _ J V σ n _ _ _ h (fun j => w843220.v910903 (Sum.inl (act j))) (fun j k => w843220.v910903 (.inl (val j k)))
    fun i k => w843220.v910903 (.inr (i, k))) fun x => by simp [funext_iff]

lemma w603024.w996693 {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : w603024 m S ν)
    (h' : ∀ i, w603024 m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    w523590 ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine w987486 (w550935 (w624417 (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', w952105, w456038, w475049, w303567⟩ : w603024 m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        w987486 w051011 fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', w952105, w456038, w475049, w303567⟩ := h' i
      exact ⟨I', _, μ', fun u => some (w952105 u), w456038, fun ω => congrArg some (w475049 ω), w303567⟩
  have := w523590.use (h3.w876644 (R := R ⊕ Unit) .inl)
    (w523590.use (w303567.w876644 fun i => .inl (.inl i))
    (w609473 (w322075 ((Unit ⊕ I) ⊕ I') fun y => v777704 (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (w952105 fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine w987486 (w550935 this ?_) fun x => by simp only [h2, w475049]; rfl
  have := Nat.mul_le_mul (v638756 h1) (v638756 w456038)
  simp [pow_add, mul_assoc, sq]; omega

def v201439 {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ v857391 S j = i then some h.choose else none
lemma w226660 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    v844889 S v i = (v201439 S i).elim 0 v := by unfold v844889 v201439; split_ifs <;> rfl
lemma w324936 {J : Type} [Fintype J] {S : J → Prop} {i j} : v201439 S i = some j ↔ S j ∧ v857391 S j = i := by
  unfold v201439; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (w165958 h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma w353509 {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma w973816 {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → w654877)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma w354934 {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → w654877} {g : B → w654877} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, v777704 (p a) * f a = ∑ b, v777704 (q b) * g b := by
  simp only [w077934, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def v990159 {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma w524638 {J : Type} [Fintype J] {S : J → Prop} {i} : v201439 S i = none ↔ v990159 S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := w557839 hi; h j (w324936.2 a),
    fun h j a => h ((w324936.1 a).2 ▸ w860225 (w324936.1 a).1)⟩
lemma w123014 (p : Prop) : ((v777704 p : F) = 1) = p := propext (w381184.1 rfl)

end
end w357961.v810778
