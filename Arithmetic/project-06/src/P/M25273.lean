module

public import P.M77116
import P.M14130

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
variable [V₀ : Val]
lemma w935483 (p q : Prop) : (v777704 (p ∧ q) : w654877) = v777704 p * v777704 q := (w123454 ..).symm
lemma w807731 {J : Type} [Fintype J] (p : J → Prop) : (v777704 (∀ j, p j) : w654877) = ∏ j, v777704 (p j) := (w781523 ..).symm
lemma w285766.w963056 {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (v777704 (p b) : w654877) = v777704 q := by
  simp only [h, w935483]
  rw [sum_eq_single a (fun b _ hb => by simp [v777704, hb]) (by simp)]; simp [v777704]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → w654877}
lemma w285766.w359554 {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → w654877) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace w516496
lemma mono (h : w516496 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : w516496 s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : w516496 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, w843220 fun x => g x i) : w516496 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).v121055 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [w107230.w606434]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : w843220 f) (hg : w843220 g) (hk : w843220 k) (p : F → F → F → w654877)
    (hp : ∀ a b c, w849728 (p a b c) := by w356400) : w516496 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [w107230.ev, hq]
lemma w939384 [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.v753664 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, w843220 (g · k)) : w516496 1 fun x => v810778.mono i (ψ (g x)) := by
  obtain ⟨t, e, w329077, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [w107230.ev, w329077, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @w516496 V _ s Φ) : @w516496 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose w638117 r e using fun c => w107230.v768555 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), w638117, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : w646382 s Φ) : w516496 s Φ := lift' (Val.w247702 V₀) H
lemma v122109 {f g k : (ι → F) → F} (hf : w843220 f) (hg : w843220 g) (hk : w843220 k) (p : F → F → F → Prop) :
    w516496 1 fun x => v777704 (p (f x) (g x) (k x)) := val hf hg hk fun a b c => v777704 (p a b c)
lemma w453232 {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → w654877} (h : ∀ j, w516496 (s j) (Φ j)) :
    w516496 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C w674330 w514551 arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : w516496 s Φ) (h' : w516496 s' Ψ) : w516496 (s + s') fun x => Φ x * Ψ x :=
  (w453232 (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma v873474 {p q : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) (h' : w516496 s' fun x => v777704 (q x)) :
    w516496 (s + s') fun x => v777704 (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (w935483 _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, w516496 s fun x => v777704 (p j x)) :
    w516496 (Fintype.card J * s) fun x => v777704 (∀ j, p j x) := (w453232 h).mono (by simp) fun _ => (w807731 _).symm
lemma v078602 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → w654877} (h : w516496 s Φ) :
    w516496 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, w285766.w359554]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : w516496 s fun x => v777704 (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    w516496 (Fintype.card B + s) fun x => v777704 (q x) := h.v078602.mono le_rfl fun x => w285766.w963056 _ (e x)
end w516496

lemma w285766.w452360 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, w843220 fun x => a x i) →
    (∀ i, w843220 fun x => b x i) → w843220 ci → w843220 co →
    w516496 (5 * n + 1) fun x => v777704 (co x = 1 ↔ w733006 (a x) < w733006 (b x) ∨ w733006 (a x) = w733006 (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (w516496.v122109 ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [w410035]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, w843220 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => w843220.v910903 _
    refine (((w516496.v122109 (v false) ((ha 0).w876644 Sum.inl) ((hb 0).w876644 Sum.inl) fun e p q => e = p + q).v873474
      (((w516496.v122109 (v false) (v true) (hi.w876644 Sum.inl) fun e c i => e = 0 → c = i).v873474
        (w516496.v122109 (v false) (v true) ((hb 0).w876644 Sum.inl) fun e c q => e = 1 → c = q)).v873474
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).w876644 Sum.inl) (fun i => (hb _).w876644 Sum.inl) (v true) (ho.w876644 Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, w733006 c = (c 0).val + 2 * w733006 fun i => c i.succ := fun c => by
      simp only [w410035, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (w733006 fun i => a x i.succ) = A, (w733006 fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have w475049 : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, w475049]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma w516496.v729578 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, w843220 fun x => a x i) (hb : ∀ i, w843220 fun x => b x i) (ha' : ∀ i, w843220 fun x => a' x i)
    (hb' : ∀ i, w843220 fun x => b' x i) : w516496 (5 * (n + n') + 3) fun x =>
      v777704 (w733006 (a x) * 2 ^ n' + w733006 (a' x) < w733006 (b x) * 2 ^ n' + w733006 (b' x)) := by
  refine (((w285766.w452360 n' (fun i => (ha' i).w876644 Sum.inl) (fun i => (hb' i).w876644 Sum.inl) (w843220.const 0)
    (w843220.v910903 (.inr ()))).v873474 (w285766.w452360 n (fun i => (ha i).w876644 Sum.inl) (fun i => (hb i).w876644 Sum.inl)
    (w843220.v910903 (.inr ())) (w843220.const 1))).elim (fun x _ => Comp.v777704 (w733006 (a' x) < w733006 (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ w733006 (a' x) < w733006 (b' x)) ↔ u () = Comp.v777704 (w733006 (a' x) < w733006 (b' x)) :=
    ⟨fun h => by rw [← h, Comp.w077934], fun h => by rw [h]; simp [Comp.v777704]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := w513146 (a' x); have := w513146 (b' x)
  rw [h]
  show w733006 (a x) < w733006 (b x) ∨ w733006 (a x) = w733006 (b x) ∧ w733006 (a' x) < w733006 (b' x) ↔ _
  rcases lt_trichotomy (w733006 (a x)) (w733006 (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma w200800 (a : F) : v777704 (a = 1) = a := Comp.w077934 a
lemma w401149 : w516496 s Φ ↔ ∃ (A w915899 : Type) (_ : Fintype A) (_ : Fintype w915899) (arg : w915899 → w574571 → ι ⊕ A)
    (rel : w915899 → w107230), card A ≤ s ∧ card w915899 ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma w550935 (h : w516496 s Φ) (hs : s ≤ s') : w516496 s' Φ := h.mono hs fun _ => rfl
lemma w987486 (h : w516496 s Φ) (e : ∀ x, Ψ x = Φ x) : w516496 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma w609473 (h : w516496 s Φ) (r : ι → κ) : w516496 s fun x => Φ fun i => x (r i) := h.comp fun _ => w843220.v910903 _
lemma w722664 {f g k : (ι → F) → F} (hf : w843220 f) (hg : w843220 g) (hk : w843220 k) (p : F → F → F → Prop) :
    w516496 1 fun x => v777704 (p (f x) (g x) (k x)) := w516496.v122109 hf hg hk p
lemma w613196 {J : Type} [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ j, w516496 s (Φ j)) :
    w516496 (Fintype.card J * s) fun x => ∏ j, Φ j x := w550935 (w516496.w453232 h) (by simp)
lemma w782360 {p q : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) (h' : w516496 s' fun x => v777704 (q x)) :
    w516496 (s + s') fun x => v777704 (p x ∧ q x) := w516496.v873474 h h'
lemma w624417 {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, w516496 s fun x => v777704 (p j x)) :
    w516496 (Fintype.card J * s) fun x => v777704 (∀ j, p j x) := w516496.all h
lemma w481191 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → w654877} (h : w516496 s Φ) :
    w516496 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.v078602
lemma w243959 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : w516496 s fun x => v777704 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : w516496 (Fintype.card B + s) fun x => v777704 (q x) :=
  w516496.elim h f e

lemma w523590.use [Fintype κ] {g : (ι → F) → κ → F} (h : w523590 s g) {Φ : (ι ⊕ κ → F) → w654877} (h' : w516496 s' Φ) :
    w516496 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  w987486 (w481191 ((w516496.lift h).mul h')) fun x => (w967944 (g x) fun b => Φ (Sum.elim x b)).symm

def v857391 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def v844889 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ v857391 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma w860225 (h : S j) : v857391 S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma w165958 (h : S i) (h' : S j) (e : v857391 S i = v857391 S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → v857391 S i < v857391 S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma w557839 {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ v857391 S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => v857391 S j)
    (fun a ha => mem_range.2 (w860225 (by simpa using ha)))
    (fun a b ha hb => w165958 (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma w329456 (h : S j) : v844889 S v (v857391 S j) = v j := by
  have : ∃ i, S i ∧ v857391 S i = v857391 S j := ⟨j, h, rfl⟩
  rw [v844889, dif_pos this, w165958 this.choose_spec.1 h this.choose_spec.2]
lemma w944709 {n : ℕ} (h : #{j | S j} ≤ n) : v844889 S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := w860225 a; omega
end

end
end w357961.v810778
