module

public import P.M87538
public import P.M77173

@[expose] public section

namespace w357961.v810778.w092135
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {ι I J S N T V R w496529 w613442 w120647 : Type}

def w290239 (fa w723876 : N → F) (tg : N → T → F) (w161593 : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (w723876 p.1)) (tg p.1)) (w161593 p.1)
lemma w864253 (fa w723876 : N → F) (tg : N → T → F) (w161593 : N → V → F) :
    w682678 (w290239 fa w723876 tg w161593) = v777704 (w394501 (fun n => fa n = 1) w723876 tg w161593) := w005883 _
lemma w189139 {fa w723876 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {w161593 : (ι → F) → N → V → F}
    (h1 : ∀ n, w843220 (fa · n)) (h2 : ∀ n, w843220 (w723876 · n)) (h3 : ∀ n k, w843220 (tg · n k)) (h4 : ∀ n k, w843220 (w161593 · n k)) (p) :
    w843220 fun x => w290239 (fa x) (w723876 x) (tg x) (w161593 x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype w496529] [Fintype w613442]
  [Fintype w120647] {M k b : ℕ}

lemma w383685 {fa w723876 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {w161593 : (ι → F) → N → V → F}
    (h1 : ∀ n, w843220 (fa · n)) (h2 : ∀ n, w843220 (w723876 · n)) (h3 : ∀ n k, w843220 (tg · n k)) (h4 : ∀ n k, w843220 (w161593 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    w516496 (1002 * (M * b ^ 3)) fun x => v777704 (w394501 (fun n => fa x n = 1) (w723876 x) (tg x) (w161593 x)) := by
  refine ((w043679 hN hM hb).comp (w189139 h1 h2 h3 h4)).mono ?_ fun x => w864253 ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma w778384 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def w498584 (v : R → F) (o : Option R) : F := o.elim 1 v

def w910604 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → w496529 → F) (out : S → Option R → F) : Prop :=
  w394501 (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma w026694 {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → w496529 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    w910604 act ν val nm out ↔ out = v481252 (act · = 1) ν fun i => w498584 (val i) := by
  have w825371 := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    w976275 (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (w747903 hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((w825371 hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(w506225 _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ w030610 (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (w747903 hν).1 e
    exact ⟨(w825371 hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma w278994 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → w496529 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, w843220 (act · i))
    (h2 : ∀ i t, w843220 fun x => nm (ν x i) t) (h3 : ∀ i r, w843220 (val · i r)) (h4 : ∀ s o, w843220 (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card w496529 + card R + 2 * k + 4 ≤ b) :
    w516496 (1003 * (M * b ^ 3)) fun x => v777704 (w910604 (act x) (ν x) (val x) nm (out x)) := by
  refine w550935 (w782360 (w383685 (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (w624417 fun s => w624417 fun r => w722664 (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := w778384 (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def w813283 (c : J → Bool ⊕ w613442 → F) (w501155 w : J → w120647 → F) : Prop :=
  w394501 (w696799 c) (w052761 c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ w696799 c j → w j t = 0) ∧ (w696799 c j → (w052761 c j = 0 → w j t = w501155 j t))

lemma w113518 {c : J → Bool ⊕ w613442 → F} {w501155 w : J → w120647 → F} : w813283 c w501155 w ↔ w = lead c w501155 ∧ w071100 c := by
  rw [w813283, w414168]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : w696799 c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (w365854 h a) (w471549 h a)]
      rcases w125966 (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (w163743 h a), w327846 h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, v341924, ite_eq_left r]

lemma w877971 {c : (ι → F) → J → Bool ⊕ w613442 → F} {w501155 w : (ι → F) → J → w120647 → F} (h1 : ∀ j t, w843220 (c · j t))
    (h2 : ∀ j t, w843220 (w501155 · j t)) (h3 : ∀ j t, w843220 (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card w613442 + card w120647 + 2 * k + 4 ≤ b) :
    w516496 (1131 * (M * b ^ 3)) fun x => v777704 (w813283 (c x) (w501155 x) (w x)) := by
  refine w550935 (w782360 (w383685 (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (w624417 fun j => w624417 fun t => w782360
      (w722664 (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (w817915 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := w778384 (N := J) (M := M) (b := b) (a := card w120647) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def w311447 : Prop := ∀ (J w613442 Kg : Type) [Fintype J] [Fintype w613442] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J × Fin η → F,
      w523590 (10 ^ 12 * card J * (card w613442 + card Kg + σ + 1) ^ 5) col ∧ ∀ c, w071100 (fun j k => c (j, .inl k)) →
        (∀ i j, v244647 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def w851305 {A B : Type} (c : J → Bool ⊕ w613442 → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, w696799 c i → w696799 c j → γ i = γ j → w052761 c i = w052761 c j → nm i = nm j → i = j

lemma w327416 {η : ℕ} {A B : Finset J} (nm : J → v188849 η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma w462007 (hc : w311447) (J w613442 Kg : Type) [Fintype J] [Fintype w613442] [Fintype Kg] {σ η : ℕ}
    (w513829 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ w613442 → F) → (J → Kg → F) → J → v188849 η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ w613442 → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → v188849 η),
        (∀ j t, w843220 (c · j t)) → (∀ j t, w843220 (γ · j t)) → (∀ j t, w843220 (o · j t)) →
        w516496 (10 ^ 12 * card J * (card w613442 + card Kg + σ + 1) ^ 5) fun x => v777704 (o x = col (c x) (γ x))) ∧
      ∀ c γ, w071100 c → (∀ i, w696799 c i → col c γ (v804134 c i) = col c γ i) ∧
        ∀ nm : J → v188849 η, w851305 c γ nm → w851305 c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J w613442 Kg σ η w513829 hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 w079641 w166225 => ?_, fun c γ h => ?_⟩
  · refine (w516496.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => w279204 ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, w079641 j t, w166225 j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨w456038, w475049⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (w456038 i _ (w668531 h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine w327416 nm (w475049 (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (w052761 c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, w042049⟩ := mem_filter.1 hp
    obtain ⟨-, w087246, w105579, w358612⟩ := mem_filter.1 hq
    exact hn p q p1 w087246 (funext fun t => (w042049 t).trans (w358612 t).symm) (p2.trans w105579.symm) e

def w804666 {a η : ℕ} (s : v188849 a × F × v188849 η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma w379227 {a η : ℕ} : Function.Injective (w804666 (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma w931829 {a η : ℕ} {g : (ι → F) → v188849 a} {r : (ι → F) → F} {m : (ι → F) → v188849 η} (hg : ∀ t, w843220 (g · t))
    (hr : w843220 r) (hm : ∀ t, w843220 (m · t)) (t) : w843220 fun x => w804666 (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def w420991 {η : ℕ} (nm w : v188849 η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma w547218 {η : ℕ} {nm w : (ι → F) → v188849 η} (hn : ∀ t, w843220 (nm · t)) (hw : ∀ t, w843220 (w · t)) (r) :
    w843220 fun x => w420991 (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end w357961.v810778.w092135
