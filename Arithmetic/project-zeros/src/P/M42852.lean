module
public import P.M85880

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

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma w970593 {B : Type} [Fintype B] {p : (v188849 T → ι ⊕ B → F) → Prop} {q : (v188849 T → ι → F) → Prop}
    (h : w851932 s fun x => v777704 (p x)) (f : (v188849 T → ι → F) → v188849 T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : w851932 (card B + s) fun x => v777704 (q x) :=
  w322627 (w256543 h) le_rfl fun x => (w285766.w963056 (f x) fun b => e x b).symm

lemma w997092 {p q : (v188849 T → ι → F) → Prop} (h : w851932 s fun x => v777704 (p x)) (h' : w851932 s' fun x => v777704 (q x)) :
    w851932 (s + s') fun x => v777704 (p x ∧ q x) :=
  w322627 (w203413 h h') le_rfl fun x => w935483 _ _

lemma w795572 {I : Type} [Fintype I] {p : I → (v188849 T → ι → F) → Prop} (h : ∀ i, w851932 s fun x => v777704 (p i x)) :
    w851932 (card I * s) fun x => v777704 (∀ i, p i x) := by
  have key (S : Finset I) : w851932 (S.card * s) fun x => v777704 (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact w322627 (w797114.loc (T := T) (w051011 (s := 0) (ι := ι))) (by simp) fun x => by simp [v777704]
    | insert a S ha ih =>
      exact w322627 (w997092 (h a) ih) (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x => by simp [forall_eq_or_imp]
  exact w322627 (key univ) (by simp) fun x => by simp

variable [Fintype J] [Fintype J']

def w325772 (Kv : Type) (s : ℕ) (w767388 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  w516496 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => v777704 (w767388 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = v481252 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def w366161 (Kv : Type) (s : ℕ) (w767388 : (v188849 T × J → C → F) → Prop)
    (Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × P)) : Prop :=
  w851932 s fun x : v188849 T → (J ⊕ P) × (C ⊕ Kv) → F => v777704 (w767388 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = v481252 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma w366161.mono {w767388 : (v188849 T × J → C → F) → Prop} {Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × P)}
    (h : w366161 Kv s w767388 Ψ) (hs : s ≤ s') : w366161 Kv s' w767388 Ψ :=
  w322627 h hs fun _ => rfl

lemma w325772.w672876 {w767388 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : w325772 Kv s w767388 φ) (d : P → v188849 T) :
    w366161 Kv s (fun c => ∀ g, w767388 fun a => c (g, a)) fun c => w672876 d fun g => φ fun a => c (g, a) := by
  refine w322627 (w599661 (T := T) (w609473 h fun y => ((Sum.elim 0 d y.1 : v188849 T), y))) le_rfl fun x => ?_
  rw [← w807731]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r => ?_⟩
    rw [hm (g + d p) p r, w403199]
  · intro H
    refine ⟨fun g => (H g).1, fun g p r => ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := w403199 (d := d) (φ := fun g => φ fun a t => x g (.inl a, .inl t))
      (fun o => x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

def w319538 {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  v481252 (w620623 Ψ) (c · t) o

lemma w366161.v387518 [Fintype C] [Fintype Kv] {w767388 : (v188849 T × J → C → F) → Prop} {w670345 : (v188849 T × J' → C → F) → Prop}
    {Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × (J' ⊕ P))}
    {w306442 : (v188849 T × J' → C → F) → v188849 T × J' → Option (v188849 T × Q)} (h : w366161 Kv s w767388 Ψ) (h' : w366161 Kv s' w670345 w306442) :
    w366161 Kv (card J' * (card C + card Kv) + (s + s')) (fun c => w767388 c ∧ w670345 (w319538 (Ψ c) c))
      fun c => v387518 (Ψ c) (w306442 (w319538 (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun a => .inl (.inl a, i.2)) fun k => k.elim (fun j => .inr (j, i.2)) fun p => .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun j => .inr (j, i.2)) fun q => .inl (.inr (.inl q), i.2)
  have H := w997092 (w673907 (f := fun z i => z (r1 i)) h fun i => ⟨r1 i, id, fun _ => rfl⟩)
    (w673907 (f := fun z i => z (r2 i)) h' fun i => ⟨r2 i, id, fun _ => rfl⟩)
  let c : (v188849 T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → v188849 T × J → C → F := fun x o t => x o.1 (.inl o.2, .inl t)
  have H2 := w970593 (q := fun x => (w767388 (c x) ∧ w670345 (w319538 (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = v481252 (w877358.v387518 (Ψ (c x)) (w306442 (w319538 (Ψ (c x)) (c x)))) (fun o => x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g w917840 => v481252 (w620623 (Ψ (c x))) (fun o => x o.1 (.inl o.2, w917840.2)) (g, w917840.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g w917840 => v481252 (w620623 (Ψ (c x))) (fun o => x o.1 (.inl o.2, w917840.2)) (g, w917840.1) := by
      funext g w917840
      rw [w950733]; exact h1 g (.inl w917840.1) w917840.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r => ?_⟩
    cases p with
    | inl q => rw [w569584]; exact h2 g q r
    | inr p => rw [w905209]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r => ?_⟩, hG', fun g q r => ?_⟩
    · cases p with
      | inl j => exact w950733 (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [w905209] at e; exact e
    · have e := hq g (.inl q) r; rw [w569584] at e; exact e

end
end w357961.v810778.w877358
