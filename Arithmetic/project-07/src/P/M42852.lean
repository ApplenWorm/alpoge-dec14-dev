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
  w322627 (w256543 h) le_rfl fun x => (w285766.w963056 _ (e x)).symm

lemma w997092 {p q : (v188849 T → ι → F) → Prop} (h : w851932 s fun x => v777704 (p x)) (h' : w851932 s' fun x => v777704 (q x)) :
    w851932 (s + s') fun x => v777704 (p x ∧ q x) := w322627 (w203413 h h') le_rfl fun _ => w935483 _ _

lemma w795572 {I : Type} [Fintype I] {p : I → (v188849 T → ι → F) → Prop} (h : ∀ i, w851932 s fun x => v777704 (p i x)) :
    w851932 (card I * s) fun x => v777704 (∀ i, p i x) := by
  have key : ∀ S : Finset I, w851932 (#S * s) fun x => v777704 (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact w322627 (v708981.loc (w051011 (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact w322627 (w997092 (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def w325772 (Kv : Type) (s : ℕ) (w767388 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  w516496 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => v777704 (w767388 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = v481252 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def w366161 (Kv : Type) (s : ℕ) (w767388 : (v188849 T × J → C → F) → Prop)
    (Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × P)) : Prop :=
  w851932 s fun x : v188849 T → (J ⊕ P) × (C ⊕ Kv) → F => v777704 (w767388 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = v481252 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma w366161.mono {w767388 : (v188849 T × J → C → F) → Prop} {Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × P)}
    (h : w366161 Kv s w767388 Ψ) (hs : s ≤ s') : w366161 Kv s' w767388 Ψ := v708981.mono h hs

lemma w325772.w672876 {w767388 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : w325772 Kv s w767388 φ) (d : P → v188849 T) :
    w366161 Kv s (fun c => ∀ g, w767388 fun a => c (g, a)) fun c => w672876 d fun g => φ fun a => c (g, a) := by
  refine w322627 (w599661 (w609473 h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [w781523, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine w279204 (and_congr_right' ⟨fun H g p r => by rw [H, w403199], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, w403199]

def w319538 {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  v481252 (w620623 Ψ) (c · t) o

lemma w366161.v387518 [Fintype C] [Fintype Kv] {w767388 : (v188849 T × J → C → F) → Prop} {w670345 : (v188849 T × J' → C → F) → Prop}
    {Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × (J' ⊕ P))}
    {w306442 : (v188849 T × J' → C → F) → v188849 T × J' → Option (v188849 T × Q)} (h : w366161 Kv s w767388 Ψ) (h' : w366161 Kv s' w670345 w306442) :
    w366161 Kv (card J' * (card C + card Kv) + (s + s')) (fun c => w767388 c ∧ w670345 (w319538 (Ψ c) c))
      fun c => v387518 (Ψ c) (w306442 (w319538 (Ψ c) c)) := by
  have h1 := w673907 (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => w843220.v910903 _
  have h2 := w673907 (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => w843220.v910903 _
  refine w322627 (w970593 (w997092 h1 h2) (fun x g i => v481252 (w620623 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), w569584, w905209]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => v481252 (w620623 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (w950733 _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => w950733 .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end w357961.v810778.w877358
