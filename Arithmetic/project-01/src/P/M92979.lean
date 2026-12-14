import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M03938

namespace w247045.U

open w217432
open w242173.w954241 (w579524 w392675 w888968 w878225 w717906 w341449)
variable {A B : Type} [Primcodable A] [Primcodable B] [Primcodable w340002] (e : w262670)

abbrev w612598 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], w579524 l → Prop

abbrev w419881 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], w579524 l → PadicAlgCl l

def w673381 (P : w612598 A) : Prop :=
  ∃ Q : w209874 A, v750849 Q ∧ ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l (w392675 (e l) V)

def w193074 (F : w419881 A) : Prop :=
  ∃ G : v412880 (A × ℕ), w239940 G ∧ ∀ a k l [Fact l.Prime] V,
    F a l (fun s => V (s + k)) = G (a, k) l (w392675 (e l) V)

variable {e} {P Q : w612598 A} {F G : w419881 A}
namespace w193074

theorem v910903 (s : ℕ) {i : A → ℕ} (hi : Computable i) : w193074 e fun a _ _ V => V s (i a) :=
  ⟨_, w239940.v910903 (i := fun x : A × ℕ => Nat.pair (s + x.2 + 1) (i x.1)) (by fun_prop),
    fun a k l _ V => by simp [w392675]⟩

theorem const {c : A → w340002} (hc : Computable c) : w193074 e fun a l _ _ => e l (c a) :=
  ⟨_, w239940.v910903 (i := fun x : A × ℕ => Nat.pair 0 (Encodable.encode (c x.1))) (by fun_prop),
    fun a k l _ V => by simp [w392675, w878225]⟩

theorem v665726 : w193074 e fun (_ : A) _ _ _ => 0 := ⟨_, w239940.v665726, fun _ _ _ _ _ => rfl⟩

theorem mul (h : w193074 e F) (h' : w193074 e G) : w193074 e fun a l _ V => F a l V * G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.mul hg, fun a k l _ V => by simp only [h, h']⟩

theorem v945294 {F : w419881 (A × B)} (h : w193074 e F) {L : A → List B}
    (hL : Computable L) : w193074 e fun a l _ V => ((L a).map fun b => F (a, b) l V).sum := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, w239940.v945294 (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem v967958 {F : w419881 (A × B)} (h : w193074 e F) {L : A → List B}
    (hL : Computable L) : w193074 e fun a l _ V => ((L a).map fun b => F (a, b) l V).prod := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, w239940.v967958 (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem eq (h : w193074 e F) (h' : w193074 e G) : w673381 e fun a l _ V => F a l V = G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, (hf.eq hg).index (g := fun a : A => (a, 0)) (by fun_prop), fun a l _ V => by
    rw [← h, ← h']; rfl⟩

end w193074

namespace w673381

theorem w587039 (h : w673381 e P) (h' : ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l V) : w673381 e Q := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun a l _ V => (h' _ _ _).symm.trans (h a l V)⟩

theorem comp (h : w673381 e P) {g : B → A} (hg : Computable g) : w673381 e fun b l _ V => P (g b) l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.index hg, fun a l _ V => h _ l V⟩

theorem v560486 (h : w673381 e P) : w673381 e fun a l _ V => ¬ P a l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.v560486, fun a l _ V => by simp only [h]⟩

theorem v873474 (h : w673381 e P) (h' : w673381 e Q) : w673381 e fun a l _ V => P a l V ∧ Q a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.v873474 hg, fun a l _ V => by simp only [h, h']⟩

theorem v817128 (h : w673381 e P) (h' : w673381 e Q) : w673381 e fun a l _ V => P a l V → Q a l V :=
  (h.v873474 h'.v560486).v560486.w587039 fun _ _ _ _ => by tauto

theorem const {q : A → Prop} (hq : ComputablePred q) : w673381 e fun a _ _ _ => q a :=
  ⟨_, v750849.const hq, fun _ _ _ _ => Iff.rfl⟩

theorem w785399 {R : A → w612598 B} {L : A → List B} (hL : Computable L)
    (h : w673381 e fun (x : A × B) l _ V => R x.1 x.2 l V) :
    w673381 e fun a l _ V => ∀ b ∈ L a, R a b l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.w785399 hL, fun a l _ V => forall₂_congr fun b _ => h (a, b) l V⟩

theorem w474974 {R : A → w612598 B} {L : A → List B} (hL : Computable L)
    (h : w673381 e fun (x : A × B) l _ V => R x.1 x.2 l V) : w673381 e fun a l _ V => ∃ b ∈ L a, R a b l V :=
  (w785399 (R := fun a b l _ V => ¬ R a b l V) hL h.v560486).v560486.w587039 fun _ _ _ _ => by simp

theorem w242823 {R : A → w612598 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : w673381 e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : w673381 e fun a l _ V => ∀ b < n a, R a b l V :=
  (w785399 (w686899.v377363 hn) h).w587039 fun _ _ _ _ => by simp

theorem w818259 {R : A → w612598 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : w673381 e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : w673381 e fun a l _ V => ∃ b < n a, R a b l V :=
  (w474974 (w686899.v377363 hn) h).w587039 fun _ _ _ _ => by simp

theorem ex {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → w579524 l → Prop}
    (h : w673381 e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    w673381 e fun a l _ V => ∃ w, R a l w V := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : v750849 fun a p _ v => (φ a).v795985 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  let r : A → ℕ → ℕ := fun a i => if i.unpair.1 = 1 then i.unpair.2 else (φ a).v775217 + 1 +
    if i.unpair.1 = 0 then i else Nat.pair (i.unpair.1 - 1) i.unpair.2
  have hr : Computable fun x : A × ℕ => r x.1 x.2 :=
    w686899.v947633 (w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop) (w686899.add (w686899.v639272 (hφ.comp Computable.fst))
      (w686899.v947633 (w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))
  refine ⟨_, (w341449 h1 hr).w250460 (w686899.v639272 hφ), fun a l _ V => ?_⟩
  have key : ∀ (w : ℕ → PadicAlgCl l) (wl : List (PadicAlgCl l)), wl.length = (φ a).v775217 + 1 →
      (∀ i ≤ (φ a).v775217, wl.getD i 0 = w i) →
      (R a l w V ↔ (φ a).v795985 l fun i => v987712 wl (w392675 (e l) V) (r a i)) := by
    intro w wl h2 h3
    refine ((h a l fun s => Nat.casesOn s w V).trans (h0 _ _ _)).trans (w717906 _ fun i hi => ?_)
    have h4 := (Nat.unpair_right_le i).trans hi
    simp only [r]
    rcases h5 : i.unpair.1 with _ | _ | s
    · simp only [zero_ne_one, if_false, if_true, w311449 h2, w392675, h5]
      rfl
    · rw [if_pos (by rfl), w623674 _ (by omega), ← List.getD_eq_getElem _ 0, h3 _ h4]
      simp only [w392675, h5]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), w311449 h2]
      simp [w392675, h5]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(List.range ((φ a).v775217 + 1)).map w, by simp, (key w _ (by simp) fun i hi => ?_).mp hw⟩
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
    simp
  · rintro ⟨wl, h2, h3⟩
    exact ⟨_, (key (fun i => wl.getD i 0) wl h2 fun _ _ => rfl).mpr h3⟩

theorem all {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → w579524 l → Prop}
    (h : w673381 e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    w673381 e fun a l _ V => ∀ w, R a l w V :=
  (ex (R := fun a l _ w V => ¬ R a l w V) h.v560486).v560486.w587039 fun _ _ _ _ => by simp

theorem w617252 (he : w052514 e) (h : w673381 e P) :
    ComputablePred fun x : A × ℕ => ∃ _ : Fact x.2.Prime, P x.1 x.2 fun _ _ => 0 := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : v750849 fun a p _ v => (φ a).v795985 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (w686899.w536098 (h1.v167248 he) (g := fun x : A × ℕ => (x.1, x.2,
    (List.range ((φ x.1).v775217 + 1)).map fun i => if i.unpair.1 = 0 then w888968 w340002 i.unpair.2 else 0))
    (Computable.fst.pair (Computable.snd.pair (w686899.map (w686899.v377363 (w686899.v639272 (hφ.comp Computable.fst)))
      (w686899.v947633 (w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))))).of_eq
    fun x => ?_
  obtain ⟨a, l⟩ := x
  refine exists_congr fun _ => ?_
  refine (w717906 _ fun i hi => ?_).trans ((h a l fun _ _ => 0).trans (h0 _ _ _)).symm
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [List.getElem_map, List.getElem_range, w392675]
  rcases i.unpair.1 with _ | s <;> simp

end w673381

end w247045.U
