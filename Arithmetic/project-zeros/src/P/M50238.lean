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
    w682678 (w290239 fa w723876 tg w161593) = v777704 (w394501 (fun n => fa n = 1) w723876 tg w161593) := by
  exact w005883 _
lemma w189139 {fa w723876 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {w161593 : (ι → F) → N → V → F}
    (h1 : ∀ n, w843220 (fa · n)) (h2 : ∀ n, w843220 (w723876 · n)) (h3 : ∀ n k, w843220 (tg · n k)) (h4 : ∀ n k, w843220 (w161593 · n k)) (p) :
    w843220 fun x => w290239 (fa x) (w723876 x) (tg x) (w161593 x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype w496529] [Fintype w613442]
  [Fintype w120647] {M k b : ℕ}

lemma w383685 {fa w723876 : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {w161593 : (ι → F) → N → V → F}
    (h1 : ∀ n, w843220 (fa · n)) (h2 : ∀ n, w843220 (w723876 · n)) (h3 : ∀ n k, w843220 (tg · n k)) (h4 : ∀ n k, w843220 (w161593 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    w516496 (1002 * (M * b ^ 3)) fun x => v777704 (w394501 (fun n => fa x n = 1) (w723876 x) (tg x) (w161593 x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((w043679 (J := N) (w613442 := T) (Kv := V) hN hM hb).comp (g := fun x => w290239 (fa x) (w723876 x) (tg x) (w161593 x))
    (w189139 h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => w864253 _ _ _ _

lemma w778384 (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma w102521 [Nonempty ι] (a : F) : w843220 fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

def w498584 (v : R → F) (o : Option R) : F := o.elim 1 v

def w910604 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → w496529 → F) (out : S → Option R → F) : Prop :=
  w394501 (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma w026694 {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → w496529 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    w910604 act ν val nm out ↔ out = v481252 (act · = 1) ν fun i => w498584 (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (w910604 act ν val nm out ↔ out = v481252 (act · = 1) ν fun i => w498584 (val i)) := by
    intro hb
    have hp := w976275 (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [w747903 hν]
    constructor
    · rintro ⟨hP, w512847⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (w506225 _).resolve_right h1
        | some r => exact w512847 s r h1
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => ?_⟩
      exact congrFun (h2 s fun ⟨i, hi, e⟩ => hs ((hb s).2 ⟨i, hi, e⟩)) (some r)
  constructor
  · intro h
    refine (key fun s => ?_).1 h
    obtain ⟨hP, -⟩ := h
    constructor
    · intro hs
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inr s) hs
      rcases j with i | s'
      · exact ⟨i, hj, hn ht.symm⟩
      · exact absurd rfl hr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inl i) hi
      rcases j with i' | s'
      · exact absurd rfl hr
      · obtain rfl : s' = ν i := hn ht.symm
        exact hj
  · intro h
    refine (key fun s => ?_).2 h
    rw [h]
    exact w030610 (ac := fun i => act i = 1) (v := fun i => w498584 (val i)) (fun _ => rfl) s

lemma w278994 [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → w496529 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, w843220 (act · i))
    (h2 : ∀ i t, w843220 fun x => nm (ν x i) t) (h3 : ∀ i r, w843220 (val · i r)) (h4 : ∀ s o, w843220 (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card w496529 + card R + 2 * k + 4 ≤ b) :
    w516496 (1003 * (M * b ^ 3)) fun x => v777704 (w910604 (act x) (ν x) (val x) nm (out x)) := by
  have hP := w383685 (N := I ⊕ S) (T := w496529) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (w723876 := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (w161593 := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [w102521 _, w102521 _])
    (by rintro (i | s) t; exacts [h2 i t, w102521 _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have w512847 : w516496 (card S * (card R * 1)) fun x => v777704 (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    w624417 fun s => w624417 fun r => w722664 (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := w778384 (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (w782360 hP w512847).mono (by nlinarith) fun x => rfl

def w813283 (c : J → Bool ⊕ w613442 → F) (w501155 w : J → w120647 → F) : Prop :=
  w394501 (w696799 c) (w052761 c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ w696799 c j → w j t = 0) ∧ (w696799 c j → (w052761 c j = 0 → w j t = w501155 j t))

lemma w113518 {c : J → Bool ⊕ w613442 → F} {w501155 w : J → w120647 → F} : w813283 c w501155 w ↔ w = lead c w501155 ∧ w071100 c := by
  rw [w813283, w414168]
  constructor
  · rintro ⟨⟨w573381, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, w573381⟩
    by_cases a : w696799 c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (v341924 c j) := by
        rcases w125966 (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (w365854 w573381 a) (w471549 w573381 a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, w573381⟩
    refine ⟨⟨w573381, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (w163743 w573381 a), w327846 w573381 a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, v341924, ite_eq_left r]

lemma w877971 {c : (ι → F) → J → Bool ⊕ w613442 → F} {w501155 w : (ι → F) → J → w120647 → F} (h1 : ∀ j t, w843220 (c · j t))
    (h2 : ∀ j t, w843220 (w501155 · j t)) (h3 : ∀ j t, w843220 (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card w613442 + card w120647 + 2 * k + 4 ≤ b) :
    w516496 (1131 * (M * b ^ 3)) fun x => v777704 (w813283 (c x) (w501155 x) (w x)) := by
  have hP := w383685 (N := J) (T := w613442) (V := w120647) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (w723876 := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (w161593 := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have w512847 : w516496 (card J * (card w120647 * 128)) fun x => v777704 (∀ j t, (¬w696799 (c x) j → w x j t = 0) ∧
      (w696799 (c x) j → (w052761 (c x) j = 0 → w x j t = w501155 x j t))) :=
    w624417 fun j => w624417 fun t => w817915 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := w778384 (N := J) (M := M) (b := b) (a := card w120647) hN (by omega)
  exact (w782360 hP w512847).mono (by nlinarith) fun x => rfl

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
  have hB : #B ≤ 2 ^ η := by
    have h' := Finset.card_le_card_of_injOn nm (t := Finset.univ) (by intro a _; simp)
      fun a ha b hb e => hn a ha b hb e
    simpa [Fintype.card_fun, ZMod.card] using h'
  have hA : #A ≤ 1 := by
    by_contra hc
    have : 2 ^ η * 2 ≤ 2 ^ η * #A := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact Finset.card_le_one.1 hA i hi j hj

private def v694194 {Kg : Type} (c : J → Bool ⊕ w613442 → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ w613442) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

lemma w462007 (hc : w311447) (J w613442 Kg : Type) [Fintype J] [Fintype w613442] [Fintype Kg] {σ η : ℕ}
    (w513829 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ w613442 → F) → (J → Kg → F) → J → v188849 η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ w613442 → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → v188849 η),
        (∀ j t, w843220 (c · j t)) → (∀ j t, w843220 (γ · j t)) → (∀ j t, w843220 (o · j t)) →
        w516496 (10 ^ 12 * card J * (card w613442 + card Kg + σ + 1) ^ 5) fun x => v777704 (o x = col (c x) (γ x))) ∧
      ∀ c γ, w071100 c → (∀ i, w696799 c i → col c γ (v804134 c i) = col c γ i) ∧
        ∀ nm : J → v188849 η, w851305 c γ nm → w851305 c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J w613442 Kg σ η w513829 hη
  refine ⟨fun c γ j t => C (v694194 c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold w523590 at hF
    refine (w516496.comp hF (g := fun x => Sum.elim (v694194 (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg v777704 (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ w573381
    obtain ⟨hm, hk⟩ := hC (v694194 c γ) w573381
    refine ⟨fun i a => funext fun t => (hm i (v804134 c i) (w668531 w573381 a) t).symm, fun nm hn i j w465623 w934057 hg hr hcol => ?_⟩
    refine w327416 nm (hk (γ i) (fun t => C (v694194 c γ) (i, t)) (w052761 c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨w465623, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨w934057, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

def w804666 {a η : ℕ} (s : v188849 a × F × v188849 η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma w379227 {a η : ℕ} : Function.Injective (w804666 (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma w931829 {a η : ℕ} {g : (ι → F) → v188849 a} {r : (ι → F) → F} {m : (ι → F) → v188849 η} (hg : ∀ t, w843220 (g · t))
    (hr : w843220 r) (hm : ∀ t, w843220 (m · t)) (t) : w843220 fun x => w804666 (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

def w420991 {η : ℕ} (nm w : v188849 η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma w547218 {η : ℕ} {nm w : (ι → F) → v188849 η} (hn : ∀ t, w843220 (nm · t)) (hw : ∀ t, w843220 (w · t)) (r) :
    w843220 fun x => w420991 (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end w357961.v810778.w092135
