module
public import P.M78752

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

def w043798 {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, v777704 (S j = 1 ∧ ν j = p) * v j

namespace w102351
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma w152891 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : w043798 S ν v p = 0 := by
  exact Finset.sum_eq_zero fun j _ => by rw [w689352 fun h' => h j h'.1 h'.2, zero_mul]

lemma w351784 (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : w043798 S ν v (ν j) = v j := by
  unfold w043798
  rw [Fintype.sum_eq_single j fun i hi => by
    rw [w689352 fun h' => hi (h h'.1 hj h'.2), zero_mul], w147641 ⟨hj, rfl⟩, one_mul]

lemma w699608 (h : Set.InjOn ν {j | S j = 1}) {p : P} : w043798 S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  constructor
  · intro h1
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [w152891 hn] at h1
    exact zero_ne_one h1
  · rintro ⟨j, hj, rfl⟩
    exact (w351784 h hj).trans hj

lemma w082746 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    w043798 (w043798 S ν S) ν' (w043798 S ν v) p = w043798 S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, v777704 (w043798 S ν S q = 1 ∧ ν' q = p) * (v777704 (S j = 1 ∧ ν j = q) * v j) =
      v777704 (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [w689352 (p := S j = 1 ∧ ν j = q) fun h' => hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [w351784 h hj]; simp [hj]
    · simp [hj]
  calc w043798 (w043798 S ν S) ν' (w043798 S ν v) p
      = ∑ q, v777704 (w043798 S ν S q = 1 ∧ ν' q = p) * ∑ j, v777704 (S j = 1 ∧ ν j = q) * v j := rfl
    _ = ∑ j, ∑ q, v777704 (w043798 S ν S q = 1 ∧ ν' q = p) * (v777704 (S j = 1 ∧ ν j = q) * v j) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => key j

end

variable [Val]

def w416968 (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (w767388 : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, w767388 S → Set.InjOn (ν S) {j | S j = 1}) ∧
  w516496 s fun x : J ⊕ (J ⊕ P) × Kv → F => v777704 (w767388 (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    w043798 (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def w274766 {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (w767388 : (v188849 T × Q → F) → Prop)
    (ν : (v188849 T × Q → F) → v188849 T × Q → v188849 T × Q') : Prop :=
  (∀ S, w767388 S → Set.InjOn (ν S) {p | S p = 1}) ∧
  w851932 s fun x : v188849 T → Q ⊕ (Q ⊕ Q') × Kv → F => v777704 (w767388 (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = w043798 (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → v188849 T) (S : v188849 T × Q → F) (p : v188849 T × Q) : v188849 T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma w209394 (ν : (Q → F) → Q → Q₁) (sh : Q₁ → v188849 T) (S v : v188849 T × Q → F) (g : v188849 T) (p : Q₁) :
    w043798 S (shift ν sh S) v (g + sh p, p) =
      w043798 (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  simp only [w043798]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => Finset.sum_eq_zero fun q _ => by
    rw [w689352, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * _) (w279204 ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩

lemma w416968.shift {w767388 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : w416968 s Kv w767388 ν) (sh : Q₁ → v188849 T) :
    w274766 s Kv (fun S => ∀ g, w767388 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [w102351.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := w599661 (T := T) (w609473 h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv =>
      (Sum.elim (fun q => ((0 : v188849 T), Sum.inl q))
        (fun c => (c.1.elim (fun _ => 0) sh, Sum.inr c)) i : v188849 T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine w322627 H le_rfl fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, w781523]
    refine w279204 ⟨fun ⟨hG, hO⟩ g => ⟨hG g, fun p k => ?_⟩, fun H => ⟨fun g => (H g).1, fun g q k => ?_⟩⟩
    · rw [hO, w209394]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (w209394 ν sh (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma w274766.comp {G : (v188849 T × Q → F) → Prop} {ν : (v188849 T × Q → F) → v188849 T × Q → v188849 T × Q₁}
    {G' : (v188849 T × Q₁ → F) → Prop} {ν' : (v188849 T × Q₁ → F) → v188849 T × Q₁ → v188849 T × Q₂}
    (h : w274766 s (Option Kv) G ν) (h' : w274766 s' Kv G' ν') :
    w274766 (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (w043798 S (ν S) S))
      fun S p => ν' (w043798 S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ => ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : w043798 S (ν S) S (ν S p₁) = 1 := (w351784 (h.1 S hG) h₁).trans h₁
    have a₂ : w043798 S (ν S) S (ν S p₂) = 1 := (w351784 (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q => .inl (.inl q)) fun c =>
        c.1.elim (fun q => c.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun q₁ => .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ => .inr (q₁, none)) fun c =>
        c.1.elim (fun q₁ => .inr (q₁, some c.2)) fun q₂ => .inl (.inr (.inr q₂, c.2))
    have H := w256543 (B := Q₁ × Option Kv)
      (w203413 (w673907 h.2 (f := fun z i => z (r₁ i)) fun i => ⟨r₁ i, id, fun _ => rfl⟩)
        (w673907 h'.2 (f := fun z i => z (r₂ i)) fun i => ⟨r₂ i, id, fun _ => rfl⟩))
    refine w322627 H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x => ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← w935483]
    refine (w285766.w963056 (fun g (c : Q₁ × Option Kv) => w043798 (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b => ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) => w043798 (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g => funext fun c => by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k => ?_⟩
      rw [hO, w082746 (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o => by cases o <;> rfl⟩, ?_, fun g q k => ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, w082746 (h.1 _ hG)]

lemma w274766.mono {G : (v188849 T × Q → F) → Prop} {ν : (v188849 T × Q → F) → v188849 T × Q → v188849 T × Q₂}
    (h : w274766 s Kv G ν) (hs : s ≤ s') : w274766 s' Kv G ν := by
  exact ⟨h.1, w322627 h.2 hs fun _ => rfl⟩

omit [Val] in
lemma w513242 {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → v188849 T) {S : v188849 T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : v188849 T) :
    wt (fun p => w043798 S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  have hsub : ({p | w043798 S (shift ν (fun p => ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      Finset.univ.biUnion fun d => ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q => S (g - ι d, q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w699608 h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  unfold wt
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.card_image_le

end w102351
end
end w357961.v810778
