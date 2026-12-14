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

lemma w152891 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : w043798 S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [w689352 fun e => h j e.1 e.2, zero_mul]

lemma w351784 (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : w043798 S ν v (ν j) = v j := by
  rw [w043798, Fintype.sum_eq_single j fun i hi => by rw [w689352 fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma w699608 (h : Set.InjOn ν {j | S j = 1}) {p : P} : w043798 S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [w152891 fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [w351784 h hj, hj]

lemma w082746 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    w043798 (w043798 S ν S) ν' (w043798 S ν v) p = w043798 S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, v777704 (w043798 S ν S q = 1 ∧ ν' q = p) * (v777704 (S j = 1 ∧ ν j = q) * v j) =
      v777704 (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [w689352 (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [w351784 h hj, hj]
    · simp [hj]
  conv_rhs => rw [w043798, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [w043798.eq_1 S ν v, mul_sum]

lemma w955609 (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | w043798 S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((w699608 h).2 ⟨i, hi, rfl⟩) ((w699608 h).2 ⟨j, hj, rfl⟩) e)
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
  rw [w043798, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (w279204 (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [w689352, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma w416968.shift {w767388 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : w416968 s Kv w767388 ν) (sh : Q₁ → v188849 T) :
    w274766 s Kv (fun S => ∀ g, w767388 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [w102351.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine w322627 (w599661 (w609473 h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [w781523, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine w279204 (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, w209394]
  · rw [← sub_add_cancel g (sh p), H, w209394]

lemma w274766.comp {G : (v188849 T × Q → F) → Prop} {ν : (v188849 T × Q → F) → v188849 T × Q → v188849 T × Q₁}
    {G' : (v188849 T × Q₁ → F) → Prop} {ν' : (v188849 T × Q₁ → F) → v188849 T × Q₁ → v188849 T × Q₂}
    (h : w274766 s (Option Kv) G ν) (h' : w274766 s' Kv G' ν') :
    w274766 (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (w043798 S (ν S) S))
      fun S p => ν' (w043798 S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => w955609 (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine w322627 (w256543 (w203413 (w673907 (f := fun y i => y (r₁ i)) h.2 fun _ => .v910903 _)
    (w673907 (f := fun y i => y (r₂ i)) h'.2 fun _ => .v910903 _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, w123454, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : v188849 T × Q => x p.1 (.inl p.2)) = S
  refine (w285766.w963056 (fun g b => w043798 S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : v188849 T × Q₁ => u p.1 (p.2, none)) = w043798 S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← w082746 (h.1 S g₁)]
      exact congrArg (w043798 _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (w082746 (h.1 S g₁) _ _).symm⟩

lemma w274766.mono {G : (v188849 T × Q → F) → Prop} {ν : (v188849 T × Q → F) → v188849 T × Q → v188849 T × Q₂}
    (h : w274766 s Kv G ν) (hs : s ≤ s') : w274766 s' Kv G ν := ⟨h.1, v708981.mono h.2 hs⟩

omit [Val] in
lemma w513242 {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → v188849 T) {S : v188849 T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : v188849 T) :
    wt (fun p => w043798 S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (w699608 h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end w102351
end
end w357961.v810778
