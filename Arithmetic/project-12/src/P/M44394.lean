module

public import P.M06369
public import P.M60289

@[expose] public section

namespace w357961.v810778.w733118
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a w091031 : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin (a + 1)) (cd : 𝓜.w227138 → Fin w091031 → F)
variable {X Λ C T w236689 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype w236689] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → w689164 l) → w654877)

abbrev w793557 (w236689 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := w236689 × Fin (2 ^ (M - j))
def w345438 (v : X) : Bool → C ⊕ Λ → Prop := v089970 (st v) (op v)
def w306679 (j : w236689) (p : w626942 J M) : Option X := w197654 γ (w345438 st op) (w793557 w236689 J M) ⟨p.1, j, p.2⟩
def w464543 (j : w236689) (s : w250880 J M) : Option T :=
  (w306679 γ st op j s.1).bind fun v => (v201439 (w345438 st op v true) s.2).bind (w591572 (st v))
def w223229 (cl : Option Λ ↪ (Fin J → F)) (j : w236689) (y : w014574 J M γ w091031 l (a + 1)) : F :=
  (w306679 γ st op j y.1).elim 0 fun v => (v201439 (w345438 st op v y.2.1) y.2.2.1).elim 0 (w653717 e cd (st v) (op v) cl) y.2.2.2
def w911346 (w236689 : Type) [Fintype w236689] (J M : ℕ) : Prop := ∀ v, ∃! p : w236689 × w626942 J M, w306679 γ st op p.1 p.2 = some v

variable {γ st op}

lemma w179509 (h : J ≤ M) (j : Fin (J + 1)) : card (w793557 w236689 J M j) * 2 ^ j.1 = card w236689 * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma w537074 (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + v990159 (w345438 st op v true)) + v990159 (w345438 st op v false)) ≤ card w236689 * (2 ^ M * γ)) :
    w911346 γ st op w236689 J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := w026864 (Pl := w793557 w236689 J M) hγ h1
    (fun j => by rwa [← mul_assoc, w179509 hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma w609417 {j : w236689} {p : w626942 J M} {v : X} (h : w306679 γ st op j p = some v) (b : Bool) :
    v990159 (w345438 st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := w812037 h b

lemma w054486 {j : w236689} {s : w250880 J M} {t : T} : w464543 γ st op j s = some t ↔ ∃ v i, w306679 γ st op j s.1 = some v ∧
    v201439 (w345438 st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [w464543, Option.bind_eq_some_iff, w591572, Option.join_eq_some_iff]

lemma w401370 (h : w911346 γ st op w236689 J M) {s s' : w236689 × w250880 J M} {v : X} {i : C ⊕ Λ}
    (c : w306679 γ st op s.1 s.2.1 = some v) (d : v201439 (w345438 st op v true) s.2.2 = some i)
    (c' : w306679 γ st op s'.1 s'.2.1 = some v) (d' : v201439 (w345438 st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (w241858 d d')]

lemma w930523 (h : w911346 γ st op w236689 J M) (t : T) :
    (∃ (j : w236689) (s : w250880 J M), w464543 γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := w054486.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (w531093 (w609417 hp true) (.inr i)).1 (by simp [w345438, v089970, w591572, hi])
  exact ⟨j, ⟨p, s⟩, w054486.2 ⟨v, i, hp, hs, hi⟩⟩

lemma w070973 (h : w911346 γ st op w236689 J M) (t : T) :
    (∀ (j : w236689) (s : w250880 J M), w464543 γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, w930523 h]

lemma w484658 (h : w911346 γ st op w236689 J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : w236689 × w250880 J M, w464543 γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (w930523 h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, w915672⟩ := w054486.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := w054486.1 hs'
  cases (hu (v, i) w915672).trans (hu (v', i') d3).symm
  exact w401370 h d1 d2 c1 c2

lemma w831429 (h : w911346 γ st op w236689 J M) {A : Type} (S : A → T) :
    #{s : w236689 × w250880 J M | ∃ t, w464543 γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : w236689 × w250880 J M) => w306679 γ st op s.1 s.2.1 = some p.1 ∧
    v201439 (w345438 st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, w915672⟩ := w054486.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, w915672⟩, c1, c2⟩
  · exact w401370 h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma v640202 (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (v638756 (by omega)) (by cases b <;> simp [hγ]))))

def w235429 (st : X → Λ → Option (Option T)) (op : X → C → (Λ → w689164 l) → w654877) (x : T → w689164 l) (v : X) : w654877 :=
  ∑ w : Λ → w689164 l, v777704 (∀ i, v795985 x (st v i) (w i)) * ∏ c, op v c w

lemma w619359 {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (w825371 : ∀ v c, op v c = 1 ∨ 𝓜.w588642 Λ (op v c)) (x : T → w689164 l) (j : w236689) :
    w647542 e cd J M γ (Sum.elim (w223229 e cd γ st op cl j) fun p => (w464543 γ st op j p.1).elim 0 x p.2) =
      ∏ p : w626942 J M, (w306679 γ st op j p).elim 1 (w235429 st op x) := by
  simp only [w647542, Sum.elim_inl, Sum.elim_inr, w223229, w464543, v640202 hγ _ true, v640202 hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : w306679 γ st op j p with _ | v
  · refine (w389193 e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [v089970]) (by rintro (_ | _) <;> simp [v089970, w591572]) (by simp)
      x).trans ?_
    simpa [v795985, funext_iff] using w967944 (K := w654877) (0 : Λ → w689164 l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact w389193 e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => v201439 (w345438 st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => v201439 (w345438 st op v true) s) hl hc h0 (w825371 v) (w531093 (w609417 hp false))
      (w531093 (w609417 hp true)) (fun _ _ _ p q => Fin.ext (w241858 p q)) x

lemma w017265 (h : w911346 γ st op w236689 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (w825371 : ∀ v c, op v c = 1 ∨ 𝓜.w588642 Λ (op v c)) (x : T → w689164 l) :
    ∏ j : w236689, w647542 e cd J M γ (Sum.elim (w223229 e cd γ st op cl j) fun p => (w464543 γ st op j p.1).elim 0 x p.2) =
      ∏ v, w235429 st op x v := by
  simp only [w619359 e cd hl hc h0 hγ w825371]
  rw [← Fintype.prod_prod_type']
  exact w973816 (fun q : w236689 × w626942 J M => w306679 γ st op q.1 q.2) _ fun v _ => h v

lemma w893722 : ∑ v, v990159 (w345438 st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [v990159, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma w147207 : ∑ v, v990159 (w345438 st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [v990159, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [w345438, v089970, w591572, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma w577799 {w435135 w253276 : Type} [Fintype w435135] {st : X → Λ → Option (Option (w435135 ⊕ w253276))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card w435135 + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma w269669 {Z : ℕ} (hγ : 1 ≤ γ) (w512847 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + v990159 (w345438 st op v true)) + v990159 (w345438 st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : v990159 (w345438 st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : v990159 (w345438 st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ w512847]

end
end w357961.v810778.w733118
