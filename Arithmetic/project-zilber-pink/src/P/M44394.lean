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

variable {l a w091031 : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin (a + 1))
  (cd : 𝓜.w227138 → Fin w091031 → F)
variable {X Λ C T w236689 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype w236689] {J M : ℕ}
  (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → w689164 l) → w654877)

abbrev w793557 (w236689 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := w236689 × Fin (2 ^ (M - j))
def w345438 (v : X) : Bool → C ⊕ Λ → Prop := v089970 (st v) (op v)
def w306679 (j : w236689) (p : w626942 J M) : Option X := w197654 γ (w345438 st op) (w793557 w236689 J M) ⟨p.1, j, p.2⟩
def w464543 (j : w236689) (s : w250880 J M) : Option T :=
  (w306679 γ st op j s.1).bind fun v => (v201439 (w345438 st op v true) s.2).bind (w591572 (st v))
def w223229 (cl : Option Λ ↪ (Fin J → F)) (j : w236689) (y : w014574 J M γ w091031 l (a + 1)) : F :=
  (w306679 γ st op j y.1).elim 0 fun v =>
    (v201439 (w345438 st op v y.2.1) y.2.2.1).elim 0 (w653717 e cd (st v) (op v) cl) y.2.2.2
def w911346 (w236689 : Type) [Fintype w236689] (J M : ℕ) : Prop :=
  ∀ v, ∃! p : w236689 × w626942 J M, w306679 γ st op p.1 p.2 = some v

variable {γ st op}

lemma w179509 (h : J ≤ M) (j : Fin (J + 1)) :
    card (w793557 w236689 J M j) * 2 ^ j.1 = card w236689 * 2 ^ M := by
  simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((Nat.le_of_lt_succ j.2).trans h)]

lemma w537074 (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + v990159 (w345438 st op v true)) + v990159 (w345438 st op v false)) ≤
      card w236689 * (2 ^ M * γ)) :
    w911346 γ st op w236689 J M := by
  intro v
  obtain ⟨⟨j, w, q⟩, w573381, hu⟩ := w026864 (ac := w345438 st op) (Pl := w793557 w236689 J M) hγ h1
    (fun j => by rwa [← mul_assoc, w179509 hM, mul_assoc]) v
  exact ⟨⟨w, j, q⟩, w573381, fun ⟨w', j', q'⟩ h' => by cases hu ⟨j', w', q'⟩ h'; rfl⟩

lemma w609417 {j : w236689} {p : w626942 J M} {v : X} (h : w306679 γ st op j p = some v) (b : Bool) :
    v990159 (w345438 st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ :=
  w812037 h b

lemma w054486 {j : w236689} {s : w250880 J M} {t : T} :
    w464543 γ st op j s = some t ↔ ∃ v i, w306679 γ st op j s.1 = some v ∧
      v201439 (w345438 st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [w464543, Option.bind_eq_some_iff, Sum.exists, w591572, Option.join_eq_some_iff]

lemma w401370 (h : w911346 γ st op w236689 J M) {s s' : w236689 × w250880 J M} {v : X} {i : C ⊕ Λ}
    (c : w306679 γ st op s.1 s.2.1 = some v) (d : v201439 (w345438 st op v true) s.2.2 = some i)
    (c' : w306679 γ st op s'.1 s'.2.1 = some v) (d' : v201439 (w345438 st op v true) s'.2.2 = some i) :
    s = s' := by
  obtain ⟨j, p, k⟩ := s
  obtain ⟨j', p', k'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  cases Fin.ext (w241858 d d')
  rfl

lemma w930523 (h : w911346 γ st op w236689 J M) (t : T) :
    (∃ (j : w236689) (s : w250880 J M), w464543 γ st op j s = some t) ↔
      ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨_, _, hs⟩ => (w054486.1 hs).imp fun _ ⟨i, _, _, hi⟩ => ⟨i, hi⟩,
    fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨k, hk⟩ := (w531093 (w609417 hp true) (.inr i)).1 (by simp [w345438, v089970, w591572, hi])
  exact ⟨j, ⟨p, k⟩, w054486.2 ⟨v, i, hp, hk, hi⟩⟩

lemma w070973 (h : w911346 γ st op w236689 J M) (t : T) :
    (∀ (j : w236689) (s : w250880 J M), w464543 γ st op j s ≠ some t) ↔
      ∀ v i, st v i ≠ some (some t) := by
  simpa only [not_exists] using (w930523 h t).not

lemma w484658 (h : w911346 γ st op w236689 J M) {t : T}
    (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : w236689 × w250880 J M, w464543 γ st op s.1 s.2 = some t := by
  obtain ⟨⟨v, i⟩, w731994, hu⟩ := ht
  refine existsUnique_of_exists_of_unique (by simpa using (w930523 h t).2 ⟨v, i, w731994⟩)
    fun s s' hs hs' => ?_
  obtain ⟨v₁, i₁, c, d, e₁⟩ := w054486.1 hs
  obtain ⟨v₂, i₂, c', d', e₂⟩ := w054486.1 hs'
  cases hu (v₁, i₁) e₁; cases hu (v₂, i₂) e₂
  exact w401370 h c d c' d'

lemma w831429 (h : w911346 γ st op w236689 J M) {A : Type} (S : A → T) :
    #{s : w236689 × w250880 J M | ∃ t, w464543 γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton (r := fun s p => w306679 γ st op s.1 s.2.1 = some p.1 ∧
    v201439 (w345438 st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_)
    fun p _ s₁ h₁ s₂ h₂ => w401370 h h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
  obtain ⟨v, i, c, d, hst⟩ := w054486.1 (mem_filter.1 hs).2.choose_spec
  exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, _, hst⟩, c, d⟩

lemma v640202 (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt]
  have := Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 j.2)
  have := s.2
  cases b <;> simp only [cond_true, cond_false, mul_one] at this <;> nlinarith

def w235429 (st : X → Λ → Option (Option T)) (op : X → C → (Λ → w689164 l) → w654877) (x : T → w689164 l)
    (v : X) : w654877 :=
  ∑ w : Λ → w689164 l, v777704 (∀ i, v795985 x (st v i) (w i)) * ∏ c, op v c w

lemma w619359 {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (w825371 : ∀ v c, op v c = 1 ∨ 𝓜.w588642 Λ (op v c))
    (x : T → w689164 l) (j : w236689) :
    w647542 e cd J M γ
        (Sum.elim (w223229 e cd γ st op cl j) fun p => (w464543 γ st op j p.1).elim 0 x p.2) =
      ∏ p : w626942 J M, (w306679 γ st op j p).elim 1 (w235429 st op x) := by
  refine prod_congr rfl fun p _ => ?_
  have w628036 : ∀ s : Fin (2 ^ p.1.1 * γ), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    v640202 hγ p.1 false
  have w233964 : ∀ s : Fin (2 ^ p.1.1 * 1), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    v640202 hγ p.1 true
  simp only [Sum.elim_inl, Sum.elim_inr, w223229, w464543, w628036, w233964]
  rcases hp : w306679 γ st op j p with _ | v
  · refine (w389193 e cd (fun _ => none) (fun _ : C => 1) (fun _ => none) (fun _ => none) hl hc h0
      (by simp) (by simp [v089970, Sum.forall]) (by simp [v089970, w591572, Sum.forall]) (by simp) x).trans
      ((sum_congr rfl fun w _ => ?_).trans (w967944 0 fun _ => 1))
    simp [v795985, funext_iff]
  · simp only [Option.elim_some, Option.bind_some, w235429]
    exact w389193 e cd _ _ _ _ hl hc h0 (w825371 v) (w531093 (w609417 hp false))
      (w531093 (w609417 hp true)) (fun _ _ _ a b => Fin.ext (w241858 a b)) x

lemma w017265 (h : w911346 γ st op w236689 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (w825371 : ∀ v c, op v c = 1 ∨ 𝓜.w588642 Λ (op v c)) (x : T → w689164 l) :
    ∏ j : w236689, w647542 e cd J M γ
        (Sum.elim (w223229 e cd γ st op cl j) fun p => (w464543 γ st op j p.1).elim 0 x p.2) =
      ∏ v, w235429 st op x v := by
  simp only [w619359 e cd hl hc h0 hγ w825371 x]
  rw [← Fintype.prod_prod_type']
  exact w973816 _ _ fun v _ => h v

lemma w893722 : ∑ v, v990159 (w345438 st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [v990159, card_filter, Fintype.sum_sum_type, sum_add_distrib, Fintype.sum_prod_type]
  rw [add_comm]
  congr! 4 <;> rfl

lemma w147207 :
    ∑ v, v990159 (w345438 st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [v990159, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_zero fun c _ => if_neg (by simp [w345438, v089970, w591572]), zero_add]
  congr! with i
  simp [w345438, v089970, w591572, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma w577799 {w435135 w253276 : Type} [Fintype w435135] {st : X → Λ → Option (Option (w435135 ⊕ w253276))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card w435135 + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine (card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_image_le (f := fun o => (h o).exists.choose)).trans_eq card_univ) _))
  obtain ⟨t | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, (h t).unique (h t).exists.choose_spec ht⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma w269669 {Z : ℕ} (hγ : 1 ≤ γ) (w512847 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + v990159 (w345438 st op v true)) + v990159 (w345438 st op v false)) ≤
      card X * (5 * Z * γ) := by
  refine (sum_le_card_nsmul _ _ (5 * Z * γ) fun v _ => ?_).trans (by simp)
  have c (b) : v990159 (w345438 st op v b) ≤ 2 * Z := (card_filter_le _ _).trans (card_univ.trans_le h)
  nlinarith [c true, c false]

end
end w357961.v810778.w733118
