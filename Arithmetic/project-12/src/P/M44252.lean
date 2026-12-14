module

public import P.M54149

@[expose] public section

namespace w357961.v810778.v518328
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma w220866 {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, w153461 A (φ k)) :
    w153461 (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def v099498 : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => v099498 r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ v099498 r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ v099498 r ((g r)⁻¹ j))
lemma w753431 {r r' j} (h : r ≤ r') : v099498 g ty r' j → v099498 g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma w472884 {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, w153461 2 (ty · j)) (r j) :
    w153461 (2 * 6 ^ r) fun x => (ty x j, v099498 g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).v224196 (w153461.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).v224196 ((i (g r j)).v224196 (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def v481252 (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def v650697 (y : J) (r : Fin (D + 1)) : Prop := ty ((v481252 g D r)⁻¹ y) false ∧ v099498 g ty r ((v481252 g D r)⁻¹ y) ∧ v099498 g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma w642986 {y r r'} (h : v650697 g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ v099498 g ty r' y ∧ ¬ v099498 g ty r' ((v481252 g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [v650697, v481252, n, ite_false] at h ⊢
  exact ⟨fun f => (w753431 _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (w753431 _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma w090304 {y y' r r'} (h : v650697 g ty D y r) (h' : v650697 g ty D y' r')
    (e : y = y' ∨ (v481252 g D r)⁻¹ y = (v481252 g D r')⁻¹ y') : r = r' := by
  have := w642986 h (r' := r') (l' := r'.is_le); have := w642986 h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma w194423 {j r} (l : r ≤ D) (h : ¬ v099498 g ty r j) :
    ∃ s, ty j false ∧ v650697 g ty D (v481252 g D s j) s ∨ ty j true ∧ v650697 g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : v099498 g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [v650697, v481252, (Nat.lt_of_succ_le l).ne, q, v099498] at h ⊢; grind⟩
    · exact i (by omega) q
end
def w996693 {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {w613442 : Type} [Fintype w613442] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : w613442 ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ w613442) → F)

def v685860 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def v840495 (y : J) : Prop := ∃ s, v650697 g (v685860 c) D y s
def w332229 (y : J) : J := if h : v840495 g D c y then (v481252 g D h.choose)⁻¹ y else y
def v208596 (b : Bool) (y : J) : Prop := cond b (v650697 g (v685860 c) D y (.last D)) (v685860 c y true ∧ ¬ ∃ s, v650697 g (v685860 c) D y s)
def v075571 (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def v341924 (v : J → F) (b : Bool) (y : J) : F :=
  cond b (v777704 (v685860 c y true) * v y) (w996693 (v650697 g (v685860 c) D y) fun s => v ((v481252 g D s)⁻¹ y))
def v337716 (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (v777704 (v685860 c y true ∨ v208596 g D c true y)) fun i => Fin.cases (motive := fun _ => F) (v777704 (v208596 g D c i.1 y))
    (fun j => if v208596 g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else v341924 g D c (v075571 e₄ c · j) i.1 y) i.2
def w057762 (n : ℕ) (b : Bool) (y : J) : Fin n → F := w687516 n (v857391 (v208596 g D c b) y)

variable {g D c}
lemma w866038 {y} (a : v685860 c y false) : ¬ v685860 c y true := fun b => by simpa using a.2.symm.trans b.2
lemma w936679 {y} (h : v840495 g D c y) : v685860 c (w332229 g D c y) false := by
  simp only [w332229, dif_pos h]; exact h.choose_spec.1
lemma w543304 {y z} (h : v840495 g D c y) (h' : v840495 g D c z) (e : w332229 g D c y = w332229 g D c z) : y = z := by
  simp only [w332229, dif_pos h, dif_pos h'] at e
  rw [w090304 h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma w136309 {x} (h : v685860 c x false) : ∃ y, v840495 g D c y ∧ w332229 g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, v650697 g (v685860 c) D (v481252 g D s x) s := by
    by_cases f : v099498 g (v685860 c) D x
    · exact ⟨.last D, by simp [v650697, v481252, h, f]⟩
    · exact (w194423 le_rfl f).imp fun s k => (k.resolve_right fun k => w866038 h k.1).2
  have k' : v840495 g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [w332229, dif_pos k', w090304 k'.choose_spec k (.inl rfl)]; simp⟩
lemma w276627 (v : J → F) (y) : v341924 g D c v false y = if v840495 g D c y then v (w332229 g D c y) else 0 := by
  by_cases h : v840495 g D c y
  · rw [if_pos h, w332229, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma w981312 (v : J → F) (y) : v341924 g D c v true y = if v685860 c y true then v y else 0 := by
  by_cases t : v685860 c y true <;> simp [v341924, t]
lemma w802190 (y) : v208596 g D c true y ↔ v840495 g D c y ∧ ¬ v685860 c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, w866038 (by simpa [v481252] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma w488094 (y) : v208596 g D c false y ↔ v685860 c y true ∧ ¬ v840495 g D c y := .rfl
lemma w701909 (ν : Bool → J → Fin n → F) (y) : v337716 g D e₄ e₅ c ν y none = 1 ↔ v685860 c y true ∨ v840495 g D c y :=
  w831236.trans (by rw [w802190]; tauto)

structure w544864 (c : J × (Bool ⊕ w613442) → F) (μ : J → J) : Prop where
  w762674 : ∀ y, c (y, .inl true) = 1 → v244647 (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, v244647 (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma w552820 (h : w071100 fun j k => c (j, k)) : ∃ μ, w544864 c μ := by
  choose! μ m1 w066881 w894543 using h
  exact ⟨μ, m1, w066881, w894543⟩

namespace w544864
variable {μ : J → J} (h : w544864 c μ)
include h
lemma w249392 {y b} (a : v685860 c y b) : v685860 c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.w762674 y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma w446122 {y b} (z) (a : v685860 c y b) (a' : v685860 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.w762674 y a.1).2.2⟩
lemma v308409 {y b} (a : v685860 c y b) : μ (μ y) = y :=
  ((h.w446122 _ (h.w249392 a) (by simpa)).1 fun j => ((h.w446122 _ a (h.w249392 a)).2 rfl j).symm).symm
lemma v728609 (b) : #{y | v685860 c y b} ≤ #{y | v685860 c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.w249392 (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.v308409 (y := y) (b := b) (by simpa using a), e, h.v308409 (b := b) (by simpa using a')]
lemma w290161 : #{y | v208596 g D c true y} = #{y | v208596 g D c false y} := by
  have a : #{y | v840495 g D c y} = #{y | v685860 c y false} := card_bij (fun y _ => w332229 g D c y)
    (by simpa using fun y => w936679) (by simpa using fun y h z => w543304 h) (by simpa using fun y => w136309)
  have b := card_filter_add_card_filter_not (s := {y | v840495 g D c y}) (v685860 c · true)
  have b' := card_filter_add_card_filter_not (s := {y | v685860 c y true}) (v840495 g D c)
  have := h.v728609 true; have := h.v728609 false
  simp only [filter_filter, w802190, w488094, and_comm (a := v840495 g D c _) (b := v685860 c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma w312980 {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | v208596 g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.w290161 ▸ H)
  have a : v650697 .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [v650697, v481252, Fin.val_last, ite_true] at a
  refine (w753431 _ _ hi a.2.1).2.1 ⟨a.1, b.1, w753431 _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := w194423 le_rfl f
  exact f.elim (fun f => w866038 f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma w257116 (ν : Bool → J → Fin n → F) :
    2 * wt (v337716 g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | v208596 g D c true y} := by
  have a : wt (v337716 g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((w831236.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | v685860 c y true} {y | v208596 g D c true y})
  have b : #{y | v685860 c y true} + #{y | v685860 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => w866038 b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.v728609 true
  simp only [Bool.not_true] at this
  omega

def w092604 (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ w613442) → F) (μ : J → J) (y z : J) : Prop :=
  v840495 g D c y ∧ z = μ (w332229 g D c y) ∨ ¬ v840495 g D c y ∧ ¬ v685860 c z true ∧ v857391 (v208596 g D c false) y = v857391 (v208596 g D c true) z
lemma w982314 (hk : card J < 2 ^ n) {y z} (a : v685860 c y true ∨ v840495 g D c y) (b : v685860 c z true ∨ v840495 g D c z) :
    (∀ i, v337716 g D e₄ e₅ c (w057762 g D c n) y (some (false, i)) = v337716 g D e₄ e₅ c (w057762 g D c n) z (some (true, i))) ↔
      w092604 g D c μ y z := by
  have v : ∀ S j, w733006 (w687516 n (v857391 S j)) = v857391 (J := J) S j := fun S j => w042790 ((card_le_univ _).trans_lt hk)
  simp only [w092604, v337716, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, w276627, w981312,
    w802190, w488094]
  have := fun k : v840495 g D c y => h.w249392 (w936679 k)
  have := fun k : v840495 g D c y => h.w446122 z (w936679 k)
  by_cases p : v840495 g D c y <;> by_cases p' : v685860 c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, v075571, w286000, w057762, ← funext_iff (β := fun _ : Fin n => F), ← w323031.eq_iff, v] <;> grind

theorem v639631 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, w851305 (v337716 g D e₄ e₅ c (w057762 g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, v244647 (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, v341924 g D c v false y = v341924 g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : v685860 c y true ∨ v840495 g D c y) =>
    show ∃ z, (v685860 c z true ∨ v840495 g D c z) ∧ w092604 g D c μ y z from by
      by_cases p : v840495 g D c y
      · exact ⟨_, .inl (h.w249392 (w936679 p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := w557839 (S := v208596 g D c true)
          ((w860225 ((w488094 y).2 ⟨by tauto, p⟩)).trans_eq h.w290161.symm)
        exact ⟨z, .inr ((w802190 z).1 b).1, .inr ⟨p, ((w802190 z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : v840495 g D c y) => h.w249392 (w936679 k)
  have w823203 := fun y (k : v840495 g D c y) => h.v308409 (w936679 k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if v685860 c y true ∨ v840495 g D c y then π y else y :=
    ⟨.ofBijective (fun y => if v685860 c y true ∨ v840495 g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := w543304 (g := g) (D := D) (c := c) (y := y) (z := z)
        have := w488094 (g := g) (D := D) (c := c) y; have := w488094 (g := g) (D := D) (c := c) z
        have := w823203 y; have := w823203 z; have := w165958 (S := v208596 g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold w092604 at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (w701909 e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [w701909] at a b
    have := p1 y a; have := p2 y a; have := w165958 (S := v208596 g D c true) (i := z) (j := π y)
    have := w802190 (g := g) (D := D) (c := c) z; have := w802190 (g := g) (D := D) (c := c) (π y)
    rw [h.w982314 e₄ e₅ hk a b, hπ, if_pos a]; unfold w092604 at *; grind
  simp only [w276627, w981312, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : v840495 g D c y => H _ _ (h.w762674 _ (w936679 k).1)
    unfold w092604 at *; grind
  have k : ∀ y, v685860 c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := w136309 (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold w092604 at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.w249392 (b := true) ⟨t.1, by simp [b]⟩), h.v308409 (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end w544864

end
end w357961.v810778.v518328
