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
  unfold w153461 at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ => hs k).trans (by simp)),
    fun x y e => funext fun k => h k x y fun i hi => e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def v099498 : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => v099498 r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ v099498 r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ v099498 r ((g r)⁻¹ j))
lemma w753431 {r r' j} (h : r ≤ r') : v099498 g ty r' j → v099498 g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma w472884 {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, w153461 2 (ty · j)) (r j) :
    w153461 (2 * 6 ^ r) fun x => (ty x j, v099498 g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).v224196 (w153461.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).v224196 ((ih (g r j)).v224196 (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def v481252 (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def v650697 (y : J) (r : Fin (D + 1)) : Prop := ty ((v481252 g D r)⁻¹ y) false ∧ v099498 g ty r ((v481252 g D r)⁻¹ y) ∧
    v099498 g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma w642986 {y r r'} (h : v650697 g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ v099498 g ty r' y ∧ ¬ v099498 g ty r' ((v481252 g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : v481252 g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (w753431 g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (w753431 g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma w090304 {y y' r r'} (h : v650697 g ty D y r) (h' : v650697 g ty D y' r')
    (e : y = y' ∨ (v481252 g D r)⁻¹ y = (v481252 g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := w642986 h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := w642986 h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma w194423 {j r} (l : r ≤ D) (h : ¬ v099498 g ty r j) :
    ∃ s, ty j false ∧ v650697 g ty D (v481252 g D s j) s ∨ ty j true ∧ v650697 g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : v099498 g ty r j
    · have hs : r < D + 1 := by omega
      have e : v481252 g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold v650697; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold v650697; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def w996693 {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {w613442 : Type} [Fintype w613442] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : w613442 ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ w613442) → F)

def v685860 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def v840495 (y : J) : Prop := ∃ s, v650697 g (v685860 c) D y s
def w332229 (y : J) : J := if h : v840495 g D c y then (v481252 g D h.choose)⁻¹ y else y
def v208596 (b : Bool) (y : J) : Prop := cond b (v650697 g (v685860 c) D y (.last D)) (v685860 c y true ∧ ¬ ∃ s, v650697 g
    (v685860 c) D y s)
def v075571 (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def v341924 (v : J → F) (b : Bool) (y : J) : F :=
  cond b (v777704 (v685860 c y true) * v y) (w996693 (v650697 g (v685860 c) D y) fun s => v ((v481252 g D s)⁻¹ y))
def v337716 (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (v777704 (v685860 c y true ∨ v208596 g D c true y)) fun i => Fin.cases (motive := fun _ => F) (v777704 (v208596 g
      D c i.1 y))
    (fun j => if v208596 g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else v341924 g D c (v075571 e₄ c · j)
        i.1 y) i.2
def w057762 (n : ℕ) (b : Bool) (y : J) : Fin n → F := w687516 n (v857391 (v208596 g D c b) y)

variable {g D c}
lemma w866038 {y} (a : v685860 c y false) : ¬ v685860 c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma w936679 {y} (h : v840495 g D c y) : v685860 c (w332229 g D c y) false := by
  unfold w332229; rw [dif_pos h]; exact h.choose_spec.1
private lemma w053827 {y s} (k : v650697 g (v685860 c) D y s) : v840495 g D c y ∧ w332229 g D c y = (v481252 g D s)⁻¹ y := by
  have a : v840495 g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold w332229; rw [dif_pos a, w090304 a.choose_spec k (.inl rfl)]
lemma w543304 {y z} (h : v840495 g D c y) (h' : v840495 g D c z) (e : w332229 g D c y = w332229 g D c z) : y = z := by
  rw [(w053827 h.choose_spec).2, (w053827 h'.choose_spec).2] at e
  have s := w090304 h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma w136309 {x} (h : v685860 c x false) : ∃ y, v840495 g D c y ∧ w332229 g D c y = x := by
  by_cases k : v099498 g (v685860 c) D x
  · have hx : v650697 g (v685860 c) D x (.last D) :=
      ⟨by simpa [v481252] using h, by simpa [v481252] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (w053827 hx).1, (w053827 hx).2.trans (by simp [v481252])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := w194423 le_rfl k
    · exact ⟨_, (w053827 t).1, (w053827 t).2.trans (by simp)⟩
    · exact (w866038 h t).elim
lemma w276627 (v : J → F) (y) : v341924 g D c v false y = if v840495 g D c y then v (w332229 g D c y) else 0 :=
    by
  by_cases k : ∃ s, v650697 g (v685860 c) D y s <;> simp [v341924, w996693, w332229, v840495, k]
lemma w981312 (v : J → F) (y) : v341924 g D c v true y = if v685860 c y true then v y else 0 := by
  by_cases k : v685860 c y true <;> simp [v341924, v777704, k]
lemma w802190 (y) : v208596 g D c true y ↔ v840495 g D c y ∧ ¬ v685860 c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, w866038 (by simpa [v481252] using (k : v650697 g (v685860 c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma w488094 (y) : v208596 g D c false y ↔ v685860 c y true ∧ ¬ v840495 g D c y := Iff.rfl
lemma w701909 (ν : Bool → J → Fin n → F) (y) : v337716 g D e₄ e₅ c ν y none = 1 ↔ v685860 c y true ∨ v840495 g D c
    y := by
  rw [show v337716 g D e₄ e₅ c ν y none = v777704 (v685860 c y true ∨ v208596 g D c true y) from rfl, w831236,
    w802190]
  tauto

structure w544864 (c : J × (Bool ⊕ w613442) → F) (μ : J → J) : Prop where
  w762674 : ∀ y, c (y, .inl true) = 1 → v244647 (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, v244647 (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma w552820 (h : w071100 fun j k => c (j, k)) : ∃ μ, w544864 c μ := by
  unfold w071100 at h
  choose! μ h using h
  exact ⟨μ, fun y k => (h y k).1, fun y k => (h y k).2.1, fun y k => (h y k).2.2⟩

namespace w544864
variable {μ : J → J} (h : w544864 c μ)
include h
lemma w249392 {y b} (a : v685860 c y b) : v685860 c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.w762674 y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma w446122 {y b} (z) (a : v685860 c y b) (a' : v685860 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.w762674 y a.1).2.2⟩
lemma v308409 {y b} (a : v685860 c y b) : μ (μ y) = y :=
    ((h.w446122 y (h.w249392 a) (by simpa using a)).1 fun i => ((h.w762674 y a.1).2.2 i).symm).symm
lemma v728609 (b) : #{y | v685860 c y b} ≤ #{y | v685860 c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.w249392 k)
  fun y k z k' e => by simp at k k'; rw [← h.v308409 k, e, h.v308409 k']
lemma w290161 : #{y | v208596 g D c true y} = #{y | v208596 g D c false y} := by
  have e1 : #{y | v840495 g D c y} = #{y | v685860 c y false} :=
    card_bij (fun y _ => w332229 g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact w936679 k)
      (fun y k z k' e => w543304 (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := w136309 (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.v728609 false
  have w694113 := h.v728609 true
  have a1 := card_filter_add_card_filter_not (s := ({y | v840495 g D c y} : Finset J)) (v685860 c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | v685860 c y true} : Finset J)) (v840495 g D c)
  have a3 : #{y | v685860 c y true ∧ v840495 g D c y} = #{y | v840495 g D c y ∧ v685860 c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 w694113
  simp only [w802190, w488094]
  omega
lemma w312980 {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | v208596 g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | v208596 g D c false y} := by rwa [← h.w290161]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : v650697 g (v685860 c) D a (.last D) := ha
  have fa : v099498 g (v685860 c) D a := ha'.2.2.1
  have ta : v685860 c a false := by simpa [v481252] using ha'.1
  have fb : v099498 g (v685860 c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := w194423 hr.le n
    · exact w866038 t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (w753431 g (v685860 c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma w257116 (ν : Bool → J → Fin n → F) :
    2 * wt (v337716 g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | v208596 g D c true y}
        := by
  have u : wt (v337716 g D e₄ e₅ c ν · none) ≤ #{y | v685860 c y true} + #{y | v208596 g D c true y} := by
    unfold wt; simp only [w701909]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, w802190] at k ⊢; tauto
  have d : #{y | v685860 c y true} + #{y | v685860 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => w866038 b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.v728609 true
  simp only [Bool.not_true] at this
  omega

def w092604 (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ w613442) → F) (μ : J → J) (y z : J) : Prop :=
  v840495 g D c y ∧ z = μ (w332229 g D c y) ∨ ¬ v840495 g D c y ∧ ¬ v685860 c z true ∧ v857391 (v208596 g D c false) y = v857391 (v208596
      g D c true) z
lemma w982314 (hk : card J < 2 ^ n) {y z} (a : v685860 c y true ∨ v840495 g D c y) (b : v685860 c z true ∨ v840495 g D c
    z) :
    (∀ i, v337716 g D e₄ e₅ c (w057762 g D c n) y (some (false, i)) = v337716 g D e₄ e₅ c (w057762 g D c n) z (some
        (true, i))) ↔
      w092604 g D c μ y z := by
  have r2 : ∀ b' x, v208596 g D c b' x → v857391 (v208596 g D c b') x < 2 ^ n := fun b' x k =>
    (w860225 k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [v337716, Option.elim, Fin.cases_zero, Fin.cases_succ, w381184, w831236, w276627,
      w981312, v075571]
  by_cases hy : v840495 g D c y <;> by_cases hz : v685860 c z true
  · have n1 : ¬ v208596 g D c false y := fun k => k.2 hy
    have w570428 : ¬ v208596 g D c true z := fun k => ((w802190 z).1 k).2 hz
    simpa [n1, w570428, hy, hz, w286000, w092604] using h.w446122 z (w936679 hy) hz
  · have n1 : ¬ v208596 g D c false y := fun k => k.2 hy
    have hz' : v208596 g D c true z := (w802190 z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.w249392 (w936679 hy)), k hy]
  · have hy1 : v208596 g D c false y := ⟨a.resolve_right hy, hy⟩
    have w570428 : ¬ v208596 g D c true z := fun k => ((w802190 z).1 k).2 hz
    refine iff_of_false (fun k => w570428 (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : v208596 g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : v208596 g D c true z := (w802190 z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, w286000, w092604, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg w733006 (funext e : w057762 g D c n false y = w057762 g D c n true z)
      simpa only [w057762, w042790 (r2 _ _ hy1), w042790 (r2 _ _ hz')] using e'
    · intro e i; simp only [w057762, e]

theorem v639631 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, w851305 (v337716 g D e₄ e₅ c (w057762 g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, v244647 (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, v341924 g D c v false y = v341924 g D c v true
        (π y) := by
  have tm : ∀ {x}, v685860 c x false → v685860 c (μ x) true := fun k => h.w249392 k
  have ex : ∀ y, ∃ z, ((v685860 c y true ∨ v840495 g D c y) →
      w092604 g D c μ y z ∧ (v685860 c z true ∨ v840495 g D c z)) ∧ (¬(v685860 c y true ∨ v840495 g D c y) → z = y) := by
    intro y
    by_cases a : v685860 c y true ∨ v840495 g D c y
    · by_cases hy : v840495 g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (w936679 hy))⟩, fun k => (k a).elim⟩
      have k : v208596 g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := w557839 ((w860225 k).trans_eq h.w290161.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((w802190 z).1 hz).2, e.symm⟩, .inr ((w802190 z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa w590779 using ex
  have w941228 : ∀ {y}, v840495 g D c y → f y = μ (w332229 g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (v685860 c z true ∨ v840495 g D c z) → (v685860 c z' true ∨ v840495 g D c z') →
      w092604 g D c μ y z → w092604 g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, w165958 ((w802190 z).2 ⟨b.resolve_left hz, hz⟩)
      ((w802190 z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have w379032 : Function.Injective f := by
    intro y y' e
    by_cases a : v685860 c y true ∨ v840495 g D c y <;> by_cases a' : v685860 c y' true ∨ v840495 g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨w570428, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases w570428 with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply w543304 hy hy'
        rw [← h.v308409 (w936679 hy), ← e1, e2, h.v308409 (w936679 hy')]
      · exact (hz' (e1 ▸ tm (w936679 hy))).elim
      · exact (hz (e2 ▸ tm (w936679 hy'))).elim
      · exact w165958 (⟨a.resolve_right hy, hy⟩ : v208596 g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : v208596 g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (w590779 y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (w590779 y a) ▸ (fa y' a').2)).elim
    · exact (w590779 y a).symm.trans (e.trans (w590779 y' a'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 w379032),
    ⟨fun y k => w590779 y (mt (w701909 e₄ e₅ _ y).2 k), fun y z a b => ?_⟩, fun v => ?_⟩
  · have a' := (w701909 e₄ e₅ _ y).1 a
    have b' := (w701909 e₄ e₅ _ z).1 b
    rw [h.w982314 e₄ e₅ hk a' b']
    exact ⟨fun k => nu y z (f y) b' (fa y a').2 k (fa y a').1, fun e => by rw [e]; exact (fa y
        a').1⟩
  simp only [w276627, w981312, Equiv.ofBijective_apply]
  constructor
  · intro w573381 y
    by_cases hy : v840495 g D c y
    · rw [if_pos hy, w941228 hy, if_pos (tm (w936679 hy))]; exact w573381 _ _ (h.w762674 _ (w936679 hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : v685860 c y true ∨ v840495 g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [w590779 y a]; exact fun k => a (.inl k)
  · intro w573381
    have key : ∀ x, v685860 c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := w136309 (g := g) (D := D) k
      have := w573381 y
      rwa [if_pos hy, w941228 hy, if_pos (tm (w936679 hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : v685860 c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.w249392 t), h.v308409 t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end w544864

end
end w357961.v810778.v518328
