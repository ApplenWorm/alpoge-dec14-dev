module

public import Mathlib

@[expose] public section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace w357961.w080701.w975521

variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {s : Finset σ}
  {P : Matrix σ σ R → Prop}

def w806907 (s : Finset σ) (l l' : σ) (c : R) : Prop := l ≠ l' ∧ (l ∈ s → l' ∉ s → ¬IsUnit c)

structure w492574 (s : Finset σ) (P : Matrix σ σ R → Prop) : Prop where
  scale : ∀ g (l : σ) (β : Rˣ), P g → P (g.updateRow l ((β : R) • g l))
  add : ∀ g (l l' : σ) (c : R), w806907 s l l' c → P g → P (g.updateRow l (g l + c • g l'))

theorem w806907.v480196 {l l' : σ} {c : R} (h : w806907 s l l' c) : w806907 s l l' (-c) :=
  ⟨h.1, fun hl hl' => by rw [IsUnit.neg_iff]; exact h.2 hl hl'⟩

theorem w221779 : w492574 s (IsUnit : Matrix σ σ R → Prop) := by
  refine ⟨fun g l β hg => ?_, fun g l l' c h hg => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det] at hg
    simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul] using β.isUnit.mul hg
  · simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self g h.1] using hg

theorem w492574.w335945 (hP : w492574 s P) (g : Matrix σ σ R) (l : σ) (β : Rˣ)
    (h : P (g.updateRow l ((β : R) • g l))) : P g := by
  convert hP.scale _ l β⁻¹ h using 1
  ext i k; by_cases hi : i = l <;> simp [hi, Matrix.updateRow_apply]

theorem w492574.v965296 (hP : w492574 s P) (g : Matrix σ σ R) {l l' : σ} {c : R}
    (hc : w806907 s l l' c) (h : P (g.updateRow l (g l + c • g l'))) : P g := by
  convert hP.add _ l l' (-c) hc.v480196 h using 1
  ext i k; by_cases hi : i = l <;> simp [hi, Matrix.updateRow_apply, hc.1.symm]

theorem w492574.w215565 (hP : w492574 s P) (g : Matrix σ σ R) (j : σ) (c : σ → R) (u : Finset σ)
    (hu : ∀ l ∈ u, w806907 s l j (c l)) (h : P g) :
    P (Matrix.of fun l => if l ∈ u then g l + c l • g j else g l) := by
  induction u using Finset.induction_on with
  | empty => exact h
  | insert a u ha ih =>
    have w844594 : j ∉ u := fun hj => (hu j (Finset.mem_insert_of_mem hj)).1 rfl
    convert hP.add _ a j (c a) (hu a (Finset.mem_insert_self a u))
      (ih fun l hl => hu l (Finset.mem_insert_of_mem hl)) using 1
    ext i k; by_cases hi : i = a <;> simp [hi, ha, w844594]

structure w456370 (s t : Finset σ) (g : Matrix σ σ R) : Prop where
  unit : IsUnit g
  block : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')
  done : ∀ j ∈ t, ∀ l, g l j = if l = j then 1 else 0

variable [IsLocalRing R] {t : Finset σ} {g : Matrix σ σ R}

theorem w308401 {a b : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b) : ¬IsUnit (a + b) :=
  IsLocalRing.nonunits_add ha hb

theorem w456370.w177701 (h : w456370 s t g) {j : σ} (hj : j ∉ t) : ∃ l ∉ t, IsUnit (g l j) := by
  by_contra! hno; obtain ⟨h', w922449⟩ := h.unit.exists_left_inv
  have w220495 : ∀ l, h' j l * g l j ∈ IsLocalRing.maximalIdeal R := fun l => by
    by_cases hl : l ∈ t
    · have e := congrFun (congrFun w922449 j) l
      simp [Matrix.mul_apply, h.done l hl, (ne_of_mem_of_not_mem hl hj).symm] at e; simp [e]
    · exact Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hno l hl))
  have hsum := Ideal.sum_mem (IsLocalRing.maximalIdeal R) (t := Finset.univ) fun l _ => w220495 l
  rw [← Matrix.mul_apply, w922449, Matrix.one_apply_eq] at hsum
  exact (IsLocalRing.mem_maximalIdeal _).1 hsum isUnit_one

omit [IsLocalRing R] in
theorem w456370.v563462 (h : w456370 s t g) {l : σ} (hl : l ∉ t) (β : Rˣ) :
    w456370 s t (g.updateRow l ((β : R) • g l)) := by
  refine ⟨?_, fun k hk k' hk' => ?_, fun j hj k => ?_⟩
  · exact (w221779 (s := s)).scale g l β h.unit
  all_goals rcases eq_or_ne k l with rfl | w794563 <;>
    simp [Matrix.updateRow_apply, h.block, h.done, *] <;> grind

theorem w456370.w798052 (h : w456370 s t g) {l l' : σ} {c : R} (hc : w806907 s l l' c) (hl : l ∈ s)
    {k : σ} (hk : k ∉ s) : ¬IsUnit (g l k + c * g l' k) := by
  refine IsLocalRing.nonunits_add (h.block l hl k hk) fun hu => ?_
  by_cases hl' : l' ∈ s
  · exact h.block l' hl' k hk (isUnit_of_mul_isUnit_right hu)
  · exact hc.2 hl hl' (isUnit_of_mul_isUnit_left hu)

theorem w456370.add (h : w456370 s t g) {l l' : σ} {c : R} (hc : w806907 s l l' c) (hl' : l' ∉ t) :
    w456370 s t (g.updateRow l (g l + c • g l')) := by
  refine ⟨?_, fun k hk k' hk' => ?_, fun j hj k => ?_⟩
  · exact w221779.add g l l' c hc h.unit
  all_goals rcases eq_or_ne k l with rfl | w794563
  · simpa using h.w798052 hc hk hk'
  all_goals simp [Matrix.updateRow_apply, h.block, h.done, *]
  rintro rfl; contradiction

theorem w456370.clear (hP : w492574 s P) (h : w456370 s t g) {j : σ} (hj : j ∉ t) (one : g j j = 1)
    (next : ∀ g', w456370 s (insert j t) g' → P g') : P g := by
  have w264725 : ∀ k ∈ Finset.univ.erase j, ∀ c : R, (¬IsUnit (g k j) → ¬IsUnit c) →
      w806907 s k j c :=
    fun k hk c hc => ⟨Finset.ne_of_mem_erase hk, fun w099518 hjs => hc (h.block k w099518 j hjs)⟩
  have hneg : ∀ k ∈ Finset.univ.erase j, w806907 s k j (-g k j) := fun k hk =>
    w264725 k hk _ fun hn hu => hn (by simpa using hu.neg)
  let g' : Matrix σ σ R :=
    Matrix.of fun k => if k ∈ Finset.univ.erase j then g k + (-g k j) • g j else g k
  refine (congrArg P ?_).mp (hP.w215565 g' j (fun k => g k j) _
    (fun k hk => w264725 k hk _ id) (next g' ⟨?_, fun k hk k' hk' => ?_, fun i hi k => ?_⟩))
  · ext k i; rcases eq_or_ne k j with rfl | hkj <;> simp [g', *]
  · exact w221779.w215565 g j _ _ hneg h.unit
  · rcases eq_or_ne k j with rfl | hkj
    · simpa [g'] using h.block k hk k' hk'
    · simpa [g', hkj] using h.w798052 (hneg k (by simp [hkj])) hk hk'
  · rcases Finset.mem_insert.mp hi with rfl | w571671
    · rcases eq_or_ne k i with rfl | hki <;> simp [g', *]
    · have hji : j ≠ i := fun e => hj (e ▸ w571671)
      rcases eq_or_ne k j with rfl | hkj <;> simp [g', h.done i w571671, *]

theorem w456370.v791119 (hP : w492574 s P) (h : w456370 s t g) {j : σ} (hj : j ∉ t)
    (first : j ∈ s → ∀ l ∉ t, l ∈ s) (next : ∀ g', w456370 s (insert j t) g' → P g') : P g := by
  have w817631 : ∀ {g : Matrix σ σ R}, w456370 s t g → IsUnit (g j j) → P g := by
    rintro g hg ⟨β, hβ⟩; refine hP.w335945 g j β⁻¹ ((hg.v563462 hj β⁻¹).clear hP hj ?_ next)
    simp [Matrix.updateRow_self, ← hβ]
  by_cases w610183 : IsUnit (g j j)
  · exact w817631 h w610183
  obtain ⟨l, hlt, hl⟩ := h.w177701 hj
  have hc : w806907 s j l (1 : R) :=
    ⟨by rintro rfl; exact w610183 hl, fun hj' hl' => (hl' (first hj' l hlt)).elim⟩
  refine hP.v965296 g hc (w817631 (h.add hc hlt) ?_)
  simpa [Matrix.updateRow_self, w610183] using
    IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := g j j + g l j) (b := -g j j)
      (by simpa using hl)

theorem w492574.induction (hP : w492574 s P) (h1 : P 1) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')) : P g := by
  suffices key : ∀ u : Finset σ, ∀ g : Matrix σ σ R, w456370 s uᶜ g → P g from
    key Finset.univ g ⟨hg, hs, fun j hj => by simp at hj⟩
  refine Finset.strongInduction (p := fun u => ∀ g, w456370 s uᶜ g → P g) fun u ih g hg => ?_
  rcases u.eq_empty_or_nonempty with rfl | ⟨j₀, w095346⟩
  · exact (Matrix.ext fun l j => by simpa [Matrix.one_apply] using hg.done j (by simp) l :
      g = 1) ▸ h1
  obtain ⟨j, w844594, hjs⟩ : ∃ j ∈ u, j ∈ s → ∀ l ∈ u, l ∈ s := by
    by_cases h : ∀ j ∈ u, j ∈ s
    exacts [⟨j₀, w095346, fun _ => h⟩, let ⟨j, hj, hjs⟩ := not_forall₂.mp h; ⟨j, hj, (absurd · hjs)⟩]
  exact hg.v791119 hP (by simpa using w844594) (fun h l hl => hjs h l (by simpa using hl))
    fun g' hg' => ih _ (Finset.erase_ssubset w844594) g' (by rwa [Finset.compl_erase])

end w357961.w080701.w975521
