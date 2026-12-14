import P.M96391
import P.M59725
import P.M04669
import P.M44677

noncomputable section

namespace w439130.w034418.w733592

open w902588 v581810
open scoped Classical NNReal

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

theorem w638821 (T : Finset (w877358 k F)) (y : w877358 k F) : w715738 T y = if y ∈ T then 1 else 0 :=
  w002687 T 1 y

theorem w221478 (y : w877358 k F) (n : ℤ) : v211053.v957260 (Finsupp.single y n) = n := Finsupp.sum_single_index rfl

theorem w204040 {T : Finset (w877358 k F)} {y : w877358 k F} (h : y ∉ T) :
    w715738 (insert y T) = Finsupp.single y 1 + w715738 T := Finset.sum_insert h

variable [w030724 k F]

theorem w618409 (T : Finset (w877358 k F)) : (w715738 T).v957260 = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [w715738, v211053.v957260]
  | insert y T h ih =>
    rw [w204040 h, v211053.w763942, ih, w221478, Finset.card_insert_of_notMem h]; push_cast; ring

theorem w946431 {E E' : v211053 k F} (h : E ≤ E') : E.v957260 ≤ E'.v957260 := by
  have : 0 ≤ (E' - E).v957260 := Finset.sum_nonneg fun y _ => by simpa using h y
  rw [v211053.w670036] at this
  omega

theorem w653018 (cl : w325526) {n : ℤ} {q : F} : q ∈ X.R n 0 ↔ ∀ y : w877358 k F, y.v494659 (-(n * X.K y)) q := by
  simp [w183966 cl]

theorem w241452 (cl : w325526) {n : ℤ} {q : F} {T : Finset (w877358 k F)} :
    q ∈ X.R n (-w715738 T) ↔ q ∈ X.R n 0 ∧ ∀ y ∈ T, w929671 X n y q := by
  rw [w183966 cl, w653018 cl]
  simp only [Finsupp.neg_apply, neg_neg, w638821]
  refine ⟨fun h => ⟨fun y => y.w826404 ?_ (h y), fun y hy => by simpa [hy, w929671] using h y⟩, fun h y => ?_⟩
  · split_ifs <;> omega
  · split_ifs with hy
    · exact h.2 y hy
    · simpa using h.1 y

theorem w020784 (cl : w325526) {S : Set (w877358 k F)} {q : F} (h : q ∈ w199536 X S) : q ∈ X.R 3 0 := by
  obtain ⟨-, T, -, hT⟩ := h
  exact ((w241452 cl).1 (hT ▸ Submodule.mem_span_singleton_self q)).1

theorem w677891 (cl : w325526) {n : ℤ} {q : F} {y : w877358 k F} (hq : q ∈ X.R n 0) (h : ¬w929671 X n y q) :
    q ≠ 0 ∧ y.v121985 q = -(n * X.K y) := by
  have h0 : q ≠ 0 := fun e => h (Or.inl e)
  have h1 := (y.w428718 h0).1 ((w653018 cl).1 hq y)
  rw [w929671, y.w428718 h0] at h
  exact ⟨h0, by omega⟩

theorem w536317 (cl : w325526) {n : ℤ} {q q' : F} {y : w877358 k F} (hq : q ∈ X.R n 0) (hq' : q' ∈ X.R n 0)
    (h : ¬w929671 X n y q') : y.v494659 0 (q / q') := by
  obtain ⟨h0, h1⟩ := w677891 cl hq' h
  rcases (w653018 cl).1 hq y with rfl | h2
  · exact Or.inl (zero_div _)
  by_cases h3 : q = 0
  · exact Or.inl (by rw [h3, zero_div])
  · exact Or.inr (by rw [y.w620740 cl.w633397 h3 h0]; omega)

theorem w924459 (cl : w325526) {n : ℤ} {q : F} {y : w877358 k F} {c : k} (hc : c ≠ 0) :
    w929671 X n y (c • q) ↔ w929671 X n y q :=
  ⟨fun h => by simpa [hc, w929671] using w600473 cl c⁻¹ h, w600473 cl c⟩

theorem v210575 (cl : w325526) {y : w877358 k F} (c : k) {f : F} (hf : y.v494659 0 f) : y.val (c • f) = c * y.val f := by
  rw [Algebra.smul_def, y.v939105 cl.w633397 cl.w252861 cl.w041664 cl.w701526 (y.w133803 cl.w041664 c) hf,
    y.w154774 cl.w633397 cl.w252861 cl.w041664 cl.w701526]

theorem v935271 (cl : w325526) {y : w877358 k F} {f : F} (hf : y.v494659 0 f) : y.val f = 0 ↔ y.v494659 1 f :=
  ⟨fun h => by simpa [h] using y.w086193 cl.w701526 hf,
    fun h => y.v994837 cl.w633397 cl.w252861 cl.w041664 cl.w701526 (by simpa using h)⟩

theorem w454966 (H : w834556) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (y : w877358 k F) :
    w929671 X n y q ↔ v325187 X n y.v901826 y 0 q = 0 := by
  have hz := y.w768506 H.w482450.w477299
  have h0 := (w572447 X H.trace.w633478 hz n 0 q).1 (by simpa using (w653018 H.w482450).1 hq y)
  rw [w929671, w572447 X H.trace.w633478 hz]
  refine ⟨fun h => h 0 one_pos, fun h l hl => ?_⟩
  rcases (Int.lt_add_one_iff.1 (by simpa using hl) : l ≤ 0).lt_or_eq with h1 | rfl
  exacts [h0 l h1, h]

theorem v248950 (cl : w325526) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (h0 : q ≠ 0) : ∃ E : v211053 k F,
    E = v964276 k q + n • X.K ∧ 0 ≤ E ∧ E.v957260 = n * (2 * w236986 k F - 2) ∧ (∀ y, E y = y.v121985 q + n * X.K y) ∧
      ∀ y, y ∈ E.support ↔ w929671 X n y q := by
  have h1 : ∀ y, (v964276 k q + n • X.K) y = y.v121985 q + n * X.K y := fun y => by simp [v432712 cl.w907986 h0]
  have h2 := fun y : w877358 k F => (y.w428718 h0).1 ((w653018 cl).1 hq y)
  refine ⟨_, rfl, fun y => ?_, ?_, h1, fun y => ?_⟩
  · have := h2 y
    rw [h1, Finsupp.zero_apply]; omega
  · rw [v211053.w763942, v211053.w276862, cl.w962636 k F q h0, cl.w350606 k F X, zero_add]
  · have := h2 y
    rw [Finsupp.mem_support_iff, h1, w929671, y.w428718 h0]; omega

theorem w797177 {E : v211053 k F} (h : 0 ≤ E) : (E.support.card : ℤ) ≤ E.v957260 := by
  rw [← w618409]
  refine w946431 fun y => ?_
  have := h y
  rw [w638821]
  split_ifs with hy
  · have := Finsupp.mem_support_iff.1 hy
    simp only [Finsupp.zero_apply] at *; omega
  · exact this

theorem w322585 (cl : w325526) (n : ℤ) (E : v211053 k F) : ∃ (r : ℕ) (e : Fin r → F), w041631 k e (X.R n E) :=
  haveI : FiniteDimensional k (X.R n E) := cl.w581873 k F _
  ⟨_, _, w621096 _⟩

end

theorem v885827.v915263 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : v885827 b ν W) {v : V} (w573381 : v ∈ W) (h0 : v ≠ 0) : ν v ≠ 0 := by
  obtain ⟨r, e, rfl, w041700⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 w573381
  rw [w041700 a]
  intro h
  refine h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := h ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(map_eq_zero b).1 (nonpos_iff_eq_zero.1 this), zero_smul]

theorem w783661 (H : w834556) {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
    {t : Ω} (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F) (C : v861911 L F t) {n : ℤ} (hn : 2 ≤ n) :
    0 ≤ w180682 (C.ν n) (C.X.R n 0) := by
  obtain ⟨h1, h2, -⟩ := H.positivity L Ω F t ht hg C
  rw [(H.w439052 L Ω F t ht hg C).2.2 n hn]
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ C.la := by unfold v861911.w488808 at h1; linarith
  have h5 : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
  positivity

end w439130.w034418.w733592
