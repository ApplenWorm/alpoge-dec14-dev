import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ}

private lemma w262849 (i j : Fin g) : ∃ p : w612121 g, ∀ y : w541248 g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def w646502 (y : w541248 g) : Matrix (w768082 g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def w345110 (y : w541248 g) : Matrix (w768082 g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma w351773 (p : w612121 g) (v u : w541248 g) :
    fderiv ℝ (fun y : w541248 g => (y p).re) v u = (u p).re := by
  have h : (fun y : w541248 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma w737421 (p : w612121 g) (v u : w541248 g) :
    fderiv ℝ (fun y : w541248 g => (y p).im) v u = (u p).im := by
  have h : (fun y : w541248 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma w267420 (p : w612121 g) (s : Set (w541248 g)) :
    AnalyticOnNhd ℝ (fun y : w541248 g => (y p).re) s := by
  have h : (fun y : w541248 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma w347196 (p : w612121 g) (s : Set (w541248 g)) :
    AnalyticOnNhd ℝ (fun y : w541248 g => (y p).im) s := by
  have h : (fun y : w541248 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma w679557 (s : Set (w541248 g)) : w906474 ℝ (w646502 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := w262849 i j
    simpa [w646502, hp] using w267420 p s
  · simpa [w646502] using analyticOnNhd_const

private lemma w694615 (s : Set (w541248 g)) : w906474 ℝ (w345110 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := w262849 i j
    simpa [w345110, hp] using w347196 p s
  · simpa [w345110] using analyticOnNhd_const

private lemma w286867 (v u : w541248 g) :
    w069117 ℝ w646502 v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := w262849 i j
    simp [w069117, w646502, hp, w351773]
  · simp [w069117, w646502]

private lemma w154564 (v u : w541248 g) :
    w069117 ℝ w345110 v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := w262849 i j
    simp [w069117, w345110, hp, w737421]
  · simp [w069117, w345110]

private lemma w741565 {m n : Type} {F G : w541248 g → Matrix m n ℝ} {v : w541248 g} (h : F =ᶠ[𝓝 v] G)
    (u : w541248 g) : w069117 ℝ F v u = w069117 ℝ G v u := by
  ext i j
  simp only [w069117, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma w066580 {m n : Type} (F : w541248 g → Matrix m n ℝ) (v u : w541248 g) :
    w069117 ℝ (fun y => -F y) v u = -w069117 ℝ F v u := by
  ext i j
  simp only [w069117, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma w710913 {m n : Type} (c : Matrix m n ℝ) (v u : w541248 g) :
    w069117 ℝ (fun _ : w541248 g => c) v u = 0 := by
  ext i j
  simp [w069117]

private lemma w162734 (y : w541248 g) : (fromRows (sym y) (1 : w300491 g)).map re = w646502 y := by
  ext i j
  rcases i with i | i <;> simp [w646502, one_apply, apply_ite]

private lemma w277754 (y : w541248 g) : (fromRows (sym y) (1 : w300491 g)).map im = w345110 y := by
  ext i j
  rcases i with i | i <;> simp [w345110, one_apply, apply_ite]

private lemma w632593 {m n : Type} [Fintype m] (J : Matrix (w768082 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma w148115 {m n : Type} [Fintype m] (J : Matrix (w768082 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma w164014 (y : w541248 g) (J : v460876 g ℝ) (h : w408147 (sym y) J) :
    J * w646502 y = -w345110 y ∧ J * w345110 y = w646502 y := by
  have w795422 := congrArg (fun M => M.map re) h
  have w588651 := congrArg (fun M => M.map im) h
  simp only [w632593, w148115, w162734, w277754] at w795422 w588651
  constructor
  · rw [w795422]; ext i j; simp [← w277754]
  · rw [w588651]; ext i j; simp [← w162734]

private lemma w523146 (w : w541248 g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := w262849 i j
    simp [hp]
  · simp

private lemma w815656 (w : w541248 g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := w262849 i j
    simp [hp]
  · simp

theorem w361698 : w134850 := by
  intro w721042 hJ1 w846345 g v w573381 w
  obtain ⟨hopen, w047618, -⟩ := w846345 g
  have hnhds : w624951 g ∈ 𝓝 v := hopen.mem_nhds w573381
  have w728137 := (w721042 ℝ (w541248 g) (w624951 g)).1
  have w530702 : ∀ u, w069117 ℝ (fun y => w990159 y * w646502 y) v u =
      w069117 ℝ w990159 v u * w646502 v + w990159 v * w069117 ℝ w646502 v u := fun u =>
    (w728137 (w768082 g) (w768082 g) (Fin g) w990159 w646502 w047618 (w679557 _)).2 v w573381 u
  have w371448 : ∀ u, w069117 ℝ (fun y => w990159 y * w345110 y) v u =
      w069117 ℝ w990159 v u * w345110 v + w990159 v * w069117 ℝ w345110 v u := fun u =>
    (w728137 (w768082 g) (w768082 g) (Fin g) w990159 w345110 w047618 (w694615 _)).2 v w573381 u
  have w036316 : w069117 ℝ (fun y => w990159 y * w990159 y) v w = w069117 ℝ w990159 v w * w990159 v + w990159 v * w069117 ℝ w990159 v w :=
    (w728137 (w768082 g) (w768082 g) (w768082 g) w990159 w990159 w047618 w047618).2 v w573381 w
  have w655024 : (fun y => w990159 y * w646502 y) =ᶠ[𝓝 v] fun y => -w345110 y :=
    Filter.mem_of_superset hnhds fun y hy => (w164014 y (w990159 y) (hJ1 g (sym y) hy).1).1
  have w866029 : (fun y => w990159 y * w345110 y) =ᶠ[𝓝 v] w646502 :=
    Filter.mem_of_superset hnhds fun y hy => (w164014 y (w990159 y) (hJ1 g (sym y) hy).1).2
  have w171471 : (fun y => w990159 y * w990159 y) =ᶠ[𝓝 v] fun _ => (-1 : v460876 g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have w390118 : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = w069117 ℝ w990159 v u * w646502 v +
      w990159 v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := w530702 u
    rw [w741565 w655024, w066580, w154564, w286867] at h
    exact h
  have w348303 : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = w069117 ℝ w990159 v u * w345110 v +
      w990159 v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := w371448 u
    rw [w741565 w866029, w154564, w286867] at h
    exact h
  have w303204 : w990159 v * w990159 v = -1 := (hJ1 g (sym v) w573381).2.1.1
  have h1 := w390118 w
  have h2 := w348303 w
  have h3 := w390118 (I • w)
  have h4 := w348303 (I • w)
  rw [w523146, w815656] at h3 h4
  set J := w990159 v
  set D := w069117 ℝ w990159 v w
  set E := w069117 ℝ w990159 v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * w646502 v = 0 := by
    calc (E + J * D) * w646502 v = E * w646502 v + J * (D * w646502 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, w303204]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * w345110 v = 0 := by
    calc (E + J * D) * w345110 v = E * w345110 v + J * (D * w345110 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, w303204]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : w300491 g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (w632593 (E + J * D) (fromRows (sym v) (1 : w300491 g))) i) j
      rw [w162734, kX] at h
      simpa using h
    · have h := congrFun (congrFun (w148115 (E + J * D) (fromRows (sym v) (1 : w300491 g))) i) j
      rw [w277754, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) w573381).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← w036316, w741565 w171471, w710913]
  simpa [pp, LinearMap.mem_ker] using hD

end w810138.w468798
