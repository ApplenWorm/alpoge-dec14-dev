module
public import P.M66984
public import P.M23016
import P.M68778

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M) (s : OnePoint K)

private theorem w175908 {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  have h : (0 : ℝ) < 2 * (n + 1) := by positivity
  have e := div_mul_cancel₀ ε h.ne'
  nlinarith [div_pos hε h]

theorem w610285 {V : w559729 M} (h : w530770 V (w926984 p N z s) ≤ ∑ v ∈ N, w530770 V (z v)) (a : ℝ) :
    w530770 (w560912.v777704 (V.step a)) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 (V.step a)) (z v) :=
  w560912.w567045 N (fun _ => w510689.w098208 p N z s _) (w931324 p N z s) h a
theorem w390422 (C : M.w392143)
    (h : ∀ j, w530770 (w560912.v777704 (C.c j)) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 (C.c j)) (z v)) :
    C.w267956 (w926984 p N z s) = w926984 p N (fun v => C.w267956 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := w809705 C
  have hm : ∀ x : M.F, (C.w267956 x).v463997 = x.v463997 := fun x => w560912.w274516 _ _ _ x
  refine w560912.w192795 (fun a => w510689.w879115 p N z s (fun j : Fin C.n => C.c j.castSucc) ρ
    (C.w911254 Unit) hρ (fun j => h j.castSucc) _ (fun _ _ => rfl) a) ?_
  simp only [hm, w931324, le_refl]
theorem w737360 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : v885827 M, w322504.w553964 O ≤ δ →
    dist (w926984 p N (fun v => w346158 ⊤ O le_top (z v)) s) (w346158 ⊤ O le_top (w926984 p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := w510689.w866923 N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, w225675 ((z v).v311397 A))
  have hB : 0 ≤ B := by have := Finset.sum_nonneg fun v (_ : v ∈ N) => w603083 ((z v).v311397 A); positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hr : √(w322504.w553964 O) ≤ ε ^ 2 / (4 * (B + 1)) :=
    (Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hmid := (w510689.w171602 p N (fun v => (z v).v311397 A) s A.coe_nonneg
    (fun v _ => w560912.w750666 (z v) A) O).trans ((mul_le_mul_of_nonneg_left hr hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h1 := (w228926 p N (fun v => w346158 ⊤ O le_top (z v)) (fun v => w346158 ⊤ O le_top ((z v).v311397 A)) s).trans
    (Finset.sum_le_sum fun v _ => w628005 ⊤ O le_top (z v) ((z v).v311397 A))
  have h3 := (w628005 ⊤ O le_top _ _).trans (w228926 p N (fun v => (z v).v311397 A) z s)
  simp only [dist_comm ((z _).v311397 A)] at h3
  linarith [dist_triangle4 (w926984 p N (fun v => w346158 ⊤ O le_top (z v)) s)
    (w926984 p N (fun v => w346158 ⊤ O le_top ((z v).v311397 A)) s) (w346158 ⊤ O le_top (w926984 p N (fun v => (z v).v311397 A) s))
    (w346158 ⊤ O le_top (w926984 p N z s)), dist_comm (w926984 p N (fun v => w346158 ⊤ O le_top ((z v).v311397 A)) s)
    (w346158 ⊤ O le_top (w926984 p N (fun v => (z v).v311397 A) s))]
theorem w526460 (A : ℝ≥0) : dist (w926984 p N z s) ((w926984 p N z s).v311397 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).v311397 A) := by
  have hw : (w926984 p N (fun v => (z v).v311397 A) s).v804745 ((N.card * A : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact w510689.w659963 p N _ s fun v _ => w560912.w750666 (z v) A
  exact (w560912.w813828 hw).trans (by gcongr; exact w228926 p N z _ s)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{0} K} {M' : w322504.{0} K} (U : w322504.v821677 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).v296260 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem w000455 (hx : ∀ v ∈ N, w307669 𝒰 (x v)) : w307669 𝒰 fun i => w926984 p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := w815501 N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (w526460 p N _ s A).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) zero_le_two).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact w175908 hε _
theorem w598848 (hx : ∀ v ∈ N, w307669 𝒰 (x v)) (y : OnePoint K → w559729 M') (hy : ∀ v ∈ N, w317132 U (x v) (y v)) :
    w317132 U (fun i => w926984 p N (fun v => x v i) s) (w926984 p N y s) := by
  obtain ⟨L, hL⟩ := w307669.w415851 U hC (w000455 p N s hC x hx)
  suffices e : L = w926984 p N y s from e ▸ hL
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (2 * (N.card + 1))
  obtain ⟨e, R, w, hw, w752278⟩ := w510689.w435568 p N hC hx (ε := δ) (by positivity)
  have hc : ((p : ℝ≥0) ^ e)⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have w507249 : ∀ v, w307669 𝒰 (w v) := fun v => w147929 fun i => w510689.w093234 (hw v i)
  have w499762 : ∀ v, w307669 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    w147929 (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      rw [NNReal.coe_mul]; exact (w510689.w093234 (hw v i)).smul _
  choose y' hy' using fun v => w307669.w415851 U hC (w507249 v)
  have d1 : dist L (w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) ≤ N.card * δ := by
    refine w317132.v591684 hC (w000455 p N s hC x hx) (w000455 p N s hC _ fun v _ => w499762 v) hL
      (w510689.w814782 p N s (fun v _ i => hw v i) (fun v _ => hy' v) e) (w752278.mono fun i hi => ?_)
    refine (w228926 p N _ _ s).trans ((Finset.sum_le_sum hi).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have d2 : dist (w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (w926984 p N y s) ≤ N.card * δ := by
    refine (w228926 p N _ _ s).trans
      ((Finset.sum_le_sum fun v w573381 => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [dist_comm]
    exact w317132.v591684 hC (hx v w573381) (w499762 v) (hy v w573381) ((hy' v).smul hc) (w752278.mono fun i hi => hi v w573381)
  linarith [dist_triangle L (w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (w926984 p N y s),
    w175908 hε N.card]
omit hC [Infinite K] in
theorem _root_.w357961.w904492.w960612 {x : ∀ i, (M i).F} (hx : w560912.w307669 𝒰 x) (y : M'.F) : w317132 U x y ↔ y = U.v054060 x := by
  have h : w317132 U x (U.v054060 x) := w465836.2 fun a => (U.w521594 Unit).w269943 hx a
  exact ⟨fun h' => h'.v633342 h, fun e => e ▸ h⟩
theorem w844592 (hx : ∀ v ∈ N, w560912.w307669 𝒰 (x v)) :
    w926984 p N (fun v => U.v054060 (x v)) s = U.v054060 fun i => w926984 p N (fun v => x v i) s :=
  (w960612 U (w000455 p N s hC x hx) _).1
    (w598848 p N s U hC x hx _ fun v w573381 => (w960612 U (hx v w573381) _).2 rfl)
end Ultra
theorem w583611 {I : Type} {𝒰 : Ultrafilter I} (C : I → M.w392143) {M' : w322504.{0} K}
    (U : w322504.v821677 𝒰 (fun i => (C i).w779923) M') {V : w559729 M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : w530770 V (w926984 p N z s) ≤ ∑ v ∈ N, w530770 V (z v)) :
    (U.w954380 fun i => (C i).w954380).w392085 (w926984 p N z s) =
      w926984 p N (fun v => (U.w954380 fun i => (C i).w954380).w392085 (z v)) s := by
  have hgr : ∀ i, (C i).w954380.w392085 (w926984 p N z s) = w926984 p N (fun v => (C i).w954380.w392085 (z v)) s := fun i =>
    w390422 p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp only [w560912.w259590, w931324, le_refl]
      · simp only [w560912.w390320, w468558, Finset.sum_const_zero, le_refl]
      · exact w610285 p N z s h t
  have w749115 : ∀ i, (C i).w779923.v296260 ≤ M.v296260 := fun i => by
    have hlg := (C i).w954380.w554937 Unit ⊤; rw [(C i).w954380.w572680 Unit] at hlg; exact hlg.le
  rw [w322504.v821677.w768032 U _ (w926984 p N z s), funext hgr, ← w844592 p N s U w749115 (fun v i => (C i).w954380.w392085 (z v))
    fun v _ => w322504.v821677.w988071 (𝒰 := 𝒰) (fun i => (C i).w954380) (z v)]
  exact w771558 p N _ _ s fun v _ => (w322504.v821677.w768032 U _ (z v)).symm
end w357961.w080701
