import Mathlib
import P.M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w153466

section basic
variable {X : Type} {C : w151962 X}

theorem w220534 (d : ℕ) (c : ℝ) : w704041 C d (fun _ => c) := (w704041.const c).mono (Nat.zero_le d)

theorem v048702 {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : w704041 C d f) : w704041 C d g :=
  hf.congr (fun x _ => h x)

theorem w040872 {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : w704041 C d f) : w704041 C d (fun x => c * f x) :=
  ((w704041.const c).mul hf).mono (by omega)

theorem v121055 {d : ℕ} {f g : X → ℝ} (hf : w704041 C d f) (hg : w704041 C d g) : w704041 C d (fun x => f x - g x) :=
  v048702 (fun x => by ring) (hf.add (w040872 (-1) hg))

theorem w979908 {d : ℕ} {f : X → ℂ} :
    w858669 C d f ↔ w704041 C d (fun x => (f x).re) ∧ w704041 C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine v048702 (fun x => ?_) ((w040872 (l 1) h.1).add (w040872 (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem v500393 {d e : ℕ} {f g : X → ℂ} (hf : w858669 C d f) (hg : w858669 C e g) :
    w858669 C (d + e) (fun x => f x * g x) := by
  rw [w979908] at *
  exact ⟨v048702 (fun x => Complex.mul_re _ _) (v121055 (hf.1.mul hg.1) (hf.2.mul hg.2)),
    v048702 (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem w365441 (d : ℕ) (c : ℂ) : w858669 C d (fun _ => c) := fun l => w220534 d (l c)

theorem w989892 {d : ℕ} {f g : X → ℂ} (hf : w858669 C d f) (hg : w858669 C d g) :
    w858669 C d (fun x => f x - g x) := fun l => v048702 (fun x => by simp) (v121055 (hf l) (hg l))

theorem w027886 {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : w858669 C d f) : w858669 C e f :=
  fun l => (hf l).mono h

theorem w491411 {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : w858669 C d f) : w858669 C d g :=
  fun l => v048702 (fun x => by rw [h x]) (hf l)

theorem up {D : w151962 X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : w704041 C d f) :
    w704041 D d f := by
  induction hf with
  | const c => exact w704041.const c
  | gen hg => exact w704041.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem w755066 {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    w858669 (C.ext ℂ) 1 (fun p => f p.1) :=
  w979908.2 ⟨w704041.gen (Or.inl ⟨_, h1, rfl⟩), w704041.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem w243194 : w858669 (C.ext ℂ) 1 (fun p => p.2) := fun l => w704041.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem w795422 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem w588651 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem w187008 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(w795422 h).fderiv]; rfl

theorem w848789 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(w588651 h).fderiv]; rfl

theorem w194533 : ‖w520537‖ = 2 * Real.pi := by
  simp [w520537, abs_of_pos Real.pi_pos]

theorem w239037 : 6 ≤ ‖w520537‖ := by rw [w194533]; linarith [Real.pi_gt_three]

theorem w294146 : ‖w520537‖ ≤ 7 := by rw [w194533]; linarith [Real.pi_lt_d2]

theorem w720976 : w520537 ≠ 0 := norm_pos_iff.1 (by linarith [w239037])

theorem w558430 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem w249972 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (w558430 hU hf)

theorem w589565 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (w558430 hU hf)

theorem w878737 {D : w151962 ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, w763186 z ≠ 0 ∧ HasDerivAt f (w520537 * w763186 z * F z) z) (hF : w858669 D α F) (e : ℂ) :
    w704041 D α (fun z => fderiv ℝ (fun w => (f w).re) z (w926555 z e)) ∧
      w704041 D α (fun z => fderiv ℝ (fun w => (f w).im) z (w926555 z e)) := by
  have h := w979908.1 (v500393 hF (w365441 0 e))
  have k : ∀ z ∈ D.U, w520537 * w763186 z * F z * w926555 z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := w720976
    simp only [w926555, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [w187008 (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [w848789 (hs z hz).2, k z hz]⟩

def w688291 (U : Set ℂ) : w151962 ℂ :=
  ⟨U, {fun z => (w731638 z).re, fun z => (w731638 z).im, fun z => (v113116 z).re, fun z => (v113116 z).im}⟩

structure v930451 (D : w151962 ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ w099071.v017302
  smooth : v374654 D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, w704041 D 3 (fun z => fderiv ℝ g z (w926555 z e))
  gen : (w688291 D.U).G ⊆ D.G

theorem v638756 (U : Set ℂ) : w858669 (w688291 U) 1 v113116 :=
  w979908.2 ⟨w704041.gen (by simp [w688291]), w704041.gen (by simp [w688291])⟩

theorem w042049 (U : Set ℂ) : w858669 (w688291 U) 1 w731638 :=
  w979908.2 ⟨w704041.gen (by simp [w688291]), w704041.gen (by simp [w688291])⟩

theorem w203736 (h0 : w847787) (hd : w207047) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ w099071.v017302)
    (h : (InjOn v113116 U ∧ ∀ z ∈ U, w731638 z ≠ 0) ∨ (InjOn w731638 U ∧ ∀ z ∈ U, v113116 z ≠ 0)) : v930451 (w688291 U) 5 := by
  have s0 : ∀ z ∈ U, w763186 z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have w620992 : ∀ z ∈ U, v113116 z ^ 3 - w731638 z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt v113116 (w520537 * w763186 z * (-w731638 z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have w694113 : ∀ z ∈ U, HasDerivAt w731638 (w520537 * w763186 z * (-v113116 z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ v113116 U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ w731638 U := fun z hz => (w694113 z hz).differentiableAt.differentiableWithinAt
  have w482155 := w720976
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [w249972 hU d3, w589565 hU d3, w249972 hU d2, w589565 hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have w277002 := hd.2.1 U v113116 hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [w482155, s0 z hz, hn z hz]
      have w942729 : v374654 (⟨U, {fun z => (v113116 z).re, fun z => (v113116 z).im}⟩ : w151962 ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [w249972 hU d2, w589565 hU d2]⟩
      have x1 := w755066 (C := ⟨U, {fun z => (v113116 z).re, fun z => (v113116 z).im}⟩) (f := v113116) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 w942729 w277002).2.1 w731638 (fun p => v113116 p.1 * v113116 p.1 * v113116 p.1 - p.2 * p.2 - 1728) (w558430 hU d3)
        (w989892 (w989892 (v500393 (v500393 x1 x1) x1) (w027886 (by norm_num) (v500393 w243194 w243194))) (w365441 3 _))
        fun z hz => ⟨by linear_combination w620992 z hz, -(1 * w731638 z + w731638 z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (w731638 z)).fun_mul (hasDerivAt_id' (w731638 z))).const_sub
            (v113116 z * v113116 z * v113116 z)).sub_const 1728⟩
    · have w277002 := hd.2.1 U w731638 hU d3 hi fun z hz => by
        rw [(w694113 z hz).deriv]; simp [w482155, s0 z hz, hn z hz]
      have w942729 : v374654 (⟨U, {fun z => (w731638 z).re, fun z => (w731638 z).im}⟩ : w151962 ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [w249972 hU d3, w589565 hU d3]⟩
      have x1 := w755066 (C := ⟨U, {fun z => (w731638 z).re, fun z => (w731638 z).im}⟩) (f := w731638) (by simp) (by simp)
      have w747348 := (hd.2.2 _ 0 3 w942729 w277002).2.1 v113116 (fun p => p.2 ^ 3 - w731638 p.1 * w731638 p.1 - 1728) (w558430 hU d2)
        (w989892 (w989892 (w491411 (fun p => by ring) (v500393 (v500393 w243194 w243194) w243194))
          (w027886 (by norm_num) (v500393 x1 x1))) (w365441 3 _))
        fun z hz => ⟨by linear_combination w620992 z hz, ((3 : ℕ) : ℂ) * v113116 z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (v113116 z)).sub_const (w731638 z * w731638 z)).sub_const 1728⟩
      have : w688291 U = (⟨U, {fun z => (w731638 z).re, fun z => (w731638 z).im}⟩ : w151962 ℂ).v179057 v113116 := by
        simp only [w688291, w151962.v179057]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact w747348
  · have a2 := w878737 (D := w688291 U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (w491411 (fun z => by ring) (w027886 (by norm_num) (v500393 (w042049 U) (w365441 0 (-1 / 3)))))
    have a3 := w878737 (D := w688291 U) (α := 3) (fun z hz => ⟨s0 z hz, w694113 z hz⟩)
      (w491411 (fun z => by ring) (w027886 (by norm_num) (v500393 (v500393 (v638756 U) (v638756 U)) (w365441 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end w153466

end

end w160848.K
