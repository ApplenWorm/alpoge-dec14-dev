import Mathlib
import P.M08204

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w153466

section w651544
variable {C : w151962 ℂ}

theorem v275329 (hC : v374654 C) {d : ℕ} {f : ℂ → ℝ} (hf : w704041 C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem w659256 (hC : v374654 C) {d : ℕ} {f : ℂ → ℝ} (hf : w704041 C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((v275329 hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem v761929 {α : ℕ} (hC : v374654 C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, w704041 C α (fun x => fderiv ℝ g x (w926555 x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : w704041 C d f) (e : ℂ) : w704041 C (d + α) (fun x => fderiv ℝ f x (w926555 x e)) := by
  induction hf with
  | const c => exact v048702 (fun x => by simp) (w220534 _ 0)
  | gen hg => exact (hfr _ hg e).mono (by omega)
  | add h1 h2 ih1 ih2 =>
    refine (ih1.add ih2).congr fun x hx => ?_
    rw [fderiv_fun_add (w659256 hC h1 hx) (w659256 hC h2 hx)]
    rfl
  | @mul d' e' f g h1 h2 ih1 ih2 =>
    have a1 := (h1.mul ih2).mono (show d' + (e' + α) ≤ d' + e' + α by omega)
    have a2 := (h2.mul ih1).mono (show e' + (d' + α) ≤ d' + e' + α by omega)
    refine (a1.add a2).congr fun x hx => ?_
    rw [fderiv_fun_mul (w659256 hC h1 hx) (w659256 hC h2 hx)]
    simp
  | mono h _ ih => exact ih.mono (by omega)
  | @congr d' f g h _ ih =>
    refine ih.congr fun x hx => ?_
    have : g =ᶠ[nhds x] f := Filter.eventually_of_mem (hC.1.mem_nhds hx) h
    rw [this.fderiv_eq]

end w651544

def w213904 (D : w151962 ℂ) : Prop :=
  ∃ (w253539 lam w952561 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), w858669 D 2 w253539 ∧ w858669 D 2 lam ∧ w858669 D 2 w952561 ∧
    DifferentiableOn ℂ w253539 D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, w704041 D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * w952561 z = 1 ∧ ‖(v153280 z - w253539 z) * w952561 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * w763186 z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(w520537 * w188036 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * w763186 w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * w763186 w * (v153280 w - w253539 w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem w981082 {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [w187008 h, w848789 h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem v038025 (h0 : w847787) (hd : w207047) {D : w151962 ℂ} {n : ℕ} (hD : v930451 D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (w353116 : w704041 D 2 h) (w153357 : w704041 D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (w267802 : ∀ z, 0 ≤ nn z)
    (w115587 : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : w213904 D) :
    ∃ D', w719490 D' ∧ D'.U = D.U := by
  let D' : w151962 ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, w704041 D d f → w704041 D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, w704041 (w688291 D.U) d f → w704041 D' d f :=
    fun hf => u (up (C := w688291 D.U) (D := D) subset_rfl hD.gen hf)
  have gi : w704041 D' 1 (fun z => (h z)⁻¹) := w704041.gen (mem_insert _ _)
  have w942729 : v374654 D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (v275329 hD.smooth w353116).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have w482155 := w720976
  refine ⟨D', ⟨hD.sub, ?_, ⟨w942729, ?_, ?_, ?_, ?_⟩, fun l => u0 (v638756 _ l), fun l => u0 (w042049 _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h w353116 fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 w942729 b).1 100 (by omega)
  · intro z hz
    have : (w520537 * w763186 z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero w482155 (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (v761929 hD.smooth hD.fr w353116 e)
      refine (((w040872 (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (w659256 hD.smooth w353116 hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u w153357).add (gi.mono (by norm_num))).mono (by norm_num), ?_, w115587⟩
    exact fun z hz => add_nonneg (w267802 z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, w620992, -, -, e2, w694113, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (w688291 D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : w731638 z = 0
    · have w475049 : v113116 z ≠ 0 := by
        intro w475049
        rw [k, w475049] at w620992
        norm_num at w620992
      rcases w981082 w694113 (by simp [w482155, s0, w475049]) hζ with a | a
      exacts [⟨_, mem _ (by simp [w688291]), a⟩, ⟨_, mem _ (by simp [w688291]), a⟩]
    · rcases w981082 e2 (by simp [w482155, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [w688291]), a⟩, ⟨_, mem _ (by simp [w688291]), a⟩]
  · obtain ⟨w253539, lam, w952561, a, g, a1, a2, a3, w560602, w531508, w142267, a7⟩ := ex
    exact ⟨w253539, lam, w952561, a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), w560602, w531508,
      fun i => u (w142267 i), a7⟩

theorem w115587 {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (w398159 : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (w236842 : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((w236842 R).subset ?_)
  · have c1 := hh.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (((continuousOn_const (c := R)).sub hn).mul hh).preimage_isClosed_of_isClosed hK
      (isClosed_Ici (a := (1 : ℝ)))
    convert c1.inter c2 using 1
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, Pi.mul_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨w398159 a, b.le⟩, w398159 a, ?_⟩
      have := mul_le_mul_of_nonneg_right (show (h z)⁻¹ ≤ R - nn z by linarith) b.le
      rwa [inv_mul_cancel₀ b.ne'] at this
    · rintro ⟨⟨a, b⟩, -, c⟩
      have b' : 0 < h z := by
        rcases b.eq_or_lt with k | k
        · rw [← k] at c; norm_num at c
        · exact k
      refine ⟨⟨hb z a b', b'⟩, ?_⟩
      have : (h z)⁻¹ ≤ R - nn z := by
        rw [inv_eq_one_div, div_le_iff₀ b']; exact c
      linarith
  · rintro z ⟨⟨a, b⟩, c⟩
    exact ⟨w398159 a, by linarith [inv_pos.2 b]⟩

theorem w955998 {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem w682405 (z : ℂ) : ‖w099071.w221971 z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [w099071.w221971, Complex.norm_exp]
  simp

theorem w479395 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem w550453 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

theorem w372190 {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem w496622 {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end w153466

end

end w160848.K
