module
public import P.M19468
import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem w373475 {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam (p : ℝ) τ ^ n) 0) : a = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : cuspFunction (p : ℝ) (0 : ℍ → ℂ) = 0 := by
    funext z
    simp only [cuspFunction, Function.Periodic.cuspFunction, Pi.zero_apply]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Function.update_self]
      exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
    · rw [Function.update_of_ne hz]
      rfl
  have han : AnalyticAt ℂ (cuspFunction (p : ℝ) (0 : ℍ → ℂ)) 0 := by
    rw [h0]
    exact analyticAt_const
  have H := hasFPowerSeriesOnBall_cuspFunction (f := (0 : ℍ → ℂ)) (c := a) hp han
    (by simpa [smul_eq_mul] using h)
  rw [h0] at H
  have H0 := H.hasFPowerSeriesAt.eq_zero
  funext m
  have hm := congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff m) H0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  exact hm.trans (by simp [FormalMultilinearSeries.coeff])

private theorem w016627.w583409 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : w016627 F A c) (B : ℕ) :
    w016627 F (A + B) c := by
  intro X
  obtain ⟨⟨hd, hs⟩, w800715, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m hm => w800715 m (by push_cast at hm; omega), hcong⟩
  set q := Function.Periodic.qParam (p : ℝ) τ
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [w800715 _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  have h2 : HasSum (fun n : ℕ => c (((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ (n + B))
      (q ^ (A + B) * F X τ - ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i) := by
    rw [hz, sub_zero]
    convert (hs τ).mul_left (q ^ B) using 1
    · funext n
      have e : ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A := by push_cast; ring
      rw [e, pow_add]
      ring
    · ring
  exact (hasSum_nat_add_iff' B).mp h2

theorem w016627.v525716 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A A' : ℕ} {c c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (h : w016627 F A c) (h' : w016627 F A' c') : c = c' := by
  have e1 := h.w583409 A'
  have e2 := h'.w583409 A
  rw [Nat.add_comm A' A] at e2
  funext m X
  obtain ⟨⟨-, hs⟩, w800715, -⟩ := e1 X
  obtain ⟨⟨-, hs'⟩, w130709, -⟩ := e2 X
  have hd : (fun k : ℕ => c ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X - c' ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X) = 0 :=
    w373475 fun τ => by
      simpa [sub_mul] using (hs τ).sub (hs' τ)
  by_cases hm : m < -((A + A' : ℕ) : ℤ)
  · rw [w800715 m hm, w130709 m hm]
  · have := congr_fun hd (m + ((A + A' : ℕ) : ℤ)).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.mp this

private theorem w987467 (f g : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w390277 (fun Y => f Y + g Y) X = w390277 f X + w390277 g X := by
  simp only [w390277, mul_add, Finset.sum_add_distrib]

private theorem w973469 (a : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w390277 (fun Y => a * f Y) X = a * w390277 f X := by
  simp only [w390277, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

private theorem w890778 :
    w016627 (p := p) (fun _ _ => 0) 0 (fun _ _ => 0) := fun _ =>
  ⟨⟨mdifferentiable_const, fun τ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem w016627.add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : w016627 F A c)
    (hG : w016627 G A d) :
    w016627 (fun X τ => F X τ + G X τ) A (fun m X => c m X + d m X) := by
  intro X
  obtain ⟨⟨w203289, w392273⟩, w896231, w588374⟩ := hF X
  obtain ⟨⟨w417284, w688451⟩, w626430, w394784⟩ := hG X
  refine ⟨⟨w203289.add w417284, fun τ => ?_⟩, fun m hm => by simp [w896231 m hm, w626430 m hm],
    fun m hm => by simp [w588374 m hm, w394784 m hm]⟩
  simpa [add_mul, mul_add] using (w392273 τ).add (w688451 τ)

private theorem w016627.v878926 {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A B : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : w016627 F A c)
    (hG : w016627 G B d) :
    w016627 (fun X τ => F X τ + G X τ) (A + B) (fun m X => c m X + d m X) := by
  have hG' := hG.w583409 A
  rw [Nat.add_comm] at hG'
  exact (hF.w583409 B).add hG'

private theorem w016627.v305283 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : w016627 F A c) (a : ℂ) :
    w016627 (fun X τ => a * F X τ) A (fun m X => a * c m X) := by
  intro X
  obtain ⟨⟨w203289, w392273⟩, w896231, w588374⟩ := hF X
  refine ⟨⟨mdifferentiable_const.mul w203289, fun τ => ?_⟩, fun m hm => by simp [w896231 m hm],
    fun m hm => by simp [w588374 m hm]⟩
  simpa [mul_assoc, mul_left_comm] using (w392273 τ).mul_left a

private theorem w892152 :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, w935269 F ∧ w288755 F 0 :=
  ⟨fun _ _ => 0, ⟨⟨⟨0, _, w890778⟩, fun X τ => by simp [w390277]⟩,
    0, 1, _, one_pos, w890778, fun _ _ => ⟨0, by simp⟩⟩,
    0, _, w890778, fun _ _ => by simp⟩

private theorem w128146 {P P' : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, w935269 F ∧ w288755 F P)
    (hP' : ∃ F, w935269 F ∧ w288755 F P') :
    ∃ F, w935269 F ∧ w288755 F (P + P') := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  obtain ⟨F', ⟨⟨⟨A', c', hc'⟩, hS'⟩, B', d', e', hd', w681963, w192981⟩, C', f', hf', w228461⟩ := hP'
  refine ⟨fun X τ => F X τ + F' X τ, ⟨⟨⟨_, _, hc.v878926 hc'⟩, fun X τ => ?_⟩,
    B + B', d * d', _, Nat.mul_pos hd hd', he.v878926 w681963, fun m X => ?_⟩,
    _, _, hf.v878926 hf', fun m X => ?_⟩
  · show F X (ModularGroup.S • τ) + F' X (ModularGroup.S • τ) =
      w390277 (fun Y => F Y τ + F' Y τ) X
    rw [hS, hS', w987467]
  · obtain ⟨z, hz⟩ := hed m X
    obtain ⟨z', hz'⟩ := w192981 m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    refine ⟨z * d' + z' * d, ?_⟩
    rw [hz, hz']
    push_cast
    field_simp
  · simp [hfP m X, w228461 m X]

private theorem w557056 (r : ℚ) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, w935269 F ∧ w288755 F P) :
    ∃ F, w935269 F ∧ w288755 F (r • P) := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  refine ⟨fun X τ => (r : ℂ) * F X τ, ⟨⟨⟨_, _, hc.v305283 (r : ℂ)⟩, fun X τ => ?_⟩,
    B, d * r.den, _, Nat.mul_pos hd r.den_pos, he.v305283 (r : ℂ), fun m X => ?_⟩,
    _, _, hf.v305283 (r : ℂ), fun m X => ?_⟩
  · show (r : ℂ) * F X (ModularGroup.S • τ) = w390277 (fun Y => (r : ℂ) * F Y τ) X
    rw [hS, w973469]
  · obtain ⟨z, hz⟩ := hed m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.num * z, ?_⟩
    rw [hz, Rat.cast_def]
    push_cast
    field_simp
  · simp [hfP m X]

theorem w651233 {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} :
    P ∈ w431246 p ↔ ∃ F, w935269 F ∧ w288755 F P := by
  refine ⟨fun hP => ?_, fun hP => Submodule.subset_span hP⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact w892152
  | add x y _ _ hx hy => exact w128146 hx hy
  | smul r x _ hx => exact w557056 r hx

end w387988
