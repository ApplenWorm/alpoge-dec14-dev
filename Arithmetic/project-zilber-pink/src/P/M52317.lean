import P.M59887
import P.M36673

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w472507
open Matrix Complex Set w174642.B w174642.w370419 w581521.v568754
open w581521.w964983 (v930430)

theorem w318025 : w533422 := fun lv fr ho D => by
  obtain ⟨B, T, d, c, c0, w464246, ⟨E, e⟩, h⟩ := fr D
  have w293545 : ∀ (F : Matrix (Fin D.n) (Fin (w581521.w293545 D.L D.y₀)) ℂ) (u : w427199 (w581521.w293545 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨fun y => v795964 D B y, fun y u => (h y u).1, fun y F b => ?_, fun Γ le k => ⟨fun f a => ?_, fun f a l ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨w, w579066, w247127, -⟩ := ((h y b.1).2.2.2.2.2 F b).2
    refine ⟨w.det⁻¹, inv_ne_zero w579066, fun Γ k f a => (congrArg f w247127).trans ?_⟩
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k w579066), mul_comm]
    exact a.wt _ _ (h y b.1).1 w w579066
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((w559466 ξ).mul (w174642.w484517.w964983.const _)).v361912.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩
    · have u' := w893910 lv (le v) u
      obtain ⟨w, w579066, w247127, w187560⟩ := ((h _ u').2.2.2.2.2 _ (w677642 (v905798 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w579066).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (w187560.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f w247127.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
  · obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, w012146 D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((w464246 F).2 (v y F b).2)).div ((w464246 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (w120596 b u0)).1, (v y F b).1, w293545, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, w247127, w187560⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (w677642 (v905798 lv (le t)) b)
      have a3 : d (w656176 ℂ γ * of F :) = D.w825404 (v930430 D γ) y * d F :=
        (congrArg d ((congrArg (w656176 ℂ γ * ·) w247127).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((w293545 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) w187560.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, w579066, w247127, w187560⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 w579066
      have g : ‖((of F)ᴴ * w825663 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * w964983.v376252 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (w581521.w293545 D.L D.y₀)) ℂ => ‖(Gᴴ * w825663 D.L ℂ * G).det‖) w247127).trans
          ((w174642.w370419.v376252 (v795964 D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * w825663 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, w187560, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · obtain ⟨w, w579066, w247127, w187560⟩ := ((h y u).2.2.2.2.2 _ (h y u).1).2
      have o := mul_left_cancel₀ (v y _ (h y u).1).2 (((w293545 _ w).symm.trans (congrArg d w247127.symm)).trans (mul_one _).symm)
      show φ (T (v795964 D B y)) / d (v795964 D B y) ^ k = _
      rw [(v y _ (h y u).1).1, w187560.trans o, one_pow, div_one]

end w581521.v405338.w472507
