import P.M91970
import P.M34360
import P.M13405

open MvPolynomial w439130 w439130.w772194

namespace w675311
namespace w832722

theorem w040329 {p : ℕ} (S : Polynomial (MvPolynomial (Fin p) ℂ)) : w379750 S = S := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _)

theorem w972652 {p m : ℕ} (Z : v748001 p) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ)) :
    ∃ (B : ℝ) (c : ℕ), ∀ q ∈ Z.w715738, ∀ i, ‖(S i).eval₂ (eval q.1) q.2‖ ≤ B * (1 + w142498 q.1) ^ c := by
  have r : ∀ q : Z.w715738, 1 ≤ (fun q : Z.w715738 => 1 + w142498 q.1.1) q := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g : ∀ i, w854356.w265480 (fun q : Z.w715738 => 1 + w142498 q.1.1) fun q => ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun i =>
    w854356.w357955 (ξ := fun q : Z.w715738 => q.1.1) (t := fun q : Z.w715738 => q.1.2) r (fun q => w392343 q.1.1) Z.monic (fun q => q.2.1) (S i)
  obtain ⟨B, c, -, w779923⟩ := w854356.w265480.v078602 (f := fun i (q : Z.w715738) => ‖(S i).eval₂ (eval q.1.1) q.1.2‖) r Finset.univ g
  refine ⟨B, c, fun q hq i => le_trans ?_ (w779923 ⟨q, hq⟩)⟩
  exact Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem v319415 (z : w705132) : w262510 fun E _ _ p _ A τ _ _ y => ∀ g₀ : E, ∃ (t : E) (Z : v748001 p) (R : Subalgebra ℂ E) (_ : A ≤ R) (ev : v506607 p × ℂ → R →ₐ[ℂ] ℂ),
    w492717 (fun i => (τ i : E)) t Z.eqn = 0 ∧ g₀ ∈ R ∧ (∀ i, ∃ S, w492717 (k := ℂ) (fun i => (τ i : E)) t S = aeval (fun i => (τ i : E)) Z.w739387 * y i) ∧
      (∀ S, ∃ hS : w492717 (fun i => (τ i : E)) t S ∈ R, ∀ q ∈ Z.w715738, ev q ⟨_, hS⟩ = w021680 S q) ∧
      ∀ U σ, Z.w166675 U σ → ∀ a, AnalyticOnNhd ℂ (fun w => ev (w, σ w) a) U := by
  intro E _ _ p m A τ δ₀ δ y w747348 w583709 w462446 g₀
  have := w583709.w348245
  obtain ⟨x, x0, x1, w838305⟩ := w854356.v452872 (π := aeval fun i => (y i : E)) (v099498 w583709.gen)
  have du : ∀ i j, δ i (τ j) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [w462446, w747348.dual]
    split_ifs <;> simp)
  obtain ⟨t, Δ, Z, R, h, ev, ⟨hd, ⟨Q, hQ, -, w269440⟩, -⟩, hu, w000881, sh⟩ := z.w130779 ℂ E (Option (Fin m)) p A τ δ (fun i => (τ i : E))
    (fun o => o.elim g₀ fun i => (y i : E)) ⟨⟨m, x, x0, x1, w838305⟩⟩ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, w583709.gen.symm⟩) w747348.basis du (fun i => ⟨δ₀ i, w462446 i⟩) w747348.basis
  have hd' : Δ = Z.w739387 := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (w040329 Q)).symm
  subst hd' hQ'
  simp only [w040329] at w000881
  exact ⟨t, Z, R, h, ev, (w269440 Z.eqn).2 dvd_rfl, (hu none).1, fun i => (hu (some i)).2, w000881, fun U σ s => (sh U σ s).1⟩
end w832722
open w832722

theorem w034602 : w705132 → w009306 := by
  intro z E _ _ p m A τ δ₀ δ y w747348 w583709 w462446 g₀ w586492
  have := w583709.w348245
  obtain ⟨t, Z, R, h, ev, d1, d2, d3, w485701, w531433⟩ := v319415 z E p m A τ δ₀ δ y w747348 w583709 w462446 (g₀ : E)⁻¹
  choose S hS using d3
  have w024994 : aeval (fun i => (τ i : E)) Z.w739387 ≠ 0 := (map_ne_zero_iff _ w747348.basis.1).2 Z.w176771
  obtain ⟨e, he, w456038, ⟨g₁, g1, w475049⟩, w303567⟩ := v537254 (τ := τ) (y := y) (t := t) (Δ := Z.w739387) (P := Z.eqn) (W := Z.w715738) w583709.gen (fun _ => Iff.rfl) w024994 d1 h ev w485701 S hS w586492 d2
  obtain ⟨B, c, w779923⟩ := w972652 Z S
  refine ⟨Z, e, g₁, B, c, g1, fun q hq => ⟨(w456038 q hq).1, fun i => ?_⟩, fun U σ s => ⟨s.1, fun a => ?_, fun w hw => (w456038 (w, σ w) (s.2.2 w hw)).2.1⟩, w475049, w303567⟩
  · rw [← norm_mul, (w456038 q hq).2.2 i]
    exact w779923 q hq i
  · simp only [he]
    exact w531433 U σ s (Subalgebra.inclusion h a)

end w675311
