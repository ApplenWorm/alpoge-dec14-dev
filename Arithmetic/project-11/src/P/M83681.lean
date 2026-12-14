import P.M61093
import P.M79497
import P.M12130
import P.M96097
import P.M87905
import P.M74536
import P.M18363
import P.M94642
import P.M93058

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

theorem w053365 [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : v374654 N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : w387038 F, h ∣ v163401 (w043798 G u v) (derivative (w043798 G u v)) →
      h ∣ v163401 (w043798 G u v) (w900527 (w043798 G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := w043798 G u v
  have hF : w042895 1 N G' := w616339 hS.1 hc
  have hΔ : v163401 G' (derivative G') ≠ 0 := w253874 hF.monic (w712710 hS hc)
  obtain ⟨j, hj, w261566⟩ := w963491 hF hΔ (fun x y z hp => w271712 hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have w795580 : (v163401 G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      w897473.w560924 hF
  have h0 : h.totalDegree = 0 := by
    refine w188668 w795580 hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [w586643 _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (w269563 (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact w261566 x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end w403962.w180618.w683542
