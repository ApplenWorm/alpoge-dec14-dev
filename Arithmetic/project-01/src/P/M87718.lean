import P.M45289

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial w341306.w618655
open Filter hiding map

theorem w186441.v407508 (w841755 : w800738) {s N : ℕ} {F : w572068 s N ℂ} (g : GL (Fin N) ℂ) (t : ∀ Y, w393319 Y F = 0 → Y = 0) (D : Derivation ℚ ℂ ℂ)
    (a1 : ∀ α, D (F.coeff α) = 0) (a2 : ∀ α, D ((w547636 g.val F).coeff α) = 0) : g.val.map D = 0 := by
  have w833574 : ∀ {F : w572068 s N ℂ}, (∀ α, D (F.coeff α) = 0) → w814801 D F = 0 := fun {F} a =>
    MvPolynomial.ext _ _ fun α => (((w841755 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans (a α)
  have h2 := w833574 a2
  have z : ∀ w : Matrix (Fin N) (Fin N) ℂ, w547636 w (0 : w572068 s N ℂ) = 0 := fun w => map_zero _
  rw [((w841755 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, w833574 a1, z, zero_add, (w841755 s N ℂ F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (w547636 (g⁻¹).val) h2
  rw [(w841755 s N ℂ _).2.1, Units.mul_inv, (w841755 s N ℂ _).1, z] at h3
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, t _ h3, Matrix.zero_mul]

theorem w771982 : v119115 → w990209 → v875870 w155721 := fun o e D => by
  suffices h : ∀ᶠ k in atTop, w155721 D k 0 from h.exists.imp fun _ a _ => a
  simp only [w155721, eventually_imp_distrib_left, eventually_all]
  refine fun d t a b i j => ((e.sized _ ℂ D.y _).2 (((o.w643805 ℚ ℂ).1 _ _).2 fun δ z => ?_)).1
  have w : ∀ x ∈ w536605 D.y, δ x = 0 := fun x m => m.elim (fun q => q ▸ map_zero δ) (z x)
  exact congrFun (congrFun (w186441.v407508 o.w547636 (Matrix.GeneralLinearGroup.mkOfDetNeZero D.g d) t δ (fun α => w _ (a α)) fun α => w _ (b α)) i) j
end w675311.E
