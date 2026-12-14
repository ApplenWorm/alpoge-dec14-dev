import P.M84066
import P.M44436
import P.M88619
import P.M76067

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w760293
open Matrix
open L (w605519 w084195 w307637 w444814)
open LT (w512442 w487923 w953561 w894268 w988095 w421590)
open E.w344946 (v325187 w327887 w413334 w650234 v179057)
open w209888 (v657442 v033979 w107230 w914793)
open w209888.R (w609625 w496833 w059037 v027078 w887058 w569572 w486892 w225901 w510716 w302763 w121806 w210872 w190160 w451526 w342161 w768982 w420481 w400170 w560509)
open w926680 (w871141)
section
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {S : Submodule ℂ (w295602 n ℂ)} {e : w427199 n ℂ} {e' : w427199 n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
end
variable {D D' : w063846} {U : w508236 D.n} {U' : w508236 D'.n} {β : w209888.w271790 D D'} {e : w427199 D.n ℂ} {e' : w427199 D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
variable (t : v033979 ψ U U' β e e')
include t
omit t
theorem w801418 (D : w063846) : ∃ y : Fin D.n × Fin D.n → w427199 D.n ℤ, (∀ j a b, |y j a b| ≤ ((D.n * D.n).factorial *
    (D.n * (D.n * D.n) * ((w399838.X.v888293 D + w399838.X.v888293 D) * (w399838.X.v888293 D + w399838.X.v888293 D)) + 1) ^ (D.n * D.n) : ℕ)) ∧
    Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) = Subalgebra.toSubmodule (v325187 D.L ℚ) :=
  (w399838.X.w481399 D.L.c (w133489 D)).imp fun _ h => ⟨h.1, Submodule.ext fun ω => (h.2 ω).trans (w327887.trans w123324.w225000).symm⟩
theorem w469814 (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ ∀ z ∈ IntermediateField.adjoin ℚ S, ∀ σ : ℂ ≃+* ℂ,
      σ z ∈ IntermediateField.adjoin ℚ S ∧ star z = z := by
  have := f.to_subtype
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
theorem w883529 [w399838.T.Sc] [w399838.T.v686540 w063846] [w094225] (w770129 : w374916) (w485162 : F.w814132) : w581521.w608183.T.w600981 := fun D D' => by
  obtain ⟨Y, w397505, hT⟩ := w801418 D'
  have w391106 : ∀ (ω : w427199 D'.n ℚ) (σ : ℂ ≃+* ℂ), ∀ z ∈ spectrum ℂ (w871141 ω), σ z ∈ spectrum ℂ (w871141 ω) := fun ω σ z m => by
    obtain ⟨x, d, e⟩ := w889202.1 m
    exact w889202.2 ⟨σ ∘ x, w421590 σ d, by rw [← w420481 σ, ← w768982, e, w988095]⟩
  have w779527 := fun j => ev ((Y j).map (↑)) fun a b => (Int.cast_abs.ge.trans (Int.cast_le.2 (w397505 j a b))).trans_eq (Int.cast_natCast _)
  obtain ⟨f1, f2⟩ := w469814 (⋃ j, spectrum ℂ (w871141 ((Y j).map (↑)))) (Set.finite_iUnion fun _ => finite_spectrum _) fun z m => by
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    exact ⟨w182879 (w329513 _) m, v029958 (hT.le (Submodule.subset_span ⟨j, rfl⟩)) m, fun σ => Set.mem_iUnion.2 ⟨j, w391106 _ σ z m⟩⟩
  have g := w902116 (a := D'.n * D'.n * D'.n) ((Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    (w779527 j).1).trans_eq (by simp))) fun z m => (Set.mem_iUnion.1 m).elim fun j m => ⟨w182879 (by
      convert w329513 (Y j) using 1; ext; simp) m, ((w779527 j).2 z m).1, fun σ => ((w779527 j).2 _ (w391106 _ σ z m)).2⟩
  have w833574 : ∀ D : w063846, 0 < (w825663 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem (by
    rw [show w825663 D.L ℚ = (w825663 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [w825663], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((w825663 D.L ℤ).det.natAbs * (w825663 D'.L ℤ).det.natAbs), _, _, g, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := w569572 w485162 h
  have s' := w569572 w485162 h'
  have p := w681340 t h.1.2.1 s s'
  refine ⟨p, fun σ a b => w670872 t h.1.2.1 s s' σ b hT fun ω ⟨j, u⟩ z m => a z (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨j, by subst u; exact m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (w833574 D) (w833574 D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, w087246, -, -, k⟩, -⟩ := w770129 _ _ _ _ ℂ T R e e e (w084195 D.mem) (w084195 D.mem) (w122128 p.1) sl
    exact w217628 (w122128 p.1) (w887058.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 w087246) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, w087246, -, -, k⟩, -⟩ := w770129 _ _ _ _ ℂ T R e e' ψ (w084195 D.mem) (w084195 D'.mem) p sl
    exact w217628 p (w887058.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 w087246) (dvd_mul_left _ _))
end w581521.w608183.w760293
