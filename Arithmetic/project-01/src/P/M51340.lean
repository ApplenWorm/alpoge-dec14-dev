import P.M73061
import P.M11122
import P.M93385
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
open E291425 (v957260 w877358)
variable {δ : ℕ} (S : v623521 δ)
def ev (j : ℤ) (A : w704041 S.v760515 2) (n : ℕ) : Φ := aeval v594492 (bind₁ (S.ι n j) (S.v888293 n A))
theorem w194685 (j : ℤ) (c : S.v760515) : w656176 Φ (ev S j (C c)) = w656176 Φ fun n => algebraMap w687479 Φ (w460362 (c : Q) n) :=
  Germ.coe_eq.2 ((S.w663663 (τ := Fin 3) c).mono fun n h => by rw [ev, h, bind₁_C_right, aeval_C])
def v402590 (j : ℤ) : w704041 S.v760515 2 →+* Germ w769829 Φ := RingHom.mk' ⟨⟨fun A => w656176 Φ (ev S j A), (w194685 S j 1).trans (Germ.coe_eq.2
    ((w157055 (K := w687479)).mono fun _ h => (congrArg _ h).trans (map_one _)))⟩, fun A B => Germ.coe_eq.2
      ((S.w454079 A B).mono fun n h => by rw [ev, h, map_mul, map_mul]; rfl)⟩
  fun A B => Germ.coe_eq.2 ((S.w962527 A B).mono fun n h => by rw [ev, h, map_add, map_add]; rfl)
theorem w766155 (w448229 : w157879) {f} (hf : S.w031860 f) (u : S.w560785) (j : ℤ) (d : ℕ) : ∀ᶠ n in w769829, ∀ G : w704041 w687479 2, G.IsHomogeneous d →
    aeval v594492 (bind₁ (S.ι n j) G) = 0 → G = 0 := (w641148 S hf u j (d + 1)).mono fun n l G h z => by_contra fun n0 => by
  have := totalDegree_le_of_dvd_of_isDomain (((w448229 w687479 _ _ _ (S.v780494 n j)).1 G (w042895.w647353 h n0).1).1
    (w709268 (h.aeval _ (S.v780494 n j).hom.1) z)) n0
  rw [h.totalDegree n0, (S.v780494 n j).hom.2.totalDegree (S.v780494 n j).prime.ne_zero] at this
  omega
theorem w158772 {r : ℕ} {A : Fin r → w704041 S.v760515 2} (h : LinearIndependent S.v760515 A) :
    ∀ᶠ n in w769829, ∀ c : Fin r → w687479, ∑ i, C (c i) * S.v888293 n (A i) = 0 → c = 0 := w418405 fun c => by
  by_cases z : ∀ᶠ n in w769829, ∑ i, C (c n i) * S.v888293 n (A i) = 0
  swap
  · exact (w709680 z).mono fun _ a b => (a b).elim
  suffices ∀ i, w656176 w687479 (fun n => c n i) = 0 from
    (eventually_all.2 fun i => Germ.coe_eq.1 (this i)).mono fun n a _ => funext a
  refine fun i => by_contra fun n0 => ?_
  obtain ⟨φ, -, f1, f2, -⟩ := w514124 (σ := Fin 3) (algebraMap S.v760515 Q) n0
  refine f1 (Fintype.linearIndependent_iff.1 h (fun i => φ (w656176 w687479 fun n => c n i)) (MvPolynomial.ext _ _ fun α => ?_) i)
  have : w656176 w687479 (∑ i, (fun n => c n i) * w460362 (algebraMap S.v760515 Q ((A i).coeff α))) = w656176 w687479 0 :=
    Germ.coe_eq.2 ((z.and (w683442 (τ := Fin 3) (K := w687479))).mono fun n a => by
      simpa [coeff_sum, v623521.v888293, a.2, coeff_map] using congrArg (·.coeff α) a.1)
  simp only [map_sum, map_mul, map_zero, show ∀ a, w656176 w687479 (w460362 a) = a from w370679] at this
  simp only [coeff_sum, coeff_smul, smul_eq_mul, ← f2, ← map_sum]
  exact (congrArg φ this).trans φ.map_zero

end w901613.w546555.U
