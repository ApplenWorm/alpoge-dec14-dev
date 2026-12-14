import P.M51859
import P.M86607
import P.M40508
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w338308
open Matrix Polynomial w581521.L w581521.w476069.w473444
open IsNilpotent (exp)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {A X Y : w427199 n K} {x e h t : w295602 n K} {a : K}
variable {s : Finset ℤ} {O : Finset (w295602 n K)} {χ ψ : w295602 n K → ℤ}
theorem w585819 : w205585 := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (w825663 L K).det ≠ 0 := by
    rw [show w825663 L K = (Rat.castHom K).mapMatrix (w825663 L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : w779882 L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [w779882, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → w779882 L s t := by
    rintro _ ⟨w, w247127, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := w282784 w247127
    rw [w779882, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← w537118 (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨w802905, w538570, w179563⟩, w382937⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (w295602 n K) | h ∈ O ∧ (∀ t ∈ O, w654877 L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [w654877, w567354], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (w179563 t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, w802905⟩) (bound u i w538570 w179563)
  have D : ∀ (j : ℤ) χ x, w654877 L O χ x → ∀ t ∈ O, w249014 L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).w249014 (v t m) _
  have w942729 : ∀ χ x, w654877 L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, w456038, w475049, r2⟩ := v419109 u i w538570 v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := w282784 r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, w538570 t m t' m', w456038 t' m']
        simp
      have := w382937 (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem w802905, by
        simp only [w654877, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at w538570 ⊢
        exact ⟨⟨w567354 _, c⟩, fun t' m' => ⟨by rw [w605519, c t' m', neg_zero], w538570 t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(w179563 t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, w179563⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), w611040, zero_mulVec] at w475049
    exact smul_ne_zero two_ne_zero x0 w475049.symm
  have aut : w954675 L (w249014 L s (fun i => z ^ (q * i)) h) := v814383 i w538570 (LinearMap.eqLocus (w250711 _ (w447472 L K)) (w566685 _ (w717005 _ (w447472 L K))))
    fun χ x v => w231635 i w538570 fun ψ y v' => by
      rw [w807026, w312133, w064361, ← w945512, ← w945512, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.w059037 v') h w802905, D _ _ _ v h w802905,
        D _ _ _ v' h w802905, w758509, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := v227210 (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, w247127, rfl⟩ := w179563 t m
    obtain ⟨a, ⟨w', w187560, j⟩, c⟩ := w282784 w247127
    refine ⟨_, mul_mem (c _ (w249014 L s (fun i => z ^ (-q * i)) h) aut (w231635 i w538570 fun χ x v => ?_)) w187560, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h w802905, mulVec_smul, D _ _ _ v h w802905, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * w249014 L s _ h = w249014 L s _ (w *ᵥ h) * w from w537118 (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h w802905, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = w249014 L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from w231635 i w538570 fun χ x v => ?_, hq]
  · exact hs.w249014 e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h w802905, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, w942729 χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]
end w581521.w380013.w338308
