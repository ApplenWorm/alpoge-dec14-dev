import P.M16985
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425
open w955610 (v343061)
variable {κ : Type} [Field κ]

theorem w148462 {S : Type} [CommRing S] [IsDomain S] [DecompositionMonoid S] {H : Fin 4 → S} (H0 : ∀ i, H i ≠ 0)
    (H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j)) (H2 : ∀ i, ¬ IsUnit (H i)) {s t : ℕ} (α β : Fin 3 → ℕ)
    (d : H 0 ^ s * ∏ i : Fin 3, H i.succ ^ α i ∣ H 0 ^ t * ∏ i : Fin 3, H i.succ ^ β i) (i : Fin 3) : α i ≤ β i := by
  have h : H i.succ ^ α i ∣ H 0 ^ t * ∏ i : Fin 3, H i.succ ^ β i :=
    ((Finset.dvd_prod_of_mem (fun i : Fin 3 => H i.succ ^ α i) (Finset.mem_univ i)).mul_left _).trans d
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  have c1 : IsRelPrime (H i.succ ^ α i) (H 0 ^ t) := (H1 _ _ i.succ_ne_zero).pow
  have c2 : IsRelPrime (H i.succ ^ α i) (∏ j ∈ Finset.univ.erase i, H j.succ ^ β j) := IsRelPrime.prod_right fun j hj =>
    (H1 _ _ ((Fin.succ_injective _).ne (Finset.ne_of_mem_erase hj).symm)).pow
  exact (pow_dvd_pow_iff (H0 _) (H2 _)).1 (c2.dvd_of_dvd_mul_right (c1.dvd_of_dvd_mul_left h))
theorem w264429 {S : Type} [CommMonoid S] {H : Fin 4 → S} {G : S} (hG : ∀ i, H i ∣ G) (s : ℕ) (α : Fin 3 → ℕ) :
    H 0 ^ s * ∏ i : Fin 3, H i.succ ^ α i ∣ G ^ (s + ∑ i, α i) := by
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hG 0) _) (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (hG i.succ) _)

variable {f : v838904 κ 2} {T : Set (w704041 κ 2)} {O : IntermediateField κ (w196953 κ)}
theorem w923793 (w942729 : w179820 f T O) {ι : Type} [Fintype ι] {m : ℕ} {v : ι → w704041 κ 2} (dep : ¬ LinearIndependent κ v)
    (hom : ∀ α, (v α).IsHomogeneous m) (v0 : ∀ α, v α ≠ 0) (v1 : ∀ α β, v α ∣ v β → v β ∣ v α → α = β)
    (v2 : ∀ α A, A ∣ v α → A ∈ T) :
    ∃ A B : w704041 κ 2, A.IsHomogeneous m ∧ B.IsHomogeneous m ∧ B ≠ 0 ∧ v099498 A B ∈ O ∧ ∀ a : κ, A ≠ C a * B := by
  obtain ⟨r, e, c, s1, s2⟩ := w520682 dep
  have as : ∀ (c : κˣ) (A : w704041 κ 2), Associated (c • A) A := fun c A => by
    rw [Units.smul_def, smul_eq_C_mul]; exact associated_unit_mul_left _ _ (c.isUnit.map C)
  have n0 : ∀ i, c i • v (e i) ≠ 0 := fun i => (as _ _).ne_zero_iff.2 (v0 _)
  rcases r with _ | r
  · exact absurd ((Fin.sum_univ_one fun i => c i • v (e i)).symm.trans s1) (n0 0)
  have hm : ∀ i, (c i • v (e i)).IsHomogeneous m := fun i => (homogeneousSubmodule _ κ m).smul_mem (c i).1 (hom (e i))
  refine ⟨_, _, hm 1, hm 0, n0 0, w942729.w221899 (r + 1) m (fun i => c i • v (e i)) (fun i => ⟨v2 _ _ (as _ _).dvd, n0 i, hm i⟩) s1 s2 1,
    fun a z => ?_⟩
  have a0 : a ≠ 0 := fun a0 => n0 1 (z.trans (by rw [a0, C_0, zero_mul]))
  have : Associated (v (e 1)) (v (e 0)) := (as (c 1) _).symm.trans ((Associated.of_eq z).trans
    ((associated_unit_mul_left _ _ (a0.isUnit.map C)).trans (as _ _)))
  exact Fin.zero_ne_one (e.injective (v1 _ _ this.symm.dvd this.dvd))
theorem w136836 (w942729 : w179820 f T O) {m : ℕ} {H : Fin 4 → w704041 κ 2} (hh : ∀ i, (H i).IsHomogeneous m) (H0 : ∀ i, H i ≠ 0)
    (H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j)) (H2 : ∀ i, ¬ IsUnit (H i)) {G : w704041 κ 2} (hG : ∀ i, H i ∣ G)
    (hT : ∀ A n, A ∣ G ^ n → A ∈ T) :
    ∃ (m : ℕ) (A B : w704041 κ 2), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧ B ≠ 0 ∧ v099498 A B ∈ O ∧ ∀ a : κ, A ≠ C a * B := by
  obtain ⟨n, dep, hom⟩ := w946084 H hh
  refine ⟨_, w923793 w942729 dep hom (fun α => ?_) (fun α β d d' => funext fun i => Fin.ext ?_) fun α A d => ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (H0 _)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (H0 _))
  · exact le_antisymm (w148462 H0 H1 H2 (fun i => (α i : ℕ)) (fun i => (β i : ℕ)) d i)
      (w148462 H0 H1 H2 (fun i => (β i : ℕ)) (fun i => (α i : ℕ)) d' i)
  · exact hT A _ (d.trans (w264429 hG _ fun i => (α i : ℕ)))

end w901613.w546555
