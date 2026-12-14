import P.M90400
import P.M24717
import P.M61875
import P.M99259
import P.M05921
set_option autoImplicit false

noncomputable section
namespace w258468.w838288.W
open MvPolynomial Set w258468.W
variable {k : Type} [Field k] {N σ : ℕ}

theorem v010477 {A : MvPolynomial (Fin N) k} (h : A.totalDegree ≤ σ) : ∃ c : (Fin N → Fin (σ + 1)) → k, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  classical
  let e : (Fin N → Fin (σ + 1)) → Fin N →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

def w317477 (N σ : ℕ) {ι : Type} (i : ι) : MvPolynomial (ι × (Fin N → Fin (σ + 1)) ⊕ Fin N) ℤ :=
  ∑ w : Fin N → Fin (σ + 1), monomial (Finsupp.single (.inl (i, w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1
theorem w546453 {ι : Type} (i : ι) : w317477 N σ i = ∑ w : Fin N → Fin (σ + 1), X (.inl (i, w)) * ∏ j, X (.inr j) ^ (w j : ℕ) :=
  Finset.sum_congr rfl fun w _ => by
    rw [monomial_single_add, pow_one, monomial_sum_one]
    simp only [X_pow_eq_monomial]
theorem w731898 {ι : Type} (i : ι) : (w317477 N σ i).totalDegree ≤ 1 + N * σ := by
  rw [w546453]
  refine totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans (add_le_add (totalDegree_X _).le ((totalDegree_finset_prod _ _).trans ?_))
  exact (Finset.sum_le_card_nsmul _ _ σ fun j _ => (totalDegree_X_pow _ _).trans_le (w j).is_le).trans (by simp)
theorem w075628 {ι : Type} (i : ι) (m) : ((w317477 N σ i).coeff m).natAbs ≤ (σ + 1) ^ N := by
  classical
  rw [w317477, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp))
  rw [coeff_monomial]
  split_ifs <;> simp

theorem comp [IsAlgClosed k] {T : Set (MvPolynomial (Fin N) k)} {X : Set (Fin N → k)} (hX : X = {x | ∀ A ∈ T, eval x A = 0}) {B : ℕ}
    (h1 : (vanishingIdeal k X).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, q = Ideal.span {P ∈ q | P.totalDegree ≤ B}) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ w803620.v893965.v468098 B Z := by
  have f := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal k X)
  have s : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, zeroLocus k q ⊆ X := fun q m x p => hX.ge fun A a => p A (m.1.2 fun y r => hX.le r A a)
  refine ⟨zeroLocus k '' (vanishingIdeal k X).minimalPrimes, (encard_image_le _ _).trans (f.cast_ncard_eq.ge.trans (Nat.cast_le.2 h1)),
    (sUnion_subset (forall_mem_image.2 s)).antisymm fun x m => ?_, forall_mem_image.2 fun q m => ?_⟩
  · obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := k) (singleton_subset_iff.2 m))
    exact ⟨_, ⟨q, a, rfl⟩, fun p r => b r x rfl⟩
  have p := m.1.1
  have e := IsPrime.vanishingIdeal_zeroLocus (K := k) q
  refine ⟨⟨⟨q, Set.ext fun x => ⟨fun r => ⟨s q m r, r⟩, fun r => r.2⟩⟩, nonempty_iff_ne_empty.2 fun z => p.ne_top ?_, fun A A' r =>
    (p.mem_or_mem (e.le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩, {P ∈ q | P.totalDegree ≤ B}, fun _ r => r.2, ?_⟩
  · rw [← e, z, vanishingIdeal_empty]
  · exact (congrArg (zeroLocus k) (h2 q m)).trans (zeroLocus_span _)

def v115716 (σ : ℕ) : ℕ := (σ + 1) ^ σ * (σ + 1) ^ σ + σ * σ + σ + 1
theorem v865427 (y : ℕ) : w930540.A 3 y ≤ w199358 7 (20 + 1) y :=
  ((w930540.w061560.v044035 3 y).trans (ack_mono_right 7 (((w930540.w061560.v957874 y).trans_eq (w126979 (k := 3) (j := 20)).symm).trans (w235323 (by omega) le_rfl le_rfl)))).trans_eq w602167.symm
theorem w847157 (i g : ℕ) : w756626.U i g ≤ w199358 7 ((20 + 1) * i) g := by
  unfold w756626.U
  exact w488775.v549216 (fun i => (w930540.A 3)^[i] g) (fun i => (Function.iterate_succ_apply' _ i g).trans_le (v865427 _)) i
theorem w813017 (σ : ℕ) : w756626.U 9 (v115716 σ) ≤ E (100 ^ 2) σ := by
  have m : w488775 7 2 σ ((σ + 1) ^ σ) := .pow (.v639272 .v570375) .v570375
  have g : w488775 7 6 σ (v115716 σ) := .v639272 (.add (.add (.mul m m) (.mul .v570375 .v570375)) .v570375)
  exact (w488775.v987712 (w847157 9 _) g).mono

theorem w534536 (w271994 : w756626.w955294) [IsAlgClosed k] [CharZero k] (u : Uncountable k) (l : N ≤ σ) {X : Set (Fin N → k)} (c : w803620.v893965.v468098 σ X) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ w756626.U 9 (v115716 σ) ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ w803620.v893965.v468098 (w756626.U 9 (v115716 σ)) Z := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, w674759, hg⟩ := w258468.w144492.w312980 T d
  choose a ha using fun i => v010477 (d _ (w674759 i))
  have : Algebra.IsAlgebraic ℚ E291425.w687479 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra E291425.w687479 k := (IsAlgClosed.lift (R := ℚ) (S := E291425.w687479) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have w042049 := Nat.le_mul_self ((σ + 1) ^ σ)
  have w182631 := Nat.mul_le_mul_right σ l
  have w603763 : ∀ i : Fin n, w756626.v071449 (v115716 σ) (map (Int.castRingHom E291425.w687479) (w317477 N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((w731898 i).trans (by unfold v115716; omega)), fun m => by
      rw [coeff_map]
      exact w756626.w431187 ((w075628 i m).trans_lt (by unfold v115716; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom E291425.w687479) (w317477 N σ i)) = eval x (g i) := fun i x => by
    rw [ha, w546453]
    simp
  have h := (w271994 k (Fin N) (Fin n × (Fin N → Fin (σ + 1))) (v115716 σ) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold v115716
    omega) inferInstance).1 {z | ∀ i, aeval z (map (Int.castRingHom E291425.w687479) (w317477 N σ i)) = 0} (fun q => a q.1 q.2) u fun z z' s h i => (s _ (w603763 i)).1 (h i)
  have e : {x | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x ∈ {z | ∀ i, aeval z (map (Int.castRingHom E291425.w687479) (w317477 N σ i)) = 0}} = X :=
    Set.ext fun x => ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (w674759 i))⟩
  rw [e] at h
  exact comp hX h.1 fun q m => (h.2 q (.inr m)).1

end w258468.w838288.W
