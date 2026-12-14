import P.M16746
import P.M93769
import P.M69354
set_option autoImplicit false

namespace w258468.w069090.Y
open MvPolynomial Set w258468.W w258468.w838288.W
theorem w789778 {σ : Type} {g : ℕ} (o : 2 ≤ g) (i j : σ) : w756626.v071449 g (X i - X j : MvPolynomial σ E291425.w687479) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => ?_⟩
  rw [coeff_sub, coeff_X', coeff_X']
  split_ifs
  · simpa using w756626.w845910 (g := g) (by omega)
  · simpa using w756626.w649945 o
  · simpa using w756626.w431187 (q := -1) (g := g) (by simp; omega)
  · simpa using w756626.w845910 (g := g) (by omega)
theorem w314679 (w296653 : w756626.w126738) (w271994 : w756626.w955294) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (u : Uncountable k) {N M σ : ℕ} (l : N ≤ σ) (l' : M ≤ σ) (o : 0 < σ) (π : Fin M → Fin N) {X : Set (Fin N → k)}
    (c : w803620.v893965.v468098 σ X) : w803620.v893965.v468098 (w756626.U 9 (w756626.U 9 (v115716 σ))) (v510590 (· ∘ π) X) := by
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
  have w682313 := Nat.le_mul_self σ
  have w976103 := w756626.w187501 9 (v115716 σ)
  have cd : Fintype.card (Fin n × (Fin N → Fin (σ + 1))) + M + N + 1 ≤ v115716 σ ∧ 2 ≤ v115716 σ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold v115716
    omega
  have h := (w271994 k (Fin M) (Fin n × (Fin N → Fin (σ + 1))) (w756626.U 9 (v115716 σ)) (by rw [Fintype.card_fin]; omega) inferInstance).1
    {w | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom E291425.w687479) (w317477 N σ i)) = 0) ∧ ∀ j, z (π j) = w (.inr j)} (fun q => a q.1 q.2) u fun w w' s ⟨z, h, h'⟩ => by
      obtain ⟨z', t⟩ := (w296653 k _ (Fin N) (v115716 σ) (by rw [Fintype.card_sum, Fintype.card_fin M, Fintype.card_fin N]; omega) inferInstance).1 k w w' z s
      refine ⟨z', fun i => ?_, fun j => by simpa [sub_eq_zero] using (t _ (w789778 cd.2 (.inr (π j)) (.inl (.inr j)))).1 (by simp [h' j])⟩
      have v := t _ ((w603763 i).w876644 (by omega) (Sum.inl_injective.sumMap Function.injective_id))
      rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at v
      exact v.1 (h i)
  have e : {y | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) y ∈ {w : _ ⊕ Fin M → k | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom E291425.w687479) (w317477 N σ i)) = 0) ∧
      ∀ j, z (π j) = w (.inr j)}} = (· ∘ π) '' X :=
    Set.ext fun y => exists_congr fun x => and_congr ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (w674759 i))⟩ funext_iff.symm
  rw [e] at h
  refine ⟨{P ∈ vanishingIdeal k ((· ∘ π) '' X) | P.totalDegree ≤ _}, fun _ r => r.2, Eq.trans (Set.ext fun y => forall_congr' fun P => imp_congr_left ?_)
    ((congrArg (zeroLocus k) (h.2 _ (.inl rfl)).1).trans (zeroLocus_span _))⟩
  exact (mem_vanishingIdeal_iff.trans forall_mem_image).symm
theorem w924562 (w296653 : w756626.w126738) (w641148 : w756626.w710439) (w271994 : w756626.w955294) : w258468.Y.w472418 := by
  refine ⟨fun s => w756626.U 9 (w756626.U 9 (v115716 (s + s + 1))), fun s => (w488775.v987712 (w847157 9 _) (w488775.v987712 (w813017 _) (w488775.v639272 (j := 1) (.add .v570375 .v570375)))).mono, fun s k _ _ _ N l X c => ?_⟩
  obtain ⟨K, _, _, _, u⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K), Uncountable K := let ⟨K, a, b, e, _, _, u, _⟩ := w641148 k k; ⟨K, a, b, e, u⟩
  have := w803620.w684624 k K
  have m := w756626.w187501 9 (w756626.U 9 (v115716 (s + s + 1)))
  exact ⟨w037300 (K := K) c fun Y y => (w534536 w271994 u (by omega) (w934679 y (by omega))).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 m), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, w934679 (p.2.2 Z z).2 m⟩⟩,
    fun M l' f => proj (K := K) c f fun Y y => w314679 w296653 w271994 u (by omega) (by omega) (by omega) _ (w934679 y (by omega))⟩
end w258468.w069090.Y
