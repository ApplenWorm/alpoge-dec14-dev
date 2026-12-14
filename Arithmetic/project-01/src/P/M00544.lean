import P.M93738
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.K
open MvPolynomial Module Set
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem w754562 {q : σ → MvPolynomial ι k} (hq : ∀ a, (q a).totalDegree ≤ T) (χ : MvPolynomial σ k) :
    (aeval q χ).totalDegree ≤ χ.totalDegree * T := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hq a))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)
omit [Fintype ι] in
theorem w559971 [IsAlgClosed Ω] {y' : σ → Ω'} {y : σ → Ω} (h : w001567 k y' ≤ w001567 k y) : ∃ (O : ValuationSubring Ω') (r : Ω' → Ω),
    Over k O ∧ w955610.w803503.w540751 k O r ∧ ∀ a, y' a ∈ O ∧ r (y' a) = y a := by
  classical
  let φ := (aeval y' : MvPolynomial σ k →ₐ[k] Ω').toRingHom
  obtain ⟨ξ, hξ⟩ : ∃ ξ : φ.range →+* Ω, ∀ P, ξ (φ.rangeRestrict P) = aeval y P :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨(aeval y : _ →ₐ[k] Ω).toRingHom, fun P hP =>
      h (w780236.2 (congrArg Subtype.val (RingHom.mem_ker.1 hP)))⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  obtain ⟨O, hle, ρ, h1, h2⟩ := w955610.w593874 φ.range ξ
  have e : ∀ (P : MvPolynomial σ k) {a} (_ : aeval y' P = a), ∃ ha : a ∈ O, ρ ⟨a, ha⟩ = aeval y P := by
    rintro P _ rfl
    exact ⟨hle ⟨P, rfl⟩, (h1 (φ.rangeRestrict P)).trans (hξ P)⟩
  exact ⟨O, fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun c => (e _ (aeval_C _ c)).1, w955610.w803503.w692192 _ ρ
    (fun c => (e _ (aeval_C _ c)).2.trans (aeval_C _ c)) h2 fun a ha => dif_pos ha, fun a => ⟨(e _ (aeval_X _ a)).1,
      (dif_pos (e _ (aeval_X _ a)).1).trans ((e _ (aeval_X _ a)).2.trans (aeval_X _ a))⟩⟩
theorem v036057 [CharZero k] [IsAlgClosed Ω] (hT : 2 ≤ T) (hS : w943908 S T) {z' : ι → Ω'} (hz : Top S z') {z : ι → Ω}
    (hn : ¬ w001567 k z' ≤ w001567 k z) : ∃ r ∈ w001567 k z', r ∉ w001567 k z ∧ r.totalDegree ≤ T ^ (2 * Fintype.card ι) := by
  obtain ⟨I, -, w674330, w399631⟩ := v059528 (k := k) z' (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, hc⟩ := w265628 (k := k) ((fun i : I => z' i) ∘ (Fintype.equivFin I).symm) z' fun i => by
    rw [w851393, (Equiv.surjective _).range_comp]; exact w399631 i
  obtain ⟨lin, l1, w079641, w166225⟩ : ∃ lin : (ι → k) → MvPolynomial ι k, (∀ c, (lin c).totalDegree ≤ 1) ∧
      (∀ c (x : ι → Ω), aeval x (lin c) = ∑ i, c i • x i) ∧ ∀ c, ∑ i, c i • z' i = aeval z' (lin c) :=
    ⟨fun c => ∑ i, c i • X i, fun c => totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le,
      fun c x => by simp, fun c => by simp⟩
  simp only [w166225] at hc
  have int : ∀ i, IsIntegral (Algebra.adjoin k (range fun a => aeval z' (lin (c a)))) (z' i) := fun i => w676468 hc
    (isIntegral_algebraMap (x := (⟨z' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range z'))))
  have w542239 : AlgebraicIndependent k fun a => aeval z' (lin (c a)) := w390991.2 ((Nat.cast_le.2 (Fintype.card_fin _).le).trans
    ((w390991.1 w674330).trans (w768924 (t := fun a => aeval z' (lin (c a))) fun i => (int i.1).isAlgebraic)))
  obtain ⟨d, hd⟩ := w955610.D.w611696 (k := k) _ ((finite_of_encard_le_coe (w955610.D.w933537 z' (fun a => lin (c a)) (v666667 w542239)
    int Ω fun a => aeval z (lin (c a)))).insert z)
  obtain ⟨Y, w253539, w223984, y2⟩ : ∃ Y : Option (Fin (Fintype.card I)) → MvPolynomial ι k, (∀ o, (Y o).totalDegree ≤ 1) ∧ Y none = lin d ∧
    ∀ a, lin (c a) = Y (some a) := ⟨fun o => lin (o.elim d c), fun _ => l1 _, rfl, fun _ => rfl⟩
  simp only [y2] at hc w542239 hd
  obtain ⟨R, -, r2, w080042⟩ := w869395 (by omega) hS Y (fun o => (w253539 o).trans (by omega)) hz w542239 fun i => by
    simp only [← y2]; exact (int i).isAlgebraic
  refine ⟨aeval Y R, w780236.2 ((comp_aeval_apply Y (aeval z') R).trans ((w080042 R).2 dvd_rfl)), fun h => hn ?_,
    (w754562 w253539 R).trans ((mul_one _).trans_le (r2.trans (v049081 hT _)))⟩
  obtain ⟨O, r, o, hr, e⟩ := w559971 (k := k) (y' := fun o => aeval z' (Y o)) (y := fun o => aeval z (Y o)) fun P hP =>
    Ideal.mem_of_dvd _ ((w080042 P).1 (w780236.1 hP)) (w780236.2 ((comp_aeval_apply Y (aeval z) R).symm.trans (w780236.1 h)))
  have ev := hr.aeval o (w646885 (hc O o) fun a => (e (some a)).1)
  have le : w001567 k z' ≤ w001567 k (r ∘ z') := fun P hP =>
    w780236.2 (by rw [ev, w780236.1 hP, ← map_zero (aeval (R := k) z'), ← ev, map_zero])
  have e0 := (ev (Y none)).trans (e none).2
  rw [w223984, w079641, w079641] at e0
  rwa [hd (Or.inr ⟨le, fun a => (ev (Y (some a))).trans (e (some a)).2⟩) (Or.inl rfl) e0] at le
theorem w337462 : w979360 := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, w624511, w886459⟩ := w034299 (v013735.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := w955610.D.v779970 hQ.1.1
    rw [← w955610.w803503.w879837 (IsScalarTower.toAlgHom w687479 Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact v036057 hT hS (v013735.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt w780236.2 w624511,
    fun a ha h => w886459 _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt w780236.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (w052834 hT hS s s1)⟩

end
end w901613.K
