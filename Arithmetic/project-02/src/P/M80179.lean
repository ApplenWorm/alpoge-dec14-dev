import P.M33554
noncomputable section
namespace w439130.w618655
namespace w466374
open V.w052580 w824234 Encodable

theorem w926605 {R : Type} (a : R) (x : ℕ → R) : v189870 a x 0 = a := rfl
theorem w153743 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : v189870 a x (k + 1) = x k := rfl

theorem w107883 {R : Type} [CommRing R] (y : ℕ → R) (m : Bool × List ℕ) (p : v107705) :
    v107705.val y (m :: p) = (if m.1 then -1 else 1) * (m.2.map y).prod + v107705.val y p := by
  simp only [v107705.val, List.map_cons, List.sum_cons]

theorem w820787 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R) (p : v107705) :
    f (v107705.val y p) = v107705.val (f ∘ y) p := by
  induction p with
  | nil => simp [v107705.val]
  | cons m p ih =>
    rw [w107883, w107883, map_add, ih, map_mul, map_list_prod, List.map_map]
    congr 2
    split_ifs <;> simp

theorem w061408 (p : v107705) (y : ℕ → Polynomial ℂ) (hy : ∀ i, (y i).natDegree ≤ 1) (B : ℕ)
    (hB : ∀ m ∈ p, m.2.length ≤ B) : (v107705.val y p).natDegree ≤ B := by
  induction p with
  | nil => simp [v107705.val]
  | cons m p ih =>
    rw [w107883]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')))
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : ((if m.1 then -1 else 1 : Polynomial ℂ)).natDegree = 0 := by split_ifs <;> simp
    rw [h1, zero_add]
    refine (Polynomial.natDegree_list_prod_le _).trans ?_
    have := List.sum_le_length_nsmul ((m.2.map y).map Polynomial.natDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      exact hy i)
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    exact this.trans (hB m List.mem_cons_self)

theorem w600743 (S : w064238) (p : v107705) (x : ℕ → ℂ) (h : ∃ t, p.val (v189870 t x) ≠ 0) :
    {t | p.val (v189870 t x) = 0}.Finite ∧ {t | p.val (v189870 t x) = 0}.ncard ≤ encode p := by
  let P : Polynomial ℂ := v107705.val (v189870 Polynomial.X fun k => Polynomial.C (x k)) p
  have heval : ∀ t, P.eval t = v107705.val (v189870 t x) p := by
    intro t
    have := w820787 (Polynomial.evalRingHom t) (v189870 Polynomial.X fun k => Polynomial.C (x k)) p
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    funext i
    cases i <;> simp [w926605, w153743]
  have hP : P ≠ 0 := by
    rintro hP
    obtain ⟨t, ht⟩ := h
    exact ht (by rw [← heval, hP, Polynomial.eval_zero])
  have w795580 : P.natDegree ≤ encode p := w061408 p _ (fun i => by
      cases i
      · exact Polynomial.natDegree_X_le
      · simp [w153743]) _ fun m hm => ((S.code p).2 m hm).1
  have hsub : {t | v107705.val (v189870 t x) p = 0} ⊆ ↑P.roots.toFinset := fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht
    simp [Polynomial.mem_roots hP, heval, ht]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans w795580)

theorem w244786 (S : w064238) {E : List v107705} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    v922859 E x ↔ v922859 E x' :=
  ⟨S.w305471 E x x' h, S.w305471 E x' x fun i hi => (h i hi).symm⟩

end w466374
end w439130.w618655
