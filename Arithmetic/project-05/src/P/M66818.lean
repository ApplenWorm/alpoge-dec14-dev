module
public import P.M35996

@[expose] public section

namespace w387988.w430892.w023077
open MvPolynomial w439130.V.w618655

private noncomputable def v716576 (N : ℕ) (H : MvPolynomial Unit ℤ) : Fin (N + 1) → ℤ :=
  fun v => H.coeff (Finsupp.single () v)

private def box (N : ℕ) : Finset (Fin (N + 1) → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(2 ^ N : ℤ)) (2 ^ N)

private theorem w954931 {N : ℕ} {H : MvPolynomial Unit ℤ} (hH : v992012 N H) :
    v716576 N H ∈ box N := by
  refine Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 (abs_le.1 ?_)
  have : (H.coeff (Finsupp.single () (v : ℕ))).natAbs ≤ 2 ^ N := by
    by_cases ha : Finsupp.single () (v : ℕ) ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  rw [v716576, Int.abs_eq_natAbs]
  exact_mod_cast this

private theorem w839353 (N : ℕ) : Set.InjOn (v716576 N) {H | v992012 N H} := by
  have key : ∀ P : MvPolynomial Unit ℤ, v992012 N P → ∀ a ∈ P.support,
      ∃ v : Fin (N + 1), Finsupp.single () (v : ℕ) = a := fun P hP a ha =>
    ⟨⟨a (), Nat.lt_succ_of_le ((Finsupp.le_degree () a).trans ((le_totalDegree ha).trans hP.1))⟩,
      (Finsupp.unique_single a).symm⟩
  intro H hH H' w837062 h
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := key H hH a ha
    exact congrFun h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := key H' w837062 a ha'
    exact congrFun h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem v410400 (N : ℕ) : (box N).card = (2 ^ (N + 1) + 1) ^ (N + 1) := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  have h : (2 : ℤ) ^ N = ((2 ^ N : ℕ) : ℤ) := by push_cast; rfl
  rw [h, pow_succ]
  omega

private theorem v951357 {N : ℕ} {H : MvPolynomial Unit ℤ} (hH : v992012 N H) :
    (uniqueAlgEquiv ℤ Unit H).natDegree ≤ N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  have := (le_totalDegree (mem_support_iff.2 h)).trans hH.1
  simp at this
  omega

private noncomputable def v341367 (E : Type) [Field E] (H : MvPolynomial Unit ℤ) : Polynomial E :=
  (uniqueAlgEquiv ℤ Unit H).map (algebraMap ℤ E)

private theorem v601609 {E : Type} [Field E] (H : MvPolynomial Unit ℤ) (t : E) :
    aeval (fun _ : Unit => t) H = (v341367 E H).eval t := by
  rw [v341367, Polynomial.eval_map, eval₂_const_uniqueAlgEquiv, aeval_def]

private theorem w372460 {E : Type} [Field E] [CharZero E] (H : MvPolynomial Unit ℤ) :
    v341367 E H = 0 ↔ H = 0 := by
  rw [v341367, Polynomial.map_eq_zero_iff (RingHom.injective_int _),
    map_eq_zero_iff _ (uniqueAlgEquiv ℤ Unit).injective]

private theorem v708517 {G : ℕ → ℕ} (hG : w767388 G) (N : ℕ) :
    (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ G^[2] N := by
  have h1 : (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ 2 ^ ((N + 2) ^ 2) := by
    calc (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ (2 ^ (N + 2)) ^ (N + 1) * 2 ^ (N + 2) := by
          gcongr
          · have := Nat.one_le_two_pow (n := N + 1)
            rw [pow_succ 2 (N + 1)]
            omega
          · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ ((N + 2) ^ 2) := by
          rw [← pow_mul, ← pow_add]
          ring_nf
  have h2 : (N + 2) ^ 2 ≤ G^[1] N :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 N)
  exact h1.trans (hG.w089393 h2)

theorem w919866 {G : ℕ → ℕ} (hG : w767388 G) (N : ℕ) (E : Type) [Field E]
    [CharZero E] :
    ∃ V : Finset E, V.card ≤ G^[2] N ∧ ∀ t, t ∈ V ↔ w536890 N fun _ : Unit => t := by
  classical
  have hfin : {H : MvPolynomial Unit ℤ | v992012 N H}.Finite :=
    Set.Finite.of_injOn (f := v716576 N) (t := ↑(box N)) (fun _ hH => w954931 hH)
      (w839353 N) (box N).finite_toSet
  have hcard : hfin.toFinset.card ≤ (2 ^ (N + 1) + 1) ^ (N + 1) := v410400 N ▸
    Finset.card_le_card_of_injOn (v716576 N) (fun _ hH => w954931 (hfin.mem_toFinset.1 hH))
      fun _ hH _ w837062 h => w839353 N (hfin.mem_toFinset.1 hH) (hfin.mem_toFinset.1 w837062) h
  refine ⟨hfin.toFinset.biUnion fun H => (v341367 E H).roots.toFinset, ?_, fun t => ?_⟩
  · calc _ ≤ ∑ H ∈ hfin.toFinset, (v341367 E H).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ hfin.toFinset, N := Finset.sum_le_sum fun H hH =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (v951357 (hfin.mem_toFinset.1 hH))))
      _ = hfin.toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 ^ (N + 1) + 1) ^ (N + 1) * N := Nat.mul_le_mul_right _ hcard
      _ ≤ G^[2] N := v708517 hG N
  · simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, w372460,
      Polynomial.IsRoot.def, ← v601609]
    exact ⟨fun ⟨H, hH, w713276, ht⟩ => ⟨H, w713276, hH, ht⟩, fun ⟨H, w713276, hH, ht⟩ => ⟨H, hH, w713276, ht⟩⟩

end w387988.w430892.w023077
