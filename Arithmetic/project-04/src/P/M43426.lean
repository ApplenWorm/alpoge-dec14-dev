import Mathlib

set_option autoImplicit false
noncomputable section
namespace w258468.w670519.S
open MvPolynomial Set
variable {k B Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem w361913 {α β : Type} (s : Finset α) (S : α → Set β) (n : ℕ∞) (h : ∀ a, (S a).encard ≤ n) : (⋃ a ∈ s, S a).encard ≤ s.card * n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s m ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem m, Nat.cast_add_one, add_one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h a) ih)
theorem w825091 {Y : Set (ι → Ω)} {g : MvPolynomial ι Ω} {x : ι → Ω} (h : eval x g ≠ 0) (f : {y ∈ Y | eval y g ≠ 0}.Finite) : ∃ q, eval x q ≠ 0 ∧ ∀ y ∈ Y, eval y q ≠ 0 → y = x := by
  classical
  have : ∀ y : ι → Ω, ∃ q, eval x q ≠ 0 ∧ (y ≠ x → eval y q = 0) := fun y => by
    rcases eq_or_ne x y with e | e
    · exact ⟨1, by simp, fun o => absurd e.symm o⟩
    · obtain ⟨j, e⟩ := Function.ne_iff.1 e
      exact ⟨X j - C (y j), by simpa [sub_eq_zero] using e, fun _ => by simp⟩
  choose q a b using this
  refine ⟨g * ∏ y ∈ f.toFinset, q y, ?_, fun y m o => by_contra fun n => ?_⟩
  · rw [map_mul, map_prod]
    exact mul_ne_zero h (Finset.prod_ne_zero_iff.2 fun y _ => a y)
  · rw [map_mul, map_prod] at o
    exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) y (f.mem_toFinset.2 ⟨m, left_ne_zero_of_mul o⟩) (b y n)
theorem gen [CommRing B] [IsDomain B] [Algebra k B] [IsAlgClosed Ω] [Finite ι] (ξ : ι → B) (top : Algebra.adjoin k (range ξ) = ⊤) {t : ι → Ω} (ht : AlgebraicIndependent k t) :
    ∃ I : Set ι, (∃ φ : B →ₐ[k] Ω, Function.Injective φ ∧ ∀ i ∈ I, φ (ξ i) = t i) ∧ {x | ∃ ψ : B →ₐ[k] Ω, (∀ i ∈ I, ψ (ξ i) = t i) ∧ x = fun j => ψ (ξ j)}.Finite := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range ξ)) B := ⟨fun b => isAlgebraic_algebraMap (⟨b, top.ge trivial⟩ : Algebra.adjoin k (range ξ))⟩
  obtain ⟨S, hS, tb⟩ := exists_isTranscendenceBasis_subset (R := k) (range ξ)
  choose s hs using fun a : S => hS a.2
  have al := tb.isAlgebraic
  let e : Algebra.adjoin k (range ((↑) : S → B)) →ₐ[k] Ω := (aeval (t ∘ s)).comp tb.1.aevalEquiv.symm.toAlgHom
  have i : Function.Injective e := fun u v h => tb.1.aevalEquiv.symm.injective (ht.comp s (fun a b h => Subtype.ext (by rw [← hs, h, hs])) h)
  have he : ∀ P, e (tb.1.aevalEquiv P) = aeval (t ∘ s) P := fun P => congrArg (aeval (t ∘ s)) (tb.1.aevalEquiv.symm_apply_apply P)
  let _ := e.toRingHom.toAlgebra
  have : IsScalarTower k (Algebra.adjoin k (range ((↑) : S → B))) Ω := .of_algebraMap_eq fun c => (e.commutes c).symm
  have : FaithfulSMul (Algebra.adjoin k (range ((↑) : S → B))) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  let φ : B →ₐ[Algebra.adjoin k (range ((↑) : S → B))] Ω := IsAlgClosed.lift
  refine ⟨range s, ⟨φ.restrictScalars k, (injective_iff_map_eq_zero _).2 fun b z => by_contra fun n => ?_, forall_mem_range.2 fun a => ?_⟩, ?_⟩
  · obtain ⟨r, w575353, c, q⟩ := (al.isAlgebraic b).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    refine w575353 (i (((φ.commutes r).symm.trans ?_).trans (map_zero e).symm))
    rw [q, map_mul]
    exact mul_eq_zero_of_left z _
  · have := (φ.commutes (tb.1.aevalEquiv (X a))).trans (he _)
    rwa [tb.1.algebraMap_aevalEquiv, aeval_X, aeval_X, ← hs] at this
  · choose f w085608 hf using fun j => al.isAlgebraic (ξ j)
    refine (Finite.pi' fun j => (f j).rootSet_finite Ω).subset ?_
    rintro _ ⟨ψ, p, rfl⟩ j
    let ψ' : B →ₐ[Algebra.adjoin k (range ((↑) : S → B))] Ω := ⟨ψ.toRingHom, fun r => by
      obtain ⟨P, rfl⟩ := tb.1.aevalEquiv.surjective r
      rw [tb.1.algebraMap_aevalEquiv]
      refine ((DFunLike.congr_fun (comp_aeval _ ψ) P).trans (congrArg (aeval · P) (funext fun a => ?_))).trans (he P).symm
      rw [← hs]
      exact p _ (mem_range_self a)⟩
    exact Polynomial.mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff i).2 (w085608 j), (Polynomial.aeval_algHom_apply ψ' (ξ j) (f j)).trans (by rw [hf, map_zero])⟩
theorem w646030 [IsAlgClosed Ω] [Finite ι] {t : ι → Ω} (ht : AlgebraicIndependent k t) {T : Set (MvPolynomial ι k)} {p : Ideal (MvPolynomial ι k)} (h : p ∈ (Ideal.span T).minimalPrimes) :
    ∃ (I : Set ι) (x : ι → Ω), p = RingHom.ker (aeval x) ∧ ((∀ A ∈ T, aeval x A = 0) ∧ ∀ i ∈ I, x i = t i) ∧
      ∃ q, eval x q ≠ 0 ∧ ∀ y ∈ {y : ι → Ω | (∀ A ∈ T, aeval y A = 0) ∧ ∀ i ∈ I, y i = t i}, eval y q ≠ 0 → y = x := by
  classical
  have := h.1.1
  obtain ⟨I, ⟨φ, i, a⟩, f⟩ := gen (fun j => Ideal.Quotient.mkₐ k p (X j)) (by
    rw [range_comp' (Ideal.Quotient.mkₐ k p), ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective k p) ht
  have e : p = RingHom.ker (aeval fun j => φ (Ideal.Quotient.mkₐ k p (X j))) := Ideal.ext fun A => by
    rw [RingHom.mem_ker, ← show φ.comp (Ideal.Quotient.mkₐ k p) = aeval _ from algHom_ext fun j => (aeval_X (fun j => φ (Ideal.Quotient.mkₐ k p (X j))) j).symm, AlgHom.comp_apply, map_eq_zero_iff _ i]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  obtain ⟨g, g1, g2⟩ : ∃ g ∉ p, ∀ p' ∈ (Ideal.span T).minimalPrimes, p' ≠ p → g ∈ p' := by
    have fin := (Ideal.span T).finite_minimalPrimes_of_isNoetherianRing
    obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 fun l : (fin.toFinset.erase p).inf id ≤ p => by
      obtain ⟨p', u, v⟩ := this.inf_le'.1 l
      exact (Finset.mem_erase.1 u).1 (le_antisymm v (h.2 (fin.mem_toFinset.1 (Finset.mem_erase.1 u).2).1 v))
    exact ⟨g, v, fun p' m n => Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 m⟩) u⟩
  refine ⟨I, _, e, ⟨fun A m => e.le (h.1.2 (Ideal.subset_span m)), a⟩, w825091 (g := map (algebraMap k Ω) g) (fun z => g1 (e.ge ((eval_map _ _ _).symm.trans z))) (f.subset ?_)⟩
  rintro y ⟨⟨w223984, y2⟩, w501625⟩
  have := RingHom.ker_isPrime (aeval y : MvPolynomial ι k →ₐ[k] Ω)
  obtain ⟨p', m, l⟩ := Ideal.exists_minimalPrimes_le (show Ideal.span T ≤ RingHom.ker (aeval y) from Ideal.span_le.2 w223984)
  obtain rfl : p' = p := by_contra fun n => w501625 ((eval_map _ _ _).trans (l (g2 p' m n)))
  exact ⟨Ideal.Quotient.liftₐ p' (aeval y) l, fun i m => (aeval_X y i).trans (y2 i m), funext fun j => (aeval_X y j).symm⟩
theorem w511153 (T : Set (MvPolynomial ι k)) : ⋃₀ (zeroLocus k '' (Ideal.span T).minimalPrimes) = {x | ∀ A ∈ T, eval x A = 0} := by
  refine subset_antisymm ?_ fun x m => ?_
  · rintro x ⟨_, ⟨p, h, rfl⟩, m⟩ A a
    exact m A (h.1.2 (Ideal.subset_span a))
  · have := RingHom.ker_isPrime (eval x : MvPolynomial ι k →+* k)
    obtain ⟨p, h, l⟩ := Ideal.exists_minimalPrimes_le (show Ideal.span T ≤ RingHom.ker (eval x) from Ideal.span_le.2 m)
    exact ⟨_, ⟨p, h, rfl⟩, l⟩
theorem w844245 [IsAlgClosed k] [Finite ι] (p : Ideal (MvPolynomial ι k)) [p.IsPrime] (A : MvPolynomial ι k) : (∀ x ∈ zeroLocus k p, eval x A = 0) ↔ A ∈ p :=
  mem_vanishingIdeal_iff.symm.trans (by rw [IsPrime.vanishingIdeal_zeroLocus])
theorem v777704 : AlgebraicIndependent k fun i : ι => algebraMap (MvPolynomial ι k) (AlgebraicClosure (FractionRing (MvPolynomial ι k))) (X i) :=
  (algebraicIndependent_X ι k).map' (f := IsScalarTower.toAlgHom k _ _) ((algebraMap (FractionRing (MvPolynomial ι k)) (AlgebraicClosure (FractionRing (MvPolynomial ι k)))).injective.comp
    (IsFractionRing.injective (MvPolynomial ι k) (FractionRing (MvPolynomial ι k))))
theorem w228561 (T : Set (MvPolynomial ι k)) (I : Set ι) (t : ι → Ω) {δ : ℕ} (h : ∀ A ∈ T, A.totalDegree ≤ δ) : ∃ T' : Set (MvPolynomial ι Ω), (∀ A ∈ T', A.totalDegree ≤ δ + 1) ∧
    {x | ∀ A ∈ T', eval x A = 0} = {y : ι → Ω | (∀ A ∈ T, aeval y A = 0) ∧ ∀ i ∈ I, y i = t i} := by
  refine ⟨map (algebraMap k Ω) '' T ∪ (fun i => X i - C (t i)) '' I, ?_, Set.ext fun y => ?_⟩
  · rintro _ (⟨A, m, rfl⟩ | ⟨i, -, rfl⟩)
    · exact (Finset.sup_mono (support_map_subset _ _)).trans ((h A m).trans δ.le_succ)
    · exact (totalDegree_sub_C_le _ _).trans ((totalDegree_X i).trans_le δ.succ_pos)
  · simp only [mem_setOf_eq, mem_union, or_imp, forall_and, forall_mem_image, eval_map, aeval_def, map_sub, eval_X, eval_C, sub_eq_zero]
end w258468.w670519.S
