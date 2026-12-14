import P.M19671

set_option autoImplicit false
noncomputable section
namespace w258468.w078525
open MvPolynomial Set

section
variable {k : Type} [Field k]
theorem w724553 {ι : Type} (Z : Set (ι → k)) (ne : Z.Nonempty) (h : ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) → (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ι → L), ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ Z, eval x P = 0 := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial ι k), ∀ P, P ∈ I ↔ ∀ x ∈ Z, eval x P = 0 := ⟨⨅ x ∈ Z, RingHom.ker (eval x), fun P => by simp⟩
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one I).2 fun m => ne.elim fun x z => one_ne_zero ((map_one (eval x)).symm.trans ((hI 1).1 m x z)),
    fun {A B} m => (h A B ((hI _).1 m)).imp (hI A).2 (hI B).2⟩
  refine ⟨I.ResidueField, inferInstance, inferInstance, fun i => algebraMap (MvPolynomial ι k) _ (X i), fun P => ?_⟩
  rw [← hI, ← Ideal.algebraMap_residueField_eq_zero, show aeval (fun i => algebraMap (MvPolynomial ι k) I.ResidueField (X i)) = IsScalarTower.toAlgHom k (MvPolynomial ι k) I.ResidueField from
    algHom_ext fun i => aeval_X _ i]
  rfl
theorem w271801 {L : Type} [CommRing L] [Algebra k L] {n : ℕ} (x : L) (y : Fin n → L) (A : MvPolynomial (Fin (n + 1)) k) :
    (finSuccEquiv k n A).eval₂ (aeval y : MvPolynomial (Fin n) k →ₐ[k] L).toRingHom x = aeval (Fin.cons x y : Fin (n + 1) → L) A := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add _ _ a b => rw [map_add, map_add, Polynomial.eval₂_add, a, b]
  | mul_X _ i a =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, a]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
theorem w025910 {L : Type} [Field L] [Algebra k L] {n c : ℕ} {y : Fin n → L} (hy : AlgebraicIndependent k y) {x : L} (hx : IsIntegral (Algebra.adjoin k (range y)) x)
    (rel : ¬ AlgebraicIndependent k (Fin.cons x y : Fin (n + 1) → L) → ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c ∧ aeval (Fin.cons x y : Fin (n + 1) → L) A = 0) :
    ∃ (M : MvPolynomial (Fin (n + 1)) k) (T : Finset k), T.card ≤ c ∧ aeval (Fin.cons x y : Fin (n + 1) → L) M = 0 ∧ ∀ a : k, aeval (Fin.cons a 0 : Fin (n + 1) → k) M = 0 → a ∈ T := by
  classical
  let : Algebra (MvPolynomial (Fin n) k) L := (aeval y : MvPolynomial (Fin n) k →ₐ[k] L).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin n) k) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hy
  have i : IsIntegral (MvPolynomial (Fin n) k) x := hx.map_of_comp_eq hy.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id L) (RingHom.ext fun r =>
    (hy.algebraMap_aevalEquiv _).symm.trans (congrArg _ (hy.aevalEquiv.apply_symm_apply r)))
  obtain ⟨M, hM⟩ := (finSuccEquiv k n).surjective (minpoly (MvPolynomial (Fin n) k) x)
  have e : aeval (Fin.cons x y : Fin (n + 1) → L) M = 0 := by rw [← w271801, hM]; exact minpoly.aeval (MvPolynomial (Fin n) k) x
  obtain ⟨A, w160042, d, z⟩ := rel fun h => minpoly.ne_zero i (by rw [← hM, h (e.trans (map_zero _).symm), map_zero])
  have l := Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd i ((w271801 x y A).trans z)) ((map_ne_zero_iff _ (finSuccEquiv k n).injective).2 w160042)
  refine ⟨M, ((minpoly (MvPolynomial (Fin n) k) x).map (aeval (0 : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom).roots.toFinset, ?_, e, fun a h => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (l.trans
      ((natDegree_finSuccEquiv A).trans_le ((degreeOf_le_totalDegree A 0).trans d)))))
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← hM, w271801, h]
theorem v892529 {L : Type} [Field L] [Algebra k L] {N n c : ℕ} {ξ : Fin N → L} (a : Fin n → Fin N → k) (hy : AlgebraicIndependent k fun i => ∑ j, a i j • ξ j)
    (hx : ∀ l, IsIntegral (Algebra.adjoin k (range fun i => ∑ j, a i j • ξ j)) (ξ l))
    (rel : ∀ w : Fin (n + 1) → L, (∀ i, w i ∈ Submodule.span k (range ξ)) → ¬ AlgebraicIndependent k w → ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c ∧ aeval w A = 0) :
    ∃ S : Finset (Fin N → k), S.card ≤ c ^ N ∧ ∀ s : Fin N → k, (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 → aeval s P = 0) → (∀ i, ∑ j, a i j * s j = 0) → s ∈ S := by
  choose M T cd e h using fun l => w025910 hy (hx l) (rel _ (Fin.cases (Submodule.subset_span ⟨l, rfl⟩) fun i =>
    (Submodule.mem_span_range_iff_exists_fun k).2 ⟨a i, rfl⟩))
  refine ⟨Fintype.piFinset T, ?_, fun s z w => Fintype.mem_piFinset.2 fun l => h l _ ?_⟩
  · rw [Fintype.card_piFinset]
    exact (Finset.prod_le_pow_card _ _ c fun l _ => cd l).trans_eq (by rw [Finset.card_fin])
  have := z (aeval (Fin.cons (X l) fun i => ∑ j, a i j • X j : Fin (n + 1) → MvPolynomial (Fin N) k) (M l)) (by
    rw [comp_aeval_apply, ← e l]
    exact congrArg (aeval · (M l)) (funext (Fin.cases (by simp) fun i => by simp)))
  rw [comp_aeval_apply] at this
  exact (congrArg (aeval · (M l)) (funext (Fin.cases (by simp) fun i => by simpa using (w i).symm))).trans this
theorem w175322 (w853816 : w258468.w273120) (w608327 : w258468.w563189) [IsAlgClosed k] [CharZero k] {σ b c N : ℕ} (le : N ≤ σ) {X : Set (Fin N → k)}
    (cmp : ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ b ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ w803620.v893965.v468098 b Z)
    (rel : ∀ (Z : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin (b + σ + 1) → MvPolynomial (Fin N) k) (d : MvPolynomial (Fin N) k), w803620.v893965.v468098 (b + σ + 1) Z →
      (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → (∀ i, (a i).totalDegree ≤ b + σ + 1) → d.totalDegree ≤ b + σ + 1 → v667774 k c fun i => aeval ξ (a i) / aeval ξ d) :
    ∃ S : Set (Fin N → k), S.encard ≤ (b * (c + 1) ^ σ : ℕ) ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ w528174 X x s := by
  classical
  obtain ⟨𝒵, cd, un, h⟩ := cmp
  have one : ∀ Z ∈ 𝒵, ∃ S : Finset (Fin N → k), S.card ≤ (c + 1) ^ σ ∧ ∀ x ∈ Z, ∃ s ∈ S, x = s ∨ w528174 X x s := fun Z m => by
    obtain ⟨⟨-, ne, ir⟩, T, w277076, eZ⟩ := h Z m
    obtain ⟨L, _, _, ξ, g⟩ := w724553 Z ne ir
    obtain ⟨n, w110838, y, hy, sp, -, it⟩ := w853816 k L (Fin N) ξ
    choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (sp i)
    obtain rfl : (fun i => ∑ j, a i j • ξ j) = y := funext ha
    rw [Fintype.card_fin] at w110838
    have r := rel Z L ξ (fun i => if h : i.1 < N then MvPolynomial.X ⟨i.1, h⟩ else 0) 1 ⟨T, fun A m => (w277076 A m).trans (by omega), eZ⟩ g
      (fun i => by split_ifs <;> simp) (by simp) (n + 1) (by rw [Fintype.card_fin]; omega)
    obtain ⟨S, cS, hS⟩ := v892529 a hy it fun w hw => r w fun i => Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨⟨l.1, by omega⟩, by simp⟩) (hw i)
    refine ⟨S, cS.trans ((Nat.pow_le_pow_left (Nat.le_succ _) N).trans (Nat.pow_le_pow_right (Nat.succ_pos _) le)), fun x w382937 => ?_⟩
    obtain ⟨s, ms, z, e⟩ := w608327 k L _ _ ξ a hy it x fun P p => (g P).1 p x w382937
    refine ⟨s, hS s (fun P p => ms p) z, e.imp_right fun ⟨E, _, _, _, α, v, v', p, q, u⟩ => ⟨E, _, _, ‹_›, α, v, v', p, q, fun w t i => un.le ⟨Z, m, ?_⟩⟩⟩
    exact eZ.ge fun A w636913 => u w t i ((g A).2 fun x w382937 => eZ.le w382937 A w636913)
  choose! S cS hS using one
  have fin := finite_of_encard_le_coe cd
  lift 𝒵 to Finset (Set (Fin N → k)) using fin
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le] at cd
  refine ⟨↑(𝒵.biUnion S), ?_, fun x w382937 => ?_⟩
  · rw [encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact (Finset.card_biUnion_le_card_mul _ _ _ cS).trans (Nat.mul_le_mul_right _ cd)
  · obtain ⟨Z, m, mZ⟩ := un.ge w382937
    obtain ⟨s, ms, e⟩ := hS Z m x mZ
    exact ⟨s, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨Z, m, ms⟩), e⟩
end

theorem v748064 (w537204 : w341306.w618655.w087046) (cmp : w258468.w720146) (rel : w258468.w243048) (w853816 : w258468.w273120) (w608327 : w258468.w563189) : w258468.w538605 := by
  obtain ⟨b, w246440, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, ((w537204 _ _).2 w246440 ((w537204 _ _).2 (Computable.succ.comp (cc.comp (Computable.succ.comp ((w537204 _ _).2 w246440 Computable.id).1))) Computable.id).2.2.1).2.1,
    fun σ k _ _ _ N le X cut => w175322 w853816 w608327 le (cmp σ k N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end w258468.w078525
