module
public import P.M34407
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

namespace w016549

open w439130.w966260.w930355 (w526300)

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

theorem w861601 {R σ : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m, hm, w795580⟩ := Finset.exists_mem_eq_sup (pderiv i p).support (support_nonempty.mpr h)
    (fun m => m.sum fun _ e => e)
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply mem_support_iff.mp hm
    rw [coeff_pderiv, h0, zero_mul]
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  have : (pderiv i p).totalDegree = m.sum fun _ e => e := w795580
  omega

theorem w559362 {K ι : Type} [Field K] [CharZero K] (F : MvPolynomial ι K)
    (h : ∀ i, pderiv i F = 0) : F = C (F.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun j => (hcon j).symm)
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have h1 : (pderiv i F).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      exact absurd h2 (Nat.cast_add_one_ne_zero _)

variable {K ι β : Type} [Field K] [CharZero K] (b : β → K) (z : ι → K)

omit [CharZero K] in
theorem w723645 (H : MvPolynomial (ι ⊕ β) ℤ) :
    aeval z (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = aeval (Sum.elim z b) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v h =>
    rw [map_mul, map_mul, map_mul, h, aeval_X, aeval_X]
    cases v <;> simp

theorem w607973 (hb : AlgebraicIndependent ℚ b) :
    Function.Injective (aeval (Sum.elim X (C ∘ b)) : MvPolynomial (ι ⊕ β) ℤ →ₐ[ℤ] MvPolynomial ι K) := by
  have w746082 : Function.Injective (aeval b : MvPolynomial β ℤ →ₐ[ℤ] K) :=
    hb.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have heq : ∀ H : MvPolynomial (ι ⊕ β) ℤ,
      aeval (Sum.elim X (C ∘ b)) H = map (aeval b).toRingHom (sumRingEquiv ℤ ι β H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v h => cases v <;> simp [h, sumRingEquiv_X_inl, sumRingEquiv_X_inr]
  intro H H' hH
  rw [heq, heq] at hH
  exact (sumRingEquiv ℤ ι β).injective (map_injective _ w746082 hH)

theorem w632880 (H : MvPolynomial (ι ⊕ β) ℤ) (hψ : (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0)
    (hw : aeval (Sum.elim z b) H = 0) : (∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0) ∨
      ∃ i, (aeval (Sum.elim X (C ∘ b)) (pderiv (Sum.inl i) H) : MvPolynomial ι K) ≠ 0 ∧
        aeval (Sum.elim z b) (pderiv (Sum.inl i) H) = 0 := by
  by_cases hex : ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0
  · exact Or.inl hex
  push Not at hex
  right
  by_contra w264725
  push Not at w264725
  have hz : ∀ i, pderiv i (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = 0 := fun i => by
    rw [← aeval_sumElim_pderiv_inl]
    by_contra w713276
    exact w264725 i w713276 (hex i)
  have hC := w559362 _ hz
  have hcomp := w723645 b z H
  rw [hw, hC, aeval_C] at hcomp
  apply hψ
  rw [hC]
  simpa using hcomp

theorem w416635 (n : ℕ) : ∀ H : MvPolynomial (ι ⊕ β) ℤ, H.totalDegree ≤ n →
    (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0 → aeval (Sum.elim z b) H = 0 →
      ∃ Q : MvPolynomial (ι ⊕ β) ℤ, Q.totalDegree ≤ n ∧ w526300 Q ≤ n ^ n * w526300 H ∧
        aeval (Sum.elim z b) Q = 0 ∧ ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) Q) ≠ 0 := by
  induction n with
  | zero =>
    intro H w795580 hψ hw
    rcases w632880 b z H hψ hw with hex | ⟨i, hψ', -⟩
    · exact ⟨H, w795580, by simp, hw, hex⟩
    · exfalso
      have w713276 : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have := w861601 H _ w713276
      omega
  | succ n ih =>
    intro H w795580 hψ hw
    rcases w632880 b z H hψ hw with hex | ⟨i, hψ', hw'⟩
    · exact ⟨H, w795580, le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.succ_pos n)), hw, hex⟩
    · have w713276 : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have hlt := w861601 H _ w713276
      obtain ⟨Q, w308868, w398051, w662433, hQi⟩ := ih _ (by omega) hψ' hw'
      refine ⟨Q, w308868.trans (Nat.le_succ n), ?_, w662433, hQi⟩
      calc w526300 Q ≤ n ^ n * w526300 (pderiv (Sum.inl i) H) := w398051
        _ ≤ n ^ n * ((n + 1) * w526300 H) := Nat.mul_le_mul_left _
            ((w439130.w966260.w930355.w161731.w312832 H _).trans (Nat.mul_le_mul_right _ w795580))
        _ ≤ (n + 1) ^ (n + 1) * w526300 H := by
            rw [← mul_assoc, pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) n))

theorem w864954 {σ τ : Type} {φ : σ → τ} (hφ : Function.Injective φ) (Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename φ Q).support, ((rename φ Q).coeff a).natAbs = w526300 Q := by
  classical
  rw [support_rename_of_injective hφ, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hφ h]
  simp only [coeff_rename_mapDomain φ hφ]
  rfl

theorem w855917 {K ι γ : Type} [Field K] [CharZero K] (c : γ → K) (z : ι → K) (B : Set K)
    (hc : ∀ j, IsAlgebraic (Algebra.adjoin ℚ B) (c j)) (hz : AlgebraicIndependent (Algebra.adjoin ℚ B) z) :
    AlgebraicIndependent (gen c) z := by
  rw [gen, IntermediateField.algebraicIndependent_adjoin_iff]
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K) z :=
    hz.subalgebraAlgebraicClosure
  have hle : Algebra.adjoin ℚ (Set.range c) ≤
      (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K).restrictScalars ℚ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hc j
  rw [algebraicIndependent_iff] at hS ⊢
  intro p hp
  let φ : Algebra.adjoin ℚ (Set.range c) →+* Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K :=
    (Subalgebra.inclusion hle).toRingHom
  have hφ : Function.Injective φ := Subalgebra.inclusion_injective hle
  have h0 := hS (map φ p) (by rw [aeval_def, eval₂_map]; exact hp)
  exact map_injective φ hφ (by rw [h0, map_zero])

theorem w014367 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ 2 ^ G' g := by
  obtain ⟨⟨hmono, w846333⟩, hlift⟩ := hL
  have hsq : ∀ x, (x + 2) ^ 2 ≤ G x := fun x =>
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ x + 2)).trans (w846333 x)
  have w759487 : ∀ x, x ≤ G x := fun x => le_trans (by nlinarith) (hsq x)
  have h3 : G^[3] g ≤ G' g := by
    refine le_trans ?_ (hlift g)
    rw [show 99 = 3 + 96 from rfl, Function.iterate_add_apply]
    exact (hmono.iterate 3) (Function.id_le_iterate_of_id_le w759487 96 g)
  have he : G (G (2 * g)) ≤ G^[3] g := hmono (hmono (le_trans (by nlinarith) (hsq g)))
  have hee : G (2 * g) * G (2 * g) + G (2 * g) ≤ G (G (2 * g)) := le_trans (by nlinarith) (hsq _)
  refine ⟨(w759487 _).trans (he.trans h3), ?_⟩
  calc G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ (2 ^ G (2 * g)) ^ G (2 * g) * 2 ^ G (2 * g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (G (2 * g) * G (2 * g) + G (2 * g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos (hee.trans (he.trans h3))

end w016549

open w016549 in
theorem w096824 : w132104 := by
  intro G G' hL hD E g γ ι _ _ c z hc hz w578199
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range c)
  obtain ⟨w222065, w541748, w527172⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have : Finite B := ((Set.finite_range c).subset w541748).to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  choose f hf using fun a : B => w541748 a.2
  have hfinj : Function.Injective f := fun a a' h => Subtype.ext (by rw [← hf a, ← hf a', h])
  have hb : AlgebraicIndependent ℚ (Subtype.val : B → E.K) := w222065
  have w891144 : ¬ AlgebraicIndependent ℚ (Sum.elim z (Subtype.val : B → E.K)) := by
    intro hw
    rw [AlgebraicIndependent.sumElim_iff, Subtype.range_coe] at hw
    exact w578199 (w855917 c z B (fun j => w527172 _ ⟨j, rfl⟩) hw.2)
  have w887369 : E.w889322 (2 * g) (Sum.elim z (Subtype.val : B → E.K)) := by
    refine ⟨by have := hz.1; omega, ?_, fun l => ?_⟩
    · rw [Fintype.card_sum]
      have := Fintype.card_le_of_injective (α := {x // x ∈ B}) f hfinj
      have := hz.2.1
      have := hc.2.1
      omega
    · rcases l with i | a
      · exact w968506 (by omega) (hz.2.2 i)
      · show w854558 _ _ (a : E.K)
        rw [← hf a]
        exact w968506 (by omega) (hc.2.2 (f a))
  obtain ⟨H, w152520, w954584, w169195⟩ := hD E (2 * g) (ι ⊕ B) _ w887369 w891144
  have hψ : (aeval (Sum.elim X (C ∘ (Subtype.val : B → E.K))) H : MvPolynomial ι E.K) ≠ 0 := fun h0 =>
    w152520 (w607973 _ hb (h0.trans (map_zero _).symm))
  obtain ⟨Q, w308868, w398051, w662433, i, hQi⟩ := w416635 _ z _ H w954584.1 hψ w169195
  set φ : ι ⊕ B → γ ⊕ ι := Sum.elim Sum.inr (Sum.inl ∘ f) with w121837
  have hφ : Function.Injective φ :=
    Sum.inr_injective.sumElim (Sum.inl_injective.comp hfinj) fun _ _ => Sum.inr_ne_inl
  have hcomp : Sum.elim c z ∘ φ = Sum.elim z (Subtype.val : B → E.K) := by
    funext v
    cases v <;> simp [φ, hf]
  obtain ⟨w795580, hnorm⟩ := w014367 hL g
  refine ⟨rename φ Q, ⟨(totalDegree_rename_le φ Q).trans (w308868.trans w795580), ?_⟩, ?_, i, ?_⟩
  · rw [w864954 hφ]
    exact w398051.trans ((Nat.mul_le_mul_left _ w954584.2).trans hnorm)
  · rw [aeval_rename, hcomp]
    exact w662433
  · rw [show (Sum.inr i : γ ⊕ ι) = φ (Sum.inl i) from rfl, pderiv_rename hφ, aeval_rename, hcomp]
    exact hQi

end w439130.V.w618655.v074912
