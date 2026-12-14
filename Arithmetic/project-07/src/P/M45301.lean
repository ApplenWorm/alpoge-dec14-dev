module
public import P.M40439
public import P.M98743
public import P.M94054

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

private lemma w973950 {c : ℕ} (hc : c = 0 ∨ c = 1728) : w949631 (w130661 c) = c := by
  rcases hc with rfl | rfl
  · have h : w130661 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [w130661, UpperHalfPlane.ρ]
    rw [h, w002640]
    simp
  · have h : w130661 1728 = UpperHalfPlane.I := by simp [w130661]
    rw [h, w308344]
    norm_num

theorem w005958 (hF : w871048) {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hτ : w949631 τ = c) : ∃ g : SL(2, ℤ), τ = g • w130661 c := by
  obtain ⟨g, hg⟩ := (hF.2 (w130661 c) τ).1 (by rw [w973950 hc, hτ])
  exact ⟨g, hg.symm⟩

private lemma w982630 {p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : M ≠ 0) :
    (Finset.univ.filter fun a : Fin 2 → ZMod p => M.mulVec a = 0).card ≤ p := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (Matrix.ext h)
  have key : ∀ a b : Fin 2 → ZMod p, M.mulVec a = 0 → M.mulVec b = 0 →
      M i j * (a j - b j) = -(M i (1 - j) * (a (1 - j) - b (1 - j))) := by
    intro a b ha hb
    have h1 := congrFun ha i
    have h2 := congrFun hb i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1 h2
    fin_cases j <;> simp <;> linear_combination h1 - h2
  calc (Finset.univ.filter fun a : Fin 2 → ZMod p => M.mulVec a = 0).card
      ≤ (Finset.univ : Finset (ZMod p)).card := by
        refine Finset.card_le_card_of_injOn (fun a => a (1 - j)) (fun _ _ => Finset.mem_univ _) ?_
        intro a ha b hb hab
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
        have hj : a j = b j := by
          have := key a b ha hb
          rw [show a (1 - j) - b (1 - j) = 0 from sub_eq_zero.2 hab, mul_zero, neg_zero] at this
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hij)
        funext x
        fin_cases j <;> fin_cases x <;> simp_all
    _ = p := by simp [ZMod.card]

private lemma w386365 (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • w130661 c) = g • w130661 c) :
    ∃ U₀ ∈ w270725 c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (w976367 c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

theorem w221198 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (c : ℕ) (g : SL(2, ℤ))
    (h : SL(2, ZMod p)) (hh : ∀ U : SL(2, ℤ), U • (g • w130661 c) = g • w130661 c →
      U.1.map ((↑) : ℤ → ZMod p) ≠ h.1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • (g • w130661 c) = g • w130661 c →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
  classical
  set φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p)) with hφ
  have w458117 : ∀ U : SL(2, ℤ), (φ U).1 = U.1.map ((↑) : ℤ → ZMod p) := fun U => by
    simp [hφ, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
  set S : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    (w270725 c).image fun U₀ => (g * U₀ * g⁻¹).1.map ((↑) : ℤ → ZMod p) with hS
  have w279961 : S.card ≤ 6 := Finset.card_image_le.trans (w542371 c)
  have w903681 : ∀ U : SL(2, ℤ), U • (g • w130661 c) = g • w130661 c →
      U.1.map ((↑) : ℤ → ZMod p) ∈ S := by
    intro U hU
    obtain ⟨U₀, hU₀, rfl⟩ := w386365 c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  have w713276 : ∀ N ∈ S, (h⁻¹).1 - N ≠ 0 := by
    intro N hN w579418
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hN
    set U := g * U₀ * g⁻¹ with w119769
    have w066978 : U • (g • w130661 c) = g • w130661 c := by
      rw [w119769, mul_smul, mul_smul, inv_smul_smul, (w976367 c U₀).2 hU₀]
    have hUinv : U⁻¹ • (g • w130661 c) = g • w130661 c := by
      rw [inv_smul_eq_iff, w066978]
    have w520599 : φ U = h⁻¹ := Subtype.ext (by rw [w458117]; exact (sub_eq_zero.1 w579418).symm)
    refine hh U⁻¹ hUinv ?_
    rw [← w458117, map_inv, w520599, inv_inv]
  set B : Finset (Fin 2 → ZMod p) :=
    S.biUnion fun N => Finset.univ.filter fun a => ((h⁻¹).1 - N).mulVec a = 0 with hB
  have w314780 : B.card ≤ 6 * p :=
    (Finset.card_biUnion_le_card_mul _ _ p fun N hN =>
      w982630 _ (w713276 N hN)).trans (Nat.mul_le_mul_right p w279961)
  have hlt : (insert 0 B).card < (Finset.univ : Finset (Fin 2 → ZMod p)).card := by
    have h1 := Finset.card_insert_le (0 : Fin 2 → ZMod p) B
    have h2 : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p * p := by
      simp [Finset.card_univ, ZMod.card, sq]
    rw [h2]
    nlinarith
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, not_or] at ha
  refine ⟨a, ha.1, fun U hU heq => ha.2 ?_⟩
  refine Finset.mem_biUnion.2 ⟨_, w903681 U hU, ?_⟩
  rw [Finset.mem_filter, Matrix.sub_mulVec, heq, sub_self]
  exact ⟨Finset.mem_univ _, rfl⟩

end w387988
