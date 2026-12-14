module
public import P.M24910
public import P.M22872

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w134072
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w570141 {L : Type} [Field L] (O : ValuationSubring L) {n : ℕ} {a b : Fin n → L}
    (ha : ∀ i, a i ∈ O) (hb : ∀ i, b i ∈ O) (h : ∑ i, a i * b i = 1) : ∃ i, b i ≠ 0 ∧ (b i)⁻¹ ∈ O := by
  by_contra hno
  push_neg at hno
  have hlt : ∀ i, O.valuation (a i * b i) < 1 := fun i => by
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (ha i))).trans_lt ?_
    by_cases h0 : b i = 0
    · rw [h0, map_zero]
      exact zero_lt_one
    · have h1 := hno i h0
      rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h1
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hb i)) fun he => ?_
      rw [he, inv_one] at h1
      exact lt_irrefl _ h1
  have hs : O.valuation (∑ i, a i * b i) < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ => hlt i
  rw [h, map_one] at hs
  exact lt_irrefl _ hs

theorem w125096 {B C : Type} [CommRing B] [CommRing C] [Algebra B C] (h : B) [IsLocalization.Away h C]
    (w : C) : ∃ a : B, ∀ (L : Type) [Field L] (O : ValuationSubring L) (ψ : C →+* L), ψ (algebraMap B C a) ∈ O →
      (ψ (algebraMap B C h))⁻¹ ∈ O → ψ w ∈ O := by
  obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) w
  refine ⟨a, fun L _ O ψ ha hh => ?_⟩
  have h0 : ψ (algebraMap B C h) ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit h).map ψ).ne_zero
  have key : ψ (IsLocalization.mk' C a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) * ψ (algebraMap B C h) ^ N =
      ψ (algebraMap B C a) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← IsLocalization.mk'_spec C a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)]
  rw [eq_div_of_mul_eq (pow_ne_zero _ h0) key, div_eq_mul_inv, ← inv_pow]
  exact mul_mem ha (pow_mem hh N)

theorem w116944 {σ B : Type} [CommRing B] [Algebra k B] (π : MvPolynomial σ k →ₐ[k] B)
    (hπ : Function.Surjective π) (F : Finset B) : ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L]
      (O : ValuationSubring L), (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ ψ : B →ₐ[k] L, (∀ i, ψ (π (X i)) ∈ O) →
      ∀ b ∈ F, ψ b ∈ O := by
  classical
  choose p hp using hπ
  refine ⟨F.biUnion fun b => (p b).coeffs, fun L _ _ O hO ψ hX b hb => ?_⟩
  have h := DFunLike.congr_fun (aeval_unique (ψ.comp π)) (p b)
  rw [AlgHom.comp_apply, hp b] at h
  rw [h]
  exact w794795.w713358 O _ (fun c hc => hO c (Finset.mem_biUnion.2 ⟨b, hb, hc⟩)) hX

theorem w575774 (T : w424533 ρ) {B : Type} [CommRing B] [Algebra k B] (Q : T.w300491 B) :
    ∃ (n : ℕ) (c h : Fin n → B) (j : Fin n → Fin (r + 1)), ∑ i, c i * h i = 1 ∧
      ∀ i, ∃ z, T.w588642 (T.map (IsScalarTower.toAlgHom k B (Localization.Away (h i))) Q) (j i) z := by
  choose I hI using T.isOpen Q
  have htop : Ideal.span (⋃ j, (I j : Set B)) = ⊤ := by
    by_contra w713276
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
    letI := Ideal.Quotient.field M
    obtain ⟨j, y, hy⟩ := T.cover (T.map (Ideal.Quotient.mkₐ k M) Q)
    have h1 := (hI j (B ⧸ M) (Ideal.Quotient.mkₐ k M)).1 ⟨y, hy⟩
    have h2 : (I j).map (Ideal.Quotient.mkₐ k M) ≤ ⊥ := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, Ideal.Quotient.mkₐ_eq_mk, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨j, hb⟩))
    rw [h1, le_bot_iff] at h2
    exact top_ne_bot h2
  have h1 : (1 : B) ∈ Ideal.span (⋃ j, (I j : Set B)) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.mp h1
  choose j hj using fun i => Set.mem_iUnion.1 (g i).2
  refine ⟨n, c, fun i => g i, j, by simpa [smul_eq_mul] using hcg, fun i => (hI (j i) _ _).2 ?_⟩
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (hj i))
    (IsLocalization.Away.algebraMap_isUnit (g i : B))

theorem w533372 (T : w424533 ρ) {B : Type} [CommRing B] [Algebra k B] (Q : T.w300491 B) :
    ∃ F : Finset B, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L) (ψ : B →ₐ[k] L),
      (∀ b ∈ F, ψ b ∈ O) → ∃ j x, T.w449565 j ∧ T.w588642 (T.map ψ Q) j x ∧ ∀ l, x l ∈ O := by
  classical
  obtain ⟨n, c, h, j, hch, hz⟩ := w575774 T Q
  choose z hz using hz
  choose a ha using fun i l => w125096 (C := Localization.Away (h i)) (h i) (z i l)
  refine ⟨Finset.univ.image c ∪ Finset.univ.image h ∪ Finset.univ.biUnion fun i => Finset.univ.image (a i),
    fun L _ _ O ψ hF => ?_⟩
  have hc : ∀ i, ψ (c i) ∈ O := fun i => hF _ (by simp)
  have hh : ∀ i, ψ (h i) ∈ O := fun i => hF _ (by simp)
  have ha' : ∀ i l, ψ (a i l) ∈ O := fun i l => hF _ (by simp)
  obtain ⟨i, w802658, w171713⟩ := w570141 O hc hh (by simpa using congrArg ψ hch)
  let ψ' : Localization.Away (h i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (h i)) (h i) (f := ψ) (isUnit_iff_ne_zero.2 w802658)
  have hcomp : ∀ b, ψ' (algebraMap B _ b) = ψ b := fun b => by
    simp [ψ', IsLocalization.Away.lift_eq]
  have w428092 : T.map ψ' (T.map (IsScalarTower.toAlgHom k B _) Q) = T.map ψ Q := by
    rw [T.map_map, show ψ'.comp (IsScalarTower.toAlgHom k B (Localization.Away (h i))) = ψ from
      AlgHom.ext fun b => hcomp b]
  have hat := T.w787525 ψ' (hz i)
  rw [w428092] at hat
  refine ⟨j i, _, T.w400542 hat, hat, fun l => ha i l L O ψ'.toRingHom ?_ ?_⟩
  · simpa [hcomp] using ha' i l
  · simpa [hcomp] using w171713

end w134072
end w387988.w430892
