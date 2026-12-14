import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w852008

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] {ρ r : ℕ}

theorem w021514 (hL : w714992) (X : Frame Ω F) (P : w877358 Ω F) : X.v163401 P 0 = 0 := by
  simpa using (hL Ω F X P 0 0 0).2

theorem w050484 (hL : w714992) (X : Frame Ω F) (P : w877358 Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) : X.v163401 P (∑ i ∈ s, f i) = ∑ i ∈ s, X.v163401 P (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using w021514 hL X P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (hL Ω F X P _ _ 0).1, ih]

theorem w575428 (hL : w714992) (X : Frame Ω F) (P : w877358 Ω F) (c : Ω) (f : F) :
    X.v163401 P (c • f) = c * X.v163401 P f := by
  rw [Algebra.smul_def]
  exact (hL Ω F X P f 0 c).2

theorem w748426 (hT : w099935) (hL : w714992) (E : Ext Ω F ρ r) (q : Fin ρ → F) :
    ∃ S : Finset (w877358 Ω F), ∀ P ∉ S, ∀ i l, E.X.v163401 P (E.v674267 P.R i * q l) = 0 := by
  choose S hS using fun p : Fin ρ × Fin ρ => hT Ω F E.X (E.h p.1 * q p.2)
  refine ⟨Finset.univ.biUnion S, fun P hP i l => ?_⟩
  unfold Ext.v674267
  split_ifs
  · rw [zero_mul]
    exact w021514 hL E.X P
  · exact (hS (i, l)).1 P fun h => hP (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, h⟩)

omit [w030724 Ω F] in
theorem w425073 {g : w877358 Ω F → Ω} (S : Finset (w877358 Ω F)) (h : ∀ P ∉ S, g P = 0) :
    ∑ᶠ P, g P = ∑ P ∈ S, g P :=
  finsum_eq_sum_of_support_subset g (Function.support_subset_iff'.2 h)

theorem w379387 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m⁻¹ k j * m j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem w233860 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m k j * m⁻¹ j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem v037707 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) {M : Type} [AddCommGroup M]
    [Module Ω M] (v : Fin ρ → M) (j : Fin ρ) : ∑ i, m⁻¹ j i • ∑ l, m i l • v l = v j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, w379387 m hm]
  simp

omit [w030724 Ω F] in
theorem w802103 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (V : ValuationSubring F)
    (i : Fin ρ) : (E.v157470 m).v674267 V i = ∑ k, m⁻¹ k i • E.v674267 V k := by
  dsimp only [Ext.v674267, Ext.v157470]
  split_ifs
  · simp
  · simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]

theorem w354896 (k : w032377) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (S : Finset (w877358 Ω F))
    (hS : ∀ P ∉ S, ∀ i l, E.X.v163401 P (E.v674267 P.R i * η l) = 0) :
    ∀ P ∉ S, ∀ l, E.X.v163401 P (η l * E.a P.v901826 / E.X.D P.v901826) = 0 := by
  intro P hP l
  have hL := k.w482450.w848692
  have hM := k.w482450.w633397
  have hη : P.v494659 (-(2 * E.X.K P)) (η l) := by
    have h1 : η l ∈ E.X.R 2 0 := hE.span ▸ Submodule.subset_span ⟨l, rfl⟩
    have h2 := (k.w482450.w335429 Ω F ((2 : ℤ) • E.X.K + 0) (η l)).1 h1 P
    simpa using h2
  have w112245 : P.v494659 (-(E.X.K P)) (η l * (E.a P.v901826 / E.X.D P.v901826 - ∑ j, E.κ j • E.v674267 P.R j)) :=
    P.w826404 (by linarith) (P.w058150 hM hη (hE.reg P))
  have e1 : ∑ j, E.κ j • (E.v674267 P.R j * η l) = η l * ∑ j, E.κ j • E.v674267 P.R j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring
  have hsplit : η l * E.a P.v901826 / E.X.D P.v901826 =
      η l * (E.a P.v901826 / E.X.D P.v901826 - ∑ j, E.κ j • E.v674267 P.R j) +
        ∑ j, E.κ j • (E.v674267 P.R j * η l) := by
    rw [e1, ← mul_add, sub_add_cancel, mul_div_assoc]
  rw [hsplit, (hL Ω F E.X P _ _ 0).1, k.w482450.w921809 Ω F E.X P _ w112245, w050484 hL]
  simp [w575428 hL, hS P hP]

theorem v044035 (k : w032377) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (m : Matrix (Fin ρ) (Fin ρ) Ω)
    (hm : m.det ≠ 0) : (E.v157470 m).Is L t (fun i => ∑ j, m i j • η j) ξ := by
  have hL := k.w482450.w848692
  obtain ⟨S, hS⟩ := w748426 k.w482450.w414093 hL E η
  have w099518 := w354896 k E η ξ hE S hS
  refine ⟨?_, ?_, ?_, hE.lift, ?_, ?_, ?_, hE.can⟩
  · show _ = E.X.R 2 0
    rw [← hE.span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← v037707 m hm η j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ l, ∑ i, g i * m i l = 0 := by
      have h0 : ∑ l, (∑ i, g i * m i l) • η l = 0 := by
        rw [← hg]
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      exact Fintype.linearIndependent_iff.1 hE.ind _ h0
    intro i
    calc g i = ∑ l, (∑ j, g j * m j l) * m⁻¹ l i := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, w233860 m hm]
          simp
      _ = 0 := by simp [h1]
  · intro i j
    have hd : ∀ k l, ∑ P ∈ S, E.X.v163401 P (E.v674267 P.R k * η l) = if k = l then 1 else 0 :=
      fun k l => by rw [← hE.dual k l, w425073 S fun P hP => hS P hP k l]
    have hsum : ∀ P : w877358 Ω F, E.X.v163401 P ((E.v157470 m).v674267 P.R i * ∑ l, m j l • η l) =
        ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.v163401 P (E.v674267 P.R k * η l) := by
      intro P
      rw [w802103, Finset.sum_mul_sum, w050484 hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w050484 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : m⁻¹ k i • E.v674267 P.R k * m j l • η l = (m⁻¹ k i * m j l) • (E.v674267 P.R k * η l) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [e, w575428 hL]
    show ∑ᶠ P : w877358 Ω F, E.X.v163401 P ((E.v157470 m).v674267 P.R i * ∑ l, m j l • η l) = _
    rw [w425073 S fun P hP => by rw [hsum]; simp [hS P hP]]
    simp_rw [hsum]
    calc ∑ P ∈ S, ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.v163401 P (E.v674267 P.R k * η l)
        = ∑ k, ∑ l, m⁻¹ k i * m j l * ∑ P ∈ S, E.X.v163401 P (E.v674267 P.R k * η l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ k, m j k * m⁻¹ k i := by
          simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [w233860 m hm]
          simp [eq_comm]
  · intro j
    have hk : ∀ l, w076561 E.X E.a (η l) = ∑ P ∈ S, E.X.v163401 P (η l * E.a P.v901826 / E.X.D P.v901826) :=
      fun l => w425073 S fun P hP => w099518 P hP l
    have hsum : ∀ P : w877358 Ω F, E.X.v163401 P ((∑ l, m j l • η l) * E.a P.v901826 / E.X.D P.v901826) =
        ∑ l, m j l * E.X.v163401 P (η l * E.a P.v901826 / E.X.D P.v901826) := by
      intro P
      rw [Finset.sum_mul, Finset.sum_div, w050484 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc, smul_div_assoc, w575428 hL]
    show (m *ᵥ E.κ) j = w076561 E.X E.a (∑ l, m j l • η l)
    unfold w076561
    rw [w425073 S fun P hP => by rw [hsum]; simp [w099518 P hP]]
    simp_rw [hsum, Matrix.mulVec, dotProduct, hE.pair, hk, Finset.mul_sum]
    exact Finset.sum_comm
  · intro y
    have hc : ∀ k, ∑ j, (∑ l, m j l * E.κ l) * m⁻¹ k j = E.κ k := by
      intro k
      have e : ∀ j l, m j l * E.κ l * m⁻¹ k j = m⁻¹ k j * m j l * E.κ l := fun _ _ => by ring
      simp_rw [Finset.sum_mul, e]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, w379387 m hm]
      simp
    have e : ∑ j, (E.v157470 m).κ j • (E.v157470 m).v674267 y.R j = ∑ k, E.κ k • E.v674267 y.R k := by
      simp_rw [w802103]
      show ∑ j, (m *ᵥ E.κ) j • ∑ k, m⁻¹ k j • E.v674267 y.R k = _
      simp_rw [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hc]
    have h := hE.reg y
    rw [← e] at h
    exact h
  · intro a j
    show (E.Ξ * mᵀ) a j = ξ a (∑ l, m j l • η l)
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_smul, ← hE.w382262, smul_eq_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end w852008

theorem w932560 : w867477 := fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ E η ξ hE m hm =>
  w852008.v044035 k E η ξ hE m hm

end w439130.w893729.v024315
