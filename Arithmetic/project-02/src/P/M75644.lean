import P.M47335

noncomputable section

namespace w439130.w902588.Pair

open IntermediateField Module w596911
open scoped NNReal

theorem w846045 : w821645 := by
  intro _ hA L Ω _ _ _ t hB N
  have hM := hA.mean L Ω t hB
  have hI := hM.w327158
  refine ⟨fun σ hσ => w932933 hB hM N σ hσ, fun h1 => ?_, fun h1 => ?_⟩
  · have hN : N.1 = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    have h0 : (fun b : w267866 L t => 1 - b.v791575 N) = 0 :=
      funext fun b => by rw [w037252 hB hM N hN b]; simp
    rw [v752461.v745273, h0, hI.v665726]
    norm_num
  classical
  have := w714047 (L := L) (t := t)
  have := v666667 hB
  have := hB.alg
  have := hB.closed
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have := N.2
  have hnc : Nat.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed _ _ Ω, Field.finSepDegree_eq_finrank_of_isSeparable]
  have : Finite (N.1 →ₐ[L⟮t⟯] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [hnc]; exact Module.finrank_pos.ne')
  let _ : Fintype (N.1 →ₐ[L⟮t⟯] Ω) := Fintype.ofFinite _
  have hcard : Fintype.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [Fintype.card_eq_nat_card, hnc]
  let lift : (N.1 →ₐ[L⟮t⟯] Ω) → (Ω ≃ₐ[L⟮t⟯] Ω) := fun τ =>
    AlgEquiv.ofBijective (τ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
  have hlift : ∀ τ (c : N.1), lift τ c = τ c := fun τ c => by
    have h := τ.liftNormal_commutes Ω c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  let incl : N.1 →ₐ[L⟮t⟯] Ω := N.1.val
  let T := (Finset.univ : Finset (N.1 →ₐ[L⟮t⟯] Ω)).erase incl
  have w155384 : ∀ τ ∈ T, ∃ c ∈ N.1, lift τ c ≠ c := by
    intro τ hτ
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact (Finset.mem_erase.1 hτ).1 (AlgHom.ext fun c => (hlift τ c).symm.trans (h c c.2))
  have w585416 : ∀ τ ∈ T, v114827 (w824133 N (lift τ)) := fun τ hτ => w932933 hB hM N _ (w155384 τ hτ)
  let S : w267866 L t → Finset (N.1 →ₐ[L⟮t⟯] Ω) := fun b =>
    Finset.univ.filter fun τ => ∀ c : N.1, b.1 (τ c) = b.1 c
  have w968356 : ∀ τ b, w824133 N (lift τ) b = if τ ∈ S b then b.v791575 N else 0 := by
    intro τ b
    have key : (∀ c ∈ N.1, b.1 (lift τ c) = b.1 c) ↔ τ ∈ S b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h c => by rw [← hlift]; exact h c c.2, fun h c hc => by
        have := h ⟨c, hc⟩
        rwa [← hlift] at this⟩
    by_cases h : τ ∈ S b
    · rw [w400655 N _ (key.2 h)]
      simp [h]
    · rw [w896436 N _ (mt key.1 h)]
      simp [h]
  have w139424 : ∀ b, ∑ τ ∈ T, w824133 N (lift τ) b = ((S b).card - 1 : ℝ) * b.v791575 N := by
    intro b
    have w660186 : incl ∈ S b := by simp [S, incl]
    simp only [w968356]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : T.filter (· ∈ S b) = (S b).erase incl := by
      ext τ
      simp [T, and_comm]
    rw [this, Finset.card_erase_of_mem w660186, Nat.cast_sub (Finset.card_pos.2 ⟨incl, w660186⟩)]
    simp
  have w290885 : ∀ b, 1 - b.v791575 N ≤ ∑ τ ∈ T, w824133 N (lift τ) b := by
    intro b
    obtain ⟨m, f, hf, hk, h1⟩ := w982464 hB hM N b
    have w351207 : m ≤ (S b).card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S b)
        (fun j _ => by simp [S, hk j]) (fun i _ j _ h => hf h)
      simpa using this
    have hu := (hM.w405995 N b).1
    rw [w139424 b]
    have : (m : ℝ) * b.v791575 N ≤ (S b).card * b.v791575 N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast w351207) hu.le
    linarith
  obtain ⟨hψ, w850081⟩ := hI.v078602 hM.both T (fun τ => w824133 N (lift τ)) w585416
  have hφ : v114827 fun b : w267866 L t => 1 - b.v791575 N := by
    refine ⟨⟨N, fun b b' h => by show 1 - b.v791575 N = 1 - b'.v791575 N; rw [w564447 N h]⟩, ?_⟩
    obtain ⟨a, ha, hp⟩ := w581092 hM T (fun τ b => w824133 N (lift τ) b = 0)
      fun τ hτ => w019380 hM N _ (w155384 τ hτ)
    refine ⟨a, ha, fun b hb => ?_⟩
    have h0 : ∑ τ ∈ T, w824133 N (lift τ) b = 0 := Finset.sum_eq_zero (hp b hb)
    have := w290885 b
    have := w737546 N b
    linarith
  have hle : N.v745273 + 2 ≤ ∑ τ ∈ T, v463997 (w824133 N (lift τ)) := by
    rw [← w850081, v752461.v745273, sub_add_cancel]
    exact hI.mono hM.both hφ hψ fun b => by rw [Finset.sum_apply]; exact w290885 b
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have := Module.finrank_pos (R := L⟮t⟯) (M := N.1)
    omega
  obtain ⟨τ₀, w242663, hmax⟩ := T.exists_max_image (fun τ => v463997 (w824133 N (lift τ))) hT
  have h0 : 0 ≤ v463997 (w824133 N (lift τ₀)) :=
    hI.nonneg _ (w585416 τ₀ w242663) fun b => w110073 hM N _ b
  have w236722 : (T.card : ℝ) ≤ finrank L⟮t⟯ N.1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    exact_mod_cast Nat.sub_le _ _
  refine ⟨lift τ₀, w155384 τ₀ w242663, ?_⟩
  calc N.v745273 + 2 ≤ ∑ τ ∈ T, v463997 (w824133 N (lift τ)) := hle
    _ ≤ T.card • v463997 (w824133 N (lift τ₀)) := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = T.card * v463997 (w824133 N (lift τ₀)) := nsmul_eq_mul _ _
    _ ≤ finrank L⟮t⟯ N.1 * v463997 (w824133 N (lift τ₀)) := mul_le_mul_of_nonneg_right w236722 h0

end w439130.w902588.Pair
