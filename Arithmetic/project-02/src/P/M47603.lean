import P.M09808
import P.M50120

namespace w439130.w902588.Pair.w112967

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
  (L : IntermediateField k F) [w030724 k L] [FiniteDimensional L F]

theorem w171239 (hL : w325526) (D : v211053 k F) (hD : ∀ Q, 0 ≤ D Q) :
    ∃ E₀ : v211053 k L, 0 ≤ E₀.v957260 ∧
      (∀ P : w877358 k L, ∃ Q : w877358 k F, Q.v746011 L = P ∧ 0 < Q.w444202 L ∧
        D Q < (Q.w444202 L : ℤ) * (E₀ P + 1)) ∧
      (finrank L F : ℤ) * E₀.v957260 ≤ D.v957260 := by
  classical
  choose S w609939 w956764 using fun P : w877358 k L => hL.w923216 k L F P
  have hpos : 0 < finrank L F := Module.finrank_pos
  have w159613 : ∀ P : w877358 k L, ∃ Q ∈ S P, 0 < Q.w444202 L ∧
      ∀ Q' ∈ S P, 0 < Q'.w444202 L → D Q / (Q.w444202 L : ℤ) ≤ D Q' / (Q'.w444202 L : ℤ) := by
    intro P
    have w713276 : ((S P).filter fun Q => 0 < Q.w444202 L).Nonempty := by
      obtain ⟨Q, hQ, w307765⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S P)
        (f := fun Q => Q.w444202 L) (by rw [w956764 P]; omega)
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, Nat.pos_of_ne_zero w307765⟩⟩
    obtain ⟨Q, hQ, w495704⟩ := Finset.exists_min_image _ (fun Q => D Q / (Q.w444202 L : ℤ)) w713276
    rw [Finset.mem_filter] at hQ
    exact ⟨Q, hQ.1, hQ.2, fun Q' hQ' h' => w495704 Q' (Finset.mem_filter.mpr ⟨hQ', h'⟩)⟩
  choose w553413 w192840 w056112 w224748 using w159613
  set φ : w877358 k L → ℤ := fun P => D (w553413 P) / ((w553413 P).w444202 L : ℤ) with hφ
  have w149968 : ∀ P, 0 ≤ φ P := fun P => Int.ediv_nonneg (hD _) (Int.natCast_nonneg _)
  have w966891 : ∀ Q : w877358 k F, (Q.w444202 L : ℤ) * φ (Q.v746011 L) ≤ D Q := by
    intro Q
    have w403273 : Q ∈ S (Q.v746011 L) := (w609939 _ Q).mp rfl
    rcases Nat.eq_zero_or_pos (Q.w444202 L) with h0 | h0
    · simp [h0, hD Q]
    · calc (Q.w444202 L : ℤ) * φ (Q.v746011 L) ≤ (Q.w444202 L : ℤ) * (D Q / (Q.w444202 L : ℤ)) :=
            mul_le_mul_of_nonneg_left (w224748 _ Q w403273 h0) (Int.natCast_nonneg _)
        _ ≤ D Q := Int.mul_ediv_self_le (by omega)
  set B : Finset (w877358 k L) := D.support.image fun Q => Q.v746011 L with hB
  have hsupp : ∀ P, φ P ≠ 0 → P ∈ B := by
    intro P hP
    have hQ : D (w553413 P) ≠ 0 := fun h => hP (by simp [hφ, h])
    exact Finset.mem_image.mpr ⟨w553413 P, Finsupp.mem_support_iff.mpr hQ, (w609939 P (w553413 P)).mpr (w192840 P)⟩
  have w795580 : v211053.v957260 (Finsupp.onFinset B φ hsupp : v211053 k L) = ∑ P ∈ B, φ P := by
    unfold v211053.v957260
    exact Finsupp.onFinset_sum _ fun _ => rfl
  refine ⟨Finsupp.onFinset B φ hsupp, ?_, ?_, ?_⟩
  · rw [w795580]
    exact Finset.sum_nonneg fun P _ => w149968 P
  · intro P
    refine ⟨w553413 P, (w609939 P (w553413 P)).mpr (w192840 P), w056112 P, ?_⟩
    rw [Finsupp.onFinset_apply, mul_comm]
    exact Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast w056112 P)
  · rw [w795580, Finset.mul_sum]
    calc ∑ P ∈ B, (finrank L F : ℤ) * φ P
        = ∑ P ∈ B, ∑ Q ∈ S P, (Q.w444202 L : ℤ) * φ P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← w956764 P, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ P ∈ B, ∑ Q ∈ S P, D Q := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q hQ => ?_
          have hb : Q.v746011 L = P := (w609939 P Q).mpr hQ
          exact hb ▸ w966891 Q
      _ = ∑ P ∈ B, ∑ Q ∈ D.support with Q.v746011 L = P, D Q := by
          refine Finset.sum_congr rfl fun P _ => (Finset.sum_subset ?_ ?_).symm
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            exact (w609939 P Q).mp hQ.2
          · intro Q w403273 w398051
            by_contra h
            exact w398051 (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, (w609939 P Q).mpr w403273⟩)
      _ = ∑ Q ∈ D.support, D Q :=
          Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_image_of_mem _ hQ) _
      _ = D.v957260 := rfl

theorem w506961 (hL : w325526) (D : v211053 k F) (E₀ : v211053 k L)
    (hE : ∀ P : w877358 k L, ∃ Q : w877358 k F, Q.v746011 L = P ∧ 0 < Q.w444202 L ∧
      D Q < (Q.w444202 L : ℤ) * (E₀ P + 1))
    (V : Submodule k F) (w403742 : ∀ v ∈ V, v ∈ L) (w415589 : V ≤ w169090 k D) :
    finrank k V ≤ finrank k (w169090 k E₀) := by
  have hmem : ∀ v (w573381 : v ∈ V), (⟨v, w403742 v w573381⟩ : L) ∈ w169090 k E₀ := by
    intro v w573381
    rw [hL.w335429 k L]
    intro P
    by_cases h0 : v = 0
    · subst h0
      exact Or.inl rfl
    obtain ⟨Q, hQP, w332728, w946606⟩ := hE P
    have w879684 : (⟨v, w403742 v w573381⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have w472461 := hL.w565501 k L F Q _ w879684
    have w889214 := (hL.w335429 k F D v).mp (w415589 w573381) Q
    rw [w877358.w428718 _ h0] at w889214
    change Q.v121985 v = _ at w472461
    rw [hQP] at w472461
    refine Or.inr ?_
    have hlt : (Q.w444202 L : ℤ) * (-(E₀ P) - 1) < (Q.w444202 L : ℤ) * P.v121985 ⟨v, w403742 v w573381⟩ := by
      rw [← w472461]; linarith
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
    omega
  have := hL.w581873 k L E₀
  let f : V →ₗ[k] w169090 k E₀ :=
    { toFun := fun v => ⟨⟨v.1, w403742 v.1 v.2⟩, hmem v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x : w169090 k E₀ => ((x : L) : F)) h)

end w439130.w902588.Pair.w112967
