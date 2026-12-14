module

public import P.M49084
public import P.M56326
public import P.M17198

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w599604.w543356
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w449666 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ (F : E.w168529) (j : ℕ),
    E.w328791 F.m' F.r (E.Z ^ k)⁻¹ (F.e j) := by
  intro k
  obtain ⟨c, hc⟩ := w541013.w219536 hH k
  refine ⟨c, fun E hE F j => ?_⟩
  let v : w541013.w556548 L := fun τ' i' k' =>
    if τ' = F.τ ∧ i' = F.i then (F.α (k' + j) / (E.A : ℝ)).toNNReal else 0
  let f : w541013.w263970 L := fun τ' i' => if τ' = F.τ ∧ i' = F.i then F.r else 0
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hβ : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [w541013.A]
    exact Real.coe_toNNReal _ (mul_pos hβ (lt_of_lt_of_le one_pos w512847)).le
  have w921895 : 0 < (E.A : ℝ) := by rw [hA]; exact mul_pos hβ (lt_of_lt_of_le one_pos w512847)
  have w573381 : E.w740982 v = F.e j := by
    funext τ' k' μ
    simp only [w541013.w740982, w541013.w168529.e, w541013.w002086, v]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl, Finset.sum_eq_single_of_mem F.i (Finset.mem_range.2 F.w431157)]
      · simp
      · intro b _ hb
        simp [hb]
    · simp [hτ]
  have hm' : 1 ≤ F.m' := le_trans F.w562341 F.w206267
  rw [← w573381]
  refine hc E hE F.m' F.r v f hm' F.w713121 F.w881334 ?_ ?_ ?_ ?_ ?_
  · have h1 : (F.r : ℝ) ≤ F.m' := by exact_mod_cast F.r_le
    have h2 : E.Z ≤ E.Z ^ 3 := by
      calc E.Z = E.Z ^ 1 := (pow_one _).symm
        _ ≤ E.Z ^ 3 := pow_le_pow_right₀ w512847 (by norm_num)
    linarith [F.w713121]
  · intro τ' i'
    simp only [f]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  · rw [w573381]
    exact w346616.w205903.w608962 F j
  · rw [w573381]
    intro τ' k' μ
    simp only [w541013.w168529.e, w541013.w002086, w541013.v500975]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if k' < f F.τ j' then
        (E.w317654 j').indicator 1 μ else 0) (fun _ _ => zero_le) (Finset.mem_range.2 F.w431157))
      simp only [f, and_self, if_true]
      by_cases hk : k' < F.r
      · rw [if_pos hk]
        refine mul_le_of_le_one_left zero_le ?_
        rw [Real.toNNReal_le_one, div_le_one w921895, hA]
        exact le_trans (F.w228776 _) (F.w364546 _)
      · rw [F.w069606 (k' + j) (by omega)]
        simp
    · rw [if_neg hτ]
      exact zero_le
  · intro V
    unfold w541013.w454603
    have hf : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f x.1 x.2 = if x = (F.τ, F.i) then F.r else 0 := by
      intro x
      simp only [f, Prod.ext_iff]
    simp only [hf]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end w920300.w541013.w262893.w599604.w543356

end
