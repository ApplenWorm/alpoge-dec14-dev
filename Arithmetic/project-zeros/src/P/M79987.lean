module

public import P.M14356
public import P.M43692
public import P.M11702
public import P.M27845
public import P.M56326
public import P.M22994

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w268495.w006843
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Defs

variable {E : w541013 L}

open Classical in
def w819744 (F : E.w958371) : w263970 L :=
  fun τ' j => if j < E.w646443 ∧ E.w889942 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def w826070 (F : E.w958371) : w263970 L := w637528 F.τ F.i F.f + w637528 F.V.1 F.V.2 F.r

end Defs

section Lemmas

variable {E : w541013 L}

theorem w145253 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.w889942 (E.w889942 x) = E.w889942 x := by
  have hm : 0 < E.m₁ := E.w132638
  have hq : (E.w646443 - 1 - (E.w889942 x).2) / E.m₁ = 0 := by
    show (E.w646443 - 1 - (x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.w646443 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.w889942 (E.w889942 x) = (E.w196953⁻¹ ^ ((E.w646443 - 1 - (E.w889942 x).2) / E.m₁) * (E.w889942 x).1,
    (E.w889942 x).2 + (E.w646443 - 1 - (E.w889942 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem w488544 (F : E.w958371) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.w132638
  have hq : 0 < (E.w646443 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.w431157; omega) hm
  show F.i < F.i + (E.w646443 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.w646443 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem w709460 (F : E.w958371) : w354910.w662836 E.g F.m F.c := by
  unfold w958371.c
  refine w777362.w528179.w958108 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact w777362.w528179.w282824 E F.r (fun _ _ k => F.w364546 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact w777362.w528179.w221432 E F.r (fun _ _ => F.w208730) τ j k
  · split_ifs
    · rfl
    · exact w777362.w528179.w153292 E _ (F.r_le.trans hk) τ j

theorem w533861 (F : E.w958371) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : w819744 F τ j ≤ F.r := by
  unfold w819744
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem w630347 (F : E.w958371) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : w826070 F τ j ≤ F.r := by
  have hV := w488544 F
  have hf := F.w079639
  simp only [w826070, Pi.add_apply, w637528]
  split_ifs with h1 h2 h2
  · exfalso
    have e1 := h1.2
    have e2 := h2.2
    omega
  · omega
  · omega
  · omega

theorem w888495 (F : E.w958371) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    F.c τ k μ ≤ E.v500975 (w819744 F) τ k μ := by
  simp only [w958371.c, w541013.w740982, w541013.v500975]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hV : (τ, j) = F.V
  · rw [if_pos hV, zero_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · rw [if_neg hV]
    by_cases hc : j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k < F.r
    · have hg : w819744 F τ j = F.r := by
        unfold w819744
        rw [if_pos ⟨hc.1, hc.2.1, hV⟩]
      rw [if_pos (by rw [hg]; exact hc.2.2)]
      exact (mul_le_mul_of_nonneg_right
        (w777362.w528179.w282824 E F.r (fun _ _ k => F.w364546 k) τ j k)
        (zero_le)).trans_eq (one_mul _)
    · rw [w777362.w528179.w332230, if_neg hc, zero_mul]
      exact zero_le

theorem w918352 (F : E.w958371) : E.w431501 (w826070 F) (w819744 F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _ hfx hgy
  have hy : E.w889942 (c, d) = (c, d) ∧ (c, d) ≠ F.V := by
    unfold w819744 at hgy
    split_ifs at hgy with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hgy
  have hx : E.w889942 (a, b) = F.V := by
    simp only [w826070, Pi.add_apply, w637528] at hfx
    by_cases h1 : a = F.τ ∧ b = F.i
    · rw [h1.1, h1.2]
      rfl
    · rw [if_neg h1, zero_add] at hfx
      split_ifs at hfx with h2
      · have : (a, b) = F.V := Prod.ext h2.1 h2.2
        rw [this]
        exact w145253 (F.τ, F.i)
      · exact absurd rfl hfx
  rw [hx, hy.1]
  exact fun h => hy.2 h.symm

theorem w644780 (E : w541013 L) (τ₀ : L ≃ₐ[ℚ] L) (i f : ℕ) : E.v333875 (w637528 τ₀ i f) ≤ f := by
  classical
  unfold w541013.v333875 w637528
  calc (∑ τ, ∑ j ∈ Finset.range E.w646443, if τ = τ₀ ∧ j = i then f else 0)
      ≤ ∑ τ, if τ = τ₀ then f else 0 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ = τ₀
        · rw [if_pos h]
          calc (∑ j ∈ Finset.range E.w646443, if τ = τ₀ ∧ j = i then f else 0)
              ≤ ∑ j ∈ Finset.range E.w646443, if j = i then f else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j = i
                  · simp [h, hj]
                  · simp [hj]
            _ ≤ f := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp
        · simp [h]
    _ ≤ f := by
        rw [Finset.sum_ite_eq']
        simp

theorem w069576 (F : E.w958371) : E.v333875 (w826070 F) ≤ F.f + F.r := by
  have h1 := w644780 E F.τ F.i F.f
  have h2 := w644780 E F.V.1 F.V.2 F.r
  have he : E.v333875 (w826070 F) = E.v333875 (w637528 F.τ F.i F.f) + E.v333875 (w637528 F.V.1 F.V.2 F.r) := by
    simp only [w541013.v333875, w826070, Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem w315004 (F : E.w958371) :
    E.v333875 (w819744 F) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.w646443 * F.r) := by
  unfold w541013.v333875
  calc (∑ τ, ∑ j ∈ Finset.range E.w646443, w819744 F τ j) ≤ ∑ w354584 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.w646443, F.r :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => w533861 F τ j
    _ = _ := by simp

theorem w585331 (F : E.w958371) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.w454603 (w819744 F) V ≤ F.r := by
  classical
  unfold w541013.w454603
  calc (∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = V), w819744 F x.1 x.2)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = V),
          if V = x then F.r else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        unfold w819744
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have e : E.w889942 x = x := by simpa only [Prod.mk.eta] using h1.2.1
          exact h2 (hx'.symm.trans e)
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ F.r := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp

theorem w494306 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.w454603 f V ≤ E.v333875 f := by
  classical
  unfold w541013.w454603 w541013.v333875
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem w324177 (E : w541013 L) : (4 : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  linarith [w098739.w260679 E]

end Lemmas

theorem v776834 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (∀ τ j μ, F.c τ j μ ≤ E.v500975 (w819744 F) τ j μ) ∧ E.w431501 (w826070 F) (w819744 F) ∧
      (∀ V, E.w454603 (w826070 F) V ≤ 2 * F.r) ∧ (∀ V, E.w454603 (w819744 F) V ≤ 2 * F.r) ∧
      ((E.v333875 (w826070 F) + E.v333875 (w819744 F) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, w826070 F τ j ≤ F.m) ∧
      ∀ τ j, w819744 F τ j ≤ F.m := by
  refine ⟨0, fun E _ F => ?_⟩
  have hf := F.w079639
  have hr := F.r_le
  refine ⟨w888495 F, w918352 F, fun V => ?_, fun V => ?_, ?_, fun τ j => (w630347 F τ j).trans hr,
    fun τ j => (w533861 F τ j).trans hr⟩
  · have := (w494306 (w826070 F) V).trans (w069576 F)
    omega
  · have := w585331 F V
    omega
  · have w512847 := w324177 E
    have hG := w098739.w260679 E
    have hK := w098739.w341248 E
    have hs := w069576 F
    have hg := w315004 F
    have w677183 := F.w032480
    have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast hr
    have hfR : (F.f : ℝ) ≤ F.r := by exact_mod_cast hf
    have w048101 : (E.v333875 (w826070 F) : ℝ) ≤ F.f + F.r := by exact_mod_cast hs
    have w939040 : (E.v333875 (w819744 F) : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.w646443 * F.r) := by exact_mod_cast hg
    have hr0 : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ E.w646443 := Nat.cast_nonneg _
    have hKr : (E.w646443 : ℝ) * F.r ≤ E.Z / 2 * E.Z := mul_le_mul hK (hrR.trans w677183) hr0 (by linarith)
    have w424019 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.w646443 * F.r) ≤ E.Z / 4 * (E.Z / 2 * E.Z) :=
      mul_le_mul hG hKr (mul_nonneg hK0 hr0) (by linarith)
    push_cast
    nlinarith

theorem v377247 (hH : v690086.w416668 L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    E.w328791 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.w328791 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y := by
  intro k'
  obtain ⟨c, hc⟩ := w541013.w219536 hH k'
  refine ⟨c, fun E hE F => ?_⟩
  have w512847 := w324177 E
  have w677183 := F.w032480
  have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have w492960 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have w449104 : (F.r : ℝ) ≤ E.Z := hrR.trans w677183
    have h3 : 2 * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    push_cast
    linarith
  have hf := F.w079639
  have hr := F.r_le
  constructor
  · exact hc E hE F.m (2 * F.r) _ (w819744 F) F.w562341 F.w032480 F.m_le_n w492960
      (fun τ j => (w533861 F τ j).trans hr) (w709460 F) (w888495 F)
      (fun V => (w585331 F V).trans (by omega))
  · have w578199 : ∀ τ j, w637528 F.τ F.i F.f τ j ≤ F.m := fun τ j => by
      simp only [w637528]
      split_ifs
      · omega
      · exact Nat.zero_le _
    have key := hc E hE F.m (2 * F.r) (w139210.w197837 (w637528 F.τ F.i F.f)) (w637528 F.τ F.i F.f)
      F.w562341 F.w032480 F.m_le_n w492960 w578199
      (by rw [w139210.w196028]; exact w481474.w680212 E w578199)
      (fun τ j μ => by rw [w139210.w196028])
      (fun V => ((w494306 _ V).trans (w644780 E _ _ _)).trans (by omega))
    rw [w139210.w196028] at key
    exact key

end w920300.w541013.w268495.w006843

end
