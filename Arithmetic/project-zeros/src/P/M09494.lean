module

public import P.M65761
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L)

namespace w136497

open Classical

theorem w615966 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) : V.2 < E.w646443 ∧ E.w646443 ≤ V.2 + E.m₁ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
  have hx2 : x.2 < E.w646443 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hm := E.w132638
  have h1 := Nat.div_add_mod' (E.w646443 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.w646443 - 1 - x.2) (show E.m₁ > 0 by omega)
  simp only [w889942]
  omega

theorem w536720 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.w059872 V) : k * E.m₁ ≤ V.2 := by
  have h : k ≤ V.2 / E.m₁ := by unfold w059872 at hk; omega
  exact (Nat.mul_le_mul h le_rfl).trans (Nat.div_mul_le_self _ _)

theorem w356419 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) {k : ℕ} (hk : k < E.w059872 V) :
    (E.w646443 - 1 - (V.2 - k * E.m₁)) / E.m₁ = k := by
  obtain ⟨h1, h2⟩ := w615966 E hV
  have h3 := w536720 E hk
  have hm := E.w132638
  have e : E.w646443 - 1 - (V.2 - k * E.m₁) = (E.w646443 - 1 - V.2) + k * E.m₁ := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem w850361 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) {k : ℕ} (hk : k < E.w059872 V) :
    E.w889942 (E.w811641 V k) = V := by
  have h3 := w536720 E hk
  have hq := w356419 E hV hk
  show (E.w196953⁻¹ ^ ((E.w646443 - 1 - (V.2 - k * E.m₁)) / E.m₁) * (E.w196953 ^ k * V.1),
      V.2 - k * E.m₁ + (E.w646443 - 1 - (V.2 - k * E.m₁)) / E.m₁ * E.m₁) = V
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only [inv_pow, inv_mul_cancel_left]
  · exact Nat.sub_add_cancel h3

theorem w213221 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) (f : w263970 L) :
    v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V) ≤ E.w454603 f V := by
  have hm := E.w132638
  have hT := w615966 E hV
  have e1 : v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V) =
      ∑ k ∈ Finset.range (E.w059872 V), f (E.w811641 V k).1 (E.w811641 V k).2 := by
    unfold v349236.v601317.w686796
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold w582732
    exact if_pos (Finset.mem_range.mp hk)
  have hinj : ∀ a ∈ Finset.range (E.w059872 V), ∀ b ∈ Finset.range (E.w059872 V),
      E.w811641 V a = E.w811641 V b → a = b := by
    intro a ha b hb hab
    have ha' := w536720 E (Finset.mem_range.mp ha)
    have hb' := w536720 E (Finset.mem_range.mp hb)
    have h2 : V.2 - a * E.m₁ = V.2 - b * E.m₁ := congrArg Prod.snd hab
    have h4 : a * E.m₁ = b * E.m₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right (show 0 < E.m₁ by omega) h4
  rw [e1]
  calc ∑ k ∈ Finset.range (E.w059872 V), f (E.w811641 V k).1 (E.w811641 V k).2
      = ∑ x ∈ (Finset.range (E.w059872 V)).image (E.w811641 V), f x.1 x.2 := (Finset.sum_image (f := fun x => f x.1 x.2) hinj).symm
    _ ≤ E.w454603 f V := by
      unfold w454603
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h1 := w536720 E hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        w850361 E hV hk'⟩
      show V.2 - k * E.m₁ < E.w646443
      omega

def w381610 : Finset ((L ≃ₐ[ℚ] L) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range E.w646443 ×ˢ Finset.Icc 1 E.w646443)).filter (fun x => x.2.1 + x.2.2 * E.m₁ < E.w646443)

def w731852 (f : w263970 L) (x : (L ≃ₐ[ℚ] L) × ℕ × ℕ) : ℝ :=
  E.w368455 x.2.1 * (f (E.w196953 ^ x.2.2 * x.1) x.2.1 : ℝ) * f x.1 (x.2.1 + x.2.2 * E.m₁)

theorem w620408 (f : w263970 L) : E.v167553 f = E.w348346 * ∑ x ∈ w381610 E, w731852 E f x := by
  unfold v167553 w381610 w731852
  simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem w453558 : ∀ x ∈ w381610 E, E.w889942 (x.1, x.2.1 + x.2.2 * E.m₁) ∈ E.v908082 := by
  intro x hx
  simp only [w381610, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and] at hx
  exact Finset.mem_image.mpr ⟨(x.1, x.2.1 + x.2.2 * E.m₁),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hx.2⟩, rfl⟩

theorem w538344 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) (f : w263970 L) :
    ∑ k ∈ Finset.range (E.w059872 V),
        (E.w582732 f V k : ℝ) * E.w242356 f V k * (v349236.v601317.w686796 (E.w582732 f V) k : ℝ) =
      ∑ x ∈ (w381610 E).filter (fun x => E.w889942 (x.1, x.2.1 + x.2.2 * E.m₁) = V), w731852 E f x := by
  have hm := E.w132638
  have hT := w615966 E hV
  have step : ∀ k ∈ Finset.range (E.w059872 V),
      (E.w582732 f V k : ℝ) * E.w242356 f V k * (v349236.v601317.w686796 (E.w582732 f V) k : ℝ) =
        ∑ k' ∈ Finset.range k, (E.w582732 f V k : ℝ) * E.w368455 (V.2 - k * E.m₁) * E.w582732 f V k' := by
    intro k _
    simp only [v349236.v601317.w686796, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    by_cases hz : E.w582732 f V k' = 0
    · simp [hz]
    · have w721173 : E.w242356 f V k = E.w368455 (V.2 - k * E.m₁) := by
        unfold w242356
        exact if_neg fun h => hz (h k' (Finset.mem_range.mp hk'))
      rw [w721173]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (_ : ℕ) × ℕ => (E.w196953 ^ p.2 * V.1, V.2 - p.1 * E.m₁, p.1 - p.2))
    (fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => (⟨(E.w646443 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁ + x.2.2,
      (E.w646443 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := w536720 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have h3 : k * 1 ≤ k * E.m₁ := Nat.mul_le_mul le_rfl hm
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have ht := w850361 E hV (show k' < E.w059872 V by omega)
    unfold w811641 at ht
    rw [← hs] at ht
    simp only [w381610, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ht⟩
  · rintro ⟨τ, j, d⟩ hx
    simp only [w381610, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, w110546, w469865⟩, hc⟩, rfl⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_range, w059872, w889942]
    generalize (E.w646443 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : j + d * E.m₁ + q * E.m₁ = j + (d + q) * E.m₁ := by ring
    rw [e, Nat.add_mul_div_right _ _ (by omega)]
    generalize j / E.m₁ = r
    omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := w536720 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hn := w356419 E hV (show k' < E.w059872 V by omega)
    have e : k' + (k - k') = k := by omega
    dsimp only
    rw [hs, hn, e]
  · rintro ⟨τ, j, d⟩ hx
    simp only [w381610, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, w110546, w469865⟩, hc⟩, rfl⟩ := hx
    simp only [w889942]
    generalize (E.w646443 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : (q + d) * E.m₁ = q * E.m₁ + d * E.m₁ := add_mul _ _ _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [inv_pow, mul_inv_cancel_left]
    · dsimp only
      rw [e]
      omega
    · dsimp only
      omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := w536720 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hF : E.w196953 ^ (k - k') * (E.w196953 ^ k' * V.1) = E.w196953 ^ k * V.1 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk'.le]
    have w614456 : E.w582732 f V k = f (E.w196953 ^ k * V.1) (V.2 - k * E.m₁) := by
      unfold w582732
      exact if_pos hk
    have w300789 : E.w582732 f V k' = f (E.w196953 ^ k' * V.1) (V.2 - k' * E.m₁) := by
      unfold w582732
      exact if_pos (by omega)
    simp only [w731852, hs, hF, w614456, w300789]
    ring

end w136497

open Classical in
theorem w183667 (f : w263970 L) :
    E.w348346 * ∑ V ∈ E.v908082, ∑ k ∈ Finset.range (E.w059872 V),
      (E.w582732 f V k : ℝ) * E.w242356 f V k * (v349236.v601317.w686796 (E.w582732 f V) k : ℝ) = E.v167553 f := by
  rw [w136497.w620408 E f, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => E.w889942 (x.1, x.2.1 + x.2.2 * E.m₁)) (w136497.w453558 E)]
  congr 1
  exact Finset.sum_congr rfl fun V hV => w136497.w538344 E hV f

theorem w995063 (f : w263970 L) {F : ℕ} (hF : ∀ V, E.w454603 f V ≤ F) :
    E.w348346 * ∑ V ∈ E.v908082, ∑ j ∈ Finset.range F, E.w784329 f V j + E.v167553 f -
        E.w348346 * (E.g.β / E.sc.T * ∑ V ∈ E.v908082, (E.w454603 f V : ℝ)) ≤
      E.w348346 * ∑ V ∈ E.v908082, ∑ k ∈ Finset.range (E.w059872 V), ∑ j ∈ Finset.range (E.w582732 f V k),
        E.w726304 f V k j := by
  have hβ := E.g.w751549
  have hP : (0 : ℝ) < (E.P : ℝ) := by
    have h5 : 5 ≤ E.P := E.w982104
    exact_mod_cast (show 0 < E.P by omega)
  have ht : 0 < E.g.β / E.sc.T := div_pos hβ (by linarith [E.sc.w487912])
  have w513829 : 0 ≤ E.w348346 := by
    unfold w348346
    have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
    exact mul_nonneg (by linarith) E.g.w890138.le
  have hμ : ∀ V k, 0 ≤ E.w242356 f V k := by
    intro V k
    have hl : 0 < E.w368455 (E.w811641 V k).2 := mul_pos hβ (Real.exp_pos _)
    unfold w242356
    split_ifs
    · exact div_nonneg hl.le hP.le
    · exact hl.le
  have key : ∀ V ∈ E.v908082,
      ∑ j ∈ Finset.range F, E.w784329 f V j +
          ∑ k ∈ Finset.range (E.w059872 V),
            (E.w582732 f V k : ℝ) * E.w242356 f V k * (v349236.v601317.w686796 (E.w582732 f V) k : ℝ) -
          E.g.β / E.sc.T * (E.w454603 f V : ℝ) ≤
        ∑ k ∈ Finset.range (E.w059872 V), ∑ j ∈ Finset.range (E.w582732 f V k), E.w726304 f V k j := by
    intro V hV
    simp only [w784329, w726304]
    have w853659 : ∀ i < E.w059872 V, 0 ≤ E.w242356 f V i := fun i _ => hμ V i
    have w328243 := v349236.v601317.w824107 (h := E.w059872 V) (f := E.w582732 f V) (μ := E.w242356 f V) w853659
    have w800715 : ∀ k ∈ Finset.range (E.w059872 V),
        ∑ j ∈ Finset.range (E.w582732 f V k),
            v349236.v601317.v466447 (E.w059872 V) (E.w582732 f V) (E.w242356 f V) k j -
          (E.w582732 f V k : ℝ) * (E.g.β / E.sc.T) ≤
        ∑ j ∈ Finset.range (E.w582732 f V k),
          v349236.v601317.w066827 (E.w059872 V) (E.w582732 f V) (E.w242356 f V) (E.g.β / E.sc.T) k j :=
      fun k _ => v349236.v601317.w781846 ht (hμ V k)
    have w130709 := Finset.sum_le_sum w800715
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at w130709
    have hc : (∑ k ∈ Finset.range (E.w059872 V), (E.w582732 f V k : ℝ)) =
        (v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V) : ℝ) := by
      simp [v349236.v601317.w686796]
    rw [hc] at w130709
    have hcs : (v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V) : ℝ) ≤ E.w454603 f V := by
      exact_mod_cast w136497.w213221 E hV f
    have hct := mul_le_mul_of_nonneg_left hcs ht.le
    have hσ : ∑ j ∈ Finset.range F, v349236.v601317.v754757 (E.w059872 V) (E.w582732 f V) (E.w242356 f V) j ≤
        ∑ j ∈ Finset.range (v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V)),
          v349236.v601317.v754757 (E.w059872 V) (E.w582732 f V) (E.w242356 f V) j := by
      rcases le_total F (v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V)) with hle | hle
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun j _ _ => v349236.v601317.w218546 w853659 j
      · have e := Finset.sum_range_add_sum_Ico
          (fun j => v349236.v601317.v754757 (E.w059872 V) (E.w582732 f V) (E.w242356 f V) j) hle
        have hz : ∑ j ∈ Finset.Ico (v349236.v601317.w686796 (E.w582732 f V) (E.w059872 V)) F,
            v349236.v601317.v754757 (E.w059872 V) (E.w582732 f V) (E.w242356 f V) j = 0 :=
          Finset.sum_eq_zero fun j hj => v349236.v601317.w381923 (Finset.mem_Ico.mp hj).1
        linarith
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← w183667 E f, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum w513829

end w920300.w541013

end
