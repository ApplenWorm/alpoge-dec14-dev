import Mathlib
import P.M22590

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w112753

open Metric

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]

theorem w075893 (c : ∀ a, ℂ → J a → ℂ) (r η : ℝ) {U : Set ℂ} {N : ℝ} {K : Type}
    [Fintype K] (W : K → Set ℂ) (hN : (Fintype.card K : ℝ) ≤ N) (hU : U ⊆ ⋃ k, W k)
    (hW : ∀ k, v943885 c r η (W k) ∨ (W k).Subsingleton) : w310941 c r η U N := by
  refine ⟨Fintype.card K, fun j => W ((Fintype.equivFin K).symm j), hN, ?_, fun j => hW _⟩
  intro u hu
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hU hu)
  exact Set.mem_iUnion.2 ⟨Fintype.equivFin K k, by simpa using hk⟩

theorem w804660 (c : ∀ a, ℂ → J a → ℂ) (r η : ℝ) {U U' : Set ℂ} {N N' : ℝ}
    (h : w310941 c r η U N) (hU : U' ⊆ U) (hN : N ≤ N') : w310941 c r η U' N' := by
  obtain ⟨m, W, hm, hc, hW⟩ := h
  exact ⟨m, W, hm.trans hN, hU.trans hc, hW⟩

theorem w407454 (c : ∀ a, ℂ → J a → ℂ) (r η : ℝ) {U U' : Set ℂ} {N N' : ℝ}
    (h1 : w310941 c r η U N) (h2 : w310941 c r η U' N') : w310941 c r η (U ∪ U') (N + N') := by
  obtain ⟨m, W, hm, hc, hW⟩ := h1
  obtain ⟨m', W', hm', hc', hW'⟩ := h2
  refine w075893 c r η (Sum.elim W W') ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    linarith
  · rintro u (hu | hu)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hc hu)
      exact Set.mem_iUnion.2 ⟨Sum.inl k, hk⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hc' hu)
      exact Set.mem_iUnion.2 ⟨Sum.inr k, hk⟩
  · rintro (k | k)
    · exact hW k
    · exact hW' k

theorem w047408 (c : ∀ a, ℂ → J a → ℂ) (r η : ℝ) {U : Set ℂ}
    (h : v943885 c r η U ∨ U.Subsingleton) : w310941 c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => h⟩

theorem w324747 (c : ∀ a, ℂ → J a → ℂ) (r η : ℝ) (U : Set ℂ) {Λ : Type} (f : ℂ → Λ)
    (S : Finset Λ) (M N : ℝ) (hf : ∀ u ∈ U, f u ∈ S) (hM : (S.card : ℝ) ≤ M) (hN : 0 ≤ N)
    (w423081 : ∀ l ∈ S, w310941 c r η {u | u ∈ U ∧ f u = l} N) : w310941 c r η U (M * N) := by
  have h : ∀ l : S, w310941 c r η {u | u ∈ U ∧ f u = l} N := fun l => w423081 l l.2
  choose m W hm hc hW using h
  refine w075893 c r η (K := Σ l : S, Fin (m l)) (fun x => W x.1 x.2) ?_ ?_ ?_
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Nat.cast_sum]
    calc (∑ l : S, (m l : ℝ)) ≤ ∑ _l : S, N := Finset.sum_le_sum fun l _ => hm l
      _ = S.card * N := by simp
      _ ≤ M * N := mul_le_mul_of_nonneg_right hM hN
  · intro u hu
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hc ⟨f u, hf u hu⟩ ⟨hu, rfl⟩)
    exact Set.mem_iUnion.2 ⟨⟨⟨f u, hf u hu⟩, j⟩, hj⟩
  · intro x
    exact hW x.1 x.2

end

theorem w804458 (a x0 x1 : ℝ) (ha : 0 < a) :
    ∃ S : Finset ℤ, (S.card : ℝ) ≤ max (x1 - x0) 0 / a + 2 ∧
      ∀ x, x0 ≤ x → x ≤ x1 → ⌊x / a⌋ ∈ S := by
  refine ⟨Finset.Icc ⌊x0 / a⌋ ⌊x1 / a⌋, ?_, fun x h0 h1 => Finset.mem_Icc.2
    ⟨Int.floor_mono (div_le_div_of_nonneg_right h0 ha.le),
      Int.floor_mono (div_le_div_of_nonneg_right h1 ha.le)⟩⟩
  rw [Int.card_Icc]
  have e1 := Int.floor_le (x1 / a)
  have e0 := Int.lt_floor_add_one (x0 / a)
  have hmax : (x1 - x0) / a ≤ max (x1 - x0) 0 / a :=
    div_le_div_of_nonneg_right (le_max_left _ _) ha.le
  have w731517 : 0 ≤ max (x1 - x0) 0 / a := div_nonneg (le_max_right _ _) ha.le
  have hsub : (x1 - x0) / a = x1 / a - x0 / a := sub_div _ _ _
  set z := ⌊x1 / a⌋ + 1 - ⌊x0 / a⌋ with hz
  have hzr : (z : ℝ) ≤ (x1 - x0) / a + 2 := by
    rw [hz]
    push_cast
    linarith
  rcases le_or_gt 0 z with h | h
  · have h' : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h
    have h'' : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast h'
    rw [h'']
    linarith
  · rw [Int.toNat_eq_zero.2 h.le]
    simp only [Nat.cast_zero]
    linarith

end w099071.A.w112753

namespace w099071.A

open w099071.A.w112753

theorem w117727 : w099071.w027635 := by
  intro ι _ κ _ c r r' η η' U U' hr hη hU hc
  obtain ⟨t, ch, ht, hd, hb, h0, hl⟩ := hc
  refine ⟨t, ch, fun u hu => (ht u (hU hu)).trans hr, hd, hb, h0, fun u hu a => ?_⟩
  obtain ⟨l, hl'⟩ := hl u (hU hu) a
  exact ⟨l, hl'.trans hη⟩

theorem w077698 : w099071.w499398 := by
  intro ι _ κ _ c r r' η η' U U' N N' hr hη hU hN hc
  obtain ⟨m, W, hm, hcov, hW⟩ := hc
  refine ⟨m, W, hm.trans hN, hU.trans hcov, fun j => ?_⟩
  rcases hW j with h | h
  · exact Or.inl (w117727 ι κ c r r' η η' (W j) (W j) hr hη le_rfl h)
  · exact Or.inr h

theorem w278223 : w099071.w904453 := by
  intro ι _ κ _ c r η U U' N N' h1 h2
  exact w407454 c r η h1 h2

theorem w755257 : w099071.w659911 := by
  intro ι _ κ _ c r η m U N h
  choose mm W hm hc hW using h
  refine w075893 c r η (K := Σ j : Fin m, Fin (mm j)) (fun x => W x.1 x.2) ?_ ?_ ?_
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hm j
  · intro u hu
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hu
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hc j hj)
    exact Set.mem_iUnion.2 ⟨⟨j, k⟩, hk⟩
  · intro x
    exact hW x.1 x.2

end w099071.A
