module

public import P.M15920

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w114802

theorem w902867 {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) (u w : α → ℕ)
    (h : ∀ x ∈ s, x ≠ a → u x = w x) : ∑ x ∈ s, u x + w a = ∑ x ∈ s, w x + u a := by
  rw [← Finset.add_sum_erase s u ha, ← Finset.add_sum_erase s w ha,
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
  ring

open Classical in
theorem w544661 (E : w541013 L) (g : w263970 L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : j < E.w646443) (v : ℕ) :
    E.v333875 (Function.update g τ (Function.update (g τ) j v)) + g τ j = E.v333875 g + v := by
  have hout := w902867 (Finset.mem_univ τ)
    (fun τ' => ∑ j' ∈ Finset.range E.w646443, Function.update g τ (Function.update (g τ) j v) τ' j')
    (fun τ' => ∑ j' ∈ Finset.range E.w646443, g τ' j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  have w660186 := w902867 (Finset.mem_range.mpr hj) (fun j' => Function.update (g τ) j v j')
    (fun j' => g τ j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  simp only [Function.update_self] at hout w660186
  unfold w920300.w541013.v333875
  omega

open Classical in
theorem w059324 (E : w541013 L) (m : ℕ) : ∀ (n : ℕ) (f : w263970 L), (∀ τ j, f τ j ≤ m) →
    E.v333875 f = n → ∃ F : ℕ → w263970 L, E.v524605 m n F ∧ ∀ τ, ∀ j < E.w646443, F n τ j = f τ j := by
  intro n
  induction n with
  | zero =>
    intro f _ w446516
    refine ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => Nat.zero_le _⟩, ?_⟩
    intro τ j hj
    unfold w920300.w541013.v333875 at w446516
    have h1 := (Finset.sum_eq_zero_iff.mp w446516) τ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_range.mpr hj)
    rw [h2]
    rfl
  | succ n ih =>
    intro f hf w446516
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.w646443 ∧ 0 < f τ j := by
      by_contra w713276
      push_neg at w713276
      have h0 : E.v333875 f = 0 := by
        unfold w920300.w541013.v333875
        exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j hj =>
          Nat.le_zero.mp (w713276 τ j (Finset.mem_range.mp hj))
      omega
    have w036682 := w544661 E f τ j hj (f τ j - 1)
    obtain ⟨f', hf'⟩ : ∃ f' : w263970 L, f' = Function.update f τ (Function.update (f τ) j (f τ j - 1)) := ⟨_, rfl⟩
    rw [← hf'] at w036682
    have w475648 : E.v333875 f' = n := by omega
    have w107972 : ∀ τ' j', f' τ' j' = if τ' = τ ∧ j' = j then f τ j - 1 else f τ' j' := by
      intro τ' j'
      rw [hf']
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    have w055867 : ∀ τ' j', f' τ' j' ≤ m := by
      intro τ' j'
      rw [w107972]
      split_ifs with h
      · have := hf τ j; omega
      · exact hf τ' j'
    obtain ⟨F', hC, hA⟩ := ih f' w055867 w475648
    have hnext : ∀ τ' j', Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)) τ' j' =
        if τ' = τ ∧ j' = j then F' n τ j + 1 else F' n τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    refine ⟨fun i => if i ≤ n then F' i else
      Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Nat.zero_le, if_true]
      exact hC.1
    · intro i hi
      by_cases w660186 : i < n
      · obtain ⟨τ', j', hj', heq⟩ := hC.2.1 i w660186
        refine ⟨τ', j', hj', ?_⟩
        simp only [show i + 1 ≤ n from w660186, show i ≤ n from w660186.le, if_true]
        exact heq
      · obtain rfl : i = n := by omega
        refine ⟨τ, j, hj, ?_⟩
        simp only [if_neg (Nat.not_succ_le_self i), if_pos (le_refl i)]
    · intro i hi τ' j'
      by_cases w660186 : i ≤ n
      · simp only [w660186, if_true]
        exact hC.2.2 i w660186 τ' j'
      · simp only [w660186, if_false]
        rw [hnext]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have h3 := hA τ' j' hj
          rw [w107972, if_pos ⟨rfl, rfl⟩] at h3
          have := hf τ' j'
          omega
        · exact hC.2.2 n le_rfl τ' j'
    · intro τ' j' hj'
      simp only [if_neg (Nat.not_succ_le_self n)]
      rw [hnext]
      have h3 := hA τ' j' hj'
      rw [w107972] at h3
      split_ifs at h3 ⊢ with h
      · obtain ⟨rfl, rfl⟩ := h
        omega
      · exact h3

end w114802

theorem v480167 (E : w541013 L) (m : ℕ) (f : w263970 L) (hf : ∀ τ j, f τ j ≤ m) :
    ∃ F : ℕ → w263970 L, E.v524605 m (E.v333875 f) F ∧ ∀ τ, ∀ j < E.w646443, F (E.v333875 f) τ j = f τ j :=
  w114802.w059324 E m _ f hf rfl

theorem w987675 (E : w541013 L) {f g : w263970 L} (h : ∀ τ, ∀ j < E.w646443, f τ j = g τ j) : E.v500975 f = E.v500975 g := by
  funext τ k μ
  unfold w920300.w541013.v500975
  exact Finset.sum_congr rfl fun j hj => by rw [h τ j (Finset.mem_range.mp hj)]

theorem w544636 (E : w541013 L) {f g f' g' : w263970 L} (h : ∀ τ, ∀ j < E.w646443, f τ j = g τ j)
    (h' : ∀ τ, ∀ j < E.w646443, f' τ j = g' τ j) (hT : E.w431501 f f') : E.w431501 g g' := by
  intro x y hx hy h1 h2
  exact hT x y hx hy (by rwa [h x.1 x.2 hx]) (by rwa [h' y.1 y.2 hy])

end w920300.w541013.w983074

end
