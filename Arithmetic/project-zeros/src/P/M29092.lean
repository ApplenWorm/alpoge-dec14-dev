module

public import P.M32793

@[expose] public section

noncomputable section

open MeasureTheory

namespace w920300.w716291.w276905

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w490526 (E : w541013 L) (j : ℕ) :
    E.w317654 j = Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346) := by
  have hmono : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ E.g.w751549.le
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) E.g.w890138.le
  have h := hmono.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have hN : 1 ≤ E.N₁ := le_trans (by norm_num) E.w477225
  have e1 : E.w368455 j = E.g.β * Real.exp (((j * E.N₁ : ℕ) : ℝ) * E.g.η) := by
    simp only [w541013.w368455]; push_cast; ring_nf
  have e2 : E.w368455 j * Real.exp E.w348346 =
      E.g.β * Real.exp ((((j + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) := by
    have hle : 1 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
    simp only [w541013.w368455, w541013.w348346]
    rw [Nat.cast_sub hle, mul_assoc, ← Real.exp_add]
    push_cast; ring_nf
  rw [e2, e1]
  refine Eq.trans ?_ h
  ext μ
  simp [w541013.w317654, w541013.v205952, w883580.w566519.w158275, Finset.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Order.succ_eq_add_one, and_assoc, and_left_comm]

theorem w979537 (E : w541013 L) (j : ℕ) : 0 < E.w368455 j := by
  unfold w541013.w368455; exact mul_pos E.g.w751549 (Real.exp_pos _)

theorem w147623 (E : w541013 L) : E.w368455 0 = E.g.β := by
  simp [w541013.w368455]

theorem w942752 (E : w541013 L) (j : ℕ) :
    E.w368455 (j + 1) = E.w368455 j * Real.exp E.w348346 * Real.exp E.g.η := by
  simp only [w541013.w368455, w541013.w348346, mul_assoc, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

theorem w053265 (E : w541013 L) {i i' : ℕ} (h : i < i') : E.w368455 i < E.w368455 i' := by
  unfold w541013.w368455
  apply mul_lt_mul_of_pos_left _ E.g.w751549
  apply Real.exp_lt_exp.2
  have hN : (0 : ℝ) < E.N₁ := by have := E.w477225; positivity
  have hi : (i : ℝ) < i' := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right hi (mul_pos hN E.g.w890138)
  nlinarith

theorem w813408 (E : w541013 L) {i i' : ℕ} (h : i ≤ i') : E.w368455 i ≤ E.w368455 i' := by
  rcases h.lt_or_eq with h | h
  · exact (w053265 E h).le
  · rw [h]

theorem w428031 (E : w541013 L) (j k : ℕ) :
    E.w368455 (j + k * E.m₁) = (E.P : ℝ) ^ k * E.w368455 j := by
  have hP : (0 : ℝ) < E.P := by exact_mod_cast E.p.1.P.prop.pos
  have hm := E.w484530
  unfold w541013.w368455
  have e : ((j + k * E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + k * Real.log E.P := by
    push_cast
    rw [show ((E.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) from rfl, ← hm]; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]; ring

theorem w770115 (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h hx.le
  nlinarith

theorem w366796 (E : w541013 L) (M : ℕ) :
    (Real.exp E.w348346 * Real.exp E.g.η - 1) * ∑ j ∈ Finset.range M, E.w368455 j = E.w368455 M - E.g.β := by
  induction M with
  | zero => simp [w541013.w368455]
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, w942752 E M]; ring

theorem w938635 {A B : ℕ → ℝ} (hAB : ∀ i i', i < i' → B i' < A i) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (s : Finset ℝ) (M : ℕ) :
    ((Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j))).card ≤ s.card := by
  classical
  have hsub : (Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j)) ⊆
      s.biUnion (fun v => (Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))) := by
    intro j hj
    obtain ⟨w493926, v, w573381, h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨v, w573381, Finset.mem_filter.2 ⟨w493926, h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ v ∈ s, ((Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))).card
      ≤ ∑ _v ∈ s, 1 := Finset.sum_le_sum fun v _ => by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, w350689, w158765⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        by_contra w713276
        rcases lt_or_gt_of_ne w713276 with h | h
        · have := hAB _ _ (hφ h); linarith
        · have := hAB _ _ (hφ h); linarith
    _ = s.card := by simp

theorem w294423 (E : w541013 L) {a₀ : ℝ} (ha : 0 < a₀) {i i' : ℕ} (hii : i < i') :
    Real.log (a₀ / E.w368455 i') < Real.log (a₀ / (E.w368455 i * Real.exp E.w348346)) := by
  have w800715 := w979537 E
  have w939195 : 1 < Real.exp E.w348346 := by
    have : 0 < E.w348346 := by
      unfold w541013.w348346
      have := E.w477225
      have h2 : (1 : ℝ) < E.N₁ := by exact_mod_cast this
      exact mul_pos (by linarith) E.g.w890138
    linarith [Real.add_one_le_exp E.w348346]
  have h1 : E.w368455 i * Real.exp E.w348346 < E.w368455 i' := by
    have h2 : E.w368455 (i + 1) ≤ E.w368455 i' := w813408 E hii
    have h3 : 1 < Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η, E.g.w890138]
    have h4 : 0 < E.w368455 i * Real.exp E.w348346 := mul_pos (w800715 i) (Real.exp_pos _)
    rw [w942752] at h2
    have := mul_lt_mul_of_pos_left h3 h4
    linarith
  apply Real.log_lt_log (div_pos ha (w800715 i'))
  rw [div_lt_div_iff₀ (w800715 i') (mul_pos (w800715 i) (Real.exp_pos _))]
  exact mul_lt_mul_of_pos_left h1 ha

theorem w308131 (E : w541013 L) {a₀ : ℝ} (ha : 0 < a₀) (s s' : Finset ℝ) (d M : ℕ) :
    ((Finset.range M).filter (fun j => ¬((∀ v ∈ s, v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨
        Real.log (a₀ / E.w368455 j) < v) ∧ (∀ v ∈ s', v < Real.log (a₀ / (E.w368455 (j + d) *
        Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 (j + d)) < v)))).card ≤ s.card + s'.card := by
  classical
  have hAB := fun i i' (h : i < i') => w294423 E ha h
  have c1 := w938635 (A := fun i => Real.log (a₀ / (E.w368455 i * Real.exp E.w348346)))
    (B := fun i => Real.log (a₀ / E.w368455 i)) hAB id strictMono_id s M
  have c2 := w938635 (A := fun i => Real.log (a₀ / (E.w368455 i * Real.exp E.w348346)))
    (B := fun i => Real.log (a₀ / E.w368455 i)) hAB (fun j => j + d) (fun a b h => Nat.add_lt_add_right h _) s' M
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  intro j hj
  obtain ⟨w493926, hn⟩ := Finset.mem_filter.1 hj
  rcases not_and_or.1 hn with h | h
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, w573381, h1, h2⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨w493926, v, w573381, h1, h2⟩)
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, w573381, h1, h2⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨w493926, v, w573381, h1, h2⟩)

end w920300.w716291.w276905
