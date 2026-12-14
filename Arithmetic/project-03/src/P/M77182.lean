module
public import P.M04994

@[expose] public section

noncomputable section
namespace w387988.w898504.w717033
open Finset Real
open scoped Classical

variable {Ω α : Type}

private theorem w583160 (μ : w403676 Ω) (s : Finset ℤ) (E : ℤ → Ω → Prop) [∀ k ω, Decidable (E k ω)] :
    ∑ k ∈ s, μ.w987722 (E k) = ∑ ω ∈ μ.supp, μ.w ω * (#(s.filter fun k => E k ω) : ℝ) := by
  unfold w403676.w987722
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : E k ω <;> simp [h]

private theorem w113615 (μ : w403676 Ω) (E : Ω → Prop) [DecidablePred E] (c : ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then c else 0) = c * μ.w987722 E := by
  unfold w403676.w987722
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h, mul_comm]

private theorem w119949 (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem w592394 (a : ℤ) (n : ℕ) : (Finset.Ico a (a + n)).card = n := by
  rw [Int.card_Ico]; omega

private theorem w970836 (a : ℤ) (n r R : ℕ) (w533920 : (R : ℤ) ≤ a) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (k < z ∧ ¬ k < z + v) ∧ P) : ℝ) ≤
      (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ v < -(r : ℤ) then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have w729378 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w408943 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => k < z ∧ ¬ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => k < z ∧ ¬ k < z + v)
    rw [w592394] at this
    exact_mod_cast this
  by_cases hz : (R : ℝ) < (z : ℝ)
  swap
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    have : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h
      simp only [Finset.mem_Ico] at hk
      omega
    rw [this, ite_eq_right (fun h => hz h.1), ite_eq_right hz]
    simp
  by_cases w573381 : v < -(r : ℤ)
  · rw [ite_eq_left ⟨hz, w573381⟩, ite_eq_left hz]
    linarith
  · have hsub : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) ⊆ Finset.Ico (z - r) z := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      omega
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Ico] at h1
    have h2 : (z - (z - r)).toNat = r := by omega
    rw [h2] at h1
    rw [ite_eq_right (fun h => w573381 h.2), ite_eq_left hz, zero_add]
    exact_mod_cast h1

private theorem w372491 (a : ℤ) (n r R : ℕ) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (¬ k < z ∧ k < z + v) ∧ P) : ℝ) ≤
      (if P ∧ a - R < v then (n : ℝ) else 0) +
        (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ (r : ℤ) < v then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have w729378 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w408943 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => ¬ k < z ∧ k < z + v)
    rw [w592394] at this
    exact_mod_cast this
  have hi1 : (0 : ℝ) ≤ if a - R < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have w264240 : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have w869122 : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) then (r : ℝ) else 0 := by split_ifs <;> linarith
  by_cases hz : (R : ℝ) < (z : ℝ)
  · by_cases w573381 : (r : ℤ) < v
    · rw [ite_eq_left (show (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v from ⟨hz, w573381⟩)]
      linarith
    · have hsub : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) ⊆ Finset.Ico z (z + r) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        omega
      have h1 := Finset.card_le_card hsub
      rw [Int.card_Ico] at h1
      have h2 : (z + r - z).toNat = r := by omega
      rw [h2] at h1
      have h3 : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ r := by
        exact_mod_cast h1
      rw [ite_eq_left hz]
      linarith
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    by_cases w573381 : a - R < v
    · rw [ite_eq_left w573381]
      linarith
    · have : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) = ∅ := by
        apply Finset.filter_false_of_mem
        intro k hk h
        simp only [Finset.mem_Ico] at hk
        omega
      rw [this]
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith

theorem w316341 (μ : w403676 Ω) (hμ : μ.w249543) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.w987722 (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.w987722 (fun ω => P (lam ω) (Z ω)) * μ.w987722 (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (w533920 : R ≤ a) (θ : ℝ) (hV₁ : μ.w987722 (fun ω => V ω < -(r : ℤ)) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.w987722 (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) ≤
      (n * θ + r) * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := w119949 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  have w259150 : (R : ℤ) ≤ (a : ℤ) := by exact_mod_cast w533920
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.w987722 (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        w583160 μ _ (fun k ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ) then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (w970836 (a : ℤ) n r R w259150 (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.w987722 (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) +
          r * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [w113615 μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)),
          w113615 μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.w987722 (fun ω => V ω < -(r : ℤ))) +
          r * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
    _ ≤ n * (μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = (n * θ + r) * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by ring

theorem w780661 (μ : w403676 Ω) (hμ : μ.w249543) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.w987722 (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.w987722 (fun ω => P (lam ω) (Z ω)) * μ.w987722 (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (θ : ℝ) (hV₂ : μ.w987722 (fun ω => (r : ℤ) < V ω) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.w987722 (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) ≤
      n * (μ.w987722 (fun ω => lam ω = l) * μ.w987722 (fun ω => (a : ℤ) - R < V ω)) +
        (n * θ + r) * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := w119949 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.w987722 (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        w583160 μ _ (fun k ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if lam ω = l ∧ (a : ℤ) - R < V ω then (n : ℝ) else 0) +
            (if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (w372491 (a : ℤ) n r R (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.w987722 (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω) +
          n * μ.w987722 (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
          r * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [w113615 μ (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω),
          w113615 μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω),
          w113615 μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.w987722 (fun ω => lam ω = l) * μ.w987722 (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.w987722 (fun ω => (r : ℤ) < V ω)) +
          r * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' _ => l' = l) (fun v => (a : ℤ) - R < v),
          hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
    _ ≤ n * (μ.w987722 (fun ω => lam ω = l) * μ.w987722 (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = _ := by ring

end w387988.w898504.w717033
