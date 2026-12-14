module

public import P.M26907
public import P.M45037

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField

namespace w920300.w717963
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w155110 (w : w883580.Field.v690086.w178017 L) (p : v921748 L) :
    w.w866283 p = Real.log ((p.1.P : ℕ) : ℝ) / Module.finrank ℚ L := by
  simp only [Ext.w866283]
  rw [← Module.finrank_eq_card_basis w.b]

theorem w386240 (w : w883580.Field.v690086.w178017 L) (p : v921748 L) : 0 ≤ w.w866283 p := by
  rw [w155110]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem w668697 (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ)) ≤ 1 + Real.log M := by
  calc ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ))
      = (harmonic M : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

theorem w180836 (w : w883580.Field.v690086.w178017 L) (M : ℕ) (s : Finset (v921748 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) ≤ M) :
    ∑ p ∈ s, w.w866283 p / ((p.1.P : ℕ) : ℝ) ≤ Real.log M * (1 + Real.log M) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ P : Nat.Primes, P ∈ S ↔ (P : ℕ) ≤ M :=
    ⟨(Finset.range (M + 1)).preimage (fun P : Nat.Primes => (P : ℕ))
      (fun a _ b _ hab => Subtype.ext hab), fun _ =>
      (Finset.mem_preimage.trans Finset.mem_range).trans Nat.lt_succ_iff⟩
  let e : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), fun a b hab => Subtype.ext hab⟩
  have hsub : s ⊆ w883580.Field.v690086.w247074 (L := L) S :=
    fun p hp => (w883580.Field.v690086.w178594 S p).2 ((hS _).2 (hs p hp))
  have h := w883580.Field.v690086.w023617 (L := L) S (fun P => 1 / ((P : ℕ) : ℝ))
  have w260099 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc ∑ p ∈ s, w.w866283 p / ((p.1.P : ℕ) : ℝ)
      ≤ ∑ p ∈ w883580.Field.v690086.w247074 (L := L) S,
          w.w866283 p / ((p.1.P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg (w386240 w p) (Nat.cast_nonneg _))
    _ = ∑ P ∈ S.filter (fun P => w767388 L P),
          Real.log ((P : ℕ) : ℝ) * (1 / ((P : ℕ) : ℝ)) := by
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [w155110]
        ring
    _ ≤ ∑ P ∈ S, Real.log M * (1 / ((P : ℕ) : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (Finset.sum_le_sum fun P hP => ?_)
        · intro P _ _
          exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
        · have w551916 : (P : ℕ) ≤ M := (hS P).1 hP
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast P.2.pos) (by exact_mod_cast w551916)) (by positivity)
    _ = Real.log M * ∑ n ∈ S.map e, (1 / (n : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ Real.log M * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => by positivity)).trans (w668697 M)) w260099
        intro n hn
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hn
        exact Finset.mem_range.2 (Nat.lt_succ_of_le ((hS P).1 hP))

theorem w365637 (w : w883580.Field.v690086.w178017 L) (Q : ℕ) (s : Finset (v921748 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) = Q) : ∑ p ∈ s, w.w866283 p ≤ Real.log Q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using Real.log_natCast_nonneg Q
  · have hsub : s ⊆ w883580.Field.v690086.w247074 (L := L) {p₀.1.P} := fun p hp => by
      rw [w883580.Field.v690086.w178594, Finset.mem_singleton]
      exact Subtype.ext ((hs p hp).trans (hs p₀ hp₀).symm)
    have h := w883580.Field.v690086.w023617 (L := L) {p₀.1.P} (fun _ => (1 : ℝ))
    calc ∑ p ∈ s, w.w866283 p
        ≤ ∑ p ∈ w883580.Field.v690086.w247074 (L := L) {p₀.1.P}, w.w866283 p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => w386240 w p)
      _ = ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes).filter (fun P => w767388 L P),
            Real.log ((P : ℕ) : ℝ) * 1 := by
          rw [← h]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [w155110, mul_one]
      _ ≤ ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes), Real.log ((P : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P _ _ => by rw [mul_one]; exact Real.log_natCast_nonneg _)
      _ = Real.log Q := by
          rw [Finset.sum_singleton, mul_one, hs p₀ hp₀]

end w920300.w717963

end
