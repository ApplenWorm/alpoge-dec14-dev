module
public import P.M18792
public import P.M46626
public import P.M26279
public import P.M09204

@[expose] public section

noncomputable section
namespace w387988.w898504.w673054
open Finset Real w291805
open scoped Classical

private lemma w144088 {Ω : Type} (μ : w403676 Ω) (hμ : μ.w249543) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.w987722 E ≤ μ.w987722 F := by
  unfold w403676.w987722
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma w931818 {Ω : Type} (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem w425301 (w727006 : w003576) (ε : ℝ) (hε : 0 < ε) (w316566 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : w403676 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.w249543 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.w987722 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.w987722 (fun ω => A (c ω) (Z ω)) * μ.w987722 (fun ω => B (V ω))) →
    μ.w321621 W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.w987722 (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.w987722 (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.w974530 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.w987722 (fun ω => c ω = l) *
        w754288 (μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l)) +
        μ.w987722 (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, w036753, hW⟩ := w136416.w417485 ε hε w316566
  refine ⟨θ, hθ, w036753, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind w557112 r R hR hrR hneg w849972 η hη
  have hw' := hμ.1
  have w599816 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have w144612 : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := w361104.w814726 (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.w987722 (fun ω => (R : ℤ) < V ω) with w032782
  have hw0 : 0 ≤ w := w931818 μ hμ _
  have w162378 : w ≤ θ := (w361104.w749940 μ hw' fun ω _ h => by omega).trans w849972
  have hM : ∀ l, 0 ≤ μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l) ∧
      μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (w931818 μ hμ _) (w931818 μ hμ _), div_le_one_of_le₀ ?_ (w931818 μ hμ _)⟩
    exact w144088 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (w754288 (μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 w162378 hη
  choose t q w846707 w038255 w190203 w094685 hbound using hex
  have step : ∀ j ∈ range R, μ.w974530 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => w451164.w896841 w727006 μ Z V c W hμ w557112 _ t q w846707 w038255 w190203 w094685
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have w492108 : ∑ l ∈ μ.supp.image c, μ.w987722 (fun ω => c ω = l) = 1 := by
    have := w520756.w745182 μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold w403676.w987722
    simpa using hμ.2
  have w443008 : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.w987722 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.w987722 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.w987722 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.w987722 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.w987722 (fun ω => c ω = l) * (3 * ε / 256 * (w754288
        (μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.w987722 (fun ω => c ω = l) with hm
    set A := μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with w880115
    set P := A / m with w481624
    have hm0 : 0 ≤ m := w931818 μ hμ _
    have w671926 : 0 ≤ A := w931818 μ hμ _
    have w106705 : A ≤ m := w144088 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ w106705) w671926
      · rw [w481624]; field_simp
    have w456038 : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (w846707 l).le (w038255 l).le]
    have w475049 : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [w038255 l] : 0 ≤ 1 - t l) (by linarith [w846707 l])]
    have w303567 : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (w190203 l).le (w094685 l).le]
    have w824431 : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [w094685 l] : 0 ≤ 1 - q l) (by linarith [w190203 l])]
    have Sc : ∑ j ∈ range R, (μ.w987722 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.w987722 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => w144088 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (w144612 _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have w238992 : (μ.w987722 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg w671926
    have w370334 : (μ.w987722 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left w849972 w671926
    have w565682 : (μ.w987722 fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have w971509 := w186853.w149257 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (w053390.v133787 R r (2 * R) (Z ω)))
    have w244269 := w186853.w149257 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (w053390.v133787 R r (2 * R) (Z ω + r)))
    have w753068 : ∑ j ∈ range R, (μ.w987722 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.w987722 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.w987722 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.w987722 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => w361104.w277544 μ hw' fun ω _ h => by
          have h1 := (w144612 _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((w144612 _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR w671926
      have w911673 := mul_le_mul_of_nonneg_left w238992 (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have w508236 : ∑ j ∈ range R, (μ.w987722 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.w987722 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.w987722 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.w987722 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.w987722 (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (w361104.w277544 μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (w361104.w277544 μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((w144612 _ _).mpr h')
        have h2 := (w144612 _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, w565682]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR w671926
      have w911673 := mul_le_mul_of_nonneg_left w370334 (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← w880115, ← hm, ← w481624] at hb
    have f1 := mul_le_mul_of_nonneg_right w753068 w456038
    have w207706 := mul_le_mul_of_nonneg_right Sc w303567
    have w816711 := mul_le_mul_of_nonneg_right w508236 w824431
    rw [hA] at f1 w207706 w816711
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (w754288 P + w) + η)) =
        R * m * (3 * ε / 256 * (w754288 P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.w987722 (fun ω => c ω = l) * (3 * ε / 256 * (w754288
        (μ.w987722 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.w987722 (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum w443008
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w492108, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end w387988.w898504.w673054
