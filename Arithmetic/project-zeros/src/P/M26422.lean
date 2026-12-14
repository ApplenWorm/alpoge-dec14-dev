module
public import P.M08298
public import P.M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w152014

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466

variable {w : w883580.w178017} {Γ : Type} [Fintype Γ]

theorem w765001 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w378970 {S S₁ δ : ℝ} (hS : 100 ≤ S) (hS₁ : 10 ^ 9 ≤ S₁) (w648064 : S₁ ≤ S) (hδ : 1 / S₁ ≤ δ)
    (hδ₁ : δ ≤ 1) (ω : v052466) (hΛ : S ^ 140 ≤ ω.Λ) {N : ℕ} (hN : 1 ≤ N) {y : w889322 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : v542217 y R D o) :
    v542217 (w889322.v361912 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  have w807230 : (0 : ℝ) < S₁ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w522544 : 0 ≤ δ := le_trans (by positivity) hδ
  have w463900 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  intro X hX
  have w598021 : ∀ i : Fin N, w369767 fun o => X o i := fun i =>
    ((w834876 (E := fun i o => X o i)).1 hX).1 i
  have h' : ∀ i : Fin N, ∃ v, IsRat w.d v R D ∧ dist v (y.Y fun o => X o i) ≤ o := fun i => h _ (w598021 i)
  choose u hu hdu using h'
  have w221876 : 0 ≤ R := (hu ⟨0, by omega⟩).range.v827238 (w280452 w.A)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ S := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hRS : R ≤ S := by nlinarith
  have w868476 : D ≤ S := by
    have w911673 : 0 ≤ (N : ℝ) * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have w386953 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le w807230 w648064) hδ
  have w827815 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, w573381, w672845, -⟩ := w529899 w.w727006 ω hS w386953 hδ₁ Finset.univ hcard (u := u)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => w868476) w827815
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w573381 w672845
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have w751008 : (N : ℝ) * R + 1 ≤ S₁ := by nlinarith
  have w774704 : 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 w751008 (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨v, w573381.mono ?_ ?_, ?_⟩
  · nlinarith
  · have := mul_le_mul_of_nonneg_left w774704 (mul_nonneg (by positivity : (0 : ℝ) ≤ N) w463900)
    nlinarith
  · have hsum : dist (w381257 Finset.univ u) (w381257 Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * o := by
      refine (w765001 _ _ _).trans ?_
      calc ∑ i : Fin N, dist (u i) (y.Y fun o => X o i) ≤ ∑ _i : Fin N, o :=
            Finset.sum_le_sum fun i _ => hdu i
        _ = N * o := by simp
    have w631905 := dist_triangle v (w381257 Finset.univ u) (w381257 Finset.univ fun i : Fin N => y.Y fun o => X o i)
    show dist v (w381257 Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * (o + δ)
    nlinarith

end w920300.v477383.w152014
