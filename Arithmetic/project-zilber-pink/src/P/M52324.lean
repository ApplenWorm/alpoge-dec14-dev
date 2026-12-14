module
public import P.M49943
public import P.M25000
public import P.M64431
public import P.M05123
public import P.M44968
public import P.M70872
public import P.M47195
public import P.M00286
public import P.M08896
public import P.M76368
public import P.M01626
public import P.M97267
public import P.M97531

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w334222 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := w933315 (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := w933315 ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := w933315 (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := w933315 u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem w178017.v753664.split {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w323743 ω S n q) (hq' : w323743 ω S n q')
    (w985840 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    (h : w.v753664 ω S n a q B e) :
    w.v753664 ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have w088852 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have w240723 : 0 ≤ v918804 S := by unfold v918804; positivity
  have w074126 : v918804 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold v918804
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, w437781, w750698, w094024, hXI, hIX⟩ := v265048.w731748 q q'
  have w336062 : w369767 Z := (w250976.1 w437781).1
  have w815779 : w369767 X' := (w250976.1 w437781).2.1
  have hst' := v265048.w523366 ha hσ θ
  have w168814 := v265048.w105884 hq hq'
  refine w178017.w249892 hst' (v265048.w257396 w437781) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, w435530, w496738⟩ :=
    h (fun α => v156606 (fun o => Z o α) (w136914 fun o => X' o α)) (v265048.w440379 w437781)
  have w523757 := v265048.w087676 w336062 hS0.le (fun α => (hq α).1) hcard
  have w674471 := v265048.w087676 w815779 hS0.le (fun α => (hq' α).1) hcard
  have w521087 : H (w886509 I) ≤ S ^ 2 := (w899499 w336062.1 w094024).trans w523757.1
  have w962607 : H (w886509 I') ≤ S ^ 2 := (w899499 w815779.1 hIX).trans w674471.1
  obtain ⟨y, hy, w892596⟩ := w.w537681 hreg hy₀ hB w336062.1 w815779.1 w523757.1 w674471.1 w521087 w962607 hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → w131897 → ZMod ((P : ℕ) ^ n),
      w098394 (4 * v918804 S) E (fun β => w136914 (v265048.w222983 Z X' β)) ∧
      (dist (w.A.w420401 P y) ((((w.A.w420401 P y₀ ⊞₂ θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂
          T • w457746 (w.A.res P) I) ⊞₂ θ • w457746 (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.A.w420401 P y) (w.v896483 P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have w134757 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    have w060946 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have w635415 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have w531659 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ v918804 S / 4 := fun α =>
      v265048.w808357 hS0 (Nat.cast_nonneg _) (w060946 α)
    have w010421 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ v918804 S / 4 := fun α =>
      v265048.w808357 hS0 (Nat.cast_nonneg _) (w635415 α)
    have w724704 : ∀ α, (q' α : ℝ) / q α ≤ v918804 S := fun α =>
      v265048.w458546 hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (w985840 α)
    obtain ⟨F, F', Q, Q', hU, w483802, w983376⟩ := v265048.w781077 w437781
      (fun α => v265048.w070487 w088852 (w060946 α)) (fun α => v265048.w070487 w088852 (w635415 α))
    have w076856 := v265048.w537398 hU w483802 w983376 (t := 4 * v918804 S) (fun α => (w531659 α).trans (by linarith))
      (fun α => (w010421 α).trans (by linarith))
    refine ⟨_, w076856, fun w926297 => ?_⟩
    obtain ⟨-, -, htP⟩ := w990789 (by linarith) ha hq (v265048.w440379 w437781)
    obtain ⟨w835137, w666066, w998374, E'', w005286⟩ := htP P hP
    obtain ⟨w905690, w487369⟩ := v265048.w575207 w437781 hU w483802 w983376
    have w011886 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have w528198 : ∀ t h : ℝ, 0 ≤ w001460 t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.A.w420401 P y₀) (w.v896483 P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have w813094 : ∀ α, v780494 (fun o => E'' α o ≠ F o α + F' o α) ≤ v918804 S + (v918804 S / 4 + v918804 S / 4 + v918804 S) :=
        fun α => (v265048.w552676 (E'' α) (w398963 _ (w136914 (v156606 (fun o => Z o α) (w136914 fun o => X' o α))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (w005286.2 α) ((w487369 α).trans (by linarith [w531659 α, w010421 α, w724704 α])))
      have w965006 := w.w016761 P w835137 w666066 w005286.1 w905690 (by positivity)
        (by linarith) w813094
      have w964068 : dist (w.v896483 P n (a P) E'') (w.v896483 P n (a P) (fun α o => F o α + F' o α)) ≤ S⁻¹ ^ 4 := by
        refine w965006.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (w528198 _ _)).trans ?_)
        exact w265178 w088852 (by positivity) (by linarith) w011886 w998374
      calc dist (w.A.w420401 P y₀) (w.v896483 P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.A.w420401 P y₀) (w.v896483 P n (a P) E'') +
              dist (w.v896483 P n (a P) E'') (w.v896483 P n (a P) (fun α o => F o α + F' o α)) := dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (w496738 P hP E'' w005286) w964068
    have w133356 : w369767 (v908891 F Q) := (w250976.1 hU).1
    have w329375 : w369767 (v908891 F' Q') := (w250976.1 hU).2.1
    have w789946 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => w531659 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact v265048.w883553 w088852 (Nat.cast_nonneg _) hcard)
    have w169844 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => w010421 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact v265048.w883553 w088852 (Nat.cast_nonneg _) hcard)
    have w729437 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have w846386 : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have w625571 : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (w851296 (w.core P).W' Z) (w851296 (w.core P).W' (v908891 F Q)) ≤ S⁻¹ ^ 6 :=
      (v265048.w029789 _ w336062 w133356 w483802 (w789946.trans w729437)).trans
        (v265048.w802669 w088852 (Finset.sum_nonneg fun α _ => by positivity) w789946 w846386 w523757.2)
    have w018422 : dist (w851296 (w.core P).W' X') (w851296 (w.core P).W' (v908891 F' Q')) ≤ S⁻¹ ^ 6 :=
      (v265048.w029789 _ w815779 w329375 w983376 (w169844.trans w729437)).trans
        (v265048.w802669 w088852 (Finset.sum_nonneg fun α _ => by positivity) w169844 w625571 w674471.2)
    have w438916 : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact w666066 α i μ
    have h3 := w.w379350 P w134757 (θ := θ) w835137 (fun α μ => w438916 α 0 μ) w438916 hd w336062.1 w815779.1 w750698 w094024 hXI hIX hU hη w018422
      (f := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n)))
      (f' := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n))) (τ' := v918804 S / 4) (by positivity)
      (by linarith)
      (fun α => (v265048.w886669 w483802 α).trans (w531659 α))
      (fun α => (v265048.w886669 w983376 α).trans (w010421 α))
    have h4 : 4 * S * Fintype.card σ * w001460 (2 * (v918804 S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (w528198 _ _)).trans ?_
      exact w265178 w088852 (by positivity) (by linarith) w011886 w998374
    have hsplit : w.v896483 P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) =
        w.v896483 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.v896483 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      w178017.w333059 w P w134757 (hst'.1 P hP).1 w076856.1
    rw [hsplit]
    have h2 := w334222 (w.A.w420401 P y₀) (w.v896483 P n (a P) (fun α o => F o α + F' o α))
      (θ • w851296 (w.A.res P) X') (T • w851296 (w.A.res P) Z) (T • w457746 (w.A.res P) I) (θ • w457746 (w.A.res P) I')
    have hfin := v265048.w595755 (f := f₀ P) w088852 θ.2 hθ
    have w895817 := dist_triangle4 (w.A.w420401 P y)
      ((((w.A.w420401 P y₀ ⊞₂ θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂ T • w457746 (w.A.res P) I) ⊞₂
        θ • w457746 (w.A.res P) I')
      ((((w.v896483 P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂
        T • w457746 (w.A.res P) I) ⊞₂ θ • w457746 (w.A.res P) I')
      (w.v896483 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.v896483 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := w895817.trans (add_le_add (add_le_add w926297 h2) h3)
    have w911673 := h5.trans (add_le_add (add_le_add le_rfl h1) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact w911673.trans hfin
  choose! E hE w005232 using key
  refine w.w890109 hreg (w990789 (by linarith) hst' w168814 (v265048.w257396 w437781)) hy le_rfl E hE
    hf₀ (by linarith) w435530 ?_
  exact v052466.w953472.mono ω w892596 le_rfl fun P hP hg => w005232 P hP hg

end w883580
