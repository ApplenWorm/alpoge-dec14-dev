import P.M51469
import P.M33891

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362

section w844011
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : v420879 l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem v441415.w305471 {c : K} (h : v441415 c a ρ o) {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → w668408 c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [if_neg Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [if_pos rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.v620471 t t'.2, t, t'.1⟩

variable (A j) in
theorem w241092 (hc : A.c j ≠ 0) (h : w668408 (A.c j) 0 ρ) (S : v895175 p K F D) (d : S.Dir)
    (h0 : S.w579066 = (A.H j).v 0 ρ) (hw : v886155 A j 0 ρ o (S.w d)) : v949032 S d := by
  obtain ⟨w269957, w336326, hst⟩ := A.w748480 j
  simp only [if_neg hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : v441415 (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : K, t ≠ 0 → w553964 (S.w d (ι t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : K, ‖((w875373 (S.w d g) : ℤ) : K)‖ ≠ ‖τ‖ → D g / g - ι (w269957 * τ) ≠ 0 ∧
      Real.log (‖w269957‖ * max ‖((w875373 (S.w d g) : ℤ) : K)‖ ‖τ‖) ≤ w553964 (S.w d (D g / g - ι (w269957 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, w570428⟩ := w168223.w637924 _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, w456038, w475049, a1, a2⟩ := w168223.w309717 P (fun e => n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', w119288, w747348, w583709⟩ := w168223.w309717 Q (fun e => w570428 (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        w168223.w845359 P t k ∧ w168223.w845359 Q t k' := by
      have l1 := min_le_left ε ε'
      have w079641 := min_le_right ε ε'
      cases o
      · exact ⟨w475049, w119288, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, w583709 t (by linarith) t2⟩⟩
      · exact ⟨w456038, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), w747348 t t1 (by linarith)⟩⟩
    obtain ⟨r, w575353, -, -, r1, r2⟩ := hd.w305471 (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.v377247 h.2.1 hg (n := (k : ℤ) - k') w575353 r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (w168223.w660782 (A.H j).tov930451 σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((w875373 (S.w d g) : ℤ) : K)‖ = ‖(((k : ℤ) - k' : ℤ) : K)‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : w820043 (A.c j) 0 ρ o fun σ => D g / g - ι (w269957 * τ) ≠ 0 ∧
        Real.log (‖w269957‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) ≤ w553964 ((A.H j).v 0 σ (D g / g - ι (w269957 * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos w575353 p0 e] at r1
        simp at r1
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log w575353 r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff w575353 s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 w575353).1 (by linarith [t2.2]))⟩
      have w293545 := dom _ (r2 σ this.1 this.2).2
      exact w168223.w029687 (A.H j).tov930451 w269957 w336326 hst σ s g hg P Q (hs 0 σ s) k k' w293545.1 w293545.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.v601682 h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - ι (w269957 * τ) = x at *
    generalize Real.log (‖w269957‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) = L at *
    have w942729 : w820043 (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - w553964 (S.w d x)) / (|(w875373 (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, w915672⟩ := ((ev.v873474 w942729).v873474 (hw x x0)).v601682 h
    have w905775 := (lt_div_iff₀ (by positivity)).1 c2
    have w383179 := c1.2
    rw [w915672] at w383179
    nlinarith [neg_abs_le (w875373 (S.w d x) : ℝ)]
  refine ⟨w269957, w336326, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : w875373 (S.w d g) = 0
    · rw [hm]
      simp
    have w895501 : ((w875373 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((w875373 (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 w895501
    obtain ⟨w713276, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at w713276 hle
    have e1 : ((w875373 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F w269957 =
        algebraMap (PadicAlgCl p) F (((w875373 (S.w d g) : ℤ) : PadicAlgCl p) * w269957) := by
      rw [map_mul, map_intCast]
    have w062960 : ((w875373 (S.w d g) : ℤ) : PadicAlgCl p) * w269957 ≠ 0 := mul_ne_zero w895501 w336326
    rw [e1, w168223.w498303 S d
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 w062960) w713276, hconst _ w062960, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have w306972 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have w394062 : ‖((w875373 (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / w269957‖ := by
      by_contra w713276
      obtain ⟨hx, hle⟩ := hbound g hg (κ / w269957) w713276
      rw [mul_div_cancel₀ _ w336326] at hx hle
      have hle' : S.w579066 (algebraMap (PadicAlgCl p) F κ) ≤
          S.w579066 (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [w168223.w498303 S d w306972 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖w269957‖ * ‖κ / w269957‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 w336326)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have w895501 : ((w875373 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at w394062
      exact div_ne_zero hκ' w336326 w394062
    have w062960 : ((w875373 (S.w d g) : ℤ) : PadicAlgCl p) * w269957 ≠ 0 := mul_ne_zero w895501 w336326
    have hnorm : ‖((w875373 (S.w d g) : ℤ) : PadicAlgCl p) * w269957‖ = ‖κ‖ := by
      rw [norm_mul, w394062, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 w336326)]
    have e1 : ((w875373 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F w269957 =
        algebraMap (PadicAlgCl p) F (((w875373 (S.w d g) : ℤ) : PadicAlgCl p) * w269957) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((w875373 (S.w d g) : ℤ) : PadicAlgCl p) * w269957)
        ≠ 0 := (_root_.map_ne_zero _).2 w062960
    rw [e1]
    apply le_antisymm
    · rw [w168223.w498303 S d hm0 w306972, hconst _ w062960, hconst _ hκ', hnorm]
    · rw [w168223.w498303 S d w306972 hm0, hconst _ w062960, hconst _ hκ', hnorm]
end w844011

end w526362

end w439130.w057554
