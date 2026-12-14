import Mathlib
import P.M38989
import P.M16718
import P.M25400
import P.M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w897250

open Metric w099071.A.w112753

noncomputable section

theorem w102710 {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem w036643 {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ v017302 := fun z hz => by
  have := (w102710 hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def w686745 (w223984 : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ w223984 ≤ u.im ∧ u.im ≤ w223984 + 1}

theorem w139924 (w223984 : ℝ) : IsCompact (w686745 w223984) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|w223984| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |w223984| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases w223984 <;> linarith
    linarith

theorem w574011 (w911673 : w456837) (h7 : w791640) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ v017302, c a u α = w806145 g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ v017302, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ w253539 w223984 : ℝ,
      w310941 c r η (R ∩ {u | w253539 ≤ u.im ∧ u.im ≤ w223984})
        ((max (w223984 - w253539) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, w382981⟩ := h7 N δ g hg
  set w525533 := max κ 1 with w169478
  have w153385 : 1 ≤ w525533 := le_max_right _ _
  obtain ⟨w930921, w312752⟩ := w911673 μ w525533 m p
  have hθ : 0 < v384309 μ w525533 := w341088 μ w525533 w153385
  have w663229 : v384309 μ w525533 ≤ 1 := w987347 μ w525533 w153385
  have hε : 0 < v384309 μ w525533 * (1 / 4) / 2 := by positivity
  obtain ⟨t, w082701, htf, hcov⟩ := finite_cover_balls_of_compact (w139924 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * w930921) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι w513829 hc w713276 hr0 hr1 w458178 w387727 w253539 w223984
  have w463900 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ w458178]; linarith)
  have w815254 : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ w065344 ∈ R, w310941 c r η (ball w065344 (v384309 μ w525533 * (1 / 4) / 2))
      (w930921 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro w065344 w396909
    obtain ⟨w186312, w640889, w588651⟩ := w396909
    have w604305 : ball w065344 (3 * (1 / 4)) ⊆ v017302 := w036643 (by linarith)
    apply w312752 ι J c w065344 (1 / 4) r η hι w513829 (by norm_num) ?_ ?_ hr0 hr1 w458178 w387727
    · intro a α
      by_cases hz : ∃ u ∈ v017302, w806145 g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := w102710 hζ
        rw [abs_lt] at hr hi
        have w130827 : ζ ∈ w765278 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := w045430 _ _ _ _ _ _ _ (w382981 (w a α) hz ζ w130827) le_rfl (le_max_left κ 1)
        refine w066100 w099071.A.w567072.w755986 (by norm_num) (w036643 ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := w130827.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (w604305 hz')]
        exact hz z (w604305 hz')
    · intro a
      obtain ⟨α, u, hu, w235109⟩ := w713276 a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ v017302, w806145 g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have w130827 : w065344 ∈ w765278 := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, w789970, -⟩ := w382981 (w a α) hz w065344 w130827
      by_contra w264725
      push Not at w264725
      apply w789970
      refine w172624 (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (w604305 hz')]
      exact w264725 z hz'
  have w046396 : ∀ w223984 : ℝ, 1 ≤ w223984 → w310941 c r η (w686745 w223984)
      (max ((htf.toFinset.card : ℝ) * w930921) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro w223984 hy1
    let e := htf.toFinset.equivFin
    let w219048 : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((w223984 - 1 : ℝ) : ℂ) * Complex.I
    have w829029 : ∀ j, w219048 j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := w082701 (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [w219048] <;> linarith
    have hU := w755257 ι J c r η htf.toFinset.card
      (fun j => ball (w219048 j) (v384309 μ w525533 * (1 / 4) / 2))
      (fun _ => w930921 * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (w219048 j) (w829029 j))
    refine w804660 c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have w922698 : z - ((w223984 - 1 : ℝ) : ℂ) * Complex.I ∈ w686745 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov w922698)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((w223984 - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * w930921) 0
      nlinarith
  obtain ⟨S, hS, w898539⟩ := w804458 1 w253539 w223984 one_pos
  have := w324747 c r η (R ∩ {u | w253539 ≤ u.im ∧ u.im ≤ w223984}) (fun u => ⌊u.im / 1⌋) S
    (max (w223984 - w253539) 0 + 2) (max ((htf.toFinset.card : ℝ) * w930921) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => w898539 u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine w804660 c r η (w046396 (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end w099071.A.w897250
