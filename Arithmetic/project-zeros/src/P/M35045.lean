module

public import P.M40442
public import P.M70164
public import P.M72195
public import P.M76407
public import P.M73763

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766

open w883580 w357961 w357961.w080701 w903466

theorem w866976 (hS : w416668) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : w883580.w178017) (sc : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      w192698 k (w197611 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * (w197611 sc k hG he).T ^ 10 ≤ Q₀ →
        Real.log Q₀ ≤ (w197611 sc k hG he).T / 2 →
      ∀ (J : w.w514595 sc Q a) (J₀ : w.w514595 (w197611 sc k hG he) Q₀ a) (B : w131897 → ZMod Q) (B₀ : w131897 → ZMod Q₀)
        (X : w131897 → ZMod q), w369767 (v908891 B X) → w369767 (v908891 B₀ X) →
        dist (w831599 X (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B))
          (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) ≤ 3 / (4 * sc.T) := by
  obtain ⟨cF, hF⟩ := w920300.v476208.w868051 hS 6
  obtain ⟨w591178, hC⟩ := w468148.w181075 hS
  refine ⟨cF + w591178, fun k hk w sc g q₀ l L m a q _ w181343 hG he w224738 Q _ hQ w119461 Q₀ _ w686030 w938919 J J₀ B B₀ X
    hBX w840933 => ?_⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w216720 : (w197611 sc k hG he).T = 4 * sc.T := rfl
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w359129 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
  have hip : w530770 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, w568790, hq₀, w474728, w717807, hL, hm, hst, hle, hon, w054873, hq, -⟩ :=
      w181343.mono (show cF ≤ cF + w591178 by omega)
    exact hF w sc g hR w568790 q₀ hq₀ w474728 l L w717807 hL a m hm hst hle hon w054873 q hq Q hQ w119461 J B X hBX
  have w786234 : w530770 (J₀.Y (v156606 B₀ (w136914 X))) (w851296 w.A.tow058570 B₀) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, w568790, hq₀, w474728, w717807, hL, hm, hst, hle, hon, w054873, hq, -⟩ :=
      w224738.mono (show cF ≤ k by omega)
    refine (hF w _ g hR w568790 q₀ hq₀ w474728 l L w717807 hL a m hm hst hle hon w054873 q hq Q₀ w686030 w938919 J₀ B₀ X
      w840933).trans ?_
    rw [w216720]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ w404670.le (by linarith) 6)
  obtain ⟨S, Q₂, w558796, hST, w634621, w822100, w829011, w453254, w916961, ⟨J₂⟩, ⟨J', hJ'⟩, ⟨J₀', w713156⟩⟩ :=
    hC k (by omega) w sc g q₀ l L m a q (w181343.mono (by omega)) hG he w224738 Q w119461 Q₀ w938919 J J₀
  haveI := w558796
  obtain ⟨D, hD, w793388⟩ := w357961.w080701.w264918 (ZMod Q₂) hBX.1
  obtain ⟨D₀, w341762, w910560⟩ := w357961.w080701.w264918 (ZMod Q₂) w840933.1
  have w957931 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q₀ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le (by rw [w216720]; linarith) 10) w190203) w686030
  have w071167 : 4 * (q : ℝ) ≤ Q := by nlinarith
  have w711714 : 4 * (q : ℝ) ≤ Q₀ := by nlinarith
  have hr : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ w332728, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ
  have hr₀ : (q : ℝ) / Q₀ ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ w359129, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  obtain ⟨hU, w910240⟩ := w913717.w808165 J' J₂ hBX hD w793388 w829011 w916961 w071167 (o := (sc.T ^ 6)⁻¹)
    (by rw [hJ']; exact hip)
  obtain ⟨hU₀, w823724⟩ := w913717.w808165 J₀' J₂ w840933 w341762 w910560 w453254 w916961 w711714 (o := (sc.T ^ 6)⁻¹)
    (by rw [w713156]; exact w786234)
  rw [hJ', hST] at w910240
  rw [w713156, hST] at w823724
  have hn := w196524.w457924 hT S.w126749.le w634621 S.w282656.le w822100 (div_nonneg w190203 w332728.le) hr le_rfl
    (Real.log_natCast_nonneg Q) (by linarith)
  have hn₀ := w196524.w457924 hT S.w126749.le w634621 S.w282656.le w822100 (div_nonneg w190203 w359129.le) hr₀ le_rfl
    (Real.log_natCast_nonneg Q₀) (by rw [w216720] at w938919; linarith)
  have e1 := w889322.w576534 (w474631 J₂ q) _ X hU
  have e2 := w889322.w576534 (w474631 J₂ q) _ X hU₀
  rw [w144021] at e1 e2
  have h1 := w910240.trans hn
  have h2 := w823724.trans hn₀
  rw [← e1] at h1
  rw [← e2] at h2
  have h3 := (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have h4 : 3 / (8 * sc.T) + 3 / (8 * sc.T) = 3 / (4 * sc.T) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

end w920300.w614766
