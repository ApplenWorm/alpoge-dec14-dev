import P.M82182
import P.M25406

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.K
open Matrix MvPolynomial W W.w438850 A Filter Topology
theorem w140881 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {n : ℕ} (_ : n ≤ w608293) : w399838.w447439.w497977 (w399838.A 10 w608293) fun x => w580876 n x := by
  simp only [w580876]
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
theorem w346490 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e : ℕ} (_ : e ≤ w608293) {Y : ℝ → ℝ} (hy : w399838.w447439.w497977 (w399838.A 10 w608293) Y) : w399838.w447439.w497977 (w399838.A 22 w608293) fun x => v974390 e (Y x) := by
  simp only [v974390]
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact hy.mono (w399838.w693945.w743159 (by decide)) | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
theorem w322481 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e : ℕ} (_ : e ≤ w608293) {N Y B : ℝ → ℝ} (hn : w399838.w447439.w497977 (w399838.A 29 w608293) N) (hy : w399838.w447439.w497977 (w399838.A 29 w608293) Y) (hb : w399838.w447439.w497977 (w399838.A 29 w608293) B) :
    w399838.w447439.w497977 (w399838.A 40 w608293) fun x => w810668 e (N x) (Y x) (B x) := by
  simp only [w810668]
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact hy.mono (w399838.w693945.w743159 (by decide)) | exact hn.mono (w399838.w693945.w743159 (by decide)) | exact hb.mono (w399838.w693945.w743159 (by decide)) | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
theorem w682097 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e : ℕ} (l : e ≤ w608293) {Y : ℝ → ℝ} (hy : w399838.w447439.w497977 (w399838.A 10 w608293) Y) :
    w399838.w447439.w497977 (w399838.A 43 w608293) (fun x => Y x * (Y x * (e + 1) ^ e * Y x)) ∧ w399838.w447439.w497977 (w399838.A 43 w608293) fun x => w623347 e (Y x) x x := by
  simp only [w623347]
  constructor <;> repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact hy.mono (w399838.w693945.w743159 (by decide)) | exact (w346490 w774495 l hy).mono (w399838.w693945.w743159 (by decide)) | apply w322481 w774495 l | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
end w581521.w632733.K
namespace w581521.w632733.K
open Matrix MvPolynomial W W.w438850 A Filter Topology
theorem w581294 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (bs : w006228) (w159904 : w363655) (pr : w926680.w487890) (w807418 : w050716) (w511153 : w696546) (sd : w129353) {n : ℕ} (h0 : n ≤ w608293) :
    ∃ c ≤ w399838.A 43 w608293, w399838.w447439.w236842 (fun h : w632733.w831040 => h n) c := by
  obtain ⟨k, h1, hk⟩ : ∃ c ≤ w399838.A 43 w608293, ∀ e ≤ n, (∀ x : ℝ, x ≥ 0 → |w580876 n x * (w580876 n x * (e + 1) ^ e * w580876 n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |w623347 e (w580876 n x) x x| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => w682097 w774495 (l.trans h0) (w140881 w774495 h0)⟩
  refine ⟨k, h1, fun D r M w z Δ hn hM E β lam B w858269 hL Ξ w943557 => ?_⟩
  clear h1
  obtain ⟨cd, c⟩ := ex w159904 hL.1
  obtain ⟨w253539, w223984, y2, w501625, w822701⟩ := w147837 E hn hM
  have e1 : ((w580876 n Δ : ℕ) : ℝ) = w580876 n (Δ : ℝ) := by simp [w580876]
  have w763331 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have w109557 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.w667821 E bs w807418 pr sd w511153 w858269 hL w223984 y2 w501625 w822701 ?_ Ξ w943557 (le_trans ?_ ((le_abs_self _).trans ((hk _ w253539).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ w253539).1 _ w109557)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : w580876 n (Δ : ℝ) ≤ w580876 n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [w580876]
      gcongr <;> linarith
    have h2 : 0 ≤ w580876 n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize w580876 n (Δ : ℝ) = a, w580876 n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [w623347, w810668, v974390]
    gcongr <;> linarith
end w581521.w632733.K
