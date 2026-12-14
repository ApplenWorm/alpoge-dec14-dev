import P.M82182
import P.M39763

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.H.X
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)
theorem w965929 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e c₁ c₂ c₃ w319233 : ℕ} {c₄ : ℝ} (_ : e ≤ w608293) (_ : c₁ ≤ w608293) (_ : c₂ ≤ w608293) (_ : c₃ ≤ w608293) (s : |c₄| ≤ w608293) (_ : w319233 ≤ w608293) :
    w399838.w447439.w497977 (w399838.A 30 w608293) fun x => w462446 (w747348 e ((x + 2) ^ c₁ + x)) (w583709 c₂ c₃ w319233 ((x + 2) ^ c₁ + x)) |c₄| ((x + 2) ^ c₁ + x) := by
  obtain ⟨Y, hy, e⟩ : ∃ Y, w399838.w447439.w497977 (w399838.A 3 w608293) Y ∧ ∀ x, (x + 2) ^ c₁ + x = Y x := ⟨_, by
    show w399838.w447439.w497977 _ fun x => (x + 2) ^ c₁ + x
    repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide), fun _ => rfl⟩
  simp only [e, w747348, w583709, w462446]
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact hy.mono (w399838.w693945.w743159 (by decide)) | exact w399838.w447439.v780494 w774495 s | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
end w581521.w632733.H.X
namespace w581521.w632733.H.X
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)
theorem w635771 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w159904 : w363655) (w287158 : w192061) {n : ℕ} (h0 : n ≤ w608293) (cl : ∀ e ≤ n, ∃ c : ℝ, |c| ≤ w608293 ∧ w263970 e c) (rk : ∃ c ≤ w608293, w879198 c)
    (w022064 : ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : w846414 => h n) c) (pt : ∀ e ≤ n, ∃ c ≤ w608293, w806778 e c) (w384715 : ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : H.w206699 => h n) c) :
    ∃ c ≤ w399838.A 30 w608293, w399838.w447439.w236842 (fun h : w660818 => h n) c := by
  choose! c₃ s₃ pt using pt
  choose! c₄ s₄ cl using cl
  obtain ⟨w319233, s₅, rk⟩ := rk
  obtain ⟨c₁, s₁, w384715⟩ := w384715
  obtain ⟨c₂, s₂, w022064⟩ := w022064
  replace rk := fun D => rk D
  replace w384715 := fun D => w384715 D
  replace w022064 := fun D => w022064 D
  obtain ⟨c, s₀, hc⟩ : ∃ c ≤ w399838.A 30 w608293, ∀ e ≤ n, c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |w462446 (w747348 e ((x + 2) ^ c₁ + x)) (w583709 c₂ (c₃ e) w319233 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => ⟨w399838.w693945.v381367 s₁, w965929 w774495 (l.trans h0) s₁ s₂ (s₃ e l) (s₄ e l) s₅⟩⟩
  refine ⟨c, s₀, fun D D' r r' M M' w w' z z' Δ β β' lam w952561 B L ν hn hn' hM hM' w858269 w763331 w095620 E E' la la' => ?_⟩
  have en : v426578 D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₀ s₁ s₂ s₃ s₄ s₅ h0 w774495
  obtain ⟨h1, h2⟩ := hc (v426578 D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := w384715 D r M w z Δ hn hM E β lam B w858269 (w084376 la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := w384715 D' r' M' w' z' Δ hn' hM' E' β' w952561 B w858269 (w084376 la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex w159904 la.1
  obtain ⟨w576969, k'⟩ := ex w159904 la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have w109557 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have w042049 : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨w223984, y2, w501625⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have w822701 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have w372155 : w161148 Y (L * ν) := ⟨p0.trans w501625, p1.trans_le (Real.exp_le_exp.2 w501625)⟩
  have w556408 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans w223984) (l'.d0.2.2.trans w223984))
  have w885804 := w822701 (le_self_add.trans E.pos.2.2.2.2)
  have w319180 := w822701 (le_self_add.trans E'.pos.2.2.2.2)
  have w620099 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left w885804 a.cast_nonneg)
  have x1 : w161148 (w747348 (v426578 D) Y) _ := ((w372155.le (Nat.le_mul_of_pos_left ν w763331)).mul ((w161148.v236714 w556408).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (w822701 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (w620099 _)
  have w838305 : w161148 (w583709 c₂ (c₃ (v426578 D)) w319233 Y) _ := ((w161148.v376620 w556408).add (((((w161148.v376620 y2).add ((w161148.v376620 (w822701 hM')).mul ((w161148.v376620 (w822701 hM)).mul
    (w372155.le (Nat.le_mul_of_pos_right L w095620))))).add (.v376620 w885804)).v224196.pow le_rfl).v224196.pow le_rfl)).v224196.pow (w620099 _)
  have w617143 := x1.1
  have w020316 := w838305.1
  have w209388 := w372155.1
  have w574720 := abs_nonneg (c₄ (v426578 D))
  refine ⟨_, ?_, w249835.mono (w249835.mul (w249835.pow (w249835.mul x1.v246913 l.d0.2.1) w') (w249835.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    w339806 (w457090 w287158 k k' E E' (pt _ en) (cl _ en) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (w022064 D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 w763331)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 w838305 T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos w095620 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul w319180 (by linarith) (by linarith) w209388) (mul_le_mul w885804 w223984 w042049 w209388)).trans
      ((le_add_of_nonneg_right (mul_nonneg w574720 w209388)).trans (le_add_of_nonneg_right (mul_nonneg w209388 w209388)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul w319180 (by linarith) (by linarith) w209388) (mul_le_mul w885804 w223984 w042049 w209388))
      (mul_le_mul (le_abs_self _) w885804 w.cast_nonneg w574720)) (mul_le_mul w885804 w223984 w042049 w209388)
end w581521.w632733.H.X
