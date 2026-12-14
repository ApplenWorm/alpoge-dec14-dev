import P.M54950
import P.M86183
import P.M21861

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w480057 w114461 w220366)
open w439130.w181769 (v080436)

theorem w268401 : w945898 := by
  intro _ A d C s _ _ k z R Q hf hz hA w112801 hQ hk hR w463900 hD
  haveI : w181769.w488775 (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans
      (w181769.w488775.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := w181769.w412563.1 (w181769.w197660 h₀ 2) s w112801
  obtain ⟨_, _, _, anti⟩ := w181769.w412563.1 w181769.w705811 s w112801
  obtain ⟨ht, w326185, w308795⟩ := w181769.w412563.1 w181769.w580555 s w112801
  have hl : 2 ≤ s.lam := ht.trans w326185
  have w492462 : ((w220366 z R hf hz).w492462 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (w220366 z R hf hz).w492462 = k * R := by simp [w904492.v999155.w492462, w220366, w480057]
    rw [this, Nat.cast_mul]
    gcongr
  have w423081 := w181769.w412563.1 (w181769.w396236 hA h₀ 5
      (w181769.v836415 (by intro _ _; omega))) s w112801
    (w220366 z R hf hz) (w492462.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (w423081.v873474 (hdvd k Q hQ hk w463900)).mono
        (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (w308795.trans (this.trans p.2.1))
    have hc := v645675.w224038 (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := w480057 (M := (A.res p.1).M) hc (fun v => A.w420401 p.1 (z v)) R
      fun v => v746865.w267651 _ (hz v)
    have off : D.w932892 ((Q : ℤ), (1 : ℤ)) := w114461 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.v892529 ((Q : ℤ), (1 : ℤ)) = w512847 p.1 (v272779 k) D.z Q := by
      rw [w994040 p.1 hc (A.res p.1).mass D (fun v => v645675.w248672 _ v), ← D.w775319 off,
          Int.cast_one]
    have h₂ := w511303 p.1 hc D.z x Q
    have h₃ : s.w109547 5 ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((w220366 z R hf hz).H : ℝ) * (w220366 z R hf hz).w492462 ≤
          s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
