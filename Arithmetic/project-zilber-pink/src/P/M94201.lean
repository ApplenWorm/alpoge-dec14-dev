import P.M75789
import P.M46533
import P.M39413
import P.M58304
import P.M01579
import P.M92900
import P.M63070

set_option autoImplicit false
noncomputable section
namespace w299695.C
open w810138 w810138.w468798 w810138.v028199 w810138.v028199.w123946 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem w203253 (w055909 : w844193) (w364621 : w510821.w549130) (w513187 : w964836) (w030712 : w710860) : w008321 := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, w915672, w905775, w383179, w550517, w548892, w421463⟩ δ e V he ⟨𝒢, w979360, rfl⟩ T S v hT hS hc
  have al := w920401.A.w356135
  obtain ⟨F, f1, f2⟩ := w446852 𝒢
  obtain ⟨c, w456038, w475049⟩ := v959090 (g := g)
  obtain ⟨X, x1, w838305, w862646, w023185, w330657⟩ := v952775 al δ e (w284523 _ _ ▸ hb)
  have w419095 : ∀ t, sym (w074208 (τ t)) = τ t := fun t => w809892 (w383179 t).1.1
  have hs : ∀ t, w074208 (τ t) ∈ w624951 g := fun t => show sym _ ∈ w499241 g from (w419095 t).symm ▸ (w383179 t).1
  have cd : Fintype.card (w202744 g) = 16 * g ^ 4 := by simp; ring
  choose k w303567 w824431 using fun n : F => (w979360 n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => w550517 p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := v655071 (φ := fun (n : F) z => eval (w814753 M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    w925138 al w364621 K (y := fun t => w074208 (τ t)) (continuous_pi fun p => w915672.matrix_elem _ _)
    (fun t t' h => w905775 ((w419095 t).symm.trans ((congrArg sym h).trans (w419095 t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (w513187 g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * w814753 M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X w838305
      ((w055909 I L _ 0 _ 0).2.2.1 ((w055909 I L b δ 0 0).2.2.2.1 _ _ n.1 w421463 ((w824431 n).totalDegree_le.trans (w303567 n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [w145791 (w824431 n), w419095]
      simp [(w383179 t).2])
    (fun l a => (w055909 I L b 4 0 0).2.2.2.1 _ (fun (p : w612121 g) t => τ t p.1.1 p.1.2) (c l a) (fun p => w548892 _ _) (w456038 l a)) w862646
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [w475049, w419095, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (w791192 _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, w330657,
        ← w284523]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 w023185))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := w308778 (Q := fun d σ => (∀ P ∈ 𝒢, eval (w814753 M σ) P = 0) ∧ w646443 (w326220 d) (w018871 σ))
    (fun d z h => ⟨f2 _ h.1, (w475049 d z).1 h.2⟩) ((w030712 g).1.mem_nhds (hs _)) a3
  rw [w419095, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, w360779 _ _ _ this⟩

end w299695.C
