import P.M23844
import P.M93023

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w839784
open w581521 w581521.w399875.w497977 Matrix Complex Metric Function
open w581521.N (v298013 w165337)
open w581521.N.w019269 (w508730 w863079 w356276 w496204)

def w476069 {X : Type} (S : Set X) (b : X → ℝ) (h : ∀ z ∈ S, 2 ≤ b z) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ k : ℕ, ∀ z ∈ S, ‖f z‖ ≤ b z ^ k}
  mul_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l, fun z u => (norm_mul _ _).trans_le
    ((mul_le_mul (a z u) (c z u) (norm_nonneg _) ((norm_nonneg _).trans (a z u))).trans_eq (pow_add _ _ _).symm)⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l + 1, fun z u =>
    have p := one_le_two.trans (h z u)
    (norm_add_le _ _).trans ((add_le_add ((a z u).trans (pow_le_pow_right₀ p le_self_add)) ((c z u).trans
      (pow_le_pow_right₀ p le_add_self))).trans ((mul_two _).ge.trans ((mul_le_mul_of_nonneg_left (h z u)
        (pow_nonneg (zero_le_one.trans p) _)).trans_eq (pow_succ _ _).symm)))⟩
  algebraMap_mem' t := (pow_unbounded_of_one_lt ‖t‖ one_lt_two).imp fun k a z u => a.le.trans (pow_le_pow_left₀ zero_le_two (h z u) k)
theorem v040221 {a : ℕ} {Y : Type} [Zero Y] {m : V a → Y} (p : ∀ z ∈ w229600 (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) {z} (u : z ∈ w229600 (3 / 4) a) :
    ∃ z' : V a, (∀ j, (z' j).im = (z j).im ∧ |(z' j).re| ≤ 1) ∧ m z' = m z := by
  have w855738 : ∀ j, Periodic ((w229600 (3 / 4) a).indicator m) (Pi.single j 1) := fun j z => by
    have e : z + Pi.single j 1 ∈ w229600 (3 / 4) a ↔ z ∈ w229600 (3 / 4) a := forall_congr' fun l => by
      rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    by_cases h : z ∈ w229600 (3 / 4) a
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p z h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have w794211 := Finset.sum_induction (s := Finset.univ) (fun j => (-round (z j).re) • (Pi.single j 1 : V a)) (Periodic _)
    (fun _ _ => Periodic.add_period) (periodic_with_period_zero _) (fun j _ => (w855738 j).zsmul _) z
  rw [show z + _ = fun j => z j - round (z j).re from funext fun j => by simp [Finset.sum_apply, Pi.single_apply, sub_eq_add_neg],
    Set.indicator_of_mem u, Set.indicator_of_mem (show _ ∈ w229600 (3 / 4) a from fun j => by simpa using u j)] at w794211
  exact ⟨_, fun j => ⟨by simp, by simpa using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩, w794211⟩

theorem v713283 (H : w947202) : w759576 := by
  intro D M R R' a q y T N G G' S₀ S₁ w281695 w443008 b nil eT w457948 fl
  have c0 : ∀ j, ad D.L ℂ (v337716 (w729349 (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := fun j =>
    (congrArg (ad D.L ℂ) (funext fun _ => ofReal_ratCast _)).trans (w747705.w600122 D.L (Rat.castHom ℂ) (N j)).symm
  have w209388 : ∀ u v w, ad D.L ℂ (w366591 N u) * ad D.L ℂ (w366591 N v) * ad D.L ℂ (w366591 N w) = 0 := fun u v w => by
    simp only [w366591, L.w963047, L.w758509, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, c0, ← map_mul, (nil.2.2 _ _ _).2, map_zero,
      smul_zero, Finset.sum_const_zero]
  have w648733 : ∀ j ζ, w366591 N (Pi.single j ζ) = ζ • v337716 (w729349 (N j)) := fun j ζ => by simp [w366591, Pi.single_apply]
  have w080042 : ∀ Z u, v337716 Z = w366591 N u → ad D.L ℝ Z ^ 3 = 0 := fun Z u e => Matrix.map_injective ofReal_injective
    (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ by
      rw [map_zero, map_pow, pow_three', show ofRealHom.mapMatrix _ = _ from (L.w108612 Z).symm, e, w209388])
  obtain ⟨g, eg⟩ : ∃ g : V a → w427199 D.n ℂ, ∀ u, D.e2 (w366591 N u) = g u := ⟨_, fun _ => rfl⟩
  have ga : ∀ u v X, g u * (g v * X) = g (u + v) * X := fun u v X => by
    rw [← eg, ← eg, ← eg, ← mul_assoc, ← w134017 ?_ (w209388 _ _ _) (w209388 _ _ _)]
    · simp only [w366591, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [w366591, L.w963047, L.w758509, c0]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map (sub_eq_zero.1 ((L.w343292 _ _).symm.trans
      ((congrArg _ (nil.2.2 i j i).1).trans L.w611040))) _).smul_left _).smul_right _
  have w586492 : g 0 = 1 := by rw [← eg, ← w638318 (D := D)]; simp [w366591]
  have w109143 : ∀ u, v298013 D (g u) := fun u => eg u ▸ (H.w109143 D).1 _ ((pow_three' _).trans (w209388 _ _ _))
  have w605533 : ∀ 𝓡 : Subalgebra ℂ (V a → ℂ), (∀ j, (· j) ∈ 𝓡) → (∀ i k, (G · i k) ∈ 𝓡) → ∀ u, w508730 𝓡 fun z => g u * (g (-z) * (G z * S₁)) :=
    fun 𝓡 h h' u => (w508730.const _).mul (w508730.mul (by simp only [← eg]; exact (w863079.v714144 (w863079.v480196 h) _).e2)
      fun i k => w496204 (h' i) fun l => 𝓡.algebraMap_mem (S₁ l k))
  obtain ⟨m, m1, w066881, w894543⟩ : ∃ m : V a → w427199 D.n ℂ, (∀ z ∈ w229600 (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) ∧ (∀ z ∈ w229600 (3 / 4) a,
      (∀ u, w508730 (w356276 z) fun z => g u * m z) ∧ m z * D.v132842 D.y₀ = m z ∧ w467740 (g z * m z) (y z)) ∧ ∀ u, ∃ k : ℕ, ∀ z ∈ w229600 (3 / 4) a,
        (∀ j, |(z j).re| ≤ 1) → ∀ i j, ‖(g u * m z) i j‖ ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) ^ k := by
    refine ⟨fun z => g (-z) * (G z * S₁), fun z u j => ?_, fun z u => ⟨w605533 _ (fun j => analyticAt_pi_iff.1 analyticAt_id j) fun i k =>
      (w457948.w464246 i k).1 z u, by rw [mul_assoc, Matrix.mul_assoc, (fl z u).1], ?_⟩, fun u => ?_⟩
    · beta_reduce
      rw [((w457948.w443008 z u).2 j).1, eT, ← one_smul ℂ (v337716 _), ← w648733, eg, Matrix.mul_assoc, ga, neg_add, neg_add_cancel_right]
    · have hy := w443008.2.1 (show z ∈ w229600 1 a from fun j => lt_trans (by norm_num) (u j))
      choose c hc using fun j => ((fl z u).2.1 (D.v132842 (y z) *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, w964983.P.w529629 hy])
      rw [ga, add_neg_cancel, w586492, one_mul]
      exact ⟨hy, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (((fl z u).2.1 _).2 ⟨v, rfl⟩), of fun i j => c j i,
        Matrix.ext fun i j => (congrFun (hc j) i).trans (by simp)⟩
    have s0 : ∀ z ∈ w229600 (3 / 4) a, ∀ j ∈ Finset.univ, 0 ≤ (z j).im + 1 := fun z u j _ => by linarith [u j]
    have s1 : ∀ z ∈ {z ∈ w229600 (3 / 4) a | ∀ j, |(z j).re| ≤ 1}, 2 ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) := fun z u =>
      le_trans (by linarith [Finset.sum_nonneg (s0 z u.1)]) (Real.add_one_le_exp _)
    choose k hk using w605533 (w476069 _ _ s1) (fun j => ⟨1, fun z u => (norm_le_abs_re_add_abs_im _).trans (le_trans (by
      have := Finset.single_le_sum (s0 z u.1) (Finset.mem_univ j)
      linarith [u.2 j, show |(z j).im| ≤ 1 + ∑ j, ((z j).im + 1) from abs_le.2 ⟨by linarith [u.1 j], by linarith⟩])
        ((Real.add_one_le_exp _).trans_eq (pow_one _).symm))⟩) (fun i l => ⟨R' + R', fun z u => (w457948.w779923 z u.1 u.2 i l).1.trans (by
      rw [pow_add, Real.exp_nat_mul]
      exact mul_le_mul (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (s1 z u) _))
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_add_of_nonneg_left zero_le_one)) _) (by positivity) (by positivity))⟩) u
    exact ⟨Finset.univ.sup (uncurry k), fun z v w i j => (hk i j z ⟨v, w⟩).trans (pow_le_pow_right₀ (one_le_two.trans (s1 z ⟨v, w⟩))
      (Finset.le_sup (f := uncurry k) (Finset.mem_univ (i, j))))⟩
  clear w605533 fl w457948 eT G G' S₀ S₁
  have up : ∀ z ∈ w229600 (3 / 4) a, ∀ j, ∀ ζ ∈ w391041, update z j ζ ∈ w229600 (3 / 4) a := fun z u j ζ v =>
    (forall_update_iff z fun _ w => -(3 / 4) < w.im).2 ⟨v, fun l _ => u l⟩
  have st : ∀ (S : Finset (Fin a)) j, j ∉ S → (∀ z ∈ w229600 (3 / 4) a, ∃ x, w467740 (g (S.piecewise 0 z) * m z) x) → ∀ z ∈ w229600 (3 / 4) a,
      v010796 (w729349 (N j)) ∧ ∃ β : ℂ → w295602 D.n ℝ, Set.MapsTo β w808137 D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) w808137 ∧
        ∀ ζ ∈ w391041, w467740 (g ((insert j S).piecewise 0 z) * m (update z j ζ)) (β (Periodic.qParam 1 ζ)) := fun S j n h z u => by
    obtain ⟨k, hk⟩ := w894543 ((insert j S).piecewise 0 z)
    refine w207069 H (w080042 _ _ ((one_smul ℂ _).symm.trans (w648733 j 1).symm)) (k := k)
      (C := Real.exp (2 + ∑ l ∈ Finset.univ \ {j}, ((z l).im + 1)) ^ k) (fun ζ v => ⟨fun i l => ?_, ?_,
        by rw [mul_assoc, (w066881 _ (up z u j ζ v)).2.1], ?_⟩) fun ζ v i l => ?_
    · exact (AnalyticAt.differentiableAt ((w066881 _ (up z u j ζ v)).1 _ i l)).comp ζ (hasDerivAt_update z j ζ).differentiableAt
    · rw [← m1 _ (up z u j ζ v) j, show update z j (ζ + 1) = update z j ζ + Pi.single j 1 from funext fun l => by
        by_cases c : l = j <;> simp [c]]
    · rw [← w648733, eg, ga, show Pi.single j ζ + _ = S.piecewise 0 (update z j ζ) from funext fun l => by
        by_cases c : l = j <;> by_cases d : l ∈ S <;> simp [c, d, n]]
      exact h _ (up z u j ζ v)
    · have w := up z u j ζ (lt_trans (by norm_num) v)
      obtain ⟨z', e1, e2⟩ := v040221 m1 w
      rw [← e2, Real.exp_nat_mul, ← mul_pow, ← Real.exp_add]
      refine (hk z' (fun l => (w l).trans_eq (e1 l).1.symm) (fun l => (e1 l).2) i l).trans_eq (congrArg (Real.exp · ^ k) ?_)
      simp only [(e1 _).1, apply_update (fun _ (w : ℂ) => w.im + 1), Finset.sum_update_of_mem (Finset.mem_univ j)]
      ring
  have cs : ∀ S : Finset (Fin a), ∀ z ∈ w229600 (3 / 4) a, ∃ x, w467740 (g (S.piecewise 0 z) * m z) x := fun S => S.induction_on
    (fun z u => ⟨y z, by rw [Finset.piecewise_empty]; exact (w066881 z u).2.2⟩) fun j S n h z u => (st S j n h z u).2.elim fun β w =>
      ⟨_, by simpa only [update_eq_self] using w.2.2 _ (u j)⟩
  have al := fun j => st _ j (Finset.notMem_erase j Finset.univ) (cs _)
  have c1 := cs Finset.univ
  have w140793 : ∀ (j : Fin a) (z : V a), (insert j (Finset.univ.erase j)).piecewise (0 : V a) z = (0 : V a) := fun j z => funext fun l =>
    Finset.piecewise_eq_of_mem _ _ _ (Finset.subset_insert_iff.2 subset_rfl (Finset.mem_univ l))
  simp only [w140793, Finset.piecewise_univ, w586492, one_mul] at al c1
  choose! x hx using c1
  have h0 : ∀ z : V a, (∀ j, 0 ≤ (z j).im) → z ∈ w229600 (3 / 4) a := fun z u j => lt_of_lt_of_le (by norm_num) (u j)
  refine ⟨fun j => (al j 0 (h0 0 fun _ => le_rfl)).1, fun z u => ?_⟩
  let s : V a := fun j => (z j).re
  have ch : ∀ S : Finset (Fin a), w581521.H.Eqv D ((2 ^ R * 2 ^ R) ^ S.card) (x s) (x (S.piecewise z s)) := fun S => S.induction_on
    (by rw [Finset.piecewise_empty, Finset.card_empty, pow_zero]; exact w106001) fun j S n h => by
      have p : ∀ l, 0 ≤ (S.piecewise z s l).im := fun l => S.piecewise_cases (p := fun w : ℂ => 0 ≤ w.im) z s (u l).2 le_rfl
      obtain ⟨β, w747348, w583709, w462446⟩ := (al j _ (h0 _ p)).2
      have l : ball (0 : ℂ) 2 ⊆ w808137 := ball_subset_ball (le_trans (by linarith [Real.two_le_pi]) (Real.add_one_le_exp _))
      have k : ∀ ζ : ℂ, 0 ≤ ζ.im → x (update (S.piecewise z s) j ζ) = β (Periodic.qParam 1 ζ) ∧ ‖Periodic.qParam 1 ζ - 0‖ ≤ 2 / 2 := fun ζ v =>
        have w : ζ ∈ w391041 := lt_of_lt_of_le (by norm_num) v
        ⟨(w462446 ζ w).eq H (hx _ (up _ (h0 _ p) j ζ w)), by simpa [Periodic.qParam] using (w213170 (w := 0)).2 v⟩
      rw [Finset.card_insert_of_notMem n, pow_succ, Finset.piecewise_insert, (k _ (u j).2).1]
      refine w149456 (by positivity) (by positivity) h ?_
      rw [← update_eq_self j (S.piecewise z s), (k _ (p j)).1]
      exact v224196 w281695 two_pos (w747348.mono_left l) (w583709.mono l) (k _ (p j)).2 (k _ (u j).2).2
  have c2 := ch Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at c2
  have eZ : v337716 (∑ j, (z j).re • w729349 (N j)) = w366591 N s := funext fun i => by simp [w366591, v337716, s, Finset.sum_apply]
  have t := fun w v => (hx w v).v159054 (w109143 s) (eg s ▸ eZ ▸ v029958 H (w080042 _ _ eZ) (hx w v).1)
  have w915672 := w921794 (L.w445618 D (∑ j, (z j).re • w729349 (N j))).1 c2
  have us := h0 s fun _ => le_rfl
  have w986091 := h0 z fun j => (u j).2
  rw [(w066881 s us).2.2.eq H (t s us)] at w915672
  have ln : Set.MapsTo (fun ζ : ℂ => ζ • s) (ball (1 / 2) 1) (w229600 1 a) := fun ζ v j => by
    have : |ζ.im| < 1 := by simpa using (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 v)
    simpa [s] using neg_lt_of_abs_lt ((abs_mul ζ.im (z j).re).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) this (u j).1))
  have w905775 := v224196 w281695 (β := fun ζ => y (ζ • s)) (t := 0) (t' := 1) one_pos (w443008.2.1.comp ln) (fun ζ v =>
    (w443008.2.2.1 _ (ln v)).comp (f := fun ζ : ℂ => ζ • s) (analyticAt_id.smul analyticAt_const)) (by norm_num) (by norm_num)
  rw [zero_smul, one_smul] at w905775
  have r : 4 ≤ R := le_trans (by norm_num) w281695.w942729.1
  have o : (1 : ℝ) ≤ 2 ^ R * 2 ^ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
  refine ⟨_, (t z w986091).1, (w225675 w281695.w942729.2 (by omega) (w066881 0 (h0 0 fun _ => le_rfl)).2.2.1 (t z w986091).1 b (one_le_mul_of_one_le_of_one_le o
    (one_le_pow₀ o)) (w149456 (by positivity) (by positivity) w905775 w915672)).trans (le_trans (mul_le_mul_of_nonneg_right ((pow_succ' _ _).ge.trans
      (pow_le_pow_right₀ o (Nat.succ_le_succ nil.1))) (by positivity)) (by exact_mod_cast v952775 r)), (t z w986091).to (eg _ ▸ w109143 _) ?_⟩
  rw [eg, ga, show _ + s = z from funext fun j => (add_comm _ _).trans ((congrArg _ (mul_comm _ _)).trans (re_add_im (z j)))]
  exact (w066881 z w986091).2.2
end w399838.v999912.w839784
