import P.M79855

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273.S MvPolynomial
open w175273 hiding w529675
open w810138 (w300491 w529675 w613553 w499241 w814753 w816164 w102747)
open w228282 (co w982834 w833695 v918804 w247873 w570889)
open w299695 (E Le w524132 v791119 w938564 w718892)
open w399838.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (w529675 g M))}

theorem v206528 (a : w481439) (go : w056784.w638137) (mu : w512818) : w097783 := fun g M r R lv w785716 => by
  classical
  have G := go g M (lv.mono (by norm_num) le_rfl)
  have l := G.good.w441847
  have H : w228282.v542856.v405338 := ⟨a.G.f.w586532, a.G.f.w524808, a.l.w057649, a.l.w051665, a.l.w176739, a.l.w751528⟩
  have w841755 := a.b.w860498 g r M _ _ G.good
  have c0 := fun (T : w300491 (g + r)) t => w228282.v542856.w521492 (M := M) a.b.hB1 (T := T) t
  have m : M ≤ R := (w299695.w633640 95 M).trans w785716.1
  have w595790 : w524132 R := lv.w744622.mono m
  have g1 : g ≤ R := le_self_add.trans w785716.2
  have r1 : r ≤ R := le_add_self.trans w785716.2
  have M0 := lv.1
  have d0 : ∀ T ∈ w982834 g r, 0 < w492105 T := fun T t => t.2.2.det_pos
  refine ⟨_, w938564 w595790 (w208379 g1 m).mono, ⟨by positivity, fun β h => ?_⟩, ?_, fun T₁ t₁ => ?_, fun T₁ t₁ => ?_⟩
  · obtain ⟨w530770, p⟩ := (w841755.mem β).1 h
    obtain ⟨γ₀, b, c, d⟩ := H.v989340 w530770
    have k : ∀ T ∈ w982834 g r, ∀ s : ℂ, co M (w810138.v089970 β.1 T) = s • co M T → w814753 M (w810138.v089970 γ₀.1 (v918804 T)) = s • w814753 M (v918804 T) :=
      fun T t s hs => funext fun x => by rw [← H.w628050 d t, ← c0 _ (H.w688049 w530770 t), hs, Pi.smul_apply, c0 T t]; rfl
    refine ⟨w530770, fun T t => (p T t).imp fun s u => ⟨u.2, ?_⟩⟩
    rw [(H.w894543 g r).2.2.1 β w530770, H.w603103 d]
    refine (mu g M _ l).1 γ₀ s _ t.2 (((H.a2 g M _ l).1 γ₀).2 fun τ hτ => ?_) (k T t s u.2)
    obtain ⟨s, x, y⟩ := p _ (H.v509008 hτ 0 isSymm_zero)
    have := k _ (H.v509008 hτ 0 isSymm_zero) s y
    rw [H.w405555 hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  · obtain ⟨C, _, _, _, p, -, -, -, s⟩ := v818318 l
    exact ⟨C, fun T t => (s _ t.2).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (c0 T t i)).ge.trans (norm_le_pi_norm _ _)) 4) (d0 T t).le) p)⟩
  · obtain ⟨⟨U, hU, u⟩, w⟩ := w841755.off T₁ t₁
    choose c hc using w
    have w779923 := w228282.B.v479324.w301793 (r := r) ⟨a.G.f.w586532, a.G.f.w524808, a.G.f.w079256, a.l.w057649, a.l.w051665, a.l.w176739, a.l.w751528, a.b.w450594, a.b.hB1,
      a.b.w819153⟩ G
    have cd := G.good.base.card U hU
    obtain ⟨w314287, w966260⟩ := w010011 g1 w785716.1
    generalize w228282.w139439.w320304 g (E 95 M) = N at w779923 w314287 w966260
    refine ⟨(4 ^ g + Fintype.card (w570889 r)) * N, w938564 w595790 (.mul (.add (.pow .v952775 (.v570375 g1)) (.v558824 (b := r * r + 1) ?_
      (.add (.mul (.v570375 r1) (.v570375 r1)) .v952775))) w966260.mono), ((∏ x ∈ U, X (none, x)) * ∏ o, X (o, c o)) ^ N, .pow (.mul ?_ ?_) N, ?_,
      2 ^ N, fun T t i j => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))
    · simpa [cd] using IsHomogeneous.prod U _ (fun _ => 1) fun x _ => isHomogeneous_X ℂ ((none, x) : w247873 g r M)
    · simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun o _ => isHomogeneous_X ℂ ((o, c o) : w247873 g r M)
    · simpa only [map_pow, map_mul, map_prod, eval_X] using pow_ne_zero N (mul_ne_zero u (Finset.prod_ne_zero_iff.2 fun o _ => hc o))
    simp only [map_pow, map_mul, map_prod, eval_X, norm_pow, norm_mul]
    rw [norm_prod Finset.univ]
    have p1 : ‖∏ x ∈ U, co M T (none, x)‖ ≤ ‖co M T‖ ^ 4 ^ g := by
      rw [norm_prod, ← cd, ← Finset.prod_const]
      gcongr
      exact norm_le_pi_norm _ _
    have p0 := norm_nonneg (∏ x ∈ U, co M T (none, x))
    replace w779923 := fun Y y k k' => w779923 T t U hU Y y k k' i j
    generalize ‖∏ x ∈ U, co M T (none, x)‖ = p at *
    by_cases z : p * ∏ o, ‖co M T (o, c o)‖ = 0
    · rw [z, zero_pow w314287, mul_zero]; positivity
    replace p0 := p0.lt_of_ne' (left_ne_zero_of_mul z)
    have z0 := fun o => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) o (Finset.mem_univ o))
    have A := (one_le_div p0).2 p1
    have B := fun o => (one_le_div (z0 o)).2 (norm_le_pi_norm (co M T) (o, c o))
    have w971503 := w247518 Finset.univ B
    have y2 : 2 ≤ 2 * (‖co M T‖ ^ 4 ^ g / p) * ∏ o, ‖co M T‖ / ‖co M T (o, c o)‖ := by nlinarith
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (w779923 _ y2 ((div_le_iff₀ p0).1 (by nlinarith)) fun o =>
      ((div_le_iff₀ (z0 o)).1 ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun c => co M T (o, c)) _) (by linarith))))
      (by positivity)).trans_eq ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by linarith) (by linarith))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      exact le_mul_of_one_le_right (by linarith [B o]) (w247518 _ B)
    · rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow, pow_mul, ← mul_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_assoc 2, div_mul_cancel₀ _ p0.ne', Finset.prod_congr rfl fun o _ => div_mul_cancel₀ _ (z0 o).ne', Finset.prod_const, pow_add,
        mul_assoc, Finset.card_univ]
  · obtain ⟨⟨U, hU, u⟩, -⟩ := w841755.off T₁ t₁
    have cd := G.good.base.card U hU
    refine ⟨U, cd.trans_le (w938564 w595790 (.pow .v952775 (.v570375 g1))), u, fun k A => ?_⟩
    obtain ⟨K, hK⟩ := w030417 l hU k
    choose C C0 hC using fun x => (w228282.v542856.w157521 H a.b.hB1 G.good w841755 x).w236842
    obtain ⟨K', w450000, w456038⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, C x * Real.exp (2 * Real.pi * (∑ i, ∑ j, |(w228282.v542856.v665522 x.1 i j : ℝ)|) * A) ≤ K' :=
      have := fun x (_ : x ∈ Finset.univ) => mul_nonneg (C0 x) (Real.exp_pos (2 * Real.pi * (∑ i, ∑ j, |(w228282.v542856.v665522 x.1 i j : ℝ)|) * A)).le
      ⟨_, Finset.sum_nonneg this, fun x => Finset.single_le_sum this (Finset.mem_univ x)⟩
    refine ⟨(K' ^ k) ^ 4 * K, fun T t b => le_trans ?_ (mul_le_mul_of_nonneg_left (hK _ t.2) (by positivity))⟩
    have : ‖co M T‖ ≤ K' * ‖w814753 M (v918804 T)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hC x T t).trans (by
      rw [pow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (w228282.v542856.w929431 _ _ b) (C0 x)).trans (w456038 x)) (norm_nonneg _))
    rw [← mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow, cd]
    simp only [c0 T t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) this _) (norm_nonneg _)) 4) (pow_pos (d0 T t) _).le

end w837530.v821721
