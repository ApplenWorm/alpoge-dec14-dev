import P.M02626
set_option autoImplicit false
set_option pp.maxSteps 9
noncomputable section
namespace w581521.w243304.w101995
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : w529675 m} {τ : w213904 T}

theorem w956647 {σ : Type} (b : σ) (F : MvPowerSeries σ ℂ) (n : ℕ) : coeff (.single b 1) (F ^ (n + 1)) =
    (n + 1 : ℕ) * constantCoeff F ^ n * coeff (.single b 1) F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, w629876, ih, map_pow]; push_cast; ring
theorem w156744 (w454723 : w681509) (w844965 : w885918) (ptr : w644194) : w513514 := by
  intro T m V p G s g Φ x I τ A π s' θ Θ σ w059037 mp x1 dt o le w583643 pi pb fx w662402 w733864 w986635 hσ b
  obtain ⟨c, w425014⟩ := w059037.w219048
  obtain ⟨lt, w837908, w553975⟩ := w977503 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have w477336 := (w844965 T m V p G x I τ c).1 w425014
  have w733844 : ∀ i, m.z i ∈ T.v062926 m.Γ := fun i => (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = σ π / π := ⟨_, rfl⟩
  have w134490 : ω ∈ V := (w414807 V G.1.one_lt (by
    rw [← mul_pow_sub_one G.1.ne_zero, hω, div_pow, ← map_pow, pi, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), mul_one])).1
  have w677588 : π ∈ w340002 := mem_algebraicClosure_iff.2 (.of_pow (Nat.sub_pos_of_lt G.1.one_lt) (pi ▸ (isAlgebraic_nat p).neg))
  rw [← hω]
  refine v551462 V G.1 lt _ (fun b d => ⟨?_, mul_mem (inv_mem (natCast_mem _ p)) (sub_mem (w477336 _ _) (mul_mem (w425014 _) (w477336 _ _)))⟩) dt _
    (fun d => sub_mem (sub_mem (w662402 _ _) (mul_mem (c.1.1 _) (w662402 _ _))) (ite_mem.2 ⟨fun _ => w134490, fun _ => zero_mem _⟩)) fun S hS => ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.1.ne_zero
    have m0 := mp (I b.succ) (I 0) 0
    have m1 := mp (I b.succ) (I 0) (.single d.succ 1)
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, w629876, w956647, c.2.2.1, w059037.pb.1 x, w059037.pb.2, x1,
      w807032 c _ 0, if_neg (Fin.succ_ne_zero d)] at m0 m1
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem m1 (mul_mem (pow_mem (c.1.1 (I b.succ)) n) (w583643 _ (w053239 (le.trans inf_le_left)
      (w470140 m V (I b.succ)).2) (.single d.succ 1)))) (mul_mem m0 ((w059037.fr (I 0)).1 (.single d.succ 1))))
    simp only [Matrix.smul_apply, smul_eq_mul, w293545, of_apply, w470140]
    field_simp
    ring
  obtain ⟨y, ⟨a, ha, t, e⟩, ry, w596958⟩ := ptr T m V p G s g Φ x I τ A π S w059037 mp x1 dt o (le.trans inf_le_left) w583643 pi hS
  obtain ⟨t', ht⟩ := hσ a ha
  rw [← e, T.w067924, inv_smul_smul, T.w067924] at ht
  obtain ⟨u, hu⟩ : ∃ u : T.R → ℂ, ∀ f, u f = (T.ev y f - T.ev x f) / π := ⟨_, fun _ => rfl⟩
  simp only [← hu] at w596958
  have w371077 : ∀ f ∈ T.v062926 A, w387077 V (τ f) → u f ∈ V := fun f h i => sub_add_cancel (u f) _ ▸ add_mem (w237795 (w596958 f h i))
    (sum_mem fun d _ => mul_mem (i _) (hS d).1)
  have w617143 : ∀ i, m.z i ∈ T.v062926 A := fun i a k => w733844 i a (le k).1
  have w020316 : ∀ i, w387077 V (τ (m.z i)) := fun i => w583643 _ (w053239 (le.trans inf_le_left) (w470140 m V i).2)
  have w209388 : ∀ i, Θ (m.z i) ∈ T.v062926 A := fun i a k => w995280 w454723 pb (w733844 i _ (le k).2)
  have w592866 : ∀ i, V.valuation (σ (u (m.z i)) - u (m.z i)) < 1 := fun i => by
    simpa only [pow_one] using w733864 _ (w371077 _ (w617143 i) (w020316 i)) (mem_algebraicClosure_iff.1 (hu _ ▸ div_mem (sub_mem (ry i) (w425014 i)) w677588))
  have sV : ∀ i, σ (u (m.z i)) ∈ V := fun i => sub_add_cancel (σ (u (m.z i))) _ ▸ add_mem (w237795 (w592866 i)) (w371077 _ (w617143 i) (w020316 i))
  have w220070 := fun i => w371077 _ (w209388 i) (w662402 i)
  have w456038 : ∀ i, σ t.1 * (T.ev x (m.z i) + ω * π * σ (u (m.z i))) * s'.1 = t' * t.1 * (T.ev x (m.z i) + π * u (Θ (m.z i))) := fun i => by
    have a1 : T.ev (t • y) (m.z i) = _ := m.w617143 i t y
    have a2 : T.ev (t • θ • y) (m.z i) = _ := m.w617143 i t _
    have a3 : T.ev (s' • θ • y) (m.z i) = _ := m.w617143 i s' _
    have := ht i
    rw [a1, a2, map_mul, pow_one] at this
    rw [hω, div_mul_cancel₀ _ w837908, ← map_mul, hu, hu, mul_div_cancel₀ _ w837908, mul_div_cancel₀ _ w837908, map_sub, w986635, pb x, fx,
      add_sub_cancel, add_sub_cancel, this, pb, a3]
    ring
  have w475049 := w456038 (I 0)
  have w303567 := w456038 (I b.succ)
  have e0 := w596958 _ (w617143 (I 0)) (w020316 _)
  have w779527 := w596958 _ (w617143 (I b.succ)) (w020316 _)
  simp only [w807032 c, Fin.succ_ne_zero, Fin.succ_inj, if_false, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e0 w779527
  have w828161 := c.1.1 (I b.succ)
  refine Eq.trans_lt (congrArg _ ?_) (V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (w047662 (w596958 _ (w209388 (I 0)) (w662402 _)) w828161) (w596958 _ (w209388 (I b.succ)) (w662402 _))) (w047662 (V.valuation.map_add_lt (w592866 (I b.succ)) w779527) w134490))
    (w047662 (V.valuation.map_add_lt (w592866 (I 0)) e0) (mul_mem w828161 w134490))) (w047662 w553975 (mul_mem w134490 (sub_mem
      (mul_mem (sV (I b.succ)) (w220070 (I 0))) (mul_mem (sV (I 0)) (w220070 (I b.succ)))))))
  simp only [dotProduct, w293545, of_apply, sub_mul _ _ (S _), Finset.sum_sub_distrib, mul_assoc (T.ev x _), ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 t.ne_zero) s'.ne_zero) w837908) ?_
  rw [x1] at w475049
  linear_combination (T.ev x (m.z (I b.succ)) + π * u (Θ (m.z (I b.succ)))) * w475049 - (1 + π * u (Θ (m.z (I 0)))) * w303567

end w581521.w243304.w101995
