import P.M18148
import P.M18153
import P.M03833

set_option autoImplicit false
namespace w675311
open Filter Topology w341306 Matrix

theorem w930630 : v119115 → w727392 → w429200 := by
  intro _ co A J J' _ _ _ _ σ p j ρ u u' θ ϑ ν τ δ G G' P W f g S L w924294 hτ
  have w586492 : ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 := fun φ => (w924294.map φ).ne_zero
  refine ⟨fun φ => mul_pos (L.gram φ (w586492 φ)).1 (by positivity), fun U Φ V o w464246 hV => ?_⟩
  have w511153 := (co p ℂ A J J' U Φ o w464246).2 σ G G' P S.base S.top S.patch
  have fd : ∀ y ∈ U, ∀ v x, fderiv ℂ (fun w => Φ w x) y v = ∑ i, (v ᵥ* V y) i * Φ y (δ i x) := fun y hy v x => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, (hV y hy).2, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have t1 : ∀ y ∈ U, ∀ (n : ℕ) (v : Fin n → Fin p → ℂ), v858917 ϑ (fun w => w910061 (Φ w : A →+* ℂ) G') (fun w => P.w910061 (Φ w : A →+* ℂ)) y v =
      w737743 ϑ δ G' P (Φ y) fun i => v i ᵥ* V y := fun y hy n v =>
    congrArg (ϑ (w910061 (Φ y : A →+* ℂ) G') (P.w910061 (Φ y : A →+* ℂ)) n)
      (funext fun i => ((co p ℂ A J' J' U Φ o w464246).1 _ _ _ _ _ G' S.top).2.2 p δ (v i ᵥ* V y) y (v i) (fd y hy (v i)))
  have t2 : ∀ y ∈ U, ∀ v i, fderiv ℂ (fun w => Φ w (τ i)) y v = (v ᵥ* V y) i := fun y hy v i => by
    rw [fd y hy]
    simp [hτ, apply_ite (Φ y)]
  have w499379 := S.iter.w499379 p U _ _ _ w511153
  have last := S.iter.last p U _ _ _ w511153
  generalize (fun w => w910061 (Φ w : A →+* ℂ) G') = H at t1 w499379 last
  generalize (fun w => P.w910061 (Φ w : A →+* ℂ)) = R at t1 w499379 last
  obtain ⟨w873201, -, I, hI⟩ := L.pos
  have key : ∀ z ∈ U, ∃ (v : Fin ρ → Fin j → Fin p → ℂ) (h : (Fin p → ℂ) → ℂ), AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      ∀ y ∈ U, w923969 (fun a => v858917 ϑ H R y (v a)) = ‖h y‖ ^ 2 * W (Φ y) := fun z hz => by
    refine ⟨fun a i => Pi.single (I (a, i)) 1 ᵥ* (V z)⁻¹, fun y => ∑ I' : Fin ρ × Fin j → Fin p, Φ y (f I') *
      ∏ s, fderiv ℂ (fun w => Φ w (τ (I' s))) y (Pi.single (I s) 1 ᵥ* (V z)⁻¹), ?_, ?_, fun y hy => ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun I' _ => (w464246 _ z hz).mul (Finset.analyticAt_fun_prod _ fun s _ =>
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (I s) 1 ᵥ* (V z)⁻¹ : Fin p → ℂ)).analyticAt _).comp (w464246 (τ (I' s)) z hz).fderiv)
    · simp only [t2 z hz, vecMul_vecMul, nonsing_inv_mul _ (hV z hz).1.isUnit, vecMul_one]
      rw [w409699.w979631 (fun I' => Φ z (f I')) I, hI]
      exact w586492 _
    · simp only [t2 y hy, t1 y hy]
      exact ((L.gram (Φ y) (w586492 _)).2 fun s => (Pi.single (I s) 1 ᵥ* (V z)⁻¹) ᵥ* V y).symm.trans (mul_comm _ _)
  refine ⟨fun z hz => ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ((continuousAt_const.add
    (tendsto_finsetSum _ fun i _ => (w464246 (τ i) z hz).continuousAt.norm.pow 2)).pow ρ)), fun y hy => ?_⟩
  · obtain ⟨v, h, ha, h0, e⟩ := key z hz
    obtain ⟨m, T, c, -, q⟩ := w499379 z hz
    choose η w305028 w449444 using fun a => q j (v a)
    refine ((w409699.v046139 c (x := fun y a => v858917 ϑ H R y (v a)) (fun a => (w305028 a).continuousAt) w449444).div (ha.continuousAt.norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))).congr ?_
    filter_upwards [o.mem_nhds hz, ha.continuousAt.eventually_ne h0] with y hy n
    exact (congrArg (· / ‖h y‖ ^ 2) (e y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 n)))
  obtain ⟨c, c0, hc⟩ := w409699.w961463 (s := fun w i => Φ w (τ i)) (fun i => w464246 (τ i) y hy) fun v e =>
    eq_zero_of_vecMul_eq_zero (hV y hy).1 (funext fun i => (t2 y hy v i).symm.trans (e i))
  refine ⟨ρ * c, mul_pos (Nat.cast_pos.2 w873201) c0, ?_⟩
  filter_upwards [hc, o.mem_nhds hy] with z h1 hz w
  obtain ⟨h', a', n', s'⟩ := h1 w
  obtain ⟨v, h, ha, h0, e⟩ := key z hz
  have l : AnalyticAt ℂ (fun t : ℂ => z + t • w) 0 := by fun_prop
  have z0 : z + (0 : ℂ) • w = z := by rw [zero_smul, add_zero]
  have s1 : v788731 (fun t => W (Φ (z + t • w))) 0 0 := w129794.w972899 (last z hz j ρ v (fun a v₀ => (t1 z hz _ _).trans (L.last _ _)) (by
    rw [e z hz]; exact mul_pos (pow_pos (norm_pos_iff.2 h0) 2) (L.gram _ (w586492 _)).1) w) (h := fun t => h (z + t • w))
    (AnalyticAt.comp_of_eq ha l z0) (by simpa only [z0] using h0) ((l.continuousAt.eventually (o.mem_nhds (z0.symm ▸ hz : z + (0 : ℂ) • w ∈ U))).mono fun t ht => e _ ht) le_rfl
  have s2 := w409699.mul s1 (w409699.pow (w129794.w972899 s' a' n' (W := fun t => 1 + ∑ i, ‖Φ (z + t • w) (τ i)‖ ^ 2) (.of_forall fun _ => rfl) le_rfl) ρ)
  rwa [zero_add, ← mul_assoc] at s2

end w675311
