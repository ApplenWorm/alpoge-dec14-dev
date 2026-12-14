import P.M81721
import P.M56142

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w419496
open w581521 Matrix Complex Filter Topology Metric w581521.L w581521.Z.w384949
open w581521.N (v298013 w165337)
open w964983 (w379299 v376252)
variable {D : w063846} (cn : w964983.w731612) (a : D.w498032)

theorem w219048 {T : w427199 D.n ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (w456038 : ∀ j, T *ᵥ (fun i => (a.N j i : ℝ)) = ε • fun i => (a.N j i : ℝ)) : ∃ B : ℝ,
    ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.w062698 (a.w366591 fun j => I * t j) x y → ‖T *ᵥ y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨B, hB⟩ := a.w236842
  obtain ⟨U, hU⟩ : ∃ U : w295602 D.n ℝ →L[ℝ] w295602 D.n ℝ, ∀ v, U v = T *ᵥ v := ⟨LinearMap.toContinuousLinearMap T.mulVecLin, fun _ => rfl⟩
  refine ⟨‖U‖ * B + ε * B, fun x hx t t0 y ht => ?_⟩
  have b := hB t t0 x hx y ht
  have w475049 : U (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = ε • ∑ j, (t j / 2) • fun i => (a.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hU, w456038, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = S at b w475049
  have e1 : T *ᵥ y = U (y + S) - ε • S := by rw [map_add, w475049, add_sub_cancel_right, hU]
  have e2 := norm_sub_le (y + S) y
  rw [add_sub_cancel_left] at e2
  have w574061 := norm_sub_le (U (y + S)) (ε • S)
  rw [norm_smul, Real.norm_of_nonneg ε0] at w574061
  rw [e1]
  linarith [U.le_opNorm_of_le b, mul_le_mul_of_nonneg_left (e2.trans (add_le_add b le_rfl)) ε0]
theorem top {π : Fin 5 → w427199 D.n ℚ} (p1 : ∀ j, π 4 *ᵥ w684624 (a.N j) = w684624 (a.N j)) (w042049 : ∀ i j, π i * π j = if i = j then π i else 0) (s : ℚ) (j) :
    w343542 (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) *ᵥ (fun i => (a.N j i : ℝ)) = ((s : ℝ) * s)⁻¹ • fun i => (a.N j i : ℝ) := by
  have k : (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) * π 4 = (s * s)⁻¹ • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, w042049, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, w042049, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.zpow_neg, _root_.zpow_two]
  rw [show (fun i => (a.N j i : ℝ)) = w729349 (w684624 (a.N j)) from funext fun i => (Rat.cast_intCast _).symm, w506176, ← p1 j, mulVec_mulVec, k,
    smul_mulVec]
  exact funext fun i => by simp [w729349]

theorem v156606 (ν : Fin a.m → ℚ) {α : w427199 D.n ℚ} (e : α = 1 + ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) +
    (2 : ℚ)⁻¹ • ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) ^ 2) :
    D.v463352 D α ∧ ∀ z x y, D.w062698 (a.w366591 z) x y → D.w062698 (a.w366591 fun j => z j + ν j) x (w343542 α *ᵥ y) := by
  have w564880 : ∀ x : w295602 D.n ℚ, (Rat.castHom ℂ).mapMatrix (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by
    ext i j; simp [ad, Matrix.sum_apply]
  have e1 : (Rat.castHom ℂ).mapMatrix α = D.e2 (a.w366591 fun j => ν j) := by
    rw [e, map_add, map_add, map_one, w063846.e2, show (a.w366591 fun j => ν j) = fun i => (((∑ j, ν j • fun i => (a.N j i : ℚ)) i : ℚ) : ℂ) from
      funext fun i => by simp [w063846.w498032.w366591, Finset.sum_apply], ← w564880, ← map_pow]
    congr 1
    ext i j; simp
  have e2 : (w343542 α).map ofReal = D.e2 (a.w366591 fun j => ν j) := .trans (Matrix.ext fun i j => ofReal_ratCast _) e1
  have w109143 := w964983.Y.w038680 w337615 a fun j => ν j
  have w125775 : ∀ y ∈ D.X, w343542 α *ᵥ y ∈ D.X := fun y hy => by
    obtain ⟨y', h⟩ := a.pos (fun j => ν j) (fun j => by simp) y hy
    exact w964983.Y.w341187 (g := w343542 α) (by rw [e2]; exact h) ▸ h.1
  refine ⟨⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det α).2 (Ne.isUnit fun z => w109143.1.ne_zero ?_))).trans (Fintype.card_fin _), rfl,
    fun x => Matrix.map_injective (Rat.castHom ℂ).injective ?_, w125775⟩, fun z x y h => ⟨w125775 y h.1, ?_⟩⟩
  · rw [← e1, ← RingHom.map_det, z, map_zero]
  · show (Rat.castHom ℂ).mapMatrix _ = (Rat.castHom ℂ).mapMatrix _
    rw [map_mul, map_mul, w564880, w564880, e1, w109143.2, ← e1]
    exact congrArg (ad D.L ℂ · * _) (funext fun i => ((Rat.castHom ℂ).map_mulVec α x i).symm)
  have c : D.e2 (a.w366591 fun j => ν j) * D.w046811 y = D.w046811 (w343542 α *ᵥ y) * D.e2 (a.w366591 fun j => ν j) := by
    rw [w063846.w046811, w063846.w046811, ← w964983.Y.w686330, e2]; exact w109143.2 _
  rw [show (fun j => z j + ν j) = (fun j => (ν j : ℂ)) + z from add_comm z _, (w337615 D).2.1, ← w964983.Y.w686330, e2, ← mulVec_mulVec,
    ← mulVec_sub, mulVec_mulVec, show D.v132842 (w343542 α *ᵥ y) * D.e2 (a.w366591 fun j => ν j) = D.e2 (a.w366591 fun j => ν j) * D.v132842 y by
      rw [w063846.v132842, w063846.v132842, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq,
        ← mul_assoc, c, mul_assoc, mul_assoc, c], ← mulVec_mulVec, h.2]

include cn
theorem w210497 : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ D.X, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.w062698 (a.w366591 fun j => I * t j) x y →
    ∀ h, w379299 D h → (∀ j, ∃ i, 1 ≤ |(h *ᵥ fun i => (a.N j i : ℝ)) i|) → ∀ j, t j ≤ K * (1 + ‖h *ᵥ y‖) := by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, w465394, hE⟩ := w596354 (D := D)
  have w246440 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (w246440 _ w964983.P.w350410)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  refine ⟨1 + D.n * C * (E * C), le_add_of_nonneg_right K0, fun x hx t t0 y ht h w156232 hi j => ?_⟩
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', w425014, ra', e, hg⟩ := w568519 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [w954675.w819044 ra'.1.2 e']
    exact w374647 e (by rw [w964983.Y.w902578, ← map_pow, pow_three', (a.w067924 j j j).2, map_zero])
  have w300559 : ad D.L ℂ (v337716 (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [w108612]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (w004499 w246440 w300559 z (w739387 a t0 hx w425014 ra' e' (by rw [hg]; exact ht) j)) w465394.le)
  obtain ⟨i, hi⟩ := hi j
  have r := fun i j => (h2 _ (w562004 w156232 w425014) i j).1
  rw [← mulVec_mulVec, hg] at r
  have k := w949409 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have w475049 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖h *ᵥ y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖h *ᵥ y‖) / t j by ring, one_le_div₀ z] at w475049
  linarith [norm_nonneg (h *ᵥ y)]

theorem v159054 {c : ℝ} (h : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ∃ y, D.w062698 (a.w366591 z) x y) (t : ℝ) : ∀ᶠ u : ℝ in atTop,
    ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ‖z‖ ≤ t → ∀ y, D.w062698 (a.w366591 z) x y →
      ‖y‖ ≤ u ∧ ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ≤ u ∧ 1 ≤ u * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ := by
  obtain ⟨C, c', h1, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h1 _ w964983.P.w350410).2.2.2.2
  have w684624 : Continuous fun z => D.e2 (a.w366591 z) := w964983.P.w697890.comp (by unfold w063846.w498032.w366591; fun_prop)
  have Q : IsCompact (a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im})) := a.w115587.1.prod
    ((isCompact_closedBall 0 t).inter_right (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))
  have hQ : ∀ p ∈ a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im}), p.1 ∈ D.X ∧ ∃ y, D.w062698 (a.w366591 p.2) p.1 y :=
    fun p m => ⟨a.w115587.2 m.1, h _ m.1 _ (Set.mem_iInter.1 m.2.2)⟩
  have w391106 : ∀ G : w295602 D.n ℂ × (Fin a.m → ℂ) → w427199 D.n ℂ, Continuous G →
      ContinuousOn (fun p : w295602 D.n ℝ × _ => ‖D.w825404 (G (D.co D.y₀ p.1, p.2)) p.1‖) _ := fun G g =>
    ((((continuous_const.matrix_mul g).matrix_mul (w964983.P.w697890.comp continuous_fst)).matrix_mul continuous_const).add
      continuous_const).matrix_det.norm.comp_continuousOn
        ((((w172982 D).1 _ w964983.P.w350410).1.comp continuousOn_fst fun p m => (hQ p m).1).prodMk continuousOn_snd)
  have c1 := w391106 (fun p => D.e2 (a.w366591 p.2)) (w684624.comp continuous_snd)
  have c2 := w391106 (fun p => D.e2 (-star p.1) * (D.e2 (a.w366591 (-p.2))).map star * D.e2 (a.w366591 p.2))
    (((w964983.P.w697890.comp continuous_fst.star.neg).matrix_mul ((w684624.comp continuous_snd.neg).matrix_map continuous_star)).matrix_mul
      (w684624.comp continuous_snd))
  have k : ∀ x ∈ D.X, ∀ z y, D.w062698 (a.w366591 z) x y → 0 < ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ∧ v376252 D y * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ^ 2 =
      ‖D.w825404 (D.e2 (-star (D.co D.y₀ x)) * (D.e2 (a.w366591 (-z))).map star * D.e2 (a.w366591 z)) x‖ := fun x hx z y q => by
    obtain ⟨u, -, v⟩ := (cn D).1 _ (w964983.Y.w038680 w337615 a z) x hx y q
    have i : (D.e2 (a.w366591 (-z))).map star * (D.e2 (a.w366591 z)).map star = 1 := (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans (by
      rw [← (w337615 D).2.1 a (-z) z, neg_add_cancel, show a.w366591 0 = 0 by simp [w063846.w498032.w366591], w964983.Y.w043041]
      exact Matrix.map_one _ (map_zero _) (map_one _))
    rw [inv_eq_left_inv i] at v
    exact ⟨norm_pos_iff.2 u, v⟩
  obtain ⟨U, hU⟩ := Q.bddAbove_image (((continuousOn_const (c := C)).mul (c1.pow 2)).div c2 (fun p m => (hQ p m).2.elim fun y q =>
    ((mul_pos (h1 y q.1).1 (pow_pos (k _ (hQ p m).1 _ _ q).1 2)).trans_eq (k _ (hQ p m).1 _ _ q).2).ne') |>.add c1 |>.add
      (c1.inv₀ fun p m => (hQ p m).2.elim fun y q => (k _ (hQ p m).1 _ _ q).1.ne'))
  filter_upwards [eventually_ge_atTop U] with u l x hx z w617143 w020316 y q
  have b : C * _ ^ 2 / _ + _ + _⁻¹ ≤ u := (hU ⟨(x, z), ⟨hx, mem_closedBall_zero_iff.2 w020316, Set.mem_iInter.2 w617143⟩, rfl⟩).trans l
  obtain ⟨w456038, w475049⟩ := k x (a.w115587.2 hx) z y q
  obtain ⟨g1, -, g2, -⟩ := h1 y q.1
  beta_reduce at b
  rw [← w475049, mul_div_mul_right _ _ (pow_pos w456038 2).ne'] at b
  have := (le_div_iff₀ g1).2 g2
  have i := inv_pos.2 w456038
  exact ⟨by linarith, by linarith [norm_nonneg y], (div_le_iff₀ w456038).1 (by rw [one_div]; linarith [norm_nonneg y])⟩

end w399838.w276988.w419496
