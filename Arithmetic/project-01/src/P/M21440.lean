import P.M20993

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Complex
open scoped InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
open w189363
namespace w101995
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {J : ℕ → S →L[ℂ] S} {X Y : Module.End ℂ S} {P : w189363 S} {u : Completion S}
def w767388 (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) ∧ ∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖
theorem w767388.add (a : w767388 J X) (b : w767388 J Y) : w767388 J (X + Y) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    obtain ⟨C', q⟩ := b.1 k
    exact ⟨C + C', fun u => by rw [LinearMap.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (p u) (q u))⟩
  · obtain ⟨C, p⟩ := a.2
    obtain ⟨C', q⟩ := b.2
    refine ⟨C + C', fun k u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p k u) (q k u))
theorem w767388.smul (a : w767388 J X) (c : ℂ) : w767388 J (c • X) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    exact ⟨‖c‖ * C, fun u => by rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p u) (norm_nonneg c)⟩
  · obtain ⟨C, p⟩ := a.2
    exact ⟨‖c‖ * C, fun k u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p k u) (norm_nonneg c)⟩
theorem w767388.v712382 (a : w767388 J X) (e : ∀ u, X u = Y u) : w767388 J Y := (LinearMap.ext e : X = Y) ▸ a
def G (P : w189363 S) (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := ∀ a ∈ P.v784864, ∀ b ∈ P.v784864, w767388 J (v676901 a * X * v676901 b)
theorem G.add (p : G P J X) (q : G P J Y) : G P J (X + Y) := fun a ha b hb => by rw [mul_add, add_mul]; exact (p a ha b hb).add (q a ha b hb)
theorem G.smul (p : G P J X) (c : ℂ) : G P J (c • X) := fun a ha b hb => by rw [mul_smul_comm, smul_mul_assoc]; exact (p a ha b hb).smul c
theorem G.v480196 (p : G P J X) : G P J (-X) := neg_one_smul ℂ X ▸ p.smul (-1)
theorem G.v121055 (p : G P J X) (q : G P J Y) : G P J (X - Y) := by rw [sub_eq_add_neg]; exact p.add q.v480196
theorem G.v153197 (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.v784864) : G P J (v676901 c * X) := fun a ha b hb => (p (a * c) (mul_mem ha hc) b hb).v712382 fun _ => rfl
theorem G.r (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.v784864) : G P J (X * v676901 c) := fun a ha b hb => (p a ha (c * b) (mul_mem hc hb)).v712382 fun _ => rfl
theorem G.v392561 (p : G P J X) : w767388 J X := (p 1 (one_mem _) 1 (one_mem _)).v712382 fun _ => rfl
theorem w375114 (C : ℝ) (b : S →L[ℂ] S) (u : S) : C * ‖b u‖ ≤ |C| * ‖b‖ * ‖u‖ := by
  rw [mul_assoc]; exact mul_le_mul (le_abs_self C) (b.le_opNorm u) (norm_nonneg _) (abs_nonneg C)
theorem v757872 (σ c a J : S →L[ℂ] S) (d : Module.End ℂ S) (C : ℝ) (hσ : ∀ u v, ⟪σ u, σ v⟫_ℂ = ⟪u, v⟫_ℂ) (ha : ∀ w z, ⟪w, σ (a z)⟫_ℂ = ⟪c w, σ z⟫_ℂ)
    (w513829 : ∀ u v, ⟪J u, σ v⟫_ℂ = ⟪u, σ (J v)⟫_ℂ) (hd : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) (h : ∀ u, ‖d (c (J u) - J (c u))‖ ≤ C * ‖u‖) (v : S) :
    ‖a (J (d v)) - J (a (d v))‖ ≤ C * ‖v‖ := by
  have w186996 : ∀ u, ‖σ u‖ = ‖u‖ := fun u => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  have e : ∀ w, ⟪w, σ (a (J (d v)) - J (a (d v)))⟫_ℂ = ⟪d (c (J w) - J (c w)), σ v⟫_ℂ := fun w => by
    rw [map_sub σ, inner_sub_right, ha w, ← w513829 (c w), ← w513829 w, ha (J w), map_sub d, inner_sub_left, hd, hd]; ring
  generalize a (J (d v)) - J (a (d v)) = z at e
  have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (C * ‖v‖) := calc
    ‖z‖ * ‖z‖ = ‖⟪σ z, σ z⟫_ℂ‖ := by rw [hσ, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ ≤ ‖d (c (J (σ z)) - J (c (σ z)))‖ * ‖σ v‖ := by rw [e]; exact norm_inner_le_norm _ _
    _ ≤ C * ‖σ z‖ * ‖σ v‖ := mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = _ := by rw [w186996, w186996]; ring
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · exact z0.symm.trans_le ((norm_nonneg _).trans (h v))
  · exact le_of_mul_le_mul_left h1 z0
theorem w113447 (A : P.w921563) (M : P.w921116 J) (hσ : ∀ u v, ⟪P.σ u, v⟫_ℂ = ⟪u, P.σ v⟫_ℂ) (w087208 : ∀ u, P.σ (P.σ u) = u) (w499361 : P.σ ∈ P.v784864) (adj : ∀ y ∈ P.v784864, ∃ y' ∈ P.v784864, v393366 (v676901 y) (v676901 y')) : G P J P.d := by
  intro a ha b hb
  obtain ⟨a', ha', w141433⟩ := adj a ha
  obtain ⟨C1, h1⟩ := M.comm b hb
  obtain ⟨w171972, h2⟩ := M.w962438
  obtain ⟨w534748, h3⟩ := M.comm (P.σ * a' * P.σ) (mul_mem (mul_mem w499361 ha') w499361)
  have w827438 : ∀ u v, ⟪P.σ u, P.σ v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by rw [hσ, w087208]
  refine ⟨fun k => ?_, ‖a‖ * (C1 + |w171972| * ‖b‖) + |w534748| * ‖b‖, fun k u => ?_⟩
  · obtain ⟨w790561, h4⟩ := M.smooth k
    refine ⟨‖a‖ * (C1 + |w790561| * ‖b‖), fun u => ?_⟩
    have e : P.d (b (J k u)) = P.d (b (J k u) - J k (b u)) + P.d (J k (b u)) := by rw [map_sub, sub_add_cancel]
    calc ‖a (P.d (b (J k u)))‖ ≤ ‖a‖ * ‖P.d (b (J k u))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C1 * ‖u‖ + |w790561| * ‖b‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h4 _).trans (w375114 _ _ _))))) (norm_nonneg _)
      _ = _ := by ring
  · have e : a (P.d (b (J k u))) - J k (a (P.d (b u))) = a (P.d (b (J k u) - J k (b u)) + (P.d (J k (b u)) - J k (P.d (b u)))) + (a (J k (P.d (b u))) - J k (a (P.d (b u)))) := by
      simp only [map_add, map_sub]; abel
    have h5 := v757872 P.σ (P.σ * a' * P.σ) a (J k) P.d w534748 w827438 (fun w z => (hσ w _).symm.trans ((w141433.symm _ _).symm.trans (w827438 _ _).symm)) (M.symm k) A.w821576 (h3 k) (b u)
    calc ‖a (P.d (b (J k u))) - J k (a (P.d (b u)))‖ ≤ ‖a‖ * (C1 * ‖u‖ + |w171972| * ‖b‖ * ‖u‖) + |w534748| * ‖b‖ * ‖u‖ := (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add
          ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h2 k _).trans (w375114 _ _ _)))) (norm_nonneg _))) (h5.trans (w375114 _ _ _))))
      _ = _ := by ring
theorem v925712 (M : P.w921116 J) (w396367 : v393366 P.d P.d') (s s' : S) : Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨δ, w764377, w333905⟩ : ∃ δ > 0, δ * (‖P.d' s'‖ * ‖s‖ + ‖s'‖ * ‖P.d s‖ + ‖s'‖ * ‖s‖ + 1) = ε := ⟨ε / _, div_pos hε (by positivity), div_mul_cancel₀ ε (by positivity)⟩
  refine (M.homotopy δ w764377).mono fun k ⟨A, R, hA, hR, e⟩ => ?_
  have h : ∀ (B : S →L[ℂ] S) (v w : S), ‖B‖ ≤ δ → ‖⟪v, B w⟫_ℂ‖ ≤ ‖v‖ * (δ * ‖w‖) := fun B v w hB =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB w) (norm_nonneg _))
  rw [dist_eq_norm, ← inner_sub_right, e, inner_add_right, inner_add_right, ← w396367.symm s' (A s)]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _ _ hA) (h _ _ _ hA))) (h _ _ _ hR))).trans_lt ?_
  nlinarith
theorem w065835 {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : v393366 X Y) (hY : Tendsto (fun j => Y (s j)) atTop (𝓝 0)) : w280460 X u := fun v =>
  tendsto_nhds_unique ((tendsto_const_nhds (x := ((X v : S) : Completion S))).inner (𝕜 := ℂ) hs) (by
    simp only [Completion.inner_coe, h v]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hY)
theorem w533347 (p : w280460 X u) (q : w280460 Y u) : w280460 (X + Y) u := fun s => by rw [LinearMap.add_apply, Completion.coe_add, inner_add_left, p s, q s, add_zero]
theorem w189157 {X' Y' : Module.End ℂ S} (p : v393366 X X') (q : v393366 Y Y') : v393366 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, p, q]
theorem w223394 (p : v393366 X Y) : v393366 (X + Y) (X + Y) := by
  have := w189157 p p.symm
  rwa [add_comm Y X] at this
theorem w763039 {y y' : S →L[ℂ] S} (h : v393366 (v676901 y') (v676901 y)) (w : S) (u : Completion S) : ⟪(w : Completion S), y.completion u⟫_ℂ = ⟪((y' w : S) : Completion S), u⟫_ℂ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner y.completion.continuous) (continuous_const.inner continuous_id)
  | ih a => simpa using (h w a).symm
theorem v959090 {y y' : S →L[ℂ] S} {Z Z' : Module.End ℂ S} {c c' : ℂ} {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : v393366 X Y) (hy : v393366 (v676901 y') (v676901 y))
    (e : v676901 y * X - X * v676901 y = c • Z) (e' : v676901 y' * X - X * v676901 y' = c' • Z') (tX : Tendsto (fun j => X (s j)) atTop (𝓝 0)) (w148793 : Tendsto (fun j => Z (s j)) atTop (𝓝 0))
    (w043532 : w280460 X u) (w851574 : w280460 Z' u) : w280460 (X + Y) (y.completion u) := by
  refine w533347 (fun v => ?_) (w065835 (s := fun j => y (s j)) (by simpa [Function.comp_def] using (y.completion.continuous.tendsto u).comp hs) h.symm ?_)
  · have : y' (X v) = X (y' v) + c' • Z' v := eq_add_of_sub_eq' (LinearMap.congr_fun e' v)
    rw [w763039 hy, this, Completion.coe_add, Completion.coe_smul, inner_add_left, inner_smul_left, w043532, w851574, mul_zero, add_zero]
  · have : ∀ v, X (y v) = y (X v) - c • Z v := fun v => eq_sub_of_add_eq (eq_add_of_sub_eq' (LinearMap.congr_fun e v)).symm
    simp only [this]
    simpa [Function.comp_def] using ((y.continuous.tendsto 0).comp tX).sub (w148793.const_smul c)
theorem w040872 (y z : S →L[ℂ] S) (u : Completion S) : (y * z).completion u = y.completion (z.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y * z).completion.continuous (y.completion.continuous.comp z.completion.continuous)
  | ih a => simp
theorem w947723 (y z : S →L[ℂ] S) (u : Completion S) : (y + z).completion u = y.completion u + z.completion u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y + z).completion.continuous (y.completion.continuous.add z.completion.continuous)
  | ih a => simp [Completion.coe_add]
theorem w572083 (c : ℂ) (u : Completion S) : (algebraMap ℂ (S →L[ℂ] S) c).completion u = c • u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (algebraMap ℂ (S →L[ℂ] S) c).completion.continuous (continuous_const_smul c)
  | ih a => simp [Completion.coe_smul]
end w101995
open w101995
theorem w840650 : w085210 → w158429 → v190684 := by
  intro K F S _ _ P ⟨A, J, M⟩
  obtain ⟨w488808, w644468, w340981, hσ, w087208, w499361, -, -, w219439, -, -, -, w084172, w095679, -, adj, nm⟩ := K S P A
  have w421372 : ∀ u, P.σ (P.σ u) = u := fun u => DFunLike.congr_fun w087208 u
  have g := w113447 A M hσ w421372 w499361 adj
  have w098071 : P.N ∈ P.v784864 := Algebra.subset_adjoin (by simp)
  have gc : G P J P.w685942 := (g.v153197 w098071).v121055 (g.r w098071)
  have g1 : G P J P.v809484 := (g.add gc).smul _
  have g2 : G P J P.w199037 := (g.v121055 gc).smul _
  have w731638 : G P J P.w610938 := ((g2.v153197 w499361).r w499361).v480196
  have w969539 : G P J P.w277698 := ((g1.v153197 w499361).r w499361).v480196
  have w120277 : G P J P.d' := ((g.v153197 w499361).r w499361).v480196
  have w396367 : v393366 P.d P.d' := by rw [w340981]; exact (congrArg (v393366 · _) w644468).mpr (w189157 w488808.w002578 w488808.adj)
  have le : ∀ {a b : S}, ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 → ‖a‖ ≤ ‖b‖ := fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have st : ∀ X Y : Module.End ℂ S, v393366 X Y → G P J X → G P J Y → (∀ v, ‖(P.w199037 + P.w277698) v‖ ≤ ‖(X + Y) v‖) → ∀ u, w280460 (X + Y) u → P.v668392 u := fun X Y a p q l u h => by
    obtain ⟨s, hs, t⟩ := F S (X + Y) J (fun k => P.σ * J k * P.σ) (w223394 a) (fun k u v => (congrArg (fun w => ⟪J k u, w⟫_ℂ) (w421372 v)).symm.trans (M.symm k u (P.σ v))) M.bdd (v925712 M w396367)
      (p.add q).v392561.1 (p.add q).v392561.2 u h
    have t' : Tendsto (fun j => ‖(X + Y) (s j)‖) atTop (𝓝 0) := by simpa only [Completion.norm_coe, norm_zero] using t.norm
    refine ⟨s, hs, fun Z w512847 => squeeze_zero_norm (fun j => le_trans ?_ (l _)) t'⟩
    obtain ⟨-, n1, w570428, -, w074350⟩ := nm (s j)
    rw [w074350] at w570428
    simp only [List.mem_cons, List.not_mem_nil, or_false] at w512847
    rcases w512847 with rfl | rfl | rfl | rfl
    · exact le (w570428.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (w570428.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
  have four : ∀ u, P.v668392 u → w280460 P.v809484 u ∧ w280460 P.w199037 u ∧ w280460 P.w610938 u ∧ w280460 P.w277698 u := fun u ⟨s, hs, t⟩ =>
    ⟨w065835 hs w488808.w002578 (t _ (by simp)), w065835 hs w488808.adj (t _ (by simp)), w065835 hs w488808.w002578.symm (t _ (by simp)), w065835 hs w488808.adj.symm (t _ (by simp))⟩
  have s1 := st _ _ w396367 g w120277 fun v => le (by rw [(nm v).2.2.2.1]; nlinarith [sq_nonneg ‖(P.w199037 + P.w277698) v‖])
  have s2 := st _ _ w488808.adj g2 w969539 fun v => le_rfl
  have w624511 := st _ _ w488808.w002578 g1 w731638 fun v => (nm v).2.2.2.2.ge
  have hs : ∀ u, u ∈ P.w712746 ↔ P.v668392 u := fun u => ⟨fun h => s1 u (w533347 h.1 h.2), fun h => by
    obtain ⟨a, b, c, d⟩ := four u h
    exact ⟨(congrArg (w280460 · u) w644468).mpr (w533347 a b), (congrArg (w280460 · u) w340981).mpr (w533347 c d)⟩⟩
  refine ⟨fun u => ⟨hs u, (hs u).trans ⟨fun h => w533347 (four u h).2.1 (four u h).2.2.2, s2 u⟩, (hs u).trans ⟨fun h => w533347 (four u h).1 (four u h).2.2.1, w624511 u⟩,
    fun h => w533347 h.1 h.2, fun h => (hs u).2 (s1 u h)⟩, fun y hy => ?_⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro u hu
    obtain ⟨-, b, c, -⟩ := four u ((hs u).1 hu)
    obtain ⟨s, w684822, t⟩ := (hs u).1 hu
    have w763331 : v676901 P.L * P.w199037 - P.w199037 * v676901 P.L = (0 : ℂ) • P.w199037 := by rw [zero_smul, w084172.eq, sub_self]
    have tb := t P.w199037 (by simp)
    refine (hs _).2 (s2 _ ?_)
    rcases hy with rfl | rfl | rfl
    · exact v959090 w684822 w488808.adj A.w194572 w219439 w219439 tb tb b b
    · exact v959090 w684822 w488808.adj A.w075459.symm w763331 w095679 tb tb b c
    · exact v959090 w684822 w488808.adj A.w075459 w095679 w763331 tb (t P.w610938 (by simp)) b b
  | algebraMap c => exact fun u hu => by rw [w572083]; exact P.w712746.smul_mem c hu
  | add y z _ _ p q => exact fun u hu => by rw [w947723]; exact add_mem (p u hu) (q u hu)
  | mul y z _ _ p q => exact fun u hu => by rw [w040872]; exact p _ (q u hu)
end w675311.w776185
