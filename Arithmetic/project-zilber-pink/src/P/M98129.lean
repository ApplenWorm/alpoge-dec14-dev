import P.M73985
import P.M94547
import P.M29332

set_option autoImplicit false
noncomputable section
namespace w399838.w059462
open Matrix Complex Metric Filter Topology w581521 w581521.w260169
open W (w997872 w409063)
open w926680 (w770535 v974390 w687699 w917840 w975152 w738794 v508713 w934137)
open w964983 (v376252 w595371 w731612)
open w964983.P (w006277 w827375)
open w569026.Std (w929911)
variable {D : w063846}

theorem w066701 {t : Fin 2 → w427199 D.n ℝ} (h : w934137 D t) (w : w295602 D.n ℝ) (e : (1 + t 0 + (1 + t 1)) *ᵥ ad D.L ℝ D.y₀ *ᵥ w = 0) :
    ad D.L ℝ D.y₀ *ᵥ w = 0 := h.2 _ ⟨w, rfl⟩ (by
  simp only [add_mulVec, one_mulVec] at e
  generalize ad D.L ℝ D.y₀ *ᵥ w = v at e
  have n : ∀ i, w770535 D D.y₀ (t i *ᵥ v) = w770535 D D.y₀ v := fun i => by
    have := w929911 (h.1 i).1.1 D.y₀ v
    rwa [(h.1 i).2.2.1] at this
  have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
  have p := v477196 D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
  have e2 : w770535 D D.y₀ ((-2 : ℝ) • v) = 4 * w770535 D D.y₀ v := by
    simp only [w770535, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e1, e2, n, n] at p
  have w694113 : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
    have : 0 < w770535 D D.y₀ _ := w469697 (w253539 D) m
    linarith
  exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • w694113,
    by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • w694113⟩)
theorem w625908 {t : Fin 2 → w427199 D.n ℝ} (h : w934137 D t) {R e : ℕ} (am : w056814 R (1 + t 0 + (1 + t 1))) {β : (Fin e → ℂ) →L[ℂ] w295602 D.n ℂ}
    {μ : w295602 D.n ℂ →L[ℂ] (Fin e → ℂ)} (μβ : ∀ a, μ (β a) = a) (p : ∀ a, D.pm D.y₀ *ᵥ β a = β a)
    (k : ∀ i a, R * ‖a‖ < 1 → ∃ a', β a' = (t i).map ofReal *ᵥ β a ∧ ‖a'‖ ≤ R * ‖a‖) (a : Fin e → ℂ) :
    ∃ z : Fin 2 → Fin e → ℂ, z 0 + z 1 = a ∧ ∀ i, (t i).map ofReal *ᵥ β (z i) = β (z i) ∧ R * ‖z i‖ ≤ (2 + 2 * R) ^ (R + 5) * ‖a‖ := by
  have w669257 : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨τ, w456038, w475049⟩ : ∃ τ : Fin 2 → Module.End ℂ (Fin e → ℂ), (∀ i a, β (τ i a) = (t i).map ofReal *ᵥ β a) ∧
      ∀ i a, ‖τ i a‖ ≤ R * ‖a‖ := by
    let A := fun i => (LinearMap.toContinuousLinearMap ((t i).map ofReal).mulVecLin).comp β
    refine ⟨fun i => (μ.comp (A i)).toLinearMap, fun i a => sub_eq_zero.1 (norm_le_zero_iff.1 ((w479638 (β.comp (μ.comp (A i)) - A i) β
      (K := R) (M := 0) (fun a l => ?_) a).trans_eq (zero_mul _))), fun i => w479638 (μ.comp (A i)) (.id ℂ _) (K := R) fun a l => ?_⟩
    all_goals obtain ⟨a', (e : β a' = A i a), n⟩ := k i a l
    · simp [← e, μβ]
    · simpa [← e, μβ] using n
  have hT : ∀ w, β ((1 + τ 0 + (1 + τ 1)) w) = (1 + t 0 + (1 + t 1)).map ofReal *ᵥ β w := fun w => by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, w456038, Matrix.map_add _ ofReal_add, add_mulVec,
      Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have z : ∀ w, β w = 0 → w = 0 := fun w e => by rw [← μβ w, e, map_zero]
  have i : ∀ w, (1 + τ 0 + (1 + τ 1)) w = 0 → w = 0 := fun w e => z w (by
    have q : (ad D.L ℝ D.y₀).map ofReal *ᵥ ((2 : ℂ)⁻¹ • (I • β w - D.w046811 D.y₀ *ᵥ β w)) = β w := by
      rw [← N.w019269.w307075, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec]
      exact p w
    rw [← q]
    exact w756910 (w066701 h) (by rw [q, ← hT, e, map_zero]))
  have n : ∀ i w, ‖w + τ i w‖ ≤ (1 + R) * ‖w‖ := fun i w => by linarith [norm_add_le w (τ i w), w475049 i w]
  obtain ⟨P, p1, p2, w042049, w182631⟩ := am
  have b := w909189 i (M := 2 + 2 * R) (by linarith) (fun w => (norm_add_le_of_le (n 0 w) (n 1 w)).trans_eq (by ring)) R (R + 1) P p1
    (by omega) w042049 (LinearMap.ext fun w => z _ (by
      rw [w468006 β.map_add β.map_smul hT, w182631, Matrix.map_zero _ ofReal_zero, zero_mulVec]))
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 i) a
  refine ⟨fun i => w + τ i w, rfl, fun i => ⟨?_, (mul_le_mul_of_nonneg_left ((n i w).trans (mul_le_mul_of_nonneg_left (b w)
    (by positivity))) w669257).trans ?_⟩⟩
  · rw [map_add, w456038, mulVec_add, mulVec_mulVec, show (t i).map ofReal * (t i).map ofReal = (t i * t i).map ofReal from
      (Matrix.map_mul (f := ofRealHom)).symm, (h.1 i).2.1, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, add_comm]
  rw [show ∀ M x : ℝ, M ^ (R + 5) * x = M * (M * (M * (M * M ^ (R + 1)) * x)) from fun M x => by ring, Nat.cast_succ]
  exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (by positivity)

theorem w836139 (tr : w975152) (w292208 : w738794) (gp : v508713) (cn : w731612) (hn : w108477) {t : Fin 2 → w427199 D.n ℝ} (h : w934137 D t) {R : ℕ} (w597550 : w102596 R D.n)
    (am : w056814 R (1 + t 0 + (1 + t 1))) {C : ℝ} (hC : (2 + 2 * R) ^ (R + 5) ≤ C) {ν : Seminorm ℝ (w295602 D.n ℝ)}
    (hν : ∀ v, ν v ^ 2 = w770535 D D.y₀ v) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : w467740 (v527414 gp D) D.X e d) (μ : w295602 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = w253539 D ∧ S.c = C ∧
      (∀ x z, S.q x z = √(v974390 D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) ∧
      (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ w409063 D (t i)) ∧ (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.w750543 f → S.w361910 fun x => f x) ∧
      S.v405338 (fun g x => w917840 D g x) (fun x => v376252 D x) ∧ w599178 S C⁻¹ ((4 * (D.n + 1) * C ^ 9) ^ (D.n ^ 2 + 1)) := by
  obtain ⟨w886707, nR, c, w229224, c', w111335, -, w597550⟩ := w597550
  obtain ⟨nu, cl⟩ := w597550 D le_rfl
  have w588463 : (4 : ℝ) ≤ R := by exact_mod_cast le_trans (by omega) w886707
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 w229224
  have w998768 : 2 ^ c * (2 + 2 * R) ≤ C := le_trans (by
    rw [pow_succ]; gcongr; exact (pow_le_pow_left₀ two_pos.le (by linarith) c).trans (pow_le_pow_right₀ (by linarith) (by omega))) hC
  have v2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  have w790561 : 2 * 2 ^ c ≤ C := by nlinarith
  have w171972 : R ≤ C := by nlinarith
  have C1 : 1 ≤ C := by linarith
  have up : ∀ {a x : ℝ}, a ≤ R * x → 0 ≤ x → a ≤ C * x := fun l z => l.trans (mul_le_mul_of_nonneg_right w171972 z)
  have w807418 : ∀ {x : ℝ}, C * √x < 1 → R * √x < 1 := (up le_rfl (Real.sqrt_nonneg _)).trans_lt
  obtain ⟨w456038, w475049, w303567, -⟩ := (gp D).2.2.2.2 _ (w253539 D).2
  have cm : Continuous fun g : w427199 D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨e, w644468, -, β, χ₀, hχ⟩ := cl 1 D.y₀ ⟨w425014 (1 : v527414 gp D), mul_one _, one_mulVec _, (w253539 D).2⟩
  choose d _ _ B w652736 hψ using fun i => cl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, w838305, w862646⟩ := w667821 hχ (C := R) (by linarith) (Nat.cast_le.2 w111335)
  choose ψ p0 p1 p2 w042049 using fun i => w667821 (hψ i) (C := R) (by linarith) (Nat.cast_le.2 w111335)
  have w277002 : ∀ {e}, (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have w841755 : ∀ {e} {a : Fin e → ℂ}, R * ‖a‖ < 1 → a ∈ ball 0 1 := fun l => mem_ball_zero_iff.2
    ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt l)
  have w023185 : ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(v974390 D D.y₀ (χ a)) ∧ √(v974390 D D.y₀ (χ a)) ≤ ‖a‖ := fun a m => by
    simpa only [x0, zero_sub, norm_neg, w253539] using (x1 0 w277002).2.2 a m
  have w182631 : ∀ i, ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(v974390 D D.y₀ (ψ i a)) ∧ √(v974390 D D.y₀ (ψ i a)) ≤ ‖a‖ := fun i a m => by
    simpa only [p0, zero_sub, norm_neg, w253539] using (p1 i 0 w277002).2.2 a m
  have w330657 : ∀ (x : D.X) r, √(v974390 D D.y₀ x) ≤ r → R * r < 1 → ∃ a, β a = D.co D.y₀ x ∧ ‖a‖ ≤ R * r ∧ √(v974390 D D.y₀ x) ≤ ‖a‖ := fun x r l l' => by
    have k := mul_le_mul_of_nonneg_left l R.cast_nonneg
    obtain ⟨a, m, rfl⟩ := w838305 x ⟨x.2, one_mulVec _⟩ (k.trans_lt l')
    exact ⟨a, (x1 a m).2.1.symm, (w023185 a m).1.trans k, (w023185 a m).2⟩
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] w295602 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 w277002).1
    rw [w364310 ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 w277002).2.1.symm))] at this
    simpa [v974390, w770535, s0.ne'] using this)
  obtain ⟨μ, μβ⟩ : ∃ μ : _ →L[ℂ] _, ∀ a, μ (β a) = a := ⟨LinearMap.toContinuousLinearMap μ₀, LinearMap.congr_fun hμ⟩
  have w523663 : ∀ i b, R * ‖b‖ < 1 → ‖μ (B i b)‖ ≤ R * ‖b‖ ∧ ‖b‖ ≤ R * ‖μ (B i b)‖ := fun i b l => by
    obtain ⟨a, a1, a2, a3⟩ := w330657 _ _ (w182631 i b (w841755 l)).2 l
    rw [← (p1 i b (w841755 l)).2.1, ← a1, μβ]
    exact ⟨a2, (w182631 i b (w841755 l)).1.trans (mul_le_mul_of_nonneg_left a3 R.cast_nonneg)⟩
  have pβ := fun a => ((hχ.w370625 (β a)).1 ⟨a, rfl⟩).1
  have w592866 : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, μ (B 0 (b 0)) + μ (B 1 (b 1)) = a ∧ ∀ i, ‖b i‖ ≤ C * ‖a‖ := fun a => by
    obtain ⟨z, w617143, w020316⟩ := w625908 h am μβ pβ (fun i a l => by
      have k := (tr D D _ (w344810 (h.1 i).1)).2.2.1 D.y₀ (χ a)
      have k' := w929911 (h.1 i).1.1 D.y₀ (χ a - D.y₀)
      rw [(h.1 i).2.2.1, (x1 a (w841755 l)).2.1] at k
      rw [mulVec_sub, (h.1 i).2.2.1] at k'
      exact (w330657 ⟨_, (h.1 i).1.2 _ (χ a).2⟩ _ ((congrArg _ k').trans_le (w023185 a (w841755 l)).2) l).imp fun _ o => ⟨o.1.trans k, o.2.1⟩) a
    choose b hb using fun i => ((hψ i).w370625 (β (z i))).2 ⟨pβ _, (w020316 i).1⟩
    refine ⟨b, by rw [hb, hb, μβ, μβ, w617143], fun i => (w479638 (.id ℂ _) (μ.comp (B i)) (fun b l => (w523663 i b l).2) _).trans ?_⟩
    rw [ContinuousLinearMap.comp_apply, hb, μβ]
    exact (w020316 i).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg a))
  have w419095 : ∀ x z : D.X, v974390 D x z = v974390 D z x := fun x z => ((w292208 D _ x.2).2.2.1 _ z.2).2.2.1
  have w717334 : ∀ (x z : D.X) r, √(v974390 D z x) ≤ r → ∀ v, w770535 D x v ≤ (1 + r) ^ c * w770535 D z v := fun x z r l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (w855490 z v))
  have cmp := fun x z => w717334 x z 1
  rw [one_add_one_eq_two] at cmp
  have hl : ∀ f, D.w750543 f → ∀ (g : v527414 gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    w042049 i _ (((tr D D _ (w344810 (w425014 g))).2.2.2.1 f).1 hf)
  have n0 := apply_nonneg ν
  have sl : ∀ {r} {a b}, 0 ≤ r → w770535 D D.y₀ a ≤ r ^ 2 * w770535 D D.y₀ b → ν a ≤ r * ν b := fun w575353 l =>
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, hν, hν]) (mul_nonneg w575353 (n0 _))).2
  have is : ∀ {g}, g ∈ w997872 D → g *ᵥ D.y₀ = D.y₀ → ∀ v, w770535 D D.y₀ (g *ᵥ v) = w770535 D D.y₀ v := fun m e v => by
    have := w929911 ((gp D).2.2.1 _ m).1.1 D.y₀ v
    rwa [e] at this
  have is' : ∀ κ : v527414 gp D, κ • w253539 D = w253539 D → ∀ v, ν (κ.1 *ᵥ v) = ν v := fun κ e v =>
    (sq_eq_sq₀ (n0 _) (n0 _)).1 (by rw [hν, hν, is κ.2 (congrArg Subtype.val e)])
  refine ⟨e, d, {
    y := w253539 D, q := fun x z => √(v974390 D x z), N := fun r => {u | ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v}, Λ := fun i => {x | x.1 ∈ w409063 D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, w555943 := fun x z => ?_, qs := fun x z => congrArg _ (w419095 x z), w168633 := fun g x z => ?_
    w020806 := fun x z w l => ?_, qc := ?_, cp := ?_, cn := ?_, nb := v072991 (w253539 D).2 hν _
    tr := fun x => let ⟨v, _, e, _⟩ := w303567 _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
    nm := fun _ _ l u hu v => (hu v).trans (mul_le_mul_of_nonneg_right l (n0 v)), w770535 := fun r w575353 u hu x l => ?_, w013014 := x0
    w113164 := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], fun b hb => ((x1 a ha).2.2 b hb).imp_left (up · (Real.sqrt_nonneg _))⟩
    w316821 := fun x l => w838305 x ⟨x.2, one_mulVec _⟩ (w807418 l), w155750 := p0
    w132914 := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, (w182631 i a ha).imp_left (up · (Real.sqrt_nonneg _))⟩
    w035195 := fun i x m l => p2 i x m (w807418 l)
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    w020667 := fun a => let ⟨b, e, _⟩ := w592866 a; ⟨b 0, b 1, e⟩ }, μ, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, hl, ?_, w588463.trans w171972, (Nat.cast_le.2 (w644468.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR))).trans w171972,
    (mul_inv_cancel₀ (show C ≠ 0 by positivity)).ge, by positivity, fun v => by simp, fun r s w575353 r1 s0 u hu v w573381 w => ?_,
    fun s x s0 s1 l => ?_, fun r u hu κ e v => ?_, fun v ε w573381 p hp => ?_, w592866,
    fun i b => up (w479638 (μ.comp (B i)) (.id ℂ _) (fun b l => (w523663 i b l).1) b) (norm_nonneg b)⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (w469697 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [v974390, w770535]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans (w929911 (w425014 g).1 _ _))
  · have a : √(v974390 D x z) ^ 2 = w770535 D x (z - x) := Real.sq_sqrt (w855490 x _)
    have b : √(v974390 D z w) ^ 2 = w770535 D z (w - z) := Real.sq_sqrt (w855490 z _)
    have p := v477196 x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (w419095 x z ▸ l) (w - z)
    refine w539224 C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right w790561 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(v974390 D x z) * √(v974390 D z w)) := by positivity
    rw [add_sq, a, b, v974390]
    linarith [w855490 x (w - z - (z - x)), mul_le_mul_of_nonneg_right v2 (w855490 x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ v527414 gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert w456038 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert w475049 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · have k := pow_le_pow_left₀ (n0 _) (hu x) 2
    have p := v477196 D.y₀ (x - D.y₀) D.y₀
    have l' : w770535 D D.y₀ (x - D.y₀) ≤ 1 := Real.sqrt_le_one.1 l
    have z : 0 ≤ w770535 D D.y₀ (x - D.y₀ - D.y₀) := w855490 (w253539 D) _
    have o := (nu _ x.2 D.y₀ (w253539 D).2).2.2.2.2.2.2.1
    rw [sub_add_cancel] at p
    rw [mul_pow, hν, hν, sub_mulVec, one_mulVec] at k
    refine w539224 C1 w575353 ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 2 + 2 * (R : ℝ) by linarith) (sq_nonneg r))) (by positivity)).trans ?_))
    linarith [mul_le_mul_of_nonneg_right w998768 (sq_nonneg r)]
  · have w450000 : w595371 D D.y₀ = 1 := by simp [w595371, w598952, w063846.e2, L.w611040]
    obtain ⟨_, _, w586492, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans           (congrArg (D.w825404 · x.1) (Matrix.map_mul (f := ofRealHom))) ((w240050.K.w692588 cn (w425014 g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(w586492      _ x.2).1, (w586492 _ x.2).2.1, ?_⟩, fun g => hl _ (w006277 cn _).1, fun g => w862646 _ (w006277 cn _).1⟩
    · have := congrArg norm (((w292208 D     _ x.2).2.2.1 _ x.2).2.2.2 _ (w425014 g))
      rwa [norm_mul, norm_mul, norm_star,    mul_assoc, ← pow_two] at this
    · have := (nu _ x.2 D.y₀ (w253539 D).2).2.2.1
      have z : 0 ≤ v974390 D D.y₀ x := w855490 (w253539 D) _
      have g1 : v376252 D D.y₀ = 1 :=        by rw [w964983.v376252, w450000, w827375 cn (y := D.y₀) (w253539 D).2, norm_one]
      rw [w687699, w450000, g1, w827375 cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (w586492 _ x.2).1.le)
      change _ ≤ Real.exp (C * √(v974390     D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by           positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (c1.trans w171972) z)
  · rw [show (u * v).1 - 1 = (u.1 - 1) * (v.1 - 1) + (v.1 - 1) + (u.1 - 1) by rw [Submonoid.coe_mul]; noncomm_ring, add_mulVec,
      add_mulVec, ← mulVec_mulVec]
    refine ((map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add ((hu _).trans
      ((mul_le_of_le_one_left (n0 _) r1).trans (w573381 w))) (w573381 w))) (hu w))).trans_eq (by ring)
  · obtain ⟨x, m⟩ := x
    obtain ⟨v, p, rfl, -⟩ := w303567 _ m
    refine ⟨⟨_, (gp D).2.1 v⟩, fun w => sl (by positivity) ((w120763 (w253539 D).2 p ((gp D).2.2.1 _ ((gp D).2.1 v)).1.1 (fun w =>
      ⟨w717334 ⟨_, m⟩ _ _ l w, w717334 _ ⟨_, m⟩ _ (w419095 _ _ ▸ l) w⟩) w).trans (mul_le_mul_of_nonneg_right ?_ (w855490 (w253539 D) w))), rfl⟩
    change _ ≤ (C * s) ^ 2
    linarith [w928390 c (sq_nonneg s) (pow_le_one₀ s0 s1), sq_nonneg s, mul_le_mul_of_nonneg_right (w790561.trans (le_self_pow₀ C1
      two_ne_zero)) (sq_nonneg s)]
  · rw [← is' κ e, ← is' κ e v, mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_assoc, mul_inv_cancel_left, Submonoid.coe_mul,
      mul_one, ← sub_one_mul, ← mulVec_mulVec]
    exact hu _
  · have ex := Subtype.val_injective.extend_apply v 0
    have := hn D.n (D.w569409 D.y₀) _ (C ^ 9)⁻¹ ε (Function.extend Subtype.val v 0) (w964983.P.v749107 (w253539 D).2).2 w475049
      (fun p m w => (is m.1 m.2 w).trans_le (by rw [one_pow, one_mul, w770535])) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ C1))
      (fun p m q m' o => by
        rw [ex ⟨p, m.1⟩, ex ⟨q, m'.1⟩]
        refine w573381 _ _ (Subtype.ext m'.2) (Subtype.ext m.2) fun w => ?_
        rw [← is' ⟨q, m'.1⟩ (Subtype.ext m'.2), mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_inv_cancel_left, mul_one]
        exact sl (by positivity) (o w)) p.1 ⟨p.2, congrArg Subtype.val hp⟩ (1 : v527414 gp D).1 ⟨(1 : v527414 gp D).2, one_mulVec _⟩
    rwa [ex, ex, div_inv_eq_mul] at this
end w399838.w059462
