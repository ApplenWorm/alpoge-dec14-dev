import P.M47783
import P.M37331
import P.M99484

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.E
open Matrix Complex w581521.L Metric Finset
open W (v699051 w137743 w093127 w739545 w945785 w409063 w225675)
open w964983 (w379299 v376252 w595371)
variable {D₁ D : w063846} {g : Matrix (Fin D.n) (Fin D₁.n) ℝ} {g' : Matrix (Fin D₁.n) (Fin D.n) ℝ} {t P : w427199 D₁.n ℝ} {j : ℕ}
theorem w037446 {m n : ℕ} (e : m = n) {g : Matrix (Fin n) (Fin m) ℝ} (r : g.rank = m) :
    ∃ g' : Matrix (Fin m) (Fin n) ℝ, g * g' = 1 ∧ g' * g = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (w617245 g r)
  exact ⟨_, u.mul_inv, u.inv_mul⟩
theorem w382937 {d : ℕ} {G : (Fin d → ℂ) → ℂ} (h : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (w575353 : 0 < r) (r1 : r < 1) : ∃ ζ : ℂ, ‖ζ‖ = r ∧
    ‖G 0‖ ^ Fintype.card (Fin d × Fin 4) ≤ ∏ p : Fin d × Fin 4, ‖G (Pi.single p.1 (I ^ p.2.1 * ζ))‖ := by
  obtain ⟨ζ, m, k⟩ := exists_mem_frontier_isMaxOn_norm (f := fun ζ : ℂ => ∏ p : Fin d × Fin 4, G (Pi.single p.1 (I ^ p.2.1 * ζ)))
    isBounded_ball ⟨0, mem_ball_self w575353⟩ (DifferentiableOn.diffContOnCl_ball (U := ball 0 1) (.fun_finset_prod fun p _ => h.comp
      ((ContinuousLinearMap.single ℂ (fun _ => ℂ) p.1).differentiable.comp (differentiable_id.const_mul _)).differentiableOn
        fun ζ m => by simpa [Pi.norm_single] using m) (closedBall_subset_ball r1))
  rw [frontier_ball _ w575353.ne'] at m
  exact ⟨ζ, mem_sphere_zero_iff_norm.1 m, by simpa [norm_prod] using k (subset_closure (mem_ball_self w575353))⟩
theorem w084680 (s : v699051 D) {ω : w427199 D.n ℝ} (c : ∀ x, ω * ad D.L ℝ x = ad D.L ℝ x * ω) {v} (v0 : v ≠ 0) (e : ω *ᵥ w729349 v = 0) : ω = 0 := by
  have := (s.2 (LinearMap.ker (ω.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _)) fun x y (m : ω *ᵥ w729349 y = 0) =>
    show ω *ᵥ w729349 _ = 0 by
      rw [show w729349 (ad D.L ℚ x *ᵥ y) = ad D.L ℝ (w729349 x) *ᵥ w729349 y from funext fun i => by simp [w729349, ad, mulVec, dotProduct, Matrix.sum_apply],
        mulVec_mulVec, c, ← mulVec_mulVec, m, mulVec_zero]).resolve_left fun z => v0 (z.le e)
  ext a b
  have k : ω *ᵥ w729349 (Pi.single b 1) = 0 := this.ge Submodule.mem_top
  rw [show w729349 (Pi.single b 1) = Pi.single b 1 from funext fun i => by by_cases o : i = b <;> simp [w729349, o], mulVec_single_one] at k
  exact congrFun k a
theorem w754151 (gp : v508713) (hI : v601406 D₁ t D₁.y₀) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) {y} (m : y ∈ w409063 D₁ t) :
    ∃ h, w945785 D₁ D₁ h ∧ IsUnit h ∧ h *ᵥ D₁.y₀ = y ∧ P * h = h * P ∧ ∀ x ∈ w409063 D₁ t, h *ᵥ x ∈ w409063 D₁ t := by
  obtain ⟨v, -, e, f⟩ := ((gp D₁).2.2.2.2 _ hI.2.2.2).2.2.1 y m.1
  have a := ((gp D₁).2.2.1 _ ((gp D₁).2.1 v)).1
  have u := (isUnit_iff_isUnit_det _).2 a.1.1
  have c : Commute t (ad D₁.L ℝ v) := (hI.1.1.2 v).trans (by rw [f t hI.1 m.2 hI.2.2.1])
  exact ⟨_, ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, a.1.2, e ▸ m.1⟩, u, e.symm, Commute.exp_right (pc v),
    fun x k => ⟨a.2 x k.1, by rw [mulVec_mulVec, c.exp_right.eq, ← mulVec_mulVec, k.2]⟩⟩
section
variable (a : w945785 D₁ D g) (i : g * g' = 1) (i' : g' * g = 1)
include a i
theorem w637983 (x) : ad D.L ℝ (g *ᵥ x) = g * ad D₁.L ℝ x * g' := by rw [a.2.2.1, Matrix.mul_assoc, i, mul_one]
omit a in
theorem w557987 (Q : w427199 D.n ℝ) (B : Matrix (Fin D.n) (Fin j) ℝ) : (g' * B)ᵀ * (gᵀ * Q * g) * (g' * B) = Bᵀ * Q * B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.mul_assoc g, Matrix.mul_assoc _ g, i,
    Matrix.one_mul, Matrix.mul_one]
include i'
theorem w229498 : gᵀ * w825663 D.L ℝ * g = w825663 D₁.L ℝ := w307637 fun u v => by
  rw [← w263444, w891079, w891079, w637983 a i v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.2.2.1, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, i', one_mul]
theorem w751311 (x) : gᵀ * D.w569409 (g *ᵥ x) * g = D₁.w569409 x := by
  rw [w063846.w569409, w063846.w569409, ← w229498 a i i', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add g, Matrix.smul_mul, Matrix.mul_smul, sq, sq, Matrix.mul_assoc, ← a.2.2.1,
    ← Matrix.mul_assoc (ad _ _ _), ← a.2.2.1, Matrix.mul_assoc g, Matrix.one_mul, Matrix.mul_one]
theorem v620471 (s : v699051 D) (P0 : P ≠ 0) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) (w : g * P * g' ∈ Submodule.span ℝ (w093127 '' w137743 D))
    {S : Set (w427199 D.n ℤ)} (hS : (Submodule.span ℚ (w692049.w277309 '' S) : Set (w427199 D.n ℚ)) = w137743 D) {y} {H : ℝ} (m : y ∈ D.X)
    (b : ∀ ω ∈ S, ∀ v, w770535 D y (ω.map Int.cast *ᵥ v) ≤ H * w770535 D y v) (k : ∀ v w, (v ⬝ᵥ w825663 D.L ℝ *ᵥ w) ^ 2 ≤ w770535 D y v * w770535 D y w)
    {B : Matrix (Fin D.n) (Fin (j + 1)) ℤ} (r : (B.map (Int.cast : ℤ → ℝ)).rank = j + 1)
    (h : ∀ l, w555943 (D.w569409 y) (Bᵀ l) < 1 ∧ ∀ w, w555943 (D.w569409 y) w ≤ H * w555943 (D.w569409 y) (Bᵀ l) → ∃ z, w = B *ᵥ z) :
    let B' := g' * B.map (Int.cast : ℤ → ℝ)
    B'.rank = j + 1 ∧ B'ᵀ * w825663 D₁.L ℝ * B' = 0 ∧ (∃ A : w427199 (j + 1) ℝ, P * B' = B' * A) ∧ P * B' ≠ 0 := by
  have c : ∀ l, (B.map (Int.cast : ℤ → ℝ))ᵀ l = w729349 (w684624 (Bᵀ l)) := fun l => funext fun _ => (Rat.cast_intCast _).symm
  have e : P * g' = g' * (g * P * g') := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i', one_mul]
  refine ⟨(rank_le_width _).antisymm ?_, ?_, ?_, fun z => P0 ?_⟩
  · have := rank_mul_le_right g (g' * B.map (Int.cast : ℤ → ℝ))
    rwa [← Matrix.mul_assoc, i, Matrix.one_mul, r] at this
  · rw [← w229498 a i i', w557987 i]
    ext l l'
    have := (k _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (w602084 D m _) (h l).1 (h l').1.le)
    refine (dotProduct_mulVec ((B.map Int.cast)ᵀ l) (w825663 D.L ℝ) ((B.map Int.cast)ᵀ l')).symm.trans ?_
    rw [c, c]
    rw [show w729349 (w684624 (Bᵀ l)) ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 (w684624 (Bᵀ l')) = (Bᵀ l ⬝ᵥ w825663 D.L ℤ *ᵥ Bᵀ l' : ℤ) by
      simp [w729349, w684624, dotProduct, mulVec, w825663]] at this ⊢
    exact Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ((sq_lt_one_iff_abs_lt_one _).1 (by exact_mod_cast this)))
  · let V := (LinearMap.range (mulLeftLinearMap (Fin (j + 1)) ℝ (B.map (Int.cast : ℤ → ℝ)))).comap
      (mulRightLinearMap (Fin D.n) ℝ (B.map (Int.cast : ℤ → ℝ)))
    have : Submodule.span ℚ (w692049.w277309 '' S) ≤ (V.restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix := Submodule.span_le.2 (by
      rintro _ ⟨ω, o, rfl⟩
      choose z hz using fun l => (h l).2 (ω *ᵥ Bᵀ l) (by rw [w555943, w454314]; exact b ω o _)
      refine ⟨(of z)ᵀ.map Int.cast, Matrix.ext fun l l' => ?_⟩
      simpa [mul_apply, mulVec, dotProduct, w692049.w277309] using congrArg (fun v => ((v l : ℤ) : ℝ)) (hz l').symm)
    obtain ⟨A, hA⟩ := Submodule.span_le (p := V).2 (by rintro _ ⟨ω, o, rfl⟩; exact this (hS.ge o)) w
    exact ⟨A, by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc g']; exact congrArg _ hA.symm⟩
  have := w084680 s (ω := g * P * g') (fun x => by
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, w637983 a i]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g' g, i', Matrix.one_mul]
    rw [← Matrix.mul_assoc P, pc, Matrix.mul_assoc]) (v := w684624 (Bᵀ 0)) (fun o => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun
      (w617245 _ r (a₁ := Pi.single 0 1) (a₂ := 0) (by
        rw [mulVec_single_one, mulVec_zero]; exact (c 0).trans (o ▸ funext fun _ => Rat.cast_zero))) 0))) (by
    rw [← c, show _ *ᵥ _ = (g * P * g' * B.map (Int.cast : ℤ → ℝ))ᵀ 0 from rfl, Matrix.mul_assoc, Matrix.mul_assoc, z, Matrix.mul_zero]
    rfl)
  rw [← mul_one P, ← i', ← Matrix.mul_assoc, e, this, Matrix.mul_zero, Matrix.zero_mul]
end
theorem v253188 : w610074 := fun tr w193343 gp nu w562521 w894435 w219048 w684624 D₁ t P w425014 tt ty hW P0 PP pc => by
  have hI : v601406 D₁ t D₁.y₀ := ⟨w425014, tt, ty, mem_connectedComponentIn D₁.mem⟩
  obtain ⟨c₁, -, nu⟩ := nu D₁.n
  obtain ⟨c₂, -, w562521⟩ := w562521 D₁.n
  obtain ⟨d, -, -, β, χ, ch⟩ := w562521 D₁ le_rfl t _ hI
  obtain ⟨r, s, w009972, w575353, r1, s0, w512593, w130284⟩ := w219048 D₁ t P hI hW PP pc c₂ d β χ ch
  obtain ⟨η, w305028, w449444, w512593⟩ : ∃ η ≤ w009972, η ≤ 1 ∧ 0 < η := ⟨_, min_le_left _ _, min_le_right _ _, lt_min w512593 one_pos⟩
  obtain ⟨c₃, w684624⟩ := w684624 D₁.n
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  choose K K1 lt using fun n => w502884 w894435 n s0 w512593 w449444 T1
  choose m hm using fun n => w658188 w894435 n s0
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (K D₁.n) one_lt_two
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * 2 ^ c₁ : ℝ) (Real.one_lt_exp_iff.2 (half_pos w512593))
  obtain ⟨c, hc⟩ : ∃ c, c = (a + c₃) * (D₁.n + 1) + m D₁.n * C * 2 := ⟨_, rfl⟩
  refine ⟨c, fun D g X Z k f w563522 w344810 w dt w450000 hf b x w404413 w456816 => ?_⟩
  rw [w344810.2.1] at ha hc
  obtain ⟨-, S, hS, w942729⟩ := w684624 D X w344810.2.1.ge w563522 dt
  have w468464 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have w979360 := one_le_mul_of_one_le_of_one_le (K1 D.n) H1
  have w315688 := (tr D₁ D g w344810).1.1
  have pd := fun y (u : y ∈ w409063 D₁ t) => w363650 D (w315688 u.1)
  let α := fun y => v599770 s (K D.n * (X + 2) ^ c₃) (D.w569409 (g *ᵥ y))
  have w317976 : ∀ y ∈ w409063 D₁ t, 1 ≤ α y := fun y u => w880498 w894435 (pd y u) w979360
  have w603763 : ∀ x ∈ D.X, ∀ y ∈ D.X, v974390 D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.w569409 y - D.w569409 x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((w363650 D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (w363650 D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D w344810.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (w602084 D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have w865068 : ∀ D' g, w945785 D₁ D' g → ∀ a ∈ ball 0 1, v974390 D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ v974390 D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g w344810 a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [v974390, v974390, ← mulVec_sub, ← mulVec_sub, (tr _ _ g w344810).2.1, (tr _ _ g w344810).2.1, ← ch.w069986.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.w750543 f → (∀ y ∈ w409063 D₁ t, w225675 D₁ k f y ≤ 1) → 0 < w225675 D₁ k f x → ∃ y ∈ w409063 D₁ t, w739545 D ((X + 2) ^ c) (g *ᵥ y) ∧
      w225675 D₁ k f x / α x ^ (C * (k + 1)) ≤ w225675 D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ w225675 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine w842031 (Φ := fun y => w225675 D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (w317976 y u))).trans
      (b y u)) (fun y u w408590 => ?_) w404413 (div_pos p (pow_pos (one_pos.trans_le (w317976 x w404413)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, w156232, w347106, rfl, w353116, w941228⟩ := w754151 gp hI pc u
    have w047157 : w945785 D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 w347106)).trans w344810.1, w344810.2.1, fun x => by
      rw [Matrix.mul_assoc, w156232.2.2.1, ← Matrix.mul_assoc, w344810.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ w315688 u.1⟩
    obtain ⟨g', i, i'⟩ := w037446 w344810.2.1 w047157.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := w347106.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← w353116, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => w941228 _ (ch.pt a v).1
    have w268486 : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), w113447 (D₁.w569409 x) (g' * B) = w113447 (D.w569409 (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [w113447, ← w751311 w047157 i i', w557987 i, mulVec_mulVec, w113447]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt D.n _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => w408590 ⟨w315688 u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.le.trans (pow_le_pow_left₀ two_pos.le w468464 a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (w602084 D (w315688 u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := v620471 (j := j) (B := B) w047157 i i' w563522 P0 pc w' hS (w315688 u.1) (fun ω o => w942729 ω o _ (w315688 u.1))
        (fun v w => ((nu D w344810.2.1.ge _ (w315688 u.1) _ (w315688 u.1)).2.2.2.2.2.2.2 v w).2) r l
      w130284 ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (w317976 y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := w603763 _ (w315688 u.1) _ (w315688 u.1) (by simp [v974390, w770535])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [w575353.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos w512593 (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have w499379 : ∀ F, D₁.w750543 F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, w802905, w538570⟩ := ((w193343 D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h w156232).2.2.2.1 F).1 o)
      exact (w802905.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (w538570 _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have w271445 := fun x v => ((w193343 D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => w938658 D₁ k f x _ (w271445 x v) (norm_pos_iff.2 (w271445 _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := w382937 (((w499379 f hf).fun_mul ((w499379 _ (w609422 D₁ (w595371 D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(v376252 D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) w575353 r1
    obtain ⟨p, l'⟩ := w411932 (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := w865068 D _ w047157 _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), w603763 _ (w315688 (fx _ (ms p ζ e)).1) _ (w315688 u.1) (by simpa only [mulVec_mulVec] using o.1),
          w603763 _ (w315688 u.1) _ (w315688 (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [w268486] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (w181371 (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show w687699 D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (w271445 _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.w069986.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨w802905, -, w538570, -⟩ := nu D₁ le_rfl _ v _ u.1
        have w179563 := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (w538570.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (w602084 D₁ u.1 _)) ((add_le_add le_rfl
            (w865068 _ h w156232 _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) w802905.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) w179563 k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ w225675 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((w193343 D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [w225675])
      (by simp [w225675])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have w752523 := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (w317976 x w404413)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (w317976 y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (w317976 x w404413))
      (hm D.n _ Z (X + Z + 2) _ (pd x w404413) w979360 (by linarith) w752523 (by linarith) w456816.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))

end w581521.w926680.E
