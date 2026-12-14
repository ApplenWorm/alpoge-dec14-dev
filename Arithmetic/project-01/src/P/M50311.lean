import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M56999
import P.M96908
import P.M89814

namespace w353565.H

open Matrix Complex Filter Topology w242173.K w242173.K.w561525
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem w138600 {k k' : ℝ} {F G : V ν → ℂ} (h : w750543 Ω k F) (h' : w750543 Ω k' G) :
    w750543 Ω (k + k') (F * G) := by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨f * g, f1.mul g1, fun a => by
    simp only [Pi.mul_apply, f2, g2, ofReal_add, add_mul, w958366]; ring⟩

theorem w147927 (a b : V ν) (F) : v159054 1 a (v159054 1 b F) = ex (2 * sym b a) • v159054 1 b (v159054 1 a F) := by
  rw [w883849, w883849, smul_smul, ← w958366, w129431 a, add_comm a]
  congr 2
  push_cast
  ring

theorem w150567 {K : ℕ} (s : w421579 Ω) (K0 : K ≠ 0) (e : Even K) {F : V ν → ℂ} (h₂ : w750543 Ω K F)
    (h₃ : ∀ l, v159054 K (w502884 l) F = F) {G} (hG : G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2)) :
    w421579 ((K : ℂ) • Ω) ∧ ∀ b : w529675 ν K, ∃ c : ℂ, P b G = c • v159054 1 (v749107 b) (w385834 ((K : ℂ) • Ω)) ∧
      (P b G ≠ 0 → b.2 = fun _ => ⟨0, K0.bot_lt⟩) := by
  have := NeZero.mk K0
  have w450000 : (K : ℝ) ≠ 0 := NeZero.ne _
  have w456038 : (K : ℂ) ≠ 0 := NeZero.ne _
  have s' : w421579 ((K : ℂ) • Ω) := ⟨s.1.smul _, by
    convert s.2.smul (a := (K : ℝ)) (by positivity) using 1
    ext
    simp⟩
  have t : ∀ l : (ν → ℤ) × (ν → ℤ), v159054 1 (w502884 (l.1, (K : ℤ) • l.2)) G = G := fun l => funext fun y => by
    have := congrFun (h₃ l) (y.1, (K : ℝ)⁻¹ • y.2)
    rw [hG]
    convert this using 1
    simp only [v159054]
    congr 2
    · simp only [sym, w502884, dotProduct, Pi.smul_apply, smul_eq_mul, ← ofReal_mul, mul_sub,
        Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> field_simp
    · ext i <;> simp [w502884, mul_add, w450000]
  have g : w750543 ((K : ℂ) • Ω) 1 G := by
    obtain ⟨f, f₁, f₂⟩ := h₂
    refine ⟨fun z => f ((K : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun y => ?_⟩
    have : w443008 ((K : ℂ) • Ω) y = (K : ℂ) • w443008 Ω (y.1, (K : ℝ)⁻¹ • y.2) := by
      simp [w443008, w024670, smul_mulVec, smul_smul, w456038]
    simp only [hG, f₂, this, inv_smul_smul₀ w456038, dotProduct_smul, smul_eq_mul, ofReal_one, one_mul,
      ofReal_natCast]
  refine ⟨s', fun b => (w451127 s' e g (fun l => ?_) b).imp fun c hc => ⟨hc, fun ne => funext fun i => ?_⟩⟩
  · convert t ((K : ℤ) • l.1, l.2) using 2
    ext <;> simp [w502884]
  have p := t (Pi.single i 2, 0)
  rw [smul_zero] at p
  have q : v159054 1 (w502884 (Pi.single i 2, 0)) (P b G) = P b G := by
    rw [P, w760938]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, w006831, w006831, w147927, p, w319795, ofReal_intCast, w347996, one_smul]
  have p' := t (Pi.single i 1, 0)
  rw [smul_zero] at p'
  have q' : v159054 1 (w502884 (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, w760938]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, w006831, w006831, w147927, p', w319795, ofReal_intCast, w347996, one_smul]
  conv_lhs at q' => rw [hc, w006831, w147927, s'.w518426, dotProduct_zero, zpow_zero, one_smul,
    smul_comm, ← hc]
  obtain ⟨j, hj⟩ := w431108 (r := sym (v749107 b) (w502884 (Pi.single i 1, 0))) (by
    push_cast
    exact smul_left_injective ℂ ne (q'.trans (one_smul _ _).symm))
  rw [w047407] at hj
  simp only [sym, v749107, dotProduct_zero, dotProduct_single, mul_one, zero_sub] at hj
  have : ((b.2 i : ℕ) : ℤ) = K * -j := by
    field_simp at hj
    exact_mod_cast (by push_cast; linear_combination -hj : ((b.2 i : ℕ) : ℝ) = K * (-j : ℤ))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, this⟩) (b.2 i).2)

theorem w988843 (s : w421579 Ω) (k : ℕ) : ∃ F, w750543 Ω (2 * k : ℕ) F ∧
    (∀ l, v159054 (2 * k : ℕ) (w502884 l) F = F) ∧ F 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 s.w202960
  induction k with
  | zero => exact ⟨1, ⟨1, differentiable_const _, by simp [w287139]⟩,
      fun l => funext fun a => by simp [v159054, w287139], one_ne_zero⟩
  | succ k ih =>
    obtain ⟨F, a, b, c⟩ := ih
    refine ⟨F * (v159054 1 u (w385834 Ω) * v159054 1 (-u) (w385834 Ω)), ?_, fun l => funext fun y => ?_, ?_⟩
    · convert w138600 a (w138600 (s.w499379.v159054 s u) (s.w499379.v159054 s (-u))) using 1
      push_cast
      ring
    · have e₁ := congrFun (w147927 (w502884 l) u (w385834 Ω)) y
      have e₂ := congrFun (w147927 (w502884 l) (-u) (w385834 Ω)) y
      have e₃ := congrFun (b l) y
      rw [s.w518426, w006831, smul_smul, Pi.smul_apply, smul_eq_mul, v159054] at e₁ e₂
      rw [v159054] at e₃
      have e₄ : ex (2 * sym u (w502884 l)) * ex (2 * sym (-u) (w502884 l)) = 1 := by
        rw [← w958366, w985354, ← w287139]
        congr 1
        push_cast
        ring
      rw [v159054, show (((2 * (k + 1) : ℕ) : ℝ) : ℂ) * sym (w502884 l) y = ((2 * k : ℕ) : ℝ) * sym (w502884 l) y +
        (((1 : ℝ) : ℂ) * sym (w502884 l) y + (1 : ℝ) * sym (w502884 l) y) by push_cast; ring, w958366, w958366]
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (ex _) (ex _), e₁, e₂, e₃, mul_mul_mul_comm,
        mul_mul_mul_comm (ex _), e₄, w466175, one_mul, one_mul]
    · simpa [v159054, c, w714227, w932225] using hu

theorem w692870 (s : w421579 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : w750543 Ω (2 * k : ℕ) F) (h₃ : ∀ l, v159054 (2 * k : ℕ) (w502884 l) F = F)
    (h₄ : ∀ a, v166931 m a → F a = 0) : F = 0 := by
  obtain ⟨H, a₁, a₂, a₃⟩ := w988843 s k
  obtain ⟨d, rfl⟩ := h₁
  have e := even_two_mul k
  generalize 2 * k = K at *
  have K0 := left_ne_zero_of_mul h₀
  have := NeZero.mk K0
  have w450000 : (K : ℝ) ≠ 0 := NeZero.ne _
  have c0 : (Fintype.card (w529675 ν K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_contra ne
  obtain ⟨G, hG⟩ : ∃ G, G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2) := ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w502575 (m := K) (F := G)).trans_ne (smul_ne_zero c0 fun z => ne (funext fun y => by
      simpa [hG, w450000] using congrFun z (y.1, (K : ℝ) • y.2))))
  obtain ⟨c, p, q⟩ := (w150567 s K0 e h₂ h₃ hG).2 b
  have z : ∀ b' : w529675 ν K, (b'.2 = fun _ => ⟨0, K0.bot_lt⟩) → w385834 ((K : ℂ) • Ω) (v749107 b') = 0 :=
    fun b' q' => by
      have := congrFun p (v749107 b' - v749107 b)
      rw [P, Finset.sum_apply, Finset.sum_eq_zero fun x _ => by
        rw [Pi.smul_apply, S, Pi.smul_apply, v159054, hG]
        beta_reduce
        rw [h₄ _ ⟨h₀, (fun i => d * ((b'.1 i : ℕ) - (b.1 i : ℕ) + K * (x.1 i : ℕ)),
          fun i => d * (x.2 i : ℕ)), by
            ext i <;> simp [v749107, w502884, up, q', q hb] <;> field_simp⟩]
        simp, Pi.smul_apply, v159054, sub_add_cancel, smul_eq_mul, eq_comm] at this
      simpa [w714227, show c ≠ 0 from fun z => hb (by rw [p, z, zero_smul])] using this
  have := congrFun (w502575 (m := K) (F := fun y : V ν => H (y.1, (K : ℝ)⁻¹ • y.2))) 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun b' _ => by
    obtain ⟨c', p', q'⟩ := (w150567 s K0 e a₁ a₂ rfl).2 b'
    by_contra n
    exact n (by rw [p', Pi.smul_apply, v159054, zero_add, z b' (q' fun w => n (congrFun w 0))]; simp)] at this
  exact mul_ne_zero c0 a₃ (by simpa using! this.symm)

theorem w957259 (s : w421579 Ω) : AnalyticOnNhd ℂ (w619250 2 Ω) Set.univ :=
  w706034 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
    differentiableOn_id (fun _ _ => s) 2

theorem w450599 (s : w421579 Ω) (a : V ν) : ∃ c : ℂ, c ≠ 0 ∧ w619250 2 Ω (w443008 Ω a) = c • v821038 2 Ω a :=
  ⟨_, inv_ne_zero (w714227 _), by rw [s.w176660, inv_smul_smul₀ (w714227 _)]⟩

theorem w183181 (s : w421579 Ω) (z) : w619250 2 Ω z ≠ 0 := by
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨c, p, q⟩ := w450599 s a
  rw [hP, q]
  exact smul_ne_zero p (s.w937067 even_two two_ne_zero a)

theorem w991203 (s : w421579 Ω) {z w} :
    (∃ c : ℂ, w619250 2 Ω z = c • w619250 2 Ω w) ↔ ∃ l, z = w + w443008 Ω (w502884 l) := by
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨b, rfl⟩ := P.surjective w
  obtain ⟨c, p, q⟩ := w450599 s a
  obtain ⟨c', p', q'⟩ := w450599 s b
  rw [hP, q, q']
  refine ⟨fun ⟨x, e⟩ => (s.v803332 (c := c⁻¹ * (x * c')) (by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p])).imp fun l e => by rw [e, w479325],
    fun ⟨l, e⟩ => ?_⟩
  rw [← w479325, ← hP] at e
  exact ⟨_, by rw [P.injective e, s.w520184 even_two, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩

theorem w362126 (s : w421579 Ω) : ∃ K, IsCompact K ∧ ∀ z, ∃ x ∈ K, ∃ l, z = x + w443008 Ω (w502884 l) := by
  obtain ⟨P, hP⟩ := s.w867373
  refine ⟨P '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  refine ⟨_, ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_, rfl⟩,
    (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩
  · rw [← hP, ← map_add]
    congr 1
    ext i <;> simp [w502884]

theorem w321232 (s : w421579 Ω) {d : ℕ} {Q : MvPolynomial (w529675 ν 2) ℂ} (h : Q.IsHomogeneous d) :
    w750543 Ω (2 * (2 * d) : ℕ) (fun a => MvPolynomial.eval (v821038 2 Ω a) Q) ∧ ∀ l,
      v159054 (2 * (2 * d) : ℕ) (w502884 l) (fun a => MvPolynomial.eval (v821038 2 Ω a) Q) =
        fun a => MvPolynomial.eval (v821038 2 Ω a) Q := by
  have p : ∀ t : ℂ, ex t ^ d = ex (d * t) := fun t => by rw [ex, ex, ← exp_nat_mul, mul_left_comm]
  refine ⟨⟨fun z => MvPolynomial.eval (w619250 2 Ω z) Q, fun z => ?_, fun a => ?_⟩,
    fun l => funext fun a => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (w957259 s z trivial) i)
      Q).differentiableAt
  · beta_reduce
    rw [s.w176660, w421579.v565175 h, p]
    congr 2
    push_cast
    ring
  · rw [v159054, s.w520184 even_two, w421579.v565175 h, p, ← mul_assoc, ← w958366, w129431 a]
    convert one_mul _
    rw [← w287139]
    congr 1
    push_cast
    ring

end w353565.H
