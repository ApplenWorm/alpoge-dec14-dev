import P.M42459
import P.M13492
set_option autoImplicit false

noncomputable section
namespace w249175.P
open MvPolynomial w242173.K w242173.K.w561525 w123946 w892023 w966107
open scoped Matrix
variable {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ}

theorem w966107.v430934 (s : w421579 W) (c : w529675 (Fin h) 4 → ℂ) (z : ∀ v, ∑ b, c b * v821038 4 W v b = 0) (b : w529675 (Fin h) 4) : c b = 0 := by
  have z' : ∀ w, ∑ b, c b * w242173.K.v159054 1 (v749107 b) (w385834 W) w = 0 := fun w => by
    have := z ((((4 : ℕ) : ℝ))⁻¹ • w)
    simp only [v821038, smul_inv_smul₀ (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)] at this
    exact this
  let χ : w529675 (Fin h) 4 → Multiplicative ((Fin h → ℤ) × (Fin h → ℤ)) →* ℂ := fun b =>
    { toFun := fun l => ex ((2 * sym (v749107 b) (w502884 l.toAdd) : ℝ) : ℂ)
      map_one' := by
        have : sym (v749107 b) (0 : V (Fin h)) = 0 := by simp [sym]
        rw [toAdd_one, w488219, this, mul_zero, Complex.ofReal_zero, w287139]
      map_mul' := fun l l' => by rw [toAdd_mul, w240570, w668331, mul_add, Complex.ofReal_add, w958366] }
  have inj : Function.Injective χ := fun b b' q => by
    have k : ∀ l, ∃ m : ℤ, sym (v749107 b) (w502884 l) - sym (v749107 b') (w502884 l) = m := fun l => w431108 (mul_right_cancel₀ (w714227 ((2 * sym (v749107 b') (w502884 l) : ℝ) : ℂ)) (by
      rw [one_mul, ← w958366, ← Complex.ofReal_add, ← mul_add, sub_add_cancel]
      exact DFunLike.congr_fun q (Multiplicative.ofAdd l)))
    have f : ∀ (u u' : Fin 4) (m : ℤ), ((u : ℕ) : ℝ) / (4 : ℕ) - ((u' : ℕ) : ℝ) / (4 : ℕ) = m → u = u' := fun u u' m a => by
      have : ((u : ℕ) : ℝ) - (u' : ℕ) = 4 * m := by push_cast at a; linarith
      have : ((u : ℕ) : ℤ) - (u' : ℕ) = 4 * m := by exact_mod_cast this
      omega
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨m, a⟩ := k (0, Pi.single i 1)
      rw [w547102] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, sub_zero] at a
      exact f _ _ m a
    · obtain ⟨m, a⟩ := k (Pi.single i 1, 0)
      rw [w047407] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, zero_sub, neg_sub_neg] at a
      exact (f _ _ m a).symm
  obtain ⟨w, hw⟩ := (w397068 s (v749107 b)).nonempty
  have a := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) (fun b => c b * w242173.K.v159054 1 (v749107 b) (w385834 W) w) (funext fun l => by
    have q := z' (w + w502884 l.toAdd)
    simp only [w296844 s] at q
    refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (l.toAdd.1 ⬝ᵥ l.toAdd.2) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) (w714227 (-(sym (w502884 l.toAdd) w : ℝ)))) ?_
    rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero, ← q]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * (c b * w242173.K.v159054 1 (v749107 b) (w385834 W) w * ex ((2 * sym (v749107 b) (w502884 l.toAdd) : ℝ) : ℂ)) = _
    ring) b
  exact (mul_eq_zero.1 a).resolve_right (mul_ne_zero (w714227 _) (add_comm (v749107 b) w ▸ hw))

theorem w783019 (w833144 : w249175.w624149) : w249175.w400571 := by
  intro h e W c₀ ε θ w457948 T _ x τ ρ w715738
  have s := w457948.sg
  obtain ⟨π, hπ⟩ := s.w867373
  have w592866 : ∀ z, ∃ v, w443008 W v = z := fun z => hπ ▸ π.surjective z
  have w381392 : AnalyticOnNhd ℂ (w619250 4 W) Set.univ :=
    w706034 (Ω := fun _ => W) (z := fun u => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => s) 4
  have w944199 : ∀ a (v : V (Fin h)), ρ a = v → ∃ t : ℂ, t ≠ 0 ∧ v821038 4 W v = t • (e ∘ x a) := fun a v q => (w715738.val a v q).imp fun t k =>
    ⟨fun z => s.w937067 (m := 4) (by decide) (by decide) v (by rw [k, z, zero_smul]), k⟩
  have up : ∀ a (q : Q), ∃ (t : ℂ) (v : V (Fin h)), e ∘ (q • x a) = t • v821038 4 W v := fun a q => by
    obtain ⟨v, w573381⟩ := QuotientAddGroup.mk_surjective (ρ a)
    obtain ⟨t, t0, k⟩ := w944199 a v w573381.symm
    refine ⟨e q * t⁻¹, v, ?_⟩
    rw [k, mul_smul, inv_smul_smul₀ t0]
    exact funext fun i => map_mul e q (x a i)
  have w726233 : DenseRange (v382633 : w811617 (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
  have w684590 : ∀ P, w929671 x P ↔ ∀ (t : ℂ) z, eval₂ e (t • w619250 4 W z) P = 0 := fun P => ⟨fun q t z => by
    obtain ⟨v, rfl⟩ := w592866 z
    have w130284 : Continuous fun v => eval₂ e (t • w619250 4 W (w443008 W v)) P :=
      (w464246 e (Y := fun z => t • w619250 4 W z) (fun p _ => (w381392 p trivial).const_smul (c := t)) P).continuous.comp (hπ ▸ π.continuous : Continuous (w443008 W))
    refine w726233.induction_on v (isClosed_eq w130284 continuous_const) fun a => ?_
    obtain ⟨u, -, k⟩ := w944199 _ _ (w715738.tor a)
    rw [s.w176660] at k
    rw [(eq_inv_smul_iff₀ (w714227 _)).2 k, smul_smul, smul_smul]
    exact all e _ P (q _) _, fun q a u => e.injective (by
    obtain ⟨t, v, k⟩ := up a u
    rw [ev, k, s.w176660, smul_smul, q, map_zero])⟩
  refine ⟨fun P P' q => (w403806 e w381392 P P' ((w684590 _).1 q)).imp (w684590 _).2 (w684590 _).2, fun P q p => ?_, fun P P' n c nz hc q => ?_⟩
  · obtain ⟨c, rfl⟩ := w966107.v122109 p
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(map_eq_zero e).1 (v430934 s (fun b => e (c b)) (fun v => ?_) b), map_zero, zero_mul]
    have := (w684590 _).1 q (ex ((4 : ℕ) ^ 2 * (w040329 v.1 ⬝ᵥ w443008 W v))) (w443008 W v)
    rw [← s.w176660, eval₂_sum] at this
    simpa only [eval₂_mul, eval₂_C, eval₂_X] using this
  obtain ⟨d, r, r1, r2⟩ := v233583 e (w833144 h) w381392 P P' n c (fun a => nz ((w684590 _).2 a)) hc ((w684590 _).1 q)
  obtain ⟨R, hR⟩ : ∃ R : V (Fin h) → ℂ, R = fun v => ex ((4 : ℕ) ^ 2 * (w040329 v.1 ⬝ᵥ w443008 W v)) * r (w443008 W v) := ⟨_, rfl⟩
  have w588463 : ∀ (t : ℂ) v, eval₂ e (t • v821038 4 W v) P = R v * (t * eval₂ e (t • v821038 4 W v) P') := fun t v => by
    rw [s.w176660, smul_smul, r2, hR]; ring
  have w007812 : Continuous R := w750543.v887515 (Ω := W) (k := 16) ⟨r, r1, fun v => by rw [hR]; beta_reduce; congr 3; norm_num⟩
  have w678882 : ∀ l v, R (v + w502884 l) = ex ((4 : ℕ) ^ 2 * sym v (w502884 l)) * R v := fun l => by
    have c1 : Continuous fun v : V (Fin h) => ex ((4 : ℕ) ^ 2 * sym v (w502884 l)) := by unfold ex sym dotProduct; fun_prop
    refine congrFun (Continuous.ext_on (d.preimage π.toHomeomorph.isOpenMap) (show Continuous fun v => R (v + w502884 l) by fun_prop) (c1.mul w007812) fun v m => ?_)
    obtain ⟨t, m⟩ := m
    have m : t * eval₂ e (t • w619250 4 W (w443008 W v)) P' ≠ 0 := by rw [← hπ]; exact m
    rw [(eq_inv_smul_iff₀ (w714227 _)).2 (s.w176660 4 v).symm, smul_smul] at m
    have w450000 := w714227 ((4 : ℕ) ^ 2 * sym v (w502884 l))
    have t0 := mul_ne_zero (left_ne_zero_of_mul m) (inv_ne_zero (w714227 ((4 : ℕ) ^ 2 * (w040329 v.1 ⬝ᵥ w443008 W v))))
    have m' := right_ne_zero_of_mul m
    generalize t * (ex ((4 : ℕ) ^ 2 * (w040329 v.1 ⬝ᵥ w443008 W v)))⁻¹ = u at t0 m'
    have a := w588463 (u * (ex ((4 : ℕ) ^ 2 * sym v (w502884 l)))⁻¹) (v + w502884 l)
    rw [s.w520184 (by decide), mul_smul, inv_smul_smul₀ w450000, w588463, ← mul_assoc, ← mul_assoc, mul_left_inj' m', mul_comm u, ← mul_assoc, mul_left_inj' t0] at a
    show R (v + w502884 l) = _ * R v
    rw [a, mul_comm, inv_mul_cancel_right₀ w450000]
  have w862949 : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.v814383 (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : w443008 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • w443008 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : w040329 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • w040329 a.1 := funext fun i => by simp [w040329]
      rw [hR]
      beta_reduce
      rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ w862949, w678882, ← mul_assoc, ← w958366, w370283, w370283, w129431 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, w287139, one_mul]) _ _ ?_
      push_cast
      ring
  have w355143 : ∀ v, R v = ∑ b, γ b * v821038 4 W v b := fun v => by
    have := congrFun hγ (((4 : ℕ) : ℝ) • v)
    rw [inv_smul_smul₀ w862949, Finset.sum_apply] at this
    exact this
  obtain ⟨p, hp⟩ := w237499 e
  refine ⟨∑ b, C (p (γ b)) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ _, fun a u => ?_⟩
  obtain ⟨t, v, k⟩ := up a u
  have g : e (eval (u • x a) P) = ∑ b, γ b * e ((u • x a) b * eval (u • x a) P') := by
    rw [ev, k, w588463, ← k, ← ev, w355143, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, show e ((u • x a) b) = t * v821038 4 W v b from congrFun k b]
    ring
  rw [map_sub, map_mul, map_sum, ← (hp (eval _ P)).1, g, map_sum, Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [(hp _).2, map_mul, eval_C, eval_X, mul_assoc]

end w249175.P
