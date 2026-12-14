import P.M23767
import P.M33077
import P.M77131
import P.M33808
import P.M27385

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix Filter Topology W.w438850 w632733.A
open MvPolynomial (eval X aeval)
open w810138 (w300491 v460876 w499241 w073643 w199037 w465531 w814753 w478944 w529675)
open W (w093127 w409063 v699051 Int v426578 w748115)
open w964983 (v376252 v930430)
open w632733 (v749107 w131897)
open w632733.K (w688233)
open H (w820551)
open w569026.w725121 (w484330 v905798)
variable {D : w063846} {g B M N p b k Y d : ℕ} {q : ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {𝒥 f : w295602 D.n ℝ → ℂ}
  {Γ : Subgroup (w473129 D.n)} {γ : w473129 D.n} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ}

def up (n : 0 < N) (c : w529675 g M) : w529675 g (M * N) := fun i => ⟨c i * N, Nat.mul_lt_mul_of_pos_right (c i).2 n⟩
theorem w931321 (n : 0 < N) (σ : w300491 g) (c : w529675 g M) : w814753 (M * N) σ (up n c) = w814753 M σ c := congrArg (w810138.w456816 σ) (funext fun i => by
  simp only [up, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n.ne'))
theorem w034678 {A κ κ' : Type} {S : Set A} {z : A → κ → ℂ} {j f : A → ℂ} (ε : κ' → κ) (n : ∀ y ∈ S, j y ≠ 0)
    (h : Int S Set.univ k f fun y i => j y * z y (ε i) ^ b) : Int S Set.univ (b * k) (fun y => f y / j y ^ k) z := by
  obtain ⟨P, p1, p2, w042049⟩ := h
  refine ⟨P.map (aeval fun i => X (ε i) ^ b : _ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map, mul_left_comm]
    exact (p2 m).1.aeval _ fun i => MvPolynomial.isHomogeneous_X_pow _ _
  refine mul_left_cancel₀ (pow_ne_zero (P.natDegree * k) (n y a)) (.trans ?_ ((w042049 y a).trans (mul_zero _).symm))
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m l => ?_
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))
  have := n y a
  rw [show eval (fun i => j y * z y (ε i) ^ b) _ = _ * eval _ _ from W.w941637.w915046 (RingHom.id ℂ) (p2 m).1 _ _, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w750584, e, Nat.add_sub_cancel, div_pow, mul_div_assoc', mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ this))]
  simp only [map_pow, MvPolynomial.eval_X]
  ring
theorem w230358 (w456816 : w385834 D 1 τ p b 𝒥) (j : ℕ) : w385834 D 1 τ (p * j) (b * j) (𝒥 ^ j) :=
  ⟨⟨(w632733.K.v549765 D).pow_mem w456816.w499379.1 j, w456816.w499379.2⟩, w456816.w225675.elim fun C a => ⟨C ^ j, pow_pos a.1 j, fun y m => by
    rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul, pow_mul, ← mul_pow, ← mul_pow, a.2 y m]⟩, fun γ a δ c e h y m => by
    rw [Pi.pow_apply, Pi.pow_apply, pow_mul, pow_mul, ← mul_pow, ← mul_pow, w456816.eqv γ a δ c e h y m]⟩
variable (D τ p b 𝒥) in
def w737117 (M : ℕ) (γ : w473129 D.n) : Prop := ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ w814753 M (τ (v089970 γ y)) = s • w814753 M (τ y) ∧
  𝒥 (v089970 γ y) * s ^ (2 * b) = D.w825404 (v930430 D γ) y ^ p * 𝒥 y

variable (h : w775528 D 1 r τ B q)
include h
theorem w205784 (c : w688233 D β cd) (ho : ∀ i j, D.w750543 (τ · i j)) (m : y ∈ D.X) : w810138.w289150 ((fun v => τ (v749107 D β (cd y + v))) ''
    ((cd y + ·) ⁻¹' w131897 D β)) (τ y) (v426578 D) ((cd y + ·) ⁻¹' w131897 D β) fun v => τ (v749107 D β (cd y + v)) := by
  have m0 := w035235 (w964983.P.w350410 (D := D))
  obtain ⟨L, hL⟩ : ∃ L : (Fin (v426578 D) → ℂ) →ₗ[ℂ] w300491 g, ∀ x ∈ D.X, (τ x - w199037 (τ D.y₀)) * (1 + L (cd x)) = τ D.y₀ - w199037 (τ D.y₀) :=
    ⟨Fintype.linearCombination ℂ fun i => (R.w830936 r (β i) * w073643 (τ D.y₀)).toRows₂, fun x a => by
      obtain ⟨V, v1, v2⟩ := R.w754151 h (w035235 a) m0
      replace v1 := congrArg toRows₂ v1
      rw [show (w073643 (τ x) * V).toRows₂ = V by rw [w073643, fromRows_mul, toRows₂_fromRows, Matrix.one_mul], ← c.co x a] at v1
      rw [← v2, ← v1]
      congr 1
      ext i j
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
        toRows₂_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl⟩
  have op := c.op.preimage (continuous_const_add (cd y))
  have z0 : 0 ∈ (cd y + ·) ⁻¹' w131897 D β := by simpa using (c.inv y m).1
  have e0 : v749107 D β (cd y + 0) = y := by rw [add_zero, (c.inv y m).2]
  have ln : ∀ v, ∀ᶠ t : ℂ in 𝓝 0, cd y + t • v ∈ w131897 D β := fun v =>
    (show Continuous fun t : ℂ => cd y + t • v by fun_prop).continuousAt.eventually_mem (c.op.mem_nhds (by simpa using (c.inv y m).1))
  have u := fun x a => (R.w688940 h (w035235 (y := x) a) m0).isUnit
  obtain ⟨L', l1⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => by
    obtain ⟨t, a, t0⟩ := (((ln v).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have k := hL _ (c.mem _ a).1
    rw [(c.mem _ a).2, map_add, map_smul, e, smul_zero, add_zero, ← hL y m] at k
    have := congrArg cd (R.inj h (w035235 (c.mem _ a).1) (w035235 m) (sub_left_injective (((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul
      (by rw [← det_mul, hL y m]; exact (u _ m0.1).ne_zero)).isUnit).mul_right_cancel k)))
    rw [(c.mem _ a).2, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left t0)
  have hd : DifferentiableOn ℂ (fun v i j => τ (v749107 D β (cd y + v)) i j) ((cd y + ·) ⁻¹' w131897 D β) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.2 fun j => (c.w499379.1 (ho i j)).comp (differentiableOn_id.const_add _) fun _ a => a
  refine ⟨op, c.w321856.translate_preimage_right _, z0, congrArg τ e0, hd, rfl, ⟨fun σ => L' (w810138.co (τ D.y₀) σ * (τ D.y₀ - w199037 (τ D.y₀))) - cd y,
    ((L'.continuous_of_finiteDimensional.comp (continuous_id.matrix_mul continuous_const)).comp_continuousOn
      (w810138.w083142 g _ (w114934 h m0.1)).2.2.2.2.2.1).sub continuousOn_const, fun v a => ?_⟩, (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · have k := hL _ (c.mem _ a).1
    beta_reduce
    rw [w810138.co, sub_mul, nonsing_inv_mul _ (u _ m0.1), ← k, nonsing_inv_mul_cancel_left _ _ (u _ (c.mem _ a).1), add_sub_cancel_left,
      (c.mem _ a).2, show L' (L _) = _ from LinearMap.congr_fun l1 _, LinearMap.id_apply, add_sub_cancel_left]
  have d1 := (hd.differentiableAt (op.mem_nhds z0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const v) (by simp)
  rw [one_smul, e] at d1
  have : (τ y - w199037 (τ D.y₀)) * L v = 0 := Matrix.ext fun i j => by
    have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) l).sub_const
      (w199037 (τ D.y₀) i l)).fun_mul (((hasDerivAt_id (0 : ℂ)).mul_const (L v l j)).const_add ((1 + L (cd y)) l j))
    have := d2.unique ((hasDerivAt_const (0 : ℂ) ((τ D.y₀ - w199037 (τ D.y₀)) i j)).congr_of_eventuallyEq ((ln v).mono fun t a => by
      rw [← hL _ (c.mem _ a).1, (c.mem _ a).2, map_add, map_smul, ← add_assoc]
      rfl))
    simpa [mul_apply, (c.inv y m).2] using this
  exact (LinearMap.congr_fun l1 v).symm.trans ((congrArg L' (((isUnit_iff_isUnit_det _).2 (u y m)).mul_right_eq_zero.1 this)).trans
    (map_zero _))

variable (w456816 : w385834 D 1 τ p b 𝒥)
include w456816
theorem w426023 (m : y ∈ D.X) : 𝒥 y ≠ 0 := w456816.w225675.elim fun _ a => R.w833129 h a.1 a.2 (w035235 m)
theorem w737117.v688623 (v : w737117 D p b τ 𝒥 M γ) (L : Γ ≤ D.w499190 3) (a : γ ∈ Γ) (hf : w380327 D Γ 1 (p * k) f) (m : y ∈ D.X) : ∃ s : ℂ, s ≠ 0 ∧
    w814753 M (τ (v089970 γ y)) = s • w814753 M (τ y) ∧ f (v089970 γ y) / 𝒥 (v089970 γ y) ^ k = s ^ (2 * b * k) * (f y / 𝒥 y ^ k) :=
  (v y m).imp fun s c => ⟨c.1, c.2.1, by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (w426023 h w456816 (w964983.P.w893910 (v905798 (L a)) m))) (pow_ne_zero _ (w426023 h w456816 m)),
      (w484330.1 hf).2 γ a y m, mul_right_comm, pow_mul, ← mul_pow, ← c.2.2]
    ring⟩

theorem w056660 (bp : w412839) (pr : w487890) (s : v699051 D) (c : w688233 D β cd) (p0 : 0 < p) (L : w816164 D Γ Y)
    (w791763 : ∀ k f, D.w387038 3 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖w514042 D τ M b 𝒥 y‖ ^ k) (ρ : ℝ) :
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, v885041 M (τ y) ≤ ρ → ∃ y' ∈ K, ∃ γ ∈ Γ, y = v089970 γ y' := by
  obtain ⟨_, bp⟩ := bp D.n
  obtain ⟨w, n, w579066, -, ζ, w747348, w583709⟩ := bp D _ le_rfl s (Int.natCast_natAbs _).ge 3 three_pos dvd_rfl
  obtain ⟨ξ, w462446, w810668⟩ : ∃ ξ : w295602 D.n ℝ → Fin (n + 1) → ℂ, (∀ i, D.w387038 3 w (ξ · i)) ∧ ∀ y, ‖ζ y‖ ≤ ‖ξ y‖ := ⟨fun y => Fin.cons 0 (ζ y),
    Fin.forall_fin_succ.2 ⟨w632733.K.w249380 (ι := Unit) (F := 0) ∅ (by simp), w747348⟩, fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => norm_le_pi_norm (Fin.cons 0 (ζ y) : Fin (n + 1) → ℂ) i.succ⟩
  choose C hC using fun i => w791763 w _ (w632733.K.w638585 (w462446 i) p)
  obtain ⟨C₀, c0, e⟩ := w456816.w225675
  obtain ⟨K, w456038, w475049, w303567⟩ := (pr D 3 w _ ξ β 0 three_pos dvd_rfl w462446 c.bs).2.2 (‖C‖ ^ 2 * (C₀ * |ρ| ^ b) ^ w + 1) w579066 fun k f a =>
    (w583709 k f a).elim fun A hA => ⟨|A|, fun y m => (hA y m).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (norm_nonneg _) (w810668 y) k)
      (by positivity) (abs_nonneg A))⟩
  obtain ⟨S, -, hS⟩ := v282031 L
  refine ⟨⋃ δ ∈ (S : Set (w473129 D.n)) ∩ (D.w499190 3 : Set (w473129 D.n)), v089970 δ '' K, Set.iUnion₂_subset fun δ a => Set.image_subset_iff.2 fun x m =>
    w964983.P.w893910 (v905798 a.2) (w456038 m), (S.finite_toSet.inter_of_left _).isCompact_biUnion fun δ _ =>
      w475049.image (continuous_const.matrix_mulVec continuous_id), fun y m l => ?_⟩
  obtain ⟨γ, g1, x, g2, rfl⟩ : y ∈ w059429 (D.w499190 3) K := by_contra fun o => by
    have w824431 := w303567 y ⟨m, o⟩
    have w573381 := fun i => hC i y m
    generalize ξ y = v at w824431 w573381
    have w629055 := v994885 v 1 p
    simp only [norm_one, one_mul] at w629055
    have w586492 := w820551 m
    have n0 := (w114934 h m).2.det_pos
    have w353047 : ‖v‖ ^ p ≤ ‖C‖ * (‖𝒥 y‖ * ‖w814753 M (τ y)‖ ^ (2 * b)) ^ w := (w629055.trans
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((w573381 i).trans (mul_le_mul
        ((le_abs_self _).trans (norm_le_pi_norm C i)) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2
          fun j => by rw [w514042, norm_mul, norm_pow]; gcongr; exact norm_le_pi_norm _ j) w) (by positivity) (norm_nonneg _)))))
    refine (lt_add_one _).not_ge (w824431.trans ((le_self_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) w824431)
      (mul_pos two_pos p0).ne').trans ?_))
    calc _ = (‖v‖ ^ p) ^ 2 * (v376252 D y ^ p) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (‖C‖ * (‖𝒥 y‖ * ‖w814753 M (τ y)‖ ^ (2 * b)) ^ w) ^ 2 * (v376252 D y ^ p) ^ w := by gcongr
      _ = ‖C‖ ^ 2 * (‖𝒥 y‖ ^ 2 * v376252 D y ^ p * ‖w814753 M (τ y)‖ ^ (4 * b)) ^ w := by ring
      _ = ‖C‖ ^ 2 * (C₀ * v885041 M (τ y) ^ b) ^ w := by rw [e y (w035235 m), v885041]; ring
      _ ≤ _ := by
        have : 0 ≤ v885041 M (τ y) := by rw [v885041]; positivity
        have := l.trans (le_abs_self ρ)
        gcongr
  obtain ⟨δ, d1, d2, d3⟩ := hS _ (inv_mem g1)
  exact ⟨_, Set.mem_biUnion ⟨d1, d2⟩ ⟨x, g2, rfl⟩, _, inv_mem d3, by rw [← w964983.P.w963817, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable {𝒯 : _} (L' : w810138.w816164 g (M * N) 𝒯) (n0 : 0 < N) (w841755 : w801339 g M b)
include L' n0 w841755
theorem w838996 (a : γ ∈ D.w499190 3) {δ : w810138.w467740 g} (s : ∀ σ ∈ w499241 g, w478944 (w814753 (M * N) σ) (w814753 (M * N) (w810138.v089970 δ.1 σ))) (c : w810138.w217070 3 δ.1 1)
    (e : ∀ y ∈ w409063 D (w093127 1), τ (v089970 γ y) = w810138.v089970 δ.1 (τ y)) : w737117 D p b τ 𝒥 (M * N) γ := fun y m => by
  have w807418 : ∀ σ (t : ℂ), w814753 (M * N) (w810138.v089970 δ.1 σ) = t • w814753 (M * N) σ → w814753 M (w810138.v089970 δ.1 σ) = (t : ℂ) • w814753 M σ := fun σ t e =>
    funext fun i => by simpa only [Pi.smul_apply, w931321] using congrFun e (up n0 i)
  refine (s _ (w114934 h m)).imp fun t v => ⟨v.1, e y (w035235 m) ▸ v.2, ?_⟩
  rw [w841755 δ t _ (w114934 h m) (Subgroup.subset_closure fun σ o => (s σ o).imp fun t => And.imp_right (w807418 σ t)) (w807418 _ t v.2)]
  exact w456816.eqv γ a δ c (by simp) e y (w035235 m)

theorem w687922 (L : Γ ≤ D.w499190 3) (w807418 : d * 3 ∣ N) (sp : v405171 D 1 τ (fun _ => Γ) D.X d) (m : x ∈ D.X) (m' : y ∈ D.X)
    (e : w478944 (w814753 (M * N) (τ x)) (w814753 (M * N) (τ y))) : ∃ γ ∈ Γ, v089970 γ x = y ∧ w737117 D p b τ 𝒥 (M * N) γ := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, w925231⟩ := id L'
  obtain ⟨δ, d1, d2⟩ := w925231.sep _ (w114934 h m) _ (w114934 h m') e
  obtain ⟨δ', c, a⟩ : ∃ δ' : w810138.w467740 g, w810138.w217070 (2 * (M * N)) δ'.1 1 ∧ ∀ σ ∈ w499241 g, w810138.v089970 δ'.1 σ = w810138.v089970 δ.1 σ := by
    refine (w925231.w602365 δ d1).elim (fun c => ⟨δ, c, fun _ _ => rfl⟩) fun c => ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun i j => ?_, fun σ o => ?_⟩
    · rw [← dvd_neg]
      convert c i j using 1
      simp [add_comm]
    obtain ⟨l1, w079641, w166225, w285968⟩ := w465531 g
    rw [l1, l1, ← (w166225 (w810138.w913766 (w810138.v886128 δ.1) σ)).2, ← ((w285968 _ (w079641 δ).1).2 σ o).2.2 _ (SymplecticGroup.neg_mem (one_mem _)), neg_one_mul]
    exact congrArg (w810138.w913766 · σ) (Matrix.ext fun _ _ => Int.cast_neg _)
  have c' : w810138.w217070 (d * 3) δ'.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((w807418.mul_left M).mul_left 2)).trans (c i j)
  obtain ⟨γ, g1, -, -, g2, w731638⟩ := sp.2 3 three_pos dvd_rfl x m y m' δ' c' (d2.trans (a _ (w114934 h m)).symm)
  exact ⟨γ, g1, g2, w838996 h w456816 L' n0 w841755 (L g1) (fun σ o => a σ o ▸ ((w810138.w146316 g _ 𝒯 L').1 δ).1 d1 σ o)
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c' i j)) w731638⟩

omit h w456816 L' n0 w841755
theorem w490832 {κ : Type} {z : w295602 D.n ℝ → κ → ℂ} (w845117 : w711017) (s : v699051 D) (ir : D.w346320 D.X) (L : w816164 D Γ Y) (w277002 : 0 < b) (p0 : 0 < p)
    (hz : ∀ i, D.w750543 (z · i)) (nz : z D.y₀ ≠ 0) (w426023 : ∀ y ∈ D.X, 𝒥 y ≠ 0) (w302158 : ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous (b * j) →
      w380327 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P) : ∃ Δ, w943908 D.X 1 z (v426578 D) Δ := by
  obtain ⟨c, w845117⟩ := w845117 D s D.n
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w277002.ne'
  refine ⟨((w825663 D.L ℤ).det.natAbs + 2) ^ c * Y * p ^ v426578 D, fun j n P u li => (w845117 D 1 ((w825663 D.L ℤ).det.natAbs) Γ Y _ n _ s le_rfl
    ⟨⟨1, one_pos, Int.natAbs_pos.2 ((Int.cast_ne_zero (α := ℝ)).1 (w751175 (D := D))), fun i j => by rw [one_apply]; split_ifs <;> simp⟩, by simp, by simp,
      fun y m => (w481604 y).symm ▸ m, (Int.natCast_natAbs _).ge, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ L
    (fun a => w302158 j (X i ^ (b * j) * P a) (add_one_mul b j ▸ (MvPolynomial.isHomogeneous_X_pow i _).mul (u a)))
    (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun y => ?_))).trans ?_⟩
  · have := (ir _ _ ((w632733.K.v549765 D).pow_mem (hz i) (b * j)) (w632733.K.w690205 (RingHom.id ℂ) hz (∑ a, t a • P a)) fun y m =>
      mul_left_cancel₀ (pow_ne_zero j (w426023 y m)) (by
        simpa [Finset.mul_sum, mul_left_comm] using congrFun e ⟨y, m⟩)).resolve_left (fun o => pow_ne_zero _ hi (o _ w964983.P.w350410)) y y.2
    simpa using this
  · rw [mul_assoc _ (p ^ _), ← mul_pow]
    gcongr
    rw [mul_add]
    omega

end w581521.w926680.U
