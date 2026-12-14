import P.M73602
import P.M96908

namespace w239205.T.w650920

open Filter Topology Asymptotics Metric MvPolynomial w242173.K.w421579 w188292
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def w097175 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem w571072 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 → ℂ)
    (b c : ℂ) : w097175 d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * w097175 d β τ y 1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ => Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [w097175, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem w650507 {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem w495870 {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) : DifferentiableOn ℂ (fun z => w097175 d β (τ z) (y z) (b z)) V :=
  ((w650507 _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure w018474 (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  w955998 : IsOpen A
  w115587 : IsCompact D
  w292593 : DifferentiableOn ℂ τ A
  w738747 : Differentiable ℂ y
  w511153 : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  w443008 : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def H (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * w097175 d β (τ z) (y z) 1

theorem w018474.bound (h : w018474 A D Λ τ y) : ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K, ‖H τ y d c z‖ ≤ C ^ d * ‖H τ y d c w‖ := by
  choose V b p w844658 w486047 w747348 p1 w583709 w462446 using h.loc
  choose K N K1 w966260 K2 w513889 using fun x => w626286 (w844658 x) (w486047 x) (w747348 x) (w583709 x x (w486047 x))
  obtain ⟨T, -, hT⟩ := h.w115587.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (w966260 x)) ((w844658 x).mem_nhds (w486047 x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (w462446 x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, w079641⟩ := h.w511153 z
  obtain ⟨γ, w674276, w780643⟩ := h.w443008 l l1
  obtain ⟨x, x1, w838305⟩ := Set.mem_iUnion₂.1 (hT w079641)
  obtain ⟨K', N', w456038, n1, w475049, w303567⟩ := w626286 ((isOpen_interior.inter (w844658 x)).inter h.w955998)
    ⟨w838305, (w780643 _).1.1 (by simpa using hz)⟩ ((w747348 x).mono fun _ h => h.1.2) (w583709 x _ w838305.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((w747348 x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := w456038.exists_bound_of_continuousOn (((w747348 x).continuousOn.mono
    fun w hw => (w475049 w hw).1.1.2).inv₀ fun w hw => (w475049 w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (w674276.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have w292593 := h.w292593
  have dp := p1 x
  have w738747 := h.w738747
  have w271599 := w747348 x
  obtain ⟨w, w247127, w187560⟩ := w303567 (H τ y d c) (DifferentiableOn.mono (by
    unfold H
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', w850106, w392929⟩ := w513889 x (fun z => ∑ β, c β * w097175 d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (w475049 w w247127).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * w097175 d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * H τ y d c w := fun w a a' => by
    rw [(w462446 x w a a').2, H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := w571072 d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : H τ y d c z' = γ (z' - l) ^ d * H τ y d c (z' - l) := by
    rw [H, H, Finset.mul_sum, ← sub_add_cancel z' l, (w780643 _).2.1, (w780643 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := w571072 d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 w850106, ?_⟩
  rw [e w (w475049 w w247127).1.1.2 (w475049 w w247127).2, e w' (K2 x w' w850106).1 (K2 x w' w850106).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (w475049 w w247127).2) _), ← inv_pow,
    ← norm_inv] at w392929
  have a1 := hM w' w850106
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w w247127
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have w560602 := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (w187560.trans (w392929.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem w018474.w018069 (h : w018474 A D Λ τ y) : ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => H τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, H τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, w456038, w475049, w303567⟩ := h.bound
  obtain ⟨δ, δ0, hδ⟩ := w456038.exists_cthickening_subset_open h.w955998 w475049
  obtain ⟨S, a1, a2, a3⟩ := w456038.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖H τ y d c z‖ ≤ 2 ^ (L * d) * ‖H τ y d c w‖ := by
    choose! N w966260 C hC using w303567
    obtain ⟨T, t1, t2⟩ := (w456038.cthickening (r := δ)).elim_nhds_subcover N fun x hx => w966260 x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, w838305⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z w838305).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans w475049, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := w303567 u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have w309973 : DifferentiableOn ℂ (H τ y d c) A := by
    have w292593 := h.w292593
    have w738747 := h.w738747
    unfold H
    fun_prop
  replace hL := hL d c
  clear hC
  generalize H τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, w617143, w020316⟩ := w456038.exists_isMaxOn ⟨k, hk⟩ (w309973.continuousOn.mono w475049).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 w617143)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have w586492 : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (w309973.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [w586492, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (w020316 hk) (by positivity)))
    (by
      simp only [w586492, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [w586492, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := w020316 hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem w018474.v616128 (h : w018474 A D Λ τ y) (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.w018069
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => v393700 (fun β x => w097175 k β (τ x) (y x) 1) (a := a)
    (fun β => w513605 h.w955998 (by
      have w292593 := h.w292593
      have w738747 := h.w738747
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) → Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have w070244 : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu w253539 => ?_⟩
  · simpa [coeff_sum, coeff_monomial, w070244.eq_iff] using congrArg (fun q : MvPolynomial _ _ => q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k w253539) ?_
  rw [mul_zero, ← this, H, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, w097175, pow_zero, implies_true, Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ w253539 (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end w239205.T.w650920
