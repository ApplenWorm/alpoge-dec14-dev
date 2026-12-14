import P.M26766
import P.M20645
import P.M84228
import P.M94179
import P.M98138

section

open w403962.v310521 w403962.w730371
namespace w403962.w393261

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def w325580 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem w119795 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : w325580 d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * w325580 d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [w325580, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem w500317 {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem w749877 {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => w325580 d β (τ z) (y z) (b z)) V :=
  ((w500317 _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure w300227 (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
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

noncomputable def w270853 (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * w325580 d β (τ z) (y z) 1

theorem w300227.w704597 (h : w300227 A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖w270853 τ y d c z‖ ≤ C ^ d * ‖w270853 τ y d c w‖ := by
  choose V b p w844658 w486047 w747348 p1 w583709 w462446 using h.loc
  choose K N K1 w966260 K2 w513889 using fun x => w248991 (w844658 x) (w486047 x) (w747348 x)
    (w583709 x x (w486047 x))
  obtain ⟨T, -, hT⟩ := h.w115587.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (w966260 x)) ((w844658 x).mem_nhds (w486047 x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (w462446 x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, w079641⟩ := h.w511153 z
  obtain ⟨γ, w674276, w780643⟩ := h.w443008 l l1
  obtain ⟨x, x1, w838305⟩ := Set.mem_iUnion₂.1 (hT w079641)
  obtain ⟨K', N', w456038, n1, w475049, w303567⟩ :=
    w248991 ((isOpen_interior.inter (w844658 x)).inter h.w955998)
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
  obtain ⟨w, w247127, w187560⟩ := w303567 (w270853 τ y d c) (DifferentiableOn.mono (by
    unfold w270853
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', w850106, w392929⟩ := w513889 x (fun z => ∑ β, c β * w325580 d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (w475049 w w247127).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * w325580 d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * w270853 τ y d c w := fun w a a' => by
    rw [(w462446 x w a a').2, w270853, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := w119795 d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : w270853 τ y d c z' = γ (z' - l) ^ d * w270853 τ y d c (z' - l) := by
    rw [w270853, w270853, Finset.mul_sum, ← sub_add_cancel z' l, (w780643 _).2.1,
      (w780643 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := w119795 d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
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

theorem w300227.w698780 (h : w300227 A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => w270853 τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, w270853 τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, w456038, w475049, w303567⟩ := h.w704597
  obtain ⟨δ, δ0, hδ⟩ := w456038.exists_cthickening_subset_open h.w955998 w475049
  obtain ⟨S, a1, a2, a3⟩ := w456038.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖w270853 τ y d c z‖ ≤ 2 ^ (L * d) * ‖w270853 τ y d c w‖ := by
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
  have w309973 : DifferentiableOn ℂ (w270853 τ y d c) A := by
    have w292593 := h.w292593
    have w738747 := h.w738747
    unfold w270853
    fun_prop
  replace hL := hL d c
  clear hC
  generalize w270853 τ y d c = g at *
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

theorem w300227.w342340 (h : w300227 A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.w698780
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => w032085 (fun β x =>
    w325580 k β (τ x) (y x) 1) (a := a)
    (fun β => w812239 h.w955998 (by
      have w292593 := h.w292593
      have w738747 := h.w738747
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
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
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have w070244 : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu w253539 => ?_⟩
  · simpa [coeff_sum, coeff_monomial, w070244.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k w253539) ?_
  rw [mul_zero, ← this, w270853, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, w325580, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ w253539 (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end w403962.w393261

end

section

open w403962.w864268 w403962.v227629 w403962.w732699
namespace w403962.w393261

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}

theorem w467943 {x : w340506 (Fin g)} :
    x ∈ w872015 g ↔ ∃ l, x = w099752 l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [w099752]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [w099752]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [w099752]⟩

def v387152 (g : ℕ) : w882018 (Fin g) →+ w340506 (Fin g) :=
  AddMonoidHom.mk' w940000 fun a b => by ext <;> simp [w940000]

theorem w273587 {n : ℕ} {a : w882018 (Fin g)} :
    n • w940000 a ∈ w872015 g ↔ n • a ∈ w429632 _ := by
  rw [w145018, ← w467943]
  exact iff_of_eq (congrArg _ (map_nsmul (v387152 g) n a).symm)

theorem w377045 {a : w882018 (Fin g)} :
    w940000 a ∈ w872015 g ↔ a ∈ w429632 _ := by
      simpa using w273587 (n := 1)

theorem w270022 {n : ℕ} (hn : n ≠ 0) {x : w340506 (Fin g)}
    (h : n • x ∈ w872015 g) : ∃ a, w940000 a = x := by
  obtain ⟨l, hl⟩ := w467943.1 h
  exact w877994 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem w252033 {U : w340506 (Fin g) →ₗ[ℝ] w340506
    (Fin g)} (h : ∀ l ∈ w872015 g, U l ∈ w872015 g) :
    ∃ U' : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g),
      (∀ a, w940000 (U' a) = U (w940000 a)) ∧ ∀ l ∈ w429632 _,
      U' l ∈ w429632 _ := by
  choose f hf using fun a : w882018 (Fin g) => show ∃ b, v387152 g b = U (v387152 g a) by
    obtain ⟨m, m0, hm⟩ := w123647 a
    exact w270022 m0 (map_nsmul U m _ ▸ h _
      (w273587.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => w034020 (show v387152 g _ = v387152 g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => w377045.1 ?_⟩
  exact (congrArg (· ∈ w872015 g) (hf l)).mpr (h _ (w377045.2 hl))

theorem w640583 (h : w021954 Ω) {n : ℕ} (hn : n ≠ 0)
    {U : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ w429632 _ → U a - a ∈ w429632 _)
      {a : w882018 (Fin g)} (ha : n • a ∈ w429632 _) :
    w498431 Ω (w940000 (U a)) = w498431 Ω (w940000 a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := w342871 ha hμ
  have := (w280147 h one_ne_zero).w443008 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + w126535 a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [w126535, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, w205253 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), w922061, one_mul]

end w403962.w393261

end

section

section
open w403962.w864268 w403962.v227629 w403962.w732699
namespace w403962.w393261

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : w340506 (Fin g)} {n : ℕ}

theorem w923938 : a ∈ w872015 g ↔ ∃ l, w099752 l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' w099752 fun _ _ =>
    w340534 _ _).range.closure_eq a :)

noncomputable def w070192 (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem w315317 (i) : w070192 g i ∈ w872015 g := by
  rcases i with i | i
  · exact w923938.2 ⟨(Pi.single i 1, 0), by
      rw [w180692]; ext j <;> simp [w070192]⟩
  · exact w923938.2 ⟨(0, Pi.single i 1), by
      rw [w544532]; ext j <;> simp [w070192]⟩

theorem w381805 {G : AddSubgroup (w340506 (Fin g))} (h : ∀ i,
    w070192 g i ∈ G) : w872015 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := w923938.1 ha
  rw [← (w070192 g).sum_repr (w099752 l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [w070192, w099752, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [w070192, w099752, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem w883507 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    w907663 j σ a a' ↔ w765524.w560990 B _ (w851199 hσ) (j a) = j a' :=
  ⟨fun k => w765524.ext k, fun k => congrArg w765524.v036027 k⟩

noncomputable def w932293 (g : ℕ) : LinearMap.BilinForm ℝ (w340506 (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * w040172 a b) (fun _ _ _ => by
    rw [w626434, mul_add])
    (fun _ _ _ => by rw [w478646, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [w685715, mul_add])
    fun _ _ _ => by rw [w844390, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (w340506 (Fin g))}

theorem w367983 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • w070192 g i) (m • w070192 g i') = A' (m • w070192 g i)
      (m • w070192 g i')) : A = A' :=
  LinearMap.ext_basis (w070192 g) (w070192 g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end w403962.w393261

end

section
open w403962.w864268 w403962.v227629 w403962.w732699
namespace w403962.w393261

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}

theorem w732997 {a : w340506 (Fin g)} (h : a ∈ w872015 g) :
    ∃ l, w099752 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, w677266⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, w340534 l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [w099752]⟩

theorem w371064 (A : w340506 (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    w513566 ((w872015 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := w732997 ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (w099752 l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (w099752 l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := w307750 (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact w085608 (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem w416025 (h : w021954 Ω) {l : w340506 (Fin g)}
    (hl : l ∈ w872015 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, w638621 4 Ω (z + w635763 Ω l) = c z • w638621 4 Ω z := by
  obtain ⟨l, rfl⟩ := w732997 hl
  obtain ⟨P, hP⟩ := h.w643088
  refine ⟨fun z =>
    (w244397 (((4 : ℕ) : ℂ) ^ 2 * (w903786 (P.symm z + w099752 l).1 ⬝ᵥ P
      (P.symm z + w099752 l))))⁻¹ *
    (w244397 (((4 : ℕ) : ℂ) ^ 2 * w040172 (P.symm z) (w099752 l)) *
      w244397 (((4 : ℕ) : ℂ) ^ 2 * (w903786 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := w230902.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => w232323 _) ?_ <;>
      simp only [w040172, w903786, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.w864661 (m := 4) (by decide) a l
    rw [h.w332979,
      h.w332979, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (w232323 _)]

theorem w615034 {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : w227298 2 x) (σ : RingAut ℂ) :
    w227298 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end w403962.w393261

end

end
