import P.M95512
import P.M27714
import P.M68198
import P.M17692

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix Complex w174642.B w581521.v568754 Filter Topology Metric
open w810138 (v460876 w300491 w613553 w529675 w467740 w238469 w499241 w040329 den w814753 w456816 w006465 w478944)
open w810138.w047994 (w293067 w343131 w628060 w842521)
variable {g : ℕ} {κ : Type}

theorem w382937 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem w022064 {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (w277002 : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 w277002 (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem v477196 {x y : κ → ℂ} {a a' : ℂ} (a0 : a ≠ 0) (a1 : a' ≠ 0) (h : ∀ i, y i * a' = x i * a) : w478944 x y :=
  ⟨a / a', div_ne_zero a0 a1, funext fun i => show y i = a / a' * x i by rw [div_mul_eq_mul_div, eq_div_iff a1, h, mul_comm]⟩
theorem w972899 {f : ℂ → κ → ℂ} (G : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ G 0)
    (w586492 : G 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * G t) 0 = s * (f 0 i * G 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv G 0 / G 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * G 0 + f 0 i * deriv G 0 = s * (f 0 i * G 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ w586492 ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv G 0) w586492
theorem w082320 {D : w063846} {y f} (a : D.w676963 y) (h : D.w750543 f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem w321856 {e : ℕ} (a : ℂ) (x : κ → ℂ) (i c : κ) :
    a * ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * (a * x c ^ e) := by
  simp [Fin.prod_univ_succ, mul_left_comm]

theorem v454453 (t0 : w810138.w988198) (u : ℕ → v460876 g ℤ) {M : ℕ} (hM : 0 < M) : ∃ (ρ : w529675 g M → w529675 g M) (ζ : w529675 g M → ℂ), ∀ σ x x',
    w810138.w202300 σ u (2 * M ^ 2) x x' → ∃ k : ℂ, k ≠ 0 ∧ ∀ c, σ (w814753 M x c) = k * (ζ c * w814753 M x' (ρ c)) := by
  have red : ∀ w : w613553 g → ℤ, ∃ (c : w529675 g M) (ζ : ℂ), ∀ τ : w300491 g, (w456816 τ fun i => (w i : ℚ) / M) = ζ * w814753 M τ c := by
    intro w
    have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
    have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
    refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
      Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
    congr 1; funext i
    have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
    rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  choose ρ ζ hρ using fun c : w529675 g M => red (u (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ))
  refine ⟨ρ, ζ, fun σ x x' ⟨v, mv, w321856⟩ => mv.val.imp fun k a => ⟨a.1, fun c => ?_⟩⟩
  have := a.2 M _ (by positivity) dvd_rfl fun i => ((c i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← hρ, ← w810138.w047994.w524863 t0 x' hM (w' := v (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
  · exact this
  · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (w321856 i j).mul_right _
theorem w738718 {M c 𝒯} (B : w810138.Base g M c 𝒯) {x : ℂ → Fin g → Fin g → ℂ} (d : DifferentiableAt ℂ x 0)
    (m : ∀ᶠ r in 𝓝 (0 : ℂ), of (x r) ∈ w499241 g) {s : ℂ}
    (h : ∀ i, deriv (fun r => w814753 M (of (x r)) i) 0 = s * w814753 M (of (x 0)) i) : HasDerivAt x 0 0 := by
  have d1 := d.hasDerivAt
  generalize deriv x 0 = Δ at d1
  have m0 := m.self_of_nhds
  have en := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j
  have w419095 : ∀ i j, Δ j i = Δ i j := fun i j =>
    ((en j i).congr_of_eventuallyEq (m.mono fun r u => u.1.apply j i)).unique (en i j)
  have l : HasDerivAt (fun r : ℂ => x 0 + r • Δ) Δ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (x 0)
  have w702372 : x 0 = x 0 + (0 : ℂ) • Δ := by rw [zero_smul, add_zero]
  have e : ∀ r : ℂ, v805736.w418758.w419095 (x 0 + r • Δ) = of (x 0 + r • Δ) := fun r => Matrix.ext fun i j => by
    have : x 0 j i = x 0 i j := m0.1.apply i j
    simp only [v805736.w418758.w419095, of_apply, Pi.add_apply, Pi.smul_apply, this, w419095 i j]
    ring
  have ev : ∀ᶠ r : ℂ in 𝓝 0, of (x 0 + r • Δ) ∈ w499241 g :=
    (l.continuousAt.eventually (v805736.w418758.w027683 (by rw [e, ← w702372]; exact m0))).mono fun r u => e r ▸ u
  obtain rfl : Δ = 0 := B.w729444 _ m0 (of Δ) s (Matrix.ext w419095) fun i =>
    have f := (B.w499379 i _ m0).hasFDerivWithinAt
    (f.comp_hasDerivAt_of_eq 0 l ev w702372).deriv.trans ((f.comp_hasDerivAt 0 d1 m).deriv.symm.trans (h i))
  exact d1

theorem w524142 (w441847 : w810138.w089537) (a2 : w810138.v011509) (st : w810138.w468293) (lc : w810138.w025473) (t0 : w810138.w988198) (c0 : w810138.v458626) (w120277 : w810138.w145811) (w367541 : w810138.w468798.w153466)
    (w871141 : w810138.w468798.w964836) (w357546 : w174642.w846000) (fr : w640954) (lv : F.w249175) : w681343 := fun g D _ π s T is M m0 w894543 => by
  classical
  obtain ⟨b, rfl, h⟩ := w326895 s
  have l1 := w810138.w550940
  have w079641 := w810138.w465531
  replace is := w776697.1 is
  obtain ⟨N, 𝒯, w098071, w900349⟩ : ∃ N 𝒯, M ∣ N ∧ w810138.w816164 g N 𝒯 :=
    let ⟨M₀, a, q⟩ := w441847 g; let ⟨𝒯, r⟩ := q (M₀ * M) (mul_pos a m0) (Dvd.intro _ rfl); ⟨_, 𝒯, Dvd.intro_left _ rfl, r⟩
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 w900349
  obtain ⟨e, e0, -, w624511⟩ := st g N 𝒯 w900349
  replace lc := lc g N 𝒯 w900349
  obtain ⟨w314287, -, _, c', _, -, -, -, -, -, B⟩ := w900349
  obtain ⟨t, ht⟩ : ∃ t : w295602 D.n ℝ → w300491 g, ∀ τ ∈ w499241 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : w295602 D.n ℝ → Prop}, (∀ τ ∈ w499241 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr w357546
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : w467740 g →* w473129 D.n, (∀ β, w323984 D.L D.y₀ (Φ β)) ∧ ∀ β, w534253 b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.w508400 w079641
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).v584265 h.inj (w842521 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (w006465 g N).map Φ ≤ D.w499190 M := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D M).1 _).2 ⟨f1 β, w138662.2 (((f2 β).v040221 M).v584265 (w' := w293067 M β⁻¹.1) (h.w271788 m0)
      (by rw [← map_mul, w842521, map_one]) fun x => ?_)⟩
    rcases B.w602365 β u with a | a <;> rw [w343131.1 (w628060 (w098071.mul_left 2) a)] <;> simp
  have nm : ∀ i, (fun y => w814753 N (t y) i) ∈ v568754.w457948 D := fun i => h.w457948 ht fr w357546 (f := fun τ => w814753 N τ i) (B.w499379 i)
    (v805736.w182246.w935430 w367541 w871141 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ w499241 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(w006465 g N).map Φ, p * e, Fin (r + 1) → w529675 g N, inferInstance, fun y I => H y ^ (p * e) * ∏ l, w814753 N (t y) (I l),
    ⟨⟨mul_pos p0 e0, m0, w894543, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (w755863 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩, fun σ y y' u mk => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (w006465 g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.w217802 w079641 l1 (v905798 lv u)
    exact ⟨β, Units.ext ((f2 β).v584265 h.inj (w842521 _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := w382937 (n0 τ m)
    have w := (w624511 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.v089970 w079641 (f2 β) m, ht τ m, ht _ (w810138.w047994.w893910 w079641 β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := w382937 (n0 τ m)
    have a' : ∀ i, w814753 N τ' i * (H (π τ') ^ (p * e) * w814753 N τ' c ^ r) = w814753 N τ i * (z * (H (π τ) ^ (p * e) * w814753 N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, w321856, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have w586492 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (v477196 w586492 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 w586492))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.v089970 w079641 (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := w382937 (n0 _ o.2)
    exact im y a (w738718 B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      w082320 a (h.w536605 ht fr w357546 i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (w972899 (f := fun r => w814753 N (t (y r))) (fun x => H (y x) ^ (p * e) * w814753 N (t (y x)) c ^ r) (fun i => w082320 a (nm i).1)
        (((w082320 a h1.1).pow _).mul ((w082320 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [w321856] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.w344779 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → w529675 g N => H y ^ (p * e) * ∏ l, w814753 N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * w810138.w344779 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, w810138.w344779]
    obtain ⟨l, hl⟩ := (v153280 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.w843041)
    have pc : ContinuousOn π (w499241 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (w040329 x)
        rw [h.w040329 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, w456038, w475049, w303567⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (w456038 v), w475049.image_of_continuousOn (pc.mono w456038), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := w303567 S u x v (w022064 r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := w382937 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → w529675 g N => H (π x) ^ (p * e) * ∏ l, w814753 N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (w814753 N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (w810138.w344779 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖w814753 N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.v089970 w079641 (f2 β) (w456038 v')⟩
  · obtain ⟨w915672, τ, _, w, ⟨τ₁, v, β, m, -, w784294⟩, -, -, a⟩ := (is σ y y' u).1 mk
    obtain ⟨ρ, ζ, a1⟩ := v454453 t0 v w314287
    obtain ⟨ρ', ζ', -, -, a2⟩ := B.mono β⁻¹
    obtain ⟨v', m', w136914⟩ := (c0 g _ _ _ _ m).1
    have o : 0 < 2 * N ^ 2 := by positivity
    refine ⟨of fun I I' => if (fun l => ρ'.symm (ρ (I l))) = I' then ∏ l, ζ (I l) * ζ' (ρ'.symm (ρ (I l))) else 0, ind fun x' z' => ?_⟩
    obtain ⟨x, w093127⟩ := w120277 g _ _ _ _ m' _ o _ (w810138.w047994.w893910 w079641 β⁻¹ z')
    replace w093127 := ((w136914 _ o).2.2 _ _).2 w093127
    obtain ⟨k, w450000, a1⟩ := a1 σ _ _ w093127
    obtain ⟨z, z0, a2⟩ := a2 x' z'
    replace z0 : z ≠ 0 := fun y => pow_ne_zero _ (((w079641 g).2.1 β⁻¹).2 x' z').1 (by rw [← z0, y, zero_pow (by positivity)])
    obtain ⟨v₁, m₁, c₁⟩ := w093127
    have e₁ : w842049 σ x x' fun K => β.1 * v₁ K := ⟨_, v₁, β, m₁, (w810138.w047994.w303234 w079641 β z').symm, fun _ _ => rfl⟩
    obtain ⟨u₁, a₁⟩ := e₁.w564908 w079641 c0 w120277 h.tov574918
    have w456038 : ∀ K, K ∣ M → w283547 K (u₁ K) = w283547 K (u K) := fun K d => by
      have K0 := Nat.pos_of_dvd_of_pos d m0
      have d' : K ∣ 2 * N ^ 2 := (((d.trans w098071).trans (dvd_pow_self N two_ne_zero))).mul_left 2
      obtain ⟨_, i⟩ := e₁.v791575 w079641 c0 w120277 K0
      refine (a₁ K K0).v584265 (h.w271788 K0) i ?_
      rw [map_mul, w343131.1 (m₁.w555095 K _ o d'), w343131.1 (w628060 d' c₁), ← w343131.1 (m.w555095 K _ o d'), ← map_mul, ← w784294 K K0]
      exact a K K0
    refine ⟨π x, ⟨u₁, (is _ _ _ _).2 ⟨w138662.2 ((w456038 3 w894543).trans (w138662.1 w915672)), _, _, _, e₁, rfl, rfl, a₁⟩, w138662.2 (w456038 M dvd_rfl)⟩,
      v477196 (pow_ne_zero (p * e) (h2 x' z').1) (mul_ne_zero ((map_ne_zero σ).2 (pow_ne_zero (p * e) (h2 x m₁.src).1))
        (pow_ne_zero (r + 1) (mul_ne_zero w450000 z0))) fun I => ?_⟩
    have a3 : ∀ c, σ (w814753 N x c) = k * z * (ζ c * ζ' (ρ'.symm (ρ c)) * w814753 N x' (ρ'.symm (ρ c))) := fun c => by
      rw [a1, ← ρ'.apply_symm_apply (ρ c), a2, ρ'.apply_symm_apply]
      ring
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, map_prod,
      ht x' z', ht x m₁.src, a3]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]
    ring

end w581521.w234091.w236753
