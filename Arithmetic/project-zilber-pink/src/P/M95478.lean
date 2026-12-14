import P.M35156
import P.M45567
import P.M93760

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix Complex w174642.B w581521.v568754 Filter Topology Metric
open w810138 (v460876 w300491 w613553 w529675 w467740 w238469 w499241 w040329 den w814753 w456816 w006465 w478944)
open w810138.w047994 (w293067 w343131 w628060 w842521)
theorem w627614 (a2 : w810138.v011509) (st : w810138.w468293) (lc : w810138.w025473) (w367541 : w810138.w468798.w153466) (w871141 : w810138.w468798.w964836) (w357546 : w174642.w846000) (fr : w640954) (lv : F.w249175) {g N D ρ π 𝒯}
    (s : w568521 D ρ π) (w894543 : 3 ∣ N) (w900349 : w810138.w816164 g N 𝒯) : ∃ (Λ : _) (k r : ℕ) (H : _ → ℂ) (t : _ → w300491 g), (∀ τ ∈ w499241 g, t (π τ) = τ) ∧
      (∀ y ∈ D.X, H y ≠ 0) ∧ w776886 D N Λ k fun y (I : Fin r → w529675 g N) => H y * ∏ l, w814753 N (t y) (I l) := by
  classical
  obtain ⟨b, rfl, h⟩ := w326895 s
  have l1 := w810138.w550940
  have w079641 := w810138.w465531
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
  have le : (w006465 g N).map Φ ≤ D.w499190 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, w138662.2 (((f2 β).v040221 N).v584265 (w' := w293067 N β⁻¹.1) (h.w271788 w314287)
      (by rw [← map_mul, w842521, map_one]) fun x => ?_)⟩
    rcases B.w602365 β u with a | a <;> rw [w343131.1 (w628060 (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => w814753 N (t y) i) ∈ v568754.w457948 D := fun i => h.w457948 ht fr w357546 (f := fun τ => w814753 N τ i) (B.w499379 i)
    (v805736.w182246.w935430 w367541 w871141 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ w499241 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(w006465 g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, w314287, w894543, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (w755863 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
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
end w581521.w234091.w236753
namespace w175273.w030224
open w581521 MvPolynomial Finset
theorem w387345 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  exact sum_congr rfl fun m u => by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h (mem_support_iff.1 u), mul_left_comm, Finsupp.weight_apply]; simp [Finsupp.sum]
theorem v005014 {κ : Type} {n d : ℕ} {f : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (f i).IsHomogeneous d) : (∏ i, f i).IsHomogeneous (n * d) := by
  simpa using IsHomogeneous.prod univ f (fun _ => d) fun i _ => h i
theorem w722492 (a : w481439) (x : w037870) (wp : w234091.w446559) (wz : w234091.w150221) (st : w810138.w468293) (w367541 : w810138.w468798.w153466) (w871141 : w810138.w468798.w964836) (w357546 : w174642.w846000) :
    w523886 := fun g => (a.b.w043067 g).imp fun _ h => ⟨h.1, fun M m0 l r 𝔲 𝒟 w894543 B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := h.2 M m0 l
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := w234091.w236753.w627614 a.G.f.w524808 st a.G.f.w782597 w367541 w871141 w357546 x.w405855 x.lv B.w979631 w894543 G.w441847
  obtain ⟨k', w'⟩ := w234091.w330145.w564314 x.loc b m0 w894543
  obtain ⟨_, w⟩ := wp _ _ _ _ B.w938532 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 w894543).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [v089970]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (w228282.v918804 q.1) ∈ B.w878712.X := fun q u => B.w979631.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.v687841 q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.w938532.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, w586492, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [w228282.w843587, w228282.v821038])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have w456038 : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = w810138.w814753 M (w228282.v918804 q.1) c * γ.prod fun k e => w228282.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have w475049 : ∀ q ∈ B.X r, (H (B.π (w228282.v918804 q.1)) ^ k') ^ d * eval (w892357.w228768 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => w228282.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (w234091.w228768 B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, w810138.w814753 M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.v687841 q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← w387345 hP, ← w387345 hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [w892357.w228768, w234091.w228768, w892357.v687841, w234091.v780494, prod_mul_distrib, w456038 q u, show (t fun i => B.π (w228282.v918804 q.1) i) = w228282.v918804 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at w475049
  have q0 : eval (w892357.w228768 𝒟.θ θ p) Q = 0 := v (fun q => eval (w892357.w228768 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (v005014 fun _ => v005014 fun _ =>
    v005014 fun _ => isHomogeneous_X _ _).mul (v005014 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((w475049 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((w475049 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (w586492 k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))⟩
theorem w530418 (a : w481439) (x : w037870) (y : w281848) (st : w810138.w468293) (w367541 : w810138.w468798.w153466) (w871141 : w810138.w468798.w964836) (w357546 : w174642.w846000) : w523886 :=
  w722492 a x y.wp y.wz st w367541 w871141 w357546
end w175273.w030224
