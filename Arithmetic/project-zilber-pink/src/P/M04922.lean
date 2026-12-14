import P.M76240
import P.M01072
import P.M22570
import P.M09462
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w837530.w964983
open MvPolynomial w399838 w399838.K w399838.U.w313887 Set
open w299695 (w981314 w042895 Le)
open w810138 (w478944)
open w810138.F (w357546)
open w810138.w250134 (w418758)
open w056784 (w294455 v996760 w574571 w992178)
open w581521.v568754 (w615984)
variable {B B' κ κ' : Type} {X V W : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}
theorem v385814 {a x : κ → ℂ} {b y : κ' → ℂ} (h : w478944 (fun k : κ × κ' => a k.1 * b k.2) fun k => x k.1 * y k.2)
    (n : (fun k : κ × κ' => a k.1 * b k.2) ≠ 0) : w478944 a x ∧ w478944 b y := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨n1, w570428⟩ := mul_ne_zero_iff.1 ((congrFun e k).trans_ne (mul_ne_zero s0 n))
  exact ⟨⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n)) w570428, funext fun i =>
    (eq_div_of_mul_eq w570428 (congrFun e (i, k.2))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    _, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n)) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
variable [Fintype κ] [Fintype κ']
theorem lift (ζ : ℂ) {N d k : ℕ} {f : MvPolynomial κ ℂ} (h : f.totalDegree ≤ d) (w : f.IsHomogeneous k) (n : (κ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k ∧
      w418758 F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧ ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (MvPolynomial.X (.inl 0) ^ i * ∏ k ∈ m.support, MvPolynomial.X (.inr k) ^ m k),
    .sum _ _ _ fun m u => .sum _ _ _ fun i _ => ?_, fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · convert (isWeightedHomogeneous_C _ _).mul (((isWeightedHomogeneous_X ℤ _ _).pow i).mul
      (IsWeightedHomogeneous.prod m.support (fun k => MvPolynomial.X (Sum.inr k : Fin 1 ⊕ κ) ^ m k) (fun k => m k • 1)
        (w := Sum.elim (fun _ => 0) fun _ => 1) fun k _ => (isWeightedHomogeneous_X ℤ _ (Sum.inr k)).pow (m k)))
    rw [← w (mem_support_iff.1 u)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl 0) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
attribute [local irreducible] w399838.A
theorem w953364 (w085240 : w061500) (w397363 : w663842) (b : w524132 R) (c : Fintype.card κ ≤ R) : ∃ ζ : ℂ, w574571 (fun _ : Fin 1 => ζ) (A 1 R) (A 1 R) ∧
    ∀ (f : MvPolynomial κ ℂ) k, v071449 R f → f.IsHomogeneous k → ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, w294455 (A 1 (A 1 R)) {F} ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = 0 ↔ eval w f = 0 := by
  obtain ⟨-, -, ζ, w617143, w020316, w209388, w574720, w251368⟩ := w397363 R {z | w123946 R z} b fun _ h => h
  have w079641 := w060607.w214441 1 R
  have w488775 : w524132 (A 1 R) := b.trans w079641
  generalize A 1 R = d at *
  have l1 := le_refl d
  refine ⟨ζ, ?_, fun g k ⟨g2, w731638⟩ w => ?_⟩
  · rw [← w209388] at w251368
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional w020316.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, w251368.1.trans l1, fun _ => rfl, ?_⟩
    have h := w581521.w209888.w119390.w161048 (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨w020316, fun s => (w085240 _ _ ((w085240 _ _ w617143).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [w228282.w642562.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  choose q w087246 w105579 w358612 using fun m => w574720 _ (w731638 m)
  choose n w456038 w475049 using fun m i => w166941.v343061 w085240 (w105579 m i)
  obtain ⟨F, w085608, f1, f2⟩ := lift ζ (g2.trans w079641) w n d.factorial w456038 fun m => by
    rw [← w358612, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (w087246 m)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [w475049, Rat.smul_def, mul_assoc]
  have D : ∀ {j}, Le j d d := Le.v570375 le_rfl
  refine ⟨F, forall_eq.2 ⟨fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
    exact_mod_cast (w166941.w214441 w488775 (Le.mul (Le.v558824 (w060607.w919638 (c.trans w079641) (g2.trans w079641))
      (Le.pow (Le.add D Le.v952775) (Le.add D Le.v952775))) (Le.mul (Le.add D Le.v952775) (Le.mul (Le.v576702 D) D)))).trans
      Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 (w166941.w214441 w488775 (Le.add D D))) (by positivity) (by positivity)), k, w085608⟩, fun w => ?_⟩
  rw [f2, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
theorem w060677 (p1 : w810138.w250134.w047994) {r : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : w294455 r 𝒢) (l : 2 ^ r ≤ R) :
    ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, v071449 R P ∧ ∃ k, P.IsHomogeneous k) ∧ v996760 X θ 𝒢 0 = {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0} := by
  refine ⟨(fun F => rename (Sum.elim Fin.elim0 id) (map (algebraMap ℤ ℂ) F)) '' 𝒢, forall_mem_image.2 fun F m => ⟨w060607.w100780 (by
    rintro (i | i) (i' | i') e; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ e]) ⟨((Finset.sup_mono (support_map_subset _ F)).trans
      (p1 _ F _ _ (h F m).1).1).trans (Nat.lt_two_pow_self.le.trans l), fun μ => ?_⟩, (h F m).2.imp fun k i => ?_⟩,
    Set.ext fun p => and_congr_right' ((forall₂_congr fun F _ => ?_).trans forall_mem_image.symm)⟩
  · rw [coeff_map]
    exact w060607.w511838 (by exact_mod_cast ((p1 _ F _ _ (h F m).1).2 μ).trans (show (2 : ℝ) ^ r ≤ R by exact_mod_cast l)) (Nat.one_le_two_pow.trans l)
  · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
    exact ((show F.IsHomogeneous k from i).map _).rename_isHomogeneous
  · rw [eval_rename, eval_map, aeval_def, show θ p ∘ Sum.elim Fin.elim0 id = Sum.elim (0 : Fin 0 → ℂ) (θ p) from funext (Sum.rec (·.elim0) fun _ => rfl)]

variable (w296653 : w879633) (b : w524132 R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include w296653 b c c'
theorem self (ε : κ' ≃ κ) (e : ∀ p i, θ' p i = θ p (ε i)) (g : w671894 R fun x => ∃ p ∈ X, w478944 (θ' p) x) : w671894 (A 9 R) (w547025 X θ θ) := by
  have := w126738.w975141 w296653 b
  have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨c⟩
  have : w219439 (w975141 b) (Fintype.card κ') 0 := ⟨c'⟩
  generalize hS : (fun x => ∃ p ∈ X, w478944 (θ' p) x) = S at g
  have := (w673381.v376620 (s := w975141 b) g).comp
  have k : w671894 ((w975141 b).v836415 9) fun p : (κ → ℂ) × (κ → ℂ) => S (fun i => p.1 (ε i)) ∧ ∃ t : ℂ, ¬t = 0 ∧ ∀ i, p.2 i = t * p.1 i := w946645 (w975141 b) 9
  subst hS
  unfold A
  refine (congrArg (w671894 _) (funext fun p => propext ⟨?_, fun ⟨⟨y, u, s, s0, o⟩, t, t0, o'⟩ => ?_⟩)).mpr k
  · rintro ⟨y, u, s, t, s0, t0, rfl⟩
    exact ⟨⟨y, u, s, s0, funext fun i => congrArg (s * ·) (e y i).symm⟩, t / s, div_ne_zero t0 s0, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
  · have : p.1 = s • θ y := funext fun i => by simpa [e] using congrFun o (ε.symm i)
    exact ⟨y, u, s, t * s, s0, mul_ne_zero t0 s0, Prod.ext this (funext fun i => by rw [o', this]; exact (mul_assoc _ _ _).symm)⟩
variable (w001567 : w660895) (g : w671894 R (w547025 X θ θ'))
include w001567 g
theorem w877883 (v : w981314 X θ univ R V) (l : V ⊆ W) (h : ∀ q ∈ W, ∃ p ∈ V, w478944 (θ' p) (θ' q)) {w ω : ℕ} (d : w992178 θ' w ω W) :
    w992178 θ' w (A 27 (A 9 R)) W := fun a => by
  have w497427 := w060607.w214441 9 R
  by_cases z : Fintype.card κ' < Fintype.card (Fin (w + 2))
  · obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a z
    exact ⟨.X i - .X i', sub_ne_zero.2 (X_injective.ne n), ⟨⟨1, (P.v224196 b (k := 1)).trans (w497427.trans (w060607.w214441 27 _)), IsHomogeneous.sub
      (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ i')⟩, fun _ => trivial⟩, fun p _ => by simp [e]⟩
  replace z := (not_lt.1 z).trans c'
  have k : w671894 (A 9 R) fun p : (κ → ℂ) × (Fin (w + 2) → ℂ) => ∃ u : κ' → ℂ, w547025 X θ θ' (p.1, u) ∧ ∀ i, p.2 i = u (a i) := by
    have := w126738.w975141 w296653 b
    have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨c⟩
    have : w219439 (w975141 b) (Fintype.card κ') 0 := ⟨c'⟩
    have : w219439 (w975141 b) (Fintype.card (Fin (w + 2))) 0 := ⟨z⟩
    have := (w673381.v376620 (s := w975141 b) g).comp
    unfold A
    exact w946645 (w975141 b) 9
  have g' : w671894 (A 9 R) (w547025 X θ fun p => θ' p ∘ a) := by
    refine (congrArg (w671894 _) (funext fun p => propext ⟨?_, fun ⟨u, ⟨y, m, s, t, s0, t0, o⟩, o'⟩ => ⟨y, m, s, t, s0, t0,
      Prod.ext (congrArg Prod.fst o :) (funext fun i => (o' i).trans (congrFun (congrArg Prod.snd o :) _))⟩⟩)).mpr k
    rintro ⟨y, m, s, t, s0, t0, rfl⟩
    exact ⟨_, ⟨y, m, s, t, s0, t0, rfl⟩, fun _ => rfl⟩
  obtain ⟨f, w085608, ⟨⟨k, -, f1⟩, -⟩, f2⟩ := d a
  obtain ⟨x, n⟩ := U.w584159 w085608
  have := mt (fun h => w252383 (x := x) (b.trans w497427) (c.trans w497427) (z.trans w497427) w001567 w296653 g' (v.imp fun _ u => ⟨fun P m => w724932 (u.1 P m) w497427, u.2⟩) h f1
    fun y m => f2 y (l m)) n
  simp only [not_forall] at this
  obtain ⟨P, p1, p2, w042049⟩ := this
  refine ⟨P, fun e => w042049 (by rw [e, map_zero]), p1, fun q m => ?_⟩
  obtain ⟨p, m', s, -, e⟩ := h q m
  obtain ⟨k, -, o⟩ := p1.1
  rw [e, show (s • θ' p) ∘ a = s • (θ' p ∘ a) from rfl, w615984 o, p2 p m', mul_zero]
theorem w886839 (w085240 : w061500) (w397363 : w663842) {T : Set (MvPolynomial κ ℂ)} (t : ∀ P ∈ T, v071449 R P ∧ ∃ k, P.IsHomogeneous k) {X' V' : Set B'} {Θ : B' → κ' → ℂ}
    (cl : w810138.F.v556251 X' (w357546 Θ) V') (h : ∀ w ∈ V', ∃ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, w478944 (θ' p) (Θ w))
    (h' : ∀ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ∃ w ∈ V', θ' p = Θ w) : ∃ (𝒢 : Set (MvPolynomial (Fin 1 ⊕ κ') ℤ)) (a : Fin 1 → ℂ),
      w294455 (A 20 R) 𝒢 ∧ w574571 a (A 19 R) (A 19 R) ∧ V' = v996760 X' Θ 𝒢 a := by
  have d : w671894 R fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0 := fun _ u _ u' e z P m => by
    have k : ∀ u : κ → ℂ, ev u (rename (·, ()) P) = eval u P := fun u => eval_rename _ _ _
    exact (k u').symm.trans (((e _ _ (w060607.w100780 (Prod.mk_left_injective ()) (t P m).1) (w060607.w907492 (w060607.w031921 (w399838.K.P.v224196 b)))).1
      ((k u).trans ((z P m).trans (eval_C _).symm))).trans (eval_C _))
  have k : w671894 (A 9 R) fun p : Unit × (κ' → ℂ) => ∃ u : κ → ℂ, w547025 X θ θ' (u, p.2) ∧ (fun u => ∀ P ∈ T, eval u P = 0) u := by
    have := w126738.w975141 w296653 b
    have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨c⟩
    have : w219439 (w975141 b) (Fintype.card κ') 0 := ⟨c'⟩
    generalize (fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0) = S at d
    have := (w673381.v376620 (s := w975141 b) g).comp
    have := (w673381.v376620 (s := w975141 b) d).comp
    unfold A
    exact w946645 (w975141 b) 9
  have id := ((w001567 Unit _ _ _ () (b.trans (w060607.w214441 9 R)) (Nat.zero_le _) (c'.trans (w060607.w214441 9 R)) k).2 _ (Or.inl rfl)).2 (·.elim)
  rw [w060607.w400815] at id
  obtain ⟨ζ, w617143, w020316⟩ := w953364 w085240 w397363 (b.trans (w060607.w214441 (9 + 9) R)) (c'.trans (w060607.w214441 _ R))
  simp only [w060607.w400815] at w617143 w020316
  obtain ⟨U, u, e⟩ := cl
  refine ⟨{F | w294455 (A 20 R) {F} ∧ ∀ w ∈ V', aeval (Sum.elim (fun _ => ζ) (Θ w)) F = 0}, _, fun F m => m.1 F rfl, w617143, Subset.antisymm
    (fun w m => ⟨(e.le m).1, fun F n => n.2 w m⟩) fun w m => e.ge ⟨m.1, fun f n => ?_⟩⟩
  obtain ⟨i, P, p, -, rfl⟩ := u n
  refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Θ w))) ?_
  · rintro f ⟨f1, f2, w207706⟩
    refine (sum_homogeneousComponent f).subst (motive := (· ∈ RingHom.ker (eval (Θ w)))) (sum_mem fun i l => ?_)
    obtain ⟨F, a1, a2⟩ := w020316 _ i ⟨(homogeneousComponent_isHomogeneous i f).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 l).trans f2), fun μ => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [w207706 μ, w060607.w031921 (w060607.w008539 (w207706 μ))]⟩ (homogeneousComponent_isHomogeneous i f)
    refine (a2 _).1 (m.2 F ⟨a1, fun y v => (a2 _).2 (w025971 (fun s s0 => ?_) (Finset.mem_range.1 l))⟩)
    obtain ⟨p, q, s', s1, o⟩ := h y v
    exact f1 _ ⟨_, ⟨p, q.1, 1, s * s', one_ne_zero, mul_ne_zero s0 s1, Prod.ext (one_smul _ _).symm (by rw [o, smul_smul])⟩, q.2⟩
  · rintro x ⟨v, ⟨y, m, s, s', s0, -, o⟩, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj o
    obtain ⟨w', w247127, w187560⟩ := h' y ⟨m, fun P n => (t P n).2.elim fun k q =>
      (mul_eq_zero.1 ((w615984 q _ _).symm.trans (z P n))).resolve_left (pow_ne_zero _ s0)⟩
    exact (w615984 p _ _).trans (mul_eq_zero_of_right _ (w187560 ▸ (e.le w247127).2 _ n))
end w837530.w964983
