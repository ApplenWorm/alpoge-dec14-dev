import P.M19028
import P.M03930
import P.M42312
import P.M38827

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
open w810138.w250134
variable {D : w063846} {M k w j : ℕ} {f : w295602 D.n ℝ → ℂ} {Γ : Subgroup (w473129 D.n)} {κ : Type}

theorem w035235 : w409063 D (w093127 1) = D.X := Set.ext fun y => and_iff_left (by
  rw [w093127, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec])
theorem w484330 : w380327 D Γ 1 k f ↔ f ∈ D.w414667 ∧ v568754.w403676 D Γ k f := by
  simp only [w380327, w926680.v974137, w035235, mul_one, one_mul, forall_const]; rfl
theorem w182496 (h : D.w387038 M k f) : w380327 D (D.w499190 M ⊓ D.w499190 3) 1 k f := w484330.2 ⟨h.1, fun γ i => h.2 γ i.1⟩
theorem w441847 (lv : F.w249175) (p : 0 < M) : w816164 D (D.w499190 M ⊓ D.w499190 3) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have e : D.w499190 M ⊓ D.w499190 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.w499190 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((lv D M).1 γ).trans ((and_iff_right (v783488.w851393.w206181 i)).trans (w234091.w014140.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [w816164, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]
theorem w641148 {D₀ : w063846} {ι N X} (h : w524132 D₀) (b : w748115 D₀ D ι N X) : w524132 D := by
  by_contra H
  obtain ⟨ω, a, q⟩ := h
  obtain ⟨l, hl⟩ := ι.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range ι.mulVecLin) = D₀.n from b.2.1, Module.finrank_fin_fun] at this
    omega))
  have w592866 : ∀ v, ∃ x, ι *ᵥ x = v := fun v => (b.2.2.2.2.2.trans (Submodule.span_le (p := LinearMap.range ι.mulVecLin).2 (by
    rintro _ ⟨ω, x, a, rfl⟩
    by_contra n
    exact H ⟨ω, a, fun q e => n ⟨q • x, by simp [e, smul_mulVec]⟩⟩))) trivial
  have e1 : LinearMap.toMatrix' l * ι = 1 := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun hl x
  generalize LinearMap.toMatrix' l = ι' at e1
  refine H ⟨ι * ω * ι', fun z => ext_iff_mulVec.2 fun v => ?_, fun r e => q r ?_⟩
  · obtain ⟨z, rfl⟩ := w592866 z
    obtain ⟨v, rfl⟩ := w592866 v
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc ι', e1, one_mul,
      Matrix.mul_assoc (ad _ _ _), Matrix.mul_assoc _ ι', e1, Matrix.mul_one, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc,
      Matrix.mul_assoc, a z]
  · have := congrArg (ι' * · * ι) e
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc ι' ι, e1, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      using this
theorem w029398 {s : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, D.w387038 M w (s · i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) :
    D.w387038 M (w * j) fun y => eval (s y) Q :=
  ⟨w047497 (𝓜 := w902096 D) (fun i => (h i).1) Q, fun γ a y b => by
    beta_reduce
    rw [show s (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w • s y from funext fun i => (h i).2 γ a y b, w406886.w145791 q, pow_mul]; rfl⟩
theorem w995679 {A : Type} {X : Set A} {r : ℕ} {s : A → κ → ℂ} {z : A → Fin r → ℂ} {f : A → ℂ} (h : Int X Set.univ (j * k) f s)
    (b : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous j → ∃ b, ∀ y ∈ X, eval (s y) Q = b ⬝ᵥ z y) : Int X Set.univ k f z := by
  obtain ⟨P, p1, p2, w042049⟩ := h
  have : ∀ m, ∃ Q : MvPolynomial (Fin r) ℂ, (m = P.natDegree → Q = 1) ∧ Q.IsHomogeneous ((P.natDegree - m) * k) ∧
      ∀ y ∈ X, eval (z y) Q = eval (s y) (P.coeff m) := fun m => by
    rcases eq_or_ne m P.natDegree with rfl | n
    · exact ⟨1, fun _ => rfl, by simpa using MvPolynomial.isHomogeneous_one _ _, by simp [p1.coeff_natDegree]⟩
    have := (v715206.w861927 (fun i (x : X) => s x i) _).le ⟨_, (p2 m).1, rfl⟩
    rw [mul_left_comm, pow_mul] at this
    obtain ⟨Q, w087246, w105579⟩ := (v715206.w861927 (fun i (x : X) => z x i) _).ge (pow_le_pow_left' ((v715206.w861927 _ j).ge.trans (by
      rintro _ ⟨Q, q, rfl⟩
      obtain ⟨b, hb⟩ := b Q q
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, funext fun x => (Finset.sum_apply _ _ _).trans
        ((hb x x.2).symm.trans (v715206.w385876 (fun i (x : X) => s x i) Q x).symm)⟩)) _ this)
    exact ⟨Q, fun e => (n e).elim, w087246, fun y m => (v715206.w385876 (fun i (x : X) => z x i) Q ⟨y, m⟩).symm.trans
      ((congrFun w105579 ⟨y, m⟩).trans (v715206.w385876 (fun i (x : X) => s x i) _ ⟨y, m⟩))⟩
  choose Q w087246 w105579 w358612 using this
  have c : ∀ m, (∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i)).coeff m =
      if m ≤ P.natDegree then Q m else 0 := fun m => by
    simp [Polynomial.coeff_monomial, Nat.lt_succ_iff]
  generalize ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i) = P' at c
  have d1 : P'.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m q => (c m).trans (if_neg q.not_ge)
  have d2 : P'.coeff P.natDegree = 1 := (c _).trans ((if_pos le_rfl).trans (w087246 _ rfl))
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero d1 (d2.trans_ne one_ne_zero)
  refine ⟨P', Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ d1 d2, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [c, d]; split_ifs; exacts [w105579 m, MvPolynomial.isHomogeneous_zero _ _ _]
  · rw [← w042049 y m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, d]
    exact Finset.sum_congr rfl fun i q => by rw [c, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 q)), w358612 i y m]
theorem w731686 (cn : w731612) {ζ : w295602 D.n ℝ → ℝ} (b : w488775 D k f) {a e : ℕ} (q : k * a = w * e) (e0 : e ≠ 0) (h : ∀ C : ℝ, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ y ∈ D.X \ w059429 (D.w499190 M) K, C ≤ ζ y * √(v376252 D y ^ w)) {ε : ℝ} (p : 0 < ε) : ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ w059429 (D.w499190 M) K, ‖f y‖ ^ a ≤ ε * ζ y ^ e := by
  obtain ⟨C, hC⟩ := b
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨K, w456038, w475049, w303567⟩ := h (1 + (1 + |C| ^ a) / ε)
  refine ⟨K, w456038, w475049, fun y m => ?_⟩
  have g := (c0 y m.1).1
  have h1 : ‖f y‖ ^ a * √(v376252 D y ^ w) ^ e ≤ 1 + |C| ^ a := abs_le_of_sq_le_sq' (by
    rw [mul_pow, pow_right_comm, pow_right_comm _ e, Real.sq_sqrt (by positivity), ← pow_mul _ w, ← q, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ((hC y m.1).trans (le_abs_self C)) a).trans (by nlinarith [pow_nonneg (abs_nonneg C) a]))
      (by positivity) |>.2
  have h2 := (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) e0).trans (pow_le_pow_left₀ (by positivity) (w303567 y m) e)
  refine le_of_mul_le_mul_right (h1.trans ?_) (by positivity)
  rw [mul_assoc, ← mul_pow, ← div_le_iff₀' p]
  linarith
theorem w675245 (ch : N.w722121) (w924829 : F.w311857) (c : w122178 D) : v426578 D = c.N := by
  rw [← v715206.w392110 ch w924829 c, w063846.w457948, v715206.w889875, top_inf_eq]; rfl
theorem w234021 (lv : F.w249175) (fs : w569026.w219593) (p : 0 < M) (d : 3 ∣ M) (w579066 : 0 < w) {r : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (a : ∀ i, D.w387038 M w (z · i))
    (b : ∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) : ∃ s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ,
      (∀ i, D.w387038 M w (s · i)) ∧ v658437 D.X s ∧ (∀ Γ Y k f, w816164 D Γ Y → w380327 D Γ 1 (w * k) f → Int D.X Set.univ k f s) ∧
        ∀ M' k f, 0 < M' → D.w387038 M' (w * k) f → Int D.X Set.univ k f s := by
  obtain ⟨A, h1, h2⟩ := fs D M w r z p d w579066 a b
  exact ⟨fun x => A *ᵥ z x, fun i => ⟨w473002 Finset.univ fun j => (w902096 D).smul_mem (a j).1 (A i j), fun γ q y m => by
    beta_reduce
    rw [show z (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w • z y from funext fun j => (a j).2 γ q y m, mulVec_smul]; rfl⟩, h1, h2,
      fun M' k f p q => h2 _ _ k f (w441847 lv p) (w182496 q)⟩

theorem v602423 (ch : N.w722121) (hc : Lie.w725101) (ce : Lie.w264051) (lv : F.w249175) (w924829 : F.w311857) (cn : w731612) (w130284 : v783488.w832119) (w925231 : w006228) (bp : w412839)
    (fs : w569026.w219593) (w022695 : w078078) (w244205 : w558388) (w845117 : w711017) (pr : w487890) : w303248 := by
  intro w₀ p₀ D₀ y₀ t₀ w144888 n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := w022695 n
  obtain ⟨c₃, H₃⟩ := w845117 D₀ w144888.w996675.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  obtain ⟨e, he⟩ : w497977 fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := by pb
  refine ⟨e, (), trivial, fun D ι X t w233073 hn w910061 _ M p d => ?_⟩
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨w, r₁, w579066, w247127, z₁, f₁, b₁⟩ := H₁ D X hn w233073 w910061.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := w234021 lv fs p d w579066 f₁ b₁
  replace H₂ := H₂ D X hn w233073 w910061.2.2.2.2.1 M w s p d w579066 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.w387038 M' k (f i)) => H₃ D ι X _ _ k n f w233073 hn w910061 (w441847 lv p) fun i => w182496 (a i)
  replace he := he (X + M + 2) (by omega)
  have w862646 : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have w187560 : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have w007793 : ∀ k f, D.w387038 M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ w233756 (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.w750543 fun _ => 1 := ((w902096 D).one_mem).1
  refine ⟨⟨w233073, p, d, w187560, le_trans (add_le_add (Nat.mul_le_mul_right _ w247127) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => v918387 (fun i => Fin.cons (z y i) fun p => v592540 D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => w995679 (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (w029398 s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (w862646.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => w731686 cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C w187560 w007793) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul w862646 (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ w247127)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.w387038 M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := w246104 w925231 p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact w186267 (w233756 (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v w573381 using fun p => v783488.w505966.v814383 c hc ce (β p)
    replace w573381 := fun p => (w573381 p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.w750543 g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g w836701 => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g w836701
      obtain ⟨l, hl⟩ := sp f a
      have w694113 : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * v592540 D (β p) (z · i) y := fun p => by
        rw [← w193957 c w836701 m, w573381, ← e2 _ (b.2 p), ← w573381, w193957 c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((w733708 c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (w193957 c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, w694113, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (v426578 D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((w733708 c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, w573381, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (w731686 cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (w675245 ch w924829 c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C w187560 w007793) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := w925231 D M p d
    obtain ⟨k', -, w338389⟩ := b'.full
    have := w484330.1 (w244205 D _ _ 0 k f g φ w233073 (w641148 w144888.w996675.2.1 w910061) (w441847 lv p) (w182496 ((zero_add k).symm ▸ a)) (w182496 b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (w338389 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, w234091.w912113 d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), w406886.w145791 p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ w350410).symm

end w581521.w926680.J
