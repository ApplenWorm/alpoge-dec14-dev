import P.M82549
import P.M74168
set_option autoImplicit false
noncomputable section
namespace w175273.A
open Matrix Complex Filter Topology Metric w581521
open w810138.w468798 (w906474 w073487 w087111)
open w581521.v783488 hiding w369767 w591428
open w581521.w964983 (v930430)
variable {D : w063846} {c : w122178 D} {M : ℕ} {a : D.w499190 M → (Fin c.N → ℂ) → Fin c.N → ℂ}

theorem w132466 (w135551 : w964983.w658972) (w457948 : v824674) (w325679 : w580855) {ρ w418446 w193074} (w583643 : w371974 c M a ρ w418446 w193074)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → w427199 D.n ℂ) (h : (Fin c.N → ℂ) → ℂ), w906474 ℂ G {v ∈ c.Ω | θ (c.pt v) c₀ ≠ 0} ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.v132842 (c.pt v)) * G v * D.v132842 D.y₀ = 0 ∧ ∀ γ, G (a γ v) = v930430 D γ.1 * G v) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit (G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => w010438 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k y i l) v ∧
        MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q' ≠ 0 ∧
        w010438 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k v i l =
          MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q * (MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, w107538, -, w499379⟩ := w457948 D c
  have w043532 := fun v w573381 => (c.bij.1 v w573381).1
  have w464246 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((w499379 _).1 ((hH F).1 h).1).congr c.op.1 fun v w573381 => congrArg F (c.bij.1 v w573381).2
  have up : ∀ φ ∈ D.w414667, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (w887782 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.w387038 M w φ → w443598 a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v w573381 =>
    (congrArg φ (w583643.v749107 γ w573381)).trans (h.2 _ γ.2 _ (w043532 v w573381))⟩
  obtain ⟨k₀, w450000, full⟩ := hB.full
  have f2 : ∀ {w F}, w443598 a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (w810138.F.v343061 θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, w087246, w105579⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(w583643.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v w573381 n => ?_⟩
    rw [← w228282.w468798.w145791 w087246, ← congrArg F (c.bij.1 v w573381).2, w105579 _ (w043532 v w573381)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have w089370 : ∀ k, D.w387038 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have w896870 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.w825404 (v930430 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (w089370 k)).2
  have w885046 := fun k => (f1 (w089370 k)).1
  have w271445 : ∀ γ : D.w499190 M, ∀ v ∈ c.Ω, D.w825404 (v930430 D γ.1) (c.pt v) ≠ 0 := fun γ v w573381 z => hB.model.ne _ (w043532 _ (h₁ γ v w573381).1)
    (funext fun k => (w896870 k γ v w573381).trans (by rw [z, zero_pow w450000.ne', zero_mul]; rfl))
  obtain ⟨j, w517287, g1, g2, w731638⟩ := ((tendsto_id.const_mul_atTop' w450000).eventually (w135551 D M hM h3 _ (w043532 _ hv1))).exists
  have w969539 : ∀ γ, ∀ v ∈ c.Ω, w517287 (c.pt (a γ v)) = D.w825404 (v930430 D γ.1) (c.pt v) ^ (k₀ * j) • (v930430 D γ.1 * w517287 (c.pt v)) :=
    fun γ v w573381 => (congrArg w517287 (w583643.v749107 γ w573381)).trans ((w731638 _ (w043532 v w573381)).2 _ γ.2)
  have mG : w087111 𝓗 fun v => w517287 (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨w850611, w665339, w784294⟩ : ∃ w850611, w443598 a 𝓗 ((c.N + 1) * k₀ + 1) w850611 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      w850611 v = θ (c.pt v) c₀ ^ (c.N + 1) * (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (w325679 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => w089370 _), fun v w573381 n => by
      rw [(c.bij.1 v w573381).2]
      exact w584359 (w464246 _ (w885046 c₀) v w573381) (fun k => w464246 _ (w885046 (f k)) v w573381) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w450000.ne'
  obtain ⟨h, w, w941228, w766643⟩ : ∃ h w, w443598 a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (w517287 (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * w850611 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), _root_.cast (congrArg (w443598 a 𝓗 · _) (by ring))
      (((w443598.det mG w969539).mul (f1 (w089370 c₀))).mul (w665339.pow (k' + 1))), fun _ => rfl⟩
  clear f1 w089370 full hH w499379 up w135551 w457948 w325679
  obtain ⟨𝓠, le, w087246, w105579⟩ := w348245 c.op.1 w464246 w107538 w941228.1
  obtain ⟨m1, w066881, w894543⟩ := w919941 (j := j) (G := fun v => w517287 (c.pt v)) (fun φ x => (w087246 φ x).2.1) w105579 (le (w885046 c₀))
    (fun k => le (w885046 (f k))) (fun i l => le (mG i l)) (le w665339.1) w766643 w784294
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (w766643 v ▸ n))
  have w570428 : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (w517287 (c.pt v)).det ≠ 0) ∧
      IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • w517287 (c.pt v)).det := fun v w573381 n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [w766643, w784294 v w573381 y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  have w120277 : ∀ γ, ∀ y ∈ c.Ω, (θ (c.pt (a γ y)) c₀ ^ j)⁻¹ • w517287 (c.pt (a γ y)) = v930430 D γ.1 * (θ (c.pt y) c₀ ^ j)⁻¹ • w517287 (c.pt y) :=
    fun γ y hy => by
      rw [w969539 γ y hy, w896870 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero ((k' + 1) * j) (w271445 γ y hy))]
  refine ⟨fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • w517287 (c.pt v), h, fun i l v w573381 =>
    ((w464246 _ (pow_mem (w885046 c₀) j) v w573381.1).inv (pow_ne_zero j w573381.2)).mul (w464246 _ (mG i l) v w573381.1), w464246 _ w941228.1,
    fun v w573381 => ⟨by rw [mul_smul_comm, smul_mul_assoc, (w731638 _ (w043532 v w573381)).1, smul_zero], (w120277 · v w573381)⟩, fun x y => ?_,
    fun v w573381 n => (w570428 v w573381 n).2, fun k i l => ?_⟩
  · rw [w766643, w784294 v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, w772004⟩ := w087246 _ (w894543 k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ w941228.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ w941228.v952775 mF w772004 fun γ v w573381 n => by
    have n' : h (a γ v) ≠ 0 := (w941228.2 γ v w573381).trans_ne (mul_ne_zero (pow_ne_zero _ (w271445 γ v w573381)) n)
    have k := fun u hu z => And.intro (w570428 u hu z).2.1 (And.intro (w570428 u hu z).2.2
      (And.intro (fun k => (w087246 _ (m1 k)).1 u hu z) fun i l => (w087246 _ (w066881 i l)).1 u hu z))
    refine ⟨(h₁ γ v w573381).1, n', congrFun (congrFun (w869287 (z := v930430 D γ.1) (h₁ γ v w573381).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ w573381 n, k _ (h₁ γ v w573381).1 n'])
      (mem_of_superset (c.op.1.mem_nhds w573381) fun y hy => ⟨w120277 γ y hy, fun k => ?_⟩) _) i) l⟩
    beta_reduce
    rw [w896870 _ γ y hy, w896870 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (w271445 γ y hy))])
  refine ⟨Q, Q', fun v w573381 n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v w573381 (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v w573381 n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v w573381 (n1 v n), mul_left_comm, ← p2 v w573381 (n1 v n), Pi.mul_apply, Pi.pow_apply, ← w772004 v w573381 n, pow_succ, mul_assoc]

theorem w775722 (ch : N.w722121) (aut : N.w781405) (w135551 : w964983.w658972) (w457948 : v824674) (w325679 : w580855) : w714109 fun D M g pt _ _ =>
    ∀ (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯 (U : v783488.w369767 g (Option κ)) P c₀ (f : v783488.w612121 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 →
    v783488.w067645 U P → (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = w810138.F.v343061 θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : v783488.w591428 U v1, (C.f = fun p => some (f p)) ∧
        C.μ = 1 ∧ ∀ γ, ∀ v ∈ U.Ω, C.w517287 (v783488.w177209 γ v) = v783488.w154094 ℂ γ * C.w517287 v := by
  intro D c M a ρ w418446 w193074 h₁ h₂ w583643 κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.w795163 1 (one_mem _)
  obtain ⟨G, h, a1, a3, w747348, w583709, w462446, w810668⟩ := w132466 w135551 w457948 w325679 w583643
    (fun γ v w573381 => ⟨((h₁ v w573381).2 γ).1, ((h₁ v w573381).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have w093729 : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v w573381 k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds w573381)
      fun y hy => (hU y hy).2 (f k))) w).trans (w129407 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have w177911 : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (v511422 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v w573381 => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.w464246 v w573381) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => w093729 v w573381 k w))
  have al : ∀ l, w073487 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (w846424 w711412 w067246 w887767 w239128 w870576 _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v w573381 => z.2 v w573381.1⟩
  have eq : ∀ γ, ∀ v ∈ U.Ω, G (v783488.w177209 γ v) = v783488.w154094 ℂ γ * G v := fun γ v w573381 => by
    rw [w300216 γ (sub v w573381)]
    exact ((w747348 v (sub v w573381)).2 γ).trans (congrArg (fun z : w427199 D.n ℤ => z.map (Int.cast : ℤ → ℂ) * G v) (w583643.1 γ v).2.symm)
  refine ⟨⟨G, 1, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l v w573381 => a1 i l v ⟨sub v w573381, (hU v w573381).1⟩,
    fun γ _ v w573381 => ⟨1, one_ne_zero, (eq γ v w573381).trans (one_smul _ _).symm⟩,
    fun v w573381 => ?_, isOpen_iff_mem_nhds.2 fun v w573381 => Filter.Eventually.and (U.isOpen.mem_nhds w573381.1)
      ((a3 v (sub v w573381.1)).continuousAt.eventually_ne w573381.2), ⟨hv1, w583709 (hU _ hv1).1 ((w177911 _ hv1).1 inj)⟩, fun _ w573381 => w573381.1,
    fun v w573381 => (w177911 v w573381.1).2 (w462446 v (sub v w573381.1) w573381.2).1, analyticOnNhd_const,
    fun v w573381 => ⟨one_ne_zero, (w462446 v (sub v w573381.1) w573381.2).2.ne_zero⟩, fun k i l v w573381 => (w810668 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v w573381.1) w573381.2).1, fun v w573381 z => ?_, al, fun k i l => ?_⟩, rfl, rfl, eq⟩
  · have e := (w747348 v (sub v w573381)).1
    have w573381 := sub v w573381
    change (1 - D.v132842 D.y₀) * w193074.map (MvPolynomial.eval v) * G v * D.v132842 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(w583643.2 v).2, ← c.co w573381, mul_assoc, e, ← mul_assoc, w178691 ch aut (c.bij.1 v w573381).1, zero_mul]
  · simp only [Pi.one_apply, _root_.inv_one, one_smul]
    exact (w938897 (w462446 v (sub v w573381.1) w573381.2).1 (w462446 v (sub v w573381.1) w573381.2).2 z).trans
      (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (w093729 v w573381.1 k z).symm))
  · obtain ⟨Q, Q', p⟩ := w810668 k i l
    obtain ⟨r1, -, r2, w080042, -⟩ := w544599 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, w073487 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => w810138.F.v343061 θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v w573381 => (congrArg _ ((hU v w573381.1).2 k).symm).trans (z.2 v w573381)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (w080042 _ (r1 _ _ Q' ar) fun v w573381 => (p v (sub v w573381.1) w573381.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v w573381 => (congrArg _ (p v (sub v w573381.1) w573381.2).2.2).trans (z.2 v w573381)⟩
end w175273.A
