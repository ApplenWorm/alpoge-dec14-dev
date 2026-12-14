import P.M94749
import P.M58607
import P.M97626

section

open w403962.w732699
namespace w595962

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)} {T : w340506 (Fin c) →ₗ[ℝ] w340506
    (Fin g)} {Λ : AddSubgroup (w340506 (Fin g))}

private theorem w155487 (h : w021954 Ω) (N : ℕ) :
    Differentiable ℂ (w638621 N Ω) :=
  differentiableOn_univ.1 (w377964 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem w950521 (t x y : ℂ) (m : ℕ) :
    w244397 t * x * (w244397 t * y) ^ m = w244397 ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, w928827, one_mul, w244397, w244397, ← Complex.exp_nat_mul,
    mul_left_comm (m : ℂ)]
  ring

private theorem w024691 (h : w021954 Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ∃ m : ℕ, ∀ b b', ∃ u : v892385 (Fin g) N → ℂ,
    ∀ z, w638621 2 Ω z b * w638621 2 Ω z b' ^ m = ∑ i,
      u i * w638621 N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : w456002 2 Ω a b * w456002 2 Ω a b' ^ m =
      w244397 (N ^ 2 * (w903786 a.1 ⬝ᵥ w635763 Ω a)) * (w638621 2 Ω
        (w635763 Ω a) b * w638621 2 Ω (w635763 Ω a) b' ^ m) := by
    simp only [h.w332979, Pi.smul_apply, smul_eq_mul,
      w950521]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => w638621 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((w155487 h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ :=
    h.w358674 (F := fun x =>
    w456002 2 Ω ((N : ℝ)⁻¹ • x) b * w456002 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, w731808, Prod.smul_fst, w985513, smul_dotProduct,
        dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [w360844, smul_add, inv_smul_smul₀ N₁,
        h.w864661 even_two, Pi.smul_apply, smul_eq_mul, w950521]
      rw [← mul_assoc, ← w928827, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm,
        w478646, w478646,
        w925503]
      convert one_mul _
      convert w922061
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.w643088
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (w232323 _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (congrFun (h.w332979 N a) i)).trans
      (mul_left_comm _ _ _)

theorem w389164 (h : w021954 Ω) (hN : Even N) (N₀ : N ≠ 0) :
    w100347 (w638621 N Ω) (v610481 Ω) := by
  obtain ⟨P, hP⟩ := h.w643088
  have e : ∀ a,
    w638621 N Ω (P a) = w244397
    (-((N : ℂ) ^ 2 * (w903786 a.1 ⬝ᵥ w635763 Ω a))) • w456002 N Ω a := fun a => by
    rw [h.w332979, smul_smul, ← w928827, neg_add_cancel,
      w922061, one_smul, hP]
  have ne : ∀ z, w638621 N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (w232323 _) (h.w023966 hN N₀ a)
  obtain ⟨m, hm⟩ := w024691 h hN N₀
  refine ⟨w155487 h N, ne, fun z t κ k => ?_, fun z w =>
    ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (w802939 h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((w802939 h).ne_zero z)
    have b₁ : w638621 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.w909107 (z := z)
      (c := κ - m * w638621 2 Ω z b' ^ (m - 1) * fderiv ℂ
      (w638621 2 Ω) z t b' / w638621 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (w012163 (w155487 h 2) z 0
      t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (w012163 (w155487 h N) z 0 t)
        i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ,
      ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((w802939 h).ne_zero w)
    have key (b) :
      w638621 2 Ω z b * w638621 2 Ω z b' ^ m = κ *
      (w638621 2 Ω w b * w638621 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : w638621 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((w802939 h).fibre z w).1
      ⟨κ * w638621 2 Ω w b' ^ m / w638621 2 Ω z b' ^ m, funext fun b =>
      ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := w134258.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.w864661 hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (w232323 _)]⟩

theorem w825309.w597433 (w976298 : w021954 Ω) (h : w825309 Ω Ω' T) (hN : Even N)
    (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • w099752 l) = w099752 l') : ∃ f L, w100347 f L ∧
      (∀ a, w635763 Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • w099752 l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧
        f (w635763 Ω' a) = κ • v779970 N Ω (T a) := by
  obtain ⟨P, hP⟩ := w976298.w643088
  obtain ⟨Q, hQ⟩ := h.w499241.w643088
  obtain ⟨A, hA⟩ := h.linear
  have E := w389164 w976298 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (w635763 Ω' a) = w635763 Ω ((N : ℝ)⁻¹ • T a) := by
    rw [w731808, hA]
    simp [B]
  have mem (a) : B (w635763 Ω' a) ∈ v610481 Ω ↔ ∃ l, T a = (N : ℝ) • w099752 l := by
    rw [hB, w134258, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨w638621 N Ω ∘ B, (v610481 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩,
        mem,
    fun a => ⟨(w244397 ((N : ℂ) ^ 2 * (w903786 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ w635763 Ω
      ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (w232323 _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.w808836 _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [w040172, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [w099752]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (w232323 _),
      ← w976298.w332979]
    funext b
    rw [w944069 w976298, w456002, smul_inv_smul₀ N₁]

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)} {T : w340506 (Fin c) →ₗ[ℝ] w340506
    (Fin g)}

noncomputable def w170456 (T : w340506 (Fin c) →ₗ[ℝ] w340506 (Fin g)) :
    AddSubgroup (w340506 (Fin c)) :=
  (w213331 g).comap T.toAddMonoidHom

theorem w824545 {a : w340506 (Fin c)} :
    a ∈ w170456 T ↔ ∃ l, T a = w099752 l :=
  exists_congr fun _ => eq_comm

namespace w825309

theorem w549252 (h : w825309 Ω Ω' T) : w170456 T ≤ w213331 c :=
  fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem w403075 (h : w825309 Ω Ω' T) (he : w780547 Ω e) (δ₀ : δ ≠ 0)
    (w129731 : ∀ l, ∃ l', δ • e (w099752 l) = w099752 l')
      (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • w099752 l ∈ w170456 T) ∧ ∀ b ∈ w489908 (w170456 T), ∃ l,
      T b = e (w099752 l) := by
  let D := ((w213331 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = w099752 l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (w129731 l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : w101243 D x) : δ • x ∈ w170456 T := by
    refine w824545.2 (w073633 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • w099752 l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ,
      w844390] at hn
    rw [w925503, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, w478646,
      hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k =>
    ⟨_, k ▸ w699023 l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
    w039523 le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, w844390] at hn ⊢
    rw [w925503, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem w261796 (w976298 : w021954 Ω) (h : w825309 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • w099752 l ∈ w170456 T) (L : (v892385 (Fin g) N →
      ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (w100696 c N * (w213331 c).relIndex
        (w489908 (w170456 T))) ∧
      ∀ a, eval (L (v779970 N Ω (T a))) Q = 0 := by
  have J₀ := (w379060 δ₀ h.w549252 exponent).1
  obtain ⟨R, hR, hi⟩ := v834990.w909738 (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (w213331 c).relIndex (w489908 (w170456 T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [w100696, mul_assoc]
  refine v834990.w301379 (fun a => L (v779970 N Ω (T a))) hR hi fun hi => ?_
  have form (u) :=
    w884518.eval (N := N) (Ω := Ω) (x := fun a => L (v779970 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (v779970 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => v779970 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => w884518.add) w884518.v665726 fun b _ =>
      (w884518.const _).mul (w727009 w976298 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := w099743 h.w499241 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.w549252 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using w547856.v227210 h.w499241 (α := Unit)
        (fun _ => w976298) (fun _ => (form u).w499379)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := w824545.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [w360844, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem w920359 (w976298 : w021954 Ω) (h : w825309 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • w099752 l ∈ w170456 T) {S : Set (w340506 (Fin g) →
      ℂ)} (hS : ∀ F ∈ S, w884518 N Ω 1 F)
    {H : AddSubgroup (w340506 (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S,
      F (T ((N : ℝ) • a)) = 0) (le : w170456 T ≤ H)
    (finite : (w170456 T).relIndex H ≠ 0) : (w170456 T).relIndex H ≤
      w100696 c N * (w213331 c).relIndex (w489908 (w170456 T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ :=
    h.w597433 w976298 hN N₀ δ₀ fun l => w824545.1 (exponent l)
  obtain ⟨P, hP⟩ := h.w499241.w643088
  let φ : w340506 (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (w635763 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = w170456 T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul,
      w824545,
      smul_right_inj N₁]
  have w069986 (z) : ∃ a, z = w635763 Ω' ((N : ℝ) • a) :=
    ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (w170456 T).relIndex H = Nat.card (H.map φ) :=
    ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.v728609 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ v779970 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.w261796 w976298 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := w069986 z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, w310208 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := w069986 z
    obtain ⟨κ, w568087, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap,
      AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right w568087]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := w976298.w358674 hN N₀ (F := F) (by
      simpa using (hS F hF).w499379) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ v779970 N Ω a :=
      hs.trans (funext fun a => by simp [dotProduct, w944069 w976298])
    exact k s hF

end w825309

theorem w107566 : w900959 := by
  intro g N Ω H S w976298 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (w340506 (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).w499379.v887515 continuous_const
  have period (l) : (N : ℝ) • w099752 l ∈ H := (hH _).2 fun F hF => by
    simpa [w360844, w232323, (hH _).1 H.zero_mem F hF] using congrFun
      ((hS F hF).period l) 0
  let W : Submodule ℝ (w340506 (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v w573381 t => (smul_smul t s v).symm ▸ w573381 _ }
  obtain ⟨e, he, hW⟩ := w432881 w976298 W fun v w573381 w hw t => (hH _).2 fun F hF =>
    w750543.w023778 (hS F hF).w499379 hw (fun s => (hH _).1 (w573381 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (w099752 l - e (w099752 l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.w625975 fun K hK => by
    refine ((w768229 (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v w573381 =>
        ((hW v).2 fun t => (w573381 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset
        ?_
    · simpa using (w573381 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have w129731 (l) :
    ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (w099752 l) = w099752 l' :=
    (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [w340534, w896139, w896139, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.v777765.w021899 w976298 δ₀ w129731
  obtain ⟨exponent, dual⟩ := hT.w403075 he.v777765 δ₀ w129731 range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : w170456 T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := w929257 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v w573381 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 :=
        ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using w573381 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : w040172 v b = 0 := by
        rw [← hT.form, zero, w925503, w497796, neg_zero]
      ext i
      · simpa [w040172] using form (0, Pi.single i 1)
      · simpa [w040172] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.w920359 w976298 hN N₀ δ₀ exponent hS (H := H') (fun a => by
    rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := w379060 δ₀ hT.w549252 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (w170456 T).relIndex H' ≤ w100696 g N ^ 2 := by
    refine upper.trans
      ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold w100696
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ :=
    w824545.1 (nsmul_mem ((w170456 T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ),
    smul_comm (N : ℝ)]⟩

end w595962

end
