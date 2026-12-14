import P.M43680
import P.M33718
import P.M34149

set_option autoImplicit false
noncomputable section
namespace w228282.w205746.I
open Matrix Complex w810138 w810138.w994896
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Matrix ι ι ℤ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ}

theorem proj (D : w194980 Ω χ J Θ) {f : (ι → ℂ) → ℂ} (hf : f ∈ v549765 Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (w684624 (((2 * E : ℕ) : ℤ) • m)) f = f) :
    ∃ (c : ℂ) (n : (ι → Fin (2 * E)) → ℤ) (y : (ι → Fin (2 * E)) → ι → ℤ), c ≠ 0 ∧
      c • Θ = ∑ μ, ex (n μ / (2 * (2 * E : ℕ))) • L Ω (((2 * E : ℕ) : ℂ)⁻¹ • w684624 (y μ)) f := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (w684624 m) with hM
  have w432643 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := w351397 Ω (w854902 m) (w854902 m')
    simp only [hM, LinearMap.smul_apply, map_smul, w539369 D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← w958366, add_halves, w158689]
    have h2 := D.w436866 m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let w199037 : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + w199037 m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + w199037 m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, w199037, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + w199037 m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.w871555, one_smul]
    rw [w432643, h1, ← w432643, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.w908020, w404298, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have w209814 : ∀ m, ψ (k ⬝ᵥ w199037 m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (w199037 m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := w871141 (-Ω) *ᵥ ((e : ℂ)⁻¹ • w684624 (lift k)) with hx
  have hψ : ∀ m, ψ (k ⬝ᵥ w199037 m) = ex (v407895 Ω (w684624 m) x) := fun m => by
    have : k ⬝ᵥ w199037 m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, w199037]
    rw [this, hx, D.form.v757872, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, w252276, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ v549765 Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (w993605 D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (w993605 D.form hGH x) fun m => by
    conv_rhs => rw [← w209814 m]
    simp only [hM, LinearMap.smul_apply, map_smul, w539369 D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (v407895 Ω (w684624 m) x) * ex (v407895 Ω x (w684624 m) / 2) = ex (v407895 Ω (w684624 m) x / 2) := by
      rw [← w958366]; congr 1; linear_combination (1 / 2) * D.form.v473848 x (w684624 m)
    linear_combination -this - ex (v407895 Ω (w684624 m) x) * ex (v407895 Ω x (w684624 m) / 2) * D.w524161 m
  have hc0 : c ≠ 0 := fun h => w570471 x hk (by rw [hc, h, zero_smul])
  have : ∀ μ, ∃ (n : ℤ) (y : ι → ℤ), L Ω x (ψ (k ⬝ᵥ μ) • M (lift μ) f) =
      ex (n / (2 * e)) • L Ω ((e : ℂ)⁻¹ • w684624 y) f := fun μ => by
    obtain ⟨p, hp⟩ := w351397 Ω (w854902 (lift μ)) (w851842 (-Ω) (w854902 (lift k)))
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, χ (lift μ) = ex (ε / 2) := (mul_self_eq_one_iff.1 (D.w524161 _)).elim
      (fun h => ⟨0, by rw [h, Int.cast_zero, zero_div, w994896.w287139]⟩) fun h => ⟨1, by
        rw [h, ← exp_pi_mul_I, ex]; congr 1; push_cast; ring⟩
    have h1 := hψ (lift μ)
    have h2 := D.form.v473848 x (w684624 (lift μ))
    rw [show v407895 Ω (w684624 (lift μ)) x = (e : ℂ)⁻¹ * p by rw [hx, mulVec_smul, w163786, hp]] at h1 h2
    rw [show w199037 (lift μ) = μ from funext fun i => by simp [w199037, lift]] at h1
    refine ⟨p + ε * e, (-Ω) *ᵥ lift k + (e : ℤ) • lift μ, ?_⟩
    rw [map_add, w959317, Int.cast_natCast, smul_add, inv_smul_smul₀ he0, ← w313727, ← mulVec_smul, ← hx]
    simp only [hM, LinearMap.smul_apply, map_smul, w539369 D.form, smul_smul, h1, hε, ← w958366,
      eq_neg_of_add_eq_zero_left h2]
    congr 2
    push_cast
    field_simp
    ring
  choose n y hy using this
  let q : (ι → Fin e) ≃ (ι → ZMod e) := Equiv.piCongrRight fun _ => (ZMod.finEquiv e).toEquiv
  exact ⟨c, n ∘ q, y ∘ q, hc0, by
    rw [← hc, map_sum, Finset.sum_congr rfl fun μ _ => hy μ, ← q.sum_comp]; rfl⟩

theorem v939934 (D₁ : w194980 Ω χ J Θ) (D₂ : w194980 Ω χ' J' w223361) {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (w513829 : w093127 A * J = J' * w093127 A) : ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι → ℤ,
    ∃ (n : (ι → Fin (2 * D)) → ℤ) (x : (ι → Fin (2 * D)) → ι → ℤ), ∀ y,
      s * L Ω ((M : ℂ)⁻¹ • w684624 c) w223361 ((D : ℂ)⁻¹ • w871141 A *ᵥ y) = ∑ m, ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)) *
        L Ω (((2 * D ^ 2 * M : ℕ) : ℂ)⁻¹ • w684624 (x m)) Θ y := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := w049528 hD hA
  obtain ⟨w674330, w399631⟩ := w011361 hF ha
  have w112085 : ((D : ℂ)⁻¹ • w871141 A) * w994896.v708981 J = w994896.v708981 J' * ((D : ℂ)⁻¹ • w871141 A) := by
    rw [smul_mul_assoc, mul_smul_comm, ← w779682, ← map_mul, ← map_mul, w513829]
  simp only [← smul_mulVec]
  rw [show -(w871141 Ω * ((D : ℂ)⁻¹ • w871141 A)ᵀ * w871141 Ω) = (D : ℂ)⁻¹ • w871141 (-(Ω * Aᵀ * Ω)) by simp [w425287]] at w674330 w399631
  generalize (D : ℂ)⁻¹ • w871141 A = a, -(Ω * Aᵀ * Ω) = B at *
  have hz : ∀ m, ((D : ℂ)⁻¹ • w871141 B) *ᵥ w684624 m = (D : ℂ)⁻¹ • w684624 (B *ᵥ m) := fun m => by rw [smul_mulVec, w313727]
  generalize (D : ℂ)⁻¹ • w871141 B = b at *
  have hb : bᵀ * w871141 Ω * b = w871141 Ω := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, w399631]
    simp
  obtain ⟨s, n, x, s0, e⟩ := proj D₂ (w870706 hb (by
    linear_combination (norm := noncomm_ring) w674330 * (w994896.v708981 J * b) - b * w112085 * b - b * w994896.v708981 J' * w399631) D₁.w499379)
    (fun h => D₁.ne (funext fun y => by simpa [w674330] using congrFun h (a *ᵥ y))) hD fun m => funext fun y => by
      rw [w284096 hb, hz, mulVec_smul, w959317, smul_smul, show (D : ℂ)⁻¹ * ((2 * D : ℕ) : ℤ) = 2 by
        push_cast; field_simp, two_smul, ← map_add, D₁.law, D₁.w871555, one_smul]
  refine ⟨s, s0, fun M hM c => ?_⟩
  have M0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  choose p hp using fun m => w351397 Ω (w854902 c) (w854902 (x m))
  refine ⟨fun m => 2 * D ^ 3 * M * (n m * M + p m), fun m => B *ᵥ ((2 * D : ℤ) • c + (M : ℤ) • x m), fun y => ?_⟩
  have := congrFun (congrArg (L Ω ((M : ℂ)⁻¹ • w684624 c)) e) (a *ᵥ y)
  simp only [map_smul, map_sum, w539369 hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w284096 hb, mulVec_mulVec, w674330,
    one_mulVec, w201544, w163786, hp, ← mul_assoc, ← w958366, mulVec_add, mulVec_smul, hz] at this
  refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 3
  · push_cast
    field_simp
  · simp only [mulVec_add, mulVec_smul, map_add, w959317, smul_add, smul_smul]
    push_cast
    congr 3 <;> field_simp

theorem w910294 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (i j) :
    (w236842 κ A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [w236842, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem w753776 (x y : ι × κ → ℂ) : v407895 (w236842 κ Ω) x y = ∑ j, v407895 Ω (fun i => x (i, j)) fun i => y (i, j) := by
  rw [v407895, show w871141 (w236842 κ Ω) = w236842 κ (w871141 Ω) from blockDiagonal_map _ _ (map_zero _), dotProduct,
    Fintype.sum_prod_type_right]
  simp only [w910294]
  rfl

theorem w419407 (c : ℂ) (x y : ι × κ → ℂ) :
    ex (c * v407895 (w236842 κ Ω) x y) = ∏ j, ex (c * v407895 Ω (fun i => x (i, j)) fun i => y (i, j)) := by
  simp only [ex, w753776, Finset.mul_sum, exp_sum]

theorem w284785 (x y : ι × κ → ℂ) : L (w236842 κ Ω) x (fun y => ∏ j, Θ fun i => y (i, j)) y =
    ∏ j, L Ω (fun i => x (i, j)) Θ fun i => y (i, j) := by
  simp only [w994896.v043278, div_eq_inv_mul, ← neg_mul_comm, w419407, Finset.prod_mul_distrib]
  rfl

theorem pow (D : w194980 Ω χ J Θ) : w194980 (w236842 κ Ω) (fun m => ∏ j, χ fun i => m (i, j)) (w236842 κ J)
    fun y => ∏ j, Θ fun i => y (i, j) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have sq : ∀ {R : Type} [CommRing R] {A : Matrix ι ι R}, A * A = -1 → w236842 κ A * w236842 κ A = -1 := fun h => by
    rw [w236842, ← blockDiagonal_mul, h, ← blockDiagonal_one, ← blockDiagonal_neg]; rfl
  have w648953 : ∀ v : ι × κ → ℂ, w994896.v708981 (w236842 κ J) *ᵥ v = I • v ↔ ∀ j, (w994896.v708981 J *ᵥ fun i => v (i, j)) = I • fun i => v (i, j) :=
    fun v => by
      rw [show w994896.v708981 (w236842 κ J) = w236842 κ (w994896.v708981 J) from blockDiagonal_map _ _ (map_zero _), funext_iff, Prod.forall,
        forall_comm]
      simp only [w910294, funext_iff, Pi.smul_apply]
  refine ⟨⟨by rw [w236842, blockDiagonal_transpose, ← blockDiagonal_neg, D.form.w313531]; rfl, sq D.form.sq⟩, sq D.sq, ?_,
    fun m => by simp only [← Finset.prod_mul_distrib, D.w524161, Finset.prod_const_one], ⟨?_, fun v w573381 y => ?_⟩,
    fun m => funext fun y => ?_, Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩,
    fun f hf hl => ?_⟩
  · rw [show w093127 (w236842 κ Ω) = w236842 κ (w093127 Ω) from blockDiagonal_map _ _ (map_zero _), w236842, w236842, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_zero]
    exact congrArg _ (funext fun _ => D.sp)
  · have := fun j : κ => D.w499379.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0
    simp only [add_zero] at this
    exact ⟨continuous_finsetProd _ fun j _ => (this j).1, fun p q =>
      Differentiable.fun_finsetProd fun j _ => (this j).2 p q⟩
  · simp only [div_eq_inv_mul, ← neg_mul_comm, w419407, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (D.w499379.2 _ ((w648953 v).1 w573381 j) fun i => y (i, j)).trans (by
      rw [neg_div, div_eq_inv_mul, ← neg_mul])
  · rw [w284785, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law fun i => m (i, j)) _
  have h1 : ∀ j (z : ι × κ → ℂ), ∃ c : ℂ, (fun y => f fun p => if p.2 = j then y p.1 else z p) = c • Θ := fun j z => by
    have o : ∀ v y : ι → ℂ, v407895 (w236842 κ Ω) (fun p => if p.2 = j then v p.1 else 0)
        (fun p => if p.2 = j then y p.1 else z p) = v407895 Ω v y := fun v y => by
      rw [w753776, Finset.sum_eq_single j (fun l _ h => by simp only [if_neg h]; exact w907494 _ _) (by simp)]
      simp
    have a : ∀ v y : ι → ℂ, (fun p : ι × κ => if p.2 = j then (y + v) p.1 else z p) =
        (fun p => if p.2 = j then y p.1 else z p) + fun p => if p.2 = j then v p.1 else 0 := fun v y =>
      funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
    refine D.uniq _ ⟨?_, fun v w573381 y => ?_⟩ fun m => w621164.2 fun y => ?_
    · convert hf.1.comp (LinearMap.pi fun p : ι × κ => if p.2 = j then LinearMap.proj p.1 else 0)
        (fun p => if p.2 = j then 0 else z p) using 3
      ext p
      simp only [Pi.add_apply, LinearMap.pi_apply]
      split_ifs <;> simp
    · simp only [a, ← o]
      refine hf.2 _ ((w648953 _).2 fun l => ?_) _
      by_cases h : l = j
      · simpa only [if_pos h] using w573381
      · simp only [if_neg h]
        exact (mulVec_zero _).trans (smul_zero _).symm
    · have := w621164.1 (hl fun p => if p.2 = j then m p.1 else 0) fun p => if p.2 = j then y p.1 else z p
      rw [show w684624 (fun p : ι × κ => if p.2 = j then m p.1 else 0) = fun p => if p.2 = j then w684624 m p.1 else 0 from
        funext fun p => by simp [w252276], o, ← a, Finset.prod_eq_single j (fun l _ h => by
          simp only [if_neg h]; exact D.w908020) (by simp)] at this
      simpa only [if_true] using this
  have h2 : ∀ (s : Finset κ) z, f z * Θ y₀ ^ s.card =
      (∏ j ∈ s, Θ fun i => z (i, j)) * f fun p => if p.2 ∈ s then y₀ p.1 else z p := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := h1 j fun p => if p.2 ∈ s then y₀ p.1 else z p
      have e1 : (f fun p => if p.2 ∈ s then y₀ p.1 else z p) = c * Θ fun i => z (i, j) :=
        (congrArg f (funext fun p => by
          by_cases h : p.2 = j
          · subst h; simp [hj]
          · simp [h])).trans (congrFun hc _)
      have e2 : (f fun p => if p.2 ∈ insert j s then y₀ p.1 else z p) = c * Θ y₀ :=
        (congrArg f (funext fun p => by by_cases h : p.2 = j <;> simp [h])).trans (congrFun hc _)
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ, ← mul_assoc, ih, e1, e2]
      ring
  exact ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card κ, funext fun z => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy), mul_comm _ (∏ _, _)]
    simpa using h2 Finset.univ z⟩

theorem w911380 {g : ℕ} (τ : w300491 g) (N : ℕ) (a : w613553 g → ℤ) (y : w613553 g → ℝ) :
    w230523.w062698 (-Matrix.J (Fin g) ℤ) (w230523.v099498 N a) (w645496.w309952 τ) y =
      L (Matrix.J (Fin g) ℤ) ((N : ℂ)⁻¹ • w684624 a) (w864701 τ) (v054026 y) := by
  rw [w230523.w062698, w994896.v043278, w645496.w410411, show (N : ℂ)⁻¹ • w684624 a = v054026 (w230523.v099498 N a) from funext fun i => by
    simp [v054026, w230523.v099498, w252276, div_eq_inv_mul], show v054026 (y + w230523.v099498 N a) = v054026 y + v054026 (w230523.v099498 N a) from
      funext fun i => ofReal_add _ _, w230523.w221971, ex]
  generalize Matrix.J (Fin g) ℤ = E
  congr 3
  simp [w230523.v407895, v407895, dotProduct, mulVec, v054026, w899086, -Fintype.sum_sum_type]

theorem w520216 (A : Matrix ι ι ℤ) (D : ℕ) (y : ι → ℝ) :
    v054026 ((D : ℝ)⁻¹ • w230523.w343542 (w230523.w277309 A) *ᵥ y) = (D : ℂ)⁻¹ • w871141 A *ᵥ v054026 y := funext fun i => by
  simp [v054026, w230523.w343542, w230523.w277309, mulVec, dotProduct, w899086]

theorem w983981 (l1 : v804937) : w524528 := by
  have q : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ), w230523.w343542 (w230523.w277309 A) = w093127 A := fun A =>
    Matrix.ext fun i j => Rat.cast_intCast _
  refine ⟨fun g A D hD hA τ hτ τ' hτ' w513829 => ?_, fun g τ hτ κ _ _ A D ⟨hD, hA, w513829⟩ => ?_⟩
  · obtain ⟨s, s0, H⟩ := v939934 (w335355 l1 hτ) (w335355 l1 hτ') hD hA (q A ▸ w513829)
    obtain ⟨n, x, e⟩ := H 1 one_pos 0
    refine ⟨s, n, x, s0, fun y => ?_⟩
    have := e (v054026 y)
    rw [map_zero, smul_zero, w404298, ← w520216, ← w645496.w410411, mul_one] at this
    refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [w911380, w228282.w221971, ex]
    congr 4
    push_cast
    ring
  · have n : ∀ {R : Type} [CommRing R] (X : v460876 g R), w236842 κ (-X) = -w236842 κ X := fun X => blockDiagonal_neg fun _ => X
    replace w513829 : w236842 κ (-w040329 τ) * _ = _ * w236842 κ (-w040329 τ) := w513829
    rw [n, mul_neg, neg_mul, smul_neg, neg_inj] at hA
    rw [n, mul_neg, neg_mul, neg_inj, q] at w513829
    obtain ⟨s, s0, H⟩ := v939934 (pow (w335355 l1 hτ)) (pow (w335355 l1 hτ)) hD hA w513829.symm
    refine ⟨s, s0, fun M hM c => ?_⟩
    obtain ⟨n, x, e⟩ := H M hM c
    refine ⟨fun m => ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)), x, fun m => by
      rw [← zpow_natCast, ← w228187, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by positivity)),
        w158689], fun y => ?_⟩
    have := e (v054026 y)
    simp only [← w520216, w284785] at this
    simp only [w911380]
    exact this

end w228282.w205746.I
