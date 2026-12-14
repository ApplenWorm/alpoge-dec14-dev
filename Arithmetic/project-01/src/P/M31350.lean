import P.M42459
import P.M79215
set_option autoImplicit false

noncomputable section
namespace w249175.P.v463352
open Matrix Filter Topology
open w239205.T (w292459 v229546)
variable {g : ℕ} {ι G : Type} [Fintype ι] [AddCommGroup G] {Λ : AddSubgroup (Fin g → ℂ)}

omit [Fintype ι] in
theorem v870094 (k : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {A B : (Fin g → ℂ) → ι → ℂ} (dA : Differentiable ℂ A) (w187344 : Differentiable ℂ B) (n : ∀ z, B z ≠ 0)
    (t : ∀ z (m : ℕ), m ≠ 0 → m • z ∈ Λ → ∃ c : ℂ, A z = c • B z)
    (p : ∀ l ∈ Λ, ∀ z, ∃ χ χ' β : ℂ, ‖χ‖ = 1 ∧ ‖χ'‖ = 1 ∧ A (z + l) = (χ * β) • A z ∧ B (z + l) = (χ' * β) • B z) : ∃ c : ℂ, ∀ z, A z = c • B z := by
  obtain ⟨⟨C, c1, c2⟩, de⟩ := w851393.w502884 k
  have a := differentiable_pi.1 dA
  have b := differentiable_pi.1 w187344
  have m768693 : ∀ i j z, A z i * B z j = A z j * B z i := fun i j => congrFun (Continuous.ext_on de ((a i).continuous.mul (b j).continuous)
    ((a j).continuous.mul (b i).continuous) fun z ⟨m, m0, h⟩ => by
      obtain ⟨c, e⟩ := t z m m0 h
      simp only [e, Pi.smul_apply, smul_eq_mul]
      ring)
  choose j hj using fun z => Function.ne_iff.1 (n z)
  obtain ⟨c, e⟩ : ∃ c : (Fin g → ℂ) → ℂ, ∀ z i, A z i = c z * B z i :=
    ⟨fun z => A z (j z) / B z (j z), fun z i => by rw [div_mul_eq_mul_div, eq_div_iff (hj z), m768693]⟩
  have w685942 : Differentiable ℂ c := fun z => (((a (j z)) z).mul (((b (j z)) z).inv (hj z))).congr_of_eventuallyEq
    (((b (j z)).continuous.continuousAt.eventually_ne (hj z)).mono fun y o => ((mul_inv_eq_iff_eq_mul₀ o).2 (e y _)).symm)
  have pc : ∀ l ∈ Λ, ∀ z, ‖c (z + l)‖ = ‖c z‖ := fun l m z => by
    obtain ⟨χ, χ', β, h1, h2, h3, h4⟩ := p l m z
    have w564077 : β ≠ 0 := fun o => n (z + l) (by rw [h4, o, mul_zero, zero_smul])
    have h5 := e (z + l) (j z)
    rw [h3, h4, Pi.smul_apply, Pi.smul_apply, e z, smul_eq_mul, smul_eq_mul] at h5
    have w911673 : c (z + l) * χ' = c z * χ := mul_right_cancel₀ (mul_ne_zero w564077 (hj z)) (by linear_combination -h5)
    simpa [h1, h2] using congrArg norm w911673
  obtain ⟨K, hK⟩ := c1.exists_bound_of_continuousOn w685942.continuous.continuousOn
  have w236842 : Bornology.IsBounded (Set.range c) := isBounded_iff_forall_norm_le.2 ⟨K, by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, m, o⟩ := c2 z
    rw [← add_sub_cancel w z, pc _ o]
    exact hK w m⟩
  exact ⟨c 0, fun z => funext fun i => (e z i).trans (by rw [w685942.apply_eq_apply_of_bounded w236842 z 0]; rfl)⟩

theorem v481252 {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι k) (y : ι → k) : M.map e *ᵥ (e ∘ y) = e ∘ (M *ᵥ y) :=
  funext fun i => (RingHom.map_mulVec e M y i).symm

omit [Fintype ι] in
theorem w942729 {k : Type} [Field k] (e : k →+* ℂ) (c : k) (y : ι → k) : e ∘ (c • y) = e c • (e ∘ y) := funext fun i => map_mul e c (y i)

theorem w293545 (M : Matrix ι ι ℂ) {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => M *ᵥ f z :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).differentiable.comp h

theorem w237499 {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι ℂ) {w : ℂ} (h : w ≠ 0) : ∃ (r : ℂ → k) (N : Matrix ι ι k), r w = 1 ∧
    ∀ (x y : ι → k) (c : ℂ), M *ᵥ (e ∘ x) = c • (e ∘ y) → N *ᵥ x = r c • y := by
  let _ := e.toAlgebra
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one k h
  have q : ∀ (a : ℂ) (b : k), r (a * e b) = r a * b := fun a b => by
    rw [mul_comm, mul_comm (r a)]
    exact r.map_smul b a
  refine ⟨r, M.map r, hr, fun x y c o => funext fun i => ?_⟩
  simpa only [mulVec, dotProduct, map_sum, Function.comp_apply, q, Pi.smul_apply, smul_eq_mul, map_apply] using congrArg r (congrFun o i)

variable {e : Q →+* ℂ} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → ι → ℂ} {x : G → ι → Q}

theorem w344779 (b : Base Λ u) (w589363 : w292459 Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) (J : Matrix ι ι Q)
    (w630743 : ∀ a, w478944 (x (-a)) (J *ᵥ x a)) (w367541 : ∀ a, 2 • a = 0 → J *ᵥ x a = x a) :
    ∀ l ∈ Λ, ∀ z, ϑ (z + l) = Complex.exp (Real.pi * (v229546 H z l + v229546 H l l / 2)) • ϑ z := by
  obtain ⟨c, h⟩ := v870094 b.w502884.2 (w293545 (J.map e) w589363.diff) (B := fun z => ϑ (-z)) (w589363.diff.comp differentiable_id.neg) (fun z => n _) (fun z m m0 o => by
    obtain ⟨a, p⟩ := b.tor z m m0 o
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v (-z) (-a) (neg_mem p)
    obtain ⟨w915672, -, w694113⟩ := w630743 a
    rw [w694113, w942729, smul_smul] at e2
    have c0 : c2 * e w915672 ≠ 0 := fun o => n (-z) (by rw [e2, o, zero_smul])
    exact ⟨c1 / (c2 * e w915672), by rw [e1, e2, mulVec_smul, v481252, smul_smul, div_mul_cancel₀ _ c0]⟩) fun l m z => by
      obtain ⟨χ, h1, h2⟩ := w589363.w443008 l m
      obtain ⟨χ', h3, h4⟩ := w589363.w443008 (-l) (neg_mem m)
      refine ⟨χ, χ', _, h1, h3, by rw [h2, mulVec_smul], ?_⟩
      rw [neg_add, h4]
      simp [v229546, mulVec_neg]
  have f : ∀ z, 2 • z ∈ Λ → ϑ z = c • ϑ (-z) := fun z o => by
    obtain ⟨a, p⟩ := b.tor z 2 two_ne_zero o
    obtain ⟨c1, e1⟩ := v z a p
    have q := sub_mem (nsmul_mem p 2) ((b.ker.1 _).2 o)
    rw [Prod.smul_mk, Prod.mk_sub_mk, sub_self, sub_zero] at q
    rw [← h, e1, mulVec_smul, v481252, w367541 a (b.ker.2 _ q)]
  have c1 : (1 : ℂ) = c := smul_left_injective ℂ (n 0) (by simpa using f 0 (by simp))
  intro l m z
  obtain ⟨χ, -, h2⟩ := w589363.w443008 l m
  obtain ⟨w, rfl⟩ : ∃ w, l = w + w := ⟨(1 / 2 : ℂ) • l, by rw [← add_smul, add_halves, one_smul]⟩
  have h3 := h2 (-w)
  have h4 : v229546 H (-w) (w + w) + v229546 H (w + w) (w + w) / 2 = 0 := by
    simp only [v229546, mulVec_neg, mulVec_add, dotProduct_neg, dotProduct_add]
    ring
  rw [h4, mul_zero, Complex.exp_zero, mul_one, neg_add_cancel_left, f w (by rwa [two_nsmul])] at h3
  rw [h2, ← smul_left_injective ℂ (n _) h3, ← c1, one_mul]

theorem v957874 (b : Base Λ u) (w589363 : w292459 Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) {B : (Fin g → ℂ) → ι → ℂ} {y : G → ι → Q}
    (w187344 : Differentiable ℂ B) (n' : ∀ z, B z ≠ 0) (v' : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, B z = c • (e ∘ y a)) (M : Matrix ι ι ℂ) (h : ∀ z, B z = M *ᵥ ϑ z) :
    ∃ N : Matrix ι ι Q, ∀ a, w478944 (y a) (N *ᵥ x a) := by
  have k : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ M *ᵥ (e ∘ x a) = κ • (e ∘ y a) := fun a => by
    obtain ⟨z, p⟩ := b.w069986 a
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v' z a p
    have w802905 : c1 ≠ 0 := fun o => n z (by rw [e1, o, zero_smul])
    have w538570 : c2 ≠ 0 := fun o => n' z (by rw [e2, o, zero_smul])
    exact ⟨c1⁻¹ * c2, mul_ne_zero (inv_ne_zero w802905) w538570, by rw [mul_smul, ← e2, h, e1, mulVec_smul, inv_smul_smul₀ w802905]⟩
  choose κ w269957 hκ using k
  obtain ⟨r, N, r1, r2⟩ := w237499 e M (w269957 0)
  have q : ∀ z a, (z, a) ∈ u → N.map e *ᵥ ϑ z = (e (r (κ a)) / κ a) • B z := fun z a p => by
    obtain ⟨c1, e1⟩ := v z a p
    rw [h, e1, mulVec_smul, mulVec_smul, v481252, r2 _ _ _ (hκ a), w942729, hκ, smul_comm _ c1, smul_smul _ (κ a), div_mul_cancel₀ _ (w269957 a)]
  obtain ⟨c, hc⟩ := v870094 b.w502884.2 (w293545 (N.map e) w589363.diff) w187344 n' (fun z m m0 o => (b.tor z m m0 o).elim fun a p => ⟨_, q z a p⟩) fun l m z => by
    obtain ⟨χ, h1, h2⟩ := w589363.w443008 l m
    exact ⟨χ, χ, _, h1, h1, by rw [h2, mulVec_smul], by rw [h, h, h2, mulVec_smul]⟩
  have w : ∀ a, e (r (κ a)) / κ a = c := fun a => (b.w069986 a).elim fun z p => smul_left_injective ℂ (n' z) ((q z a p).symm.trans (hc z))
  refine ⟨N, fun a => ?_⟩
  have o : r (κ a) ≠ 0 := fun o => by
    have := (w 0).trans (w a).symm
    rw [r1, o, map_one, map_zero, zero_div] at this
    exact one_div_ne_zero (w269957 0) this
  exact ⟨(r (κ a))⁻¹, inv_ne_zero o, by rw [r2 _ _ _ (hκ a), inv_smul_smul₀ o]⟩

theorem w676138 {g' : ℕ} (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z y : Fin g → ℂ) : v229546 (Nᴴ * H * N) z y = v229546 H (N *ᵥ z) (N *ᵥ y) := by
  rw [v229546, v229546, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem w301269 {g' : ℕ} (N : Matrix (Fin g') (Fin g) ℂ) {f : (Fin g' → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => f (N *ᵥ z) :=
  h.comp (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable

theorem w118672 {g' : ℕ} {Λ' : AddSubgroup (Fin g' → ℂ)} {u' : AddSubgroup ((Fin g' → ℂ) × G)} (b : Base Λ' u') {z : Fin g' → ℂ} {a a' : G} (p : (z, a) ∈ u')
    (q : (z, a') ∈ u') : a = a' :=
  sub_eq_zero.1 (b.ker.2 _ (by simpa using sub_mem p q))

theorem w855216 {h h' : G → ℝ} (Γ : AddSubgroup G) (o : ∀ a ∈ Γ, h a = h' a) : ∀ a ∈ Γ, w626589 h a = w626589 h' a := fun a m => by
  simp only [w626589, o _ (nsmul_mem m _)]

end w249175.P.v463352
