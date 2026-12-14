import P.M98444

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w738394
open Matrix Complex w581521 w581521.L w175273.S w892357
open w810138 (w613553 v460876 w300491 w238469 w805591 w073643)
open w228282 (v602622 w601501 w772616 w599178 w819929 w867821 w907858 w781981 w694113 v708981)
variable {n g r k : ℕ} {D : w194980 n} {μ₀ μ x y s s' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)

section
variable {q d : ℕ} (ε : Fin r → Fin q)
def v345744 : (Fin q → w295602 n ℂ) →ₗ[ℂ] w613553 g → ℂ where
  toFun x i := ∑ j, w373212 e (x (ε j)) (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j)))
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum]
theorem w516381 {x : Fin q → w295602 n ℂ} {v : Fin q → w772616 g r ℂ} {S : Fin q → w599178 r ℂ}
    (h : ∀ t, w373212 e (x t) = v602622 0 0 (v t) (S t)) {κ : Type} (A : Matrix κ (w613553 g) ℂ) (i : κ) :
    (A *ᵥ v345744 e ε x) i = ∑ j, (A * v (ε j)) i j := by
  simp only [v345744, LinearMap.coe_mk, AddHom.coe_mk, h, w974510, mulVec, dotProduct, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem w366875 (h : Function.Injective ε) : ∃ w145145 : w295602 g ℂ →ₗ[ℂ] Fin q → w295602 n ℂ, ∀ b, (∀ t, w145145 b t ∈ G D ℂ 1) ∧
    v345744 e ε (w145145 b) = fromRows (1 : w300491 g) (0 : w300491 g) *ᵥ b := by
  choose v w573381 ev using fun i : Fin g => e.col.surjOn (Set.mem_univ (Pi.single (.inl i) 1))
  refine ⟨Fintype.linearCombination ℂ fun i => Function.extend ε (fun j => v508012 ℂ (v i j)) 0, fun b => ⟨fun t => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases c : ∃ j, ε j = t
    · obtain ⟨j, rfl⟩ := c
      rw [h.extend_apply]; exact w498036 (Rat.castHom ℂ) (w573381 i j)
    · rw [Function.extend_apply' _ _ _ c]; exact zero_mem _
  have : ∀ i, v345744 e ε (Function.extend ε (fun j => v508012 ℂ (v i j)) 0) = Pi.single (.inl i) 1 := fun i => funext fun k => by
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (ev i) k)
    simp only [v345744, LinearMap.coe_mk, AddHom.coe_mk, h.extend_apply, w866457, w246276, map_apply]
    rw [← Rat.cast_sum, this, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rw [Fintype.linearCombination_apply, map_sum]
  ext (k | k) <;> simp [this, Pi.single_apply]
theorem w872357 (M : w819929) : ∃ lam : w300491 (g + r) →ₗ[ℂ] G D ℂ 2, ∀ T (s : G D ℂ 2), lam (Y e T s) = s := by
  let w582664 : w300491 (g + r) →ₗ[ℂ] w599178 r ℂ :=
    { toFun X := X.submatrix (Fin.natAdd g) (Fin.natAdd g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : ∀ s : G D ℂ 2, ∃ S, w373212 e s = v602622 0 0 0 S ∧ ∀ T, w582664 (Y e T s) = S := fun s => (v113116 e M s.2).imp fun S h =>
    ⟨h, fun T => Matrix.ext fun i j => by rw [← w064359 S T, w800080, h]; rfl⟩
  obtain ⟨l, h⟩ := (w582664 ∘ₗ Y e 0 ∘ₗ (G D ℂ 2).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun s z => by
    obtain ⟨S, a, b⟩ := this s
    exact Subtype.ext (w933500 e (by rw [a, ← b 0, show w582664 (Y e 0 s) = 0 from z, w140001]) (w509841 e s.2)))
  refine ⟨l ∘ₗ w582664, fun T s => ?_⟩
  obtain ⟨S, -, b⟩ := this s
  rw [LinearMap.comp_apply, b, ← b 0]; exact LinearMap.congr_fun h s
abbrev w276576 (D : w194980 n) (g q d : ℕ) := (Fin q → w295602 d ℂ) × w295602 g ℂ × (Fin q → G D ℂ 2)
def w768082 (lam : w300491 (g + r) →ₗ[ℂ] G D ℂ 2) (K : Matrix (Fin d) (Fin n) ℂ) (T : w300491 (g + r)) : (Fin q → w295602 n ℂ) →ₗ[ℂ] w276576 D g q d where
  toFun x := (v879687 q K x, fun i => ∑ j, Y e T (x (ε j)) (Fin.castAdd r i) (Fin.natAdd g j), fun t => lam (Y e T (x t)))
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t x := by ext <;> simp [Finset.mul_sum]
def v000035 (C₁ : Matrix (Fin n) (Fin d) ℂ) (w145145 : w295602 g ℂ →ₗ[ℂ] Fin q → w295602 n ℂ) : w276576 D g q d →ₗ[ℂ] Fin q → w295602 n ℂ where
  toFun p t := C₁ *ᵥ p.1 t + (w145145 p.2.1 t + p.2.2 t)
  map_add' x y := by ext; simp [mulVec_add]; ring
  map_smul' t x := by ext; simp [mulVec_smul]; ring
variable (M : w819929) {lam : w300491 (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
include M hl
theorem w832651 {w145145 : w295602 g ℂ →ₗ[ℂ] Fin q → w295602 n ℂ} (hm : ∀ b, (∀ t, w145145 b t ∈ G D ℂ 1) ∧
      v345744 e ε (w145145 b) = fromRows (1 : w300491 g) (0 : w300491 g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : w300491 (g + r)) {Γ : w427199 n ℂ} {δ : w427199 B.D.n ℂ} {γ : v460876 g ℂ} {b₀ : w772616 g r ℂ} (ha : w246276 ℂ e.α * Γ = δ * w246276 ℂ e.α)
    (hr : ∀ x v S, w373212 e x = v602622 0 0 v S → w373212 e (Γ *ᵥ x) = v602622 0 0 (γ * v) (S + w601501 b₀ (γ * v))) :
    LinearMap.det (w768082 e ε lam (K * w246276 ℂ e.α) T ∘ₗ v879687 q Γ ∘ₗ v000035 C₁ w145145) =
      (K * δ * (w246276 ℂ e.α * C₁)).det ^ q * (w805591 (w228282.v918804 T) * γ * fromRows (1 : w300491 g) (0 : w300491 g)).det := by
  rw [w246133 _ (v879687 q (K * δ * (w246276 ℂ e.α * C₁))), w472009, w246133 _ (toLin' (w805591 (w228282.v918804 T) * γ * fromRows (1 : w300491 g) (0 : w300491 g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (w295602 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (w145145 0 t + c t)))) = c t
    obtain ⟨S, h⟩ := v113116 e M (c t).2
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, w800080, hr _ _ _ h, ← hl T (c t), w800080, h]
    simp [w601501]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (w145145 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S w573381 using fun t => v321794 e M ((hm b).1 t)
    choose S' hS using fun t => v113116 e M (c t).2
    rw [← mulVec_mulVec, ← (hm b).2, w516381 e ε w573381]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, w800080, hr _ (v (ε j)) (S (ε j) + S' (ε j)) (by rw [map_add, w573381, hS, w947368 _ _ _ _ M]; simp), w354410,
      Matrix.mul_assoc]
  · refine fun x y => funext fun t => ?_
    change (K * w246276 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (w145145 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, w509841 e ((hm _).1 _), w509841 e (y.2 t).2, mulVec_zero, add_zero]
theorem w133528 (w882884 : w781981) (l1 : w810138.v804937) (hc : Lie.w725101) (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D) (hs : ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r))
    {F : w196953 D μ₀} (f : w012146 D μ₀ μ F) {w664428 : w581521.w196953 B.D.L B.D.y₀} (f' : w581521.w012146 B.D.L B.D.y₀ (e.σ μ).2 w664428) (x : Fin q → w295602 n ℂ) :
    w768082 e ε lam ((of w664428)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α) (e.σ μ).1 x = 0 ↔ v879687 q (of F)ᵀ x = 0 := by
  have h := f.1
  have z0 : ∀ z : Fin q → w295602 n ℂ, w768082 e ε lam ((of w664428)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α) (e.σ μ).1 (fun t => (ad D.L ℂ μ + 1) *ᵥ z t) = 0 :=
    fun z => by
      simp only [w768082, LinearMap.coe_mk, AddHom.coe_mk, w726020 e w882884 h, map_zero]
      exact Prod.mk_eq_zero.2 ⟨funext fun t => by rw [w112458, mulVec_mulVec, w443470 e h f', zero_mulVec]; rfl,
        Prod.mk_eq_zero.2 ⟨funext fun i => by simp, rfl⟩⟩
  refine ⟨fun N => funext fun t => (w543323 (x := x t) w109143 h₀ f).2 ?_, fun N => ?_⟩
  swap
  · choose z a using fun t => (w543323 (x := x t) w109143 h₀ f).1 (congrFun N t)
    exact (congrArg _ (funext a).symm).trans (z0 z)
  choose x' z a b using fun t => split e w882884 h (x t)
  rw [show x = x' + fun t => (ad D.L ℂ μ + 1) *ᵥ z t from funext b, map_add, z0, add_zero] at N
  suffices x' t = 0 from ⟨z t, by rw [b t, this, zero_add]⟩
  have p : ∀ t, x' t = w047994 D ℂ *ᵥ x' t + w260135 D ℂ *ᵥ x' t := fun t => by
    conv_lhs => rw [← v989340 (D := D) (x' t), v918797 e (a t) (w778277 e h f' hc (a t) (congrFun (congrArg Prod.fst N) t)), zero_add]
  choose v S w573381 using fun t => v321794 e M (v881710 (x' t))
  choose S' hS using fun t => v113116 e M (w066881 (x' t))
  have hx : ∀ t, w373212 e (x' t) = v602622 0 0 (v t) (S t + S' t) := fun t => by rw [p t, map_add, w573381, hS, w947368 _ _ _ _ M]; simp
  have w321856 : ∀ t, v708981 (w810138.w040329 (w228282.v918804 (e.σ μ).1)) * v t = -I • v t := fun t => Matrix.ext fun i j => by
    have := w626879 e h (x' t)
    rw [(w882884 g r _ (w273317 e h).1).2.2.1, a, map_neg, hx, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (w516401 e l1 h) w728920] at this
    replace this := congrFun (congrFun this (w694113 g r (.inl i))) (w694113 g r (.inr (.inr j)))
    rw [w974510, Matrix.smul_apply, Matrix.neg_apply, w974510] at this
    simp at this ⊢
    linear_combination this
  have c0 : v345744 e ε (fun t => w047994 D ℂ *ᵥ x' t) = 0 := by
    refine w812288 (X := v708981 (w810138.w040329 (w228282.v918804 (e.σ μ).1))) (T := w228282.v918804 (e.σ μ).1) ((((l1 g).1 _ (w273317 e h).1.2).2.2.2.2 _).2 rfl)
      (funext fun i => ?_) (funext fun i => ?_)
    · rw [w516381 e ε w573381, ← one_mulVec (v345744 _ _ _), Pi.smul_apply, w516381 e ε w573381]
      simp [w321856, Finset.mul_sum]
    · rw [w516381 e ε w573381]
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [w800080, hx, w354410]) (congrFun (congrArg (·.2.1) N) i)
  have p1 : w047994 D ℂ *ᵥ x' t = 0 := by
    obtain ⟨j, rfl⟩ | c := hs t
    · have o := e.col.injOn
      refine w967535 fun φ => congrFun (@o (fun j => φ ∘ (w047994 D ℂ *ᵥ x' (ε j)))
        (fun j => by beta_reduce; rw [← w250084, w783970]; exact v881710 _) 0 (fun _ => zero_mem (G D ℚ 1)) (funext fun i => ?_)) j
      have := congrArg φ (congrFun c0 i)
      simp only [← w865924, map_apply, ← map_sum]
      simpa [v345744] using this
    · exact w933500 e (by rw [w573381, show v t = 0 from Matrix.ext fun _ j => isEmptyElim j,
        show S t = 0 from  Matrix.ext fun _ j => isEmptyElim j, w140001]) (w509841 e (v881710 _))
  exact congrArg Subtype.val ((hl _ ⟨x' t, by rw [p t, p1, zero_add]; exact w066881 _⟩).symm.trans (congrFun (congrArg (·.2.2) N) t))
end
theorem w277309 {a b : Type} (A : Matrix a b ℤ) : w246276 ℂ (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w405555 (τ : w300491 g) (v : w772616 g r ℝ) (s : w300491 r) : w228282.v918804 (w228282.v749107 τ v s) = τ := by ext; simp [w228282.v918804, w228282.v749107]
theorem w476037 {m : ℕ} (δ : w473129 m) (y : w295602 m ℝ) : v337716 (v089970 δ y) = w656176 ℂ δ *ᵥ v337716 y :=
  (w801708 _ _).trans (congrArg (· *ᵥ v337716 y) (Matrix.ext fun _ _ => ofReal_intCast _))
theorem w754151 (M2 : w867821) (w654583 : w907858) (w882884 : w781981) (w079641 : w810138.v972529) {γ : w473129 n} {β : w810138.w467740 (g + r)} {δ : w473129 B.D.n} (w530770 : w228282.w419489 β)
    (hδ : w581521.w323984 B.D.L B.D.y₀ δ) (ha : e.α * w656176 ℚ γ = w656176 ℚ δ * e.α)
    (hr : ∀ x, e.ρ (w656176 ℚ γ *ᵥ x) * w810138.v886128 β.1 = w810138.v886128 β.1 * e.ρ x) (h : μ ∈ v202846 D μ₀) :
    e.σ (w656176 ℂ γ *ᵥ μ) = v481252 β δ (e.σ μ) ∧ w246276 ℂ e.α * w656176 ℂ γ = w656176 ℂ δ * w246276 ℂ e.α ∧ ∃ (γ₀ : v460876 g ℂ) (b₀ : w772616 g r ℂ),
      (∀ x v S, w373212 e x = v602622 0 0 v S → w373212 e (w656176 ℂ γ *ᵥ x) = v602622 0 0 (γ₀ * v) (S + w601501 b₀ (γ₀ * v))) ∧
      (w805591 (w228282.v918804 (w810138.v089970 β.1 (e.σ μ).1)) * γ₀ * fromRows (1 : w300491 g) (0 : w300491 g)).det * (w810138.den β.1 (e.σ μ).1).det = 1 := by
  replace ha : w246276 ℂ e.α * w656176 ℂ γ = w656176 ℂ δ * w246276 ℂ e.α := by rw [w656176, w656176, ← w277309, ← w277309 δ.1, ← w675402, ← w675402]; exact congrArg _ ha
  replace hr : ∀ x, w373212 e (w656176 ℂ γ *ᵥ x) * β.1.map Int.cast = β.1.map Int.cast * w373212 e x := fun x => w577332 fun φ => by
    rw [w656176, ← w277309, ← w277309 β.1, w565251, w222755, w865924, w865924, w783970]; exact hr _
  obtain ⟨w382937, my, -, w674759⟩ := w273317 e h
  obtain ⟨w837989, γ₀, -, -, pu, -⟩ := (M2 g r).2.2.1 β w530770
  have u := SymplecticGroup.symplectic_det (w948822 β)
  obtain ⟨m1, w066881, -⟩ := (w882884 g r _ w382937).2.2.2 _ w837989
  rw [← (w079641 _).1] at m1 w066881
  refine ⟨((e.pt _ (v481252 β δ (e.σ μ))).2 ⟨⟨m1, hδ.2.subset ⟨_, my, rfl⟩⟩, ?_, w066881.trans ?_⟩).2.symm, ha, ?_⟩
  · change v337716 (v089970 δ _) = I • w246276 ℂ e.α *ᵥ _
    rw [w476037, ((e.pt μ _).1 ⟨h, rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ha]; rfl
  · rw [show w228282.toC (w810138.v886128 β.1) = _ from w277309 β.1, w674759, mul_smul_comm, ← hr, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ u]; rfl
  obtain ⟨γ', s', b, c, -, eg⟩ := (((M2 g r).1 ℂ).1 _).1 ⟨w948822 β, fun j => funext fun i => by
    have := congrFun (w530770 j) i
    simp [w228282.low, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp⟩
  obtain ⟨p1, -, p2⟩ := ((M2 g r).1 ℂ).2.2 γ' s' b c
  obtain ⟨w924436, sq, w810407, w729349, w419095, eq⟩ := (((M2 g r).1 ℚ).1 _).1 w837989
  obtain rfl : w810138.v886128 γ₀.1 = w924436 := by rw [← (((M2 g r).1 ℚ).2.2 w924436 sq w810407 w729349).1, ← eq, pu]; rfl
  obtain rfl : γ₀.1.map Int.cast = γ' := by rw [← p1, ← eg, pu]; rfl
  have ta : w228282.v918804 (w810138.v089970 β.1 (e.σ μ).1) = w810138.v089970 γ₀.1 (w228282.v918804 (e.σ μ).1) := by
    conv_lhs => rw [(w079641 _).1, eq, ← ((w654583 g r).1 _ w382937).1,
      ((w654583 g r).2.1 (w228282.v918804 _) w382937.2 _ _ ((w654583 g r).1 _ w382937).2.1).2.2.2.2 _ sq w810407 w729349 w419095, w405555, ← (w079641 _).1]
  refine ⟨γ₀.1.map Int.cast, b, fun x v S k => ((isUnit_iff_isUnit_det _).2 u).mul_right_cancel ?_, ?_⟩
  · rw [hr, k, eg, p2 0 0 v S w728920]; simp [w601501]
  · rw [(w654583 g r).2.2.1 β w530770, ← pu, ta]
    exact w603337 γ₀ (((w079641 g).2.1 γ₀).2 _ w382937.2).1 w382937.2.1 (ta ▸ m1.2.1)
def w161593 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := s.eval fun p => F p.1 p.2
theorem w018580 (w064955 : w819929) (M2 : w867821) (w654583 : w907858) (w882884 : w781981) (l1 : w810138.v804937) (w079641 : w810138.v972529) (hc : Lie.w725101) (w405855 : v568754.w640954) (w109143 : w781405)
    (h₀ : μ₀ ∈ w715738 D) : ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (w293545 D μ₀)) ℂ), 0 < q ∧
      (∀ (F : Matrix (Fin n) _ ℂ) (u : w427199 (w293545 D μ₀) ℂ), w161593 s (F * u) = u.det ^ q * w161593 s F) ∧ ∀ μ F, w012146 D μ₀ μ F → w161593 s (of F) ≠ 0 ∧
        ∀ (γ : w473129 n) (β : w810138.w467740 (g + r)) (δ : w473129 B.D.n), w228282.w419489 β → w581521.w323984 B.D.L B.D.y₀ δ → e.α * w656176 ℚ γ = w656176 ℚ δ * e.α →
          (∀ x, e.ρ (w656176 ℚ γ *ᵥ x) * w810138.v886128 β.1 = w810138.v886128 β.1 * e.ρ x) → ∀ μ' ∈ v202846 D μ₀, μ = w656176 ℂ γ *ᵥ μ' →
            e.σ μ = v481252 β δ (e.σ μ') ∧ w161593 s ((w656176 ℂ γ)ᵀ * of F) * (w810138.den β.1 (e.σ μ').1).det *
              B.D.w825404 (w656176 ℂ δ) (e.σ μ').2 ^ q = w161593 s (of F) := by
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), 0 < q ∧ Function.Injective ε ∧ ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, one_pos, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, r.succ_pos, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, _, -, -, ⟨C, hC⟩, fr⟩ := w405855 B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := w667952 e
  obtain ⟨w145145, hm⟩ := w366875 e ε hε
  obtain ⟨lam, hl⟩ := w872357 e w064955
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (w581521.w293545 B.D.L B.D.y₀)) ℂ) (δ δ' : w427199 B.D.n ℂ), δᵀ * w825663 B.D.L ℂ * δ = w825663 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * w825663 B.D.L ℂ * δ * (w246276 ℂ e.α * (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : w825663 B.D.L ℂ * δ = δ'ᵀ * w825663 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (w246276 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (w084195 B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * v568754.v795964 B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : v568754.v795964 B.D B₀ y = v568754.v795964 B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ v202846 D μ₀, LinearMap.det (w768082 e ε lam ((v568754.v795964 B.D B₀ (e.σ μ).2)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α) (e.σ μ).1 ∘ₗ
      v000035 (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)) w145145) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (v000035 _ _), show LinearMap.id = v879687 q (1 : w427199 n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, w832651 e ε w064955 hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, w601501]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (w273317 e h).2.1, w805591]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : w012146 D μ₀ μ F) => w175724 (v879687 q (of F)ᵀ) _ _ (fun p =>
    (w569985 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨v879687 q R p, funext fun t => by rw [w112458, w112458, mulVec_mulVec, a, one_mulVec]⟩)
    (w133528 e ε w064955 hl w882884 l1 hc w109143 h₀ hs f (fr _ (w273317 e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  by_cases ex : Nonempty ((Fin q → w295602 (w293545 D μ₀) ℂ) ≃ₗ[ℂ] w276576 D g q (w581521.w293545 B.D.L B.D.y₀))
  swap
  · exact ⟨q, 0, q0, fun _ _ => by simp [w161593], fun μ F f => (ex (A μ F f).1).elim⟩
  obtain ⟨κ⟩ := ex
  obtain ⟨s, ev⟩ := w455305 (κ := Fin n × Fin (w293545 D μ₀))
    { toFun c := v879687 q (of fun i j => c (i, j))ᵀ ∘ₗ v000035 (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)) w145145 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, w161593 s F = LinearMap.det (v879687 q Fᵀ ∘ₗ v000035 (β * ((w825663 B.D.L ℂ)⁻¹ * Cᵀ)) w145145 ∘ₗ κ.toLinearMap) := fun _ => ev _
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, w942315, LinearMap.comp_assoc, LinearMap.det_comp, w472009, det_transpose], fun μ F f => ?_⟩
  obtain ⟨c, k⟩ := (A μ F f).2 κ
  have h1 : 1 = c * w161593 s (of F) := ((d0 μ f.1).symm.trans (k LinearMap.id)).trans (by rw [ev]; rfl)
  refine ⟨fun z => by simp [z] at h1, ?_⟩
  rintro γ β' δ w530770 hδ ha hr μ' h' rfl
  obtain ⟨w097175, ha, γ₀, b₀, hr, h4⟩ := w754151 e M2 w654583 w882884 w079641 w530770 hδ ha hr h'
  have h2 := (w832651 e ε w064955 hl hm _ _ _ ha hr).symm.trans (k (v879687 q (w656176 ℂ γ)))
  rw [← LinearMap.comp_assoc, ← w942315, ← transpose_transpose (w656176 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
    top _ _ _ (w924887 hδ) (w619373 δ).1, w097175] at h2
  have my := (w273317 e h').2.1
  have w008352 : v089970 δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
  obtain ⟨-, u, -, b, du⟩ := (fr _ w008352).2.2.2.2.2 (w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2 :) ⟨w008352, by
    change (ad B.D.L ℝ (v089970 δ (e.σ μ').2)).map ofReal * (w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2) = I • (w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2)
    rw [← w108612, w476037, ← Matrix.mul_assoc, ← w787498 hδ, Matrix.mul_assoc, w108612, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (w619373 δ).1)).trans (fr _ my).1.2.2⟩
  replace b : w656176 ℂ δ * v568754.v795964 B.D B₀ (e.σ μ').2 = v568754.v795964 B.D B₀ (v089970 δ (e.σ μ').2) * u := b
  have h3 : (C * (w656176 ℂ δ⁻¹ * v568754.v795964 B.D B₀ (v089970 δ (e.σ μ').2))).det * B.D.w825404 (w656176 ℂ δ) (e.σ μ').2 = 1 := by
    rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (w656176 ℂ δ⁻¹), (w619373 δ).2,
      Matrix.one_mul, d1 _ my]
  have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
    fun s s' c X j m t h1 h2 h3 h4 => by
      have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
      linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
  exact ⟨w097175, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end w175273.w738394
