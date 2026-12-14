import P.M40602
import P.M13423
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w172291
open Matrix Filter Topology w581521.L Polynomial
variable {D : w063846} {K : Type} [CommRing K] {g h p r r' η : w427199 D.n K}

theorem w622072 {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M] (m : ℕ) : ∀ O₁ ∈ 𝓝 (1 : M), ∃ O ∈ 𝓝 (1 : M),
    ∀ w : List M, (∀ x ∈ w, x ∈ O) → w.length ≤ m → w.prod ∈ O₁ := by
  induction m with
  | zero => exact fun O h => ⟨O, h, fun w _ l => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)]; exact mem_of_mem_nhds h⟩
  | succ m ih =>
    intro O₁ h
    obtain ⟨V, v1, v2⟩ := exists_nhds_one_split h
    obtain ⟨O, w802905, w538570⟩ := ih V v1
    refine ⟨V ∩ O, inter_mem v1 w802905, fun w a l => ?_⟩
    cases w with
    | nil => exact mem_of_mem_nhds h
    | cons x w => exact v2 _ (a x List.mem_cons_self).1 _ (w538570 w (fun y hy => (a y (List.mem_cons_of_mem _ hy)).2) (Nat.le_of_succ_le_succ l))
theorem w344057 (a : w427199 D.n ℝ) : Tendsto (fun b => a * b) (𝓝 1) (𝓝 a) := (continuous_const.mul continuous_id).tendsto' 1 _ (mul_one _)
theorem w412582 (a : N.v298013 D g) : IsUnit g := (isUnit_iff_isUnit_det _).2 a.1
theorem w487337 (a : N.v298013 D g) (b : N.v298013 D h) : N.v298013 D (g * h) := ⟨by rw [det_mul]; exact a.1.mul b.1, w954675.mul a.2 b.2⟩
theorem w570534 (a : N.v298013 D g) : N.v298013 D g⁻¹ := ⟨isUnit_nonsing_inv_det _ a.1, fun x => (w412582 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, a.2, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec,
    mul_nonsing_inv_cancel_right _ _ a.1])⟩
theorem w383128 (a : N.v298013 D g) (e : g * p = p * g) : g⁻¹ * p = p * g⁻¹ := (w412582 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, e, mul_nonsing_inv_cancel_right _ _ a.1])
theorem w599469 {S : Type} [CommRing S] (f : K →+* S) (a : N.v298013 D g) : N.v298013 D (f.mapMatrix g) :=
  ⟨(isUnit_iff_isUnit_det _).1 ((w412582 a).map _), top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ w447472 D.L S)
    (LinearMap.mulRight S _ ∘ₗ w447472 D.L S ∘ₗ mulVecLin _)) f fun x => by
      show f.mapMatrix g * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix g *ᵥ (f ∘ x)) * f.mapMatrix g
      rw [w101144, ← w600122, ← w600122, ← map_mul, a.2, map_mul]⟩
theorem w198575 (el : w159209) {g : w427199 D.n ℚ} (a : w872068 D g) : N.v298013 D g := ⟨Ne.isUnit fun z => ((el D).2.1 g a).2.1.1.1.ne_zero
  (((Rat.castHom ℝ).map_det g).symm.trans (by rw [z, map_zero])), a.1.2.2.1⟩
variable [Algebra ℚ K] {α : w427199 D.n ℚ} {x : w295602 D.n ℚ} {x' : w295602 D.n K}
theorem w614916 (h0 : η * p = p * η) (pp : p * p = p) (c : p * r = r * p) (c' : p * r' = r' * p) (h : η * (p * r) = p * r' * η) (P : ℚ[X]) :
    η * (p * aeval r P) = p * aeval r' P * η := w455305 (LinearMap.mulLeft K η) (LinearMap.mulRight K η) (fun m => by
  have k : ∀ {r : w427199 D.n K} d, p * r = r * p → p * (r * d) = p * r * (p * d) := fun d c => by
    rw [← mul_assoc (p * _), mul_assoc p _ p, ← c, ← mul_assoc p p, pp, mul_assoc]
  show η * _ = _ * η
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h0]
  | succ m ih => rw [pow_succ', pow_succ', k _ c, k _ c', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]) P
def w056596 (p : w427199 D.n K) (α : w427199 D.n ℚ) (x : w295602 D.n ℚ) (r : w427199 D.n K) (x' : w295602 D.n K) : Prop := ∀ P : ℚ[X],
  (α = aeval (ad D.L ℚ x) P → r = p * aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = aeval α P → p * ad D.L K x' = p * aeval r P)
theorem w056596.conj (ce : w823596 p) (a : N.v298013 D η) (h0 : η * p = p * η) (c : p * r = r * p) (c' : p * r' = r' * p) (e : r' * η = η * r)
    (h : w056596 p α x r x') : w056596 p α x r' (η *ᵥ x') := fun P =>
  have k : η * (p * ad D.L K x') = p * ad D.L K (η *ᵥ x') * η := by rw [← mul_assoc, h0, mul_assoc, a.2, mul_assoc]
  ⟨fun q => (w412582 a).mul_right_cancel (by
    rw [e, (h P).1 q, w614916 h0 ce.id (ce.w067924 (w683787 _)) (ce.w067924 (w683787 _)) k]), fun q => (w412582 a).mul_right_cancel (by
    rw [← k, (h P).2 q, w614916 h0 ce.id c c' (by rw [← mul_assoc, h0, mul_assoc, ← e, mul_assoc])])⟩
theorem w056596.self (ce : w823596 p) (c : p * w246276 K α = w246276 K α * p) : w056596 p α x (p * w246276 K α) (algebraMap ℚ K ∘ x) := fun P =>
  ⟨fun q => by rw [← w355513, aeval_algHom_apply, ← q], fun q => by
    have := w614916 (η := 1) (r' := p * w246276 K α) (by simp) ce.id c (by rw [mul_assoc, ← c]) (by
      rw [one_mul, mul_one, ← mul_assoc, ce.id]) P
    rwa [one_mul, mul_one, aeval_algHom_apply, ← q, w355513] at this⟩

theorem w534697 (el : w159209) (w731930 : w523965) (fx : w719271) {F : Type} [Field F] [Algebra ℚ F] [Algebra F K] {π : w427199 D.n F} {V c U}
    (t : D.v970510 V D.y₀) (s : D.v460018 V D.y₀ = D.X) (ce : w823596 π)
    (w510753 : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (V : Set (w295602 D.n ℚ)))) (cm : D.w296332 c) (hU : U ∈ 𝓝[D.X] c)
    (hp : p = π.map (algebraMap F K)) (gp : ∀ g, w872068 D g → w246276 K g * p = p * w246276 K g) (ℰ : Set (w427199 D.n F))
    (nd : ∀ b ∈ Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x)), (∀ ε ∈ ℰ, ∀ b' ∈ Algebra.adjoin F
      (Set.range fun x => ad D.L F (π *ᵥ x)), (ε * π * b' * b).trace = 0) → π * b = 0) (ρ : w427199 D.n ℚ → w427199 D.n K)
    (h : ∀ g, w872068 D g → w343542 g *ᵥ c ∈ U → N.v298013 D (ρ g) ∧ ρ g * p = p * ρ g ∧
      (∀ g', w872068 D g' → w343542 g' *ᵥ c ∈ U → w343542 (g * g') *ᵥ c ∈ U → ρ (g * g') * p = ρ g * ρ g' * p) ∧ ∀ q ∈ U, w343542 g *ᵥ q = q →
        (∀ ε ∈ ℰ, (ε.map (algebraMap F K) * (ρ g * p)).trace = algebraMap F K (ε * π * w246276 F g).trace) ∧
        ∀ x, w901829 D g q x → ∃ x', w056596 p g x (p * ρ g) x') :
    ∃ u, N.v298013 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, w872068 D g → U ∈ 𝓝[D.X] (w343542 g *ᵥ c) → ρ g * u * p = u * w246276 K g * p := by
  subst hp
  have T := w731930 D V F K π t s ce.id (fun x => ⟨ce.l x, ce.r x, w510753 x⟩) c cm.1
  have w067778 := ce.map (algebraMap F K)
  set p := π.map (algebraMap F K)
  have pp : p * p = p := w067778.id
  have w425014 : ∀ g, w872068 D g → w964983.w379299 D (w343542 g) := fun g a => ((el D).2.1 g a).2.1
  have w656176 : ∀ {g g'}, w872068 D g → w872068 D g' → w872068 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have g1 : w872068 D 1 := by
    have := (el D).2.2.1 1 (one_mem _)
    rwa [show w430843 (1 : w473129 D.n) = 1 from w533388] at this
  have nb : ∀ a : w427199 D.n ℝ, U ∈ 𝓝[D.X] (a *ᵥ c) → ∀ᶠ b in 𝓝 a, b *ᵥ c ∈ D.X → b *ᵥ c ∈ U := fun a m =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto a).eventually (eventually_nhdsWithin_iff.1 m)
  obtain ⟨_, -, f⟩ := fx D c cm.1 1 fun e => by
    have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact (_root_.Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this
  obtain ⟨_, d1, δ, ⟨x₀, m₀, d2, d3, w485701⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 c cm).2.2 1) _ (f U hU).eventually_nhds
  obtain ⟨O, w802905, w538570⟩ := w622072 (3 * D.n ^ 2 + 1) _ (((w344057 (w343542 δ)).eventually
    (d1.and (nb _ (d3.symm ▸ hU)))).and (nb 1 ((one_mulVec c).symm ▸ hU)))
  have w441057 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have W : ∀ w : List (w427199 D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, w901829 D α y x) ∧ w343542 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 → w872068 D w.prod ∧
      w343542 w.prod *ᵥ c ∈ U ∧ w343542 (δ * w.prod) *ᵥ c ∈ U ∧ ∃ q ∈ U, w343542 (δ * w.prod) *ᵥ q = q := fun w a l => by
    have b : w872068 D w.prod := List.prod_induction (w872068 D) (fun _ _ => w656176) g1 fun α m => (a α m).1.elim fun _ k => k.2.elim fun _ k => k.1
    have := w538570 (w.map w343542) (List.forall_mem_map.2 fun α m => (a α m).2) (by rwa [List.length_map])
    rw [show (w.map w343542).prod = w343542 w.prod from (map_list_prod (Rat.castHom ℝ).mapMatrix w).symm, Set.mem_setOf_eq, ← w932100] at this
    exact ⟨b, this.2 ((w425014 _ b).2 c cm.1), this.1.2 ((w425014 _ (w656176 d2 b)).2 c cm.1),
      (this.1.1 (w425014 _ (w656176 d2 b)).1).imp fun _ k => ⟨k.1, k.2.1⟩⟩
  have w352017 : ∀ α, (∃ y ∈ U, ∃ x, w901829 D α y x) ∧ w343542 α ∈ O → w872068 D α ∧ w343542 α *ᵥ c ∈ U := fun α a => by
    have := W [α] (by simpa using a) (Nat.le_add_left _ _)
    rw [List.prod_singleton] at this
    exact ⟨this.1, this.2.1⟩
  have w926680 : ∀ w : List (w427199 D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, w901829 D α y x) ∧ w343542 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 →
      p * (w.map fun α => p * ρ α).prod = ρ w.prod * p := fun w => by
    induction w with
    | nil =>
      intro a l
      have k := (W [] a l).2.1
      have := (h 1 g1 k).2.2.1 1 g1 k ((mul_one (1 : w427199 D.n ℚ)).symm ▸ k)
      rw [mul_one, mul_assoc] at this
      exact (mul_one p).trans ((w412582 (h 1 g1 k).1).mul_left_cancel this)
    | cons α w ih =>
      intro a l
      have a' := fun y hy => a y (List.mem_cons_of_mem _ hy)
      have l' := Nat.le_of_succ_le l
      obtain ⟨b, b'⟩ := w352017 α (a α List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, List.prod_cons, (h α b b').2.2.1 _ (W w a' l').1 (W w a' l').2.1 (W _ a l).2.1,
        ← mul_assoc, ← mul_assoc, pp, ← (h α b b').2.1, mul_assoc, ih a' l', mul_assoc]
  obtain ⟨u, u1, w780697, w991243, u4⟩ := (T U hU O w802905).2 ℰ δ (ρ δ) (fun α => p * ρ α) (w412582 (w198575 el d2))
    (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (((el D).2.2.2.2 V t s c cm.1).1 m₀))) w485701) nd
    (fun α a y hy x e => ((h α (w352017 α a).1 (w352017 α a).2).2.2.2 y hy e.2.2.1).2 x e) fun ε m w a l => by
      obtain ⟨w747348, w583709, w462446, q, w810668, w623347⟩ := W w a (l.trans (Nat.le_succ _))
      rw [mul_assoc, w926680 w a (l.trans (Nat.le_succ _)), mul_assoc, ← mul_assoc (ρ δ), ← (h δ d2 (d3.symm ▸ w441057)).2.2.1 _ w747348 w583709 w462446]
      exact ((h _ (w656176 d2 w747348) w462446).2.2.2 q w810668 w623347).1 ε m
  refine ⟨u, u1, w780697, w991243, fun g a m => ?_⟩
  have w395157 := mem_of_mem_nhdsWithin ((w425014 g a).2 c cm.1) m
  obtain ⟨r1, r2, w080042, -⟩ := h g a w395157
  have w412269 := w198575 el a
  have v := w487337 u1 (w599469 (algebraMap ℚ K) w412269)
  change N.v298013 D (u * w246276 K g) at v
  have vp : u * w246276 K g * p = p * (u * w246276 K g) := by rw [mul_assoc, gp g a, ← mul_assoc, w780697, mul_assoc]
  have := (T (U ∩ (w343542 g).mulVec ⁻¹' U) (inter_mem hU (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (w425014 g a).2) m)) _ (inter_mem w802905 ((((w344057 (w343542 g)).mul_const (w343542 g⁻¹)).eventually (p := (· ∈ O)) (by
        rwa [← w932100, mul_nonsing_inv _ w412269.1, w261683])).and ((w344057 (w343542 g)).eventually (nb _ m))))).1 ((u * w246276 K g)⁻¹ * (ρ g * u))
    (w487337 (w570534 v) (w487337 r1 u1)) (fun α ⟨⟨y, ⟨w223984, y2⟩, x, e⟩, w456038, w475049, w303567⟩ => (w412582 v).mul_left_cancel (by
      have m1 : (∃ y ∈ U, ∃ x, w901829 D α y x) ∧ w343542 α ∈ O := ⟨⟨y, w223984, x, e⟩, w456038⟩
      have w066881 : (∃ y ∈ U, ∃ x, w901829 D (g * α * g⁻¹) y x) ∧ w343542 (g * α * g⁻¹) ∈ O :=
        ⟨⟨_, y2, _, ((el D).2.1 g a).2.2.2 α y x e⟩, by rwa [w932100, w932100]⟩
      have e0 := nonsing_inv_mul_cancel_right g (g * α) w412269.1
      rw [← w932100] at w303567
      replace w303567 := w303567 ((w425014 _ (w656176 a e.1)).2 c cm.1)
      have e1 : p * ρ α * u = u * p * w246276 K α := u4 α m1
      have e2 : p * ρ (g * α * g⁻¹) * u = u * p * w246276 K (g * α * g⁻¹) := u4 _ w066881
      obtain ⟨-, s2, w624511, -⟩ := h _ (w352017 _ w066881).1 (w352017 _ w066881).2
      have w694113 := w624511 g a w395157 (e0.symm ▸ w303567)
      rw [e0, w080042 α e.1 (w352017 α m1).2 w303567] at w694113
      have w033666 : u * w246276 K g * (p * w246276 K α) = p * ρ (g * α * g⁻¹) * (u * w246276 K g) := by
        rw [← mul_assoc _ u, e2, mul_assoc (u * p), ← map_mul, e0, map_mul, ← mul_assoc, mul_assoc u, gp g a, ← mul_assoc, mul_assoc]
      show _ * (_ * (p * w246276 K α)) = _ * (p * w246276 K α * _)
      rw [mul_assoc (_⁻¹), mul_nonsing_inv_cancel_left _ _ v.1, ← mul_assoc (u * w246276 K g), w033666, mul_assoc (p * _),
        mul_nonsing_inv_cancel_left _ _ v.1, mul_assoc, ← mul_assoc u, ← e1, ← s2, ← (h α e.1 (w352017 α m1).2).2.1, ← mul_assoc,
        ← mul_assoc, w694113, mul_assoc _ (ρ g) p, r2]
      simp only [mul_assoc])) (by
      rw [mul_assoc, mul_assoc, w780697, ← mul_assoc (ρ g), r2, mul_assoc, ← mul_assoc, w383128 v vp, mul_assoc])
  rw [← this, ← mul_assoc (u * w246276 K g), mul_nonsing_inv_cancel_left _ _ v.1, this]

end w581521.w240050.w172291
