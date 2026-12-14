import P.M09508

set_option autoImplicit false

noncomputable section
namespace w228282.w696289
open Matrix Complex w810138 MvPolynomial w228282.v542856
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w912616 {Γ : Subgroup (w467740 g)} {f f' : w300491 g → (Fin g → ℂ) → ℂ} (h : w155963 Γ k m f) (h' : w155963 Γ k m f') :
    w155963 Γ k m (f + f') := by
  refine ⟨h.holo.add h'.holo, fun γ a τ b z => ?_, fun τ b z x y => ?_, fun γ c c0 => ?_⟩
  · simp only [Pi.add_apply, h.inv γ a τ b, h'.inv γ a τ b, mul_add]
  · show f τ _ + f' τ _ = _ * (f τ z + f' τ z)
    rw [h.w282760 τ b, h'.w282760 τ b, mul_add]
  · obtain ⟨C, hC⟩ := h.bdd γ c c0
    obtain ⟨C', hC'⟩ := h'.bdd γ c c0
    refine ⟨C + C', fun τ a b z => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC τ a b z) (hC' τ a b z)

theorem w563090 {Γ : Subgroup (w467740 g)} {ι : Type} (s : Finset ι) {f : ι → w300491 g → (Fin g → ℂ) → ℂ}
    (h : ∀ i ∈ s, w155963 Γ k m (f i)) : w155963 Γ k m (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => w912616)
    ⟨differentiableOn_const 0, by simp, by simp, fun _ _ _ => ⟨0, by simp⟩⟩ h

theorem w780053 (μ : w599178 (n + 1) ℚ) (t : ℂ) : w532367 μ (t • single 0 0 1) = w221971 (μ 0 0 * t) := by
  rw [w532367, Matrix.mul_smul, trace_smul, trace_mul_single]
  simp [mul_comm]

theorem w094607 : w553964 (1 : Fin n → ℂ) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [w553964, diagonal_apply]

theorem w932738 (p : w167165 g n) : v458770 p = v458770 (p.1, p.2.1, 1) + v394629 g (w553964 p.2.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [v458770, v394629, w094607, Matrix.add_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem w683320 (μ : w599178 (n + 1) ℚ) (α : Fin n → ℕ) (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) : w532367 μ (w553964 y) = ∏ j, y j ^ α j := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [w532367, w553964, trace, diag_apply, mul_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add, Matrix.map_apply, h, w221971, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← exp_log (hy j), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem w922131 (H : v405338) {γ : w467740 (g + (n + 1))} {γ₀ : w467740 g} {l : w613553 g → ℤ} {κ} (d : w070497 γ γ₀ (w321856 n l) κ) {τ : w300491 g}
    (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) {s : w300491 (n + 1)} (hs : s.IsSymm) : v089970 γ.1 (v749107 τ (w321856 n v) s) =
      v749107 (v089970 γ₀.1 τ) (w321856 n (toR (v886128 γ₀.1) *ᵥ v + fun i => (l i : ℝ))) (s + v708981 (w343542 κ) +
        (-(v407895 (fun i => (l i : ℝ)) (toR (v886128 γ₀.1) *ᵥ v) : ℂ)) • single 0 0 1) := by
  have e : w343542 (w519884 (w321856 n l)) = w321856 n fun i => (l i : ℝ) := by
    rw [w519884, w343542, w556592 _ Int.cast_zero, w556592 _ Rat.cast_zero]
    simp
  rw [H.w672237 hτ _ hs d, v156606, e, w217337, w846704, w601501, Matrix.mul_assoc, Matrix.mul_assoc, w217337 (J _ _), w217337 (J _ _),
    w317136, w317136, add_assoc]
  congr 2
  have := w010805 (fun i => (l i : ℝ)) (toR (v886128 γ₀.1) *ᵥ v)
  rw [v407895] at this
  rw [this, v407895]
  ext i j
  simp only [v708981, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp
  ring

theorem w966382 (H : v405338) (w456816 : w784697) (w177911 : w752158) (l : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} {w517287 : Subgroup (w467740 (g + (n + 1)))}
    (ex : ∀ γ₀ ∈ Γ, ∀ x : w613553 g → ℤ, ∃ γ ∈ w517287, w070497 γ γ₀ (w321856 n x) 0) {μ : w599178 (n + 1) ℚ} {u : w300491 (g + (n + 1)) → ℂ}
    (h : w371044 M (2 * k) μ u) (i : v601406 w517287 k u) (hm : μ 0 0 = m) : w155963 Γ k m fun τ z => u (v458770 (τ, z, 1)) := by
  have w333506 : ∀ τ ∈ w499241 g, ∀ (v : w613553 g → ℝ) (t : ℂ),
      u (v749107 τ (w321856 n v) (0 + t • single 0 0 1)) = w221971 (m * t) * u (v749107 τ (w321856 n v) 0) := fun τ a v t => by
    rw [H.w931863 a _ isSymm_zero, h.idx _ (H.v509008 a _ isSymm_zero) _ (w311360 t), w780053, hm, Rat.cast_natCast]
  have e0 : w221971 0 = 1 := by simp [w221971]
  have w626790 : ∀ τ ∈ w499241 g, ∀ v, w957165 m (fun τ z => u (v458770 (τ, z, 1))) τ v = u (v749107 τ (w321856 n v) 0) := fun τ a v => by
    rw [w957165, w120287, w094607, w333506 τ a, mul_right_comm, ← w232222, add_neg_cancel, e0, one_mul]
  have law : ∀ γ₀ ∈ Γ, ∀ (x : w613553 g → ℤ), ∀ τ ∈ w499241 g, ∀ v,
      u (v749107 (v089970 γ₀.1 τ) (w321856 n (toR (v886128 γ₀.1) *ᵥ v + fun i => (x i : ℝ))) 0) =
        w221971 (m * (v407895 (fun i => (x i : ℝ)) (toR (v886128 γ₀.1) *ᵥ v) : ℝ)) * ((den γ₀.1 τ).det ^ k * u (v749107 τ (w321856 n v) 0)) := by
    intro γ₀ a x τ b v
    obtain ⟨γ, p, d⟩ := ex γ₀ a x
    have := i γ p _ (H.v509008 b (w321856 n v) isSymm_zero)
    rw [H.v232785 d, H.w405555 b _ isSymm_zero, w922131 H d b v isSymm_zero,
      show (0 : w300491 (n + 1)) + v708981 (w343542 (0 : w599178 (n + 1) ℚ)) = 0 by ext; simp [v708981, w343542],
      w333506 _ (w047994.w893910 H.w079641 γ₀ b)] at this
    rw [← this, ← mul_assoc, ← w232222, mul_neg, add_neg_cancel, e0, one_mul]
  refine ((w177911 g).2 Γ k m _).2 ⟨h.w499379.comp (f := fun (p : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) i j =>
    v458770 (Matrix.of p.1, p.2, (1 : Fin n → ℂ)) i j) (Differentiable.differentiableOn (differentiable_pi.2 fun i =>
      differentiable_pi.2 fun j => ?_)) fun p a => (w952027 H w177911 (p := (Matrix.of p.1, p.2, 1))
        ⟨a, fun _ => one_ne_zero⟩).1, fun γ a τ b v => ?_, fun τ b v x => ?_, fun γ c c0 => ?_⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have w685942 : ∀ a b, Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => w321856 n p.2 a b := fun a b => by
      refine Fin.cases ?_ (fun b => ?_) b
      · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.2 a
        fun_prop
      · exact differentiable_const (0 : ℂ)
    simp only [v458770, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.1 i j
      fun_prop
    · exact w685942 i j
    · exact w685942 j i
    · exact differentiable_const (w553964 1 i j)
  · have := law γ a 0 τ b v
    rw [show (fun i => (((0 : w613553 g → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp, add_zero, v407895, zero_dotProduct, ofReal_zero,
      mul_zero, e0, one_mul] at this
    rw [w626790 _ (w047994.w893910 H.w079641 γ b), w626790 τ b, this]
  · have := law 1 Γ.one_mem x τ b v
    have d1 : den (1 : w467740 g).1 τ = 1 := by
      ext i j
      simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, one_apply]
    rw [w047994.v834731 H.w079641, show toR (v886128 (1 : w467740 g).1) = 1 by ext i j; simp [toR, v886128, one_apply, apply_ite], one_mulVec, d1,
      det_one, one_pow, one_mul] at this
    rw [w626790 τ b, w626790 τ b, this, v407895]
  · obtain ⟨C, C0, b⟩ := h.w236842
    choose D hD using fun x : w529675 g M => w456816 g (fun i => ((x i : ℕ) : ℚ) / M) c c0
    obtain ⟨γ', d⟩ := H.w758238 γ (0 : w772616 g (n + 1) ℤ) isSymm_zero fun i j => ⟨0, by simp [w519884]⟩
    refine ⟨C * ‖D‖ ^ (2 * k), fun τ t w603763 v => ?_⟩
    have a := w047994.w893910 H.w079641 γ t
    have t0 := H.v509008 t (0 : w772616 g (n + 1) ℝ) isSymm_zero
    have n0 := H.w866747 l d.w462907 t0 k
    rw [H.w628050 d t0, H.v232785 d, H.w405555 t _ isSymm_zero] at n0
    have n1 : ‖w814753 M τ‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
      (hD x _ t w603763).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
    rw [w626790 _ a]
    refine (b _ (H.v509008 a _ isSymm_zero)).trans ?_
    rw [H.w335392 a _ isSymm_zero, H.w405555 a _ isSymm_zero, w940852, norm_one, mul_one, n0, mul_comm (‖_‖ ^ k),
      ← mul_assoc]
    gcongr

def w333723 (n d : ℕ) : Set (w599178 (n + 1) ℚ) := {μ | μ.IsSymm ∧ μ 0 0 = d / 2 ∧ ∀ j : Fin n, ∃ a : ℕ, μ j.succ j.succ = a / 2}

theorem w601961 : w420888 (w333723 n) := by
  refine ⟨⟨isSymm_zero, by simp, fun _ => ⟨0, by simp⟩⟩, fun i j a x b y => ⟨x.1.add y.1, ?_, fun l => ?_⟩⟩
  · rw [Matrix.add_apply, x.2.1, y.2.1, Nat.cast_add, add_div]
  · obtain ⟨p, hp⟩ := x.2.2 l
    obtain ⟨q, hq⟩ := y.2.2 l
    exact ⟨p + q, by rw [Matrix.add_apply, hp, hq, Nat.cast_add, add_div]⟩

theorem w772953 (H : v405338) (w747348 : w971503) (G : w767388 g M c 𝒯) (w841755 : w521616 g (n + 1) M 𝒯) (D : v974137 g (n + 1) M (w087680 n)) :
    ∃ d₀ m₀ : ℕ, (∀ i, (fun T => D.θ T i) ∈ w930344 g M d₀ (w333723 n m₀)) ∧
      ∀ (s : ℂ) x, v454453 D.α (s • x) = s ^ d₀ • v454453 D.α x := by
  have : ∀ (o : w570889 (n + 1)) i, ∃ a : ℕ, v821038 o i * v821038 o i = a := fun o i => by
    rcases o with _ | p
    · exact ⟨0, by simp [v821038]⟩
    · simp only [v821038, Option.elim]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose w733006 w867565 using this
  obtain ⟨d₀, m₀, h⟩ : ∃ d₀ m₀ : ℕ, ∀ i, ∑ x ∈ (D.α i).support, D.α i x = d₀ ∧
      ∑ x ∈ (D.α i).support, D.α i x * w733006 x.1 0 = m₀ := by
    rcases isEmpty_or_nonempty (Fin D.n) with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun i => e.elim i⟩
    refine ⟨_, _, fun i => ⟨(D.hom i i₀).1, Nat.cast_injective (R := ℚ) (a₂ := ∑ x ∈ (D.α i₀).support,
      D.α i₀ x * w733006 x.1 0) ?_⟩⟩
    have := (D.hom i i₀).2 _ (Submodule.mem_span_singleton_self _)
    have e : ∀ y : Fin (n + 1) → ℚ, y ⬝ᵥ (single 0 0 1 : w599178 (n + 1) ℚ) *ᵥ y = y 0 * y 0 := fun y => by
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
    simpa only [Finsupp.sum, e, w867565, Nat.cast_sum, Nat.cast_mul] using this
  refine ⟨d₀, m₀, fun i => ?_, fun s x => funext fun i => ?_⟩
  · have := w197193 w601961 (D.α i).support fun x _ => w508862 w601961 ((w157521 H w747348 G w841755 x).v460018 (Q := w333723 n (w733006 x.1 0))
      ⟨Matrix.IsSymm.ext fun a b => by simp [v542856.v665522, mul_comm], by simp [v542856.v665522, w867565], fun j => ⟨w733006 x.1 j.succ, by
        simp [v542856.v665522, w867565]⟩⟩) (D.α i x)
    simp only [mul_one, (h i).1, (h i).2] at this
    convert this using 1
    funext T
    simp [v974137.θ, v454453, Finsupp.prod]
  · simp only [v454453, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (h i).1]

theorem w743841 (H : v405338) (st : w468293) (w456816 : w784697) (w747348 : w971503) (w177911 : w752158) (G : w767388 g M c 𝒯) (w841755 : w521616 g (n + 1) M 𝒯)
    (D : v974137 g (n + 1) M (w087680 n)) {Γ : Subgroup (w467740 g)} {w517287 : Subgroup (w467740 (g + (n + 1)))} (hP : ∀ γ ∈ w517287, w419489 γ)
    (ex : ∀ γ₀ ∈ Γ, ∀ x : w613553 g → ℤ, ∃ γ ∈ w517287, w070497 γ γ₀ (w321856 n x) 0) {h : w300491 (g + (n + 1)) → ℂ} (hh : h ∈ F.w357546 D.θ) :
    ∃ f ∈ w702185 Γ n, ∀ p ∈ v003294 g n, f p = 0 ↔ ∃ γ ∈ w517287, h (v089970 γ.1 (v458770 p)) = 0 := by
  classical
  obtain ⟨k, P, hom, -, rfl⟩ := hh
  obtain ⟨d₀, m₀, t1, t2⟩ := w772953 H w747348 G w841755 D
  obtain ⟨e, e0, w574703⟩ := wt H st G.w441847 (θ := co (r := n + 1) M) fun T t x => w521492 w747348 t x
  obtain ⟨S, hS⟩ := w841755.fin
  have w := w508862 w601961 (w438585 w601961 t1 hom) (2 * e)
  rw [mul_assoc] at w
  obtain ⟨j, Φ, a, b, d⟩ := w023310 H G.w441847 hP (Γ₁ := w457624 g (n + 1) M) (w884984 S.finite_toSet fun γ m =>
    ((hS γ (hP γ m)).2).imp fun _ x => ⟨x.1, x.2.2⟩) w601961 w fun γ m T t => by
      obtain ⟨m1, w066881⟩ := (w841755.mem γ).1 m
      obtain ⟨s, -, hs⟩ := w066881 T t
      have : eval (s ^ d₀ • v454453 D.α (co M T)) P = (s ^ d₀) ^ k * eval (v454453 D.α (co M T)) P :=
        w047994.w835049 hom (RingHom.id ℂ) (s ^ d₀) _
      change eval (v454453 _ _) P ^ _ = _ * eval (v454453 _ _) P ^ _
      rw [pow_mul _ e, ← w574703 γ m1 w066881 T t s hs, hs, t2, this]
      ring
  obtain ⟨s, u, x, rfl⟩ := split H hP a (fun μ h => h.1) b
  have : ∀ μ : w599178 (n + 1) ℚ, ∃ α : Fin n → ℕ, μ ∈ s → ∀ j, μ j.succ j.succ = α j / 2 := fun μ => by
    by_cases m : μ ∈ s
    · choose α hα using (x μ m).1.2.2
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose α hα using this
  refine ⟨_, ⟨_, j * (e * (k * m₀)), s.image α, fun a => ∑ μ ∈ s.filter fun μ => α μ = a, fun τ z => u μ (v458770 (τ, z, 1)),
    fun a _ => w563090 _ fun μ m => w966382 H w456816 w177911 G.w441847 ex (x μ (Finset.mem_filter.1 m).1).2.1
      (x μ (Finset.mem_filter.1 m).1).2.2 (by
        rw [(x μ (Finset.mem_filter.1 m).1).1.2.1]
        push_cast
        ring), rfl⟩, fun p hp => Iff.trans (Eq.congr_left ?_) ((d _ (w952027 H w177911 hp).1).trans (by simp [e0.ne']))⟩
  rw [Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to fun μ m => Finset.mem_image_of_mem α m]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ m => ?_
  obtain ⟨m1, rfl⟩ := Finset.mem_filter.1 m
  rw [w932738 p, (x μ m1).2.1.idx _ (w952027 H w177911 (p := (p.1, p.2.1, 1)) ⟨hp.1, fun _ => one_ne_zero⟩).1 (w553964 p.2.2)
    (isSymm_diagonal _), w683320 μ _ (hα μ m1) hp.2, mul_comm]

end w228282.w696289
