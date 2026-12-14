import P.M50068

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure v405338 : Prop where
  w079641 : v972529
  a2 : v011509
  m1 : w819929
  w066881 : w867821
  w894543 : w907858
  w258653 : w781981

theorem w411693 {G : ℕ} (γ : v460876 G ℤ) (T : w300491 G) : v089970 γ T = w913766 (v886128 γ) T := by
  have : (v886128 γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by ext i j; simp [v886128]
  rw [w913766, this]; rfl
theorem w840028 {R : Type} [Field R] (γ : v460876 g R) (b : w772616 g r R) (c : w599178 r R) (i : w613553 g) (j : Fin r) :
    v453658 γ b c (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j))) = b i j := by simp [v453658, w683382]
theorem w786860 {R : Type} [Field R] (γ : v460876 g R) (b : w772616 g r R) (c : w599178 r R) (i j : Fin r) :
    v453658 γ b c (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j))) = (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) i j := by
  simp [v453658, w683382]
theorem w419489.mul {γ δ : w467740 (g + r)} (a : w419489 γ) (b : w419489 δ) : w419489 (γ * δ) := fun j => by
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, ← Matrix.mulVec_mulVec, b j, a j]
theorem w419489.v308409 {γ : w467740 (g + r)} (a : w419489 γ) : w419489 γ⁻¹ := fun j => by
  conv_lhs => rw [← a j, Matrix.mulVec_mulVec, w047994.w069599, Matrix.one_mulVec]
theorem w419489.v122109 : w419489 (1 : w467740 (g + r)) := fun _ => Matrix.one_mulVec _
def w519884 {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map Int.cast
structure w070497 (γ : w467740 (g + r)) (γ₀ : w467740 g) (b : w772616 g r ℤ) (c : w599178 r ℚ) : Prop where
  w462907 : w419489 γ
  w419095 : c.IsSymm
  eq : v886128 γ.1 = v453658 (v886128 γ₀.1) (w519884 b) c
def v156606 (γ₀ : v460876 g ℚ) (b : w772616 g r ℚ) (c : w599178 r ℚ) (v : w772616 g r ℝ) : w599178 r ℝ := w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ₀ * v)
theorem w601038 {S : w599178 r ℝ} (h : S.IsSymm) : (v708981 S).IsSymm := h.map _
theorem w199893 {m n : Type} (S : Matrix m n ℝ) : (v708981 S).map im = 0 := by ext i j; simp [v708981]
theorem w070497.hb {γ : w467740 (g + r)} {γ₀ b c} (d : w070497 γ γ₀ b c) (i j) :
    b i j = γ.1 (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j))) :=
  Int.cast_injective (α := ℚ) ((w840028 _ (w519884 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm)
theorem w070497.v926915 {γ : w467740 (g + r)} {γ₀ b c} (d : w070497 γ γ₀ b c) (i j) :
    (c - (2 : ℚ)⁻¹ • ((w519884 b)ᵀ * J (Fin g) ℚ * w519884 b)) i j = γ.1 (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j))) :=
  (w786860 _ (w519884 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm

namespace v405338
variable (H : v405338)
include H
theorem w836139 (γ : w467740 g) : v886128 γ.1 ∈ symplecticGroup (Fin g) ℚ := ((H.w079641 g).2.1 γ).1
theorem w603103 {γ : w467740 (g + r)} {γ₀ b c} (d : w070497 γ γ₀ b c) : w769232 γ.1 = γ₀.1 :=
  w047994.w423111 ((congrArg w769232 d.eq).trans (((H.w066881 g r).1 ℚ).2.2 _ (H.w836139 γ₀) _ _).1)
theorem v989340 {γ : w467740 (g + r)} (h : w419489 γ) : ∃ γ₀ b c, w070497 γ γ₀ b c := by
  obtain ⟨w837989, γ₀, b, c, -, e⟩ := (H.w066881 g r).2.2.1 γ h
  obtain ⟨γ', -, b', c', w419095, e'⟩ := (((H.w066881 g r).1 ℚ).1 _).1 w837989
  have k := e.symm.trans e'
  have w779527 : b.map (Int.cast : ℤ → ℚ) = b' := by
    ext i j; exact (w840028 _ _ _ i j).symm.trans ((congrFun (congrFun k _) _).trans (w840028 _ _ _ i j))
  have w382967 : (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c' := sub_left_injective (b := (2 : ℚ)⁻¹ • (b'ᵀ * J (Fin g) ℚ * b')) (by
    ext i j; simp only []; rw [← w786860 γ' b' c', ← k, w786860, w779527])
  exact ⟨γ₀, b, c', h, w419095, w382967 ▸ e⟩
theorem w758238 (γ₀ : w467740 g) (b : w772616 g r ℤ) {c : w599178 r ℚ} (w419095 : c.IsSymm)
    (h : ∀ i j, ∃ n : ℤ, (c - (2 : ℚ)⁻¹ • ((w519884 b)ᵀ * J (Fin g) ℚ * w519884 b)) i j = n) : ∃ γ, w070497 γ γ₀ b c := by
  obtain ⟨γ, p, c', e, w236842⟩ := (H.w066881 g r).2.2.2 γ₀ b (-w343542 c) (Matrix.IsSymm.neg (w419095.map _))
  refine ⟨γ, p, w419095, e.trans (congrArg _ (Matrix.ext fun i j => ?_))⟩
  obtain ⟨n, hn⟩ := h i j
  have a : (c' - (2 : ℚ)⁻¹ • ((w519884 b)ᵀ * J (Fin g) ℚ * w519884 b)) i j = ((γ.1 _ _ : ℤ) : ℚ) :=
    (w786860 _ (w519884 b) c' i j).symm.trans (congrFun (congrFun e _) _).symm
  generalize γ.1 _ _ = n' at a
  rw [Matrix.sub_apply] at a hn
  have e1 : c' i j = c i j + ((n' - n : ℤ) : ℚ) := by push_cast; linarith
  have := w236842 i j
  simp only [w343542, Matrix.neg_apply, Matrix.map_apply, e1, Rat.cast_add, neg_add_cancel_left, Rat.cast_intCast] at this
  have z : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := this.trans_lt (by norm_num)
    exact_mod_cast this)
  rw [e1, z, Int.cast_zero, add_zero]
theorem w247196 (γ₀ : v460876 g ℚ) (b : w772616 g r ℚ) {c : w599178 r ℚ} (w419095 : c.IsSymm) (v : w772616 g r ℝ) : (v156606 γ₀ b c v).IsSymm :=
  Matrix.IsSymm.add (w419095.map _) ((((H.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1).smul _)
theorem rep {T : w300491 (g + r)} (h : T ∈ w982834 g r) : ∃ τ ∈ w499241 g, ∃ (v : w772616 g r ℝ) (s : w300491 r), s.IsSymm ∧ T = v749107 τ v s :=
  ⟨_, h.2, _, _, ((H.w894543 g r).1 T h).2.1, ((H.w894543 g r).1 T h).1.symm⟩
section
variable {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w772616 g r ℝ) {s : w300491 r} (hs : s.IsSymm)
include hτ hs
theorem v509008 : v749107 τ v s ∈ w982834 g r := ((H.w894543 g r).2.1 τ hτ v s hs).1
theorem w405555 : v918804 (v749107 τ v s) = τ := ((H.w894543 g r).2.1 τ hτ v s hs).2.1
theorem w760713 : w340883 (v749107 τ v s) = v := ((H.w894543 g r).2.1 τ hτ v s hs).2.2.1
theorem w335392 : w833695 (v749107 τ v s) = s := ((H.w894543 g r).2.1 τ hτ v s hs).2.2.2.1
theorem w931863 (S : w300491 r) : v749107 τ v (s + S) = v749107 τ v s + v394629 g S := by
  rw [((H.w894543 g r).1 _ (H.v509008 hτ v hs)).2.2.2 S, H.w405555 hτ v hs, H.w760713 hτ v hs, H.w335392 hτ v hs]
theorem w672237 {γ : w467740 (g + r)} {γ₀ b c} (d : w070497 γ γ₀ b c) : v089970 γ.1 (v749107 τ v s) =
    v749107 (v089970 γ₀.1 τ) (toR (v886128 γ₀.1) * v + w343542 (w519884 b)) (s + v708981 (v156606 (v886128 γ₀.1) (w519884 b) c v)) := by
  rw [w411693, w411693, d.eq]; exact ((H.w894543 g r).2.1 τ hτ v s hs).2.2.2.2 _ (H.w836139 γ₀) _ _ d.w419095
end
variable {γ δ : w467740 (g + r)} {T : w300491 (g + r)}
theorem w688049 (h : w419489 γ) (hT : T ∈ w982834 g r) : v089970 γ.1 T ∈ w982834 g r := by
  rw [w411693]; exact ((H.w258653 g r T hT).2.2.2 _ ((H.w066881 g r).2.2.1 γ h).1).1
theorem w939312 (h : w419489 γ) (h' : w419489 δ) (hT : T ∈ w982834 g r) : v089970 (δ * γ).1 T = v089970 δ.1 (v089970 γ.1 T) := by
  simp only [w411693]
  rw [show v886128 (δ * γ).1 = v886128 δ.1 * v886128 γ.1 from w047994.w231131 _ _]
  exact ((H.w258653 g r T hT).2.2.2 _ ((H.w066881 g r).2.2.1 γ h).1).2.2 _ ((H.w066881 g r).2.2.1 δ h').1
theorem w628050 {γ₀ b c} (d : w070497 γ γ₀ b c) (hT : T ∈ w982834 g r) : v918804 (v089970 γ.1 T) = v089970 γ₀.1 (v918804 T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.w672237 hτ v hs d, H.w405555 hτ v hs,
    H.w405555 (w047994.w893910 H.w079641 γ₀ hτ) _ (hs.add (w601038 (H.w247196 _ _ d.w419095 v)))]
theorem v232785 {γ₀ b c} (d : w070497 γ γ₀ b c) (T : w300491 (g + r)) : (den γ.1 T).det = (den γ₀.1 (v918804 T)).det := by
  rw [(H.w894543 g r).2.2.1 γ d.w462907, H.w603103 d]
theorem w783438 (h : w419489 γ) (hT : T ∈ w982834 g r) : (den γ.1 T).det ≠ 0 := by
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 h
  rw [H.v232785 d]; exact (((H.w079641 g).2.1 γ₀).2 _ hT.2).1
theorem w350752 (h : w419489 γ) (h' : w419489 δ) : w769232 (δ * γ).1 = w769232 δ.1 * w769232 γ.1 := by
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 h
  obtain ⟨δ₀, b', c', d'⟩ := H.v989340 h'
  refine w047994.w423111 ?_
  change w769232 (v886128 (δ.1 * γ.1)) = _
  rw [H.w603103 d, H.w603103 d', w047994.w231131, w047994.w231131, d.eq, d'.eq, (((H.w066881 g r).1 ℚ).2.2 _ (H.w836139 δ₀) _ _).2.1]
  exact (((H.w066881 g r).1 ℚ).2.2 _ (mul_mem (H.w836139 δ₀) (H.w836139 γ₀)) _ _).1
theorem v202493 (h : w419489 γ) (h' : w419489 δ) (hT : T ∈ w982834 g r) :
    (den (δ * γ).1 T).det = (den δ.1 (v089970 γ.1 T)).det * (den γ.1 T).det := by
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 h
  obtain ⟨δ₀, b', c', d'⟩ := H.v989340 h'
  rw [(H.w894543 g r).2.2.1 _ (w419489.mul h' h), H.w350752 h h', H.w603103 d, H.w603103 d', H.v232785 d, H.v232785 d',
    H.w628050 d hT, ← Matrix.det_mul]
  exact congrArg _ ((((H.w079641 g).2.1 γ₀).2 _ hT.2).2 δ₀)
theorem w866747 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (l : w816164 g M 𝒯) (h : w419489 γ) (hT : T ∈ w982834 g r) (k : ℕ) :
    ‖w814753 M (v918804 (v089970 γ.1 T))‖ ^ (2 * k) = ‖(den γ.1 T).det‖ ^ k * ‖w814753 M (v918804 T)‖ ^ (2 * k) := by
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 h
  rw [H.w628050 d hT, H.v232785 d, pow_mul, pow_mul, (H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ₀ (v918804 T) hT.2, mul_pow]
theorem w490438 (h : w419489 γ) (hT : T ∈ w982834 g r) : (w833695 (v089970 γ.1 T)).map im = (w833695 T).map im := by
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 h
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.w672237 hτ v hs d, H.w335392 hτ v hs,
    H.w335392 (w047994.w893910 H.w079641 γ₀ hτ) _ (hs.add (w601038 (H.w247196 _ _ d.w419095 v)))]
  ext i j; simp [v708981]
theorem w255345 (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) : T + v394629 g S ∈ w982834 g r ∧
    v918804 (T + v394629 g S) = v918804 T ∧ w833695 (T + v394629 g S) = w833695 T + S ∧
    ∀ γ : w467740 (g + r), w419489 γ → v089970 γ.1 (T + v394629 g S) = v089970 γ.1 T + v394629 g S ∧
      (den γ.1 (T + v394629 g S)).det = (den γ.1 T).det := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.w931863 hτ v hs]
  have e : v918804 (v749107 τ v (s + S)) = v918804 (v749107 τ v s) := by rw [H.w405555 hτ v hs, H.w405555 hτ v (hs.add hS)]
  refine ⟨H.v509008 hτ v (hs.add hS), e, by rw [H.w335392 hτ v hs, H.w335392 hτ v (hs.add hS)], fun γ h => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 h
  rw [H.v232785 d, H.v232785 d, e, H.w672237 hτ v hs d, H.w672237 hτ v (hs.add hS) d, add_right_comm,
    H.w931863 (w047994.w893910 H.w079641 γ₀ hτ) _ (hs.add (w601038 (H.w247196 _ _ d.w419095 v)))]
  exact ⟨rfl, rfl⟩
end v405338

theorem v302180 (N : ℕ) (hN : 0 < N) (P : w467740 (g + r) → Prop) : ∃ G : Set (w467740 (g + r)), G.Finite ∧
    ∀ γ, P γ → ∃ γ' ∈ G, P γ' ∧ w217070 N (γ'⁻¹ * γ).1 1 ∧ w217070 N (γ * γ'⁻¹).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have : ∀ x : v460876 (g + r) (ZMod N), ∃ γ' : w467740 (g + r), ∀ γ, P γ → w047994.w293067 N γ.1 = x → P γ' ∧ w047994.w293067 N γ'.1 = x := fun x => by
    by_cases h : ∃ γ, P γ ∧ w047994.w293067 N γ.1 = x
    · exact h.imp fun _ a _ _ _ => a
    · exact ⟨1, fun γ a b => absurd ⟨γ, a, b⟩ h⟩
  choose f hf using this
  refine ⟨_, Set.finite_range f, fun γ h => ⟨_, ⟨_, rfl⟩, (hf _ γ h rfl).1, ?_, ?_⟩⟩
  · have := w047994.w904567 (w047994.w696348 N (f (w047994.w293067 N γ.1))⁻¹.1) (w047994.w343131.2 (hf _ γ h rfl).2.symm)
    rwa [w047994.w069599] at this
  · have := w047994.w904567 (w047994.w343131.2 (hf _ γ h rfl).2.symm) (w047994.w696348 N (f (w047994.w293067 N γ.1))⁻¹.1)
    rwa [w047994.w842521] at this

section
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {s : Set E}
theorem w301042 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s) :
    DifferentiableOn ℂ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  have p : ∀ (σ : n → n) (u : Finset n), DifferentiableOn ℂ (fun x => ∏ i ∈ u, A x (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp only [Finset.prod_insert ha]; exact (h _ _).mul ih
  exact DifferentiableOn.fun_sum fun σ _ => (p σ _).const_mul _
theorem w110661 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) : DifferentiableOn ℂ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((w301042 h).inv h0).mul (w301042 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [differentiableOn_const _, h a b]
end
theorem w265782 {G : ℕ} (P Q : w300491 G) (s : Set (Fin G → Fin G → ℂ)) (i j : Fin G) :
    DifferentiableOn ℂ (fun T : Fin G → Fin G → ℂ => (P * Matrix.of T + Q) i j) s := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem w110897 {G : ℕ} (γ : v460876 G ℤ) {s : Set (Fin G → Fin G → ℂ)} (h : ∀ T ∈ s, (den γ (Matrix.of T)).det ≠ 0) :
    DifferentiableOn ℂ (fun (T : Fin G → Fin G → ℂ) i j => v089970 γ (Matrix.of T) i j) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  simp only [v089970, Matrix.mul_apply (N := (den γ _)⁻¹)]
  exact DifferentiableOn.fun_sum fun k _ => (w265782 _ _ s i k).mul (w110661 (w265782 _ _ s) h k j)

end w228282.v542856
