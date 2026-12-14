import P.M08109
import P.M76206
import P.M34913
import P.M77839

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w105255
open w581521 Matrix Complex w581521.L w581521.w926680.A w581521.w569026.w544176 Function
open W (v699051 w748115 v426578 w039537)
open w926680 (w277309 w380327 w816164 w738794)
open w964983 (v930430 w731612)
open w964983.P (w350410 w893910)
variable {D D' : w063846} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {x y : w295602 D.n ℝ} {M N : ℕ} {γ : w473129 D.n} {g : w473129 D'.n}

theorem w183834 (hy : y ∈ D.X) : D.w296332 y ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ (ψ ∘ y) = 0 := by
  refine ⟨fun c φ ψ => (Submodule.mem_bot ℚ).1 (c.2.le (Submodule.subset_span
    ⟨_, w990276.1 (w958473 hy).2.2 φ, _, w990276.1 (w958473 hy).2.2 ψ, rfl⟩)), fun e => ?_⟩
  obtain ⟨U, u, k⟩ : ∃ U : w508236 D.n, y ∈ w398963 U ∧ ∀ a, (∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ a *ᵥ (φ ∘ y) = 0) → ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 :=
    ⟨Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y), w990276.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩, fun a h _ m =>
      (Submodule.span_le (p := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 (Set.range_subset_iff.2 h) m⟩
  have z : ∀ a ∈ U, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 := fun a p => k a fun φ => by rw [w605519, k _ (e φ) a p, neg_zero]
  have l : D.v804134 y ≤ U := sInf_le ⟨fun a p b q => by rw [z a p b q]; exact zero_mem _, u⟩
  exact ⟨hy, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact z a (l p) b (l q))⟩
section
variable (h : D.Hom D' α)
include h
theorem v080706 (hy : y ∈ D.X) : w343542 α *ᵥ y ∈ D'.X := h.2 y hy
theorem v451631 (x) : ad D'.L ℝ (w343542 α *ᵥ x) * w343542 α = w343542 α * ad D.L ℝ x :=
  (w934931 (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (w343542 α) ∘ₗ w447472 D'.L ℝ ∘ₗ (w343542 α).mulVecLin) (mulLinearMap ℝ (w343542 α) ∘ₗ w447472 D.L ℝ))).2
    (fun x _ => show ad D'.L ℝ (w343542 α *ᵥ _) * w343542 α = w343542 α * ad D.L ℝ _ by rw [w506176, w691207, w691207, ← w932100, ← w932100, h.1]) w889875
theorem w943180 (y) : D'.w046811 (w343542 α *ᵥ y) * (w343542 α).map ofReal = (w343542 α).map ofReal * D.w046811 y := by
  rw [w063846.w046811, w063846.w046811, w108612, w108612, ← w709852, ← w709852, v451631 h]
theorem w527694 (y) : D'.pm (w343542 α *ᵥ y) * (w343542 α).map ofReal = (w343542 α).map ofReal * D.pm y :=
  w102928 _ (w665977 (w102928 I (w943180 h y)) (w393643 (w943180 h y)))
theorem w618899 (y) : D'.v132842 (w343542 α *ᵥ y) * (w343542 α).map ofReal = (w343542 α).map ofReal * D.v132842 y := by
  rw [w063846.v132842, w063846.v132842, ← neg_smul, ← neg_smul]
  exact w102928 _ (w190283 (w102928 I (w943180 h y)) (w393643 (w943180 h y)))
theorem w441559 (Z) : D'.e2 ((w343542 α).map ofReal *ᵥ Z) * (w343542 α).map ofReal = (w343542 α).map ofReal * D.e2 Z := by
  have c : ad D'.L ℂ ((w343542 α).map ofReal *ᵥ Z) * (w343542 α).map ofReal = (w343542 α).map ofReal * ad D.L ℂ Z := by
    obtain ⟨u, v, rfl⟩ := w883369 Z
    rw [mulVec_add, mulVec_smul, w512220, w512220, w758509, w758509, ← w801708, ← w801708]
    exact w190283 (w943180 h u) (w102928 I (w943180 h v))
  exact w190283 (w190283 w883966 c) (w102928 _ (w393643 c))
theorem w734129 (hy : y ∈ D.X) (hx : x ∈ D.X) : D'.co (w343542 α *ᵥ y) (w343542 α *ᵥ x) = (w343542 α).map ofReal *ᵥ D.co y x := by
  have k := w842948 (w190283 (w206999 (w527694 h x) (w527694 h y)) (w206999 (w665977 w883966 (w527694 h x)) (w665977 w883966 (w527694 h y))))
    (((w172982 D').1 _ (v080706 h hy)).2 _ (v080706 h hx)).2.2.1.isUnit (((w172982 D).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [w063846.co, w063846.co, w801708, w555077 (w527694 h x), w555077 k, mulVec_smul]
theorem w467579 (b : D'.y₀ = w343542 α *ᵥ D.y₀) {f : w295602 D'.n ℝ → ℂ} (a : f ∈ D'.w414667) : (fun y => f (w343542 α *ᵥ y)) ∈ D.w414667 := by
  obtain ⟨⟨F, p, r⟩, C, c, t⟩ := a
  have e : ∀ x ∈ D.X, D'.co D'.y₀ (w343542 α *ᵥ x) = (w343542 α).map ofReal *ᵥ D.co D.y₀ x := fun x m => by rw [b]; exact w734129 h w350410 m
  refine ⟨⟨fun ξ => F ((w343542 α).map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap ((w343542 α).map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, v080706 h hx, e x hx⟩), fun x hx => (r _ (v080706 h hx)).trans (congrArg F (e x hx))⟩,
    |C| * (1 + ‖LinearMap.toContinuousLinearMap (w343542 α).mulVecLin‖) ^ c, c, fun y hy => (t _ (v080706 h hy)).trans ?_⟩
  have t : ‖w343542 α *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap (w343542 α).mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_nonneg y, norm_nonneg (LinearMap.toContinuousLinearMap (w343542 α).mulVecLin)]
theorem w672386 (c : D.w296332 y) : D'.w296332 (w343542 α *ᵥ y) := (w183834 (v080706 h c.1)).2 fun φ ψ => by
  rw [w717446, w717446, w555077 (h.1 _).symm, (w183834 c.1).1 c, mulVec_zero]
end
theorem w622489 {n : ℕ} (γ δ : w473129 n) : w277309 (γ * δ) = w277309 γ * w277309 δ := w283727 γ δ
theorem w617143 {n : ℕ} : w277309 (1 : w473129 n) = 1 := w533388
theorem w011396 {n : ℕ} (γ : w473129 n) : w277309 γ * w277309 γ⁻¹ = 1 ∧ w277309 γ⁻¹ * w277309 γ = 1 := w619373 γ
def w534253 {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : Subgroup (w473129 b × w473129 a) where
  carrier := {p | w277309 p.2 * α = α * w277309 p.1}
  mul_mem' {p q} h k := show w277309 (p.2 * q.2) * α = α * w277309 (p.1 * q.1) by rw [w622489, w622489]; exact w206999 h k
  one_mem' := show w277309 1 * α = α * w277309 1 by rw [w617143, w617143, w883966]
  inv_mem' {p} h := show w277309 p.2⁻¹ * α = α * w277309 p.1⁻¹ by
    rw [← Matrix.mul_one (w277309 _ * α), ← (w011396 p.1).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ α, ← show w277309 p.2 * α = _ from h,
      ← Matrix.mul_assoc, (w011396 _).2, Matrix.one_mul]
theorem w886577 (h : w277309 g * α = α * w277309 γ) : w656176 ℝ g * w343542 α = w343542 α * w656176 ℝ γ := by rw [← w555943, ← w555943, ← w932100, ← w932100, h]
theorem w663712 (h : w277309 g * α = α * w277309 γ) (y) : v089970 g (w343542 α *ᵥ y) = w343542 α *ᵥ v089970 γ y := w555077 (w886577 h) y
theorem w584693 (h : w277309 g * α = α * w277309 γ) : v930430 D' g * (w343542 α).map ofReal = (w343542 α).map ofReal * v930430 D γ := by
  rw [w636683, w636683, ← w709852, ← w709852, w886577 h]
theorem la (m : γ ∈ D.w499190 M) : w323984 D.L D.y₀ γ := (((w229411 D M).1 γ).1 m).1
theorem w751940 (m : γ ∈ D.w499190 M) (i j) : ∃ k : ℤ, (w277309 γ - 1) i j = M * k := by
  obtain ⟨k, e⟩ := (((w229411 D M).1 γ).1 m).2 i j
  exact ⟨k, by rw [show (w277309 γ - 1) i j = ((γ.1 - 1) i j : ℤ) by simp [w277309, one_apply], e]; push_cast; rfl⟩
theorem w912113 (d : M ∣ N) : D.w499190 N ≤ D.w499190 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem w805267 {Γ : Subgroup (w473129 D.n)} {Y : ℕ} (l : Γ ≤ D.w499190 N) (a : Γ.relIndex (D.w499190 N) ≠ 0 ∧ Γ.relIndex (D.w499190 N) ≤ Y)
    (p : 0 < N) (d : 3 ∣ N) : w816164 D Γ (Y * N ^ D.n ^ 2) :=
  have t := w569026.w725121.w441847 (D := D) p d
  ⟨l.trans t.1, by
    rw [← Subgroup.relIndex_mul_relIndex Γ _ _ l t.1]
    exact ⟨mul_pos (Nat.pos_of_ne_zero a.1) t.2.1, Nat.mul_le_mul a.2 t.2.2⟩⟩
theorem w659146 {ψ : Matrix (Fin D.n) (Fin D'.n) ℚ} {d d' : ℕ} (i : ψ * α = 1) (a : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (hd : ∀ i j, (d : ℚ) * ψ i j ∈ (⊥ : Subring ℚ)) (hd' : ∀ i j, (d' : ℚ) * α i j ∈ (⊥ : Subring ℚ))
    (b : ∀ (g : w473129 D'.n) A, w323984 D'.L D'.y₀ g → w277309 g * α = α * A → A * ψ = ψ * w277309 g → ∀ x ∈ D.X, w343542 A *ᵥ x ∈ D.X)
    (m : g ∈ D'.w499190 (N * (d * d'))) (c : w277309 g * (α * ψ) = α * ψ * w277309 g) :
    ∃ γ ∈ D.w499190 N, w277309 g * α = α * w277309 γ ∧ w277309 γ * ψ = ψ * w277309 g := by
  have n : ∀ A B : w427199 D.n ℚ, α * A = α * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ g ∈ D'.w499190 (N * (d * d')), w277309 g * (α * ψ) = α * ψ * w277309 g → ∃ A, (w277309 g * α = α * A ∧ A * ψ = ψ * w277309 g) ∧
      D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g m c => by
    have w : w277309 g * α = α * (ψ * (w277309 g * α)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
    have w' : ψ * (w277309 g * α) * ψ = ψ * w277309 g := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, c, Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
    refine ⟨_, ⟨w, w'⟩, ⟨fun x => n _ _ ?_, b g _ (la m) w w'⟩, ?_⟩
    · rw [← w206999 w (a x).symm, ← w206999 (a _).symm w, ← w555077 w]
      exact congrArg (· * α) (w787498 (la m) _)
    rw [show ψ * (w277309 g * α) - 1 = ψ * ((w277309 g - 1) * α) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, i]]
    exact w347113 hd hd' (w751940 m)
  obtain ⟨A, p1, p2, w042049⟩ := k g m c
  obtain ⟨A', r1, r2, w080042⟩ := k g⁻¹ (inv_mem m) ((w534253 (α * ψ)).inv_mem (x := (g, g)) c)
  obtain ⟨γ, u, rfl⟩ := w421457 (n _ _ (by rw [← w206999 p1.1 r1.1, (w011396 g).1, w883966])) p2 r2 w042049 w080042
  exact ⟨γ, u, p1⟩
theorem w303567 {R : Type} [Field R] {π : Matrix (Fin D.n) (Fin D'.n) R} {ι : Matrix (Fin D'.n) (Fin D.n) R}
    (h : ∀ x, ad D'.L R x * ι = ι * ad D.L R (π *ᵥ x)) (v) : ad D'.L R (ι *ᵥ v) = ι * (ad D.L R v * π) :=
  mulVec_injective (funext fun x => by
    rw [w605519, w555077 (h x), w605519, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
variable (D) in
def w164613 (Γ : Subgroup (w473129 D.n)) (k : ℕ) : Submodule ℂ (w295602 D.n ℝ → ℂ) where
  carrier := {f | f ∈ D.w414667 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y}
  add_mem' a b := ⟨(w964983.P.w902096 D).add_mem a.1 b.1, fun γ m y t => by rw [Pi.add_apply, Pi.add_apply, a.2 γ m y t, b.2 γ m y t, mul_add]⟩
  zero_mem' := ⟨(w964983.P.w902096 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := ⟨(w964983.P.w902096 D).smul_mem a.1 c, fun γ m y t => by rw [Pi.smul_apply, Pi.smul_apply, a.2 γ m y t, mul_smul_comm]⟩
theorem w169351 {Γ k f} : w380327 D Γ 1 k f ↔ f ∈ w164613 D Γ k := w569026.w725121.w484330

end w399838.w561525.w105255
