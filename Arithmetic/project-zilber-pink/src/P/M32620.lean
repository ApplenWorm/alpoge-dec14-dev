import P.M28939
import P.M78784
import P.M84995

set_option autoImplicit false
noncomputable section
namespace w056784.v542856
open w810138 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w196099 {A κ κ' : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (h : F.v827334 X θ 𝒯) (e : κ' ≃ κ) :
    ∃ w942810, F.v827334 X (fun p i => θ p (e i)) w942810 := by
  classical
  refine ⟨𝒯.image (Finset.map e.symm.toEmbedding), fun τ t z => h.ne τ t (funext fun k => by
    simpa using congrFun z (e.symm k)), fun τ t => ?_, fun x x0 ⟨T', t1, t2⟩ hr => ?_⟩
  · obtain ⟨T, a, b⟩ := h.w344779 τ t
    exact ⟨_, Finset.mem_image_of_mem _ a, by simpa using b⟩
  · obtain ⟨T, a, rfl⟩ := Finset.mem_image.1 t1
    obtain ⟨τ, t, s, s0, w410163⟩ := h.image (x ∘ e.symm) (fun z => x0 (funext fun i => by simpa using congrFun z (e i)))
      ⟨T, a, by simpa using t2⟩ fun k P p1 p2 => by
        rw [← eval_rename]
        refine hr k _ p1.rename_isHomogeneous fun τ t => ?_
        rw [eval_rename]; convert p2 τ t; ext i; simp
    exact ⟨τ, t, s, s0, funext fun i => by simpa using congrFun w410163 (e i)⟩
theorem v719382 {κ : Type} (k : ℕ) : ∀ β : κ →₀ ℕ, β.degree = k → ∃ j : Fin k → κ, β = ∑ l, Finsupp.single (j l) 1 := by
  classical
  induction k with
  | zero => exact fun β h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff β).1 h]; simp⟩
  | succ k ih =>
    intro β h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (fun z => by simp [z] at h : β ≠ 0)
    have e : β = Finsupp.single i 1 + (β - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm
    obtain ⟨j, hj⟩ := ih (β - Finsupp.single i 1) (by rw [e, map_add, Finsupp.degree_single] at h; omega)
    exact ⟨Fin.cons i j, by rw [Fin.sum_univ_succ, e, hj]; simp⟩
open w228282 in
theorem w775107 (w743280 : w008834) {g r M : ℕ} {𝒯 w942810} (w841755 : w521616 g r M 𝒯) (w457948 : F.v827334 (w982834 g r) (co M) w942810) :
    ∃ (D : v974137 g r M ⊥) (e : Fin D.n ≃ w247873 g r M), (∀ i, (D.α i).degree = 1) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  let e := (Fintype.equivFin (w247873 g r M)).symm
  have s0 : ∀ S ∈ (⊥ : w228282.Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  have em : ∀ x : w247873 g r M → ℂ, v454453 (fun i => Finsupp.single (e i) 1) x = fun i => x (e i) := fun x => by
    ext i; simp [v454453]
  obtain ⟨w085098, m₁⟩ := w196099 w457948 e
  refine ⟨⟨_, fun i => Finsupp.single (e i) 1, w085098, s0, by simpa only [em] using m₁, fun T t T' t' => ?_,
    fun π i => ⟨e.symm (Prod.map id π (e i)), by simp⟩, fun i i' => ⟨by simp, fun S h => by
      simp [(Submodule.mem_bot ℚ).1 h]⟩, fun T t s hs => ?_⟩, e, fun i => by simp, fun T i => congrFun (em _) i⟩
  · rw [em, em, (((w743280 g r).2.2 T t).2.2.2.2.2 ⊥ s0).2.2.2]
    constructor
    · rintro ⟨s, s0, h⟩
      obtain ⟨γ, a, b⟩ := w841755.sep T t T' t' ⟨s, s0, funext fun k => by simpa using congrFun h (e.symm k)⟩
      exact ⟨γ, a, T, ⟨0, zero_mem _, by simp [v394629]⟩, b⟩
    · rintro ⟨γ, a, _, ⟨S, h, rfl⟩, rfl⟩
      obtain rfl : S = 0 := by simpa [w821985] using h
      obtain ⟨s, s0, h⟩ := ((w841755.mem γ).1 a).2 T t
      exact ⟨s, s0, funext fun i => by simpa [v394629] using congrFun h (e i)⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, h₀⟩
    · exact ⟨0, 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    refine ⟨0, β₀.degree, by simp, fun β h => ?_⟩
    obtain ⟨j, hj⟩ := v719382 _ β (hs β h β₀ h₀).1
    exact ⟨fun l => e.symm (j l), by simpa using hj⟩

def v694444 {g r : ℕ} (i : w613553 (g + r)) : ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) ((w228282.w694113 g r).symm i)
open w228282 in
theorem w179200 {g r : ℕ} (t c : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ) (i j : w613553 (g + r)) :
    v602622 c a (v * (t • 1 : w599178 r ℚ)) ((t • 1 : w599178 r ℚ)ᵀ * S * (t • 1 : w599178 r ℚ)) i j = t ^ (v694444 j - v694444 i) * v602622 c a v S i j := by
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
  simp only [v602622, w556393.w001122, v694444, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [sq, mul_assoc]
open w228282 in
theorem w702658 (m1 : w819929) (pu : w116636) {g r : ℕ} {N ω : ℕ} (w314287 : 0 < N) {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, w155687 A)
    (h : ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : v460876 (g + r) ℤ, B = v886128 Z ∧ ∀ i j, |Z i j| ≤ ω}) :
    ∀ A ∈ v132842 ((N : ℚ) • 1 : w599178 r ℚ) 𝔥, A ∈ Submodule.span ℚ {B | B ∈ v132842 ((N : ℚ) • 1 : w599178 r ℚ) 𝔥 ∧
      ∃ Z : v460876 (g + r) ℤ, B = v886128 Z ∧ ∀ i j, |Z i j| ≤ (N ^ 2 * ω : ℕ)} := by
  intro A hA
  obtain ⟨c, a, v, S, x, rfl⟩ := ((pu g r r _).2 𝔥 hp A).1 hA
  let Φ : v460876 (g + r) ℚ →ₗ[ℚ] v460876 (g + r) ℚ :=
    { toFun := fun B => Matrix.of fun i j => (N : ℚ) ^ (v694444 j - v694444 i) * B i j
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp [mul_left_comm] }
  have e : ∀ c a v S, v602622 c a (v * ((N : ℚ) • 1 : w599178 r ℚ)) (((N : ℚ) • 1 : w599178 r ℚ)ᵀ * S * ((N : ℚ) • 1 : w599178 r ℚ)) =
    Φ (v602622 c a v S) := fun c a v S => Matrix.ext (w179200 _ c a v S)
  rw [e]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (h _ x))
  rintro B ⟨b, Z, w617143, w020316⟩
  obtain ⟨c, a, v, S, -, -, y⟩ := (w556393.w294847 m1).1 (hp B b)
  refine Submodule.mem_comap.2 <| Submodule.subset_span ⟨((pu g r r _).2 𝔥 hp _).2 ⟨c, a, v, S, y ▸ b, by rw [e, ← y]⟩,
    Matrix.of fun i j => (N : ℤ) ^ (v694444 j - v694444 i) * Z i j, by ext; simp [Φ, w617143, v886128], fun i j => ?_⟩
  have : v694444 j ≤ 2 := by unfold v694444; rcases (w694113 g r).symm j with _ | _ | _ <;> simp
  rw [of_apply, abs_mul, abs_pow, Nat.abs_cast]
  push_cast
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast w314287) (by omega)) (w020316 i j) (abs_nonneg _) (by positivity)
end w056784.v542856
