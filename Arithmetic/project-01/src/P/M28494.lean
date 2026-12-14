import P.M18148
import P.M64839
import P.M50345
import P.M22024

set_option autoImplicit false
namespace w675311.w302440
open Filter Topology Metric MvPolynomial w341306

theorem w685942 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ} (D : Derivation k A A) (F : MvPolynomial (Fin n) A) (α) :
    (w106649 D F).coeff α = D (F.coeff α) := by
  rw [w106649, coeff_sum, Finset.sum_eq_single α (fun β _ h => by rw [coeff_monomial, if_neg h])
    (fun h => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 h, map_zero]), coeff_monomial, if_pos rfl]

theorem w664793 {k A J : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {N p : ℕ} (δ : Fin p → Derivation k A A)
    (G : J → v288669 N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) (j α) : (v680926 δ G φ v j).coeff α = ∑ a, v a * φ (δ a ((G j).coeff α)) := by
  rw [v680926, Finset.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, coeff_smul, w910061, coeff_map, w685942, smul_eq_mul]
  rfl

theorem bound (fl : w341306.v078632) (co : w727392) (w169351 : w675311.v619242) {N n d : ℕ} {J : Type} [Fintype J] {c : ℝ} {θ : v821188 N J} {k A' A ι : Type}
    [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι]
    (y : ι → A') (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (G : J → v288669 N A)
    (m : w869881 n d 0 0 c θ) (hy : Algebra.adjoin k (Set.range y) = ⊤) (he : D' e = e * u)
    (hD : ∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) (hF : w128340 n d 0 0 G) :
    ∃ (r : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖θ (w910061 (φ : A →+* ℂ) G) (v680926 (fun _ : Fin 1 => D) G φ fun _ => 1)‖ ≤ B * R ^ r := by
  obtain ⟨r, B, w858269, h⟩ := fl k A' ι y D' hy
  refine ⟨r, √(2 / c) * B, fun φ R w588463 hR => ?_⟩
  obtain ⟨Φ, h0, h1⟩ := h (φ.comp (IsScalarTower.toAlgHom k A' A)) R w588463 hR
  obtain ⟨Ψ, rfl, h2⟩ := w438664.lift e hD φ Φ isOpen_ball (fun s hs => ⟨(h1 s hs).1, (h1 s hs).2 e u he
    ((IsLocalization.Away.algebraMap_isUnit e).map φ).ne_zero⟩) fun a => by rw [h0]; rfl
  have p : 0 < B * R ^ r := by positivity
  obtain ⟨-, w002935, w341183⟩ := (co 1 k A J J (ball 0 (B * R ^ r)⁻¹) (fun z => Ψ (z 0)) isOpen_ball fun x z hz =>
    AnalyticAt.comp (g := fun t => Ψ t x) (f := fun z : Fin 1 → ℂ => z 0) (DifferentiableOn.analyticOnNhd (fun t ht => (h2 t ht x).differentiableAt.differentiableWithinAt)
      isOpen_ball _ (mem_ball_zero_iff.2 ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.1 hz)))) ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z)).1
    N n d 0 0 G hF
  have := w169351 N n d 0 0 _ c _ θ _ m (inv_pos.2 p) w002935
  rw [w456816, w341183 1 (fun _ => D) (fun _ => 1) 0 _ fun x => by
    have := ((h2 0 (mem_ball_self (inv_pos.2 p)) x).comp_hasFDerivAt (0 : Fin 1 → ℂ) (hasFDerivAt_apply (𝕜 := ℂ) 0 0)).fderiv
    rw [Function.comp_def] at this
    simp [this], inv_pow, div_inv_eq_mul] at this
  have c0 := m.pos
  rw [mul_assoc]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' c0]
  exact this

theorem w658416 {p q : ℕ} (a : Fin p → ℕ) (B : Fin p → ℝ) (y : Fin (q + 1) → ℂ) (w253539 : y 0 = 1) (b : Fin p) (v : ℝ) (v0 : 0 ≤ v)
    (w573381 : ∀ R : ℝ, 1 ≤ R → (∀ i, ‖y i‖ ≤ R) → v ≤ B b * R ^ a b) : v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ i, ‖y i ^ (∑ b, a b)‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
  have w588463 : 1 ≤ ‖y i‖ := by simpa [w253539] using hi 0
  have w858269 : 0 ≤ ∑ b, |B b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have : v ≤ (∑ b, |B b|) * ‖y i‖ ^ ∑ b, a b := (w573381 _ w588463 hi).trans
    (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b))) (pow_le_pow_right₀ w588463 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)))
      (by positivity) w858269)
  refine (pow_le_pow_left₀ v0 this 2).trans ?_
  rw [mul_pow, ← norm_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖y i ^ (∑ b, a b)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)) (by positivity)

theorem v728589 {k A' A : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {p q : ℕ} (a : Fin p → ℕ)
    (B : Fin p → ℝ) (i : A' →ₐ[k] A) (φ : A →ₐ[k] ℂ) (y : Fin (q + 1) → A') (w253539 : y 0 = 1) (b : Fin p) (v : ℝ)
    (w573381 : ∀ R : ℝ, 1 ≤ R → (∀ t, ‖φ (i (y t))‖ ≤ R) → v ≤ B b * R ^ a b) (v0 : 0 ≤ v) :
    v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ t, ‖φ (i (y t ^ ∑ b, a b))‖ ^ 2 := by
  simp only [map_pow]
  exact w658416 a B (fun t => φ (i (y t))) (by rw [w253539, map_one, map_one]) b v v0 w573381

theorem v159054 {k A' A J : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {N p : ℕ} (θ : v821188 N J)
    (i : A' →ₐ[k] A) (G : J → v288669 N A') (F : J → v288669 N A) (h : ∀ j α, i ((G j).coeff α) = (F j).coeff α) (D : Derivation k A' A')
    (δ : Fin p → Derivation k A A) (v : Fin p → A) (hD : ∀ x, i (D x) = ∑ a, v a * δ a (i x)) (φ : A →ₐ[k] ℂ) :
    ‖θ (w910061 (φ.comp i : A' →+* ℂ) G) (v680926 (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1)‖ =
      ‖θ (w910061 (φ : A →+* ℂ) F) (v680926 δ F φ fun a => φ (v a))‖ := by
  have h1 : w910061 (φ.comp i : A' →+* ℂ) G = w910061 (φ : A →+* ℂ) F :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [w910061, w910061, coeff_map, coeff_map, ← h]
      rfl
  have h2 : (v680926 (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1) = v680926 δ F φ fun a => φ (v a) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [w664793, w664793, Fin.sum_univ_one, one_mul, AlgHom.comp_apply, hD, h, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_mul φ _ _
  rw [h1, h2]
end w675311.w302440

namespace w675311
open w341306.w438664 MvPolynomial

theorem w863799 : v119115 → w727392 → w766147 := by
  intro o co N n d p J _ c θ k E _ _ _ _ G₀ hθ hF
  obtain ⟨T, fin, hT⟩ := o.w780749 N n d 0 0 E _ _ hF
  refine ⟨(⋃ j, Set.range fun α => (G₀ j).coeff α) ∪ T, (Set.finite_iUnion fun j => w052614 _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi w653367 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ w080348.v108557 A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  choose G hG using fun j => v105279 (w080348.v108557 A' eA) (G₀ j) fun α => mem _ (hA _ (Or.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩)))
  have cG : ∀ j α, (G₀ j).coeff α = (((G j).coeff α : w080348.v108557 A' eA) : E) := fun j α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ j α, (G₀ j).coeff α = (((F j).coeff α : A) : E) := fun j α => by rw [← w653367, w910061, coeff_map]; rfl
  have w002935 := hT (w080348.v108557 A' eA) (w080348.v108557 A' eA).val.toRingHom G Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [w910061, coeff_map, cG]; rfl)
  obtain ⟨q, y, w253539, hy⟩ := w083519 A' fg
  let _ := (Subalgebra.inclusion (w080348.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (w080348.v108557 A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := w080348.v807956 A' eA e0
  choose m B hB using fun j => w302440.bound o.flow co o.w301483 (A := w080348.v108557 A' eA) y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (v163401 A' (D j) (hD j).1)
    (v163401 _ (D j) (w080348.w050415 A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) w002935
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ (∑ j, m j)), (∑ j, |B j|) ^ 2, fun i => (y i ^ (∑ j, m j)).2, fun φ b => ?_⟩
  have le' := w080348.v494659 A' eA le e0 hi
  have h1 := w302440.v159054 θ (Subalgebra.inclusion le') G F (fun β α => Subtype.ext ((cG β α).symm.trans (cF β α)))
    (v163401 _ (D b) (w080348.w050415 A' eA e0 _ (hD b).1 (hD b).2)) δ (M b) (fun x => Subtype.ext (by
      refine (hM b (Subalgebra.inclusion le' x)).trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl)) φ
  exact w302440.v728589 m B (Subalgebra.inclusion le) φ y w253539 b _
    (fun R hR hy => h1.ge.trans (hB b (φ.comp (Subalgebra.inclusion le')) R hR hy)) (norm_nonneg _)

end w675311
