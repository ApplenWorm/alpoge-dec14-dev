import P.M07441

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def v201174 {R : Type} [Field R] (a : R) (w : Fin n → R) : w599178 (n + 1) R := diagonal (Fin.cons a fun j => 2 * w j)
section
variable {R : Type} [Field R]
theorem w581654 (a : R) (w : Fin n → R) : (v201174 a w).IsSymm := isSymm_diagonal _
theorem w423351 (a a' : R) (w w' : Fin n → R) : v201174 a w + v201174 a' w' = v201174 (a + a') (w + w') := by
  rw [v201174, v201174, v201174, diagonal_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
theorem w503833 (t a : R) (w : Fin n → R) : t • v201174 a w = v201174 (t * a) (t • w) := by
  rw [v201174, v201174, ← diagonal_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
theorem w085907 (t : R) : t • (single 0 0 1 : w599178 (n + 1) R) = v201174 t 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [v201174, diagonal_apply, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem w860917 {S : Type} [Field S] (f : R →+* S) (a : R) (w : Fin n → R) :
    (v201174 a w).map f = v201174 (f a) fun j => f (w j) := by
  rw [v201174, v201174, diagonal_map (map_zero f)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [map_ofNat]
theorem w810222 (a : R) (w : Fin n → R) {i j} (h : i ≠ j) : v201174 a w i j = 0 := diagonal_apply_ne _ h
theorem w152961 [CharZero R] {s : w599178 (n + 1) R} (h : ∀ i j, i ≠ j → s i j = 0) :
    s = v201174 (s 0 0) fun j => s j.succ j.succ / 2 := by
  ext i j
  by_cases e : i = j
  · subst e
    rw [v201174, diagonal_apply_eq]
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.cons_succ, mul_div_cancel₀ _ two_ne_zero]
  · rw [h i j e, w810222 _ _ e]
theorem w472061 {ι : Type} {v : Matrix ι (Fin (n + 1)) R} (h : ∀ i (j : Fin n), v i j.succ = 0) : v = w321856 n fun i => v i 0 := by
  ext i j
  exact Fin.cases rfl (fun j => h i j) j
theorem w485074 (p q : w613553 g → R) : ∃ t, w601501 (w321856 n p) (w321856 n q) = v201174 t 0 :=
  ⟨q ⬝ᵥ J (Fin g) R *ᵥ p - p ⬝ᵥ J (Fin g) R *ᵥ q, by
    rw [w601501, Matrix.mul_assoc, Matrix.mul_assoc, w217337 (J (Fin g) R) p, w217337 (J (Fin g) R) q, w317136, w317136, ← sub_smul,
      w085907]⟩
variable (R) in
def w432238 (ι : Type) (n : ℕ) : (ι → R) →ₗ[R] Matrix ι (Fin (n + 1)) R where
  toFun := w321856 n
  map_add' := w846704
  map_smul' t p := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [w321856]
variable (R) in
def v597811 (n : ℕ) : (Fin n → R) →ₗ[R] w599178 (n + 1) R where
  toFun := v201174 0
  map_add' w w' := by rw [w423351, add_zero]
  map_smul' t w := by rw [w503833, mul_zero]; rfl
theorem w577047 {L : Submodule R (Fin n → R)} {s : w599178 (n + 1) R} :
    s ∈ Submodule.span R {(single 0 0 1 : w599178 (n + 1) R)} ⊔ L.map (v597811 R n) ↔ ∃ w ∈ L, ∃ a, s = v201174 a w := by
  have k : ∀ (a : R) (w : Fin n → R), a • (single 0 0 1 : w599178 (n + 1) R) + v597811 R n w = v201174 a w := fun a w => by
    rw [w085907]
    exact (w423351 a 0 0 w).trans (by rw [add_zero, zero_add])
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨w, hw, a, k a w⟩
  · rintro ⟨w, hw, a, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, k a w⟩
variable [CharZero R] {μ ν : Type}
theorem w794988 (s : Set (Matrix μ ν ℚ)) :
    w821985 R (Submodule.span ℚ s) = Submodule.span R ((fun A => A.map (Rat.cast : ℚ → R)) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨A, hA, rfl⟩
  show A.map (Rat.cast : ℚ → R) ∈ Submodule.span R _
  induction hA using Submodule.span_induction with
  | mem A h => exact Submodule.subset_span ⟨A, h, rfl⟩
  | zero => rw [Matrix.map_zero _ Rat.cast_zero]; exact zero_mem _
  | add A B _ _ a b => rw [Matrix.map_add _ Rat.cast_add]; exact add_mem a b
  | smul q A _ a =>
    rw [show (q • A).map (Rat.cast : ℚ → R) = (q : R) • A.map (Rat.cast : ℚ → R) by ext i j; simp]
    exact Submodule.smul_mem _ _ a
theorem w407574 (U V : Submodule ℚ (Matrix μ ν ℚ)) : w821985 R (U ⊔ V) = w821985 R U ⊔ w821985 R V := by
  rw [show U ⊔ V = Submodule.span ℚ ((U : Set _) ∪ V) by rw [Submodule.span_union, U.span_eq, V.span_eq], w794988,
    Set.image_union, Submodule.span_union]
  rfl
omit [CharZero R] in
theorem w133187 {ι : Type} (f : (ι → ℚ) →ₗ[ℚ] Matrix μ ν ℚ) (f' : (ι → R) →ₗ[R] Matrix μ ν R)
    (h : ∀ b, (f b).map (Rat.cast : ℚ → R) = f' fun i => (b i : R)) (B : Submodule ℚ (ι → ℚ)) :
    w821985 R (B.map f) = (w534672 R (B : Set (ι → ℚ))).map f' := by
  rw [w821985, w534672, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun b _ => h b)
theorem w088728 : w821985 R (w087680 n) = Submodule.span R {(single 0 0 1 : w599178 (n + 1) R)} := by
  rw [w087680, w794988, Set.image_singleton]
  congr 2
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [CharZero R] in
theorem v237384 {ι : Type} [Fintype ι] (x : ι → R) : x ∈ w534672 R ((⊤ : Submodule ℚ (ι → ℚ)) : Set (ι → ℚ)) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, trivial, funext fun j => ?_⟩)
  by_cases e : i = j <;> simp [e]
end
def w449706 (L : Submodule ℚ (Fin n → ℚ)) : Sub (n + 1) := w087680 n ⊔ L.map (v597811 ℚ n)
theorem w809524 {L : Submodule ℚ (Fin n → ℚ)} {s} : s ∈ w449706 L ↔ ∃ w ∈ L, ∃ a, s = v201174 a w := w577047
theorem w779936 {L : Submodule ℚ (Fin n → ℚ)} {s} :
    s ∈ w821985 ℂ (w449706 L) ↔ ∃ w ∈ w534672 ℂ (L : Set (Fin n → ℚ)), ∃ a, s = v201174 a w := by
  rw [w449706, w407574, w088728, w133187 (v597811 ℚ n) (v597811 ℂ n) fun b =>
    (w860917 (Rat.castHom ℂ) 0 b).trans (congrArg (fun a => v201174 a fun j => (b j : ℂ)) Rat.cast_zero)]
  exact w577047
theorem w536059 {B : Submodule ℚ (w613553 g → ℚ)} {v} :
    v ∈ w821985 ℝ (B.map (w432238 ℚ (w613553 g) n)) ↔ ∃ x ∈ w534672 ℝ (B : Set (w613553 g → ℚ)), w321856 n x = v := by
  rw [w133187 (w432238 ℚ (w613553 g) n) (w432238 ℝ (w613553 g) n) fun b => w556592 _ Rat.cast_zero b]
  rfl
theorem w881442 {𝔥 : Lie g} (h : w522554 𝔥) {B : Submodule ℚ (w613553 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B)
    (L : Submodule ℚ (Fin n → ℚ)) : w279396 𝔥 (B.map (w432238 ℚ (w613553 g) n)) (w449706 L) := by
  refine ⟨h, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨w, -, a, rfl⟩ := w809524.1 hS
    exact w581654 a w
  · rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨_, hB a ha b hb, (w217337 a b).symm⟩
  · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩
    exact w809524.2 ⟨0, zero_mem L, w485074 b b'⟩
theorem w020106 : Module.finrank ℚ ((⊤ : Submodule ℚ (w613553 g → ℚ)).map (w432238 ℚ (w613553 g) n)) = g + g := by
  rw [Submodule.map_top, LinearMap.finrank_range_of_inj (f := w432238 ℚ (w613553 g) n)
    fun p q e => funext fun i => congrFun (congrFun e i) 0]
  simp
theorem w546131 : Module.finrank ℚ (w449706 (⊤ : Submodule ℚ (Fin n → ℚ))) = n + 1 := by
  have : w449706 (⊤ : Submodule ℚ (Fin n → ℚ)) = LinearMap.range (diagonalLinearMap (Fin (n + 1)) ℚ ℚ) := by
    ext s
    rw [w809524]
    constructor
    · rintro ⟨w, -, a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, trivial, _, w152961 fun i j e => diagonal_apply_ne d e⟩
  rw [this, LinearMap.finrank_range_of_inj (f := diagonalLinearMap (Fin (n + 1)) ℚ ℚ) fun _ _ e => diagonal_injective e]
  simp
theorem w396869 (u : Fin n → ℂ) : ∃ k : Fin n → ℤ, w553964 (fun j => w221971 (u j)) = v201174 0 u + v201174 0 fun j => (k j : ℂ) := by
  choose k hk using fun j => Complex.exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (2 * Real.pi * I * u j)))
  refine ⟨k, ?_⟩
  rw [w423351, add_zero, w553964, v201174]
  congr 2
  funext j
  have : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [w221971, hk j, div_eq_iff this, Pi.add_apply]
  ring
theorem w158689 (o : Option {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) (s : w300491 (n + 1)) (k : Fin n → ℤ) :
    ex ((fun j => (v821038 o j : ℂ)) ⬝ᵥ (s + v201174 0 fun j => (k j : ℂ)) *ᵥ (fun j => (v821038 o j : ℂ)) / 2) =
      ex ((fun j => (v821038 o j : ℂ)) ⬝ᵥ s *ᵥ (fun j => (v821038 o j : ℂ)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℤ, (fun j => (v821038 o j : ℂ)) = fun j => (m j : ℂ) := by
    cases o with
    | none => exact ⟨0, funext fun j => by simp [v821038]⟩
    | some p =>
      refine ⟨fun j => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, funext fun j => ?_⟩
      by_cases e : j = p.1.1 ∨ j = p.1.2 <;> simp [v821038, e]
  rw [hm]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ j, m j.succ * k j * m j.succ, ?_⟩
  have : (fun j => (m j : ℂ)) ⬝ᵥ (v201174 0 fun j => (k j : ℂ)) *ᵥ (fun j => (m j : ℂ)) =
      2 * ((∑ j, m j.succ * k j * m j.succ : ℤ) : ℂ) := by
    simp only [v201174, dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_mulVec, dotProduct_add, this]
  ring
end U
end w228282.v542856
