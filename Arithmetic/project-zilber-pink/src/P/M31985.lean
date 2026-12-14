import P.M95580
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w876484 (C k : ℕ) : ∃ c : ℕ, ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
theorem w507898 {m n : Type} {x : Matrix m n ℤ} {N : ℕ} : w488775 (N : ℝ) x ↔ ∀ i j, |x i j| ≤ N := by
  simp only [w488775, Int.norm_eq_abs]; norm_cast
theorem row {R : Type} [CommRing R] (A : v460876 g ℤ) (x : w613553 g × w613553 g → R) (p : w613553 g × w613553 g) :
    ∑ k, ((w411305 A p k : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * w527224.G.v482476 x - w527224.G.v482476 x * A.map (Int.cast : ℤ → R)) p.1 p.2 := by
  rw [← w868788, ← show (w411305 A).map (Int.cast : ℤ → R) = w411305 (A.map (Int.cast : ℤ → R)) from w248230 (Int.castRingHom R) A]; rfl
theorem w170027 {R : Type} [CommRing R] (A : v460876 g ℤ) (x : w613553 g × w613553 g → R) :
    ∑ k : w613553 g × w613553 g, ((A k.2 k.1 : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * w527224.G.v482476 x).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
theorem w305373 (l1 : v804937) {τ : w300491 g} (hτ : τ ∈ w499241 g) {ε φ : v460876 g ℝ} {b : ℝ} (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε) (c1 : ε * w040329 τ = w040329 τ * ε) (c2 : φ * w040329 τ = w040329 τ * φ) (hb : w488775 b φ) :
    2 * |(φ * ε).trace| ≤ Fintype.card (w613553 g) + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (b * b)) := by
  have t1 : ∀ y, (εᵀ * J (Fin g) ℝ * y * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [e2, mul_assoc (J (Fin g) ℝ) ε y, w168913, trace_mul_comm]
  have t2 : ∀ y, (yᵀ * J (Fin g) ℝ * ε * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [mul_assoc yᵀ, ← e2, ← mul_assoc, mul_assoc, J_squared, ← transpose_mul, mul_neg, mul_one, trace_neg,
      trace_transpose, trace_mul_comm]
  have a := (w246079 l1 hτ (z := ε + φ) (by rw [add_mul, mul_add, c1, c2])).1
  have b' := (w246079 l1 hτ (z := ε - φ) (by rw [sub_mul, mul_sub, c1, c2])).1
  have c := (w246079 l1 hτ (z := ε - 1) (by rw [sub_mul, mul_sub, c1, one_mul, mul_one])).1
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub, t1, t2, e1] at a b' c
  simp only [transpose_one, one_mul, mul_one, J_squared, trace_neg, trace_one] at c
  have d := abs_le.1 (w953059 (w267958 (w924198 (w292773 hb)) (w924198 hb)))
  rw [← mul_assoc _ φ] at d
  cases abs_cases (φ * ε).trace <;> linarith [d.1]

theorem w649658 (l1 : v804937) (w811750 : w690693) (g : ℕ) : ∃ c : ℕ, ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : v460876 g ℚ), w810138.w668408 𝔥 τ →
    w591806 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : v460876 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : v460876 g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      w488775 ((N + 2) ^ c : ℕ) e ∧ v886128 e = (q : ℚ) • ε := by
  obtain ⟨c₁, w811750⟩ := w811750 (w613553 g × w613553 g)
  set n := Fintype.card (w613553 g)
  obtain ⟨c₂, h2⟩ := w876484 (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, fun 𝔥 τ N ε ad sp e1 e2 w694113 w033666 => ?_⟩
  let ι := {A : v460876 g ℤ // w488775 N A ∧ v886128 A ∈ 𝔥} × (w613553 g × w613553 g)
  have cm : ∀ X : v460876 g ℚ, (∀ i : ι, (v886128 i.1.1 * X - X * v886128 i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, w507898.2 b, a⟩, (i, j))) (sp hA))
  have w175595 : ∀ X : v460876 g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → w292559 ℝ X * w040329 τ = w040329 τ * w292559 ℝ X := fun X h =>
    sub_eq_zero.1 (w480038 (U := ⊥) (fun A hA => by
      change w292559 ℝ X * w292559 ℝ A - w292559 ℝ A * w292559 ℝ X = 0
      rw [← w838420, ← w838420, h A hA, sub_self]) _ ad.2.2)
  have w747348 : ∀ (i : ι) k, |w411305 i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    w507898.1 (by push_cast; exact w874914 i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have w042049 : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have w182631 : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have w682313 : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : v460876 g ℤ // w488775 P φ ∧ ∀ A ∈ 𝔥, A * v886128 φ = v886128 φ * A}
  have w926895 : w292559 ℝ ε * w292559 ℝ ε = w292559 ℝ ε := by rw [← w838420, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * w292559 ℝ ε).trace := fun φ =>
    w107632.w936535 φ.1 (w292559 ℝ ε) (v886128 φ.1 * ε).trace (by
      rw [← w351777]; change _ * (w292559 ℝ _ * _) = w292559 ℝ _ * _
      rw [← w838420, ← w838420, ← mul_assoc, ← w033666 _ φ.2.2, mul_assoc, e1]) (by rw [← w062407, w838420, ← w351777]; rfl)
  choose y hy using ex
  obtain ⟨q, z, w087246, w105579, w358612, w862949⟩ := (w811750 (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => w411305 i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (w747348 i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (w507898.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := w305373 l1 ad.1 w926895 (by rw [← w796599, ← w838420, ← e2, w838420]; rfl) (w175595 ε w694113)
          (w351777 φ.1 ▸ w175595 _ φ.2.2) (w001993.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨w427383 (w292559 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← w351777]; change (w292559 ℝ (v886128 i.1.1) * w292559 ℝ ε - w292559 ℝ ε * w292559 ℝ (v886128 i.1.1)) _ _ = _
        rw [← w838420, ← w838420, w694113 _ i.1.2.2]; simp
      · exact (w170027 φ.1 _).trans (hy φ).symm⟩
  have w684624 : ∀ z : w613553 g × w613553 g → ℤ, (∀ i : ι, ∑ k, w411305 i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * v886128 (w527224.G.v482476 z) = v886128 (w527224.G.v482476 z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left w182631 _
  refine ⟨q, w527224.G.v482476 z, w087246, w105579.trans le, w507898.2 fun i j => (w358612 (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (v886128 (w527224.G.v482476 z) - (q : ℚ) • ε) = (v886128 (w527224.G.v482476 z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, w694113 A hA, w684624 z (fun i => by simpa using w862949 (.inl i)) A hA]
  have d2 : ∀ φ : ι', (v886128 φ.1 * (v886128 (w527224.G.v482476 z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have w456038 : (v886128 φ.1 * v886128 (w527224.G.v482476 z)).trace = q * y φ :=
      (w170027 φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast w862949 (.inr φ))
    have w475049 : (v886128 φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← w062407, w838420, Rat.cast_intCast, hy, ← w351777]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, w456038, w475049, smul_eq_mul, sub_self]
  generalize v886128 (w527224.G.v482476 z) - (q : ℚ) • ε = δ at *
  let f : (w613553 g × w613553 g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨w527224.G.v482476, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, w247127, w187560, rfl⟩
        exact d2 ⟨w527224.G.v482476 w, w507898.2 fun i j => (w247127 (i, j)).trans (by exact_mod_cast p2), w684624 w w187560⟩)
    ((w811750 ι (2 * N) (fun i => w411305 i.1.1 i.2) 0 fun i => ⟨by simp, w747348 i⟩).1 (w427383 (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have w513829 := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold w238469 at s
      change (v886128 i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * v886128 i.1.1) _ _ = 0
      generalize v886128 i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + w513829 * A * j * δᵀ * j
          + j * Aᵀ * w513829 * δᵀ * j]
      rfl)
  refine w337954 (K := ℝ) (((w246079 l1 ad.1 (w175595 δ d1)).2 ?_).trans w884746.symm)
  have := w062407 (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, w838420, w838420, w838420, w796599, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this

end w228282.w642562.G
