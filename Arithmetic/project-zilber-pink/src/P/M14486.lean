import Mathlib
import P.M52385
import P.M19542
import P.M61749
set_option autoImplicit false

namespace w810138
open Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul_ratCast A B

private lemma w461544 (A B : v460876 g ℚ) : toR (A - B) = toR A - toR B :=
  Matrix.map_sub _ (fun a b => Rat.cast_sub a b) A B

private lemma w083930 (A B : v460876 g ℚ) : toR (A + B) = toR A + toR B :=
  Matrix.map_add _ (fun a b => Rat.cast_add a b) A B

private lemma w012171 (A : v460876 g ℚ) : toR Aᵀ = (toR A)ᵀ :=
  Matrix.transpose_map

private lemma w454808 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toR, Matrix.J, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma w504607 (i j : Fin g ⊕ Fin g) :
    toR (single i j (1 : ℚ)) = single i j (1 : ℝ) := by
  ext a b
  simp [toR, Matrix.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma w858037 (M : v460876 g ℝ) (h : ∀ C : v460876 g ℚ, (toR C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [w504607, trace_single_mul, one_smul] at hij
  simpa using hij

private lemma w343443 (M : v460876 g ℚ) (h : ∀ C : v460876 g ℚ, (C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [trace_single_mul, one_smul] at hij
  simpa using hij

private lemma w272524 {R : Type} [CommRing R] (A B X : v460876 g R) :
    ((A * B - B * A) * X).trace = (B * (X * A - A * X)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc B A X]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm (B * X) A, Matrix.mul_assoc]

private lemma w709402 {R : Type} [CommRing R] (A B : v460876 g R) :
    ((Bᵀ * (J (Fin g) R)ᵀ + B * J (Fin g) R) * A).trace =
      (B * (Aᵀ * J (Fin g) R + J (Fin g) R * A)).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc B (J (Fin g) R) A]
  congr 1
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

private lemma w594879 (𝔩 : Lie g) (T : Set (v460876 g ℚ))
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : v460876 g ℝ) :
    Y ∈ w398963 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have w181343 : (𝔩 : Set (v460876 g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := Set.ext hT
  show Y ∈ w600514 (𝔩 : Set (v460876 g ℚ)) ↔ _
  rw [w181343]
  exact (w495906 g).2.1 T Y

private lemma w892713 (𝔩 : Lie g) :
    ∃ T : Set (v460876 g ℚ), ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  obtain ⟨T, hT⟩ := ((w495906 g).1 𝔩.toSubmodule).2
  exact ⟨T, fun A => by simpa using hT A⟩

private lemma w122665 (𝒮 : Set (Lie g)) : w398963 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, w398963 𝔥 := by
  choose T hT using fun 𝔥 : Lie g => w892713 𝔥
  have h : ∀ A, A ∈ sInf 𝒮 ↔ ∀ B ∈ ⋃ 𝔥 ∈ 𝒮, T 𝔥, (B * A).trace = 0 := by
    intro A
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf]
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_iUnion, hT]
    exact ⟨fun h B ⟨𝔥, w707706, hB⟩ => h 𝔥 w707706 B hB, fun h 𝔥 w707706 B hB => h B ⟨𝔥, w707706, hB⟩⟩
  ext Y
  simp only [Submodule.mem_iInf, w594879 _ _ h, w594879 _ _ (hT _), Set.mem_iUnion]
  exact ⟨fun h 𝔥 w707706 B hB => h B ⟨𝔥, w707706, hB⟩, fun h B ⟨𝔥, w707706, hB⟩ => h 𝔥 w707706 B hB⟩

private def w001244 (g : ℕ) : Lie g where
  carrier := {A | w238469 A}
  zero_mem' := by simp [w238469]
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, w238469] at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq, w238469] at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, w238469, Ring.lie_def] at *
    have hA' : Aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * A) := eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * B) := eq_neg_of_add_eq_zero_left hB
    have h1 : Bᵀ * (Aᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * B * A := by
      rw [hA', Matrix.mul_neg, ← Matrix.mul_assoc, hB', Matrix.neg_mul, neg_neg]
    have h2 : Aᵀ * (Bᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * A * B := by
      rw [hB', Matrix.mul_neg, ← Matrix.mul_assoc, hA', Matrix.neg_mul, neg_neg]
    rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel

private lemma w991521 (A : v460876 g ℚ) : A ∈ w001244 g ↔ w238469 A := Iff.rfl

private lemma w470082 (A : v460876 g ℚ) : A ∈ w001244 g ↔
    ∀ C ∈ Set.range fun B : v460876 g ℚ => Bᵀ * (J (Fin g) ℚ)ᵀ + B * J (Fin g) ℚ, (C * A).trace = 0 := by
  rw [w991521, w238469, Set.forall_mem_range]
  simp only [w709402]
  exact ⟨fun h B => by rw [h, Matrix.mul_zero, trace_zero], w343443 _⟩

private lemma w485308 (Y : v460876 g ℝ) : Y ∈ w398963 (w001244 g) ↔ w238469 Y := by
  rw [w594879 _ _ w470082, Set.forall_mem_range, w238469]
  simp only [w083930, w229953, w012171, w454808, w709402]
  exact ⟨w858037 _, fun h B => by rw [h, Matrix.mul_zero, trace_zero]⟩

private lemma w498367 (𝔩 : Lie g) (Y : v460876 g ℝ) :
    Y ∈ w398963 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ w398963 𝔩 := by
  obtain ⟨T, hT⟩ := w892713 𝔩
  have hN : ∀ X, X ∈ 𝔩.normalizer ↔
      ∀ C ∈ {C | ∃ A ∈ 𝔩, ∃ B ∈ T, C = A * B - B * A}, (C * X).trace = 0 := by
    intro X
    rw [LieSubalgebra.mem_normalizer_iff]
    simp only [Ring.lie_def, hT, Set.mem_ofPred_eq]
    constructor
    · rintro h C ⟨A, hA, B, hB, rfl⟩
      rw [w272524]
      exact h A hA B hB
    · intro h A hA B hB
      rw [← w272524]
      exact h _ ⟨A, hA, B, hB, rfl⟩
  rw [w594879 _ _ hN]
  simp only [w594879 _ _ hT, Set.mem_ofPred_eq]
  constructor
  · intro h A hA B hB
    rw [← w272524, ← w229953, ← w229953, ← w461544]
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h C ⟨A, hA, B, hB, rfl⟩
    rw [w461544, w229953, w229953, w272524]
    exact h A hA B hB

private lemma w090196 (T : Set (v460876 g ℚ)) : ∃ 𝔷 : Lie g,
    (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
      ∀ Y, Y ∈ w398963 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y := by
  let 𝔷 : Lie g :=
    { carrier := {A | ∀ B ∈ T, A * B = B * A}
      zero_mem' := by simp
      add_mem' := by
        intro A A' hA hA' B hB
        rw [Matrix.add_mul, Matrix.mul_add, hA B hB, hA' B hB]
      smul_mem' := by
        intro c A hA B hB
        rw [Matrix.smul_mul, Matrix.mul_smul, hA B hB]
      lie_mem' := by
        intro A A' hA hA' B hB
        simp only [Ring.lie_def]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hA' B hB, ← Matrix.mul_assoc, hA B hB,
          Matrix.mul_assoc A' A B, hA B hB, ← Matrix.mul_assoc, hA' B hB, Matrix.mul_assoc,
          Matrix.mul_assoc] }
  have hmem : ∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A := fun A => Iff.rfl
  have w592256 : ∀ A, A ∈ 𝔷 ↔
      ∀ D ∈ {D | ∃ B ∈ T, ∃ C : v460876 g ℚ, D = B * C - C * B}, (D * A).trace = 0 := by
    intro A
    rw [hmem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h D ⟨B, hB, C, rfl⟩
      rw [w272524, h B hB, sub_self, Matrix.mul_zero, trace_zero]
    · intro h B hB
      rw [← sub_eq_zero]
      exact w343443 _ fun C => by
        rw [← w272524]
        exact h _ ⟨B, hB, C, rfl⟩
  refine ⟨𝔷, hmem, fun Y => ?_⟩
  rw [w594879 _ _ w592256]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    rw [← sub_eq_zero]
    exact w858037 _ fun C => by
      rw [← w272524, ← w229953, ← w229953, ← w461544]
      exact h _ ⟨B, hB, C, rfl⟩
  · rintro h D ⟨B, hB, C, rfl⟩
    rw [w461544, w229953, w229953, w272524, h B hB, sub_self, Matrix.mul_zero, trace_zero]

theorem w890549 : w129794 := by
  intro g
  refine ⟨w122665, ⟨w001244 g, w991521, w485308⟩,
    w498367, w090196, fun τ hτ => ?_⟩
  have hcx : ∀ 𝔥 ∈ {𝔥 : Lie g | w040329 τ ∈ w398963 𝔥}, w040329 τ ∈ w398963 𝔥 := fun 𝔥 h => h
  have hmt : w040329 τ ∈ w398963 (v804134 τ) := by
    show w040329 τ ∈ w398963 (sInf {𝔥 : Lie g | w040329 τ ∈ w398963 𝔥})
    rw [w122665]
    simpa only [Submodule.mem_iInf] using hcx
  have w217862 : w040329 τ ∈ w398963 (w001244 g) :=
    (w485308 _).2 ((w550940 g).1 τ hτ).2.1
  refine ⟨⟨hτ, fun A hA => (w991521 A).1
    ((sInf_le (show w001244 g ∈ {𝔥 : Lie g | w040329 τ ∈ w398963 𝔥} from w217862) : v804134 τ ≤ _) hA), hmt⟩, fun 𝔥 h => sInf_le h⟩

end w810138
