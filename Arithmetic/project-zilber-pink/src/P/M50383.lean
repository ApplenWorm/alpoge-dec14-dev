import P.M99235
import P.M89270
import P.M59801
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex w810138 w810138.w645496 w810138.w645496.T IntermediateField
open W (w134706 v413262)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : w300491 g} {V : Fin m → v460876 g ℤ}
theorem w889190 (g : ℕ) {c : ℝ} (hc : 0 < c) : w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w856118 c)) (w399838.w930260.v836415 3) w399838.w930260.w943200 fun (C : ℕ) => ∀ (τ : w300491 g) (A : v460876 g ℤ) (N : ℕ), v354052 c τ → v886128 A ∈ w713764 τ → w576462 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  have io := w399838.w930260.w588642.w309973 (w399838.w930260.w241335.v463679 (le_refl (g + g)))
  obtain ⟨c', hc', w886459⟩ := w399838.w930260.w241335.w886459 g c hc
  obtain ⟨C, w407511⟩ := w399838.w930260.w241335.w407511 (w613553 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, w630743, w367541, -⟩ := (w550940 g).1 τ r.1
  replace w630743 : _ = _ := w630743
  have w917840 : w163463 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have w403562 := J_squared (Fin g) ℝ
  have ad : ∀ A : v460876 g ℤ, w163463 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (w163463 A)ᵀ * J _ ℝ) := fun A => by
    rw [← w917840, show (w163463 A)ᵀ = w163463 Aᵀ from rfl, ← w798397, ← w798397]
    exact Matrix.map_neg _ (by simp) _
  have w456038 : ∀ A : v460876 g ℤ, v886128 A ∈ w713764 τ → v886128 (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ w713764 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [w351777, transpose_mul, transpose_mul] at this
    change _ = _
    rw [w351777, ad]
    have w908106 : J (Fin g) ℝ * (w040329 τ)ᵀ + w040329 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (w040329 τ)ᵀ * w403562 + w403562 * w040329 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * w630743 * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (w163463 A)ᵀ * w630743 - w908106 * (w163463 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have w475049 : ∀ A : v460876 g ℤ, v886128 A ∈ w713764 τ → (w814766 τ)⁻¹ * (w163463 A)ᵀ * w814766 τ = w163463 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := w456038 A h
    rw [w351777] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (w163463 (-_)) w367541.det_pos.ne'.isUnit, w814766, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -w403562 * (w163463 A)ᵀ * J (Fin g) ℝ * w040329 τ
  refine (w407511 _ _ (N + 1) {A | v886128 A ∈ w713764 τ ∧ w576462 A ≤ N} (w886459 τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨w456038 A a1, le_of_eq_of_le ?_ a2⟩, (w475049 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, w475049 A hA.1, ← w798397, ← w351777, T.w378253, w340817, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [w576462, w576462, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem w641496 (base : w399838.w930260.w006228) (g : ℕ) {c : ℝ} (hc : 0 < c) : w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w856118 c)) (w399838.w930260.v836415 4) w399838.w930260.w943200 fun (κ : ℕ) => ∀ (τ : w300491 g) m (V : Fin m → v460876 g ℤ) (N : ℕ), v354052 c τ →
    (∀ k, v886128 (V k) ∈ w713764 τ ∧ w576462 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    w040329 τ ∈ Submodule.span ℝ (Set.range fun k => w163463 (V k)) → ∃ N', w632472 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := w889190 g hc
  have io := w399838.w930260.w588642.w309973 (w399838.w930260.w241335.v463679 (le_refl (g + g)))
  obtain ⟨b, Z⟩ := w399838.w930260.w241335.w020316 (w613553 g)
  obtain ⟨κ, H⟩ := w399838.w930260.w241335.w393090 (w393090 w085930 (w780352 w550940 w495906 w085930 w449285 w650836 w314442 w081541) w230523.Z.w617143) g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (w890549 g).2.1
  have ad : w668408 (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (w442435 w890549 _ _).ge ⟨a2, (s2 _).2 ((w550940 g).1 τ r.1).2.1⟩⟩
  have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
  have w838305 : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans w838305
  have t2 : w230523.v721114 (v512875 𝔰) ((N + 2) ^ b) := by
    convert (Z N w314287).2.1 _ (w307556 w550940 base (v560712 w550940) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * v886128 _ + v886128 _ * A = 0
    rw [← zero_sub, w660840, T.w851439, show v886128 (0 : v460876 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, w238469]
  obtain ⟨N', w747348, w583709⟩ := (H _ τ ((w764068 g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((v185148 C 1 w838305).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, w747348⟩,
    w583709.trans (T.up w838305 (by positivity) (T.up w838305 (by positivity) le_rfl b) κ)⟩
end w581521.w926680.T
