import P.M04601

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
open Lie (v298013)
variable {n l p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : w427199 n A} {x y Z Z' : w295602 n A}

theorem v062926 {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A)
    (h : ∀ k v v', (∀ i, v i - v' i ∈ I ^ k) → ∀ i, T v i - T v' i ∈ I ^ (k + 1)) : ∃! v, T v = v := by
  have m : ∀ k (a b : A), a ≡ b [SMOD (I ^ k • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ k := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have z : ∀ v v' : ι → A, (∀ k i, v i - v' i ∈ I ^ k) → v = v' := fun v v' e => funext fun i => sub_eq_zero.1
    (IsHausdorff.haus (I := I) inferInstance _ fun k => (m k _ _).2 ((sub_zero (v i - v' i)).symm ▸ e k i))
  have it : ∀ k v v' i, T^[k] v i - T^[k] v' i ∈ I ^ k := fun k v v' => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h k _ _ ih
  choose v w573381 using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => T^[k] 0 i) fun {a b} e => (m _ _ _).2 (by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Function.iterate_add_apply]; exact it a _ _ i)
  have e : T v = v := z _ _ fun k i => Ideal.pow_le_pow_right k.le_succ (by
    have := sub_mem ((m _ _ _).1 (w573381 i (k + 1))) (h k _ _ (fun i => (m _ _ _).1 (w573381 i k)) i)
    rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this)
  exact ⟨v, e, fun w q => z _ _ fun k i => by
    simpa only [Function.iterate_fixed q, Function.iterate_fixed e] using it k w v i⟩
theorem v757872 {K P P' Q Q' : w427199 n A} (u : IsUnit K.det) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  have v := (isUnit_iff_isUnit_det K).2 u
  exact ⟨fun h => v.mul_left_cancel (by rw [← e2, ← e1, h]), fun h => transpose_injective (v.mul_right_cancel (by rw [e2, e1, h]))⟩
theorem w771572 (a : w231902 H Λ g) : gᵀ * w825663 H.L A = w825663 H.L A * g⁻¹ :=
  (mul_nonsing_inv_cancel_right g _ (w433939 a)).symm.trans (congrArg (· * g⁻¹) (L.w954675.w825663 a.1.2 (mul_nonsing_inv _ (w433939 a))))
theorem w303802 (a : w135607 H μ Λ Z) : v139598 H μ A *ᵥ Z = Z := funext fun i => by
  by_cases z : Z i = 0
  · simp [v139598, mulVec_diagonal, z]
  · simp [v139598, mulVec_diagonal, (a i z).1]
theorem w664606 (e : v139598 H μ A *ᵥ Z = Z) (a : w734571 H Λ Z) : w135607 H μ Λ Z := fun i z =>
  ⟨by_contra fun c => z (by rw [← e]; simp [v139598, mulVec_diagonal, c]), a i z⟩
theorem w582716 : v879687 H μ g * v139598 H μ A = v139598 H μ A * g * v139598 H μ A ∧ v139598 H μ A * v879687 H μ g = v139598 H μ A * g * v139598 H μ A := by
  rw [v879687, add_mul, mul_add, sub_mul, mul_sub, mul_assoc _ _ (v139598 H μ A), ← mul_assoc (v139598 H μ A) (_ * g), ← mul_assoc _ _ g, v747052]
  simp
theorem w742159 (τ : A →+* B) : (v139598 H μ A).map τ = v139598 H μ B := (diagonal_map (map_zero τ)).trans (by simp [v139598, apply_ite τ])
theorem w745825 (τ : A →+* B) : (v879687 H μ g).map τ = v879687 H μ (g.map τ) := by
  have : τ.mapMatrix (v139598 H μ A) = v139598 H μ B := w742159 τ
  show τ.mapMatrix _ = _
  rw [v879687, map_add, map_mul, map_mul, map_sub, map_one, this]; rfl
theorem w212768 (u : IsUnit (v879687 H μ g)) (τ : A →+* B) : IsUnit (v879687 H μ (g.map τ)) := by
  rw [← w745825]; exact u.map τ.mapMatrix
theorem w841299 {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := Ideal.mem_jacobson_bot.1 (j (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I 1 from e))) 1
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using this)
variable (p H μ) in
def v156606 (f : w427199 n A) : w427199 n A := of fun i j => (p : A) ^ (H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ).toNat * f i j
theorem w401351 (τ : A →+* B) : (v156606 p H μ f).map τ = v156606 p H μ (f.map τ) := Matrix.ext fun _ _ => by simp [v156606]
theorem w493196 {S} (a : w467740 H S f) : w467740 H S (v156606 p H μ f) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem w963761 : w644965 H μ (w237790 p H μ A * g) = (v879687 H (-μ) g).det := by
  rw [twoBlockTriangular_det _ (fun i => H.wt i ⬝ᵥ μ = 1) fun i a j b => by
    simp [v879687, v139598, a, one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a)), diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a))],
    show toSquareBlockProp (v879687 H (-μ) g) (fun i => ¬ H.wt i ⬝ᵥ μ = 1) = 1 from Matrix.ext fun i j => by
      simp [v879687, v139598, toSquareBlockProp_def, i.2, one_apply, diagonal_apply, Subtype.ext_iff], det_one, mul_one]
  exact congrArg det (Matrix.ext fun i j => by
    simp [v879687, v139598, w237790, toSquareBlockProp_def, i.2, j.2, one_apply, diagonal_apply])

namespace w161820
variable (G : w161820 H μ A)
include G
theorem w591590 : w925180 H μ f ↔ v139598 H μ A * f * v139598 H μ A = v139598 H μ A * f ∧ v139598 H (-μ) A * (f * v139598 H (-μ) A) = f * v139598 H (-μ) A := by
  simp only [w925180, ← Matrix.ext_iff, ← forall_and, v139598, diagonal_mul, mul_diagonal, dotProduct_neg, neg_inj]
  refine forall₂_congr fun i j => ?_
  obtain ⟨a, b⟩ := abs_le.1 (G.w i)
  obtain ⟨c, d⟩ := abs_le.1 (G.w j)
  generalize H.wt i ⬝ᵥ μ = u at *
  generalize H.wt j ⬝ᵥ μ = v at *
  interval_cases u <;> interval_cases v <;> simp [eq_comm]
theorem w749617 : v139598 H μ A *ᵥ G.h = 0 := funext fun i => by
  by_cases z : G.h i = 0
  · simp [v139598, mulVec_diagonal, z]
  · simp [v139598, mulVec_diagonal, show H.wt i = 0 from G.w337343 i z]
theorem w767007 (a : w925180 H μ f) : v139598 H μ A *ᵥ f *ᵥ G.h = 0 := by
  rw [mulVec_mulVec, ← (G.w591590.1 a).1, ← mulVec_mulVec, w749617, mulVec_zero]
theorem w057009 (a : w231902 H Λ f) (u : IsUnit (v879687 H μ f)) (z : v139598 H μ A *ᵥ f *ᵥ G.h = 0) : w925180 H μ f := by
  have y : w925180 H μ (ad H.L A (f *ᵥ G.h)) := w801746.2 (w734571.ad fun i e => by
    have : H.wt i ⬝ᵥ μ ≠ -1 := fun c => e (by simpa [v139598, mulVec_diagonal, c] using congrFun z i)
    have := abs_le.1 (G.w i)
    show 0 ≤ _ ⬝ᵥ μ
    omega)
  have w223984 := (G.w591590.1 y).1
  have e := a.1.2 G.h
  rw [G.w371642] at e
  have d : w601201 H μ A * v139598 H μ A = -v139598 H μ A := by
    rw [w601201, v139598, diagonal_mul_diagonal, diagonal_neg]; congr; ext i; split_ifs with c <;> simp [*]
  have y2 : v139598 H μ A * ad H.L A (f *ᵥ G.h) = -v139598 H μ A := u.mul_right_cancel (by
    rw [← w223984, mul_assoc, neg_mul, w582716.2, ← mul_assoc, ← mul_assoc, w223984, mul_assoc _ _ f, ← e, mul_assoc, mul_assoc, d,
      mul_neg, mul_neg, mul_assoc])
  have w501625 : v139598 H μ A * f * w601201 H μ A = -(v139598 H μ A * f) := by rw [mul_assoc, e, ← mul_assoc, y2, neg_mul]
  have w822701 : v139598 H μ A * f * v139598 H μ A = v139598 H μ A * f := by
    generalize v139598 H μ A * f = M at w501625
    ext i j
    have := congrFun₂ w501625 i j
    obtain ⟨c, d⟩ := abs_le.1 (G.w j)
    simp only [w601201, v139598, mul_diagonal, Matrix.neg_apply] at this ⊢
    generalize H.wt j ⬝ᵥ μ = v at *
    interval_cases v
    · simp
    · simpa [eq_comm] using this
    · rw [Int.cast_one] at this
      simp only [Int.reduceNeg, reduceCtorEq, reduceIte]
      linear_combination (-Ring.inverse 2) * this + M i j * G.v224196
  refine G.w591590.2 ⟨w822701, (v757872 G.k w058631 w058631 (w771572 a)).2 (u.mul_left_cancel ?_)⟩
  rw [← mul_assoc, ← mul_assoc, w582716.1, w822701, mul_nonsing_inv_cancel_right _ _ (w433939 a), v747052]
theorem w048372 (a : w135607 H μ Λ Z) : ex H Z * v139598 H μ A = v139598 H μ A := Matrix.ext_of_mulVec_single fun j => by
  rw [← mulVec_mulVec]
  exact G.w018129 (Λ := ⊤) (fun i e => ⟨(a i e).1, trivial⟩) (w664606 (by rw [mulVec_mulVec, v747052]) fun _ _ => trivial)
theorem w680844 (a : w231902 H Λ g) (u : IsUnit (v879687 H μ g)) (z : w135607 H μ Λ Z) :
    w925180 H μ (g * ex H Z) ↔ v879687 H μ g *ᵥ Z = -(v139598 H μ A *ᵥ g *ᵥ G.h) := by
  have e : v139598 H μ A *ᵥ (g * ex H Z) *ᵥ G.h = v879687 H μ g *ᵥ Z + v139598 H μ A *ᵥ g *ᵥ G.h := by
    rw [← mulVec_mulVec, G.w587601 z, mulVec_add, mulVec_add, add_comm, ← w303802 z, mulVec_mulVec Z (v879687 H μ g), w582716.1,
      ← mulVec_mulVec, ← mulVec_mulVec]
  rw [eq_neg_iff_add_eq_zero, ← e]
  exact ⟨G.w767007, G.w057009 (w939312 a (G.w107602 z)) (by rwa [v879687, mul_assoc, mul_assoc, G.w048372 z, ← mul_assoc])⟩
theorem w269268 (a : w467740 H Λ g) (u : IsUnit (v879687 H μ g)) (b : w467740 H Λ k) : w135607 H μ Λ ((v879687 H μ g)⁻¹ *ᵥ v139598 H μ A *ᵥ k *ᵥ G.h) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have s : w467740 H Λ (v139598 H μ A) := w752984 Λ.zero_mem _
  have q : ∀ a ∈ (Λ : Set (Fin l → ℤ)), ∀ b ∈ (Λ : Set (Fin l → ℤ)), a + b ∈ (Λ : Set (Fin l → ℤ)) :=
    fun _ s _ t => Λ.add_mem s t
  have s1 : w467740 H Λ (1 - v139598 H μ A) := by rw [v139598, ← diagonal_one, diagonal_sub]; exact w752984 Λ.zero_mem _
  have w407511 : w467740 H Λ (v879687 H μ g) := ((s.mul a q).mul s q).add s1
  have s2 : w467740 H Λ (v879687 H μ g)⁻¹ := w467740.v308409 Λ.toAddSubmonoid w407511 d
  have w624511 : w734571 H Λ G.h := fun i h => by rw [show H.wt i = 0 from G.w337343 i h]; exact Λ.zero_mem
  have e : v139598 H μ A * ((v879687 H μ g)⁻¹ * v139598 H μ A) = (v879687 H μ g)⁻¹ * v139598 H μ A := u.mul_left_cancel (by
    rw [← mul_assoc, w582716.1.trans w582716.2.symm, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, v747052])
  refine w664606 ?_ (s2.v481252 (s.v481252 (b.v481252 w624511 q) q) q)
  generalize k *ᵥ G.h = v
  rw [mulVec_mulVec v, mulVec_mulVec v, e]
theorem w641148 (a : w231902 H Λ g) (u : IsUnit (v879687 H μ g)) : ∃! Z, w135607 H μ Λ Z ∧ w925180 H μ (g * ex H Z) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have z : w135607 H μ Λ _ := w734571.v480196 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (G.w269268 a.2 u a.2)
  have b := fun Z => G.w680844 (Z := Z) a u
  generalize v139598 H μ A *ᵥ g *ᵥ G.h = v at z b
  refine ⟨_, ⟨z, (b _ z).2 (by rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec])⟩, fun Z h => ?_⟩
  rw [← mulVec_neg, ← (b Z h.1).1 h.2, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec]
theorem w814055 (a : w231902 H Λ g) (h : w925180 H μ g) : IsUnit (v879687 H μ g) := (isUnit_iff_isUnit_det _).2 <| isUnit_det_of_right_inverse (B := v879687 H μ g⁻¹) (by
  rw [v879687, v879687, (G.w591590.1 h).1, add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, (G.w591590.1 h).1,
    mul_nonsing_inv_cancel_right _ _ (w433939 a), ← (G.w591590.1 h).1]
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, v747052, (G.w591590.1 h).1]
  abel)
theorem w658578 {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) (h : IsUnit (v879687 H μ (g.map (Ideal.Quotient.mk I)))) : IsUnit (v879687 H μ g) :=
  (isUnit_iff_isUnit_det _).2 (w841299 j (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, w745825]; exact (isUnit_iff_isUnit_det _).1 h))
theorem w327616 (a : w231902 H Λ g) (u : IsUnit (v879687 H (-μ) g).det) : IsUnit (v879687 H μ g⁻¹) := by
  have : (v879687 H (-μ) g)ᵀ * w825663 H.L A = w825663 H.L A * v879687 H μ g⁻¹ := by
    rw [v879687, v879687, transpose_add, transpose_mul, transpose_mul, transpose_sub, transpose_one, add_mul, sub_mul, mul_assoc, mul_assoc,
      w058631, ← mul_assoc gᵀ, w771572 a, ← mul_assoc, ← mul_assoc, w058631, mul_add, mul_sub, one_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, mul_comm] at this
  exact (isUnit_iff_isUnit_det _).2 (G.k.mul_left_cancel this ▸ u)
theorem w100519 {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : w231902 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) : ∃! Z, w135607 H μ Λ Z ∧ w925180 H μ (g * ex H (π • Z)) := by
  have G' := G.map (Ideal.Quotient.mk (Ideal.span {π}))
  have h' : w925180 H μ (g.map (Ideal.Quotient.mk (Ideal.span {π}))) := fun i j e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i j e))
  have u' := G'.w814055 (w179757 a _) h'
  obtain ⟨Z, ⟨z, e⟩, u⟩ := G.w641148 a (G.w658578 ((Ideal.span_singleton_le_iff_mem _).2 j) u')
  have := (G'.w641148 (w179757 a _) u').unique (y₂ := 0) ⟨w734571.map (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z _, by
    rw [← G.w477719, ← Matrix.map_mul]; exact w384863 e _⟩ ⟨fun _ e => (e rfl).elim, by rwa [w287139, mul_one]⟩
  choose Y hY using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this i))
  obtain rfl : Z = π • Y := funext hY
  exact ⟨Y, ⟨fun i c => z i fun q => c (r.left.mul_left_eq_zero_iff.1 q), e⟩, fun Y' h => funext fun i => r.left
    (congrFun (u (π • Y') ⟨w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) h.1 π, h.2⟩) i)⟩
theorem w462013 (x : w295602 n A) : (p : A) • (w237790 p H μ A * ad H.L A x) = ad H.L A (w237790 p H μ A *ᵥ x) * w237790 p H μ A := by
  rw [← smul_mul_assoc, w237790, ← diagonal_smul]
  refine w454723 (μ := μ) _ _ _ (fun q i j e => ?_) x
  have := abs_le.1 (G.w q); have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]
  congr 1; omega
theorem w020439 : w237790 p H μ A * w237790 p H (-μ) A = (p : A) ^ 2 • 1 := by
  rw [w237790, w237790, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr; ext i
  have := abs_le.1 (G.w i)
  rw [← pow_add, dotProduct_neg]; congr 1; omega
theorem w914984 {s : ℤ} {a b : ℕ} (z : w734571 H {v | v ⬝ᵥ μ = s} Z) (e : s + b = a) :
    (p : A) ^ a • (w237790 p H μ A * ad H.L A Z) = (p : A) ^ b • (ad H.L A Z * w237790 p H μ A) := Matrix.ext fun i j => by
  by_cases c : ad H.L A Z i j = 0
  · simp [w237790, c]
  have := z.ad i j c
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct, w237790, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at *
  rw [mul_comm (ad H.L A Z i j), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2; omega
theorem w044714 (z : w135607 H μ Λ Z) : w237790 p H μ A * ex H Z = ex H ((p : A) • Z) * w237790 p H μ A := by
  have := G.w914984 (p := p) (a := 0) (b := 1) (fun i e => (z i e).1) rfl
  rw [pow_zero, one_smul, pow_one, ← smul_mul_assoc, ← L.w758509] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (w237790 p H μ A), this, mul_assoc]
theorem w464134 (z : w135607 H (-μ) Λ Z) : ex H Z * w237790 p H μ A = w237790 p H μ A * ex H ((p : A) • Z) := by
  have := G.w914984 (p := p) (s := 1) (a := 1) (b := 0) (fun i e => neg_inj.1 ((dotProduct_neg _ _).symm.trans (z i e).1)) rfl
  rw [pow_zero, one_smul, pow_one, ← mul_smul_comm, ← L.w758509] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (w237790 p H μ A), this, mul_assoc]
theorem w169585 (a : w925180 H μ f) : f * w237790 p H μ A = w237790 p H μ A * v156606 p H μ f := Matrix.ext fun i j => by
  rw [w237790, mul_diagonal, diagonal_mul, v156606, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
theorem w852985 (r : IsRegular (p : A)) (a : w231902 H Λ g) (e : g * w237790 p H μ A = w237790 p H μ A * g') : w231902 H Λ g' := by
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm, w237790, det_diagonal, Finset.prod_pow_eq_pow_sum] at d
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 ((r.pow _).left d ▸ w433939 a), fun x => w771491 (H := H) (μ := μ) r (w766342 r ?_)⟩,
    fun i j c => a.2 i j fun z => c ((r.pow _).left.mul_left_eq_zero_iff.1 ((diagonal_mul _ g' i j).symm.trans
      ((congrFun₂ e i j).symm.trans ((mul_diagonal _ g i j).trans (by rw [z, zero_mul])))))⟩
  rw [← mul_assoc, ← e, mul_assoc, ← mul_smul_comm, G.w462013, ← mul_assoc, a.1.2, mulVec_mulVec, mul_assoc, e, ← mul_assoc,
    ← mulVec_mulVec, ← G.w462013, smul_mul_assoc, mul_assoc]
theorem w988505 (r : IsRegular (p : A)) (j : (p : A) ∈ Ideal.jacobson ⊥) (a : w231902 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → (p : A) ∣ g i j) : ∃ g', w231902 H Λ g' ∧ g * w237790 p H μ A = w237790 p H μ A * g' := by
  obtain ⟨Z, ⟨z, e⟩, -⟩ := G.w100519 r j a h
  have := G.w169585 (p := p) e
  rw [mul_assoc, ← G.w044714 z, ← mul_assoc] at this
  have := (mul_nonsing_inv_cancel_right _ _ (w433939 (G.w107602 z))).symm.trans ((congrArg (· * (ex H Z)⁻¹) this).trans (mul_assoc _ _ _))
  exact ⟨_, G.w852985 r a this, this⟩
end w161820

end w581521.w380013.w559729
