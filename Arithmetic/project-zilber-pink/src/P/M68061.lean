import P.M05918
import P.M19542

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w769078
open Matrix w810138
open w926680 (w576462 w806956 w190434)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (w613553 g) κ R} {S' T' : Matrix κ (w613553 g) R} {φ φ' : v460876 g R}
def w325014 (Ψ M M' : Matrix κ κ R) : Prop := Mᵀ * Ψ = Ψ * M'
theorem w325014.mul (a : w325014 Ψ M M') (b : w325014 Ψ A A') : w325014 Ψ (M * A) (A' * M') := by
  rw [w325014, transpose_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc]
theorem w325014.v122109 : w325014 Ψ 1 1 := by simp [w325014]
theorem w325014.v121055 (a : w325014 Ψ M M') (b : w325014 Ψ A A') : w325014 Ψ (M - A) (M' - A') := by rw [w325014, transpose_sub, sub_mul, mul_sub, a, b]
theorem w325014.pow (a : w325014 Ψ M M') (k : ℕ) : w325014 Ψ (M ^ k) (M' ^ k) := by
  induction k with
  | zero => exact .v122109
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul a
theorem w681043 : w325014 Ψ M (-M) ↔ Mᵀ * Ψ + Ψ * M = 0 := by rw [w325014, mul_neg, eq_neg_iff_add_eq_zero]
theorem w325014.w283160 {Φ B B' : Matrix ι ι R} (a : w325014 Ψ M M') (b : Bᵀ * Φ = Φ * B') : (fromBlocks M 0 0 B)ᵀ * fromBlocks Ψ 0 0 (-Φ) =
    fromBlocks Ψ 0 0 (-Φ) * fromBlocks M' 0 0 B' := by simp [fromBlocks_transpose, fromBlocks_multiply, show _ = _ from a, b]
theorem w659925 (a : w325014 (J (Fin g) R) φ φ') : w576462 φ = (φ' * φ).trace := by
  rw [w576462, mul_assoc (J (Fin g) R), a, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, trace_neg, neg_neg]
theorem w141898 (f : R →+* R') (φ : v460876 g R) : w576462 (φ.map f) = f (w576462 φ) := by
  rw [w576462, w576462, map_neg, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J, transpose_map]
theorem w193721 (c : R) (φ : v460876 g R) : w576462 (c • φ) = c ^ 2 * w576462 φ := by simp [w576462, sq, mul_assoc]
theorem w188015 (A : Matrix κ κ R) (B : Matrix ι ι R) : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]
variable (Ψ E S S') in
structure w387038 : Prop where
  i : S * S' = 1
  e : S' * S = E
  a : S'ᵀ * Ψ = -(J (Fin g) R * S)
  b : Sᵀ * J (Fin g) R = -(Ψ * S')
variable (F : w387038 Ψ E S S') (F' : w387038 Ψ E' T T')
include F
theorem w387038.map (f : R →+* R') : w387038 (Ψ.map f) (E.map f) (S.map f) (S'.map f) :=
  ⟨by rw [← Matrix.map_mul, F.i, Matrix.map_one _ (map_zero f) (map_one f)], by rw [← Matrix.map_mul, F.e],
    by rw [← transpose_map, ← Matrix.map_mul, F.a, Matrix.map_neg _ (map_neg f), Matrix.map_mul, map_J],
    by rw [← transpose_map, ← map_J _ f, ← Matrix.map_mul, F.b, Matrix.map_neg _ (map_neg f), Matrix.map_mul]⟩
theorem w387038.v153197 : S * E = S := by rw [← F.e, ← Matrix.mul_assoc, F.i, Matrix.one_mul]
theorem w387038.r : E * S' = S' := by rw [← F.e, Matrix.mul_assoc, F.i, Matrix.mul_one]
theorem w387038.mul : T * M * S' * (S * A * T') = T * (M * E * A) * T' := by simp only [← F.e, Matrix.mul_assoc]
theorem w387038.v159054 : (S * M * S').trace = (M * E).trace := by rw [trace_mul_cycle, F.e, trace_mul_comm]
theorem w387038.q : S'ᵀ * (Ψ * M * E) * S' = -(J (Fin g) R * (S * M * S')) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, F.r, Matrix.mul_assoc, ← Matrix.mul_assoc, F.a, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
include F'
theorem w387038.ext : T * M * S' = T * A * S' ↔ E' * M * E = E' * A * E :=
  ⟨fun h => by simpa only [← F.e, ← F'.e, Matrix.mul_assoc] using congrArg (T' * · * S) h, fun h => by
    have := congrArg (T * · * S') h
    simp only [← Matrix.mul_assoc, F'.v153197] at this
    simpa only [Matrix.mul_assoc, F.r] using this⟩
theorem w387038.v179057 (a : w325014 Ψ M M') : w325014 (J (Fin g) R) (T * M * S') (S * M' * T') := by
  rw [w325014, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, F'.b, Matrix.mul_neg, ← Matrix.mul_assoc Mᵀ, a,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.a]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
theorem w387038.w576462 (a : w325014 Ψ M M') : w576462 (T * M * S') = (M' * E' * M * E).trace := by rw [w659925 (F.v179057 F' a), F'.mul, F.v159054]
end
open scoped MatrixOrder in
theorem v585129 {Ψ w w' M M' : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : w325014 Ψ M M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : Matrix κ κ ℝ, P * P' = 1 ∧ Ψ * w = Pᵀ * P :=
    let ⟨P, ⟨u, a⟩, b⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
    ⟨P, ↑u⁻¹, a ▸ u.mul_inv, b⟩
  have u : w * P' * (P'ᵀ * Ψ) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, ← mul_assoc Ψ, e, mul_assoc, i, mul_one, ← transpose_mul, i, transpose_one])
  have s := h'.posSemidef.conjTranspose_mul_mul_same (M * P')
  have t : ((M * P')ᴴ * (Ψ * w') * (M * P')).trace = (M' * M).trace := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, show P'ᵀ * Mᵀ * (Ψ * w') * (M * P') = P'ᵀ * (Mᵀ * Ψ) * (w' * M) * P' by
      simp only [mul_assoc], a, ← c, show P'ᵀ * (Ψ * M') * (M * w) * P' = P'ᵀ * Ψ * (M' * M) * (w * P') by simp only [mul_assoc],
      trace_mul_cycle, u, one_mul]
  refine ⟨t ▸ s.trace_nonneg, fun z => ?_⟩
  rw [← mul_one M, ← mul_eq_one_comm.1 i, ← mul_assoc, show M * P' = 0 from Matrix.ext fun k j => by_contra fun n =>
    (h'.dotProduct_mulVec_pos (x := ((M * P') · j)) fun e => n (congrFun e k)).ne' (by
      have := congrFun₂ (s.trace_eq_zero_iff.1 (t.trans z)) j j
      rwa [mul_assoc] at this), zero_mul]
theorem v804236 {Ψ w w' M M' E : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : w325014 Ψ M M')
    (i : E * E = E) (b : w325014 Ψ E E) (d : Commute E w) : (M' * M * E).trace ≤ (M' * M).trace := by
  have := (v585129 h h' (by rw [mul_assoc, ((Commute.one_left w).sub_left d).eq, ← mul_assoc, c, mul_assoc]) (a.mul (w325014.v122109.v121055 b))).1
  rwa [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, (IsIdempotentElem.one_sub i).eq, ← mul_assoc, mul_sub, mul_one, trace_sub,
    sub_nonneg] at this
abbrev v054026 (A : Matrix ν μ ℚ) : Matrix ν μ ℝ := A.map (Rat.castHom ℝ)
abbrev w684624 (A : Matrix ν μ ℤ) : Matrix ν μ ℚ := A.map (Int.castRingHom ℚ)
theorem w750164 : Function.Injective (v054026 : Matrix ν μ ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem w143237 : Function.Injective (w684624 : Matrix ν μ ℤ → _) := Matrix.map_injective Int.cast_injective
def Z (A : Matrix ν μ ℚ) : Prop := ∀ i j, A i j ∈ (⊥ : Subring ℚ)
theorem Z.ex {A : Matrix ν μ ℚ} (h : Z A) : ∃ K, w684624 K = A := by
  choose K k using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨of K, Matrix.ext k⟩
theorem w476996 (K : Matrix ν μ ℤ) : Z (w684624 K) := fun _ _ => intCast_mem _ _
theorem Z.mul {A : Matrix ν ι ℚ} {B : Matrix ι μ ℚ} (a : Z A) (b : Z B) : Z (A * B) := fun i j =>
  sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem w617143 : Z (1 : Matrix κ κ ℚ) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem Z.w283160 {ν' μ' : Type} {A : Matrix ν μ ℚ} {B : Matrix ν' μ' ℚ} (a : Z A) (b : Z B) : Z (fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j)
  exacts [a i j, zero_mem _, zero_mem _, b i j]
theorem w204939 {α : Matrix ν μ ℚ} : w806956 N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ Z ((q : ℚ) • α) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem w522308 {α : Matrix ν μ ℚ} (h : w806956 N α) (l : N ≤ N') : w806956 N' α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem w130238 {α : Matrix ν ι ℚ} {β : Matrix ι μ ℚ} (h : w806956 N α) (k : w806956 N' β) : w806956 (N * N') (α * β) :=
  let ⟨q, a, b, h⟩ := w204939.1 h; let ⟨p, c, d, k⟩ := w204939.1 k
  w204939.2 ⟨q * p, Nat.mul_pos a c, Nat.mul_le_mul b d, by
    rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]; exact h.mul k⟩
theorem w046473 {ν' μ' : Type} {α : Matrix ν μ ℚ} {β : Matrix ν' μ' ℚ} (h : w806956 N α) (k : Z β) : w806956 N (fromBlocks α 0 0 β) :=
  let ⟨q, a, b, h⟩ := w204939.1 h
  w204939.2 ⟨q, a, b, by rw [fromBlocks_smul, smul_zero, smul_zero]; exact h.w283160 fun i j => mul_mem (natCast_mem _ q) (k i j)⟩
theorem w042232 {τ τ' : w300491 g} (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) {M : v460876 g ℚ} (c : v054026 M * w040329 τ = w040329 τ' * v054026 M) :
    0 ≤ w576462 M ∧ (w576462 M = 0 → M = 0) := by
  have a : w325014 (J (Fin g) ℝ) (v054026 M) (-(J (Fin g) ℝ * ((v054026 M)ᵀ * J (Fin g) ℝ))) := by rw [w325014, mul_neg, ← mul_assoc, J_squared]; simp
  have := v585129 (Ψ := -J (Fin g) ℝ) (neg_mul (J (Fin g) ℝ) _ ▸ ((w550940 g).1 τ h).2.2.1) (neg_mul (J (Fin g) ℝ) _ ▸ ((w550940 g).1 τ' h').2.2.1) c
    (show w325014 _ _ _ by rw [w325014, mul_neg, neg_mul]; exact congrArg _ a)
  rw [← w659925 a, w141898] at this
  exact ⟨Rat.cast_nonneg.1 this.1, fun z => w750164 ((this.2 (by rw [z, map_zero])).trans (Matrix.map_zero _ (map_zero _)).symm)⟩
theorem small {τ τ' : w300491 g} (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) {M A K : v460876 g ℚ} {d s : ℚ} (c : v054026 M * w040329 τ = w040329 τ' * v054026 M)
    (c' : v054026 A * w040329 τ = w040329 τ' * v054026 A) (e : M - A = d • K) (k : Z K) (b : w576462 M ≤ s) (b' : w576462 A ≤ s) (l : 4 * s < d ^ 2) : M = A := by
  obtain ⟨K, rfl⟩ := k.ex
  have p := (w042232 h h' (M := M + A) (by rw [v054026, Matrix.map_add _ (map_add _), add_mul, mul_add, c, c'])).1
  have q := w042232 h h' (M := M - A) (by rw [v054026, Matrix.map_sub _ (map_sub _), sub_mul, mul_sub, c, c'])
  have r : w576462 (M - A) + w576462 (M + A) = 2 * w576462 M + 2 * w576462 A := by
    simp only [w576462, transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub]; ring
  refine sub_eq_zero.1 (q.2 (q.1.eq_of_not_lt' fun u => ?_))
  rw [e, w193721, w141898, eq_intCast] at u r
  have : (1 : ℚ) ≤ (w576462 K : ℤ) := by exact_mod_cast (Int.cast_pos.1 (pos_of_mul_pos_right u (sq_nonneg d)) : 0 < w576462 K)
  nlinarith [sq_nonneg d]
theorem v236714 {e : w427199 m ℚ} (h : e * e = e) : ∃ (U : Matrix (Fin m) (Fin e.rank) ℚ) (V : Matrix (Fin e.rank) (Fin m) ℚ), U * V = e ∧ V * U = 1 := by
  have b := Module.finBasisOfFinrankEq ℚ (LinearMap.range e.mulVecLin) (n := e.rank) rfl
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℚ _) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℚ _) b
    e.mulVecLin.rangeRestrict, ?_, ?_⟩ <;> rw [← LinearMap.toMatrix_comp]
  · exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show e *ᵥ e *ᵥ x = e *ᵥ x by rw [mulVec_mulVec, h])
theorem w777707 {e : w427199 m ℚ} (h : e * e = e) : e.trace = e.rank := by
  obtain ⟨U, V, a, b⟩ := v236714 h
  rw [← congrArg trace a, trace_mul_comm, b, trace_one, Fintype.card_fin]
theorem v594768 {e ψ : w427199 m ℚ} (h : e * e = e) (s : ψᵀ = -ψ) (d : ψ.det ≠ 0) (j : w325014 ψ e e) : Even e.rank := by
  obtain ⟨U, V, a, b⟩ := v236714 h
  have u : V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = 1 := by
    rw [show V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = V * (ψ⁻¹ * ((U * V)ᵀ * ψ)) * U by simp only [transpose_mul, Matrix.mul_assoc], a, j,
      nonsing_inv_mul_cancel_left _ _ d.isUnit, ← congrArg (V * · * U) a, ← Matrix.mul_assoc, b, Matrix.one_mul, b]
  have := det_transpose (Uᵀ * ψ * U)
  rw [transpose_mul, transpose_mul, transpose_transpose, s, Matrix.neg_mul, Matrix.mul_neg, det_neg, ← Matrix.mul_assoc, Fintype.card_fin,
    mul_eq_right₀ (isUnit_det_of_left_inverse u).ne_zero] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
theorem sym (h : w190434) (m : ℕ) : ∃ c : ℕ, ∀ (ψ e : w427199 m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → w806956 B ψ → w806956 B ψ⁻¹ → w806956 B e → e * e = e →
    w325014 ψ e e → e.rank = 2 * g → ∃ S S', w387038 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      w806956 ((B + 2) ^ c) S ∧ w806956 ((B + 2) ^ c) S' := (h m).imp fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, w560602, w531508⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have w456038 : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have w475049 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose w456038).symm
  let P : w613553 (g + g') ≃ w613553 g ⊕ w613553 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have w176867 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : v460876 g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : v460876 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, w456038]
  have w079641 : (fromBlocks σ 0 0 (1 : v460876 g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : v460876 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, w475049]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (w046473 w560602 w617143).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (w046473 w531508 w617143).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [w176867, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [w176867, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) w079641

end w581521.w569026.w769078
