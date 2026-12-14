import P.M52879

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open v568754 (v795964)
open w810138.w645496.T (w798397 up w351777)
open w581521.w926680.T (clear w946478 w345741)
variable {g : ℕ} {σ σ' : w300491 g}

open scoped MatrixOrder in
theorem w058865 {ι : Type} [Fintype ι] [DecidableEq ι] {Q N : Matrix ι ι ℝ} (h : Q.PosDef) (n : N.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ N *ᵥ v ≤ (Q⁻¹ * N).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, trace_mul_comm, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := w722376 h.posSemidef v (Q⁻¹ *ᵥ A i)
  rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, sq, dotProduct_comm v, mul_comm (_ ⬝ᵥ Q *ᵥ v),
    dotProduct_comm _ (A i)] at this
  exact this
theorem w029762 {ι d : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ) (S : Matrix ι d ℤ) :
    (F * S).map (Int.cast : ℤ → ℂ) = w977481 F * S.map (Int.cast : ℤ → ℂ) := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem w563042 (h : σ ∈ w499241 g) (h' : σ' ∈ w499241 g) {N : ℕ} {φ : v460876 g ℚ} (i : w367322 N σ σ' φ) : ∃ (Λ : w300491 g) (F : v460876 g ℤ) (q : ℕ),
    w805591 σ' * w871141 φ = Λ * w805591 σ ∧ 0 < q ∧ q ≤ N ∧ Λ.det ≠ 0 ∧ (∀ S, w603763 σ' (F * S) = q ^ g * Λ.det * w603763 σ S) ∧ ∀ s,
      |(w163463 F *ᵥ s) ⬝ᵥ (J (Fin g) ℝ * w040329 σ') *ᵥ (w163463 F *ᵥ s)| ≤ N ^ 3 * |s ⬝ᵥ (J (Fin g) ℝ * w040329 σ) *ᵥ s| := by
  obtain ⟨w425015, ⟨q, q0, w087246, hq⟩, w723876, c⟩ := i
  obtain ⟨F, hF : v886128 F = _⟩ := clear hq
  have r1 : v708981 (toR φ) = w871141 φ := Matrix.ext fun i j => ofReal_ratCast _
  have e := w331445 (τ := σ) (Y := w805591 σ' * w871141 φ) (by
    have := congrArg (fun M => w805591 σ' * v708981 M * w073643 σ) c
    simp only [map_mul, r1, ← Matrix.mul_assoc (w805591 σ'), (w648953 h').2.2.1, Matrix.mul_assoc _ (v708981 (w040329 σ)), (w648953 h).2.1, Matrix.smul_mul,
      Matrix.mul_smul] at this
    refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination (norm := module) this)
  refine ⟨_, F, q, e, q0, w087246, left_ne_zero_of_mul (b := (w805591 σ * (w871141 φ⁻¹ * fromRows (1 : w300491 g) (0 : w300491 g) :) :).det) ?_, fun S => ?_,
    fun s => ?_⟩
  · rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (w871141 φ), ← T.w709852, mul_nonsing_inv _ w425015.isUnit,
      ← w810138.w645496.T.w545080, w345741, map_one, Matrix.one_mul, w805591, fromCols_mul_fromRows]
    simp
  · generalize (w805591 σ' * w871141 φ).toCols₁ = Λ at e
    rw [w603763, w603763, w029762, ← w345741, hF, w946478,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, det_smul, det_mul, Fintype.card_fin, Rat.cast_natCast,
      mul_assoc]
  obtain ⟨-, w674330, w399631, -⟩ := (w550940 g).1 σ h
  obtain ⟨-, w630743, w367541, -⟩ := (w550940 g).1 σ' h'
  have k : ∀ σ ∈ w499241 g, ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * w040329 σ) *ᵥ s| = s ⬝ᵥ w810138.w814766 σ *ᵥ s := fun σ h s => by
    rw [← abs_neg, ← dotProduct_neg, ← neg_mulVec]
    exact abs_of_nonneg (((w550940 g).1 σ h).2.2.1.posSemidef.dotProduct_mulVec_nonneg s)
  have c2 : (toR φ)ᴴ * w810138.w814766 σ' * toR φ = w810138.w814766 σ * -toR (J (Fin g) ℚ * φᵀ * J (Fin g) ℚ * φ) := by
    have := congrArg transpose c
    rw [transpose_mul, transpose_mul] at this
    rw [w810138.w814766, w810138.w814766, ← eq_neg_of_add_eq_zero_left w674330, ← eq_neg_of_add_eq_zero_left w630743, conjTranspose_eq_transpose_of_trivial,
      w810138.w645496.T.w229953, w810138.w645496.T.w229953, w810138.w645496.T.w229953, w810138.w645496.T.w454808, show toR φᵀ = (toR φ)ᵀ from rfl]
    linear_combination (norm := noncomm_ring) ((w040329 σ)ᵀ * J_squared (Fin g) ℝ * (toR φ)ᵀ - this) * J (Fin g) ℝ * toR φ
  have := w058865 w399631 (w367541.posSemidef.conjTranspose_mul_mul_same (toR φ)) s
  nth_rw 2 [c2] at this
  rw [nonsing_inv_mul_cancel_left _ _ w399631.det_pos.ne'.isUnit, trace_neg, w810138.w645496.T.w378253, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose] at this
  rw [k _ h, k _ h', ← w351777, hF, w810138.w645496.T.w310661, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Rat.cast_natCast, pow_three, mul_assoc, mul_assoc]
  have s0 : 0 ≤ s ⬝ᵥ w810138.w814766 σ *ᵥ s := k _ h s ▸ abs_nonneg _
  have s1 : 0 ≤ (toR φ *ᵥ s) ⬝ᵥ w810138.w814766 σ' *ᵥ toR φ *ᵥ s := k _ h' _ ▸ abs_nonneg _
  gcongr
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w723876) s0)

theorem w456747 : w569026.w513077 := fun w398810 w321856 w525304 is g => by
  obtain ⟨M₀, m0, w525304⟩ := w525304 g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, w525304⟩ := w525304 M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, w321856⟩ := w321856 n g q
  obtain ⟨w319233, w398810⟩ := w398810 n
  obtain ⟨K, e1, e2, w694113⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * w319233 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * w319233, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, w207706⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 w864376 γ φ y n1 s1 w456038 hB h h' a f f' s i w271445 w001667 w320200 => ?_⟩
  have hy : y ∈ w409063 D (w093127 l) := ⟨s.1.1, f⟩
  have hy' : v089970 γ y ∈ w409063 D (w093127 l') := ⟨(w437244 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((w321856 D l r τ B n1 s1 w456038 h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, w780697⟩ := U s
  obtain ⟨P, hP⟩ := (w398810 D B n1 s1 w456038 3 B y s.1).1
  obtain ⟨Λ, F, q₀, w674330, q0, w087246, w459173, w399631, w514551⟩ := w563042 (v458770 h hy) (v458770 h' hy') i
  have H := w525304 _ (v458770 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(w780697 A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (w798397 _ _).symm.trans ((congrArg w163463 ((w780697 A' m').2.2 A m)).trans (w798397 _ _))) _ u1).eq,
      by exact_mod_cast (w780697 A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (v458770 h hy) _ (v458770 h' hy') φ B _ Λ (by positivity) i w674330 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, w579078, ht'⟩ := w320200 ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w838305 : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have w862646 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have w023185 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact w487574 w838305 l
  obtain ⟨I, hI⟩ := w314845 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, w794211 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (w332387 hB hy.1).1
    rw [Matrix.mul_assoc, ← w123882 (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := w825663 D.L ℂ * v795964 D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, w711187] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [w794211, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (v515891 (v458770 h hy) δ hδ (I j)).1.trans (w862646 _)
  have w := fun j => (hP (I' j)).trans ((w862646 _).trans (w023185 _ w694113))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (w023185 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (w454314 γ.1 (P.1ᵀ (I' j)))).trans (w959198 a y _)).trans_le (w j)⟩)
  have w560602 := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (w514551 _).trans ((w023054 w838305 (pow_le_pow_left₀ w858269 (by linarith) 3) (v j) (abs_nonneg _)).trans (w023185 _ e2)) using 3 <;>
      simp only [w163463, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have w531508 : w794211 D B₀ (v089970 γ y) (γ.1 * P.1.submatrix id I') * D.w825404 (v930430 D γ) y = w794211 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := w295277 hB a hy.1
    rw [w794211, w794211, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, w029762,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (w825663 D.L ℂ),
      Matrix.mul_assoc _ _ (w977481 γ.1), show (w977481 γ.1)ᵀ * w825663 D.L ℂ * w977481 γ.1 = _ from w924887 (v905798 a)]
  have w825404 := w709742 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, w399631] at a1 a2 a3 w560602
  rw [← w531508] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := w838305.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (w860834 w838305 k).trans (w487574 w838305 l)
  have m₁ : ∀ {z}, w134706 ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → w134706 (((B + 2) ^ L) ^ 1) z := fun z => W.w249835.mono z
    ((up w838305 (by positivity) (by push_cast; rfl) c₁).trans ((w487574 w838305 f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => w462571 t (d b (by omega)) (W.w249835.mono (hs i) ((up w838305 (by positivity) ((add_le_add ((up w838305 (by positivity)
    (by push_cast; exact w862646 _) c₂).trans (w487574 w838305 (Nat.le_succ _))) (x1 _)).trans (v638756 w838305 _)) c₃).trans ((w487574 w838305 f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ w825404) (mul_ne_zero w271445 (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * w794211 D B₀ (v089970 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * w603763 (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, w579078, left_ne_zero_of_mul hI', hI, w459173, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert w974735 t (v387158 t (v387158 t (v387158 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (w462571 t (d b (by omega)) (w462571 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 w087246).trans ((x1 0).trans (w487574 w838305 (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, w514042, Int.cast_natCast]
    ring
  · convert w974735 t (v387158 t (v387158 t (m₁ a1) (m₁ w560602)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, w514042, Pi.smul_apply, smul_eq_mul]
    ring

end w581521.w926680.R
