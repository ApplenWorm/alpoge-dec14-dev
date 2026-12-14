import P.M84997
import P.M35441
set_option autoImplicit false

namespace w872523.P.w116720
open Matrix w810138 w810138.w994896 Sum
section
variable {ι κ μ ι' κ' μ' ι'' w976281 μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ w976281 ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def w283160 : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem w759613 {f : R → R'} (h : f 0 = 0) : (w283160 e e' A B).map f = w283160 e e' (A.map f) (B.map f) := by
  rw [w283160, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, w283160]
theorem w635426 : (w283160 e e' A B)ᵀ = w283160 e' e Aᵀ Bᵀ := by rw [w283160, transpose_submatrix, fromBlocks_transpose]; rfl
theorem w500688 : w283160 e e' A B + w283160 e e' A' B' = w283160 e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem w410496 (c : R) : c • w283160 e e' A B = w283160 e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem w215595 : -w283160 e e' A B = w283160 e e' (-A) (-B) := by simpa using w410496 e e' A B (-1)
theorem w328778 : w283160 e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [w283160]
theorem w397735 {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (w283160 e e' A B - w283160 e e' A' B') i j := by
  rw [Matrix.sub_apply, w283160, w283160, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem w832040 (C : Matrix ι' ι'' R) (D : Matrix κ' w976281 R) : w283160 e e' A B * w283160 e' e'' C D = w283160 e e'' (A * C) (B * D) := by
  simp [w283160, fromBlocks_multiply]
theorem v580090 (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem v821038 (y : μ' → R) : (w283160 e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (w283160 e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [w283160, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem w391132 : w283160 e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [w283160]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : w300491 g} {τ' : w300491 g'}
def w221971 : w613553 g ⊕ w613553 g' ≃ w613553 G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem w665498 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    w283160 (w221971 ε) (w221971 ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (w283160 ε ε a a') (w283160 ε ε b b') (w283160 ε ε c c') (w283160 ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [w283160, w221971]
theorem w823308 (R : Type) [CommRing R] : J (Fin G) R = w283160 (w221971 ε) (w221971 ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, w665498, ← w215595, w391132, w328778]
variable (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g')
include h h'
theorem v458770 : w283160 ε ε τ τ' ∈ w499241 G := by
  refine ⟨(w635426 _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [w759613 _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((w635426 _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [v580090 ε, (v821038 _ _ _ _ _).1, (v821038 _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem w673710 : w040329 (w283160 ε ε τ τ') = w283160 (w221971 ε) (w221971 ε) (w040329 τ) (w040329 τ') := by
  have : (w283160 ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = w283160 ε ε _ _ := inv_eq_right_inv (by
    rw [w832040, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, w391132])
  simp only [w040329, w665498, w759613 _ _ _ _ Complex.zero_im, w759613 _ _ _ _ Complex.zero_re, this, w832040, w500688, w215595]
theorem w775860 (y : w613553 G → ℚ) : w456816 (w283160 ε ε τ τ') y = w456816 τ (y ∘ w221971 ε ∘ inl) * w456816 τ' (y ∘ w221971 ε ∘ inr) := by
  rw [w416130, w416130, w416130, w864701, w864701, w864701, tsum_mul_tsum_of_summable_norm (w942234 h _) (w942234 h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (w958366 _ _)
  rw [v580090 ε, v580090 ε (_ - _), v580090 ε (_ ∘ inr), (v821038 _ _ _ _ _).1, (v821038 _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem w538610 {σ : ℂ ≃+* ℂ} {u : ℕ → v460876 g ℤ} {u' : ℕ → v460876 g' ℤ} (m : w180751 σ τ τ u) (m' : w180751 σ τ' τ' u') :
    w180751 σ (w283160 ε ε τ τ') (w283160 ε ε τ τ') fun N => w283160 (w221971 ε) (w221971 ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', w090228, v'⟩ := And.intro m.val m'.val
  refine ⟨v458770 ε m.src m'.src, v458770 ε m.src m'.src, fun N N' a b => w397735 _ _ _ _ _ _ (m.w555095 N N' a b) (m'.w555095 N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 w090228, fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [w823308 ε, w635426, w832040, w832040, w410496]
    refine w397735 _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (w873483 a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [w775860 ε m.src m'.src, w775860 ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ w221971 ε ∘ inl)).trans (by rw [← (v821038 (w221971 ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ w221971 ε ∘ inr)).trans (by rw [← (v821038 (w221971 ε) _ (u N') _ y).2]; rfl))
end w872523.P.w116720
