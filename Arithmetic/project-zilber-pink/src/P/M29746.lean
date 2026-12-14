import P.M57893
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w406886
open Matrix w581521.L
variable {n : ℕ}

theorem w410811 {Q : w427199 n ℝ} (hQ : Q.PosDef) (A : w427199 n ℤ) {β : w427199 n ℝ} (e : β = 1 + (3 : ℝ) • A.map (Int.cast : ℤ → ℝ))
    (W : Submodule ℝ (w295602 n ℝ)) (hW : ∀ v ∈ W, β *ᵥ v ∈ W) (iso : ∀ u ∈ W, ∀ v ∈ W, (β *ᵥ u) ⬝ᵥ Q *ᵥ β *ᵥ v = u ⬝ᵥ Q *ᵥ v)
    (z : w295602 n ℤ) (hz : (fun i => (z i : ℝ)) ∈ W) : β *ᵥ (fun i => (z i : ℝ)) = fun i => (z i : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.map (Int.cast : ℤ → ℝ) := ⟨_, rfl⟩
  rw [← hB] at e
  have e1 : ∀ v, β *ᵥ v = v + (3 : ℝ) • B *ᵥ v := fun v => by rw [e, add_mulVec, one_mulVec, smul_mulVec]
  have m1 : ∀ v ∈ W, B *ᵥ v ∈ W := fun v h => (W.smul_mem_iff three_ne_zero).1 ((W.add_mem_iff_right h).1 (e1 v ▸ hW v h))
  have mk : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v ∈ W := fun k v h => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact m1 _ ih
  have pos : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v => hQ.posSemidef.dotProduct_mulVec_nonneg v
  have w946645 : ∀ v, v ⬝ᵥ Q *ᵥ v = 0 → v = 0 := fun v h => by_contra fun ne => (hQ.dotProduct_mulVec_pos ne).ne' h
  have w755921 : ∀ v ∈ W, (B *ᵥ v) ⬝ᵥ Q *ᵥ B *ᵥ v ≤ 2⁻¹ * (v ⬝ᵥ Q *ᵥ v) := fun v h => by
    have a := iso v h v h
    have b := pos ((2 : ℝ) • v + (3 : ℝ) • B *ᵥ v)
    have c := pos v
    rw [e1] at a
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
    linarith
  have nil : ∀ v ∈ W, B *ᵥ B *ᵥ v = 0 → B *ᵥ v = 0 := fun v h k => w946645 _ (by
    have a := iso v h _ (m1 v h)
    rw [e1, e1, k, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at a
    linarith)
  have nil' : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v = 0 → B *ᵥ v = 0 := fun k => by
    induction k with
    | zero => intro v _ h; rw [pow_zero, one_mulVec] at h; rw [h, mulVec_zero]
    | succ k ih => intro v h a; rw [pow_succ, ← mulVec_mulVec] at a; exact nil v h (ih _ (m1 v h) a)
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : w295602 n ℝ, 1 ≤ ‖v‖ → c ≤ v ⬝ᵥ Q *ᵥ v := by
    obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : w295602 n ℝ) 1).exists_forall_le' (f := fun v => v ⬝ᵥ Q *ᵥ v)
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn (a := 0)
      fun v w573381 => hQ.dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨v, w573381⟩)
    refine ⟨c, c0, fun v w573381 => ?_⟩
    have p := one_pos.trans_le w573381
    have := hc (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    have w674330 := inv_le_one_of_one_le₀ w573381
    have i0 := (inv_pos.2 p).le
    exact this.trans ((mul_le_of_le_one_left (mul_nonneg i0 (pos v)) w674330).trans (mul_le_of_le_one_left (pos v) w674330))
  generalize hw : (fun i => (z i : ℝ)) = w at hz
  have w281695 : ∀ k, (B ^ k *ᵥ w) ⬝ᵥ Q *ᵥ B ^ k *ᵥ w ≤ 2⁻¹ ^ k * (w ⬝ᵥ Q *ᵥ w + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (w755921 _ (mk k w hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have p1 : 0 < w ⬝ᵥ Q *ᵥ w + 1 := add_pos_of_nonneg_of_pos (pos w) one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos c0 p1) (show (2⁻¹ : ℝ) < 1 by norm_num)
  have lt := not_le.1 fun h => ((w281695 k).trans_lt ((lt_div_iff₀ p1).1 hk)).not_ge (hc _ h)
  have w337609 : ∀ i, (B ^ k *ᵥ w) i = ((A ^ k *ᵥ z) i : ℤ) := fun i => by
    rw [hB, ← hw, show A.map (Int.cast : ℤ → ℝ) ^ k = (A ^ k).map (Int.castRingHom ℝ) from
      (map_pow (Int.castRingHom ℝ).mapMatrix A k).symm]
    exact ((Int.castRingHom ℝ).map_mulVec (A ^ k) z i).symm
  rw [e1, nil' k w hz (funext fun i => ?_), smul_zero, add_zero]
  have := (norm_le_pi_norm _ i).trans_lt lt
  rw [w337609, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
  rw [w337609, this, Int.cast_zero, Pi.zero_apply]

theorem w527835 (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132) (w599009 : F.w997614) : F.w171972 := by
  intro D U y β hβ t e
  obtain ⟨a, cg⟩ := ((lv D 3).1 β).1 hβ
  obtain ⟨n1, w247127, -, -, t1⟩ := w599009 D D _ U y ((lv D 3).2 β a) t.1
  rw [v286093.w555126, e] at w247127
  have w094317 : U.map (w430843 β).mulVecLin = U :=
    le_antisymm (((w485162 D _ _).2 (t1 t)).2.2 U y t.1 w247127.ge) (((w485162 D U y).2 t).2.2 _ _ n1 w247127.le)
  refine ⟨w094317, fun z hz => ?_⟩
  have hm : w954675 D.L (w656176 ℝ β) := w787498 a
  have gi := w619373 (R := ℝ) β
  have w411693 : ∀ v, v089970 β v = w656176 ℝ β *ᵥ v := fun _ => rfl
  have hW : ∀ v ∈ w398963 (D.w481399 U), w656176 ℝ β *ᵥ v ∈ w398963 (D.w481399 U) := fun v w573381 => w796401.2 fun x hx => by
    rw [← w094317, w211200] at hx
    obtain ⟨x', h', rfl⟩ := hx
    rw [mulVecLin_apply, v286093.w555126, w411693, ← hm.w059037, w796401.1 w573381 x' h', mulVec_zero]
  have w597550 := (w924829 D U y t.1).2.2.2.1
  have d : w656176 ℝ β *ᵥ y - y ∈ w398963 U := (e.le ⟨y, v286093.w529582 t.1.1, rfl⟩).2
  have w986238 : ∀ v ∈ w398963 (D.w481399 U), ad D.L ℝ (w656176 ℝ β *ᵥ y) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v w573381 => by
    rw [← sub_eq_zero, ← sub_mulVec, ← w550753, w796401.1 w573381 _ d]
  have w368920 : ∀ v ∈ w398963 (D.w481399 U), w178655 D.L y *ᵥ w656176 ℝ β *ᵥ v = w656176 ℝ β *ᵥ w178655 D.L y *ᵥ v := fun v w573381 => by
    simp only [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul]
    rw [hm.w059037, hm.w059037, w986238 _ (hW v w573381), w986238 _ (v286093.w807714 w597550 (hW v w573381))]
  choose A hA using cg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose x hx using hb
  have ex : (fun i => (x i : ℝ)) = ((b : ℤ) : ℝ) • w729349 z := funext fun i => by
    have : ((x i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * z i := (hx i).trans (zsmul_eq_mul _ _)
    show ((x i : ℤ) : ℝ) = ((b : ℤ) : ℝ) * (z i : ℝ)
    exact_mod_cast this
  have k := w410811 (v286093.w716345 t.1.1) (Matrix.of A) (β := w656176 ℝ β) (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℝ) (sub_eq_iff_eq_add'.1 (hA i j))
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)] using this) _ hW (fun u _ v w573381 => by
      rw [v286093.w928618, v286093.w928618, w368920 v w573381, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w924887 a])
    x (ex ▸ Submodule.smul_mem _ _ (w663332 hz))
  rw [ex, mulVec_smul, smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)), ← w411693, ← v286093.w555126, w506176] at k
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun k i)

end w581521.w406886
