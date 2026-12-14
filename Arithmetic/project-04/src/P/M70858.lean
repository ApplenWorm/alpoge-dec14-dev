import P.M72022
import P.M07270
set_option autoImplicit false

namespace w740347.w307492
open Polynomial IntermediateField w955610
noncomputable section

theorem w723203 : w632331 := fun k L _ _ _ _ _ n D y c g A l s w160042 reg O o w408590 => by_contra fun w757149 => by
  have top : ∀ a, a ∈ w564480 k y (n + 1) := fun a => by
    rw [w166664, show y '' {i | i.1 < n + 1} = Set.range y by ext; simp [Fin.is_le]]
    exact c.tb.isAlgebraic_field.isAlgebraic a
  have pa : ∀ z : Fin (n + 1) → L, v780494 z (n + 1) = ∏ i, z i := fun z => by simp [v780494, Fin.is_le]
  have w488112 : ∀ (i : Fin (n + 1)) (z : L), y i - z ∈ w564480 k y i → z ≠ 0 := fun i z a b => w222017 c.tb.1 i
    (isAlgebraic_algebraMap (⟨_, by simpa [b] using a⟩ : w564480 k y i))
  replace w757149 : ∀ z : Fin (n + 1) → L, (∀ i : Fin (n + 1), y i - z i ∈ w564480 k y i) → ∀ i, O.valuation (s i) ≤ O.valuation (g * ∏ j, z j) ^ A :=
    fun z b i => (Finset.le_sup (f := fun i => O.valuation (s i)) (Finset.mem_univ i)).trans
      (not_lt.1 fun e => w757149 ⟨z, fun j => ⟨w488112 j _ (b j), w166664.1 (b j)⟩, e⟩)
  choose H hH using fun i => IsAlgClosed.exists_pow_nat_eq (s i) w160042
  have w586492 : ∀ i, g * (H i / g) = H i := fun i => (eq_or_ne g 0).elim (fun z => by
    have : s i = 0 := by simpa [z, w160042.ne'] using w757149 y (by simp) i
    rw [z, zero_mul, (pow_eq_zero_iff w160042.ne').1 ((hH i).trans this)]) (mul_div_cancel₀ _)
  obtain ⟨W, z, a, i₀, o', -, b, w399631, w648733, e⟩ := w719260 c.tb.1 (n + 1) le_rfl O o 
    (by_contra fun u => w408590 (eq_top_iff.2 fun a _ => by_contra fun m => u ⟨a, top a, m⟩)) l (fun i => H i / g) (fun _ => top _) fun z b i => by
      have := w757149 z b i
      rw [← hH, map_pow, pow_le_pow_iff_left₀ zero_le' zero_le' w160042.ne', map_mul] at this
      rw [pa, map_div₀]
      exact div_le_of_le_mul₀ zero_le' zero_le' (this.trans_eq (mul_comm _ _))
  have w579066 : ∀ i, z i / a i ≠ 0 := fun i => div_ne_zero (w488112 i _ (b i).1) (b i).2.2
  obtain ⟨ε, e1, e2, w694113⟩ : ∃ ε : Fin (n + 1) → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, i ≠ i₀ → ε i = 1) ∧
      W.valuation ((z i₀ / a i₀) ^ ε i₀) < 1 := by
    rcases not_and_or.1 w399631 with u | u <;> replace u := (div_lt_one₀ (zero_le'.trans_lt (not_le.1 u))).2 (not_le.1 u)
    · exact ⟨Function.update 1 i₀ (-1), fun i => by by_cases r : i = i₀ <;> simp [r], fun i r => by simp [r], by
        rwa [Function.update_self, zpow_neg_one, inv_div, map_div₀]⟩
    · exact ⟨1, fun _ => .inl rfl, fun _ _ => rfl, by rwa [Pi.one_apply, zpow_one, map_div₀]⟩
  have kill : ∀ (i : Fin (n + 1)), ∀ x ∈ w564480 k y i, D i x = 0 := fun i x m => (Submodule.mem_bot _).1 (w088531 (D i) _ ⊤
    (fun _ _ => mem_top) ⊥ (Set.forall_mem_image.2 fun j r => (Submodule.mem_bot _).2 ((c.dual i j).trans (if_neg (Fin.ne_of_gt r))))
      mem_top (w166664.1 m))
  have mm : ∀ i j : Fin (n + 1), i < j → z i / a i ∈ w564480 k y j := fun i j r => div_mem (w689524 r (b i).1) (w684794 r.le (b i).2.1)
  obtain ⟨π, p0, p1⟩ : ∃ π : Equiv.Perm (Fin (n + 1)), π 0 = i₀ ∧ ∀ i : Fin n, π i.succ = i₀.succAbove i.rev :=
    ⟨((finSuccEquiv n).trans Fin.revPerm.optionCongr).trans (finSuccEquiv' i₀).symm, by simp, by simp⟩
  have w648733 := fun i : Fin n => w648733 _ (i₀.succAbove i.rev).2 (i₀.succAbove_ne _)
  have jac : W.valuation (w527511 D fun i => (z (π i) / a (π i)) ^ ε (π i)) * W.valuation (∏ i, z i) = 1 := by
    obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ L, M = .of fun r i => D r ((z i / a i) ^ ε i) / (z i / a i) ^ ε i := ⟨_, rfl⟩
    have t : M.BlockTriangular id := fun r i u => by rw [hM, Matrix.of_apply, kill r _ (zpow_mem (mm i r u) _), zero_div]
    have u : ∀ i, W.valuation (M i i * z i) = 1 := fun i => by
      have d := kill i _ (b i).1
      rw [map_sub, c.dual, if_pos rfl, sub_eq_zero] at d
      have := w488112 i _ (b i).1
      have := (b i).2.2
      have := zpow_ne_zero (ε i) (w579066 i)
      have : M i i * z i = ε i := by
        rw [hM, Matrix.of_apply, Derivation.leibniz_zpow, Derivation.leibniz_div_const _ _ _ (kill i _ (b i).2.1), ← d,
          zpow_sub_one₀ (w579066 i), smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
        generalize (z i / a i) ^ ε i = w at *
        field_simp
      rcases e1 i with u | u <;> simp [this, u, -map_mul]
    rw [show (w527511 D fun i => (z (π i) / a (π i)) ^ ε (π i)) = (M.submatrix id π).det from hM ▸ rfl, Matrix.det_permute',
      Matrix.det_of_upperTriangular t, map_mul, mul_assoc, ← map_mul W.valuation (∏ i, M i i), ← Finset.prod_mul_distrib, map_prod,
      Finset.prod_eq_one fun i _ => u i]
    rcases Int.units_eq_one_or π.sign with u | u <;> simp [u]
  have w033666 : ∀ i, ε (i₀.succAbove i) = 1 := fun i => e2 _ (i₀.succAbove_ne i)
  refine (reg W (fun i => (z (π i) / a (π i)) ^ ε (π i)) ⟨o', zpow_ne_zero _ (w579066 _), by simpa only [p0] using w694113, fun P r => ?_⟩).not_ge ?_
  · simp only [p1, w033666, zpow_one]
    refine le_antisymm ?_ (v255836 o' _ (fun i => w564480 k y (i₀.succAbove i.rev)) (fun i => ⟨w648733 i, fun j u =>
      mm _ _ (Fin.succAbove_lt_succAbove_iff.2 (Fin.rev_lt_rev.2 u))⟩) P r)
    exact ((Over.w060576 o' fun i => (W.valuation_le_one_iff _).1 (w648733 i).1).choose_spec.2 P).1
  refine (mul_le_mul_right (Finset.sup_le fun i _ => ?_ : w874281 W s ≤ (W.valuation (∏ i, z i) * W.valuation g) ^ A) _).trans_eq
    (by rw [← mul_pow, ← mul_assoc, jac, one_mul])
  rw [← hH, ← w586492, map_pow, map_mul, mul_comm, ← pa]
  exact pow_le_pow_left' (mul_le_mul_left (e i) _) _

end
end w740347.w307492
