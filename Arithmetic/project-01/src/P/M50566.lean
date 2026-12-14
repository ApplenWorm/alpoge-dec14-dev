import P.M15281
import P.M17593
import P.M40849
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
open E291425 (v957260 w877358)
abbrev Φ : Type := RatFunc w687479
instance : E291425.w030724 w687479 Φ := E291425.w326773 RatFunc.transcendental_X RatFunc.adjoin_X
def v594492 : Fin 2 → Φ := ![RatFunc.X, 1]
theorem w133395 : v594492 ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem w709268 {G : w704041 w687479 1} {d : ℕ} (h : G.IsHomogeneous d) (z : aeval v594492 G = 0) : G = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h rfl, transcendental_iff.1 RatFunc.transcendental_X _
    ((comp_aeval_apply _ (Polynomial.aeval RatFunc.X) G).trans ((congrArg (aeval · G) (funext fun i => by
      fin_cases i <;> simp [v594492])).trans z)), Polynomial.homogenize_zero]
theorem w162708 {ι : Type} [Fintype ι] {G : ι → w704041 w687479 1} {m : ℕ} (h : ∀ i, (G i).IsHomogeneous m)
    (z : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : E291425.ht w687479 (fun i => aeval v594492 (G i)) = m * E291425.ht w687479 v594492 := by
  have : ∀ v : w877358 w687479 Φ, v.w723818 (fun i => aeval v594492 (G i)) = m * v.w723818 v594492 := fun v => by
    obtain ⟨x, hx⟩ := v.w898610 w133395
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (z x h)
    exact w877358.w410975 (i := i) (fun j => ((w877358.w454966 (h j)).1 (v.w921236 v594492 _)).mono (add_zero _).ge)
      fun k => hi ((hx.w454966 (h i)).1 ((w877358.w454966 (h i)).2 k))
  simp only [E291425.ht, this, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (m : ℤ)).map_finsum (E291425.w317366 v594492)).symm
theorem w674568 (c : w687479) : v957260 w687479 (algebraMap w687479 Φ c) = 0 := by
  simpa [-RatFunc.algebraMap_eq_C] using (E291425.w084647 (k := w687479) (algebraMap w687479 Φ c)).symm
theorem w372910 : v957260 w687479 (1 : Φ) = 0 := map_one (algebraMap w687479 Φ) ▸ w674568 1
theorem w070174 (u : Φ) : v957260 w687479 u⁻¹ = v957260 w687479 u := by
  have := E291425.w084647 (k := w687479) u⁻¹
  simp only [w877358.w926864, E291425.w710257] at this
  exact_mod_cast this.symm
theorem w342257 (u : Φ) : E291425.ht w687479 ![u, 1] = v957260 w687479 u :=
  le_antisymm (by simpa [w372910] using E291425.w263269 (k := w687479) ![u, 1] (j := 1) one_ne_zero)
    (by simpa using E291425.w586038 (k := w687479) ![u, 1] 0 1)
theorem w405576 : 0 < E291425.ht w687479 v594492 := (Nat.cast_pos.2 (E291425.v625252 RatFunc.transcendental_X)).trans_eq (w342257 _).symm
theorem w000344 (u w : Φ) : E291425.ht w687479 ![1, u, w] ≤ v957260 w687479 u + v957260 w687479 w := by
  simpa [w372910, Fin.sum_univ_succ] using E291425.w263269 (k := w687479) ![1, u, w] (j := 0) one_ne_zero
theorem w763942 (u w : Φ) : v957260 w687479 (u + w) ≤ v957260 w687479 u + v957260 w687479 w := by
  exact_mod_cast (E291425.w034755 (k := w687479) (y := ![1, u, w]) (u := u + w) (j := 0) fun h => ⟨one_ne_zero, fun v _ => by
    simpa using (v.v364476 h).1 ((v.w403476 ![1, u, w] 1).add (v.w403476 ![1, u, w] 2))⟩).trans (w000344 u w)
theorem w612494 (u w : Φ) : v957260 w687479 (u * w) ≤ v957260 w687479 u + v957260 w687479 w := by
  have := (E291425.w586038 (k := w687479) ![1, u, w⁻¹] 1 2).trans (w000344 u w⁻¹)
  rw [w070174, show ![1, u, w⁻¹] 1 / ![1, u, w⁻¹] 2 = u * w from div_inv_eq_mul u w] at this
  exact_mod_cast this

end w901613.w546555.U
