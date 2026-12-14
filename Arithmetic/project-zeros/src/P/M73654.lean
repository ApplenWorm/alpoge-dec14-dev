module

public import P.M83759
public import P.M18193
public import P.M60017

@[expose] public section

noncomputable section

namespace w920300.w403676.w808617

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w154907 (v : Fin k) : F.w739387 v ≠ 0 := by
  unfold w831772.w739387 w831772.w313477
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem w592338 (i : ℕ) (v : Fin k) : ∃ q : ℚ[X], ∀ j < i,
    (q * ((F.w313477 v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0 := by
  set p : ℚ[X] := ((F.w313477 v).map (Int.castRingHom ℚ)).comp
    (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i with hp
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.eval_intCast_map]
    exact pow_ne_zero _ (by simpa [w831772.w739387] using w154907 F v)
  have hcop : IsCoprime (Polynomial.X ^ i) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2
      (by rwa [Polynomial.X_dvd_iff])).pow_left
  obtain ⟨a, c, h⟩ := hcop
  refine ⟨c, fun j hj => ?_⟩
  have e : c * p = 1 - a * Polynomial.X ^ i := by rw [← h]; ring
  rw [e, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj),
    sub_zero]

theorem w400146 {b : ℕ} (B : ℕ → w657597 A.M) {i : ℕ} (hi : i ∈ w897269 F.w669257 b) (q : Fin k → ℚ[X])
    (e : ℕ) : ((B i).b e).map (w718965.w924647 F q i e) ≤ F.w255194 b B := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w831772.w255194, v747052.Sub.v089462]
  intro v
  have hg : (F.E.g v).det ≠ 0 := by
    rw [F.E.cast v, F.w448376 v]
    simp [w320320, Matrix.det_fin_two]
  have w573381 : ((B i).b e).map (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257) *
      w165934 (q v) i i * w194193 (F.E.g v) i e) ≤ F.w758987 b B v := by
    rw [← v747052.Sub.v708928, ← v747052.Sub.v708928]
    refine le_trans (v747052.Sub.v146988 _ (le_trans (v747052.Sub.v146988 _
      (w883580.w733569 (B i) hg i e)) ((B i).w871760 hg (q v) i))) ?_
    unfold w831772.w758987 w408787
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ w897269 F.w669257 b) =>
      ((B i).w324956 (F.E.g v) i).map (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257))) i hi le_rfl
  exact v747052.Sub.v186788.1 w573381 (v747052.Sub.v501117.2 ⟨x, hx, by funext j; rfl⟩)

theorem w224622 {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257) (B : ℕ → w657597 A.M) {i : ℕ}
    (hi : i ∈ w897269 F.w669257 b) (e : ℕ) :
    ((B i).b e).map (w837720 ℚ (lift F (2 * F.w669257 - i) e)) ≤ (F.w255194 b B).map (w837720 ℚ F.v139598) := by
  have w911876 : i ≤ 2 * F.w669257 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at ht
    calc t * b ≤ 2 * F.w669257 / b * b := Nat.mul_le_mul_right b ht.2
      _ = 2 * F.w669257 := Nat.div_mul_cancel w457901
  choose q hq using fun v => w592338 F i v
  rw [w718965.w515543 F w911876 q hq e, ← v747052.Sub.v708928]
  exact v747052.Sub.v146988 _ (w400146 F B hi q e)

end w920300.w403676.w808617
