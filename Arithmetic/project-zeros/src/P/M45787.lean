module

public import P.M62985
public import P.M41945

@[expose] public section

noncomputable section

namespace w920300.w403676.w321584

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ} (F : w831772 A k)


theorem w980317 (v : Fin k) : (F.E.g v).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (F.E.w858857 v)
  rw [RingHom.mapMatrix_apply, F.E.one v] at h1
  rw [F.E.cast v]
  have : (w837720 ℚ (F.E.w858857 v)).det = 1 := by simpa [w837720] using h1.symm
  rw [this]; exact one_ne_zero

theorem w466520 (b : ℕ) :
    w837720 ℚ (w165934 (Polynomial.X : ℤ[X]) b b) = w165934 (Polynomial.X : ℚ[X]) b b := by
  ext r j
  simp only [w837720, Matrix.map_apply, w165934, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem w176771 (v : Fin k) : F.w739387 v ≠ 0 := by
  unfold w831772.w739387 w831772.w313477
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem w146220 (ℓ : Nat.Primes) (d : ℤ) (i : ℕ) :
    padicValInt ℓ (d ^ i) = i * padicValInt ℓ d := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  unfold padicValInt
  rw [Int.natAbs_pow]
  exact padicValNat.pow _ i

theorem w925258 (v : Fin k) (i : ℕ) :
    (((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 = F.w739387 v ^ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_comp]
  simp [w831772.w739387]

theorem w367518 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b i : ℕ) :
    (A.pl ℓ).T.rel (v747052.Sub.v361912 fun v => A.w199037 ℓ (𝔟.w324956 (F.E.g v) b))
        (v747052.Sub.v361912 fun v => (A.w199037 ℓ (𝔟.w324956 (F.E.g v) b)).map
          (w165934 (((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal (𝔟.v857391 * (i * b) * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ)) := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [w924590.w867298]
  have key : ∀ v, (A.pl ℓ).T.rel (A.w199037 ℓ (𝔟.w324956 (F.E.g v) b))
      ((A.w199037 ℓ (𝔟.w324956 (F.E.g v) b)).map
        (w165934 (((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal ((i * (padicValInt ℓ (F.w739387 v) : ℝ)) * w322504.w553964 (𝔟.w324956 (F.E.g v) b)) := by
    intro v
    have w513829 : ((𝔟.w324956 (F.E.g v) b).map (w837720 ℚ (w165934 (Polynomial.X : ℤ[X]) b b)) :
        A.M.Sub (Fin b)) ≤ 𝔟.w324956 (F.E.g v) b := by
      rw [w466520]; exact w657597.w871760 𝔟 (w980317 F v) _ b
    have hf : (((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 ≠ 0 := by
      rw [w925258 F]; exact pow_ne_zero _ (w176771 F v)
    rw [w910595 ℓ w513829 hf, w925258 F, w146220 ℓ]
    push_cast; ring_nf
  simp_rw [key]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (w322504.w847496 _)]
  congr 1
  simp_rw [w657597.w476950 𝔟 (w980317 F _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w920300.w403676.w321584
