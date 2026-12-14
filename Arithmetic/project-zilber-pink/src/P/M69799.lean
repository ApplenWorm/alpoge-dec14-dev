module
public import P.M58499

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.w569962.w842134
open w357961 Polynomial
open w883580.w668045 (w429289 w003187 w740780 w214088 w904206 w683045 w829652 w583652 w215816 w995887 w037565 w991434 w244461 w072588 w710360)

section Values
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem w484396 {n : ℤ} {e : ℕ} {x : Fin e → h.W.M.W} :
    x ∈ (w868010 E s n e).1 ↔ ∀ v, x ∈ (w211527 E v (n * s v) e).1 := by
  rw [w868010, ← Finset.inf_univ_eq_iInf, v747052.Sub.w257107, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

theorem w943095 (h₀ : E.w932892 (0, 1)) (hW : h.w081161 E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    v747052.Sub.map (w375952 E s e) (v747052.Sub.w530411 (w868010 E s n e)
      (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      w868010 E s (n + 1) (e + ∑ v, s v) := by
  have hle := w514611 E hW n he
  have w441061 : ∀ S : h.W.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ v747052.Sub.v663963 (w375952 E s e) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (v747052.Sub.v186788.2 fun x hx => ?_)
    have h2 : v089970 h.W.M.W (w375952 E s e) x = 0 := by
      have := (Submodule.mem_inf.1 hx).2
      rw [v747052.Sub.v205885] at this
      simpa using this
    rw [w232276 E h₀ he h2]
    exact Submodule.zero_mem _
  have hlg : w322504.w553964 (w868010 E s (n + 1) (e + ∑ v, s v)) ≤ w322504.w553964 (v747052.Sub.map (w375952 E s e)
      (v747052.Sub.w530411 (w868010 E s n e)
        (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))) := by
    refine (w062563 E s n e).trans (le_of_eq ?_)
    have w428092 := w322504.w361357 (w375952 E s e) (v747052.Sub.w530411 (w868010 E s n e)
      (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [w441061, w322504.w629957, add_zero] at w428092
    rw [← w428092, w322504.w008455, w904492.w918782, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ =>
      (Fin.sum_univ_eq_sum_range (fun i => w322504.w553964 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm
  exact hle.lt_or_eq.resolve_left fun hlt => absurd (w322504.w367611 hlt) (not_lt.2 hlg)

theorem w162002 {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    v089970 h.W.M.W (w904492.w781849 ((0 : L), (1 : L)) e) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [w830422, Finset.sum_eq_single ⟨0, he⟩]
  · simp [w904492.w781849]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [w904492.w781849, zero_pow this]
  · simp

theorem w988503 (Q : L[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → h.W.M.W) :
    v089970 h.W.M.W (w904492.w165934 Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [w830422, Finset.sum_eq_single ⟨0, he⟩]
  · simp [w904492.w165934]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [w904492.w165934, hj0]
  · simp

theorem w169942 (h₀ : E.w932892 (0, 1)) : (w882052 E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, w882052, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using w357428 E h₀ v)

theorem w306989 (hW : h.w081161 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) : w040808 e (w882052 E s ^ 2) y ∈ (w868010 E s n e).1 := by
  rw [w484396]
  intro w
  have w110546 : (1 : L[X]).natDegree < 1 := by simp
  have hw : w ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ w
  have h0 := w128898 E w (w762843 E hW n w hy)
  have h1 := w378864 E w w110546 h0 (Finset.univ.erase w) (fun u => w390915 E u 0) (fun u => s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, w206463 (w390915 E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (w215816 _ _ _).trans_lt (by omega)
  have h2 := w589841 E w hdP h1 (s w * 2)
  have w999239 : (w206463 (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P).natDegree < 1 + T + s w * 2 :=
    natDegree_mul_le.trans_lt (by have := w583652 (E.g w 0 0, E.g w 0 1) (s w * 2); omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u => s u * 2) hw, Finset.sum_mul]
  have h3 := w892607 E w w999239 h2 ((0 : L), (1 : L)) (e - 1 - 2 * ∑ v, s v)
  have hQ : w206463 ((0 : L), (1 : L)) ^ (e - 1 - 2 * ∑ v, s v) * (w206463 (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      w882052 E s ^ 2 := by
    have e1 : w206463 ((0 : L), (1 : L)) = 1 := by simp [w206463]
    rw [e1, one_pow, one_mul, hP, mul_one, w798856,
      ← Finset.mul_prod_erase Finset.univ (fun u => w206463 (w390915 E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by push_cast; ring] at h3
  exact (w417294 E w (by omega)).1 h3

theorem w349133 (h₀ : E.w932892 (0, 1)) (hW : h.w081161 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ v747052.Sub.map (w904492.w781849 ((0 : L), (1 : L)) e) (w868010 E s n e) := by
  have he0 : 0 < e := by omega
  have hc : (w882052 E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (w169942 E h₀) (w169942 E h₀)
  rw [v747052.Sub.v186788]
  intro y hy
  have hy' : (fun _ : Unit => y ()) ∈ (W (n - 1)).1 := hy
  refine v747052.Sub.v501117.2 ⟨((w882052 E s ^ 2).coeff 0)⁻¹ • w040808 e (w882052 E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (w306989 E hW n he hy'), ?_⟩
  rw [map_smul, w162002 he0]
  funext u
  simp [w040808, smul_smul, inv_mul_cancel₀ hc]

end Values

end w883580.Field.w569962.w842134
