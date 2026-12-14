module
public import P.M57794
public import P.M73053
public import P.M76010
public import P.M22454
public import P.M86677

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466

namespace w653223

open w904492
open scoped Matrix

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w855270 (l l' f : K[X]) {d e j : ℕ} (hf : f.natDegree ≤ d) (hj : j < e) :
    ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      (∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i))) *
        (l ^ j * l' ^ (e - 1 - j)) := by
  have e1 : ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      ∑ m ∈ Finset.range (e + d), C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m)) :=
    Fin.sum_univ_eq_sum_range (fun m => C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m))) (e + d)
  have e2 : ∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i)) =
      ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i))) (d + 1)
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (show j ≤ e + d by omega),
    Finset.sum_eq_zero (s := Finset.range j), zero_add, Finset.sum_Ico_eq_sum_range]
  · beta_reduce
    refine (Finset.sum_subset (Finset.range_mono (show d + 1 ≤ e + d - j by omega)) ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        show e + d - 1 - (j + i) = (d + 1 - 1 - i) + (e - 1 - j) by omega]
      ring
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_X_pow', if_neg (by omega), C_0, zero_mul]

theorem w161769 (g : Matrix (Fin 2) (Fin 2) K) {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) (e : ℕ) :
    w741098 g (e + d) * w165934 q e (e + d) =
      w165934 (∑ i : Fin (d + 1), C (q.coeff i) * (w881701 g 0 ^ (i : ℕ) * w881701 g 1 ^ (d + 1 - 1 - i)))
        e (e + d) * w741098 g e := by
  have hcols : w741098 g e =
      w042289.w270753 (fun j : Fin e => w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)) e := by
    have h1 := w042289.w312428 g e e
    rwa [w042289.w078104, w042289.w672041, Matrix.one_mul] at h1
  rw [hcols, w042289.w884667 _ (fun j => w042289.w710165 g j)]
  ext r j
  have hcol : (w741098 g (e + d) * w165934 q e (e + d)) r j =
      (w741098 g (e + d) *ᵥ w175413.v325187 (e + d) (q * X ^ (j : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w165934, w175413.v325187]
  rw [hcol, w175413.w335132]
  simp only [w175413.v325187, w042289.w270753]
  rw [w855270 _ _ _ hq j.2]

theorem w842109 {U : ℕ → M.Sub Unit} (hU : Monotone U) {q : K[X]} (hq : q.coeff 0 ≠ 0)
    (e d : ℕ) :
    (w327440.v347674 U (e + d)).v663963 (w165934 q e (e + d)) = w327440.v347674 U e := by
  apply le_antisymm
  · rw [v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.v205885] at hx
    have hx' := w883580.w360395.1 hx
    refine w883580.w360395.2 ?_
    have key : ∀ n : ℕ, ∀ m : Fin e, (m : ℕ) = n → (fun _ : Unit => x m) ∈ (U m).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hm
        have hlt : (m : ℕ) < e + d := by omega
        have hout := hx' ⟨m, hlt⟩
        have hsum : (fun _ : Unit => v089970 M.W (w165934 q e (e + d)) x ⟨m, hlt⟩) =
            ∑ i : Fin e, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) := by
          funext u
          rw [Finset.sum_apply]
          rfl
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hout
        have w220781 : ∑ i ∈ Finset.univ.erase m, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) ∈
            (U m).1 := by
          refine Submodule.sum_mem _ fun i hi => ?_
          by_cases hi' : (i : ℕ) < m
          · exact Submodule.smul_mem _ _
              (v747052.Sub.v186788.1 (hU (le_of_lt hi')) (ih i (by omega) i rfl))
          · have w713276 : (i : ℕ) ≠ m := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
            rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
            exact Submodule.zero_mem _
        have hm0 : (q * X ^ (m : ℕ)).coeff m = q.coeff 0 := by
          rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
        have hdiff := Submodule.sub_mem _ hout w220781
        rw [add_sub_cancel_right, hm0] at hdiff
        exact (Submodule.smul_mem_iff _ hq).1 hdiff
    exact fun m => key m m rfl
  · rw [← v747052.Sub.w122697]
    refine w327440.w645845 hU fun i j hij => ?_
    show (q * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', if_neg (by omega)]

theorem w082682 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (h0 : ∑ i ∈ Finset.range (d + 1), f.coeff i * (w110438 g).1 ^ i * (w110438 g).2 ^ (d - i) ≠ 0) (e : ℕ) :
    (w327440.v272779 g U (e + d)).v663963 (w165934 f e (e + d)) = w327440.v272779 g U e := by
  classical
  obtain ⟨y, hy⟩ := w175413.w024960 hg (w175413.v325187 (d + 1) f)
  obtain ⟨q, w577688, rfl⟩ := w175413.w824963 y
  have w146431 : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).1 w577688 N (by omega)
  have hfd : f.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_le_of_natDegree_le hf).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have w190203 : q.coeff 0 ≠ 0 := by
    intro w190203
    apply h0
    have hL : (w781849 (w110438 g) (d + 1) *ᵥ w175413.v325187 (d + 1) f) () =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (w110438 g).1 ^ i * (w110438 g).2 ^ (d - i) := by
      rw [Finset.sum_range]
      simp only [Matrix.mulVec, dotProduct, w781849, w175413.v325187, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : (g 0 0 * (w110438 g).1 + g 0 1 * (w110438 g).2, g 1 0 * (w110438 g).1 + g 1 1 * (w110438 g).2) =
        ((0 : K), g.det) := by
      simp only [w110438, Matrix.det_fin_two, Prod.mk.injEq]
      constructor <;> ring
    rw [← hL, hy, Matrix.mulVec_mulVec, w904492.w911748, hp]
    simp only [Matrix.mulVec, dotProduct, w781849, w175413.v325187]
    rw [Fin.sum_univ_succ]
    simp [w190203]
  have w296595 : f = ∑ i : Fin (d + 1), C (q.coeff i) * (w881701 g 0 ^ (i : ℕ) * w881701 g 1 ^ (d + 1 - 1 - i)) := by
    have hy' := hy
    rw [w175413.w335132] at hy'
    exact w175413.w139590 hfd (w175413.w346564 g _) hy'
  have hF : ∀ n, IsUnit (w741098 g n).det := fun n => (w879700 hg n).isUnit
  have key : w741098 g (e + d) * w165934 q e (e + d) = w165934 f e (e + d) * w741098 g e := by
    rw [w161769 g w146431 e, ← w296595]
  have w415429 : (w741098 g (e + d))⁻¹ * w165934 f e (e + d) = w165934 q e (e + d) * (w741098 g e)⁻¹ := by
    calc (w741098 g (e + d))⁻¹ * w165934 f e (e + d)
        = (w741098 g (e + d))⁻¹ * (w165934 f e (e + d) * w741098 g e) * (w741098 g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = w165934 q e (e + d) * (w741098 g e)⁻¹ := by
          rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + d)), Matrix.one_mul]
  simp only [w327440.v272779]
  rw [v747052.Sub.w922803 (Matrix.mul_nonsing_inv _ (hF (e + d))) (Matrix.nonsing_inv_mul _ (hF (e + d))),
    v747052.Sub.w922803 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    v747052.Sub.v915491, w415429, ← v747052.Sub.v915491, w842109 hU w190203]

end w653223

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)
variable {k : ℕ}

theorem w384090 (E : h.w555175 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e d : ℕ)
    (F : (𝓞 L)[X]) (hF : F.natDegree ≤ d) (h0 : w009707 F d (w904492.w110438 (E.g v)) ≠ 0) :
    v747052.Sub.v663963 (toF (w904492.w165934 F e (e + d))) (w206966 E z v a (e + d)) = w206966 E z v a e := by
  have hU : Monotone fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    intro i j hij
    apply (z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have w428092 : (toF (w904492.w165934 F e (e + d)) : Matrix (Fin (e + d)) (Fin e) L) =
      w904492.w165934 (F.map (algebraMap (𝓞 L) L)) e (e + d) := by
    rw [toF, w904492.w095231]
  have w795580 : (F.map (algebraMap (𝓞 L) L)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hF
  have w918091 : ∑ i ∈ Finset.range (d + 1), (F.map (algebraMap (𝓞 L) L)).coeff i *
      (w904492.w110438 (E.g v)).1 ^ i * (w904492.w110438 (E.g v)).2 ^ (d - i) ≠ 0 := by
    convert h0 using 1
    unfold w009707
    simp only [Polynomial.coeff_map]
  rw [w428092]
  exact w653223.w082682 (E.det v) hU w795580 w918091 e

theorem w721186 (E : h.w555175 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    v747052.Sub.v663963 (toF (w904492.w165934 (w282760 E v) e (e + 1))) (w206966 E z v (a + 1) (e + 1)) = w206966 E z v a e := by
  have w428092 : (toF (w904492.w165934 (w282760 E v) e (e + 1)) : Matrix (Fin (e + 1)) (Fin e) L) =
      w904492.w165934 (w904492.w881701 (E.g v) 0 ^ 1) e (e + 1) := by
    rw [toF, w904492.w095231, pow_one, w282760, w904492.w175413.w720371, E.cast v]
  rw [w428092]
  have hs := w883580.w606270 (M := h.W.M) (E.det v) 1
    (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - (j : ℝ))) e (e + 1) rfl
  have w382373 : (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  beta_reduce at hs
  rw [w382373] at hs
  exact hs

end w920300.v493898.w704916
