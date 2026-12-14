module
public import P.M39696
public import P.M73053
public import P.M19127
public import P.M87874
public import P.M76010

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.w569962.w842134
open w357961 w903466 w080701 w904492 w327440

open Polynomial in
def w882052 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) (s : Fin k → ℕ) : L[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

theorem w680995 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    v747052.Sub.v663963 (w904492.w165934 (w882052 E s) e (e + ∑ v, s v)) (w868010 E s (n + 1) (e + ∑ v, s v)) =
      w868010 E s n e := by
  classical
  have hinf : ∀ X : Fin k → h.W.M.Sub (Fin (e + ∑ v, s v)),
      v747052.Sub.v663963 (w904492.w165934 (w882052 E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, v747052.Sub.v663963 (w904492.w165934 (w882052 E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show v089970 h.W.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, v747052.Sub.v663963 _ (X v)).1
    rw [w042289.v048871, w042289.v048871]
    rfl
  unfold w868010
  rw [hinf]
  congr 1
  funext v
  have w925635 : ∀ (a : ℤ) (e' : ℕ),
      w211527 E v a e' = v272779 (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [w925635, w925635]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have w728137 : w882052 E s =
      w881701 (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, w881701 (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => w881701 (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, w881701 (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => w881701 (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (w881701 (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => w175413.w628479 _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.w560302 (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [w728137, ← w042289.w250377 _ hp (e + ∑ w, s w), ← v747052.Sub.v915491,
    w606270 (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    w182437 (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

theorem w062563 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    w322504.w553964 (w868010 E s (n + 1) (e + ∑ v, s v)) ≤
      w322504.w553964 (w868010 E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        w322504.w553964 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := v175771 (M := h.W.M) E.g E.det E.w560302 s e
  dsimp only at H
  obtain ⟨-, w513829⟩ := H
  have hq : (∏ v, w881701 (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (w175413.w168982 (E.det v))
  have w795580 : (∏ v, w881701 (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => w175413.w628479 _ 0 _)
  have ht := w011500 (M := h.W.M) hq e (∑ v, s v) w795580
  have hlg := w042289.w125694 ht w513829 (w868010 E s (n + 1) (e + ∑ v, s v))
  have hc : v747052.Sub.v663963 (w165934 (∏ v, w881701 (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (w868010 E s (n + 1) (e + ∑ v, s v)) = w868010 E s n e := w680995 E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → h.W.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : v747052.Sub.map (fun i j => w194193 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (w868010 E s (n + 1) (e + ∑ v, s v)) ≤
      w042289.w498900 (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => v347674 (U v) (s v)) := by
    apply w042289.w412472
    intro v
    have hsub : (Matrix.submatrix (fun i j => w194193 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = w194193 (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (w741098 (E.g v) (e + ∑ v, s v)).det := (w879700 (E.det v) _).isUnit
    have w560890 : w194193 (E.g v) (s v) (e + ∑ v, s v) * w741098 (E.g v) (e + ∑ v, s v) =
        trunc L (s v) (e + ∑ v, s v) := by
      unfold w194193
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc v747052.Sub.map (w194193 (E.g v) (s v) (e + ∑ v, s v)) (w868010 E s (n + 1) (e + ∑ v, s v))
        ≤ v747052.Sub.map (w194193 (E.g v) (s v) (e + ∑ v, s v))
            (w211527 E v ((n + 1) * s v) (e + ∑ v, s v)) := v747052.Sub.v146988 _ (iInf_le _ v)
      _ = v747052.Sub.map (trunc L (s v) (e + ∑ v, s v)) (v347674 (U v) (e + ∑ v, s v)) := by
          show v747052.Sub.map _ (v747052.Sub.map (w741098 (E.g v) _) (v347674 (U v) _)) = _
          rw [v747052.Sub.v708928, w560890]
      _ ≤ v347674 (U v) (s v) := w432581 (hmono v) _ _
  refine (w322504.w168669 hle).trans (le_of_eq ?_)
  rw [w042289.w664505 (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold v347674
  rw [w904492.w918782, Fin.sum_univ_eq_sum_range (fun i => w322504.w553964 (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring


end w883580.Field.w569962.w842134
