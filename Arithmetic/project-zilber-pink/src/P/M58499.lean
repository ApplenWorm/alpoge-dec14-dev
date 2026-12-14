module
public import P.M07302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.w569962.w842134
open w357961 Polynomial
open w883580.w668045 (w429289 w003187 w740780 w214088 w904206 w683045 w829652 w583652 w215816 w995887 w037565 w991434 w244461 w072588 w710360)

section w671985
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem w762843 (hW : h.w081161 E s W) (n : ℤ) (w : Fin k) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) :
    (fun _ : Unit => y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  have := v747052.Sub.v186788.1 h hy
  simpa using this

theorem w638147 (hW : h.w081161 E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit => y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  have h1 := w998072 (E.z p.1) (a := (n : ℝ) * s p.1) (by push_cast; linarith) hy
  exact v747052.Sub.v186788.1 (hW.ge p.1 n) h1

theorem w201962 (hW : h.w081161 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    w040808 (e + ∑ v, s v) (w429289 s e (w390915 E) p) y ∈ (w211527 E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := w740780 he p
  have w110546 : (1 : L[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit => y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      convert hy using 3
      push_cast
      ring_nf
    have h0 := w128898 E w hy'
    have h1 := w378864 E w w110546 h0 (Finset.univ.erase w) (fun u => w390915 E u 0) (fun u => 3 * s u)
    have w469865 : ((∏ u ∈ Finset.univ.erase w, w206463 (w390915 E u 0) ^ (3 * s u)) * 1).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u := by
      rw [mul_one]
      exact (w215816 _ _ _).trans_lt (by omega)
    have h2 := w892607 E w w469865 h1 (w390915 E w 1) (w003187 s e w - i)
    have w999239 : (w206463 (w390915 E w 1) ^ (w003187 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, w206463 (w390915 E u 0) ^ (3 * s u)) * 1)).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u + (w003187 s e w - i) := by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (w583652 _ _)
        (w215816 _ _ _) |>.trans_lt (by omega))
    have h3 := w589841 E w w999239 h2 i
    have hQ : w206463 (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (w206463 (w390915 E w 1) ^ (w003187 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, w206463 (w390915 E u 0) ^ (3 * s u)) * 1)) = w429289 s e (w390915 E) ⟨w, i⟩ := by
      simp only [w429289, w390915, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (w417294 E w (by simp only at hsum; omega)).1 h3
  · have hwv : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have hy' := w762843 E hW n w (w638147 E hW n ⟨v, i⟩ hy)
    have h0 := w128898 E w hy'
    have h1 := w378864 E w w110546 h0 ((Finset.univ.erase v).erase w) (fun u => w390915 E u 0)
      (fun u => 3 * s u)
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, w206463 (w390915 E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (w215816 _ _ _).trans_lt (by omega)
    have h2 := w892607 E w hdP h1 (w390915 E v 1) (w003187 s e v - i)
    have w999239 : (w206463 (w390915 E v 1) ^ (w003187 s e v - i) * P).natDegree < 1 + T + (w003187 s e v - i) :=
      natDegree_mul_le.trans_lt (by have := w583652 (w390915 E v 1) (w003187 s e v - i); omega)
    have h3 := w892607 E w w999239 h2 (w390915 E v 0) i
    have w780940 : (w206463 (w390915 E v 0) ^ (i : ℕ) * (w206463 (w390915 E v 1) ^ (w003187 s e v - i) * P)).natDegree <
        1 + T + (w003187 s e v - i) + i :=
      natDegree_mul_le.trans_lt (by have := w583652 (w390915 E v 0) i; omega)
    have h4 := w589841 E w w780940 h3 (3 * s w)
    have hQ : w206463 (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (w206463 (w390915 E v 0) ^ (i : ℕ) *
        (w206463 (w390915 E v 1) ^ (w003187 s e v - i) * P)) = w429289 s e (w390915 E) ⟨v, i⟩ := by
      rw [hP, w429289, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u => w206463 (w390915 E u 0) ^ (3 * s u)) hwv]
      simp only [w390915]
      ring
    have hT' : T + 3 * s w = ∑ u ∈ Finset.univ.erase v, 3 * s u :=
      Finset.sum_erase_add _ (fun u => 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by push_cast; ring] at h4
    exact (w417294 E w (by simp only at hsum; omega)).1 h4

theorem w514611 (hW : h.w081161 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    v747052.Sub.map (w375952 E s e) (v747052.Sub.w530411 (w868010 E s n e)
      (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      w868010 E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w => ?_
  rw [v747052.Sub.w122697, v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.w509559] at hx
  rw [v747052.Sub.v205885, w900756]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := hx.1
    rw [← w680995 E s n e] at h1
    exact v747052.Sub.v186788.1 (iInf_le (fun v => w211527 E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (v747052.Sub.v205885.1 h1)
  · exact w201962 E hW n he p ((w904492.w380618 _ _).1 hx.2 p) w

end w671985

end w883580.Field.w569962.w842134
