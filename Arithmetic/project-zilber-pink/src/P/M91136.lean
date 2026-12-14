module
public import P.M91974
public import P.M34514

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.w569962.w842134
open w357961 Polynomial
open w883580.w668045 (w429289 w003187 w740780 w214088 w904206 w683045 w829652 w583652 w215816 w995887 w037565 w991434 w244461 w072588 w710360)

section w828779
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) (s : Fin k → ℕ)
  (e : ℕ)

def w390915 (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def w375952 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (w882052 E s * X ^ (j : ℕ)).coeff r)
    (fun p => (w429289 s e (w390915 E) p).coeff r) c

theorem w798856 : w882052 E s = ∏ v, w206463 (w390915 E v 0) ^ s v := rfl

theorem w321492 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    w375952 E s e r (Sum.inl j) = w904492.w165934 (w882052 E s) e (e + ∑ v, s v) r j := rfl

theorem w055089 (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    w375952 E s e r (Sum.inr p) = (w429289 s e (w390915 E) p).coeff r := rfl

theorem w900756 (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    v089970 h.W.M.W (w375952 E s e) x =
      v089970 h.W.M.W (w904492.w165934 (w882052 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, w040808 (e + ∑ v, s v) (w429289 s e (w390915 E) p) (x (Sum.inr p)) := by
  funext r
  simp only [w830422, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, w040808, w321492, w055089]

end w828779

end w883580.Field.w569962.w842134
