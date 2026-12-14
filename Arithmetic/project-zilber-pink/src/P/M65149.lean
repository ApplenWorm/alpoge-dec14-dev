module
public import P.M25131
public import P.M62837
public import P.M69799

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w569962
namespace w977408
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w170532 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.w081161 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    v747052.Sub.map (w904492.w781849 ((0 : L), (1 : L)) (e + ∑ v, s v)) (w868010 E s (n + 1) (e + ∑ v, s v)) =
      v747052.Sub.map (w904492.w781849 ((0 : L), (1 : L)) e) (w868010 E s n e) := by
  have he0 : 0 < e := by omega
  have w595136 : 0 < e + ∑ v, s v := by omega
  have hc := w842134.w169942 E h₀ (s := s)
  apply le_antisymm
  · rw [← w842134.w943095 E h₀ hW n he, v747052.Sub.v708928, v747052.Sub.w122697, v747052.Sub.v186788]
    intro z hz
    rw [v747052.Sub.w509559] at hz
    rw [v747052.Sub.v205885, w963817, w842134.w900756, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [w842134.w162002 w595136, w842134.w988503 _ he0 w595136]
      refine v747052.Sub.v501117.2 ⟨(w842134.w882052 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, w842134.w162002 he0]
      funext u
      simp
    · have hy := w842134.w638147 E hW n p ((w904492.w380618 _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((w883580.w668045.w429289 s e (w842134.w390915 E) p).coeff 0)
        (v747052.Sub.v186788.1 (w842134.w349133 E h₀ hW n he) hy)
      rw [w842134.w162002 w595136]
      convert hm using 1
      funext u
      simp [w842134.w040808]
  · rw [v747052.Sub.w122697, v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.v205885]
    have h1 := hx
    rw [← w842134.w680995 E s n e] at h1
    refine v747052.Sub.v501117.2 ⟨((w842134.w882052 E s).coeff 0)⁻¹ •
        v089970 h.W.M.W (w904492.w165934 (w842134.w882052 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (v747052.Sub.v205885.1 h1), ?_⟩
    rw [map_smul, w842134.w162002 w595136, w842134.w162002 he0,
      w842134.w988503 _ he0 w595136]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end w977408
end w569962
end w883580.Field
