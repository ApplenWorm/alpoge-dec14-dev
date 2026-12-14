import P.M69035
import P.M26400
import P.M30835
import P.M39891

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888

theorem w857213 : w801965 := by
  intro w359813 ι _ _ dep n k w713276 w578199 hι hn
  have hnum : E.w497490.w689155 := E.w497490.w047735 E.w497490.w944859
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 w713276) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := w713276
    exact le_trans (w578199 l).1 (w578199 l).2
  have : Nonempty (w846893.v973332 dep) := by
    obtain ⟨l⟩ := w713276
    exact ⟨⟨(l, 0), (w578199 l).1⟩⟩
  have hb1 : 1 ≤ E.w497490.o097893 dep := Fintype.card_pos
  have w051119 : E.w497490.o097893 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : w846893.v973332 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (w578199 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.w497490.o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have w472461 : ∀ β : w846893.v973332 dep, w957165 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (w578199 β.1.1).2
  obtain ⟨hε0, w316566, w441724, w936743⟩ := E.w497490.w944859.2 (E.w497490.o097893 dep) k hk
  obtain ⟨hA1, hN, hAF, w498977, w001928⟩ := hnum (E.w497490.o097893 dep) n k hb1 hn1 hk
  obtain ⟨hA, w573381, par⟩ := E.w497490.w439829 (w846893.v973332 dep) (w957165 dep) n
    (E.w497490.w791079 (E.w497490.o097893 dep) k) hε0 w441724 hn1 w472461
  have core := w359813 dep n k w713276 w578199 hk (E.w497490.w791079 (E.w497490.o097893 dep) k) hε0 w316566 w441724 w936743
    (E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    (E.w497490.w700949 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    (E.w497490.w224414 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    (E.w497490.w784673 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k)) hA w573381 par
  have hmono : (E.w497490.w472919 (E.w497490.o097893 dep) n k : ℝ) ≤ E.w497490.w780137 k := by
    exact_mod_cast E.w497490.w177330 _ _ _ _ _ _ w051119 hn le_rfl
  refine ⟨⟨E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k), E.w497490.w791079 (E.w497490.o097893 dep) k, hA, hε0⟩,
    hAF.trans hmono, w316566, ?_, ?_, ?_⟩
  · show E.w497490.w791079 (E.w497490.o097893 dep) k / E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.w497490.w780137 k : ℝ) *
      (E.w497490.w791079 (E.w497490.o097893 dep) k / E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, w218117⟩ := core p W ζ ξ σ l Z w y hC hU hw ((w001928.trans hmono).trans hσ) hp
    refine ⟨?_, w218117⟩
    calc (1 : ℝ) ≤ E.w497490.w472919 (E.w497490.o097893 dep) n k *
          (E.w497490.w224414 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k) / 2) := w498977
      _ ≤ E.w497490.w780137 k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end w439130.w906888.w731238.w893160
