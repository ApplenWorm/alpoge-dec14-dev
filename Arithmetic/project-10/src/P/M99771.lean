import P.M09089

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w497490
open w357961 w357961.w075803
open w357961.w560388 (w689164 w816080)

theorem w413100 (h1 : w367117) (h2 : w672865) (h3 : w350152) (h4 : w434206) (h5 : w438967) (w911673 : w386237)
    (h7 : w938352) (w376869 : w415613) (w004267 : w015075) (w754179 : w030406) (w206190 : w123480) (h12 : w405530) : w881342 := by
  have w161593 : w154752 := h1
  have w032096 : w420884 := h3 w161593
  have cl : w258627 := h4 w161593
  have la : w805905 := h5 w161593
  have cn : w069973 := w911673 la
  have tot : w821714 := h7 w032096
  have w708589 : w427501 := w376869 cl
  have w626286 : w978796 := w004267 tot w708589
  have lt : w300378 := w754179 w626286 la cn
  have lc : w649467 := w206190 w626286 tot cn
  have gen : w327390 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @w626286 @tot dep

theorem w864690 (h0 : G.w018541) (h1 : w367117) (h2 : w672865) (h3 : w350152) (h4 : w434206) (h5 : w438967) (w911673 : w386237)
    (h7 : w938352) (w376869 : w415613) (w004267 : w015075) (w754179 : w030406) (w206190 : w123480) (h12 : w405530) (h13 : w511789)
    (w428469 : w582479) (w147580 : w048216) (w306891 : w737995) (w299581 : w373782) (w643135 : w406575) : w439130.E.w608433 := by
  have w414210 : w881342 := w413100 h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12
  have hnum : w689155 := w306891 w147580
  refine ⟨w780137, w643135, fun a c hac => w299581 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k w713276 w578199 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 w713276) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := w713276
    exact le_trans (w578199 l).1 (w578199 l).2
  haveI : Nonempty (w560388.w846893.v973332 dep) := by
    obtain ⟨l⟩ := w713276
    exact ⟨⟨(l, 0), (w578199 l).1⟩⟩
  have hb1 : 1 ≤ o097893 dep := Fintype.card_pos
  have w051119 : o097893 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : w560388.w846893.v973332 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (w578199 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have w472461 : ∀ β : w560388.w846893.v973332 dep, w560388.w779380.w957165 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (w578199 β.1.1).2
  obtain ⟨hε0, w316566, w441724, w936743⟩ := w147580.2 (o097893 dep) k hk
  obtain ⟨w819175, -⟩ := w147580.1 (o097893 dep) hb1
  obtain ⟨-, hN, hAF, w498977, w001928⟩ := hnum (o097893 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ w378876 (o097893 dep) n (w791079 (o097893 dep) k) := (hnum (o097893 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, w573381, par⟩ := h13 (w560388.w846893.v973332 dep) (w560388.w779380.w957165 dep) n
    (w791079 (o097893 dep) k) hε0 w441724 hn1 w472461
  have core := w428469 h0 dep n k w713276 w578199 hk (w981723 (o097893 dep)) (w791079 (o097893 dep) k) hε0 w819175 (w414210 dep) w316566 w441724 w936743
    (w378876 (o097893 dep) n (w791079 (o097893 dep) k)) (w700949 (o097893 dep) n (w791079 (o097893 dep) k))
    (w224414 (o097893 dep) n (w791079 (o097893 dep) k)) (w784673 (o097893 dep) n (w791079 (o097893 dep) k)) hA w573381 par
  have hmono : (w472919 (o097893 dep) n k : ℝ) ≤ w780137 k := by
    exact_mod_cast w299581 _ _ _ _ _ _ w051119 hn le_rfl
  refine ⟨⟨w378876 (o097893 dep) n (w791079 (o097893 dep) k), w791079 (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, w316566, ?_, ?_, ?_⟩
  · show w791079 (o097893 dep) k / w378876 (o097893 dep) n (w791079 (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (w780137 k : ℝ) * (w791079 (o097893 dep) k / w378876 (o097893 dep) n (w791079 (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (w001928.trans hmono).trans hσ
    obtain ⟨hl, w218117⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, w218117⟩
    calc (1 : ℝ) ≤ w472919 (o097893 dep) n k * (w224414 (o097893 dep) n (w791079 (o097893 dep) k) / 2) := w498977
      _ ≤ w780137 k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end w439130.E.w497490
