import P.M36065
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w400519 : w864693 := by
  intro G K hI w385405 w924505 hD L Ω F _ _ _ _ _ _ t hB X b S M hM hS β hβ η hη
  have n1 := (Finset.mem_filter.mp hβ).1
  have d1 := (Finset.mem_filter.mp hβ).2
  have sk := K.skel L S
  obtain ⟨v2, e2⟩ := (sk.2.2.2.2.1 hS β n1).2 hβ
  obtain ⟨f1, f2, -, w816711⟩ := sk.2.2.2.1 β n1 v2
  have w802905 := (sk.2.2.2.2.1 hS β n1).1.mp hβ
  have d0 : S.d (S.w224517 β).1 = 0 := (hS.2 _ (S.w093545.mpr n1)).mpr (by rwa [S.w460929])
  have tt := (w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)
  obtain ⟨-, -, x1, w838305⟩ := K.coord L Ω F t hB X b S M hM (S.w278090 β)
  have x0 : M.v (S.w224517 (S.w278090 β)).1 (M.par (S.w278090 β)) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have w575353 : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : w553964 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  obtain ⟨c, c0, c1, c2⟩ := w267866.v607117 hB b
    (max_lt ((w607921 x0).mp (w838305 f1).1) ((w607921 w575353).mp (r1 ▸ hη)))
  have w246440 : b.1 c ≠ 0 := (map_ne_zero _).mpr c0
  have mid : M.w698470 b.1 (S.w278090 β) c := ⟨c2, fun _ => (le_max_left _ _).trans_lt c1⟩
  have hE : S.w469873 {S.w278090 β} := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact ⟨f1, fun h => S.w842525.mp f1 (Finset.mem_singleton.mp h)⟩
  have w470490 := Finset.mem_singleton_self (S.w278090 β)
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := w385405 L Ω F t hB X b S M hM {S.w278090 β} (fun _ => c) hE fun γ hγ =>
    Finset.mem_singleton.mp hγ ▸ mid
  have w456038 : S₁.w224517 (e.up β) = e.up (S.w224517 β) := R.keep β (fun h => f2 (Finset.mem_singleton.mp h).symm)
    fun h => w802905 (Finset.mem_singleton.mp h ▸ e2)
  have w475049 := (R.cut _ w470490).2
  have m1 := (R.nodes β).mpr n1
  have w066881 := (R.nodes _).mpr (S.w093545.mpr f1)
  have w187560 : S₁.val (S₁.w224517 (e.up β)).1 = 2 := by rw [w456038, e.fst, R.val, v2]
  obtain ⟨g1, g2, w731638, w969539⟩ := (K.skel L S₁).2.2.2.1 _ m1 w187560
  have w303567 : S₁.w278090 (e.up β) = S₁.w224517 (e.up (S.w224517 (S.w278090 β))) := by
    rcases (w969539 _ w066881).mp (by rw [w456038, e.fst, e.fst, tt]) with h | h
    · exact (f2 (S.w818513 (e.up.injective (h.trans w456038)))).elim
    · rw [h, S₁.w460929]
  have w824431 : (S₁.w278090 (e.up β)).1 ≠ (e.up β).1 := by
    rw [w303567, w475049, e.fst]
    exact ((R.w215328 _ w470490).1 _).symm
  have hL : S₁.w637681 {(S₁.w224517 (e.up β)).1} := by
    refine ⟨?_, fun γ hγ h1 h2 => S₁.other γ (S₁.w842525.mp hγ) (h2.trans h1.symm), fun γ hγ h _ => ?_⟩
    · rintro _ rfl
      refine ⟨?_, .inr w187560⟩
      rw [w456038, e.fst, e.w236986]
      exact (hS.1 _).2 d0
    · rcases (w969539 _ (S₁.w093545.mpr hγ)).mp h with h | h <;> rw [S₁.w818513 h]
      · exact w824431
      · rw [w731638]
        exact w824431.symm
  obtain ⟨S₂, M₂, e', h₂, p1, -, p2, w042049⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ hL
  obtain ⟨i', hi'⟩ := (p1 (e.up β).1).mp (S₁.other _ (S₁.w842525.mp m1)).symm
  obtain ⟨β', hβ'⟩ := e'.w069986 _ _ hi'.symm
  have w894543 : β' ∈ S₂.v259673 := S₂.w842525.mpr fun h => by
    have := p2 β'
    rw [h, hβ', w753444.next, if_pos (Set.mem_singleton _)] at this
    exact g2 this.symm
  have len : M₂.v725453 β' = M.v113546 β - w553964 (b.1 c) := by
    rw [w042049 β' w894543, hβ', if_pos (Set.mem_singleton _), w289150.v113546, w303567,
      ((K.coord L Ω F t hB X b S₁ M₁ h₁ _).2.2.2 w066881).2, w289150.v725453, w289150.v725453, w456038, w475049, e.fst, e.v, R.par, R.par,
      (hI L Ω F t hB X b S M hM _ c _ c0 mid (hm _ w470490)).2.2.2 f1, w289150.v113546, add_sub_assoc]
    rfl
  refine ⟨S₂, M₂, h₂, β', w894543, ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e'.v, ← e'.fst, hβ', e.fst, e.v]
  · rw [← e'.ord, hβ', e.ord]
  · have := (w240364 w246440 w575353).mpr ((le_max_right _ _).trans c1.le)
    linarith
  · have := (w607921 w246440).mpr c2
    linarith

end w439130.w902588.w281130
