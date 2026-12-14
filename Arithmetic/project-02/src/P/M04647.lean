import P.M96539

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w911523 : w146149 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 a c c' hc hc'
  have hC := G.w482450
  have hR := G.w246212.mean L Ω t hB
  have hV := hM.tow398337
  have g1 := (K.fill L Ω F t hB X b S M hM).group
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  rw [← hV.w134389 hC hR _ hc, ← hV.w134389 hC hR _ hc']
  have two := fun γ => w145365 K.skel hβ h2 (γ := γ)
  have f1 := w916601.w206107 S β
  have f2 : S.w278090 β ∈ S.v259673 := (w916601.w171717 S β).elim (fun h => h.symm ▸ hβ) id
  generalize hi : (S.w224517 β).1 = i at *
  obtain ⟨e, -, he⟩ := hV.w130503 (g1 i) ha
  have w253539 := (hV.w978195 he.le).mp he
  let Z := (hC.w907986 Ω F a ha).toFinset
  let ι : w877358 L (S.K i) ↪ S.w931005 := .sigmaMk (β := fun i => w877358 L (S.K i)) i
  let B₀ := (S.v259673 ∪ Z.image M.sp).preimage ι ι.injective.injOn ∪ (v964276 L (M.red i (e • a))).support
  have w747348 : ∀ γ ∈ B₀.map ι, γ.1 = i := fun γ h => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp h
    rfl
  have w583709 : ∀ γ : S.w931005, γ.1 = i → γ ∈ S.v259673 ∪ Z.image M.sp → γ ∈ B₀.map ι := by
    rintro ⟨_, P⟩ rfl h
    exact Finset.mem_map.mpr ⟨P, Finset.mem_union_left _ (Finset.mem_preimage.mpr h), rfl⟩
  have s1 : v248950 (M.v895175 i) a = ∑ γ ∈ B₀.map ι, M.w361913 γ a := by
    rw [w340256 _ a Z fun x _ h => by simpa [Z] using h, Finset.sum_congr rfl fun γ _ => M.w151807 hC γ ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨γ, h1, h3⟩ := h
      rw [Finset.sum_eq_single_of_mem γ (w583709 γ h1 ?_), if_pos h3]
      · refine fun δ hδ w713276 => if_neg fun h4 => ?_
        rcases M.w456593 h3 h4 with h5 | rfl
        · exact w713276 h5
        · exact S.other γ w713276 ((w747348 _ hδ).trans h1.symm)
      · by_cases hn : γ ∈ S.v259673
        · exact Finset.mem_union_left _ hn
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, hx, h3.elim id fun h => h.trans (S.w104225.mp hn)⟩)
    · exact (Finset.sum_eq_zero fun γ hγ => if_neg fun h3 => h ⟨γ, w747348 γ hγ, h3⟩).symm
  have s2 : ∑ γ ∈ B₀.map ι, M.tow815563.o Ω γ.1 γ.2 a = 0 := by
    rw [Finset.sum_map, ← hC.w962636 L _ _ w253539, v211053.v957260,
      Finsupp.sum_of_support_subset _ (s := B₀) Finset.subset_union_right _ fun _ _ => rfl]
    exact Finset.sum_congr rfl fun P _ => (hV.w134389 hC hR P he).trans (v432712 hC.w907986 w253539 P).symm
  have w624511 : (B₀.map ι).filter (· ∈ S.v259673) = {S.w224517 β, S.w224517 (S.w278090 β)} := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => two γ h.2 (w747348 γ h.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨w583709 _ hi (Finset.mem_union_left _ (S.w093545.mpr hβ)), S.w093545.mpr hβ⟩
    · exact ⟨w583709 _ f1 (Finset.mem_union_left _ (S.w093545.mpr f2)), S.w093545.mpr f2⟩
  refine s1.trans ?_
  rw [Finset.sum_congr rfl fun γ _ => hM.w953710 hC hR g1 γ ha, Finset.sum_add_distrib, s2, zero_add,
    ← Finset.sum_filter, w624511]
  split_ifs with h
  · rw [Finset.sum_pair fun e => h (S.w818513 e).symm, S.w460929, S.w460929]
  · rw [not_not.mp h, Finset.pair_eq_singleton, Finset.sum_singleton, S.w460929, add_zero]

end w439130.w902588.w281130
