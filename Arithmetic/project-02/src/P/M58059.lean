import P.M08185
import P.M40265

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w084581 : w235835 := by
  intro cl ad w222759 w590779 L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨fun c => ⟨(ad.mean L Ω t ht).residue b c, fun ⟨_, h⟩ => h.le⟩, fun _ _ _ => w623087.v633342,
    fun _ _ _ _ h h' => ⟨h.add h', h.mul h'⟩, fun _ _ _ _ => w048352 hM, fun i f g n hf hg => ?_,
    fun i _ s f h => (hM.tow398337.w503447 s f h).symm, fun β n q => ?_, w000150 M, w950225 M, fun D₀ => ?_⟩
  · rw [hM.w574632 i _ _ hf (by simp [hg]), hM.tow398337.w096968 hg]
  · obtain ⟨h1, -, h0⟩ := w222759.vertex L Ω F t ht X b S M hM.pre β.1
    have h2 := (h1 _ (hM.par β).1.2.1 fun c hc => by
      have := (hM.par β).2.1
      by_cases c0 : c = 0
      · simp [hc, c0, β.2.v511322] at this
      · simp [hc, cl.w041664 L _ β.2 c c0] at this).2
    have h3 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) = 1 := by
      rw [map_div₀, h2, div_self (by simpa using h0)]
    have h4 : q / X.D (M.par β) ^ n = q / X.D (M.z β.1) ^ n / (X.D (M.par β) / X.D (M.z β.1)) ^ n := by
      rw [div_zpow, div_div_div_cancel_right₀ (zpow_ne_zero _ h0)]
    have h5 := (w590779 L Ω F t ht hg X b S M hM).1 β.1 _ (hM.par β).1.2.1
    rw [w289150.w785338, zpow_one] at h5
    rw [h4]
    refine ⟨by rw [map_div₀, map_zpow₀, h3, one_zpow, div_one, w289150.w393737], fun hq => ?_⟩
    rw [hM.tow398337.w902229 hq (by rw [map_zpow₀, h3, one_zpow]), hM.tow398337.w096968 h3, h5]
    rfl
  · have : ∀ i, ∃ x, (M.sp x).1 = i ∧ M.sp x ∉ S.v259673 ∧ x ∉ D₀ := fun i => by
      obtain ⟨P, hP, hP'⟩ := (S.w883876 cl.w807625 i).exists_notMem_finite
        ((D₀.image M.sp).finite_toSet.preimage (sigma_mk_injective (β := fun i => w877358 L (S.K i)) (i := i)).injOn)
      obtain ⟨x, hx⟩ := hM.w571671 ⟨i, P⟩
      have hx : M.sp x = ⟨i, P⟩ := hx.elim id fun h => h.trans (S.w104225.1 hP)
      exact ⟨x, by rw [hx], hx ▸ hP, fun h => hP' (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, h, hx⟩))⟩
    choose y h1 h2 h3 using this
    refine ⟨Finset.univ.image y, ⟨?_, by simpa using h2, fun i => ⟨y i, by simp, h1 i⟩⟩,
      Finset.disjoint_right.2 (by simpa using h3)⟩
    intro x hx x' hx' h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← h1 i, h, h1 j]

end w439130.w902588.v581810
