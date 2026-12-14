import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

theorem w911203 (hFE : w540610) {k F : Type} [Field k] [Field F] [Algebra k F] [hK : w030724 k F] :
    Nonempty (Frame k F) := by
  obtain ⟨x, hx, -⟩ := hK.w059386
  have hnc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hFE k F x hnc
  exact ⟨⟨x, D, hD⟩⟩

theorem v211053.w221478 {k F : Type} [Field k] [Field F] [Algebra k F] (P : w877358 k F) (n : ℤ) :
    v211053.v957260 (Finsupp.single P n : v211053 k F) = n := by
  unfold v211053.v957260
  exact Finsupp.sum_single_index rfl

theorem w791198 : w498545 := by
  intro w181890 w730030 hDN w908336 w147088 hI w065424 w512847 hM hFE hIP
  have w028192 : w536477 := by
    intro k F _ _ _ _ E hE
    obtain ⟨Φ⟩ := w911203 hFE (k := k) (F := F)
    have h := w181890 k F Φ E
    have w075212 : (Φ.K - E).v957260 < 0 := by
      rw [v211053.w670036, w730030 k F Φ]; omega
    rw [hDN k F _ w075212, finrank_bot] at h
    push_cast at h
    omega
  refine ⟨w028192, ?_, ?_⟩
  · intro k F _ _ _ _ E P hE
    have h1 := w028192 k F E (by omega)
    have h2 := w028192 k F (E - Finsupp.single P 1) (by rw [v211053.w670036, v211053.w221478]; omega)
    rw [v211053.w670036, v211053.w221478] at h2
    omega
  · intro k F _ _ _ _ E hE
    have := hIP k F
    obtain ⟨P⟩ : Nonempty (w877358 k F) := inferInstance
    set A : v211053 k F := E - (E.v957260 + 1) • Finsupp.single P 1 with hA
    have w526915 : A.v957260 = -1 := by
      rw [hA, v211053.w670036, v211053.w276862, v211053.w221478]; ring
    have w120795 : A ≤ E := by
      intro Q
      rw [hA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have : 0 ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      nlinarith
    have h := w147088 k F A E w120795
    rw [hDN k F A (by omega), finrank_bot, v211053.w670036, w526915] at h
    push_cast at h
    omega

end w439130.w902588
