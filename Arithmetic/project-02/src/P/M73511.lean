import P.M20203
import P.M49711
import P.M32220

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w808815 : w789479 := by
  intro G hG
  constructor
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    have hV := hM.tow398337
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨hz, le⟩ := h1 _ _ (h2 S _ hV i).1
    choose up w974735 w418967 using hV.w429765 i
    have key : ∀ f, M.v i f ≤ 1 → M.red i (X.D (up (M.red i f)) / X.D (M.z i)) = M.red i (X.D f / X.D (M.z i)) :=
      fun f hf => by
        rw [hV.w511416 ((le _).trans (w974735 _)) ((le _).trans hf), ← sub_div, ← map_sub]
        exact (le _).trans_lt ((hV.w511416 (w974735 _) hf).1 (w418967 _))
    have int : ∀ y, M.v i (X.D (up y) / X.D (M.z i)) ≤ 1 := fun y => (le _).trans (w974735 y)
    let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
      { toFun := fun y => M.red i (X.D (up y) / X.D (M.z i))
        map_add' := fun y y' => by
          have := key _ (hV.w924352 (w974735 y) (w974735 y'))
          rwa [hV.w315292 _ _ _ (w974735 y) (w974735 y'), w418967, w418967, map_add, add_div,
            hV.w315292 _ _ _ (int y) (int y')] at this
        map_smul' := fun c y => by
          have := key (algebraMap L Ω c • up y) (by rw [hV.w098248]; exact mul_le_one' (b.v179990 c) (w974735 y))
          rwa [hV.w867490 (b.v179990 c) (w974735 y), w418967, Derivation.map_smul, smul_div_assoc,
            hV.w867490 (b.v179990 c) (int y), ← Algebra.smul_def, ← Algebra.smul_def] at this }
      fun y y' => by
        have := key _ (hV.w585049 (w974735 y) (w974735 y'))
        rwa [hV.w574632 _ _ _ (w974735 y) (w974735 y'), w418967, w418967, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
          mul_div_assoc, mul_div_assoc, hV.w315292 _ _ _ (hV.w585049 (w974735 y) (int y')) (hV.w585049 (w974735 y') (int y)),
          hV.w574632 _ _ _ (w974735 y) (int y'), hV.w574632 _ _ _ (w974735 y') (int y), w418967, w418967] at this
    have hx : δ (S.X i).x = 1 := by
      have := key _ (hV.frame i).1
      rwa [(hV.frame i).2, div_self hz, hV.w668737] at this
    have e := G.w482450.w302471 L _ (S.X i).D δ _ (S.X i).hD
    rw [hx, one_smul] at e
    intro f hf
    rw [← e, w289150.w785338, zpow_one]
    exact (key f hf).symm
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨g, -, w364845⟩ := h2 S _ hM.tow398337 i
    refine ⟨fun f hf hn => ⟨w364845 f hf hn, ?_⟩, g, (h1 _ _ g).1⟩
    have le : ∀ z f, w549286 b.1 (M.v i) z → M.v i f ≤ 1 → M.v i (X.D f) ≤ M.v i (X.D z) := fun z f hz hf => by
      have := ((h1 _ _ hz).2 f).trans hf
      rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using (h1 _ _ hz).1)] at this
    exact le_antisymm (le _ _ g hf) (le _ _ (w364845 f hf hn) g.w995748.le)

end w439130.w902588.v349236
