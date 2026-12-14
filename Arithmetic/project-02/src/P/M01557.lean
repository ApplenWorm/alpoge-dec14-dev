import P.M36065
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w749138 : w756185 := by
  intro G K hL hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c hc
  have hC := G.w482450
  have hR := G.w246212.mean L Ω t hB
  have cp := zero_le.trans_lt (hc.2 hβ)
  have c0 : c ≠ 0 := (map_ne_zero _).mp cp.ne'
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S M hM β c c0 hc
  obtain ⟨R, V, hW, hz⟩ := (G.w290733 L Ω F t hB b m _ hm.1).2.2.2
  obtain ⟨i⟩ := R.pos
  obtain ⟨rfl, w617143⟩ := hz i
  have w020316 := (hW.frame i).2
  rw [w617143] at w020316
  let E := IntermediateField.adjoin L {(R.X i).x}
  let A : Submonoid F :=
    { carrier := {a | ∃ e : Ω, V.v i (e • a) = 1 ∧ V.red i (e • a) ∈ E}
      one_mem' := ⟨1, by simp, by rw [one_smul, hW.w668737]; exact one_mem E⟩
      mul_mem' := fun ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => ⟨e * e', by rw [← smul_mul_smul_comm, map_mul, h1, h3, one_mul], by
        rw [← smul_mul_smul_comm, hW.w574632 _ _ _ h1.le h3.le]
        exact mul_mem h2 h4⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    rintro a ⟨e, h1, h2⟩ j
    have e1 : e ^ j • a ^ j = (e • a) ^ j := by rw [Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
    exact ⟨e ^ j, by rw [e1, map_zpow₀, h1, one_zpow], by rw [e1, hW.w096968 h1]; exact zpow_mem h2 j⟩
  have w305471 : ∀ (e : Ω) a, V.v i (e • a - 1) < 1 → a ∈ A := fun e a h =>
    have h1 := v619529.w737106 _ h
    ⟨e, h1, by rw [(hW.w511416 h1.le (map_one _).le).mpr h, hW.w668737]; exact one_mem E⟩
  have lin : ∀ ξ, M.par β - algebraMap Ω F ξ ∈ A := fun ξ => by
    rcases le_or_gt (b.1 (ξ / c)) 1 with h | h
    · obtain ⟨l, hl⟩ := hR.residue b _ h
      have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = M.par β / algebraMap Ω F c - algebraMap Ω F (ξ / c) := by
        rw [Algebra.smul_def, map_inv₀, map_div₀]
        field_simp
      refine ⟨c⁻¹, by rw [e1, (hm.1 _).2, max_eq_left h], ?_⟩
      rw [e1, hW.w286203 hm.1.w995748.le ((hW.ext i _).le.trans h), w020316, hW.w692426 (b.v179990 l) hl]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self L _) (E.algebraMap_mem l)
    · have w988070 : algebraMap Ω F ξ ≠ 0 := (map_ne_zero _).mpr fun e => by simp [e] at h
      refine w305471 (-ξ⁻¹) _ ?_
      rw [show (-ξ⁻¹) • (M.par β - algebraMap Ω F ξ) - 1 = (-(ξ / c)⁻¹) •     (M.par β / algebraMap Ω F c) by
        simp only [Algebra.smul_def, map_neg, map_inv₀, map_div₀]
        field_simp
        ring, hW.w098248, hm.1.w995748, mul_one, Valuation.map_neg, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  obtain ⟨pt, w167635⟩ := hL L (R.K i) (R.X i).x (eq_top_iff.mpr fun y _ => by
    obtain ⟨f, hf, rfl⟩ := hW.w429765 i y
    rcases hf.eq_or_lt with h | h
    swap
    · exact (hW.w156057 i f hf).mpr h ▸ zero_mem _
    obtain ⟨e, k, n, u, he, -, -, hu, w986238, -⟩ := K.factor L Ω F t hB X b S M hM β f fun e => by simp [e] at h
    have u1 := (hI L Ω F t hB X b S M hM β c _ c0 hc hm).1 u hu.w228450
    rw [β.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (c := 1) (by simpa using (hu.2 β (.inl rfl)).2),
      map_one, map_one] at u1
    obtain ⟨d, h1, h2⟩ : f ∈ A := by
      rw [w986238, Algebra.smul_def]
      exact A.mul_mem (w305471 e⁻¹ _ (by simp [Algebra.smul_def, he])) (A.mul_mem (A.mul_mem
        (zp _ (by simpa using lin 0) k) (A.prod_mem fun ξ _ => zp _ (lin ξ) _)) (w305471 1 u (by rwa [one_smul])))
    obtain ⟨l, w702372, -, hl⟩ := hW.w700087 hR (e := d) (by rwa [hW.w098248, h, mul_one] at h1) hf
    simpa [hl, w702372] using mul_mem (E.algebraMap_mem l⁻¹) h2)
  choose! r hr using hR.residue b
  refine ⟨⟨R.K i, R.X i, pt, w167635, V.v i, V.red i, V.z i, fun x => if b.1 c < b.1 (x.val (M.par β)) then none
    else some (r (x.val (M.par β) / c))⟩, hc, hm, ⟨fun _ => hW.ext i, fun _ _ _ => rfl, fun _ => hW.w315292 i,
      fun _ => hW.w574632 i, fun _ => hW.w369072 i, fun _ => hW.w156057 i, fun _ => hW.w429765 i,
      fun _ => hW.frame i⟩, w617143, fun x _ => by simp, fun x _ l => ?_⟩
  dsimp only
  split_ifs with h
  · refine iff_of_false id fun h1 => ?_
    have := b.1.map_add_le h1.le (b.v179990 l)
    rw [sub_add_cancel, map_div₀, div_le_one₀ cp] at this
    exact this.not_gt h
  · have h1 := hr (x.val (M.par β) / c) (by rw [map_div₀, div_le_one₀ cp]; exact not_lt.mp h)
    refine ⟨fun e => Option.some.inj e ▸ h1, fun h2 => congrArg some (not_not.mp fun e => ?_)⟩
    have := b.1.map_sub_lt h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub, b.v328374 (sub_ne_zero.mpr e)] at this
    exact lt_irrefl _ this

end w439130.w902588.w281130
