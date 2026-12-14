import P.M36065
import P.M49711
import P.M32220

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w436996 : w588697 := by
  intro G K hA hI hH L Ω F _ _ _ _ _ _ t hB X b S M hM j hj hinv
  have hC := G.w482450
  have hV := hM.tow398337
  choose p hp using hinv
  have w312570 : Function.Injective p := fun i i' h => hM.inj (Valuation.ext fun f => by rw [← hp i, ← hp i', h])
  obtain ⟨I, hπ, -, w825371, w330382, hlen, hbij, w472461⟩ := hA L Ω F t hB X b S M hM S M hM j hj.1 hj.2
    (.ofBijective p (Finite.injective_iff_bijective.mp w312570)) hp
  have w573381 : ∀ i f, M.v (I.π i) (j.σ f) = M.v i f := by
    rw [hπ]
    exact hp
  obtain ⟨hn, hd⟩ := ((K.skel L S).2.2.2.2.2.2 S I).2 w825371
  refine ⟨I.π, .ofBijective _ hbij, fun i => ⟨(hd i).1, w573381 i⟩, fun β => ⟨rfl, w825371 β, ?_⟩⟩
  rintro hβ m m' hm ⟨c, hc0, hc, hg, hle⟩ f
  change 2 * w553964 (b.1 c) = M.v725453 (I.w059037 β) at hc
  change w549286 b.1 m' (M.par (I.w059037 β) / _) at hg
  change ∀ a ∈ M.v129527 (I.w059037 β), _ at hle
  have hβ' := (hn β).mpr hβ
  have hv' : ∀ γ f, M.v (I.w059037 γ).1 (j.σ f) = M.v γ.1 f := fun γ => w573381 γ.1
  have tr : ∀ x', M.Over x' (I.w059037 β) → ∃ x, M.Over x β ∧ ∀ a, x'.v121985 (j.σ a) = x.v121985 a := by
    intro x' h
    obtain ⟨x, rfl⟩ := (w877358.w455234 j).2 x'
    exact ⟨x, (w330382 x β).mp h, fun a => (hC.w716734 _ _ _ j x a).1⟩
  have hO : ∀ a ∈ M.v129527 β, j.σ a ∈ M.v129527 (I.w059037 β) := fun a ha => ⟨fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (ha.1 x hx).imp (fun h => by rw [h, map_zero]) fun h => e a ▸ h,
    hv' β a ▸ ha.2.1, by rw [← w825371, hv']; exact ha.2.2⟩
  have x1 := (K.coord L Ω F t hB X b S M hM (I.w059037 β)).2.2.1
  have x0 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have w838305 := (hv' β _).trans x0
  have w862646 := (w472461 β _ x0.le).trans (hM.par β).2.1
  have w023185 : ∀ x', M.Over x' (I.w059037 β) → x'.v121985 (j.σ (M.par β)) = 0 := fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (e _).trans ((K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx)
  have hlen' := hlen β
  generalize I.w059037 β = γ at *
  have nz : ∀ {a}, M.v γ.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have u1 : M.v γ.1 (j.σ (M.par β) / M.par γ) = 1 := by rw [map_div₀, x1, w838305, div_one]
  have w991243 : γ.2.v121985 (M.red γ.1 (j.σ (M.par β) / M.par γ)) = 0 := by
    rw [hV.w902229 w838305.le x1, γ.2.w620740 hC.w633397 ((hV.w978195 w838305.le).mp w838305) ((hV.w978195 x1.le).mp x1),
      w862646, (hM.par γ).2.1, sub_self]
  have w702372 := (γ.2.v385516 hC ((hV.w978195 u1.le).mp u1) (.inr w991243.ge)).mpr w991243
  have l1 := γ.2.w424189 hC (a := M.red γ.1 (j.σ (M.par β) / M.par γ)) (.inr w991243.ge)
  generalize γ.2.val (M.red γ.1 (j.σ (M.par β) / M.par γ)) = l at w702372 l1
  have lb := b.v328374 (inv_ne_zero w702372)
  have w652651 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero w702372)
  have one := K.unit L Ω F t hB X b S M hM γ (algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ)) (fun x hx => by
    rw [Algebra.smul_def, x.w107207 hC.w633397 hC.w041664 w652651, x.w620740 hC.w633397 (nz w838305) (nz x1), w023185 x hx,
      (K.clear L Ω F t hB X b S M hM γ).2.1 hβ' x hx, sub_self])
    (by rw [hV.w098248, lb, u1, one_mul]) (by
      have := γ.2.w058150 hC.w633397 (γ.2.w133803 hC.w041664 l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ w702372, map_one, ← hV.w867490 lb.le u1.le] at this)
  have w305471 := (hI L Ω F t hB X b S M hM γ c m' hc0 ((hH L Ω F t hB X b S M hM γ hβ').2.1 c hc0 hc) ⟨hg, hle⟩).1 _
    one.w228450
  rw [γ.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (c := 1) (by simpa using (one.2 γ (.inl rfl)).2),
    map_one, map_one] at w305471
  have g1 := (hg.v886026 (z' := algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ) * (M.par γ / algebraMap Ω F c)) (by
    rw [← sub_one_mul, map_mul, hg.w995748, mul_one]
    exact w305471)).v106221 (e := (algebraMap L Ω l⁻¹)⁻¹) (by rw [map_inv₀, lb, inv_one])
  rw [smul_mul_assoc, inv_smul_smul₀ w652651, div_mul_div_cancel₀ (nz x1)] at g1
  obtain ⟨c', rfl⟩ := j.τ.surjective c
  rw [(hH L Ω F t hB X b S M hM β hβ).2.2.1 m (m'.comap j.σ.toRingHom) hm
    ⟨c', fun h => hc0 (by rw [h, map_zero]), by rw [← hj.2, hc, hlen'], fun e => ?_, fun a ha => hle _ (hO a ha)⟩]
  · rfl
  · have := g1 (j.τ e)
    rwa [hj.2, ← j.comm, ← j.comm, ← map_div₀, ← map_sub] at this

end w439130.w902588.w281130
