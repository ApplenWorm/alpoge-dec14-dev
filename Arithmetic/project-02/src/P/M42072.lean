import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w439679 : w321132 := by
  intro T L Ω F _ _ _ _ _ _ t hB X β _ s b hb w hw φ hφ
  have : CharZero Ω := w030724.w734117 (F := F)
  have w573381 := T.w537204.w974236 L Ω t hB β
  have hz : ∀ (ν : Valuation F ℝ≥0) (c e : Ω), e ≠ 0 → (∀ a, ν (algebraMap Ω F a) = β.1 a) →
      ν (φ / X.D ((X.x - algebraMap Ω F c) / algebraMap Ω F e) ^ (w : ℤ)) = ν φ * β.1 e ^ w := by
    intro ν c e he hν
    have hD : X.D ((X.x - algebraMap Ω F c) / algebraMap Ω F e) = algebraMap Ω F e⁻¹ := by
      rw [div_eq_mul_inv, ← map_inv₀, mul_comm, ← Algebra.smul_def, Derivation.map_smul, map_sub, X.hD,
        Derivation.map_algebraMap, sub_zero, Algebra.smul_def, mul_one]
    rw [hD, zpow_natCast, map_div₀, map_pow, hν, map_inv₀, inv_pow, div_inv_eq_mul]
  have hN : β.1 ((v957260 X).factorial : Ω) = 1 := by
    have h0 : ((v957260 X).factorial : L) ≠ 0 := fun h => by
      have h' := congrArg (algebraMap L Ω) h
      rw [map_natCast, map_zero] at h'
      exact Nat.factorial_ne_zero _ (by exact_mod_cast h')
    have h1 := β.2.1 _ h0
    rwa [map_natCast] at h1
  have hs : (0 : ℕ) < s ∧ 1 < s := ⟨by have := hb.two; omega, by have := hb.two; omega⟩
  have : Nonempty (Fin s × Fin s) := ⟨(⟨0, hs.1⟩, ⟨0, hs.1⟩)⟩
  set B : Finset Ω := Finset.univ.image b
  have hoff : B.offDiag.Nonempty := ⟨(b ⟨0, hs.1⟩, b ⟨1, hs.2⟩), Finset.mem_offDiag.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      fun h => absurd (congrArg Fin.val (hb.inj h)) (by simp)⟩⟩
  have w092302 : ∀ y : w877358 Ω F, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y h1 h2 => by
    obtain ⟨i, hi⟩ := hb.w444202 y h1 h2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨S, M, hM, hV, -⟩ := T.w537204.tree L Ω F β.1 w573381 X B hoff w092302
  have K := T.w537204.w899458 L Ω F β.1 S M.tow815563 w573381 hM.tow398337
  have cn := T.w537204.form.w460837 L Ω F t hB X β S M hM.pre (w : ℤ) (Int.natCast_nonneg w) φ hφ
  have bdd : BddAbove (Set.range fun π : Fin s × Fin s => w648733 (fun a => (β.1 a : ℝ)) X b w φ (b π.1) (β.1 (b π.1 - b π.2))) :=
    Set.finite_range _ |>.bddAbove
  have hvx : ∀ i, (M.w393737 X w i φ : ℝ) ≤ w482155 (fun a => (β.1 a : ℝ)) X b w φ := by
    intro i
    obtain ⟨π, hπ, hG⟩ := (hV (M.v i)).mp ⟨i, rfl⟩
    obtain ⟨h1, h2, w713276⟩ := Finset.mem_offDiag.mp hπ
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h1
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h2
    have e0 : b q - b p ≠ 0 := sub_ne_zero.mpr fun h => w713276 (by rw [← hp, ← hq, h])
    have hG' : w549286 β.1 (M.v i) ((X.x - algebraMap Ω F (b p)) / algebraMap Ω F (b q - b p)) := by
      rw [← hp, ← hq] at hG; exact hG
    obtain ⟨g1, g2⟩ := (K.w290733 i _).mp hG'
    have w197245 := ((T.loc.vertex L Ω F t hB X β S M hM.pre i).1 _ g1 g2).2
    have hvf : M.w393737 X w i φ = M.v i φ * β.1 (b q - b p) ^ w := by
      rw [← hz (M.v i) (b p) (b q - b p) e0 fun a => (hG' a).1, w289150.w393737, map_div₀, map_div₀, map_zpow₀,
        map_zpow₀, w197245]
    have w873201 : (0 : ℝ) < β.1 (b q - b p) := NNReal.coe_pos.mpr ((Valuation.pos_iff β.1).mpr e0)
    have hd := ((T.val.w739387 Ω F β.1 X.x (b p)).2 hB.closed _ e0 (M.v i)).mpr hG'
    have hbe := T.val.below Ω F X s b hb β.1 (v957260 X) w le_rfl hN φ hφ (b p) _ w873201 (M.v i) hd
    rw [Valuation.map_sub_swap] at hbe
    rw [hvf, Valuation.map_sub_swap β.1 (b q) (b p)]; push_cast
    exact hbe.trans (le_ciSup bdd (p, q))
  have hA : ∀ π : Fin s × Fin s,
      w648733 (fun a => (β.1 a : ℝ)) X b w φ (b π.1) (β.1 (b π.1 - b π.2)) ≤ w460837 X w β.1 φ := by
    rintro ⟨p, q⟩
    by_cases hpq : p = q
    · subst hpq
      have h0 : w648733 (fun a => (β.1 a : ℝ)) X b w φ (b p) (β.1 (b p - b p)) = 0 := by
        rw [w648733, Finset.prod_eq_zero (Finset.mem_univ p) (by simp), div_zero, zero_pow hw.ne', mul_zero]
      rw [h0]; exact NNReal.coe_nonneg _
    · have e0 : b p - b q ≠ 0 := sub_ne_zero.mpr (hb.inj.ne hpq)
      have w873201 : (0 : ℝ) < β.1 (b p - b q) := NNReal.coe_pos.mpr ((Valuation.pos_iff β.1).mpr e0)
      obtain ⟨ν, hd, hle⟩ := T.val.w141777 Ω F X s b hb β.1 w φ hφ (b p) _ w873201
      have hg := ((T.val.w739387 Ω F β.1 X.x (b p)).2 hB.closed _ e0 ν).mp hd
      have h := cn.1 ν _ hg
      rw [hz ν (b p) (b p - b q) e0 fun a => (hg a).1] at h
      refine hle.trans ?_
      exact_mod_cast h
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr S.pos)
    fun i => M.w393737 X w i φ
  apply le_antisymm
  · unfold w482155; exact ciSup_le hA
  · rw [cn.2, hi]; exact hvx i

end w439130.w893729.Loc
