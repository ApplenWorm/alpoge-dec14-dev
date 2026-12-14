import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w256304 : w529741 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn
  have hC := T.w537204.w482450
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have sp := (T.loc.split L Ω F t₀ hB X b S M hM β).2
  obtain ⟨-, -, -, w367541, w030712, -⟩ := hI L Ω F t₀ hB X b S M hM β
  have := hB.char
  have := w030724.w734117 (k := Ω) (F := F)
  have w583709 : b.1 2⁻¹ = 1 := by simpa [map_ofNat] using b.v328374 (inv_ne_zero (two_ne_zero' L))
  obtain ⟨c, c0, c1, c2⟩ := (hM.par β).2.2 hn
  have w915672 := congrArg (M.v (S.w224517 β).1) c2
  rw [map_mul, (co _).2.2.1, mul_one, hM.ext] at w915672
  obtain ⟨ξ, rfl⟩ := hB.v263823 c two_pos
  have w988070 : ξ ≠ 0 := fun h => c0 (by simp [h])
  have w403721 : b.1 ξ < 1 := by
    rw [map_pow] at c1
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (by rwa [one_pow])
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have w223984 : M.par (S.w224517 β) ∈ M.ring hC β := by
    have := (hM.par (S.w224517 β)).1
    rwa [M.w873980] at this
  have pt : ∀ ζ, ζ ^ 2 = ξ ^ 2 → b.1 ζ = b.1 ξ → ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.ring hC β,
      b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ ∀ a' ∈ M.ring hC β,
        l (M.par β * a + M.par (S.w224517 β) * a') = ζ * l (a + a') := fun ζ w617143 w020316 => by
    obtain ⟨p, ⟨p1, p2⟩, -⟩ := (co β).2.1 ζ ⟨w020316 ▸ w403721, fun _ => by
      rw [w915672, w020316, map_pow, sq]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr w988070)) w403721⟩
    let U : Submodule Ω F := ⟨⟨⟨{a | p.v494659 0 a}, hC.w252861 Ω F p 0 _ _⟩, .inl rfl⟩, fun e a h => by
      simpa [Algebra.smul_def] using p.w058150 hC.w633397 (p.w133803 hC.w041664 e) h⟩
    have va := fun {a a'} => p.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (a := a) (b := a')
    have w951490 := fun {a a'} => p.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (a := a) (b := a')
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := U)
      ⟨⟨fun a => p.val a.1, fun a a' => va a.2 a'.2⟩, fun e a => p.v210575 hC e a.2⟩
    have l1 : ∀ a ∈ M.ring hC β, l a = p.val a := fun a h => LinearMap.congr_fun hl ⟨a, h.1 p p1⟩
    have w042049 : p.val (M.par (S.w224517 β)) = ζ := mul_left_cancel₀ (show ζ ≠ 0 from fun h => c0 (by simp [← w617143, h])) <| by
      rw [← sq, w617143, ← p2, ← w951490 (x1.1 p p1) (w223984.1 p p1), c2, p.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
    refine ⟨l, (l1 1 (one_mem _)).trans (p.v511997 hC), fun a h => ⟨l1 a h ▸ (hm.value β a h).2 p p1, fun a' h' => ?_⟩⟩
    rw [map_add, map_add, l1 _ (mul_mem x1 h), l1 _ (mul_mem w223984 h'), w951490 (x1.1 p p1) (h.1 p p1),
      w951490 (w223984.1 p p1) (h'.1 p p1), p2, w042049, l1 a h, l1 a' h', mul_add]
  obtain ⟨l, l1, w079641⟩ := pt ξ rfl rfl
  obtain ⟨m, m1, w066881⟩ := pt (-ξ) (neg_sq ξ) (b.1.map_neg ξ)
  have le : ∀ l : F →ₗ[Ω] Ω, ∀ a, b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 → b.1 (l a) ≤ 1 := fun l a h => by
    simpa using b.1.map_add_le h.le (b.v179990 (M.ev β a))
  have w309973 : ∀ a ∈ M.ring hC β, b.1 (l a - m a) ≤ b.1 ξ := fun a h => by
    obtain ⟨e, -, u, hu, v, w573381, rfl⟩ := sp a h
    have k := (M.ring hC β).add_mem hu w573381
    have : l (algebraMap Ω F e + M.par β * u + M.par (S.w224517 β) * v) -
        m (algebraMap Ω F e + M.par β * u + M.par (S.w224517 β) * v) = ξ * (l (u + v) + m (u + v)) := by
      rw [add_assoc, l.map_add, m.map_add, (w079641 u hu).2 v w573381, (w066881 u hu).2 v w573381, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul, l1, m1]
      ring
    rw [this, map_mul]
    exact mul_le_of_le_one_right' (b.1.map_add_le (le l _ (w079641 _ k).1) (le m _ (w066881 _ k).1))
  have w942729 : ∀ a, w360801 M β a → b.1 (((2⁻¹ : Ω) • (l + m)) a) ≤ b.1 (ξ ^ 2) := by
    rintro _ ⟨u, hu, v, w573381, rfl⟩
    rw [LinearMap.smul_apply, LinearMap.add_apply, (w079641 u hu).2 v w573381, (w066881 u hu).2 v w573381, smul_eq_mul, map_mul, w583709,
      one_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, sq, map_mul, map_mul]
    exact mul_le_mul_right (w309973 _ ((M.ring hC β).add_mem hu w573381)) _
  have w802905 : ((2⁻¹ : Ω) • (l + m)) 1 = 1 := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, l1, m1, smul_eq_mul]
    norm_num
  refine ⟨(2⁻¹ : Ω) • (l + m), w802905, fun a h => ⟨?_, w915672 ▸ ⟨w942729 a, fun h' => ?_⟩⟩⟩
  · have : ((2⁻¹ : Ω) • (l + m)) a - algebraMap L Ω (M.ev β a) =
        2⁻¹ * (l a - algebraMap L Ω (M.ev β a) + (m a - algebraMap L Ω (M.ev β a))) := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      ring
    rw [this, map_mul, w583709, one_mul]
    exact b.1.map_add_lt (w079641 a h).1 (w066881 a h).1
  · obtain ⟨e, -, u, hu, v, w573381, rfl⟩ := sp a h
    have k := b.1.map_sub_le h' (w942729 _ ⟨u, hu, v, w573381, rfl⟩)
    rw [← map_sub, add_assoc, add_sub_cancel_right, Algebra.algebraMap_eq_smul_one, map_smul, w802905, smul_eq_mul,
      mul_one] at k
    refine ⟨u + M.par (S.w224517 β) * algebraMap Ω F (e / ξ ^ 2), (M.ring hC β).add_mem hu (mul_mem w223984
      (M.w766522 hC hM.tow398337 β (by rw [map_div₀]; exact div_le_one_of_le₀ k zero_le))), v, w573381, ?_⟩
    rw [mul_add, ← mul_assoc, c2, ← map_mul, mul_div_cancel₀ _ c0]
    ring

end w439130.w893729.Loc
