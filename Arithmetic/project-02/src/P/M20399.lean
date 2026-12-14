import P.M36065
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w563010 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S S' : w753444 L} {M : w289150 Ω F S}
    {M' : w289150 Ω F S'} {e : S.w931005 ≃ S'.w931005} (h : M.v818778 M' e) : M'.v818778 M e.symm := by
  intro β'
  obtain ⟨β, rfl⟩ := e.surjective β'
  rw [e.symm_apply_apply]
  exact ⟨(h β).1.symm, fun f hf => ⟨((h β).2 f ((h β).1 ▸ hf)).1.symm, ((h β).2 f ((h β).1 ▸ hf)).2.symm⟩⟩

theorem w307627 : w008567 := by
  intro G K hS w262441 L Ω F _ _ _ _ _ _ t hB X b
  have hC := G.w482450
  have hR := G.w246212.mean L Ω t hB
  have w755921 : ∀ (S : w753444 L) (M : w289150 Ω F S), w690427 b.1 M → ∀ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b.1 M' →
      ∀ e, M.v818778 M' e → ∀ γ x, M'.Over x (e γ) → M.Over x γ := by
    intro S M hM S' M' hM' e he γ x hx
    by_contra hn
    obtain ⟨δ, hδ⟩ := e.surjective (S'.w224517 (e γ))
    obtain ⟨a, a1, a2, a3, w560602⟩ := hS L Ω F t hB X b S M hM (M.sp x) γ {δ} (fun h => hn (h ▸ M.w827493 x))
      fun h => hn (h ▸ M.w506214.mpr (M.w827493 x))
    have w654381 : a ∈ M'.v129527 (e γ) := by
      refine ⟨fun y hy => ?_, (he γ).1 ▸ a1 _, by rw [← hδ, (he δ).1]; exact a1 _⟩
      obtain ⟨ε, h1, h2⟩ := w262441 L Ω F t hB X b S M hM S' M' hM' e he y
      refine (a2 ε ?_).1 y h1
      rcases M'.w456593 hy h2 with h | h
      · exact .inr (.inr (.inr (e.injective h)))
      · exact .inr (.inl (Finset.mem_singleton.mpr (e.injective (h.trans hδ.symm))))
    have v1 := ((K.fill L Ω F t hB X b S M hM).value _ a (a2 _ (.inr (.inr (.inl rfl))))).2 x (M.w827493 x)
    have v2 := ((K.fill L Ω F t hB X b S' M' hM').value _ a w654381).2 x hx
    rw [((he γ).2 a (a1 _)).2, w560602, map_one] at v2
    rw [a3, map_zero, sub_zero, v619529.w737106 _ v2] at v1
    exact lt_irrefl _ v1
  intro S M hM S' M' hM' e he
  have w628036 : ∀ β x, M'.Over x (e β) ↔ M.Over x β := fun β x => ⟨w755921 S M hM S' M' hM' e he β x, fun h =>
    w755921 S' M' hM' S M hM e.symm (w563010 he) (e β) x (by rwa [e.symm_apply_apply])⟩
  intro β
  have op : e (S.w224517 β) = S'.w224517 (e β) := by
    obtain ⟨x, hx⟩ := (K.fill L Ω F t hB X b S M hM).w571671 β
    have h1 := (w628036 β x).mpr hx
    rcases M'.w456593 h1 ((w628036 _ x).mpr (M.w506214.mpr hx)) with h | h
    · obtain ⟨δ, hδ⟩ := e.surjective (S'.w224517 (e β))
      rcases M.w456593 hx ((w628036 δ x).mp (hδ ▸ M'.w506214.mpr h1)) with h' | h'
      · rw [h, ← hδ, h']
      · rw [← hδ, h']
    · exact h
  refine ⟨w628036 β, op, ?_⟩
  have x1 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have w838305 := (K.coord L Ω F t hB X b S' M' hM' (e β)).2.2.1
  rw [(he β).1] at w838305
  unfold w289150.v725453
  rw [← op, (he (S.w224517 β)).1]
  by_cases hβ : β ∈ S.v259673
  swap
  · rw [S.w104225.mp hβ, x1, w838305]
  have hβ' : e β ∈ S'.v259673 := S'.w842525.mpr fun h => S.w842525.mp hβ (e.injective (op.trans h))
  have nz : ∀ {a}, M.v β.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hV := hM.tow398337
  have u1 : M.v β.1 (M'.par (e β) / M.par β) = 1 := by rw [map_div₀, x1, w838305, div_one]
  have w780697 := (hV.w978195 u1.le).mp u1
  have w991243 : β.2.v121985 (M.red β.1 (M'.par (e β) / M.par β)) = 0 := by
    rw [hV.w902229 w838305.le x1, β.2.w620740 hC.w633397 ((hV.w978195 w838305.le).mp w838305) ((hV.w978195 x1.le).mp x1),
      ← ((he β).2 _ w838305.le).1, (hM'.par _).2.1, (hM.par β).2.1, sub_self]
  have w702372 := (β.2.v385516 hC w780697 (.inr w991243.ge)).mpr w991243
  have l1 := β.2.w424189 hC (a := M.red β.1 (M'.par (e β) / M.par β)) (.inr w991243.ge)
  generalize β.2.val (M.red β.1 (M'.par (e β) / M.par β)) = l at w702372 l1
  have lb := b.v328374 (inv_ne_zero w702372)
  have one := K.unit L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (M'.par (e β) / M.par β)) (fun x hx => by
    rw [Algebra.smul_def, x.w107207 hC.w633397 hC.w041664 ((map_ne_zero _).mpr (inv_ne_zero w702372)),
      x.w620740 hC.w633397 (nz w838305) (nz x1), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx,
      (K.clear L Ω F t hB X b S' M' hM' _).2.1 hβ' x ((w628036 β x).mpr hx), sub_self])
    (by rw [hV.w098248, lb, u1, one_mul]) (by
      have := β.2.w058150 hC.w633397 (β.2.w133803 hC.w041664 l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ w702372, map_one, ← hV.w867490 lb.le u1.le] at this)
  have w := one.w218358
  rw [hV.w098248, lb, one_mul, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr (nz x1))] at w
  rw [w]

end w439130.w902588.w281130
