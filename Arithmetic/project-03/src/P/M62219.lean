module
public import P.M52033

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

open Classical in
theorem w595652.w569756 {t : L} (ht : R.w595652 t) (hg : w236986 k L = w236986 w091031 w084172)
    {P : v921748 k L} {Q : v921748 w091031 w084172} (hP : P.1 t ≤ 1) (hQ : Q.1 (R.v711957 t) ≤ 1) :
    ∃ a ∈ w557198 k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.v711957 a ≠ 0 ∧
      Q.v121985 (R.v711957 a) = if R.w623087 t P Q then 1 else 0 := by
  have w475758 : t ∈ R.W := ht.mem
  have w525770 : t ∈ w557198 k t := w516121.2 fun _ h => h
  by_cases w573381 : P.ev t ∈ R.w946951
  · obtain ⟨Q', hQ'⟩ := ht.w409602 hg hP w573381
    have w055743 : R.v711957 t ≠ 0 := fun e => ht.transcendental (by rw [e]; exact isAlgebraic_zero)
    obtain ⟨m₀, hm⟩ := w141631 ht.transcendental hQ'.w369929
    obtain ⟨b, w262677, w156631, w161357, w418262⟩ := hm m₀ le_rfl {Q}
    have w422784 : b ∈ w557198 w091031 (R.v711957 t) := ((w877022 w055743 m₀).1 w262677).1
    obtain ⟨f, w570106, w784762, hfb⟩ := ht.w251483 hg w422784
    have hPf : P.1 f ≤ 1 := w516121.1 w570106 P hP
    have w000881 : P.ev f ∈ R.w946951 := ht.w047497 w570106 w784762 hP w573381
    have w673740 : algebraMap k L (P.ev f) ∈ R.W := ValuationSubring.mem_comap.1 w000881
    have w780458 : Q'.1 b < 1 := (Q'.v456744 w156631).1 (by rw [w161357]; exact one_pos)
    have hres : R.v711957 (f - algebraMap k L (P.ev f)) = b := by
      rw [w423410 w784762 w673740, w976139, ← hQ'.w376292 f w570106 w784762, hfb,
        (Q'.w406644 w780458.le).2 w780458, map_zero, sub_zero]
    refine ⟨f - algebraMap k L (P.ev f), sub_mem w570106 (Subalgebra.algebraMap_mem _ _), sub_mem w784762 w673740,
      P.w350113 hPf, by rw [hres]; exact w156631, ?_⟩
    rw [hres]
    by_cases w038899 : Q = Q'
    · subst w038899
      rw [ite_eq_left hQ', w161357]
    · have hn : ¬R.w623087 t P Q := fun h => w038899 (ht.w612455 hg h hQ')
      rw [ite_eq_right hn, w418262 Q (Finset.mem_singleton_self _) w038899, Finsupp.smul_apply,
        w354703.2 hQ, smul_zero, neg_zero]
  · have hc0 : P.ev t ≠ 0 := fun e => w573381 (e ▸ zero_mem _)
    have w673740 : algebraMap k L (P.ev t) ∉ R.W := fun h => w573381 (ValuationSubring.mem_comap.2 h)
    have w151901 : R.v055553 (algebraMap k L (P.ev t)⁻¹) < 1 := by
      rw [map_inv₀]
      exact (R.v055553.one_lt_val_iff ((_root_.map_ne_zero _).2 hc0)).1
        (not_le.1 fun h => w673740 (w800039.2 h))
    have w388571 : algebraMap k L (P.ev t)⁻¹ ∈ R.W := w800039.2 w151901.le
    have w595835 : algebraMap k L (P.ev t)⁻¹ * t ∈ R.W := mul_mem w388571 w475758
    have w728137 : R.v711957 (algebraMap k L (P.ev t)⁻¹ * t) = 0 := by
      rw [v802981 w595835, map_mul]
      exact mul_lt_one_of_lt_of_le w151901 (w800039.1 w475758)
    have hres : R.v711957 (1 - algebraMap k L (P.ev t)⁻¹ * t) = 1 := by
      rw [w423410 (one_mem _) w595835, w728137, w434179, sub_zero]
    have ha : 1 - algebraMap k L (P.ev t)⁻¹ * t =
        -(algebraMap k L (P.ev t)⁻¹ * (t - algebraMap k L (P.ev t))) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      ring
    refine ⟨1 - algebraMap k L (P.ev t)⁻¹ * t,
      sub_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) w525770),
      sub_mem (one_mem _) w595835, ?_, by rw [hres]; exact one_ne_zero, ?_⟩
    · rw [ha, Valuation.map_neg, map_mul, P.2.2 _ (inv_ne_zero hc0), one_mul]
      exact P.w350113 hP
    · rw [ite_eq_right fun h => w573381 h.w047497, hres]
      simp [v921748.v121985]

theorem v407544.w223917 (h : R.v407544) : ∃ sp : v921748 k L → v921748 w091031 w084172, ∀ Q : v921748 w091031 w084172, ∃ t : L,
    R.w595652 t ∧ Q.1 (R.v711957 t) ≤ 1 ∧ ∀ P, R.w623087 t P Q → sp P = Q := by
  obtain ⟨x, hx⟩ := h.w500693
  have hg := h.w858492
  have hx0 : x ≠ 0 := fun e => hx.transcendental (by rw [e, w466770]; exact isAlgebraic_zero)
  have w881113 : R.v711957 x ≠ 0 := fun e => hx.transcendental (by rw [e]; exact isAlgebraic_zero)
  have w114202 : ∀ P : v921748 k L, P.1 x ≤ 1 → P.1 x⁻¹ ≤ 1 → P.ev x * P.ev x⁻¹ = 1 := fun P h1 h2 => by
    rw [← P.w254328 h1 h2, mul_inv_cancel₀ hx0]
    exact P.w362701 (by simp)
  have key : ∀ P : v921748 k L, ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.w946951) →
      P.1 x⁻¹ ≤ 1 ∧ P.ev x⁻¹ ∈ R.w946951 := by
    intro P hP
    by_cases h1 : P.1 x ≤ 1
    · have w000881 : P.ev x ∉ R.w946951 := fun h2 => hP ⟨h1, h2⟩
      have w713276 : P.ev x ≠ 0 := fun e => w000881 (e ▸ zero_mem _)
      have hx1 : P.1 x = 1 := le_antisymm h1 (not_lt.1 fun hl => w713276 ((P.w406644 h1).2 hl))
      have hxi : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
      refine ⟨hxi, ?_⟩
      rw [eq_inv_of_mul_eq_one_right (w114202 P h1 hxi)]
      exact (R.w946951.mem_or_inv_mem _).resolve_left w000881
    · have hlt : P.1 x⁻¹ < 1 := by
        exact (P.1.one_lt_val_iff hx0).1 (not_le.1 h1)
      refine ⟨hlt.le, ?_⟩
      rw [(P.w406644 hlt.le).2 hlt]
      exact zero_mem _
  have ex : ∀ P : v921748 k L, ∃ Q : v921748 w091031 w084172, (P.1 x ≤ 1 ∧ P.ev x ∈ R.w946951 → R.w623087 x P Q) ∧
      (¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.w946951) → R.w623087 x⁻¹ P Q) := by
    intro P
    by_cases hP : P.1 x ≤ 1 ∧ P.ev x ∈ R.w946951
    · obtain ⟨Q, hQ⟩ := hx.w409602 hg hP.1 hP.2
      exact ⟨Q, fun _ => hQ, fun h => absurd hP h⟩
    · obtain ⟨Q, hQ⟩ := hx.v308409.w409602 hg (key P hP).1 (key P hP).2
      exact ⟨Q, fun h => absurd h hP, fun _ => hQ⟩
  choose sp w217862 using ex
  refine ⟨sp, fun Q => ?_⟩
  by_cases hQ : Q.1 (R.v711957 x) ≤ 1
  · exact ⟨x, hx, hQ, fun P hPQ => hx.w612455 hg ((w217862 P).1 ⟨hPQ.le_one, hPQ.w047497⟩) hPQ⟩
  · have hQi : Q.1 (R.v711957 x⁻¹) < 1 := by
      rw [w842133]
      exact (Q.1.one_lt_val_iff w881113).1 (not_le.1 hQ)
    refine ⟨x⁻¹, hx.v308409, hQi.le, fun P hPQ => ?_⟩
    have hn : ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.w946951) := by
      rintro ⟨h1, h2⟩
      have hmul := w114202 P h1 hPQ.le_one
      have h0 : R.w593247 (P.ev x⁻¹) = 0 := by
        rw [← hPQ.w376292 x⁻¹ (w516121.2 fun _ h => h) hx.v308409.mem]
        exact (Q.w406644 hQi.le).2 hQi
      have e := congrArg R.w978319
        (show (⟨P.ev x, h2⟩ * ⟨P.ev x⁻¹, hPQ.w047497⟩ : R.w946951) = 1 from Subtype.ext hmul)
      rw [map_mul, map_one, ← w203673, ← w203673] at e
      rw [show ((⟨P.ev x⁻¹, hPQ.w047497⟩ : R.w946951) : k) = P.ev x⁻¹ from rfl, h0, mul_zero] at e
      exact zero_ne_one e
    exact hx.v308409.w612455 hg ((w217862 P).2 hn) hPQ

end v760493

end w439130.w250134
