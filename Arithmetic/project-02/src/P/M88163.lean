import P.M26430
import P.M44677
import P.M50120

noncomputable section

namespace w439130.w902588

open IntermediateField
open scoped NNReal

namespace w200949

theorem w847496 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ w553964 x := by
  simp only [w553964, Left.nonneg_neg_iff]
  exact Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast h)

theorem w805300 {x : ℝ≥0} (h : 1 < x) : w553964 x < 0 := by
  have := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < x)
  simp only [w553964]
  linarith

theorem w591882 {x : ℝ≥0} (h : 0 < w553964 x) : x < 1 := by
  by_contra h'
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp h' : (1 : ℝ) ≤ x)
  simp only [w553964] at h
  linarith

theorem w005946 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x = w553964 y) : x = y := by
  simp only [w553964, neg_inj] at h
  exact NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h)

theorem w129929 (x : ℝ≥0) (n : ℤ) : w553964 (x ^ n) = n * w553964 x := by
  simp only [w553964, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem v511322 {k F : Type} [Field k] [Field F] [Algebra k F] (P : w877358 k F) : P.v121985 0 = 0 := by
  unfold w877358.v121985
  simp only [P.R.zero_mem, ↓reduceIte, Nat.cast_eq_zero]
  unfold w877358.w600707
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w885111 (N : v752461 L t) {a : Ω} (ha : a ∈ L⟮t⟯) : a ∈ N.1 :=
  N.1.algebraMap_mem ⟨a, ha⟩

theorem w433480 (N : v752461 L t) : t ∈ N.1 :=
  w885111 N (mem_adjoin_simple_self L t)

theorem w470737 (N : v752461 L t) (c : L) : t - algebraMap L Ω c ∈ N.1 :=
  N.1.sub_mem (w433480 N) (w885111 N (IntermediateField.algebraMap_mem L⟮t⟯ c))

theorem w022602 (b : w267866 L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem w838993 (b : w267866 L t) (c : L) (h : 0 < w553964 (b.1 (t - algebraMap L Ω c))) :
    0 ≤ w553964 (b.1 t) := by
  apply w847496
  calc b.1 t = b.1 ((t - algebraMap L Ω c) + algebraMap L Ω c) := by rw [sub_add_cancel]
    _ ≤ max (b.1 (t - algebraMap L Ω c)) (b.1 (algebraMap L Ω c)) := b.1.map_add _ _
    _ ≤ 1 := max_le (w591882 h).le (w022602 b c)

theorem w595864 (b : w267866 L t) {c c' : L} (h : 0 < w553964 (b.1 (t - algebraMap L Ω c)))
    (h' : 0 < w553964 (b.1 (t - algebraMap L Ω c'))) : c = c' := by
  by_contra w713276
  have h1 : b.1 (algebraMap L Ω (c' - c)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm w713276))
  have h2 : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    calc b.1 (algebraMap L Ω (c' - c))
        = b.1 ((t - algebraMap L Ω c) - (t - algebraMap L Ω c')) := by rw [map_sub]; congr 1; ring
      _ ≤ max _ _ := b.1.map_sub _ _
      _ < 1 := max_lt (w591882 h) (w591882 h')
  exact h2.ne h1

theorem w728938 (b : w267866 L t) (N : v752461 L t) : ∃ w ∈ N.1, w553964 (b.1 w) < 0 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · exact ⟨t, w433480 N, by rw [h]; norm_num⟩
  · refine ⟨(t - algebraMap L Ω c)⁻¹, N.1.inv_mem (w470737 N c), ?_⟩
    rw [map_inv₀, w012748, hc]
    norm_num

def w492531 (N : v752461 L t) (b : w267866 L t) : w877358 L N.1 where
  R := (b.1.comap (algebraMap N.1 Ω)).valuationSubring
  w329091 c := w022602 b c
  ne_top h := by
    obtain ⟨w, hw, hlt⟩ := w728938 b N
    have hm : (⟨w, hw⟩ : N.1) ∈ (b.1.comap (algebraMap N.1 Ω)).valuationSubring :=
      h ▸ ValuationSubring.mem_top _
    have hle : b.1 w ≤ 1 := hm
    exact (w847496 hle).not_gt hlt

theorem w267786 (N : v752461 L t) (b : w267866 L t) (a : N.1) :
    a ∈ (w492531 N b).R ↔ b.1 a ≤ 1 := Iff.rfl

theorem w081297 (cl : w325526) (hb : v696127 L t) (N : v752461 L t) : w030724 L N.1 := by
  have hgen : L⟮AdjoinSimple.gen L t⟯ = ⊤ :=
    (lift_inj _ _).mp (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  have : w030724 L L⟮t⟯ := ⟨hb.w861047, hb.char, ⟨AdjoinSimple.gen L t,
    (transcendental_algebraMap_iff (algebraMap L⟮t⟯ Ω).injective).mp
      (by rw [AdjoinSimple.algebraMap_gen]; exact hb.trans),
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.mpr hgen]; norm_num)⟩⟩
  have := N.2
  exact cl.w937237 L L⟮t⟯ N.1

theorem w927143 (cl : w325526) (N : v752461 L t) [w030724 L N.1] (b : w267866 L t) (a : N.1)
    (ha : a ≠ 0) : w553964 (b.1 a) = (w492531 N b).v121985 a * w553964 (b.1 (w492531 N b).v901826) := by
  set P := w492531 N b
  have w573381 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.w768506 cl.w477299
  have w333658 := P.w211839 cl.w477299
  set z := P.v901826
  set n := P.v121985 a
  set u : N.1 := a * z ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ w333658)
  have w074567 : P.v121985 u = 0 := by
    rw [hu, cl.w633397 L N.1 P _ _ ha (zpow_ne_zero _ w333658), P.w674486 cl.w633397 w333658, hz]
    ring
  have hbu : w553964 (b.1 u) = 0 := by
    have h1 : 0 ≤ w553964 (b.1 u) := w847496 ((w267786 N b u).mp
      ((cl.w130204 L N.1 P u).mpr ((P.w428718 hu0).mpr w074567.ge)))
    have h2 : 0 ≤ w553964 (b.1 (u⁻¹ : N.1)) := w847496 ((w267786 N b u⁻¹).mp
      ((cl.w130204 L N.1 P u⁻¹).mpr ((P.w428718 (inv_ne_zero hu0)).mpr
        (by rw [P.w926864 cl.w633397 hu0, w074567, neg_zero]))))
    rw [w573381, map_inv₀, ← w573381, w012748] at h2
    linarith
  have hau : a = u * z ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ w333658, neg_add_cancel, zpow_zero, mul_one]
  have hu1 : b.1 u ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hu0)
  have w922698 : b.1 z ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast w333658)
  rw [hau, w573381, map_mul, map_zpow₀, ← w573381, ← w573381, w309752 hu1 (zpow_ne_zero _ w922698), hbu, w129929]
  ring

theorem w449736 (cl : w325526) (N : v752461 L t) [w030724 L N.1] (b : w267866 L t) :
    0 < w553964 (b.1 (w492531 N b).v901826) := by
  set P := w492531 N b
  have w573381 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.w768506 cl.w477299
  have w333658 := P.w211839 cl.w477299
  have hn : ¬P.v494659 0 P.v901826⁻¹ := by
    rw [P.w428718 (inv_ne_zero w333658), P.w926864 cl.w633397 w333658, hz]
    norm_num
  have hlt : 1 < b.1 (P.v901826⁻¹ : N.1) := by
    by_contra h
    exact hn ((cl.w130204 L N.1 P _).mp ((w267786 N b _).mpr (not_lt.mp h)))
  have h := w805300 hlt
  rw [w573381, map_inv₀, ← w573381, w012748] at h
  linarith

theorem w413351 (cl : w325526) (N : v752461 L t) [w030724 L N.1] (b : w267866 L t) :
    b.v791575 N = w553964 (b.1 (w492531 N b).v901826) := by
  have hpos := w449736 cl N b
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, _, (w492531 N b).v901826.2, rfl⟩, ?_⟩
  rintro s ⟨hs, w, hw, rfl⟩
  have hw0 : (⟨w, hw⟩ : N.1) ≠ 0 := by
    intro h0
    have : w = 0 := congrArg Subtype.val h0
    rw [this, map_zero, w299637] at hs
    exact lt_irrefl _ hs
  have e : w553964 (b.1 w) = _ := w927143 cl N b ⟨w, hw⟩ hw0
  rw [e] at hs ⊢
  have ho : 0 < (w492531 N b).v121985 ⟨w, hw⟩ := by
    by_contra h
    have : ((w492531 N b).v121985 ⟨w, hw⟩ : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  have w122121 : (1 : ℝ) ≤ (w492531 N b).v121985 ⟨w, hw⟩ := by exact_mod_cast ho
  nlinarith

theorem w412771 (cl : w325526) (N : v752461 L t) [w030724 L N.1] (b : w267866 L t) : 0 < b.v791575 N := by
  rw [w413351 cl N b]
  exact w449736 cl N b

theorem w940412 (cl : w325526) (N : v752461 L t) [w030724 L N.1] (b : w267866 L t) (a : N.1) :
    w553964 (b.1 a) = (w492531 N b).v121985 a * b.v791575 N := by
  rw [w413351 cl N b]
  by_cases ha : a = 0
  · subst ha
    simp [v511322, w299637]
  · exact w927143 cl N b a ha

theorem w582564 (cl : w325526) (N : v752461 L t) [w030724 L N.1] {b b' : w267866 L t}
    (h : w492531 N b = w492531 N b') {a : Ω} (ha : a ∈ N.1) (hp : 0 < w553964 (b.1 a)) :
    0 < w553964 (b'.1 a) := by
  have e : w553964 (b.1 a) = _ := w940412 cl N b ⟨a, ha⟩
  have e' : w553964 (b'.1 a) = _ := w940412 cl N b' ⟨a, ha⟩
  rw [← h] at e'
  have hu := w412771 cl N b
  rw [e] at hp
  rw [e']
  have ho : 0 < ((w492531 N b).v121985 ⟨a, ha⟩ : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  exact mul_pos ho (w412771 cl N b')

theorem w845090 (cl : w325526) (N : v752461 L t) [w030724 L N.1] {b b' : w267866 L t}
    (h : w492531 N b = w492531 N b') : b.v791575 N = b'.v791575 N := by
  obtain ⟨w, hw, hww, w713276⟩ : ∃ w ∈ N.1, w553964 (b.1 w) = w553964 (b'.1 w) ∧ w553964 (b.1 w) ≠ 0 := by
    rcases b.2.2 with h1 | ⟨c1, h1⟩ <;> rcases b'.2.2 with h2 | ⟨c2, h2⟩
    · exact ⟨t, w433480 N, h1.trans h2.symm, by rw [h1]; norm_num⟩
    · exfalso
      have := w838993 b c2 (w582564 cl N h.symm (w470737 N c2) (by rw [h2]; norm_num))
      rw [h1] at this
      norm_num at this
    · exfalso
      have := w838993 b' c1 (w582564 cl N h (w470737 N c1) (by rw [h1]; norm_num))
      rw [h2] at this
      norm_num at this
    · have hp := w582564 cl N h (w470737 N c1) (by rw [h1]; norm_num)
      have hc := w595864 b' hp (by rw [h2]; norm_num)
      subst hc
      exact ⟨_, w470737 N c1, h1.trans h2.symm, by rw [h1]; norm_num⟩
  have e : w553964 (b.1 w) = _ := w940412 cl N b ⟨w, hw⟩
  have e' : w553964 (b'.1 w) = _ := w940412 cl N b' ⟨w, hw⟩
  rw [← h] at e'
  have ho : ((w492531 N b).v121985 ⟨w, hw⟩ : ℝ) ≠ 0 := by
    intro h0
    rw [e, h0, zero_mul] at w713276
    exact w713276 rfl
  exact mul_left_cancel₀ ho (e.symm.trans (hww.trans e'))

theorem w975231 (cl : w325526) (N : v752461 L t) [w030724 L N.1] {b b' : w267866 L t}
    (h : w492531 N b = w492531 N b') : w267866.w694117 N b b' := by
  intro a ha
  by_cases h0 : a = 0
  · subst h0
    simp
  · have e : w553964 (b.1 a) = _ := w940412 cl N b ⟨a, ha⟩
    have e' : w553964 (b'.1 a) = _ := w940412 cl N b' ⟨a, ha⟩
    rw [← h, ← w845090 cl N h] at e'
    exact w005946 ((Valuation.ne_zero_iff _).mpr h0) ((Valuation.ne_zero_iff _).mpr h0) (e.trans e'.symm)

theorem w769058 (N : v752461 L t) [w030724 L N.1] {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    w492531 N b = w492531 N b' :=
  w877358.w906786 (ValuationSubring.ext _ _ fun a => by
    rw [w267786, w267786, h a a.2])

end w200949

open w200949 in
theorem w715894 : w144663 := by
  intro cl hE L Ω _ _ _ t hb N
  have := w081297 cl hb N
  refine ⟨this, w492531 N, ?_, fun b b' => ⟨w975231 cl N, w769058 N⟩, w940412 cl N⟩
  intro P
  obtain ⟨b, w523364⟩ := hE L Ω t hb N P
  exact ⟨b, w877358.w906786 (ValuationSubring.ext _ _ fun a => (w267786 N b a).trans (w523364 a))⟩

end w439130.w902588
