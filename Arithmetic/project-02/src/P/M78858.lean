import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w721238

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w908716 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : w553964 x ≤ w553964 y ↔ y ≤ x := by
  unfold w553964
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact NNReal.coe_le_coe

theorem w005946 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : w553964 x = w553964 y) : x = y :=
  le_antisymm ((w908716 hy hx).1 h.ge) ((w908716 hx hy).1 h.le)

theorem w607540 {x : ℝ≥0} (hx : 0 < x) : w553964 (max 1 x) = min 0 (w553964 x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_right]
    simpa [w094607] using (w908716 hx one_pos).2 h
  · rw [max_eq_left h, w094607, min_eq_left]
    simpa [w094607] using (w908716 one_pos hx).2 h

theorem w564447 {N : v752461 L t} {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    b.v791575 N = b'.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem w433480 (N : v752461 L t) : t ∈ N.1 :=
  N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩

theorem w350452 (N : v752461 L t) (b : Valuation Ω ℝ≥0) (hb : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    (S : Finset N.1) {f : N.1} (hf : f ∈ Submodule.span L (S : Set N.1)) :
    b f ≤ S.sup fun a => b a := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun a : N.1 => b a) hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc b ((x + y : N.1) : Ω) = b ((x : Ω) + y) := rfl
      _ ≤ max (b x) (b y) := b.map_add _ _
      _ ≤ _ := max_le hx hy
  | smul c x _ hx =>
    calc b ((c • x : N.1) : Ω) = b (algebraMap L Ω c * x) := by
          rw [← Algebra.smul_def]; rfl
      _ = b (algebraMap L Ω c) * b x := b.map_mul _ _
      _ ≤ 1 * b x := mul_le_mul_of_nonneg_right (hb c) zero_le
      _ = b x := one_mul _
      _ ≤ _ := hx


theorem w176905 (_h : v696127 L t) :
    IntermediateField.adjoin L {(⟨t, w433480 v752461.v906890⟩ : (v752461.v906890 : v752461 L t).1)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : (y : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) := y.2
  rw [IntermediateField.mem_bot] at hy
  obtain ⟨x, hx⟩ := hy
  let ι : (v752461.v906890 : v752461 L t).1 →ₐ[L] Ω :=
    { toRingHom := (v752461.v906890 : v752461 L t).1.val.toRingHom, commutes' := fun _ => rfl }
  have w428092 := IntermediateField.adjoin_map L
    {(⟨t, w433480 v752461.v906890⟩ : (v752461.v906890 : v752461 L t).1)} ι
  rw [Set.image_singleton] at w428092
  have hx' : (y : Ω) ∈ IntermediateField.adjoin L {ι ⟨t, w433480 v752461.v906890⟩} := by
    rw [← hx]
    change (x : Ω) ∈ IntermediateField.adjoin L {t}
    exact x.2
  rw [← w428092, IntermediateField.mem_map] at hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  have : z = y := Subtype.ext (show (z : Ω) = y from hzy)
  exact this ▸ hz

theorem w617290 (w537204 : w032377) (h : v696127 L t) :
    v114827 (fun b : w267866 L t => w553964 (max 1 (b.1 t))) ∧
      v463997 (fun b : w267866 L t => w553964 (max 1 (b.1 t))) = -1 := by
  have w878357 := w537204.w453110 h
  have w473844 := w537204.w482450
  obtain ⟨hc, π, -, -, hlg, hψ, -⟩ := w878357.w683356 v752461.v906890
  let _ := hc
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set t0 : (v752461.v906890 : v752461 L t).1 := ⟨t, w433480 _⟩ with w230522
  have w846707 : t0 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, t0 ≠ algebraMap L (v752461.v906890 : v752461 L t).1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  let ψ : w877358 L (v752461.v906890 : v752461 L t).1 →₀ ℝ :=
    (v964276 L t0).mapRange (fun n : ℤ => ((min 0 n : ℤ) : ℝ)) (by simp)
  have key : (fun b : w267866 L t => w553964 (max 1 (b.1 t))) =
      fun b => ψ (π b) * b.v791575 v752461.v906890 := by
    funext b
    have hu := (w878357.w405995 v752461.v906890 b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : w553964 (b.1 t) = (π b).v121985 t0 * b.v791575 v752461.v906890 := hlg b t0
    rw [w607540 hpos, e1]
    simp only [ψ, Finsupp.mapRange_apply, v432712 w473844.w907986 w846707, Int.cast_min, Int.cast_zero]
    rw [min_mul_of_nonneg _ _ hu.le, zero_mul]
  rw [key]
  refine ⟨(hψ ψ).1, ?_⟩
  rw [(hψ ψ).2]
  have hbot : finrank L⟮t⟯ (v752461.v906890 : v752461 L t).1 = 1 := IntermediateField.finrank_bot
  have hpd := (w473844.w438562 L _ t0 hnc).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr (w176905 h)] at hpd
  have hsum : ψ.sum (fun _ x => x) = -(((v964276 L t0).w438562 : ℤ) : ℝ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    unfold v211053.w438562
    simp only [Finsupp.sum, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : min 0 ((v964276 L t0) P) = -max 0 (-(v964276 L t0) P) := by omega
    rw [this]
    push_cast
    ring
  rw [hsum, hpd, hbot]
  norm_num


theorem w274701 (w537204 : w032377) (h : v696127 L t) (φ : w267866 L t → ℝ≥0)
    (hφ : ∀ b : w267866 L t, ∃ c, c ≠ 0 ∧ φ b = b.1 c) (hS : v114827 fun b => w553964 (φ b)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b : w267866 L t,
      A.sup b.1 = φ b * max 1 (b.1 t) ^ k := by
  have w878357 := w537204.w453110 h
  have w473844 := w537204.w482450
  obtain ⟨⟨w314287, w595136⟩, a0, ha0, w671926⟩ := hS
  replace w595136 : ∀ b b', w267866.w694117 w314287 b b' → w553964 (φ b) = w553964 (φ b') := w595136
  replace w671926 : ∀ b : w267866 L t, b.1 a0 = 1 → w553964 (φ b) = 0 := w671926
  obtain ⟨s0, hs0⟩ := w878357.finite w314287 (fun b => w553964 (φ b) = 0) ⟨a0, ha0, w671926⟩
  choose c hc0 hc using hφ
  obtain ⟨N, w242969, w679712, w867297⟩ := w878357.level w314287 (s0.image c)
  have _ := h.closed
  have _ := h.alg
  have _ : Normal L⟮t⟯ Ω := Normal.mk fun x => IsAlgClosed.splits _
  have _ := w867297
  have hnorm : ∀ σ : N.1 →ₐ[L⟮t⟯] Ω, σ.fieldRange ≤ N.1 :=
    IntermediateField.normal_iff_forall_fieldRange_le.mp inferInstance
  have w530885 : ∀ b, 0 < φ b := fun b => by
    rw [hc b]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc0 b))
  have hint : ∀ b : w267866 L t, ∃ n : ℤ, w553964 (φ b) = n * b.v791575 N := by
    intro b
    rcases hs0 b with h0 | ⟨b', hb', w789555⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨γ, hγ⟩ := w878357.conj w314287 b b' w789555
      have hc' : c b' ∈ N.1 := w679712 _ (Finset.mem_image_of_mem c hb')
      let σ : N.1 →ₐ[L⟮t⟯] Ω := ((γ.restrictScalars L⟮t⟯).toAlgHom).comp N.1.val
      have hmem : γ (c b') ∈ N.1 := hnorm σ (AlgHom.mem_fieldRange.2 ⟨⟨c b', hc'⟩, rfl⟩)
      obtain ⟨n, hn⟩ := (w878357.w405995 N b).2.2 _ hmem
      refine ⟨n, ?_⟩
      rw [w595136 b b' w789555, hc b', hγ (c b'), hn]
  obtain ⟨w144612, π, hπ, w084684, hlg, -, -⟩ := w878357.w683356 N
  let _ := w144612
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set w975862 : N.1 := ⟨t, w433480 N⟩ with w443938
  have w187204 : w975862 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, w975862 ≠ algebraMap L N.1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  obtain ⟨hfin, hpd⟩ := w473844.w438562 L N.1 w975862 hnc
  have hp1 : 1 ≤ (finrank (IntermediateField.adjoin L {w975862}) N.1 : ℤ) := by
    have := Module.finrank_pos (R := IntermediateField.adjoin L {w975862}) (M := N.1)
    omega
  let Pinf : v211053 L N.1 := (v964276 L w975862).mapRange (fun n => max 0 (-n)) (by simp)
  have hPdeg : Pinf.v957260 = finrank (IntermediateField.adjoin L {w975862}) N.1 := by
    rw [← hpd]
    unfold v211053.v957260 v211053.w438562
    rw [Finsupp.sum_mapRange_index (by simp)]
  have w081837 : ∀ P, Pinf P = max 0 (-(P.v121985 w975862)) := fun P => by
    simp [Pinf, v432712 w473844.w907986 w187204]
  choose w858668 w523364 using hπ
  choose w716020 w683593 using fun P => hint (w858668 P)
  obtain ⟨s, hs⟩ := w878357.finite N (fun b => w553964 (φ b) = 0) ⟨a0, ha0, w671926⟩
  have hsupp : (Function.support fun P => -w716020 P).Finite := by
    refine (s.image π).finite_toSet.subset ?_
    intro P hP
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hP
    rcases hs (w858668 P) with h0 | ⟨b', hb', w387345⟩
    · exfalso
      have e := w683593 P
      rw [h0] at e
      rcases mul_eq_zero.1 e.symm with e2 | e2
      · exact hP (by exact_mod_cast e2)
      · exact (w878357.w405995 N (w858668 P)).1.ne' e2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b', hb', by rw [← (w084684 _ _).2 w387345, w523364]⟩)
  let w465394 : v211053 L N.1 := v211053.v588356 fun P => -w716020 P
  have w076856 : ∀ P, w465394 P = -w716020 P := v211053.w436091 _ hsupp
  have w107972 : ∀ b, w553964 (φ b) = w716020 (π b) * b.v791575 N := by
    intro b
    have w387345 : w267866.w694117 N (w858668 (π b)) b := (w084684 _ _).1 (w523364 _)
    rw [← w564447 w387345, ← w683593, w595136 _ _ fun a ha => w387345 a (w242969 ha)]
  refine ⟨(2 * (w236986 L N.1 : ℤ) - w465394.v957260).toNat, fun k hk => ?_⟩
  let D : v211053 L N.1 := w465394 + (k : ℤ) • Pinf
  have w795580 : 2 * (w236986 L N.1 : ℤ) ≤ D.v957260 := by
    have e : D.v957260 = w465394.v957260 + k * Pinf.v957260 := by
      rw [v211053.w763942, v211053.w276862]
    have h1 := Int.self_le_toNat (2 * (w236986 L N.1 : ℤ) - w465394.v957260)
    have h2 : ((2 * (w236986 L N.1 : ℤ) - w465394.v957260).toNat : ℤ) ≤ k := by exact_mod_cast hk
    rw [e, hPdeg]
    nlinarith
  have hD : ∀ b, w553964 (φ b * max 1 (b.1 t) ^ k) = -(D (π b)) * b.v791575 N := by
    intro b
    have hu := (w878357.w405995 N b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : w553964 (b.1 t) = (π b).v121985 w975862 * b.v791575 N := hlg b w975862
    rw [w309752 (w530885 b).ne' (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne',
      w814998, w607540 hpos, e1, w107972 b]
    simp only [D, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      w076856, w081837]
    rcases le_total 0 ((π b).v121985 w975862) with ho | ho
    · rw [min_eq_left (mul_nonneg (by exact_mod_cast ho) hu.le), max_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hu.le),
        max_eq_right (by omega)]
      push_cast
      ring
  have _ := w473844.w581873 L N.1 D
  obtain ⟨S, w951566⟩ := (Submodule.fg_iff_finiteDimensional (w169090 L D)).2 inferInstance
  refine ⟨S.image fun x : N.1 => (x : Ω), fun b => ?_⟩
  have hbc : ∀ c : L, b.1 (algebraMap L Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  have hT : 0 < φ b * max 1 (b.1 t) ^ k :=
    mul_pos (w530885 b) (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hu := (w878357.w405995 N b).1
  rw [Finset.sup_image]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have w073567 : a ∈ w169090 L D := w951566 ▸ Submodule.subset_span ha
    show b.1 (a : Ω) ≤ _
    by_cases hz : a = 0
    · simp [hz]
    · have w112245 := ((w473844.w335429 L N.1 D a).1 w073567 (π b)).resolve_left hz
      have w702062 : 0 < b.1 a :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hz (Subtype.ext e))
      refine (w908716 hT w702062).1 ?_
      rw [hD b, hlg b a]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w112245) hu.le
  · have hnb := w473844.w905596 L N.1 D (π b) w795580
    have hle : w169090 L (D - Finsupp.single (π b) 1) ≤ w169090 L D := w916034 w473844.w335429 fun Q => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot : ¬ w169090 L D ≤ w169090 L (D - Finsupp.single (π b) 1) := fun h' => by
      rw [le_antisymm hle h'] at hnb
      omega
    obtain ⟨f, w162464, w044520⟩ := SetLike.not_le_iff_exists.1 hnot
    have w296595 : f ∈ Submodule.span L (S : Set N.1) := w951566 ▸ w162464
    rw [w473844.w335429] at w162464 w044520
    push Not at w044520
    obtain ⟨Q, hQ⟩ := w044520
    have hQP : Q = π b := by
      by_contra w713276
      apply hQ
      have e : (D - Finsupp.single (π b) 1 : v211053 L N.1) Q = D Q := by
        simp [Ne.symm w713276]
      rw [e]
      exact w162464 Q
    rw [hQP] at hQ
    have e : (D - Finsupp.single (π b) 1 : v211053 L N.1) (π b) = D (π b) - 1 := by simp
    rw [e] at hQ
    unfold w877358.v494659 at hQ
    push Not at hQ
    obtain ⟨w029106, hflt⟩ := hQ
    have hfge : -(D (π b)) ≤ (π b).v121985 f := (w162464 (π b)).resolve_left w029106
    have w037686 : (π b).v121985 f = -(D (π b)) := by omega
    have w617967 : 0 < b.1 f :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => w029106 (Subtype.ext e))
    have hbf : b.1 f = φ b * max 1 (b.1 t) ^ k :=
      w005946 w617967 hT (by rw [hlg b f, hD b, w037686]; push_cast; ring)
    rw [← hbf]
    exact w350452 N b.1 hbc S w296595

end w721238

theorem w721238 : w779471 := by
  intro w537204 L Ω _ _ _ t h
  obtain ⟨h1, h2⟩ := w721238.w617290 w537204 h
  exact ⟨h1, h2, fun φ hφ hS => w721238.w274701 w537204 h φ hφ hS⟩

end w439130.w893729.v084879
