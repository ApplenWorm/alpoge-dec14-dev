import P.M54084
import P.M11485
import P.M05519
import P.M55077

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130

namespace w027563

variable {F : Type} [Field F] [NumberField F]

theorem w253319 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem w111837 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem w825967 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (v896959.w168457 x) := by
  unfold v896959.w168457
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (w111837 w _).trans (le_max_right _ _)

theorem w082730 (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : v896959.w168457 x ≤ A := by
  unfold v896959.w168457
  have hh := w253319 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem w779849 (x : 𝓞 F) : 0 ≤ v896959.w168457 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w074352 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem w527986 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
theorem w059619 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
theorem w100481 {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem w836750 (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have w469865 : (0 : ℝ) < 2 * d + 2 := by positivity
  have w125084 : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have w190203 : 0 < q := div_pos hm w469865
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, w059619]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := w527986 w _ _
  have w313712 : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have w529699 : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have w631905 : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := w527986 w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, w059619]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem w083346 (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ w403562 : ℕ, w403562 ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + w403562 * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (w836750 w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (w836750 w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have w117508 : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨w403562, w693883, w328980⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨w403562, by simpa [Nat.lt_succ_iff] using w693883, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact w328980 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨w693883, hlt⟩⟩)

theorem w125115 (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (w382363 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) w579870) (sub_nonneg.2 w382363)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
theorem w920301 (w : InfinitePlace F) (x : Fin 2 → F) : w467041 w x = max (w (x 0)) (w (x 1)) := by
  unfold w467041
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem w853522 (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ v818239 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (v818239 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F
            : ℝ)|))) ∧
      (d : ℝ) * v818239 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with w836095
  have w326448 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => w326448 (by simpa [w836095] using congrFun h 0)
  obtain ⟨μ, hμ, hint, w974735, hfin⟩ := w402018 2 d F hd X hX
  have hC : ((w112560 d : ℕ) : ℝ) = 2 * d + 2 := by simp [w112560]
  rw [hC] at w974735 hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have w861717 : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have w597482 : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ w326448 h1
  have w728137 := NumberField.absNorm_mul_finprod_finitePlace_eq_one w597482
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with w902749
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, w369295 v (μ • X) with w799076
  have w788995 : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [w799076]
    congr 1
    funext v
    unfold w369295
    rw [← hY]
  rw [w788995] at w728137
  have hP0 : 0 ≤ P := finprod_nonneg fun v => w121611.w980710 v _
  have w595136 : N ≠ 0 := by
    intro h
    rw [h] at w728137
    simp at w728137
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 w595136
  have w804409 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have w425738 : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← w728137]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have w587115 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) w425738
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right w804409 hP0]
  have w094430 : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at w728137; simp at w728137)
  have hrel := (w164605.2.2.1 F 2 (μ • X) w861717).1
  have w767044 := (w164605.2.2.1 F 2 X hX).2
  have w141420 := w164605.1 F 2 X μ hμ
  have w372449 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have w717374 : Real.log (w126728 (μ • X)) = d * v818239 X := by
    rw [← w141420]
    unfold v818239
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, w467041 w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [w920301]
    rfl
  have w155656 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact w121611.w453634 w _ w861717
  have w694959 : w126728 (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^
      w.mult) * P := by
    unfold w126728
    rw [w799076]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, w587115, w767044, fun w => by
      rw [← hm]; exact w974735 w, ?_⟩
  have w115446 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (w155656 w) _
  have hsplit : Real.log (w126728 (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' :
          F)))) + Real.log P := by
    rw [w694959, Real.log_mul w115446.ne' w094430.ne',
      Real.log_prod (fun w _ => (pow_pos (w155656 w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have w011886 : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end w027563

set_option maxHeartbeats 1000000 in
open w027563 in
theorem w238460 : w950520 := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, w587115, w767044, w974735, hsum⟩ :=
    w853522 d hd ξ₁ ξ₂ hξ
  set h := v818239 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with w730680
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have w411156 : 1 ≤ s0 := by
    have := Real.log_nonneg (w121611.w678574 (K := F))
    linarith
  have w110546 : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : w730594 F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [w730594, w087953]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with w517777
  have w163632 : 0 < C := by positivity
  have w804409 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have w425738 : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 w587115
  have w326448 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have w916176 : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ w326448
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with w357003
  have w931902 : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 w916176) (le_max_left _ _)
  have w515705 : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have w639241 : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have w076059 : ∀ w, M w ≤ Real.exp (h + C * s0) := w974735
  have w800715 : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := w125115 d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (w931902 w) (w076059 w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have w743644 : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (w931902 w)]
    exact Real.exp_le_exp.2 (w800715 w)
  obtain ⟨w403562, w610183, w926297⟩ := w083346 d hd (a : F) (a' : F) w931902
  set cc : 𝓞 F := a' + (w403562 : 𝓞 F) * a with w801675
  have w178693 : (cc : F) = a' + (w403562 : F) * a := by rw [w801675]; push_cast; ring
  have w008474 : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [w178693]; exact w926297 w
  have w033685 : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (w931902
      w) w163632) (w008474 w)
  have w765873 : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (w033685 w)
  have w667389 : cc ≠ 0 := fun h => w765873 (by rw [h]; simp)
  have w070348 : (w403562 : ℝ) ≤ d := by exact_mod_cast w610183
  have w232245 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [w178693]
    calc w ((a' : F) + w403562 * a) ≤ w (a' : F) + w ((w403562 : F) * a) := w074352 w _ _
      _ = w (a' : F) + w403562 * w (a : F) := by rw [map_mul, w059619]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), w515705 w, w639241 w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * w403562, c₁, by rw [← hc, w801675]; ring⟩
  have w823310 : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, w211779, hβ⟩ := w737791 d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => w100481 hw _)
  have hK : ((w426207 d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [w426207]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with w423438
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, w211779⟩, rfl⟩
  have w418967 : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, w295084⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * w403562) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * w403562) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [w295084]
    rw [w178693, ha, ha'] at w823310
    linear_combination w823310
  have w894897 : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ w765873]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination w823310
  have w023625 : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have w754675 : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have w619444 : C * s0 ≤ w730594 F d := by rw [hS, w517777]; nlinarith
  have w615945 : C * s0 + d ≤ w730594 F d := by rw [hS, w517777]; nlinarith
  have w063994 : K * s0 + d + C * s0 ≤ w730594 F d := by rw [hS, w517777, w423438]; nlinarith
  have w427823 : (K + C) * s0 + (2 * d + 2) ≤ w730594 F d := by rw [hS, w517777, w423438]; nlinarith
  have w960910 : (d : ℝ) * (C * s0) ≤ w730594 F d := by rw [hS, w517777]; nlinarith
  have hS0 : 0 ≤ w730594 F d := le_trans (by positivity) w619444
  have hA : 0 ≤ h + w730594 F d := by linarith
  have w922408 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := w232245 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul w754675 (w076059 w) (w931902 w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have w619423 : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], v896959.w168457 x ≤ h + w730594 F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine w082730 _ hA fun w => ?_
      exact (w515705 w).trans ((w076059 w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine w082730 _ hA fun w => ?_
      exact (w922408 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine w082730 _ hA fun w => ?_
      rw [w894897, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (w418967 w) (w922408 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + w730594 F d) := Real.exp_le_exp.2 (by linarith)
    · refine w082730 _ hA fun w => ?_
      rw [w023625]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have w944431 : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (w418967 w) ((w515705 w).trans (w076059 w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have w857782 : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, w059619, div_le_iff₀ (w033685 w)]
        have w821773 : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [w517777]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul w821773 w425738 (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [w423438, w517777]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := w008474 w
          rw [div_le_iff₀ w163632] at this
          linarith [w743644 w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 w163632
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) *
             a) :=
            w527986 w _ _
        _ ≤ E + E := add_le_add w857782 w944431
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + w730594 F d) := Real.exp_le_exp.2 (by linarith)
  have w053551 : v896959.w168457 g ≤ max (v896959.w168457 ξ₁) (v896959.w168457 ξ₂) + w730594 F d := by
    set L := max (v896959.w168457 ξ₁) (v896959.w168457 ξ₂) with hL
    have w262360 : 0 ≤ L := le_trans (w779849 ξ₁) (le_max_left _ _)
    refine w082730 _ (by linarith) fun w => ?_
    have w953384 : 0 < w μ := w.pos_iff.2 hμ
    have w965942 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((w825967 w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((w825967 w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have w869803 : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [w357003, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ w953384.le).symm
    have w731111 : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [w869803, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, w059619]
      rw [e]
      exact mul_le_mul w425738 w965942 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have w138088 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (w743644 w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(w931902 w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) w731111 (Real.exp_pos _) w138088
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + w730594 F d) := Real.exp_le_exp.2 (by linarith)
  have w929057 : (d : ℝ) * h - w730594 F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have w290100 : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← w290100, Real.log_prod (fun w _ => (pow_pos (w033685 w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (w931902 w).ne' w163632.ne']
      exact Real.log_le_log (div_pos (w931902 w) w163632) (w008474 w)
    have w898539 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w898539]
    have w980973 : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos w163632
      rw [w517777] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ w730594 F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left w980973 (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), w403562, w610183, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, w667389, w619423, w053551, w929057⟩
  · unfold w439130.v023688
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right w804409]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + w403562 * ξ₁) = (g : F) * cc := by
      rw [w178693, ha, ha']
      linear_combination (-((ξ₂ : F) + w403562 * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end w403962.w560503
