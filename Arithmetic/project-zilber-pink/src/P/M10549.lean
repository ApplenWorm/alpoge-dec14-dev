module
public import P.M25131
public import P.M24021
public import P.M49982
public import P.M73990
public import P.M04972
public import P.M68618
import P.M52114
import P.M10674
import P.M99878

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w264774
open w357961 w903466 v767560

namespace w612943
open w357961.w080701
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w136977 (h : Ext L) : v296260 (h.W.M.Sub Unit) = 1 := by
  rw [w322504.w948958]; exact h.W.mass

theorem w124233 (h : Ext L) (g : w354531 v642603) {y : h.W.M.F} {δ R : ℝ} (hy : w510657 y δ R) :
    w510657 (h.W.v481252 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [w058570.w372066, w058570.w372066, h1 a]
  · rw [w058570.w372066, h2, map_top]
  · rw [w058570.w372066, h3 a ha, map_bot]

theorem w309487 (h : Ext L) (g : w354531 v642603) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.v481252 g (y.v311397 A) = (h.W.v481252 g y).v311397 A := by
  refine w560912.ext (funext fun a => ?_)
  rw [w058570.w372066, w560912.w664324, w560912.w664324, w058570.w372066]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem w355429 {h : Ext L} {K : Finset v642603} {y : h.W.M.F} (hy : w964890 K y) (A : ℝ≥0) :
    w964890 K (y.v311397 A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [w058570.v050755] at e ⊢
  rw [w309487, e]

theorem w790042 {h : Ext L} {K K' : Finset v642603} {x x' : h.W.M.F} (hx : w964890 K x)
    (hx' : w964890 K' x') : w964890 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [w058570.v050755] at e e' ⊢
  rw [w058570.w648701, e, e']

theorem w286431 {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

theorem w576168 {L' : Type} [w694147 L'] {w : w560912 L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : w510657 w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (w180920 : (A : ℝ) ≤ R) : w510657 (w.v311397 A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := w286431 hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact w286431 hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [w560912.w664324, w560912.w664324]
    by_cases w350689 : a ≤ -(A : ℝ)
    · rw [if_pos w350689, if_pos ((e1 a).1 w350689)]
    · rw [if_neg w350689, if_neg (mt (e1 a).2 w350689)]
      by_cases w158765 : a ≤ (A : ℝ)
      · rw [if_pos w158765, if_pos ((e2 a).1 w158765)]
        exact h1 a
      · rw [if_neg w158765, if_neg (mt (e2 a).2 w158765)]
  · rw [w560912.w664324, if_pos (by linarith)]
  · have w671926 : (0 : ℝ) ≤ A := A.2
    rw [w560912.w664324, if_neg (by linarith), if_neg (by linarith)]

theorem w493071 {L' : Type} [w694147 L'] {y : w560912 L'} {δ R : ℝ} (hδ : 0 < δ) (hy : w510657 y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.v311397 A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply w032032.w630759
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have w820765 : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have w376869 : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast w820765
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have w004267 := (div_lt_iff₀ hδ).1 (h7.trans_le w376869)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

theorem w029587 (h : v166225 L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (w421579 v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset v642603), h.w152852 w421579 → w510657 w421579 δ (R + 1) →
    w080701.w964890 J' w421579 → h.w152852 v₀ → w510657 v₀ δ R → w080701.w964890 K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset v642603), h.w152852 v ∧ w510657 v (δ / 2 ^ j) R ∧
      w080701.w964890 K v ∧ Disjoint K (J' ∪ I') ∧ w080701.w962033 v = w080701.w962033 v₀ ∧
      w225675 v ^ 2 - w225675 (w080701.w962033 v₀) ^ 2 = (w225675 v₀ ^ 2 - w225675 (w080701.w962033 v₀) ^ 2) / 2 ^ j ∧
      h.v319926 (w421579 ⊞₂ v) ≤ h.v319926 (w421579 ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := w351926 h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro w421579 v₀ R δ J' K₀ I' w974013 w276320 w315152 w188792 w327611 w576532 w492950 hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, w188792, by simpa using w327611, w576532, w492950, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, w498977, w230514, w263956, w889214, w961853, w865778, w013285⟩ := ih
    have w242643 : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', w918091, hn', w837062⟩ :=
      hC₁ w421579 v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' w974013 w276320 w315152 w498977 w230514 w263956 w889214
        Nat.one_le_two_pow w242643 (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', w918091.trans w961853, ?_, ?_⟩
    · have e : w225675 v ^ 2 = w225675 (w080701.w962033 v₀) ^ 2 +
          (w225675 v₀ ^ 2 - w225675 (w080701.w962033 v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', w961853, e, pow_succ]
      ring
    · have w379370 : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [w379370] at w837062
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have w262360 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have w169742 : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) w262360
      have h1 := mul_le_mul_of_nonneg_left w169742 hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

theorem w369524 {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (w174466 : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have w272845 : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have w848464 : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at w848464
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have w578897 : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have w053627 : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w246033 : 0 < R / δ := by positivity
  have w186242 : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log w246033 (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have w418980 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have w862522 : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have w694113 : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [w694113]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have w794563 : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨w186242, w418980, ?_⟩
  have := mul_le_mul w053627 w862522 w418980 (by linarith)
  linarith

theorem w616219 {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (w006139 : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (w410080 : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have w820994 : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have w602078 : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) w006139
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end w612943

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

set_option maxHeartbeats 800000 in
theorem w388868 : ∃ C : ℝ, ∀ (w421579 : h.W.M.F) (R s δ : ℝ) (J' I' : Finset v642603), h.w152852 w421579 →
    w510657 w421579 δ (R + 1) → w080701.w964890 J' w421579 → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.w152852 u → w510657 u δ (R + 1) → (∃ K : Finset v642603, w080701.w964890 K u ∧ Disjoint K I') →
      h.v319926 w421579 - 1 - s * dist u w421579 ≤ h.v319926 u) →
    ∀ x : h.W.M.F, h.w152852 x → w510657 x δ R → w080701.w964890 I' x → w225675 (w080701.w962033 x) ≤ 1 / s →
      h.v319926 w421579 - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.v319926 (w421579 ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := w612943.w029587 h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro w421579 R s δ J' I' w974013 w276320 w315152 hJI hR hs hδ w006139 w159613 x hxF w755455 hxI hx0
  have hm := w612943.w136977 h.toExt
  have hs0 : 0 < s := by linarith
  have w817932 : δ * s ≤ 1 := (le_div_iff₀ hs0).1 w006139
  have w174466 : δ ≤ 1 / 3 := w006139.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, w121925, hc, w632629⟩ := w080701.w235487 (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.w800454 0
  have w044020 : σ 0 • w421579 = w421579 := w315152 (σ 0) (I' ∪ w121925 0) (w080701.w617952.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (w632629 0).symm⟩)
  have w459172 : h.W.v481252 (σ 0) w421579 = w421579 := by rw [← w058570.v050755]; exact w044020
  have w188792 : h.w152852 (h.W.v481252 (σ 0) x) := h.w931878 (σ 0) hxF
  have w327611 : w510657 (h.W.v481252 (σ 0) x) δ R := w612943.w124233 h.toExt (σ 0) w755455
  have w576532 : w080701.w964890 (w121925 0) (h.W.v481252 (σ 0) x) := by
    have e := w080701.w964890.w800454 (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, w058570.v050755] at e
    exact e
  have w492950 : Disjoint (w121925 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨w632629 0, by simpa using hc.w215328 0⟩
  have w004413 : h.v319926 (w421579 ⊞₂ h.W.v481252 (σ 0) x) = h.v319926 (w421579 ⊞₂ x) := by
    conv_lhs => rw [← w459172, ← w058570.w648701]
    exact h.w828727 (σ 0) (h.w939227 w974013 hxF)
  have hp0 : w080701.w962033 (h.W.v481252 (σ 0) x) = w080701.w962033 x := by
    rw [← w058570.v050755]
    exact (w080701.w406459 (σ 0) x).1
  have w606101 : w225675 (h.W.v481252 (σ 0) x) ≤ R := (w080701.w032032.w847700 ⟨w327611.2.1, w327611.2.2⟩ hm).1
  have hp : w225675 (w080701.w962033 (h.W.v481252 (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.v481252 (σ 0) x = v₀ at w188792 w327611 w576532 w492950 w004413 w606101 hp
  obtain ⟨k, w186242, w418980, w728137⟩ := w612943.w369524 hR hδ w174466
  obtain ⟨w909490, w496529, w182318, w433931, w394241, w352744, -, w999132, w121855⟩ :=
    hC₁ w421579 v₀ R δ J' (w121925 0) I' w974013 w276320 w315152 w188792 w327611 w576532 w492950 hδ hδ1 hR k
  have w043364 : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at w186242
    exact w186242
  have w790591 : s * w225675 w909490 ≤ 3 / 2 :=
    w612943.w616219 hs0 (w603083 _) ((le_div_iff₀ hs0).1 hp) hδ w817932 (w603083 _) w606101
      (w603083 _) w043364 w999132
  obtain ⟨w, w631577, w777156, w188908, hwH, w721472⟩ :=
    w357822.w187404 h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.w939227 w974013 w182318)
      (w080701.w032032.box ⟨w276320.2.1, w276320.2.2⟩ ⟨w433931.2.1, w433931.2.2⟩) le_rfl (w612943.w790042 w315152 w394241)
  have w143865 : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le w143865⟩, rfl⟩
  have w180920 : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have w913254 : Disjoint (J' ∪ w496529) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp w352744).2⟩
  have w855199 := w159613 (w.v311397 A) (h.w646480 A w631577) (w612943.w576168 hδ w777156 _ A hA w180920)
    ⟨J' ∪ w496529, w612943.w355429 w188908 A, w913254⟩
  have huH : h.v319926 (w.v311397 A) ≤ h.v319926 (w421579 ⊞₂ w909490) := (h.w557188 w631577 A).trans hwH
  have hud : dist (w.v311397 A) w421579 ≤ 2 * δ + w225675 w909490 := by
    have e1 : dist (w.v311397 A) (w421579.v311397 A) ≤ dist w w421579 := by
      have := (w560912.w743507 A).dist_le_mul w w421579
      simpa using this
    rw [w612943.w493071 hδ w276320 A hA] at e1
    have e2 : dist (w421579 ⊞₂ w909490) w421579 = w225675 w909490 := by rw [dist_comm]; exact w809199 w421579 w909490
    calc dist (w.v311397 A) w421579 ≤ dist w w421579 := e1
      _ ≤ dist w (w421579 ⊞₂ w909490) + dist (w421579 ⊞₂ w909490) w421579 := dist_triangle _ _ _
      _ ≤ 2 * δ + w225675 w909490 := add_le_add w721472 e2.le
  generalize dist (w.v311397 A) w421579 = d at hud w855199
  generalize h.v319926 (w.v311397 A) = w768333 at w855199 huH
  generalize w225675 w909490 = w183657 at hud w790591
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = w528174 at w418980 w728137 w121855
  generalize Real.log (2 * R / δ) = ℓ at w728137 ⊢
  have w361782 : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + w183657) = 2 * (δ * s) + s * w183657 := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left w728137 (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have w694113 := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have w033666 : (k : ℝ) * (c₁ * (2 * R + 1) * w528174) = c₁ * (2 * R + 1) * ((k : ℝ) * w528174) := by ring
  have w428503 : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end w883580.Field.w264774

