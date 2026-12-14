module

public import P.M82095
public import P.M29208

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace w602117

theorem w583211 (w800729 : w883580.w909312 sh) (σ : G) (pj : ℕ × ℕ) : 0 ≤ w539749 sh σ pj := by
  unfold w539749
  split_ifs
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun c _ => w800729.1 c _)
  · exact le_rfl

theorem w460826 (w800729 : w883580.w909312 sh) (σ : G) (pj : ℕ × ℕ) :
    w539749 sh σ pj ≤ Real.log pj.1 := by
  unfold w539749
  split_ifs
  · have h1 : ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1 ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun c _ _ => w800729.1 c _).trans (w800729.2.1 _)
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg _) h1
  · exact Real.log_natCast_nonneg _

theorem w120930 {σ : G} {pj : ℕ × ℕ} (h : ¬ (pj.1.Prime ∧ 1 ≤ pj.2)) :
    w539749 sh σ pj = 0 := by
  unfold w539749
  rw [if_neg h]

theorem w520769 (ξ h x : ℝ) : 0 ≤ w970857 ξ h x := le_max_left _ _

theorem w353076 (ξ h x : ℝ) : w970857 ξ h x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem w466757 {ξ h x : ℝ} (hh : 0 < h) (hx : x ≤ ξ) : w970857 ξ h x = 1 := by
  unfold w970857
  have : 1 ≤ (ξ + h - x) / h := by
    rw [le_div_iff₀ hh]
    linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem w450158 {ξ h x : ℝ} (hh : 0 < h) (hx : ξ + h ≤ x) : w970857 ξ h x = 0 := by
  unfold w970857
  have : (ξ + h - x) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  exact max_eq_left ((min_le_right _ _).trans this)

theorem v936090 {ξ : ℝ} {pj : ℕ × ℕ} (hp : pj.1.Prime) (hj : 1 ≤ pj.2)
    (hx : (pj.1 : ℝ) ^ pj.2 ≤ 2 * ξ) :
    pj ∈ Finset.Icc 1 ⌊2 * ξ⌋₊ ×ˢ Finset.Icc 1 ⌊2 * ξ⌋₊ := by
  have h1 : pj.1 ≤ pj.1 ^ pj.2 := Nat.le_self_pow (by omega) _
  have h2 : pj.2 < pj.1 ^ pj.2 := Nat.lt_pow_self hp.one_lt
  have h3 : ((pj.1 ^ pj.2 : ℕ) : ℝ) ≤ 2 * ξ := by exact_mod_cast hx
  have h4 : pj.1 ^ pj.2 ≤ ⌊2 * ξ⌋₊ := Nat.le_floor h3
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hp.one_lt.le, h1.trans h4⟩, ⟨hj, h2.le.trans h4⟩⟩

noncomputable def w731025 (K0 : ℕ) (ξ : ℝ) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 ∧ pj.1 ≤ K0 ∧ (pj.1 : ℝ) ^ pj.2 ≤ 2 * ξ then Real.log pj.1 else 0

noncomputable def w783525 (ξ h : ℝ) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 ∧ ξ < (pj.1 : ℝ) ^ pj.2 ∧ (pj.1 : ℝ) ^ pj.2 < ξ + h then
    Real.log (2 * ξ) else 0

theorem w214017 {p N K0 : ℕ} {ξ : ℝ} (hξ : 1 ≤ ξ) :
    ∑ j ∈ Finset.Icc 1 N, w731025 K0 ξ (p, j) ≤ if p ≤ K0 then Real.log (2 * ξ) else 0 := by
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  simp only [w731025]
  by_cases hp : p.Prime ∧ p ≤ K0
  swap
  · rw [Finset.sum_eq_zero fun j _ => if_neg (fun h => hp ⟨h.1, h.2.2.1⟩)]
    split_ifs <;> linarith
  rw [if_pos hp.2]
  have w159769 : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.1.one_lt)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set F := (Finset.Icc 1 N).filter
    (fun j => p.Prime ∧ 1 ≤ j ∧ p ≤ K0 ∧ (p : ℝ) ^ j ≤ 2 * ξ) with hF
  set m := ⌊Real.log (2 * ξ) / Real.log p⌋₊ with hm
  have hsub : F ⊆ Finset.Icc 1 m := by
    intro j hj
    simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨hj.1.1, Nat.le_floor ?_⟩
    rw [le_div_iff₀ w159769, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hp0 _) hj.2.2.2.2
  have hcard : F.card ≤ m := (Finset.card_le_card hsub).trans (by simp)
  calc (F.card : ℝ) * Real.log p ≤ (m : ℝ) * Real.log p := by
        gcongr
    _ ≤ (Real.log (2 * ξ) / Real.log p) * Real.log p := by
        gcongr
        exact Nat.floor_le (div_nonneg hL w159769.le)
    _ = Real.log (2 * ξ) := div_mul_cancel₀ _ w159769.ne'

theorem w317929 {N K0 : ℕ} {ξ : ℝ} (hξ : 1 ≤ ξ) :
    ∑ pj ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, w731025 K0 ξ pj ≤ K0 * Real.log (2 * ξ) := by
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  rw [Finset.sum_product]
  calc ∑ p ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, w731025 K0 ξ (p, j)
      ≤ ∑ p ∈ Finset.Icc 1 N, (if p ≤ K0 then Real.log (2 * ξ) else 0) :=
        Finset.sum_le_sum fun p _ => w214017 hξ
    _ ≤ ∑ p ∈ Finset.Icc 1 K0, Real.log (2 * ξ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          omega
        · intro _ _ _
          exact hL
    _ = K0 * Real.log (2 * ξ) := by simp

theorem w048501 (T : Finset (ℕ × ℕ)) {ξ h : ℝ} (hξ : 1 ≤ ξ) (hh : 0 < h) :
    ∑ pj ∈ T, w783525 ξ h pj ≤ (h + 1) * Real.log (2 * ξ) := by
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  simp only [w783525]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set F := T.filter (fun pj : ℕ × ℕ => pj.1.Prime ∧ 1 ≤ pj.2 ∧ ξ < (pj.1 : ℝ) ^ pj.2 ∧
    (pj.1 : ℝ) ^ pj.2 < ξ + h) with hF
  set a := ⌊ξ⌋₊ with ha
  have hmaps : Set.MapsTo (fun pj : ℕ × ℕ => pj.1 ^ pj.2) (F : Set (ℕ × ℕ))
      (Finset.Icc (a + 1) (a + ⌊h⌋₊ + 1) : Set ℕ) := by
    intro pj hpj
    simp only [hF, Finset.coe_filter, Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc] at hpj ⊢
    obtain ⟨_, hp, hj, hgt, hlt⟩ := hpj
    have e1 : a < pj.1 ^ pj.2 := (Nat.floor_lt (by linarith)).2 (by exact_mod_cast hgt)
    have e2 : ξ < (a : ℝ) + 1 := Nat.lt_floor_add_one ξ
    have w694113 : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
    have w033666 : ((pj.1 ^ pj.2 : ℕ) : ℝ) < ((a + ⌊h⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have w574061 : pj.1 ^ pj.2 < a + ⌊h⌋₊ + 2 := by exact_mod_cast w033666
    omega
  have hinj : Set.InjOn (fun pj : ℕ × ℕ => pj.1 ^ pj.2) (F : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [hF, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have := Nat.Prime.pow_inj' hx.2.1 hy.2.1 (by omega) (by omega) hxy
    exact Prod.ext this.1 this.2
  have hcard : F.card ≤ ⌊h⌋₊ + 1 :=
    (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp; omega)
  calc (F.card : ℝ) * Real.log (2 * ξ) ≤ ((⌊h⌋₊ : ℝ) + 1) * Real.log (2 * ξ) := by
        gcongr
        exact_mod_cast hcard
    _ ≤ (h + 1) * Real.log (2 * ξ) := by
        gcongr
        exact Nat.floor_le hh.le

end w602117

open w602117 in
theorem w787151 (w800729 : w883580.w909312 sh) (K0 : ℕ) : ∃ C : ℝ, ∀ (σ : G) (ξ h S : ℝ), 1 ≤ ξ →
    0 < h → h ≤ ξ →
      HasSum (fun pj : ℕ × ℕ => w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2)) S →
        |w169000 sh K0 σ ξ - S| ≤ C * (h + 1) * Real.log (2 + ξ) := by
  refine ⟨2 * (K0 + 1), fun σ ξ h S hξ hh w550865 hS => ?_⟩
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  set T := Finset.Icc 1 ⌊2 * ξ⌋₊ ×ˢ Finset.Icc 1 ⌊2 * ξ⌋₊ with hT
  have hST : S = ∑ pj ∈ T, w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2) := by
    refine hS.unique (hasSum_sum_of_ne_finset_zero fun pj hpj => ?_)
    by_contra w713276
    apply hpj
    have hc : w539749 sh σ pj ≠ 0 := left_ne_zero_of_mul w713276
    have ht : w970857 ξ h ((pj.1 : ℝ) ^ pj.2) ≠ 0 := right_ne_zero_of_mul w713276
    have w694171 : pj.1.Prime ∧ 1 ≤ pj.2 := by
      by_contra h'
      exact hc (w120930 h')
    have hlt : (pj.1 : ℝ) ^ pj.2 < ξ + h := by
      by_contra h'
      exact ht (w450158 hh (not_lt.mp h'))
    exact v936090 w694171.1 w694171.2 (by linarith)
  set s := (Finset.Iic ⌊ξ⌋₊).filter (fun p : ℕ => p.Prime ∧ K0 < p) with hs
  set t := fun p : ℕ => (Finset.Icc 1 ⌊ξ⌋₊).filter (fun j : ℕ => (p : ℝ) ^ j ≤ ξ) with ht
  set A := (s ×ˢ Finset.Icc 1 ⌊ξ⌋₊).filter (fun pj : ℕ × ℕ => (pj.1 : ℝ) ^ pj.2 ≤ ξ) with hA
  have hmem : ∀ pj : ℕ × ℕ, pj ∈ A ↔ pj.1 ∈ s ∧ pj.2 ∈ t pj.1 := by
    intro pj
    simp only [hA, ht, Finset.mem_filter, Finset.mem_product]
    tauto
  have w411427 : w169000 sh K0 σ ξ = ∑ pj ∈ A, Real.log pj.1 *
      ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1 := by
    unfold w169000
    exact (Finset.sum_finset_product' A s t hmem).symm
  have w920339 : w169000 sh K0 σ ξ = ∑ pj ∈ A, w539749 sh σ pj := by
    rw [w411427]
    refine Finset.sum_congr rfl fun pj hpj => ?_
    have w694171 := (hmem pj).1 hpj
    simp only [hs, ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at w694171
    unfold w539749
    rw [if_pos ⟨w694171.1.2.1, w694171.2.1.1⟩]
  have w660186 : ∀ pj ∈ A, (pj.1 : ℝ) ^ pj.2 ≤ ξ := fun pj hpj => (Finset.mem_filter.mp hpj).2
  have w074880 : A ⊆ T := by
    intro pj hpj
    have := (hmem pj).1 hpj
    simp only [hs, ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at this
    exact v936090 this.1.2.1 this.2.1.1 (by linarith [w660186 pj hpj])
  have hout : ∀ pj : ℕ × ℕ, pj ∉ A → pj.1.Prime → 1 ≤ pj.2 → K0 < pj.1 →
      ξ < (pj.1 : ℝ) ^ pj.2 := by
    intro pj hnA hp hj hK
    by_contra hle
    push_neg at hle
    apply hnA
    have h1 : pj.1 ≤ pj.1 ^ pj.2 := Nat.le_self_pow (by omega) _
    have h2 : pj.2 < pj.1 ^ pj.2 := Nat.lt_pow_self hp.one_lt
    have h3 : pj.1 ^ pj.2 ≤ ⌊ξ⌋₊ := Nat.le_floor (by exact_mod_cast hle)
    rw [hmem]
    simp only [hs, ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    exact ⟨⟨h1.trans h3, hp, hK⟩, ⟨hj, h2.le.trans h3⟩, hle⟩
  have hA' : ∑ pj ∈ A, w539749 sh σ pj =
      ∑ pj ∈ T, (if pj ∈ A then w539749 sh σ pj else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr w074880]
  have w167635 : ∀ pj ∈ T, |(if pj ∈ A then w539749 sh σ pj else 0) -
      w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2)| ≤
        w731025 K0 ξ pj + w783525 ξ h pj := by
    intro pj _
    have c0 := w583211 w800729 σ pj
    have c1 := w460826 w800729 σ pj
    have t0 := w520769 ξ h ((pj.1 : ℝ) ^ pj.2)
    have t1 := w353076 ξ h ((pj.1 : ℝ) ^ pj.2)
    have w159769 : 0 ≤ Real.log (pj.1 : ℝ) := Real.log_natCast_nonneg _
    have e1 : 0 ≤ w731025 K0 ξ pj := by
      unfold w731025
      split_ifs <;> linarith
    have e2 : 0 ≤ w783525 ξ h pj := by
      unfold w783525
      split_ifs <;> linarith
    by_cases hpj : pj.1.Prime ∧ 1 ≤ pj.2
    swap
    · rw [w120930 hpj, ite_self, zero_mul, sub_zero, abs_zero]
      linarith
    have hj1 : 1 ≤ pj.2 := hpj.2
    by_cases w106705 : pj ∈ A
    · rw [if_pos w106705, w466757 hh (w660186 pj w106705), mul_one, sub_self, abs_zero]
      linarith
    rw [if_neg w106705, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg c0 t0)]
    by_cases hlt : (pj.1 : ℝ) ^ pj.2 < ξ + h
    swap
    · rw [w450158 hh (not_lt.mp hlt), mul_zero]
      linarith
    have hct : w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2) ≤ Real.log pj.1 :=
      calc w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2) ≤ w539749 sh σ pj * 1 :=
            mul_le_mul_of_nonneg_left t1 c0
        _ ≤ Real.log pj.1 := by rw [mul_one]; exact c1
    by_cases hK : pj.1 ≤ K0
    · have : w731025 K0 ξ pj = Real.log pj.1 := by
        unfold w731025
        rw [if_pos ⟨hpj.1, hj1, hK, by linarith⟩]
      linarith
    · have hgt : ξ < (pj.1 : ℝ) ^ pj.2 := hout pj w106705 hpj.1 hj1 (by omega)
      have hp1 : (1 : ℝ) ≤ pj.1 := by exact_mod_cast hpj.1.one_lt.le
      have w462571 : (pj.1 : ℝ) ≤ (pj.1 : ℝ) ^ pj.2 := le_self_pow₀ hp1 (by omega)
      have w800614 : Real.log pj.1 ≤ Real.log (2 * ξ) :=
        Real.log_le_log (by linarith) (by linarith)
      have : w783525 ξ h pj = Real.log (2 * ξ) := by
        unfold w783525
        rw [if_pos ⟨hpj.1, hj1, hgt, hlt⟩]
      linarith
  have hb1 : ∑ pj ∈ T, w731025 K0 ξ pj ≤ K0 * Real.log (2 * ξ) := w317929 hξ
  have hb2 : ∑ pj ∈ T, w783525 ξ h pj ≤ (h + 1) * Real.log (2 * ξ) :=
    w048501 T hξ hh
  have w944725 : Real.log (2 * ξ) ≤ 2 * Real.log (2 + ξ) := by
    have e : Real.log ((2 + ξ) ^ 2) = 2 * Real.log (2 + ξ) := by
      rw [Real.log_pow]
      norm_num
    rw [← e]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg K0
  rw [w920339, hA', hST, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum w167635).trans ?_)
  rw [Finset.sum_add_distrib]
  have w911673 : (K0 : ℝ) * Real.log (2 * ξ) + (h + 1) * Real.log (2 * ξ) ≤
      (K0 + 1) * (h + 1) * Real.log (2 * ξ) := by
    nlinarith [mul_nonneg hK0 (mul_nonneg hh.le hL)]
  have h7 : (K0 + 1) * (h + 1) * Real.log (2 * ξ) ≤ (K0 + 1) * (h + 1) * (2 * Real.log (2 + ξ)) :=
    mul_le_mul_of_nonneg_left w944725 (by positivity)
  calc ∑ pj ∈ T, w731025 K0 ξ pj + ∑ pj ∈ T, w783525 ξ h pj
      ≤ (K0 : ℝ) * Real.log (2 * ξ) + (h + 1) * Real.log (2 * ξ) := add_le_add hb1 hb2
    _ ≤ (K0 + 1) * (h + 1) * (2 * Real.log (2 + ξ)) := w911673.trans h7
    _ = 2 * (K0 + 1) * (h + 1) * Real.log (2 + ξ) := by ring

end w920300
