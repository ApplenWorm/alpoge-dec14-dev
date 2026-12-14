module
public import P.M17592

public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure w023435 (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma w023435.w165315 (hγ : w023435 v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma w023435.mono (hγ : w023435 v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.w165315 h).le

private lemma w899996 {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma w312872 {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma w625924 {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma w023435.add (hγ : w023435 v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma w023435.v121055 (hγ : w023435 v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma w023435.v485831 (hγ : w023435 v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.w165315 hm))

private lemma w075568 (w291978 : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, w291978, one_mul] at h

private lemma w604236 (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (w573381 : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ w023435 v (WithZero.exp n) := by
  have w713276 : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have w463900 : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log w713276, WithZero.exp_zero]
    exact w573381
  obtain ⟨n, ⟨π, w452736, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log w713276).symm, w463900⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases w333658 : z = 0
  · simp [w333658]
  set w := z / π ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero w333658 (pow_ne_zero _ w452736)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have w483633 : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * π ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ w452736)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [w483633, ← WithZero.exp_nsmul] at hz
  rw [w483633, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section w569116

variable {K : Type} [Field K] {A B : K}

private lemma w433758 (x y : K) : (w563940 A B).toAffine.negY x y = -y := by
  simp [w563940]

private lemma w398093 [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (w563940 A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (w563940 A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (w563940 A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (w563940 A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(w563940 A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [w563940]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, w563940]
  · intro hx hy
    subst hx hy
    have w713276 : y₁ ≠ (w563940 A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl w713276]
    have h2 : y₁ - (w563940 A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr w713276
    rw [w433758] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [w563940]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma w240118 [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : w023435 v γ) (w677075 : v 3 = 1) (hA : v A < 1) {P : (w563940 A B).toAffine.Point}
    (hP : w829429 v P) :
    ∃ x y : K, ∃ h : (w563940 A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have w480935 : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, w677075, one_mul, map_pow] at w480935
    by_contra hx
    exact absurd w480935 (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [w563940] at he
  linear_combination he

private lemma w409788 [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : w023435 v γ) (w291978 : v 2 = 1) (w677075 : v 3 = 1) (hA : v A < 1)
    (w418967 : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (w563940 A B).toAffine.Point)
    (h₁ : w829429 v P) (h₂ : w829429 v (2 • P))
    (h₃ : w829429 v (3 • P)) (h₄ : w829429 v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := w240118 hγ w677075 hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := w240118 hγ w677075 hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := w240118 hγ w677075 hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, w198760, -, -⟩ := w240118 hγ w677075 hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨w625884, s₁, -, l₁, t₁⟩ := w398093 k₁
  obtain ⟨w702705, s₂, l₂, -, -⟩ := w398093 k₂
  obtain ⟨w327912, s₃, -, -, t₃⟩ := w398093 k₃
  rw [w433758] at l₁
  have t₁' := t₁ rfl rfl
  have w798602 := t₃ rfl rfl
  have hℓ₁ : v w625884 ≤ γ ^ 1 := hγ.v485831 (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v w702705 ≤ γ ^ 1 := hγ.v485831 (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have w991457 : v w327912 ≤ γ ^ 1 := hγ.v485831 (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) w198760) (by norm_num)) (by norm_num)
  have eA : A = 2 * w625884 * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have w459056 : y₂ + y₁ = -(w625884 * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.v121055 (w899996 (w625924 w291978.le hℓ₁) hy₁)
      (w625924 w677075.le (w312872 hx₁ 2))) (by norm_num)
  have w347809 : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.v121055 (hγ.v121055 (w312872 hy₁ 2) (w312872 hx₁ 3)) (w899996 hA2 hx₁))
      (by norm_num)
  have w789047 : v B ≤ γ ^ 3 := by
    by_contra w789047
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [w459056, Valuation.map_neg]
      exact hγ.mono (w899996 hℓ₁ (hγ.v121055 hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (w899996 hℓ₂ (hγ.v121055 hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := w075568 w291978 hp hm
    exact w789047 (by
      rw [eB]
      exact hγ.mono (hγ.v121055 (hγ.v121055 (w312872 hy 2) (w312872 hx₁ 3)) (w899996 hA2 hx₁))
        (by norm_num))
  have w638323 : v y₁ ≤ γ ^ 2 := by
    refine hγ.v485831 (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (w312872 hx₁ 3) (w899996 hA2 hx₁)) w789047) (by norm_num)
  have w622724 : v y₂ ≤ γ ^ 2 := by
    refine hγ.v485831 (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (w312872 hx₂ 3) (w899996 hA2 hx₂)) w789047) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨w427030, w503436⟩ := hT
    have w681869 : v x₁ ≤ γ ^ 2 := by
      refine hγ.v485831 (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.v121055 (hγ.v121055 (w312872 w638323 2) (w899996 w427030 hx₁)) w503436) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.v485831 (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.v121055 (hγ.v121055 (w312872 w622724 2) (w899996 w427030 hx₂)) w503436) (by norm_num)
    by_cases w349498 : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.v485831 (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (w312872 w681869 3) (w899996 w427030 w681869)) w349498) (by norm_num)
      have w848249 : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.v121055 (w899996 (w625924 w291978.le hℓ₁) hy)
          (w625924 w677075.le (w312872 w681869 2))) (by norm_num)
      refine w418967 ⟨w848249, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.v121055 (hγ.v121055 (w312872 hy 2) (w312872 w681869 3)) (w899996 w848249 w681869))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [w459056, Valuation.map_neg]
        exact hγ.mono (w899996 hℓ₁ (hγ.v121055 hx₂' w681869)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (w899996 hℓ₂ (hγ.v121055 hx₂' w681869)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := w075568 w291978 hp hm
      exact w349498 (by
        rw [eB]
        exact hγ.mono (hγ.v121055 (hγ.v121055 (w312872 hy 2) (w312872 w681869 3)) (w899996 w427030 w681869))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (w899996 (w625924 w291978.le hℓ₁) w638323) (by norm_num)
    have w188269 : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← w798602]
      exact hγ.mono (w899996 (w625924 w291978.le w991457) w622724) (by norm_num)
    have w292051 : x₂ = w625884 ^ 2 - 2 * x₁ := by linear_combination s₁
    have w089285 : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * w625884 ^ 4
        + 2 * (2 * (3 * (w625884 ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + w625884 ^ 2 - 2 * x₁)) * w292051
    have w004267 : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.v121055 (hγ.v121055 w188269 u₁) (w625924 w677075.le (w312872 hℓ₁ 4)))
        (w625924 w291978.le (w625924 w291978.le (w625924 w677075.le
          (w899996 (w312872 hℓ₁ 2) hx₁))))
      rw [← w089285, map_mul, w677075, one_mul, map_mul, w677075, one_mul] at this
      exact hγ.mono this (by norm_num)
    have w681869 : v x₁ ≤ γ ^ 2 := hγ.v485831 (n := 2) (m := 3) (k := 1) w004267 (by norm_num)
    have w427030 : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.v121055 u₁ (w625924 w677075.le (w312872 w681869 2))) (by norm_num)
    refine ⟨w427030, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.v121055 (hγ.v121055 (w312872 w638323 2) (w312872 w681869 3)) (w899996 w427030 w681869))
      (by norm_num)

end w569116

theorem w898149 : w604242 := by
  intro hsub K _ _ v A B w291978 w677075 hA hB w418967 P
  have w579418 : ¬ w829429 v (0 : (w563940 A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (w563940 A B).toAffine.Point,
      ¬ w829429 v Q → ¬ w829429 v (-Q) := fun Q hQ => by
    simpa using hsub K v A B w291978 w677075 hA.le hB.le 0 Q w579418 hQ
  have w081924 : ∀ Q R : (w563940 A B).toAffine.Point, ¬ w829429 v Q →
      ¬ w829429 v R → ¬ w829429 v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B w291978 w677075 hA.le hB.le Q (-R) hQ (hneg R hR)
  have w239453 : ∀ (n : ℕ) (Q : (w563940 A B).toAffine.Point),
      ¬ w829429 v Q → ¬ w829429 v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using w579418
    | succ n ih => rw [succ_nsmul]; exact w081924 _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → w829429 v (k • P) := fun k m w815056 => by
    by_contra h
    have := w239453 m _ h
    rw [smul_smul, (mul_comm m k).trans w815056] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact w418967 ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, w638491⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := w604236 v hz₀ w638491
  have w532387 : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, w911673⟩
    refine w418967 ⟨h4.trans ?_, w911673.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact w409788 hγ w291978 w677075 hA w532387 P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

end w387988
