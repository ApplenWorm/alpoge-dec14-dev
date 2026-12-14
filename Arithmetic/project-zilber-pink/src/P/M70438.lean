module
public import P.M94077
public import P.M90091
public import P.M08063
public import P.M37907

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.w797370

open w883580.v088177 w883580.w980976
open scoped NNReal

section
variable {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ}


theorem w993619 (hm : 12 ≤ m) : 0 < w039292 (w592532 m) := by
  unfold w039292
  have h1 : (12 : ℝ) ≤ w985889 (w592532 m) := by
    have : 12 ≤ w985889 (w592532 m) := by unfold w985889 w592532; omega
    exact_mod_cast this
  have := Real.log_pos (by linarith : (1 : ℝ) < w985889 (w592532 m))
  linarith

theorem w240030 (hm : 12 ≤ m) : 2 ≤ w592532 m := by
  unfold w592532; omega

theorem w592431 (hm : 12 ≤ m) : w985889 (w592532 m) ≤ m := by
  unfold w985889 w592532; omega

theorem w075968 (hm : 12 ≤ m) (A a : ℕ) : 0 ≤ w070083 (w592532 m) A a := by
  unfold w070083
  have : 0 ≤ w039292 (w592532 m) := (w993619 hm).le
  positivity

theorem w835844 (hm : 12 ≤ m) (A a : ℕ) :
    w070083 (w592532 m) A a ≤ w070083 (w592532 m) A (a + 1) := by
  unfold w070083
  have : 0 ≤ w039292 (w592532 m) := (w993619 hm).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ this
  exact_mod_cast Nat.le_succ a

theorem w935366 {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.w158275 i := by
  classical
  have hex : ∃ j : ℕ, μ ≤ g.β * Real.exp (j * g.η) := ⟨n, hn⟩
  have hj : μ ≤ g.β * Real.exp ((Nat.find hex : ℕ) * g.η) := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  have w159613 : ∀ i, i < Nat.find hex → ¬ μ ≤ g.β * Real.exp (i * g.η) := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hjn w159613
  cases j with
  | zero =>
    simp at hj
    linarith
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (w159613 i (Nat.lt_succ_self i)), ?_⟩
    have e : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e] at hj
    exact hj

theorem w278036 (A b : ℕ) : v117186 A b 0 = 0 := by
  unfold v117186
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]

theorem w859579 (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    w710744 γ d μ = if d = 0 then γ μ else 0 := by
  unfold w710744
  split_ifs <;> rfl

theorem w255595 {B A a : ℕ} (hA : 0 < A) (w976298 : 0 < w039292 B) {x : ℝ}
    (hx : x ≤ w070083 B A a) : v117186 A a (x / w039292 B) = 0 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold w070083 at hx
  have h1 := (le_div_iff₀ hA').mp hx
  have h2 : (A : ℝ) * (x / w039292 B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ w976298]
    linarith
  unfold v117186
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem w389723 {B A a : ℕ} (hA : 0 < A) (w976298 : 0 < w039292 B) {x : ℝ}
    (hx : w070083 B A (a + 1) ≤ x) : v117186 A a (x / w039292 B) = 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold w070083 at hx
  push_cast at hx
  have h1 := (div_le_iff₀ hA').mp hx
  have h2 : (a : ℝ) + 1 ≤ (A : ℝ) * (x / w039292 B) := by
    rw [mul_div_assoc', le_div_iff₀ w976298]
    linarith
  unfold v117186
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem w605174 {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < w990651 B c y ↔ c < w425379 B y d := by
  constructor
  · intro h'
    exact w758057 hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := w520018 hB hc hy h'
    unfold v538031 at this
    omega

theorem w015294 {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < v538031 B c y ↔ d < w990651 B c y := by
  unfold v538031
  omega

theorem w764701 {i : ℕ} {μ : ℝ} (hμ : μ ≤ g.β) : μ ∉ g.w158275 i := by
  intro hm
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) :=
    le_mul_of_one_le_right g.w751549.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.w890138.le))
  linarith [hm.1]

theorem w400158 {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.w158275 i := by
  intro hm
  have w660186 : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have h1 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right w660186 g.w890138.le))
      g.w751549.le
  linarith [hm.2]

theorem w029780 (t : v298554 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.w158275 i₀)
    (hi : i₀ < n) : t.w114037 n d μ = if d < t.w721853 i₀ then 1 else 0 := by
  unfold v298554.w114037
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (w458670 h' hmem)) _
    · rfl

theorem w146186 (t : v298554 g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.w158275 i) :
    t.w114037 n d μ = 0 := by
  unfold v298554.w114037
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem w109096 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    w563421 α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.w058798 α hα
  have w721472 := hT.w529570
  have hβ := g.w751549
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.w890138.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (w563421 α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.w890138.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have w573381 := hR.w384140
  unfold w566519.w400052 w566519.w274817 w566519.w400052 at w573381
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have w427030 : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem w655687 (hT : w760944 g L m (2 ^ h) k wd r iA w563421) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    w698318 m k wd (r α) μ d = 0 := by
  have hr := hT.w058798 α hα
  have w721472 := hT.w529570
  have hr0 : 0 < r α := by linarith [hr.1]
  have hW : (w985889 (w592532 m) : ℝ) ≤ m := by exact_mod_cast w592431 hT.m_ge
  have w890153 : (w985889 (w592532 m) : ℝ) / 3 ≤ μ / (r α * wd) := by
    rw [le_div_iff₀ (mul_pos hr0 w721472)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 w721472.le
    have e2 := hT.w671802 α hα
    calc (w985889 (w592532 m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      _ = 2 * (m * wd) / 3 := by ring
      _ ≤ μ := by linarith
  apply le_antisymm _ (w685803 _ _ _ _ _ _)
  exact (w071445 m k w721472 hr0 μ d).trans (w291950 w890153 d).le

theorem w247935 (hT : w760944 g L m (2 ^ h) k wd r iA w563421) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : w563421 α ≤ i + L) :
    (w347701 hT α a hα).w721853 i = w112677 m (2 ^ h) k a := by
  show w651953 g L m (2 ^ h) k wd (r α) (w563421 α) a i - w651953 g L m (2 ^ h) k wd (r α) (w563421 α) a (i + L) = _
  unfold w651953
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < w563421 α) by omega), Nat.sub_zero]

theorem w317993 (hT : w760944 g L m (2 ^ h) k wd r iA w563421) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (w467514 : L ≤ i) (hi : i < w563421 α) (htop : w563421 α ≤ i + L) :
    (w347701 hT α a hα).w721853 i =
      v538031 (w592532 m) (w070083 (w592532 m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show w651953 g L m (2 ^ h) k wd (r α) (w563421 α) a i - w651953 g L m (2 ^ h) k wd (r α) (w563421 α) a (i + L) = _
  unfold w651953
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < w563421 α) by omega), Nat.sub_zero]

end

end w883580.w797370
