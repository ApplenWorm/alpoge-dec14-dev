module

public import P.M45704
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace w920300.v850939

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def w289877 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u)

theorem w739900 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    w920300.w417772 sh K0 T f = w289877 sh K0 T f f := rfl

def w733139 (f : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (f τ) ∧ ∃ C : ℝ, ∀ u, |f τ u| ≤ C

theorem w461947 : w733139 (0 : G → ℝ → ℝ) :=
  fun _ => ⟨measurable_const, 0, fun _ => by simp⟩

theorem w733139.add {f g : G → ℝ → ℝ} (hf : w733139 f) (hg : w733139 g) : w733139 (f + g) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ
  refine ⟨hf1.add hg1, C + D, fun u => ?_⟩
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem w733139.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : w733139 f) : w733139 (c • f) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  refine ⟨hf1.const_mul c, |c| * C, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem w504507 {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, w733139 (f i)) :
    w733139 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w461947 : w733139 (0 : G → ℝ → ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem w914678 {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ u, |h u| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (Set.uIoc a b) volume := by
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u
  exact (intervalIntegrable_iff).2 hi

theorem w388155 {f g : G → ℝ → ℝ} (hf : w733139 f) (hg : w733139 g) (τ τ' : G)
    (a T : ℝ) : IntervalIntegrable (fun u => f τ (u - a) * g τ' u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ'
  have hm : Measurable (fun u => f τ (u - a) * g τ' u) := by fun_prop
  have h1 : IntervalIntegrable (fun u => f τ (u - a) * g τ' u) volume 0 T :=
    w914678 hm (C := C * D) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))) 0 T
  exact h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem w543085 {f : G → ℝ → ℝ} (hf : w733139 f) (τ : G) (T : ℝ) :
    IntervalIntegrable (fun u => f τ u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  exact (w914678 hf1 hC 0 T).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

theorem w428780 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (g : G → ℝ → ℝ) :
    w289877 sh K0 T 0 g = 0 := by
  simp [w289877]

theorem w068820 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    w289877 sh K0 T f 0 = 0 := by
  simp [w289877]

theorem w983555 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f f' g : G → ℝ → ℝ}
    (hf : w733139 f) (hf' : w733139 f') (hg : w733139 g) :
    w289877 sh K0 T (f + f') g = w289877 sh K0 T f g + w289877 sh K0 T f' g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (f + f') τ (u - a) * g τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f' τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (w388155 hf hg τ τ' a T)
      (w388155 hf' hg τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [w289877, key, mul_add, Finset.sum_add_distrib]

theorem w202771 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f g g' : G → ℝ → ℝ}
    (hf : w733139 f) (hg : w733139 g) (hg' : w733139 g') :
    w289877 sh K0 T f (g + g') = w289877 sh K0 T f g + w289877 sh K0 T f g' := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (g + g') τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f τ (u - a) * g' τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (w388155 hf hg τ τ' a T)
      (w388155 hf hg' τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [w289877, key, mul_add, Finset.sum_add_distrib]

theorem w440874 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, w733139 (f i)) {g : G → ℝ → ℝ} (hg : w733139 g) :
    w289877 sh K0 T (∑ i ∈ s, f i) g = ∑ i ∈ s, w289877 sh K0 T (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w428780]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, w733139 (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      w983555 sh K0 T (hf a (Finset.mem_insert_self a s)) (w504507 s f hs) hg, ih hs]

theorem w285493 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    {f : G → ℝ → ℝ} (hf : w733139 f) (g : ι → G → ℝ → ℝ) (hg : ∀ i ∈ s, w733139 (g i)) :
    w289877 sh K0 T f (∑ i ∈ s, g i) = ∑ i ∈ s, w289877 sh K0 T f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w068820]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, w733139 (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      w202771 sh K0 T hf (hg a (Finset.mem_insert_self a s)) (w504507 s g hs), ih hs]

theorem w872187 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    w289877 sh K0 T (c • f) g = c * w289877 sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (c • f) τ (u - a) * g τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [w289877, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem w440045 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    w289877 sh K0 T f (c • g) = c * w289877 sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (c • g) τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [w289877, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem w737217 (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, w733139 (f i)) : w917169 T (∑ i ∈ s, f i) = ∑ i ∈ s, w917169 T (f i) := by
  unfold w917169
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi => w543085 (hf i hi) τ T]
  congr 1
  funext u
  simp only [Finset.sum_apply, Finset.sum_mul]

theorem w876153 (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, w733139 (f i)) : v296260 T (∑ i ∈ s, f i) = ∑ i ∈ s, v296260 T (f i) := by
  unfold v296260
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi =>
    (let h := hf i hi τ; w914678 h.1 h.2.choose_spec 0 T)]
  congr 1
  funext u
  simp only [Finset.sum_apply]

theorem w429581 (T c : ℝ) (f : G → ℝ → ℝ) : w917169 T (c • f) = c * w917169 T f := by
  simp only [w917169, Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

theorem w038246 (T c : ℝ) (f : G → ℝ → ℝ) : v296260 T (c • f) = c * v296260 T f := by
  simp only [v296260, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

open scoped Classical in
noncomputable def w429289 {ι : Type*} (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (w501155 : ι → G)
    (num start : ι → ℕ) (i : ι) : G → ℝ → ℝ :=
  fun τ u => if w501155 i = τ then w697876 η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0

theorem w961123 {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (w501155 : ι → G) (num start : ι → ℕ) :
    w577524 η φ w501155 num start = ∑ i, w429289 η φ w501155 num start i := by
  classical
  funext τ u
  simp only [w577524, w429289, Finset.sum_apply, Finset.sum_filter]

theorem w052783 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (w697876 η ψ s) := by
  unfold w697876
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem w510285 {η : ℝ} {ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ k, |ψ k| ≤ C) (s : ℕ)
    (u : ℝ) : |w697876 η ψ s u| ≤ C := by
  unfold w697876
  split_ifs
  · exact hψ _
  · simpa using hC

theorem w247911 {ι : Type*} (η : ℝ) {φ : G → ℕ → ℕ → ℕ → ℝ}
    (hφ : ∀ τ b n k, |φ τ b n k| ≤ n) (w501155 : ι → G) (num start : ι → ℕ) (i : ι) :
    w733139 (w429289 η φ w501155 num start i) := by
  classical
  intro τ
  refine ⟨?_, num i, fun u => ?_⟩
  · unfold w429289
    split_ifs
    · exact w052783 _ _ _
    · exact measurable_const
  · unfold w429289
    split_ifs
    · exact w510285 (Nat.cast_nonneg _) (hφ _ _ _) _ _
    · simp

end w920300.v850939
