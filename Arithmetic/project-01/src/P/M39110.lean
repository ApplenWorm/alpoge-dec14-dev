module
public import P.M48802

@[expose] public section

noncomputable section
open scoped NNReal

namespace w439130.w611278.v274497

namespace w405498

variable {A R : Type*} [CommRing A] [Field R] [Algebra A R] (w : Valuation R ℝ≥0) (D : Derivation A R R)

theorem w794822 {y : R} (hy : IsIntegral ℤ y) : w y ≤ 1 :=
  (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp hy.tower_top

theorem w605169 {a : A} (ha : IsIntegral ℤ (algebraMap A R a)) (x : R) : w (a • x) ≤ w x := by
  rw [Algebra.smul_def, map_mul]
  exact mul_le_of_le_one_left' (w794822 w ha)

def v992012 (x : R) : Prop := w x ≤ 1 ∧ w (D x) ≤ 1

variable {w D}

theorem v992012.mul {x y : R} (hx : v992012 w D x) (hy : v992012 w D y) : v992012 w D (x * y) := by
  refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact w.map_add_le (by rw [map_mul]; exact mul_le_one' hx.1 hy.2) (by rw [map_mul]; exact mul_le_one' hy.1 hx.2)

theorem v992012.v078602 {ι : Type*} (s : Finset ι) {f : ι → R} (h : ∀ i ∈ s, v992012 w D (f i)) :
    v992012 w D (∑ i ∈ s, f i) :=
  ⟨w.map_sum_le fun i hi => (h i hi).1, by rw [map_sum]; exact w.map_sum_le fun i hi => (h i hi).2⟩

theorem v992012.smul {a : A} (ha : IsIntegral ℤ (algebraMap A R a)) {x : R} (hx : v992012 w D x) :
    v992012 w D (a • x) :=
  ⟨(w605169 w ha x).trans hx.1, by rw [D.map_smul]; exact (w605169 w ha _).trans hx.2⟩

theorem w459326 {ι : Type*} [Finite ι] {f : ι → R} (hf : f ≠ 0) :
    ∃ j, (∀ i, w (f i) ≤ w (f j)) ∧ f j ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => w (f i)
  refine ⟨j, hj, fun h0 => hi ?_⟩
  have := hj i
  rwa [h0, map_zero, nonpos_iff_eq_zero, w.zero_iff] at this

theorem w447109 {ι : Type*} {f : ι → R} {j : ι} (hj : ∀ i, w (f i) ≤ w (f j)) (i : ι) :
    w (f i / f j) ≤ 1 := by
  rw [map_div₀]
  exact div_le_one_of_le₀ (hj i) zero_le

end w405498

open w405498

public theorem w407108 : w612747 := by
  intro _ W ι _ _ p n b c i₀ w D w081924 hn hb hc w826361 w058356 w752278 i
  obtain ⟨S, T, hS, hT, w451795⟩ := w081924
  obtain ⟨y, h1, h2⟩ := w451795 b c
  obtain ⟨j, hj, hbj⟩ := w459326 (w := w) hb
  obtain ⟨k, hk, w960916⟩ := w459326 (w := w) hc
  have he : p b j ^ 2 * p c k ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hbj) (pow_ne_zero _ w960916)
  have w691372 : ∀ a t, IsIntegral ℤ (algebraMap _ ℂ (S a t)) := fun a t => (hS a t).algebraMap
  have hTi : ∀ t a, IsIntegral ℤ (algebraMap _ ℂ (T t a)) := fun t a => (hT t a).algebraMap
  have hβ : ∀ i, v992012 w D (p b i / p b j) := fun i => ⟨w447109 hj i, w826361 i j (w447109 hj i)⟩
  have hγ : ∀ i, v992012 w D (p c i / p c k) := fun i => ⟨w447109 hk i, by simp [w058356 i k]⟩
  have hbound : ∀ a : ι × ι, v992012 w D (p (b + c) a.1 * (y a.2 / (p b j ^ 2 * p c k ^ 2))) := by
    intro a
    have : p (b + c) a.1 * (y a.2 / (p b j ^ 2 * p c k ^ 2)) = ∑ t, S a t •
        (p b t.1.1 / p b j * (p b t.1.2 / p b j) * (p c t.2.1 / p c k * (p c t.2.2 / p c k))) := by
      rw [mul_div_assoc', h1 a, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      field_simp
    rw [this]
    exact v992012.v078602 _ fun t _ => v992012.smul (w691372 a t) (((hβ _).mul (hβ _)).mul ((hγ _).mul (hγ _)))
  have hsum : (n : ℂ) = ∑ a, T (j, k) a • (p (b + c) a.1 * (y a.2 / (p b j ^ 2 * p c k ^ 2))) := by
    have h := h2 (j, k)
    dsimp only at h
    rw [(eq_div_iff he).mpr h, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, mul_div_assoc]
  have : Nonempty ι := ⟨j⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun a => w (y a / (p b j ^ 2 * p c k ^ 2))
  have w573381 : w n ^ 2 ≤ w (p (b + c) i₀ * (y m / (p b j ^ 2 * p c k ^ 2))) := by
    obtain ⟨a, ha⟩ := Finite.exists_max fun a : ι × ι =>
      w (T (j, k) a • (p (b + c) a.1 * (y a.2 / (p b j ^ 2 * p c k ^ 2))))
    have h0 : w n ≤ w (p (b + c) a.1) * w (y a.2 / (p b j ^ 2 * p c k ^ 2)) := by
      rw [← map_mul, hsum]
      exact (w.map_sum_le fun a' _ => ha a').trans (w605169 w (hTi _ _) _)
    calc w n ^ 2 = w n * w n := sq _
      _ ≤ w n * (w (p (b + c) a.1) * w (y a.2 / (p b j ^ 2 * p c k ^ 2))) := mul_le_mul' le_rfl h0
      _ = w n * w (p (b + c) a.1) * w (y a.2 / (p b j ^ 2 * p c k ^ 2)) := (mul_assoc _ _ _).symm
      _ ≤ w (p (b + c) i₀) * w (y m / (p b j ^ 2 * p c k ^ 2)) := mul_le_mul' (w752278 a.1) (hm a.2)
      _ = _ := (map_mul _ _ _).symm
  have w143865 : w n ≠ 0 := by rw [Ne, w.zero_iff]; exact_mod_cast hn
  have w961853 : w (p (b + c) i₀ * (y m / (p b j ^ 2 * p c k ^ 2))) ≠ 0 :=
    (lt_of_lt_of_le (pow_pos (pos_iff_ne_zero.mpr w143865) 2) w573381).ne'
  have hy0 : y m / (p b j ^ 2 * p c k ^ 2) ≠ 0 := fun h => w961853 (by rw [h, mul_zero, map_zero])
  obtain ⟨hu1, hu2⟩ := hbound (i, m)
  obtain ⟨hv1, w291978⟩ := hbound (i₀, m)
  dsimp only at hu1 hu2 hv1 w291978
  rw [← mul_div_mul_right (p (b + c) i) _ hy0, Derivation.leibniz_div, smul_eq_mul, map_mul, map_pow, map_inv₀]
  set u := p (b + c) i * (y m / (p b j ^ 2 * p c k ^ 2))
  set v := p (b + c) i₀ * (y m / (p b j ^ 2 * p c k ^ 2))
  have hnum : w (v • D u - u • D v) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [smul_eq_mul, map_mul] <;> exact mul_le_one' ‹_› ‹_›
  calc w n ^ 4 * ((w v)⁻¹ ^ 2 * w (v • D u - u • D v)) ≤ w v ^ 2 * ((w v)⁻¹ ^ 2 * 1) :=
        mul_le_mul' (by rw [show 4 = 2 * 2 from rfl, pow_mul]; exact pow_le_pow_left₀ zero_le w573381 2)
          (mul_le_mul' le_rfl hnum)
    _ = 1 := by rw [mul_one, ← mul_pow, mul_inv_cancel₀ w961853, one_pow]

end w439130.w611278.v274497
