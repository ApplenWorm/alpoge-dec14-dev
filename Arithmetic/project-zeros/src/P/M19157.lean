module
public import P.M87624
public import P.M33961
public import P.M01257

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace w357961.w080701.w755553
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem w681958 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem w868073 : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem w388689 (j : Fin 2) :
    ((w812066 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((w812066 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := w868073 (w812066 t)
  rw [w681958, w681958, h₀, h₁, h₂, h₃]
  simp [w812066]
theorem w290967 (i : Fin 2) :
    (g * (w812066 t)⁻¹) i 0 = t * g i 0 ∧ (g * (w812066 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := w868073 (w812066 t)
  rw [w681958, w681958, h₀, h₁, h₂, h₃]
  simp [w812066, mul_comm]
end Entries

theorem w057505 : w630136 n Finset.univ (fun v => (b v : OnePoint K)) = w119898 b n * w119898 b n := by
  rw [w630136, w119898, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← two_mul]; rfl

theorem w788034 {D : ℕ} {x y : K[X]} (h : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((w543479 (l v))⁻¹ 1 0) * x + C ((w543479 (l v))⁻¹ 1 1) * y := by
  obtain ⟨-, -, h⟩ := h
  have key : (X - C (b v)) ^ (2 * n v) ∣ w465446 (l v) x y := by
    rcases h v (Finset.mem_univ v) with h | h
    · rw [h]; exact dvd_zero _
    · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
  obtain ⟨-, -, h₁₀, h₁₁⟩ := w868073 (w543479 (l v))
  rw [h₁₀, h₁₁]
  generalize l v = s at key
  induction s using OnePoint.rec with
  | infty =>
    convert key.neg_right using 1
    rw [show w543479 (OnePoint.infty : OnePoint K) 1 0 = 1 from rfl,
      show w543479 (OnePoint.infty : OnePoint K) 0 0 = 0 from rfl]
    simp [w465446]
  | coe w =>
    convert key using 1
    rw [show w543479 (w : OnePoint K) 1 0 = w from rfl, show w543479 (w : OnePoint K) 0 0 = 1 from rfl]
    simp [w465446]
    ring

private theorem w616424 {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * w455305 q = w455305 p) : r ∈ v129527 (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (w696953 fun e => hq (by simp [e])) h]
  exact v863220 p hq

theorem w646094 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = w455305 (x j) / w455305 (w119898 b n)) (h₁ : ∀ j, g 1 j = w455305 (y j) / w455305 (w119898 b n)) (v : Fin k) :
    w343449 (b v : OnePoint K) ((w220534 (w543479 (l v)) * w812066 (w325204 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := w317444 n hb v
  have w190203 : w455305 q ≠ 0 := w696953 fun e => hq (by simp [e])
  have hP' : w455305 (w119898 b n) = w317477 (b v) ^ n v * w455305 q := by rw [hP, map_mul, map_pow, w139101]
  have row : ∀ i j, ((w220534 (w543479 (l v)))⁻¹ * g) i j =
      w455305 (C ((w543479 (l v))⁻¹ i 0) * x j + C ((w543479 (l v))⁻¹ i 1) * y j) /
        w455305 (w119898 b n) := fun i j => by
    rw [w681958, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [w343449, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine w616424 (C ((w543479 (l v))⁻¹ 0 0) * x j + C ((w543479 (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (w388689 _ _ j).1, row, hP']
    simp only [w325204, Units.val_mk0]
    field_simp [w180051]
  · obtain ⟨r, hr⟩ := w788034 (h j) v
    refine w616424 r hq ?_
    rw [mul_assoc, (w388689 _ _ j).2, row, hP', hr, map_mul, map_pow, w139101]
    simp only [w325204, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [w180051]
    ring

theorem w722993 (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = w630136 n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, w891620 b (fun v => w543479 (l v)) n G g ∧ g 0 0 = w455305 x / w455305 (w119898 b n) ∧ g 1 0 = w455305 y / w455305 (w119898 b n) := by
  have hP := w696953 (w435104 b n)
  have w557112 : w455305 x * w455305 y' - w455305 x' * w455305 y = w455305 (w119898 b n) * w455305 (w119898 b n) := by
    rw [← map_mul w455305 (w119898 b n), ← w057505, ← hd]
    simp only [map_sub, map_mul]
    ring
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![w455305 x / w455305 (w119898 b n), w455305 x' / w455305 (w119898 b n);
      w455305 y / w455305 (w119898 b n), w455305 y' / w455305 (w119898 b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, w557112,
          div_self (mul_ne_zero hP hP)]⟩
  have h₀ : ∀ j, g 0 j = w455305 (![x, x'] j) / w455305 (w119898 b n) := fun j => by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = w455305 (![y, y'] j) / w455305 (w119898 b n) := fun j => by fin_cases j <;> rfl
  have hs : ∀ j, w590808 n Finset.univ (fun v => (b v : OnePoint K)) l
      (![∑ v, n v - G, ∑ v, n v + G] j)
      (![x, x'] j) (![y, y'] j) := fun j => by fin_cases j <;> assumption
  have hN := w098014 b n
  obtain ⟨hx, hy, -⟩ := h
  obtain ⟨hx', hy', -⟩ := h'
  refine ⟨g, ⟨fun v => ⟨_, w646094 hb g hs h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
    fun s hs i j => ?_,
    ⟨g * (w812066 (w637178 K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> exact v863220 _ (w400947 n hs)
  · simp only [w343449, Fin.forall_fin_two, w290967, h₀, h₁, w637178, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact w614461 _ (w435104 b n) (by simp; omega)

theorem v074849 {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_, ?_⟩
  · rw [Ne, gcd_eq_zero_iff]; tauto
  rw [mul_comm (x / _), mul_comm (y / _), ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y),
    ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]

theorem w188078 {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : w455305 f * g 1 0 = w455305 f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, w419391 (s : OnePoint K) ((g * (w812066 t * w427728 β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (w812066 t * w427728 β)) i j) := by
  obtain ⟨a, c, hac⟩ := hf
  have w910096 : w455305 a * w455305 f + w455305 c * w455305 f' = 1 := by simpa using congrArg w455305 hac
  have w557112 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = w455305 a * g 0 0 + w455305 c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = w455305 f * ℓ := by linear_combination (-g 0 0) * w910096 - w455305 c * h - w455305 f * hℓ
  have e₁ : g 1 0 = w455305 f' * ℓ := by linear_combination (-g 1 0) * w910096 + w455305 a * h - w455305 f' * hℓ
  have w122429 : ℓ ≠ 0 := fun h0 => by simp [e₀, e₁, h0] at w557112
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ w122429
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (w455305 a * g 0 1 + w455305 c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (w812066 (Units.mk0 ℓ w122429) * w427728 β)) i j = w455305 (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, w681958]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [w812066, w427728]
    · linear_combination ℓ⁻¹ * e₀ + w455305 f * hinv
    · linear_combination (-(g 0 0) * (w455305 a * g 0 1 + w455305 c * g 1 1)) * hinv - w455305 c * w557112
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + w455305 f' * hinv
    · linear_combination (-(g 1 0) * (w455305 a * g 0 1 + w455305 c * g 1 1)) * hinv + w455305 a * w557112
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  refine ⟨Units.mk0 ℓ w122429, β, ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by
    rw [det_fin_two_of]; linear_combination hs⟩, rfl, rfl, fun i j => ?_⟩
  rw [hM]
  refine ⟨w228450.1 (w947661 s _), ?_⟩
  rw [RatFunc.eval_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

end w357961.w080701.w755553
