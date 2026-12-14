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
theorem w681958 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem w868073 : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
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
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem w788034 {D : ℕ} {x y : K[X]} (h : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((w543479 (l v))⁻¹ 1 0) * x + C ((w543479 (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ w465446 (l v) x y := by
    rcases eq_or_ne (w465446 (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(w868073 _).2.2.1, (w868073 _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [w465446] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [w465446, sub_eq_neg_add]

theorem w646094 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = w455305 (x j) / w455305 (w119898 b n)) (h₁ : ∀ j, g 1 j = w455305 (y j) / w455305 (w119898 b n)) (v : Fin k) :
    w343449 (b v : OnePoint K) ((w220534 (w543479 (l v)) * w812066 (w325204 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := w317444 n hb v
  have hu := pow_ne_zero (n v) (w180051 (b v))
  have hq₀ : w455305 q ≠ 0 := w696953 (by rintro rfl; simp at hq)
  have row (i j) : ((w220534 (w543479 (l v)))⁻¹ * g) i j =
      w455305 (C ((w543479 (l v))⁻¹ i 0) * x j + C ((w543479 (l v))⁻¹ i 1) * y j) / (w317477 (b v) ^ n v * w455305 q) := by
    rw [← map_inv, w681958, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, w139101, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(w388689 _ _ j).1, row, w325204, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact v863220 _ hq
  · obtain ⟨p, hp⟩ := w788034 (h j) v
    rw [(w388689 _ _ j).2, row, hp, w325204, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, w139101]
    convert v863220 p hq using 1
    field_simp
    ring

theorem w722993 (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : w590808 n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = w630136 n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, w891620 b (fun v => w543479 (l v)) n G g ∧ g 0 0 = w455305 x / w455305 (w119898 b n) ∧ g 1 0 = w455305 y / w455305 (w119898 b n) := by
  have hQ := w696953 (w435104 b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![w455305 x / w455305 (w119898 b n), w455305 x' / w455305 (w119898 b n); w455305 y / w455305 (w119898 b n), w455305 y' / w455305 (w119898 b n)], by
      have := congrArg w455305 hd
      rw [w057505, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, w646094 (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (w812066 (w637178 K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact v863220 _ (w400947 n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := w614461 (G : ℤ) (p := p) (w435104 b n)
      (by rw [w098014]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := w614461 (-G : ℤ) (p := p) (w435104 b n)
      (by rw [w098014]; omega)
    have hX : ((w637178 K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [w637178]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (w290967 g _ 0).1 ▸ up h.1
    · rw [(w290967 g _ 0).2, hX]; exact down h'.1
    · exact (w290967 g _ 1).1 ▸ up h.2.1
    · rw [(w290967 g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem v074849 {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem w188078 {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : w455305 f * g 1 0 = w455305 f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, w419391 (s : OnePoint K) ((g * (w812066 t * w427728 β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (w812066 t * w427728 β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := w680326 (g⁻¹ * SpecialLinearGroup.map w455305 κ) <| by
    rw [w681958, (w868073 g).2.2.1, (w868073 g).2.2.2]
    change _ * w455305 f + _ * w455305 f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨w947661 s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end w357961.w080701.w755553
