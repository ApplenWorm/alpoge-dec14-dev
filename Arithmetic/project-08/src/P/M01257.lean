module

public import P.M64412
import P.M21141

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701

section Split
variable {k : Type} [Field k] {ι : Type}
theorem w097415 (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ w590808 n N b l (∑ v ∈ N, n v - G) x y ∧
      w590808 n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = w630136 n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := w874080.v059528 (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, w874080.w344340.2 ?_, w874080.w344340.2 ?_,
    hd.trans (w874080.w936437 n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem w567745 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : w590808 n N b l (∑ v ∈ N, n v - G) x y)
    (h' : w590808 n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = w630136 n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → w057002 (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → w057002 (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [w874080.w344340] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have w579870 : x * y' - y * x' ≠ 0 := by
    rw [hd, ← w874080.w936437]
    exact w874080.w993789 _ N b
  rw [w874080.w402683]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := w874080.w980983 hb h h' (by omega) w579870 hfg e
    omega
  · have := w874080.w374134 hb h e
    omega
private theorem w614350 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → w203314 a N f g = 2 * G) ∧ (f * y ≠ g * x → w203314 a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := w097415 n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => w567745 (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← w874080.w936437] at hd
  exact w874080.w993789 _ _ _ hd.symm
theorem w686564 (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, w912014 a N f g ∧ 0 ≤ w203314 a N f g := by
  obtain ⟨G, x, y, -, w938749⟩ := w614350 ha N
  obtain ⟨f, g, hfg, e⟩ := w874080.v074849 x y
  have hG := (w938749 f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (w938749 f' g' h').1 e']
  · have := (w938749 f' g' h').2 e'
    omega
theorem w402231 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < w203314 a N f g) (hp' : 0 < w203314 a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, w938749⟩ := w614350 ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < w203314 a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (w938749 f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem w556195 {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    w689577 f g = w689577 f' g' := by
  obtain ⟨c, rfl, rfl⟩ := w874080.w141525 h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (w874080.w259105 hu.ne_zero f g).symm
theorem w875228 (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |w203314 a N f g - w203314 a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [w203314, w203314, w057002, w057002, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => w874080.w704179 _ _ _ _ f g)
end Split

end w357961.w080701
