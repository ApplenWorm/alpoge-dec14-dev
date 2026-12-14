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
open w874080 in
theorem w097415 (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ w590808 n N b l (∑ v ∈ N, n v - G) x y ∧
      w590808 n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = w630136 n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := v059528 (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, x, y, x', y', by omega, w344340.2 (by convert h using 1; omega),
    w344340.2 (by convert h' using 1; omega), w936437 n N b ▸ hd⟩
open w874080 in
theorem w567745 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : w590808 n N b l (∑ v ∈ N, n v - G) x y)
    (h' : w590808 n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = w630136 n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → w057002 (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → w057002 (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ w936437 n N b ▸ w993789 _ N b
  rw [w402683]
  have s := w344340.1 h; have s' := w344340.1 h'
  exact ⟨fun e => by have := w980983 hb s s' (by omega) h0 hfg e; omega,
    fun e => by have := w374134 hb s e; omega⟩
private theorem w614350 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → w203314 a N f g = 2 * G) ∧ (f * y ≠ g * x → w203314 a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    w097415 (fun v => a v / 2) N id id (Set.injOn_id _)
  have w986238 : (fun v => 2 * (a v / 2)) = a := funext fun v => Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg => w986238 ▸ w567745 (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact w874080.w993789 (fun v => 2 * (a v / 2)) N id
    (by rw [w874080.w936437, ← hd, hxy.1, hxy.2]; ring)
theorem w686564 (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, w912014 a N f g ∧ 0 ≤ w203314 a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := w614350 ha N
  obtain ⟨f, g, hfg, e⟩ := w874080.v074849 x y
  have hG := (hax f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
theorem w402231 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < w203314 a N f g)
    (hp' : 0 < w203314 a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := w614350 ha N
  have e : f * y = g * x := by_contra fun e => by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e => by have := (hax _ _ h').2 e; omega
  rw [← sub_eq_zero]
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 (by linear_combination f' * e - f * e' :
      (f * g' - f' * g) * x = 0)).resolve_right hx
  · exact (mul_eq_zero.1 (by linear_combination g' * e - g * e' :
      (f * g' - f' * g) * y = 0)).resolve_right hy
theorem w556195 {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : w689577 f g = w689577 f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    w874080.w141525 h (by rw [e, mul_comm] : f * g' = g * f')
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  exact (w874080.w259105 hu.ne_zero f g).symm
theorem w875228 (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |w203314 a N f g - w203314 a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [w203314, w057002, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => w874080.w704179 _ _ _ _ f g)
end Split

end w357961.w080701
