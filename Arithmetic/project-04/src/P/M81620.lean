import Mathlib

noncomputable section

open Polynomial Finset Function
open scoped Classical

namespace w439130.w811478

structure w733139 {L : Type} [Field L] (v : AbsoluteValue L ℝ) : Prop where
  w664113 : IsNonarchimedean v
  nat : ∀ m : ℕ, m ≠ 0 → v (m : L) = 1

section Points
variable {L ι : Type} [Field L] [Fintype ι] (v : AbsoluteValue L ℝ) (B : ι → L)

def v798554 (r : ι → L) (z : L) : L := ∑ p, r p / (z - B p)
def v108557 (z : L) : ℝ := ⨅ p, v (z - B p)
def v721114 (r : ι → L) (κ : ℝ) : Prop := ∀ z, (∀ p, z ≠ B p) → v (v798554 B r z) * v108557 v B z ^ 2 ≤ κ
def w601228 (β : ι → L) : Prop := ∀ p q, v (β p - β q) ≤ v (B p - B q)
end Points

def w994374 {L : Type} [Field L] {e : ℕ} (f : L[X]) (g : Fin e → L[X]) : L :=
  (Matrix.of fun (i j : Fin (e + 2)) =>
    ((Fin.cons (1 - derivative f) (Fin.cons (f - X * derivative f) g : Fin (e + 1) → L[X]) :
      Fin (e + 2) → L[X]) i).coeff j).det

structure w674267 (L : Type) [Field L] (e n : ℕ) where
  f : L[X]
  x : ZMod n → L
  pos : 1 ≤ e
  two : 2 ≤ n
  deg : f.natDegree = e + 1
  inj : Injective x
  step : ∀ a, f.eval (x a) = x (a + 1)

namespace w674267
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : w674267 L e n)

def w107538 (a : ZMod n) : L := (derivative Z.f).eval (Z.x a)
def v490912 : L := ∏ a, Z.w107538 a
def v732650 (g : L[X]) (β : ZMod n → L) : Prop :=
  g.natDegree ≤ e + 1 ∧ ∀ a, β (a + 1) = g.eval (Z.x a) + Z.w107538 a * β a
def w429360 (S : Finset (ZMod n)) : L := ∏ a ∈ S, ∏ b ∈ S with a.val < b.val, (Z.x a - Z.x b)
def w433116 (p : ZMod n × Finset (ZMod n)) : Finset (ZMod n) := ((univ \ p.2).erase p.1).erase (p.1 + 1)
def v075329 (p : ZMod n × Finset (ZMod n)) : L := Z.w429360 p.2 * ∏ t ∈ w433116 p, Z.w107538 t
end w674267

def w694849 (e n : ℕ) [NeZero n] : Finset (ZMod n × Finset (ZMod n)) :=
  {p | #p.2 = e + 1 ∧ p.1 ∉ p.2 ∧ p.1 + 1 ∉ p.2}
def w748991 (e n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0, S) ∈ w694849 e n ∧ (Even n → ∃ j ∈ S, j + (n / 2 : ℕ) ∈ S)
def v668546 (e n : ℕ) [NeZero n] : ℕ := #(w694849 e n) * (n + 1)

namespace w674267
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : w674267 L e n) (v : AbsoluteValue L ℝ)

def v384309 (S : Finset (ZMod n)) : L :=
  (∏ j, Z.v075329 (j, S.image (· + j))) * (1 - Z.v490912⁻¹) ^ (n - (e + 3))
def v054334 (S : Finset (ZMod n)) : L := Z.v384309 S ^ #(w694849 e n) * ∏ p ∈ w694849 e n, Z.v075329 p
def o153732 (a : ZMod n) : ℝ := ⨅ b : {b // b ≠ a}, v (Z.x a - Z.x b)
def w355524 : Prop := (∀ k, v (Z.f.coeff k) ≤ 1) ∧ v Z.f.leadingCoeff = 1 ∧ (∀ a, v (Z.x a) ≤ 1) ∧
  ∀ a b, a ≠ b → v (Z.x a - Z.x b) = 1
end w674267

structure w103285 (L : Type) [Field L] (e n : ℕ) extends w674267 L e n where
  c : Fin e → L
  split : derivative f = C ((e + 1 : ℕ) * f.leadingCoeff) * ∏ j, (X - C (c j))
  w560302 : Injective (Sum.elim x fun j => f.eval (c j))

namespace w103285
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : w103285 L e n) (v : AbsoluteValue L ℝ)

def B : ZMod n ⊕ Fin e → L := Sum.elim Z.x fun j => Z.f.eval (Z.c j)
def ext (g : L[X]) (β : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim β fun j => g.eval (Z.c j)
def push (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim (fun a => r (a - 1) / Z.w107538 (a - 1))
  fun j => v798554 Z.x r (Z.c j) / (derivative (derivative Z.f)).eval (Z.c j)
def w860102 (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim r 0 - Z.push r
def w245143 : L := ∏ i, ∏ j with i < j, (Z.c i - Z.c j)
def w305471 (j : Fin e) : ℝ :=
  ⨅ p : {p : ZMod n ⊕ Fin e // ∀ i, p = Sum.inr i → i < j}, v (Z.B (Sum.inr j) - Z.B p)
def w714743 (z : L) (s : ℝ) : ℝ := v Z.f.leadingCoeff * ∏ j, max s (v (z - Z.c j))
def v513559 (z : L) (s : ℝ) : ℝ := s * Z.w714743 v z s
def w113224 (z : L) (s : ℝ) : ℕ := #{j | v (z - Z.c j) ≤ s}
def bound : ℝ := v Z.f.leadingCoeff ^ 2 * (∏ j, Z.w305471 v j) / (v Z.v490912 * v Z.w245143)
def w464261 (p : ZMod n × Finset (ZMod n)) : ℝ :=
  Z.w714743 v (Z.x p.1) (v (Z.x p.1 - Z.x (p.1 + 1))) * ∏ t ∈ w674267.w433116 p, Z.w714743 v (Z.x t) (Z.o153732 v t)
def v970510 (S : Finset (ZMod n)) : Prop := ∀ a s, 0 < s →
  #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.w113224 v (Z.x a) s ∨ #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.w113224 v (Z.x a) s + 1
def Top (r : ZMod n → L) (M : ℝ) (a : ZMod n) (s : ℝ) : Prop :=
  0 < s ∧ ∃ z, v (z - Z.x a) = s ∧ v108557 v Z.x z = s ∧ v (v798554 Z.x r z) * s ^ 2 = M
structure w623087 (r : ZMod n → L) (M : ℝ) : Prop where
  sum : ∑ a, r a = 0
  small : v721114 v Z.x r M
  w972648 : ∃ κ, 0 ≤ κ ∧ κ < M ∧ v721114 v Z.B (Z.w860102 r) κ
structure v887503 (w570589 : ZMod n → ℝ) : Prop where
  val : ∀ a, ∃ s : L, s ≠ 0 ∧ v s = w570589 a
  step : ∀ a, Z.v513559 v (Z.x a) (w570589 a) = w570589 (a + 1)
  w057009 : ∃ a, 0 < Z.w113224 v (Z.x a) (w570589 a)
structure Integral (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  pair : ∀ a b, a ≠ b → ∃ z : ℤ, v (Z.x a - Z.x b) = q ^ z
  w107538 : ∀ a, ∃ z : ℤ, v (Z.w107538 a) = q ^ z
  w714743 : ∀ a b, a ≠ b → ∃ z : ℤ, Z.w714743 v (Z.x a) (v (Z.x a - Z.x b)) = q ^ z
structure w877358 (q W : ℝ) : Prop where
  w050328 : w733139 v
  three : 2 ≤ e
  long : e + 3 ≤ n
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  int : Z.Integral v q
  w405995 : ∃ t : L, v t = q
  pow : ∃ z : ℤ, W = q ^ z
  le : W ≤ Z.bound v
  good : Z.w355524 v → W ≤ q
def size (W : ℝ) (p : ZMod n × Finset (ZMod n)) : ℝ :=
  W * v (Z.w429360 p.2) * ∏ t ∈ w674267.w433116 p, Z.w714743 v (Z.x t) (Z.o153732 v t)
def w140846 (q : ℝ) (m : ℕ) : Prop := m ∣ n ∧ e + 1 ≤ m ∧ m < n ∧ (∀ a, v (Z.x a) ≤ 1) ∧ (∀ a, v (Z.w107538 a) = 1) ∧
  (∀ a b, v (Z.x a - Z.x b) < 1 ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧ v (Z.v490912 - 1) ≤ q ^ (n / m)
end w103285

end w439130.w811478
