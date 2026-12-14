module
public import P.M13287
public import P.M47243
public import P.M50687

@[expose] public section

noncomputable section
namespace w439130.w979832.w993584
open MvPolynomial w439130.V.w618655 w387988.w233111 w439130.w979832.v249888 w439130.w979832.v174840

def w406231 : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def w262911 : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 10 :=
  ![![.inr 0, .inl 0, .inl 1], ![.inl 0, .inr 0, .inl 1], ![.inl 0, .inl 1, .inr 0]]

def w951426 (c : Fin 3) : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ :=
  let y : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun i => X (.inr (w262911 c i))
  let w : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun k => X (.inr (.inr k))
  let z : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun j => X (.inl j)
  ![y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - z 0,
    w 1 - y 0 + z 1, w 2 - y 1 + z 2, w 3 - y 2 + z 3,
    w 4 - y 0 - 1, w 5 - y 1 - 1, w 6 - y 2 - 1,
    w 7 - y 0 + z 1 - 1, w 8 - y 1 + z 2 - 1, w 9 - y 2 + z 3 - 1]

def w529601 (m : ℕ) (x₀ : Fin 3 → ℤ) : Fin 4 → ℚ := ![(m : ℚ), x₀ 0, x₀ 1, x₀ 2]

def w703729 (c : Fin 3) (x x₀ : Fin 3 → ℤ) : Fin 2 ⊕ Fin 10 → ℤ :=
  Sum.elim (fun a => x (w406231 c a))
    ![x c, x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, x 0 + 1, x 1 + 1, x 2 + 1,
      x 0 - x₀ 0 + 1, x 1 - x₀ 1 + 1, x 2 - x₀ 2 + 1]

def w848665 : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ), w248526 x = m → x c ≠ 0 →
  ∃ v, w768047 (w951426 c) (w529601 m x₀) (fun l => (w703729 c x x₀ l : ℚ)) v

def w131430 : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ) (ρ : ℝ), 0 < m → 1 ≤ ρ → w248526 x = m →
  w013086 x = 1 → (∀ i, |x i| ≤ |x c|) → (∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) →
    ∀ v, w768047 (w951426 c) (w529601 m x₀) (fun l => (w703729 c x x₀ l : ℚ)) v →
      ∃ (I : Fin 2 → Fin 2 ⊕ Fin 10) (b : Nat.Primes → Fin 2 → Fin 2 ⊕ Fin 10),
        w015344 (fun l => (w703729 c x x₀ l : ℚ)) v I ≠ 0 ∧
        (∀ q, w015344 (fun l => (w703729 c x x₀ l : ℚ)) v (b q) ≠ 0) ∧
        Real.log m / 2 - 2 * Real.log ρ - 1 ≤ w410184 (w529601 m x₀) (fun l => (w703729 c x x₀ l : ℚ)) v I b

def w803162 : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ)
  (y : Fin (2 + 10) → ℤ), ¬ w254265 (w542244 (w951426 c) (w529601 m x₀) H) y

def w184640 : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ), H ≠ 0 →
  ringKrullDim (MvPolynomial (Fin (2 + 10)) ℚ ⧸ Ideal.span (w542244 (w951426 c) (w529601 m x₀) H)) ≤ 1

def w749068 (δ : ℝ) : ℕ := ⌈40 / min δ (1 / 4)⌉₊ + 40

def w751584 (G : ℕ → ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.exp ((4 + 4 * G (w749068 δ + 1)) / min δ (1 / 4))⌉₊ +
    ⌈((6 * G (G (w749068 δ) + w749068 δ) + 6 : ℕ) : ℝ) ^ (2 / δ)⌉₊

def w644115 : Prop := ∀ G : ℕ → ℕ, w767388 G → w054166 G → w798334 G → w083737 → w848665 →
  w131430 → w803162 → w184640 → w501943 (w751584 G)

def w345362 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ, ⌈w975456 (w751584 G) (1 / (n + 1))⌉₊ ≤ G' n

def w116763 : Prop := ∀ K K' : ℕ → ℕ, (∀ n, K n ≤ K' n) → w652078 K → w652078 K'

def w083554 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w054166 G → w798334 G → w652078 G'

theorem w907602 (divisors : Pair.w878810) (w497879 : w844568) (w850483 : w263225)
    (w373776 : w504794) (count : w083737) (vertical : w848665) (score : w131430)
    (w265778 : w803162) (w815428 : w184640) (w312980 : w644115) (le : w345362)
    (mono : w116763) : w083554 := fun G G' lift fibre w482450 =>
  mono _ G' (le G G' lift) (w231030 divisors w497879 (w751584 G)
    (w312980 G lift.1 fibre w482450 count vertical score w265778 w815428) w850483 w373776)

end w439130.w979832.w993584
