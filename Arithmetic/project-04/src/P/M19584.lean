import P.M81620

noncomputable section

open Polynomial Finset Function Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace w439130.w811478

def v783589 (P : ∀ (L : Type) [Field L] (e n : ℕ) [NeZero n], w103285 L e n → AbsoluteValue L ℝ → Prop) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e n : ℕ) [NeZero n] (Z : w103285 L e n) (v : AbsoluteValue L ℝ),
    w733139 v → (∃ t : L, 1 < v t) → P L e n Z v

def w271827 : Prop := ∀ (g : ℂ[X]) (h : ℂ → ℝ≥0∞) (W : Set ℂ), 1 ≤ g.natDegree → Measurable h → MeasurableSet W →
  ∫⁻ w in W, ((g - C w).roots.map fun z => h z / ‖(derivative g).eval z‖ₑ ^ 2).sum ≤
    ∫⁻ z in (fun z => g.eval z) ⁻¹' W, h z

def w570817 (k : Type) [Field k] : Prop := ∀ (g : k[X]) (T w757149 : Finset k) (s r R : k → k), 2 ≤ g.natDegree →
  (∀ b ∈ T, g.eval b = b) → (∀ b ∈ T, r b ≠ 0 → (derivative g).eval b = 1) →
  (∀ z, R z = ∑ b ∈ T, (s b / (z - b) + r b / (z - b) ^ 2)) →
  (∀ w ∉ w757149, ((g - C w).roots.map fun z => R z / (derivative g).eval z ^ 2).sum = R w) → ∀ b ∈ T, s b = 0 ∧ r b = 0
def w708911 : Prop := w570817 ℂ
def v722125 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], w570817 k

def v878938 : Prop := v783589 fun L _ _ _ _ Z v => ∀ (z : L) (s : ℝ), 0 < s →
  (∀ y y', v (y - z) ≤ s → v (y' - z) ≤ s → v (Z.f.eval y - Z.f.eval y') ≤ v (y - y') * Z.w714743 v z s) ∧
  (∀ w, v (w - Z.f.eval z) ≤ Z.v513559 v z s →
    ((Z.f - C w).roots.filter fun y => v (y - z) ≤ s).card = Z.w113224 v z s + 1) ∧
  (∀ k, v ((taylor z Z.f).coeff (k + 1)) * s ^ k ≤ Z.w714743 v z s) ∧
  v ((taylor z Z.f).coeff (Z.w113224 v z s + 1)) * s ^ Z.w113224 v z s = Z.w714743 v z s ∧
  v ((derivative Z.f).eval z) = Z.w714743 v z 0

def w175802 : Prop := v783589 fun _ _ _ _ _ Z v => (∀ i, 1 ≤ Z.w714743 v (Z.x i) (v (Z.x i - Z.x (i + 1)))) ∧
  (∀ i, Z.w714743 v (Z.x i) (v (Z.x i - Z.x (i + 1))) = 1 → ∀ a, v (Z.x a - Z.x i) ≤ v (Z.x i - Z.x (i + 1))) ∧
  1 ≤ ∏ t, Z.w714743 v (Z.x t) (Z.o153732 v t) ∧
  ∀ a, v (Z.x a - Z.x 0) ≤ v (Z.x 0 - Z.x 1) * ∏ i, Z.w714743 v (Z.x i) (v (Z.x i - Z.x (i + 1)))

def w740555 : Prop := v783589 fun _ _ _ n _ Z v => (1 < v Z.v490912 ∨ ∃ w570589, Z.v887503 v w570589) ∧
  ∀ (b : ℕ → ZMod n) (s : ℕ → ℝ), (∀ k, 0 < s k ∧ Z.v513559 v (Z.x (b (k + 1))) (s (k + 1)) = s k ∧
    v (Z.x (b (k + 1) + 1) - Z.x (b k)) ≤ s k) → (1 < v Z.v490912 → ∃ k, s k < Z.o153732 v (b k)) ∧
    ∀ w570589, Z.v887503 v w570589 → w570589 (b 0) ≤ s 0 → ∀ ε > 0, ∃ k, |s k - w570589 (b k)| < ε

def v995985 : Prop := v783589 fun _ _ _ n _ Z v => ∀ w570589, Z.v887503 v w570589 →
  (∀ a b, v (Z.x a - Z.x b) ≤ w570589 a → w570589 b = w570589 a ∧ v (Z.x (a - 1) - Z.x (b - 1)) ≤ w570589 (a - 1)) ∧
  ∀ a₀ b₀, a₀ ≠ b₀ → v (Z.x a₀ - Z.x b₀) < w570589 a₀ → (∀ a j, w570589 a ≤ v (Z.x a - Z.c j)) ∧ ∃ m : ℕ, m ∣ n ∧ m < n ∧
    (∀ a b, v (Z.x a - Z.x b) < w570589 a ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧
    (∀ a b, a ≠ b → v (Z.x a - Z.x b) < w570589 a → v (Z.x a - Z.x b) = Z.o153732 v a) ∧
    ∀ a, v (Z.v490912 - 1) ≤ (Z.o153732 v a / w570589 a) ^ (n / m)

def Dual : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] (v : AbsoluteValue L ℝ)
  (B r : ι → L) (κ : ℝ), w733139 v → Injective B → ∑ p, r p = 0 → 0 ≤ κ →
    (v721114 v B r κ ↔ ∀ β, w601228 v B β → v (∑ p, r p * β p) ≤ κ)

def w855203 : Prop := v783589 fun L _ _ n _ Z v => ∀ r : ZMod n → L, ∑ a, r a = 0 → r ≠ 0 →
  ∃ M, 0 < M ∧ v721114 v Z.x r M ∧ ∃ a s, Z.Top v r M a s

def v883623 : Prop := v783589 fun L _ _ n _ Z v => ∀ (r : ZMod n → L) (M : ℝ) (a : ZMod n), 0 < M → v721114 v Z.x r M →
  (∀ s < Z.o153732 v a, ¬ Z.Top v r M a s) ∧
  (∀ t : L, t ≠ 0 → ¬ Z.Top v r M a (v t) → ∀ᶠ s in 𝓝 (v t), ¬ Z.Top v r M a s) ∧
  ∀ s (T : Finset L), Z.Top v r M a s → ∃ z, v (z - Z.x a) = s ∧ v108557 v Z.x z = s ∧
    v (v798554 Z.x r z) * s ^ 2 = M ∧ ∀ y ∈ T, s ≤ v (z - y)

def v581810 : Prop := v783589 fun L _ e n _ Z _ => ∀ r : ZMod n → L, ∑ p, Z.push r p = 0 ∧
  (∀ w, (∀ p, w ≠ Z.B p) → v798554 Z.B (Z.push r) w =
    ((Z.f - C w).roots.map fun z => v798554 Z.x r z / (derivative Z.f).eval z ^ 2).sum) ∧
  ∀ g β, Z.v732650 g β → g.degree < e → ∑ p, Z.w860102 r p * Z.ext g β p = 0

def Lift : Prop := v783589 fun _ _ _ _ _ Z v => ∀ z, (∀ p, Z.f.eval z ≠ Z.B p) →
  v108557 v Z.B (Z.f.eval z) ≤ v ((derivative Z.f).eval z) * v108557 v Z.x z ∧
  (v108557 v Z.B (Z.f.eval z) = v ((derivative Z.f).eval z) * v108557 v Z.x z →
    Z.v513559 v z (v108557 v Z.x z) = v108557 v Z.B (Z.f.eval z))

def w998960 : Prop := v783589 fun _ _ _ _ _ Z v => ∀ r M a s', Z.w623087 v r M → Z.Top v r M a s' →
  ∃ b s, Z.Top v r M b s ∧ Z.v513559 v (Z.x b) s = s' ∧ v (Z.x (b + 1) - Z.x a) ≤ s'
def w676137 : Prop := v783589 fun _ _ _ _ _ Z v => ∀ r M w570589, Z.w623087 v r M → Z.v887503 v w570589 → ∀ a, ¬ Z.Top v r M a (w570589 a)
def w098372 : Prop := v783589 fun _ _ _ _ _ Z v => ∀ r M w570589, Z.w623087 v r M → Z.v887503 v w570589 →
  (∀ a, ¬ Z.Top v r M a (w570589 a)) → ∀ a s, s < w570589 a → ¬ Z.Top v r M a s
def v124802 : Prop := v783589 fun _ _ _ _ _ Z v => ∀ r κ, ∑ a, r a = 0 → 0 ≤ κ → v721114 v Z.B (Z.w860102 r) κ →
  v721114 v Z.x r κ

def v379730 : Prop := ∀ (L μ ν : Type) [Field L] [Fintype μ] [Fintype ν] (v : AbsoluteValue L ℝ)
  (A : Matrix μ μ L) (A' : Matrix μ ν L) (Y : Matrix μ ν L) (Y' : Matrix ν ν L), IsNonarchimedean v →
  (∀ (y : μ → L) (κ : ℝ), 0 ≤ κ → (∀ j, v (Matrix.vecMul y A j) ≤ κ) → (∀ j, v (Matrix.vecMul y A' j) ≤ κ) →
    ∀ i, v (y i) ≤ κ) → A * Y + A' * Y' = 0 → (∀ i j, v (Y i j) ≤ 1) → (∀ i j, v (Y' i j) ≤ 1) →
  ∀ (P : Matrix ν μ L) (P' : Matrix ν ν L), v (P * Y + P' * Y').det ≤ v (Matrix.fromBlocks A A' P P').det

def v975391 : Prop := v783589 fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.v732650 (g i) (β i) ∧ (g i).degree < e ∧ w601228 v Z.B (Z.ext (g i) (β i))) →
  v (Matrix.of fun i j => (g i).eval (Z.c j)).det * v Z.v490912 ≤ v (Z.v490912 - 1) * ∏ j, Z.w305471 v j

def w194860 : Prop := v783589 fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.v732650 (g i) (β i) ∧ v ((g i).coeff (e + 1)) ≤ v Z.f.leadingCoeff ∧ w601228 v Z.B (Z.ext (g i) (β i))) →
  v (w994374 Z.f g) ≤ v (Z.v490912 - 1) * Z.bound v

def v374654 : Prop := ∀ (L : Type) [Field L] [CharZero L] (e n : ℕ) [NeZero n] (Z : w674267 L e n) (v : AbsoluteValue L ℝ)
  (g : Fin e → L[X]) (β : Fin e → ZMod n → L), w733139 v → Z.w355524 v →
  (∀ i, Z.v732650 (g i) (β i) ∧ (∀ k, v ((g i).coeff k) ≤ 1) ∧ ∀ a, v (β i a) ≤ 1) → v (w994374 Z.f g) ≤ v (Z.v490912 - 1)

def v028199 : Prop := ∀ u w : Multiset ℝ, u.card = w.card → (∀ y ∈ u, 0 < y) → (∀ y ∈ w, 0 < y) →
  (∀ τ, (w.filter (· ≤ τ)).card ≤ (u.filter (· ≤ τ)).card) → u.prod ≤ w.prod ∧ (u.prod = w.prod → u = w)

def w062611 : Prop := v783589 fun _ _ e n _ Z v => ∀ p ∈ w694849 e n,
  Z.bound v * v (Z.w429360 p.2) * Z.w464261 v p ≤ 1 ∧ (Z.bound v * v (Z.w429360 p.2) * Z.w464261 v p = 1 → Z.v970510 v p.2)

def v215992 : Prop := v783589 fun _ _ e n _ Z v => ∀ q W, Z.w877358 v q W → ∀ p ∈ w694849 e n,
  Z.size v W p ≤ q ∨ ∃ m : ℕ, Z.w140846 v q m ∧ ∀ a ∈ p.2, a + m ∉ p.2

def v821188 : Prop := v783589 fun _ _ e n _ Z v => ∀ q W S, Z.w877358 v q W → w748991 e n S →
  W ^ n * v (Z.v384309 S) ≤ q ^ n ∧ (∀ m, Z.w140846 v q m → W ^ n * v (Z.v384309 S) ≤ q ^ (n + 1)) ∧
  ∀ k, W ^ n * v (Z.v384309 S) * v (Z.x k) ≤ 1

def v262029 : Prop := v783589 fun _ _ e n _ Z v => ∀ q W k, Z.w877358 v q W → 1 < v (Z.x k) →
  ∃ p ∈ w694849 e n, Z.size v W p ≤ q ^ 2

def v703907 : Prop := v783589 fun _ _ e n _ Z v => ∀ q W S k, Z.w877358 v q W → w748991 e n S →
  (W ^ v668546 e n * v (Z.v054334 S)) ^ (v668546 e n + 1) * max 1 (v (Z.x k)) ≤ q ^ (v668546 e n * (v668546 e n + 1))

def w872244 : Prop := ∀ (e n : ℕ) [NeZero n], 2 ≤ e → e + 3 ≤ n → ∃ S, w748991 e n S

end w439130.w811478
