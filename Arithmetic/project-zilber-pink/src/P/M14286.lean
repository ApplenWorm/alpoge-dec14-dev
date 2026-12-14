import P.M36061
import P.M19245
set_option autoImplicit false
noncomputable section
namespace w299695.Le
theorem v099498 {j R : ℕ} {α β : Type} [Fintype α] [Fintype β] (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (Module.finrank ℚ (Matrix α β ℚ)) :=
  (h.mul h').v558824 (by rw [Module.finrank_matrix, Module.finrank_self, mul_one])
end w299695.Le
namespace w228282
open w299695
def w218171 (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j R c ∧ w661183 c f
namespace w218171
variable {j k R a : ℕ} {f h : ℕ → ℕ}
theorem const (x : Le j R a) : w218171 j R fun _ => a := ⟨a, x, w661183.const a⟩
theorem v011996 : w218171 j R fun x => x := ⟨1, Le.v952775, w661183.v011996⟩
theorem mul (x : w218171 j R f) (y : w218171 j R h) : w218171 (j + 1) R fun N => f N * h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, a.add c, b.mul d⟩
theorem add (x : w218171 j R f) (y : w218171 j R h) : w218171 (j + 2) R fun N => f N + h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, (a.add c).add Le.v952775, b.add d⟩
theorem pow (x : w218171 j R f) (y : Le j R a) : w218171 (j + 1) R fun N => f N ^ a :=
  let ⟨_, b, c⟩ := x; ⟨_, b.mul y, c.pow a⟩
theorem v651521 (hR : w524132 R) (x : w218171 99 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ N, f N ≤ (N + 2) ^ c :=
  let ⟨c, a, b⟩ := x; ⟨c, v791119 hR a, b⟩
theorem v029958 (hR : w524132 R) (x : w218171 98 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, a, h⟩ := x
  refine ⟨2 * c, v791119 hR (Le.mul Le.v952775 a), fun X w214124 => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one w214124]) c
end w218171
end w228282
section
namespace w228282.w642562
open Matrix Complex NumberField
open w230523 (w221971 v407895 w142498 w011396 v099498 w062698 w385834 w750543 w971331 w755921 w470615 Dual)
def w551820 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → ∃ c : ℝ, c ≤ w299695.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g,
  w385834 E J θ → w971331 g E θ → g ≤ Fintype.card ι → w851393 (v510590 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ w851393 (v510590 E θ M P)) ∧ (∀ a, w011396 a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → w851393 (v510590 E θ N P) ∧
      w958879 (v510590 E θ N P) ≤ w958879 (v510590 E θ M P) + c * (w958879 (v510590 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |w958879 (v510590 E θ M (P + Q)) + w958879 (v510590 E θ M (P - Q)) - 2 * w958879 (v510590 E θ M P) - 2 * w958879 (v510590 E θ M Q)| ≤
        c * (w958879 (v510590 E θ M 0) + 1)
def w731722 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def w788421 : Prop := ∃ c : ℕ, c ≤ 5 ∧ ∀ (k : w870640) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
end w228282.w642562
end
section
namespace w228282.w205746
open Matrix Complex NumberField w228282.w642562
open w230523 (w221971 v407895 w142498 w011396 v099498 w062698 w385834 w704041 Std w971331 w755921 IsRat w277309 w343542 w707904 v721114)
def w362729 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : w870640) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), w385834 E J θ → 0 < N' → 1 ≤ η → 60 * R * w142498 E J w ≤ 1 →
  (∀ σ, w409063 k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), w109801 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → w851393 (v510590 E θ N ((t : ℝ) • w)) ∧ w958879 (v510590 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖w062698 E (v099498 N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * w062698 E (v099498 N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + w011396 (N' • a)) = 0
def w576543 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g
  (k : w870640) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), w385834 E J θ → w971331 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → w851393 (v510590 E θ M 0) → w958879 (v510590 E θ M 0) ≤ X →
  (∀ j, w851393 (v510590 E θ M (vᵀ j)) ∧ w958879 (v510590 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖v510590 E θ M P a‖) → w909457 E θ k v → v667774 v ((X + 2) ^ c)
def w189986 : Prop := ∀ r : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ (k : w870640) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, w810138.ex (z j) ∈ k ∧ w958879 ![1, w810138.ex (z j)] ≤ X) → v667774 (replicateRow Unit z) ((X + 2) ^ c)
def w062652 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ m c : ℕ, m ≤ w299695.E 2 R₀ ∧
  c ≤ w299695.E 2 R₀ ∧ ∀ (E : Matrix ι ι ℤ) J (X : ℝ), w704041 E J → Std E →
  0 ≤ X → v721114 (w707904 J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, v463352 E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ w277309 (w416749 (A l)) ∈ w707904 J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      w707904 J ⊆ Submodule.span ℚ (Set.range fun l => w277309 (w416749 (A l)))
def w299024 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : w870640) [NumberField k]
  (w : ι → ℝ) (N : ℕ), w385834 E J θ → 0 < N → (∀ σ, w409063 k σ → ∃ u b, w109801 E θ N σ u w b) → ∃ k' : w870640,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ w816339 k' (v510590 E θ N w)
def w199469 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card m ≤ R₀ → Fintype.card n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    w591806 U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ w821985 K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0
end w228282.w205746
end
section
namespace w228282.w205746
open Matrix Complex NumberField w810138
open w228282.w642562 (w870640 w958879 w851393 w022064 v510590 w902915 w886607 w110939 w460226 v019152 w975152 w966260 w243048)
open w810138.w645496 (w231743 v489348 v212767)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def w650328 (g M b : ℕ) : Prop := ∀ τ : w300491 g, v354052 (1 / N.v040221 g) τ → ∀ y,
  Real.exp (-(b * (1 + w893002 τ))) ≤ ‖v892529 M τ y‖ ∧ ‖v892529 M τ y‖ ≤ b
def w164232 (g M b : ℕ) : Prop := w299695.w767388 g M b ∧ w650328 g M b ∧ w580425.w161820 g M ∧ w580425.w161820 g (M ^ 2)
def w364694 : Prop := ∀ g M R₀, w299695.w767388 g M R₀ → ∃ e : ℕ, e ≤ w299695.E 15 R₀ ∧
  ∀ (τ : w300491 g) k η, v354052 (1 / N.v040221 g) τ → w231743 M k τ → v489348 M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |w040329 τ i j| ≤ P) ∧ w893002 τ ≤ P ∧ w230523.v721114 (w230523.w707904 (-w040329 τ)) P ∧ ∃ 𝔩, v212767 𝔩 τ ∧ w230523.v721114 (w645496.v512875 𝔩) P
def w371646 : Prop := ∀ g M, w580425.w161820 g M → w580425.w161820 g (M ^ 2) → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → M ≤ R₀ → ∃ C : ℕ, C ≤ w299695.E 3 R₀ ∧
  ∀ (τ : w300491 g) k, w231743 M k τ → ∃ k₁ : w870640, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : w228282.w772616 g r ℝ) k', k₁ ≤ k' →
    (∀ j, w816339 k' (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M (vᵀ j))) → w909457 (-J (Fin g) ℤ) (w645496.w309952 τ) k' v
def w833472 : Prop := ∀ g r m, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
  ∀ τ ∈ w499241 g, ∀ (v : w228282.w772616 g r ℝ) (ψ : Fin m → v460876 g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ v886128 (ψ l) ∈ w230523.w707904 (-w040329 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  w230523.w707904 (-w040329 τ) ⊆ Submodule.span ℚ (Set.range fun l => v886128 (ψ l)) →
  v667774 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (v886128 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : w228282.w772616 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ w591806 U ((X + 2) ^ c) ∧
    w381577 τ v (w733864 q v₀) U
def w155141 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
  ∀ (U : Submodule ℚ (w228282.w772616 g r ℚ)) (X : ℕ), w591806 U X → ∃ χ : Fin (r * r) → w599178 r ℤ,
  (∀ l, w280460 (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : w300491 r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    v667774 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : w599178 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ w591806 L ((Y + 2) ^ c) ∧ w838525 s U (w733864 q s₀) L
def w636869 : Prop := ∀ g r, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
  ∀ (𝔩 𝔢 : Submodule ℚ (v460876 g ℚ)) (U : Submodule ℚ (w228282.w772616 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : w228282.w772616 g r ℤ) (s₀ : w599178 r ℤ) (𝔥 : Lie (g + r)), w591806 𝔩 X → w591806 𝔢 X → w591806 U X → w591806 L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, v453658 1 (w733864 q v₀) (w733864 q' s₀) * A *
    (v453658 1 (w733864 q v₀) (w733864 q' s₀))⁻¹ = v602622 c a v S ∧ w238469 a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  w591806 𝔥.toSubmodule ((X + 2) ^ c)
def w429468 : Prop := ∀ g M b, w164232 g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ e : ℕ, e ≤ w299695.E 16 R₀ ∧
  ∀ (T : w300491 (g + r)) k (X : ℕ), w869835 (1 / N.v040221 g) T → w322564 M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : w228282.w772616 g r ℤ) (U : _), v212767 𝔩 (v918804 T) ∧ w230523.v721114 (w645496.v512875 𝔩) ((X + 2) ^ e) ∧
    w230523.v721114 (w230523.w707904 (-w040329 (v918804 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    w591806 U ((X + 2) ^ e) ∧ w381577 (v918804 T) (w340883 T) (w733864 q v₀) U
def w870040 : Prop := ∀ g M b, w164232 g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 17 R₀ ∧
  ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w642562.w703009 M T k y →
    ∃ N : ℕ, w117227 (w902915 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + w642562.ht y + 2) ^ c
end w228282.w205746
end
