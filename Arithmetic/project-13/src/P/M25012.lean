import P.M74841
import Q.M31110
import Q.M15210

section

noncomputable section
namespace w439130.w966260.v052606
open MvPolynomial w548559 w357961.w560388.w846893

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def w403795 {S : Type} [CommRing S] (Φ : w560912 S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def w048226 : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : w560912 S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : w560912 (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ w403795 p Φ α γ m a) ∧
  (∀ γ a, w265716 Φ γ m a → w403795 p Φ α γ m a ∧ (a.coeff 0 = 0 → w403795 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, w403795 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def w738273 : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
    (c : Λ →+* W)
  (Ψ : w560912 W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i,
        eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def w568536 : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ]
    [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff
      (j + 1) +
    (eval₂ c (fun i => v463352.v159054 j (a i)) P).coeff (j + 1)

def w914589 : Prop := w738273 → w568536 p

def w970494 : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s) (Q : w632181 R s m),
  (∀ N, w821299 (w944057 p) N Q → w821299 (w944057 p) N (w537215 p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (w537215 p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
      eval₂ f v' (w537215 p R m e i₀ Q) =
    eval₂ f (fun v => ((v821038 p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else v821038 p 1 fun j => v' (v.1, j)) :
          WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def w234217 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (w944057 p) b else 0

def w647782 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def w317964 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * w234217 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w186662 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * w234217 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w448165 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * w234217 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * w234217 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w959609 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R),
      (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

end w439130.w966260.v052606

end

end

section

noncomputable section
open scoped ENNReal

namespace w439130.w966260.v052606.w186662

theorem v551194 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]

theorem w363076 {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← w548559.w109562, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [v551194, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]

theorem w424164 {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n

theorem w926763 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤
    2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]

theorem w451400 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * w234217 p (m := m) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => w944057 p v + w125640 p i v) b := by
  unfold w234217
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => w944057 p v + w125640 p i v) b =
        Finsupp.weight (w944057 p) b + Finsupp.weight (w125640 p i) b := by
      simp only [v551194, mul_add, Finset.sum_add_distrib]
    have w126279 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have w534459 : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have w869344 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have w869187 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have w800715 : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (w125640 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (w125640 p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (w125640 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (w125640 p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel w126279 w534459, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (w125640 p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (w125640 p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (w125640 p i) b := by
          rw [ENNReal.mul_inv_cancel w869344 w869187, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (w944057 p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (w125640 p i) b * x ^ Finsupp.weight (w944057 p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (w944057 p) b * x ^ Finsupp.weight (w125640 p i) b) := by ring
  · simp

theorem w964047 (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => w944057 p v + w125640 p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (w944057 p) b := by
  rw [w363076, w363076]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (w944057 p v + w125640 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ w944057 p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : w125640 p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : w944057 p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := w548559.w604346 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) +
          p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have w167635 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 w167635]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with w730890
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [w424164 i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [w424164 i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have w728137 := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at w728137
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (w926763 (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1),
        (1 - x ^ (w944057 p v + w125640 p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w944057 p v + w125640 p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w944057 p v + w125640 p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w944057 p v + w125640 p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ w944057 p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact w728137)
    _ = _ := by ring

end w439130.w966260.v052606.w186662

open w439130.w966260.v052606.w186662 in
theorem w439130.w966260.v052606.w622753 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.v052606.w186662 p := by
  intro p _
  unfold w439130.w966260.v052606.w186662
  intro s l x hp _ hx1 hx i y
  have h1 := w451400 p (l := l) (y := y) hx1.le hx i
  have h2 := w964047 p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : w439130.w966260.v052606.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (w439130.w966260.v052606.w944057 p) b := by
    simp [w439130.w966260.v052606.w234217]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2

end

end

section

noncomputable section
open scoped ENNReal

namespace w439130.w966260.v052606.w364115

def v655071 {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a

theorem w588255 {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ v655071 A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, v655071]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp

theorem w342270 {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = v655071 A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, v655071,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp

theorem w023111 {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a,
    (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp

theorem w079300 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn

theorem w799970 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem w531193 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [w799970 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), w079300,
    ENNReal.one_sub_inv_two, inv_inv]
  ring

theorem w554269 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have w157548 : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ,
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [w157548]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := w531193 0
        simpa using this

theorem w560068 (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i,
        g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, w560068 g s, pow_succ]
    try ring

theorem w588770 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr

theorem w744380 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr

theorem w708091 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

theorem w596321 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t),
      w708091,
    one_mul]

theorem w939882 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [w596321 a k j, w596321 b j k, add_comm k j]
  gcongr

theorem w087790 {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [w596321 a k j, w596321 b j k, add_comm k j] at h
  have h2 := w588770 h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, w708091, mul_one, mul_one] at h2
  exact_mod_cast h2

theorem w812810 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, w708091, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _

theorem w890639 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _

theorem w935563 {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (w307765 : Q ≠ 0) (w717004 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞))
    (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w =>
        w744380 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := w588770 h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel w307765 w717004, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)

end w439130.w966260.v052606.w364115

end

end

section

noncomputable section
namespace w439130.w966260.v052606

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem w622491 (hN : w647782 p) (hU : w317964 p) (hL : w186662 p) :
    w448165 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, w713276, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, w713276, htop, fun i y =>
      ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

end w439130.w966260.v052606

end

end
