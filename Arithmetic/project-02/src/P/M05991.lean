import P.M94421

namespace w439130.v240138.w478512
open w285463 w285463.v861911
namespace w210421
variable {K L : Type} [Field K] [Field L] [Algebra K L] {O : ValuationSubring L} {x y : L} {c d : K}

def R (O : ValuationSubring L) (x : L) (c : K) : Prop := O.valuation (x - algebraMap K L c) < 1

theorem v159485 (hO : Over K O) (c : K) : O.valuation (algebraMap K L c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)

theorem w595864 (hO : Over K O) (c0 : c ≠ 0) : O.valuation (algebraMap K L c) = 1 := by
  have := v159485 hO c⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0))] at this
  exact le_antisymm (v159485 hO c) this

theorem R.le (hO : Over K O) (h : R O x c) : O.valuation x ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (v159485 hO c)
  rwa [sub_add_cancel] at this

theorem R.eq (hO : Over K O) (h : R O x c) (c0 : c ≠ 0) : O.valuation x = 1 := by
  have := O.valuation.map_add_eq_of_lt_right (lt_of_lt_of_eq h (w595864 hO c0).symm)
  rwa [sub_add_cancel, w595864 hO c0] at this

theorem R.const (c : K) : R O (algebraMap K L c) c := by simp [R]

theorem R.add (h : R O x c) (h' : R O y d) : R O (x + y) (c + d) := by
  have := O.valuation.map_add_lt h h'
  rwa [R, map_add, add_sub_add_comm]

theorem R.mul (hO : Over K O) (h : R O x c) (h' : R O y d) : R O (x * y) (c * d) := by
  have e : x * y - algebraMap K L (c * d) =
      x * (y - algebraMap K L d) + algebraMap K L d * (x - algebraMap K L c) := by rw [map_mul]; ring
  rw [R, e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' (h.le hO)).trans_lt h'
  · exact (mul_le_of_le_one_left' (v159485 hO d)).trans_lt h

theorem R.pow (hO : Over K O) (h : R O x c) (n : ℕ) : R O (x ^ n) (c ^ n) := by
  induction n with
  | zero => simp [R]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hO h

theorem R.v633342 (hO : Over K O) (h : R O x c) (h' : R O x d) : c = d := by
  by_contra ne
  have := O.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, w595864 hO (sub_ne_zero.2 ne)] at this
  exact lt_irrefl _ this

theorem R.v308409 (hO : Over K O) (h : R O x c) (c0 : c ≠ 0) : R O x⁻¹ c⁻¹ := by
  have v := h.eq hO c0
  have x0 : x ≠ 0 := fun z => by simp [z] at v
  have c1 : algebraMap K L c ≠ 0 := (map_ne_zero _).2 c0
  have e : x⁻¹ - algebraMap K L c⁻¹ = -(x - algebraMap K L c) / (x * algebraMap K L c) := by
    rw [map_inv₀]; field_simp; ring
  rwa [R, e, map_div₀, map_mul, v, w595864 hO c0, mul_one, div_one, Valuation.map_neg]

theorem v386819 (hO : O ∈ w683356 K L) {β : ℕ+ → Set K} (hβ : w862952 β) : w862952 fun N => {x | ∃ c ∈ β N, R O x c} where
  mono := fun M N _ ⟨c, m, r⟩ => ⟨c, hβ.mono M N m, r⟩
  mul := fun M N _ ⟨c, m, r⟩ _ ⟨d, m', r'⟩ => ⟨_, hβ.mul M N c m d m', r.mul hO.1 r'⟩
  add := fun M N _ ⟨c, m, r⟩ _ ⟨d, m', r'⟩ => ⟨_, hβ.add M N c m d m', r.add r'⟩
  inv := fun N => ⟨_, hβ.inv N, by simp [R]⟩
  total := fun x => by
    have z : (0 : K) ∈ β 1 := by simpa using hβ.total 0
    by_cases m : x ∈ O
    · obtain ⟨c, r⟩ := hO.2 x m
      by_cases c0 : c = 0
      · exact .inl ⟨c, c0 ▸ z, r⟩
      · exact (hβ.total c).imp (fun m => ⟨c, m, r⟩) fun m => ⟨_, m, R.v308409 hO.1 r c0⟩
    · refine .inr ⟨0, z, ?_⟩
      rw [R, map_zero, sub_zero, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 fun c => m ((O.valuation_le_one_iff _).1 c))

variable {n₁ n₂ n₃ n₄ k k' : ℕ} {A : Fin n₁ → L} {B : Fin n₂ → L} {A' : Fin n₃ → L} {B' : Fin n₄ → L}

theorem v563462 {b : Set L} {μ ν μ' ν' : L} (h : Le b k k' 1 A B A' B') (m : μ ≠ 0) (n : ν' ≠ 0) :
    Le b k k' (ν ^ k' * μ' ^ k / (μ ^ k' * ν' ^ k)) (fun i => μ * A i) (fun i => ν * B i) (fun i => μ' * A' i)
      fun i => ν' * B' i := by
  obtain ⟨j, i', H⟩ := h
  refine ⟨j, i', fun i j' => ?_⟩
  obtain ⟨G, hG, e⟩ := H i j'
  refine ⟨G, hG, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (pow_ne_zero _ m) (pow_ne_zero _ n))]
  simp only [mul_pow]
  linear_combination ν ^ k' * μ' ^ k * μ ^ k' * ν' ^ k * e

theorem v509008 {ρ : L} (h : Le O k k' ρ A B A' B') {i j'} (hA : O.valuation (A i) = 1) (hB' : O.valuation (B' j') = 1)
    (hB : ∀ j, O.valuation (B j) ≤ 1) (hA' : ∀ j, O.valuation (A' j) ≤ 1) : O.valuation ρ ≤ 1 := by
  obtain ⟨j, i', H⟩ := h
  obtain ⟨G, hG, e⟩ := H i j'
  have := congrArg O.valuation e
  simp only [map_mul, map_pow, hA, hB', one_pow, mul_one] at this
  rw [this]
  exact mul_le_one' ((O.valuation_le_one_iff _).2 hG) (mul_le_one' (pow_le_one' (hB j) _) (pow_le_one' (hA' i') _))

theorem v833945 (hO : Over K O) {a : Fin n₁ → K} (h : w781595 O A a) : ∃ μ ≠ 0, (∀ i, R O (μ * A i) (a i)) ∧
    ∃ i, O.valuation (μ * A i) = 1 := by
  obtain ⟨a0, μ, H⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
  have v := R.eq hO (H i) hi
  exact ⟨μ, fun z => by simp [z] at v, H, i, v⟩

end w210421
open w210421

theorem w668973 (_h : w974520) : w832689 := by
  intro K L _ _ _ n₁ n₂ n₃ n₄ k k' N A B A' B' a b a' b' O hO ha hb ha' hb' l₁ l₂ H
  have o : Over K O := hO.1
  obtain ⟨μ, w310890, w425014, _, w026888⟩ := v833945 o ha
  obtain ⟨ν, w095620, w744003, _, ub⟩ := v833945 o hb
  obtain ⟨μ', w403419, ra', _, w387798⟩ := v833945 o ha'
  obtain ⟨ν', w821480, rb', _, ub'⟩ := v833945 o hb'
  have v₁ := v509008 (v563462 (ν := ν) (μ' := μ') l₁ w310890 w821480) w026888 ub' (fun j => (w744003 j).le o) fun j => (ra' j).le o
  have v₂ := v509008 (v563462 (ν := ν') (μ' := μ) l₂ w403419 w095620) w387798 ub (fun j => (rb' j).le o) fun j => (w425014 j).le o
  obtain ⟨l, w072722⟩ := hO.2 _ ((O.valuation_le_one_iff _).1 v₁)
  refine ⟨l, fun z => ?_, fun β hβ => ?_⟩
  · rw [z, map_zero, sub_zero] at w072722
    have := (mul_le_of_le_one_left' v₂).trans_lt w072722
    rw [← map_mul, show ν' ^ k * μ ^ k' / (μ' ^ k * ν ^ k') * (ν ^ k' * μ' ^ k / (μ ^ k' * ν' ^ k)) = 1 by
      field_simp, map_one] at this
    exact lt_irrefl _ this
  obtain ⟨j, i', e⟩ := v563462 (ν := ν) (μ' := μ') (H _ (v386819 hO hβ)) w310890 w821480
  refine ⟨j, i', fun i j' => ?_⟩
  obtain ⟨G, ⟨c, m, r⟩, e⟩ := e i j'
  have r₁ := R.mul o w072722 (((w425014 i).pow o k').mul o ((rb' j').pow o k))
  rw [e] at r₁
  exact ⟨c, m, r₁.v633342 o (r.mul o (((w744003 j).pow o k').mul o ((ra' i').pow o k)))⟩

end w439130.v240138.w478512
