module
public import P.M81492

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w270500
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def w938855 : v973332 (w949607 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def w687699 : v129527 K (w949607 (m + 1)) := X (w938855 m) ^ p ^ m - X (w370381 (m + 1))

theorem w580978 : ((p ^ m : ℕ) : ℝ) * w269440 p (w938855 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : w269440 p (w938855 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem w321103 : w269440 p (w370381 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : w269440 p (w370381 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem w246321 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (w911673 : ω 6 = 1) : w687699 p K m ∈ w548977 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := w236240 (p := p) (K := K) (ω := ω) (w938855 m) (p ^ m)
    rwa [show ω (w938855 m).1.1 = 1 from h4, one_mul, w580978] at this
  · have := w236240 (p := p) (K := K) (ω := ω) (w370381 (m + 1)) 1
    rwa [show ω (w370381 (m + 1)).1.1 = 1 from w911673, w321103, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem w614122 {ω : Fin 7 → ℝ} (w911673 : ω 6 = 1) (k : ℕ) :
    (X (w370381 (m + 1)) ^ k : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K ω k := by
  have := w236240 (p := p) (K := K) (ω := ω) (w370381 (m + 1)) k
  rwa [show ω (w370381 (m + 1)).1.1 = 1 from w911673, w321103, mul_one, mul_one] at this

theorem w128763 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : v973332 dep) (h : w.1.2 = 0) :
    v159054 dep K (w664217 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (w317477 p dep K w.1.1).coeff w.1.2 = X w := by rw [← w695311 (K := K), w323136]
  rw [v159054, w695311, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, w300491.map, WittVector.map_coeff, w657135]

theorem w186520 [CharP K p] (z : Fin 3 → ℤ) : v159054 _ K (w664217 p K (sig v e z)) (w687699 p K m) = w687699 p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : v159054 _ K (w664217 p K (sig v e z)) (X (w938855 m)) = C (z 1 : K) + X (w938855 m) := w128763 (sig v e z) _ rfl
  have w911673 : v159054 _ K (w664217 p K (sig v e z)) (X (w370381 (m + 1))) = C (z 1 : K) + X (w370381 (m + 1)) :=
    w128763 (sig v e z) _ rfl
  rw [w687699, map_sub, map_pow, h4, w911673, add_pow_char_pow, ← map_pow, hz]
  ring

theorem w193594 [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    w687699 p K m ^ i ∈ w084218 _ K (w664217 p K (sig v e z)) (w502878 v122109) θ := by
  show v159054 _ K (w664217 p K (sig v e z)) (w687699 p K m ^ i) ∈ w518310 p _ K (w502878 v122109) θ
  rw [map_pow, w186520]
  have h := w246321 (p := p) (K := K) (m := m) (ω := w502878 v122109) (by simp [w502878, v122109]) (by simp [w502878, v122109])
  exact w778541 (w215250 (w595802 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : v129527 K (w949607 (m + 1))}
    (hB : X (w938855 m) ^ (p ^ m * k) * B ∈ w722469 p _ K N) :
    X (w938855 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, w084218 _ K (w664217 p K (sig v e z)) (w502878 v122109) θ) ⊓ w722469 p _ K N) ⊔
      (w518310 p _ K (w502878 {6}) g ⊓ w722469 p _ K N) := by
  have hB' : B ∈ w240864 p _ K 1 (N - k) := by
    have := w309182 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, w580978, one_mul] at this
  have hx : (X (w938855 m) ^ p ^ m : v129527 K (w949607 (m + 1))) = w687699 p K m + X (w370381 (m + 1)) := by rw [w687699, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : w687699 p K m ^ i * X (w370381 (m + 1)) ^ (k - i) * B ∈ w722469 p _ K N := by
    have h := w256183 (w595802 (w246321 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (w614122 rfl (k - i))
    convert w888703 (w123060 h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact w270185 (w014659 _) (w193594 v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (w687699 p K m ^ i), mul_assoc]
    refine w451970 (w014659 _) (w778541 (w215250 (w614122 (by simp [w502878]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem w493041 : w957165 K m v (X (v514491 m)) = X (w938855 m) := rename_X _ _

theorem w342588 {A : v129527 K (w158898 3 (m + 1))} {s : ℝ} (hA : A ∈ w755000 p K m s) :
    X (w938855 m) ^ (p ^ m * ⌊s⌋₊) ∣ w957165 K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← w493041 v, ← map_pow]
  refine map_dvd _ (w524617 fun a ha => ?_)
  have h1 : s ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end w357961.w560388.w846893.w270500
