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
  have h4 : w949607 (m + 1) 4 = m + 1 := by simp [w949607]
  rw [w269440, show (w938855 m).1 = (4, 0) from rfl, h4]
  push_cast
  field_simp
  ring

theorem w321103 : w269440 p (w370381 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w269440, show (w370381 (m + 1)).1 = (6, 0) from rfl, show w949607 (m + 1) 6 = 1 by simp [w949607]]
  simp [hp]

theorem w246321 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (w911673 : ω 6 = 1) : w687699 p K m ∈ w548977 p _ K ω 1 := by
  have hu := w236240 (p := p) (K := K) (ω := ω) (w938855 m) (p ^ m)
  have ho := w236240 (p := p) (K := K) (ω := ω) (w370381 (m + 1)) 1
  rw [show (w938855 m).1.1 = 4 from rfl, h4, one_mul, w580978] at hu
  rw [show (w370381 (m + 1)).1.1 = 6 from rfl, w911673, w321103, pow_one] at ho
  norm_num at ho
  exact sub_mem hu ho

theorem w614122 {ω : Fin 7 → ℝ} (w911673 : ω 6 = 1) (k : ℕ) :
    (X (w370381 (m + 1)) ^ k : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K ω k := by
  have h := w236240 (p := p) (K := K) (ω := ω) (w370381 (m + 1)) k
  rwa [show (w370381 (m + 1)).1.1 = 6 from rfl, w911673, w321103, mul_one, mul_one] at h

theorem w128763 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : v973332 dep) (h : w.1.2 = 0) :
    v159054 dep K (w664217 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hd : 0 < dep w.1.1 := h ▸ w.2
  have hw : w = ⟨(w.1.1, 0), hd⟩ := Subtype.ext (Prod.ext rfl h)
  rw [v159054, ev, aeval_X, Pi.add_apply, h, WittVector.add_coeff_zero, w300491.map, WittVector.map_coeff, w664217,
    ← WittVector.constantCoeff_apply, map_intCast, w317477, WittVector.coeff_mk]
  simp only [hd, ↓reduceDIte, ← hw]

theorem w186520 [CharP K p] (z : Fin 3 → ℤ) : v159054 _ K (w664217 p K (sig v e z)) (w687699 p K m) = w687699 p K m := by
  have hc : ((z 1 : K)) ^ p ^ m = z 1 := by
    rw [← iterateFrobenius_def (p := p), map_intCast]
  have w886459 : sig v e z (w938855 m).1.1 = z 1 := rfl
  have w215507 : sig v e z (w370381 (m + 1)).1.1 = z 1 := rfl
  rw [w687699, map_sub, map_pow, w128763 _ _ rfl, w128763 _ _ rfl, add_pow_char_pow, w886459, w215507,
    ← map_pow, hc]
  ring

theorem w193594 [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    w687699 p K m ^ i ∈ w084218 _ K (w664217 p K (sig v e z)) (w502878 v122109) θ := by
  have h : w687699 p K m ∈ w548977 p _ K (w502878 v122109) 1 := w246321 (by simp [w502878, v122109]) (by simp [w502878, v122109])
  rw [w084218, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, w186520]
  exact w778541 (w215250 (w595802 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : v129527 K (w949607 (m + 1))}
    (hB : X (w938855 m) ^ (p ^ m * k) * B ∈ w722469 p _ K N) :
    X (w938855 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, w084218 _ K (w664217 p K (sig v e z)) (w502878 v122109) θ) ⊓ w722469 p _ K N) ⊔
      (w518310 p _ K (w502878 {6}) g ⊓ w722469 p _ K N) := by
  have h1 : (1 : Fin 7 → ℝ) 4 = 1 := rfl
  have hB' : B ∈ w722469 p _ K (N - k) := by
    have h := w309182 hB
    have hu := w580978 (p := p) (m := m)
    convert h using 2
    rw [show (w938855 m).1.1 = 4 from rfl, h1]
    push_cast at hu ⊢
    linear_combination (k : ℝ) * hu
  have hX : X (w938855 m) ^ (p ^ m) = w687699 p K m + X (w370381 (m + 1)) := by rw [w687699, sub_add_cancel]
  rw [pow_mul, hX, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show w687699 p K m ^ i * X (w370381 (m + 1)) ^ (k - i) * (k.choose i : v129527 K (w949607 (m + 1))) * B =
    k.choose i • (w687699 p K m ^ i * X (w370381 (m + 1)) ^ (k - i) * B) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : w687699 p K m ^ i * X (w370381 (m + 1)) ^ (k - i) * B ∈ w722469 p _ K N := by
    have h := w888703 (w123060 (w256183 (w595802 (w246321 (ω := 1) h1 rfl) i)
      (w614122 (p := p) (K := K) (m := m) rfl (k - i)))) hB'
    convert h using 2
    rw [Nat.cast_sub hik]
    ring
  rcases lt_or_ge θ i with hθ | hθ
  · refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hT⟩
    rw [mul_assoc]
    exact w270185 (w014659 v122109) (w193594 v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hT⟩
    have hg : g < ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]
      linarith
    have h := w451970 (w014659 {6})
      (w778541 (w215250 (w614122 (p := p) (K := K) (m := m) (by simp [w502878]) (k - i))) hg)
      (w687699 p K m ^ i * B)
    rwa [show X (w370381 (m + 1)) ^ (k - i) * (w687699 p K m ^ i * B) =
      w687699 p K m ^ i * X (w370381 (m + 1)) ^ (k - i) * B by ring] at h

omit [Fact p.Prime] in
theorem w493041 : w957165 K m v (X (v514491 m)) = X (w938855 m) := by
  rw [w957165, rename_X]
  rfl

theorem w342588 {A : v129527 K (w158898 3 (m + 1))} {s : ℝ} (hA : A ∈ w755000 p K m s) :
    X (w938855 m) ^ (p ^ m * ⌊s⌋₊) ∣ w957165 K m v A := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by have := (Fact.out : p.Prime).pos; positivity
  have hA' : X (v514491 m) ^ (p ^ m * ⌊s⌋₊) ∣ A := by
    refine w524617 fun a ha => ?_
    have h1 : s * (p : ℝ) ^ m ≤ a (v514491 m) := (le_div_iff₀ hp).1 (hA ha)
    have h2 : ((p ^ m * ⌊s⌋₊ : ℕ) : ℝ) ≤ a (v514491 m) := by
      rcases le_or_gt 0 s with hs | hs
      · push_cast
        nlinarith [Nat.floor_le hs]
      · simp [Nat.floor_of_nonpos hs.le]
    exact_mod_cast h2
  simpa [w493041] using map_dvd (w957165 K m v) hA'

end w357961.w560388.w846893.w270500
