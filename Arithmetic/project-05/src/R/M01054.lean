import Mathlib
import R.M70167
import R.M13793

namespace w947660

open IsLocalRing

noncomputable def w747735 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) : Derivation k R R :=
  ∑ i, x i • D i

private theorem w562978 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} (s : Finset ι) (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    (∑ i ∈ s, x i • D i) a = ∑ i ∈ s, x i * D i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply,
        Derivation.smul_apply, smul_eq_mul, ih]

theorem w844959 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    w747735 k x D a = ∑ i, x i * D i a := by
  show (∑ i, x i • D i) a = ∑ i, x i * D i a
  exact w562978 k Finset.univ x D a

theorem w868017 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    w747735 k x D a ∈ Ideal.span (Set.range x) := by
  rw [w844959]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem w497059 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (j : ι) :
    w747735 k x D (x j) = x j := by
  rw [w844959]
  simp [hD]

private theorem w758775 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {f : R}
    (hf : f ∈ Ideal.span (Set.range x)) :
    w747735 k x D f - f ∈ Ideal.span (Set.range x) ^ 2 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      rw [w497059 k x D hD j, sub_self]
      exact Submodule.zero_mem _
  | zero =>
      rw [map_zero, sub_zero]
      exact Submodule.zero_mem _
  | add a b _ _ iha ihb =>
      have key : w747735 k x D (a + b) - (a + b)
          = (w747735 k x D a - a) + (w747735 k x D b - b) := by
        rw [map_add]; ring
      rw [key]
      exact Submodule.add_mem _ iha ihb
  | smul c a ha iha =>
      have key : w747735 k x D (c • a) - c • a
          = c * (w747735 k x D a - a) + a * w747735 k x D c := by
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [key]
      refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ iha) ?_
      have h2 := Ideal.mul_mem_mul ha (w868017 k x D c)
      rwa [← pow_two] at h2

private theorem w317906 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) :
    ∀ f : R, f ∈ Ideal.span (Set.range x) ^ r →
      w747735 k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  induction r with
  | zero =>
      intro f _
      have h := w868017 k x D f
      simpa using h
  | succ r ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        have w148147 := w758775 k x D hD hb
        have w686179 := ih a ha
        have h1 : a * (w747735 k x D b - b) ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have h := Ideal.mul_mem_mul ha w148147
          rwa [← pow_add] at h
        have h2 : (w747735 k x D a - (r : R) * a) * b
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have hb1 : b ∈ Ideal.span (Set.range x) ^ 1 := by rwa [pow_one]
          have h := Ideal.mul_mem_mul w686179 hb1
          have e : r + 1 + 1 = r + 2 := by omega
          rw [← pow_add, e] at h
          exact h
        have key : w747735 k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            = a * (w747735 k x D b - b) + (w747735 k x D a - (r : R) * a) * b := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
        have hres : w747735 k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          rw [key]
          exact Submodule.add_mem _ h1 h2
        exact hres
      · intro y z hy hz
        have key : w747735 k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            = (w747735 k x D y - ((r + 1 : ℕ) : R) * y)
              + (w747735 k x D z - ((r + 1 : ℕ) : R) * z) := by
          rw [map_add]; ring
        have hres : w747735 k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            ∈ Ideal.span (Set.range x) ^ (r + 1 + 1) := by
          rw [key]
          exact Submodule.add_mem _ hy hz
        exact hres

theorem w316068 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) {f : R}
    (hf : f ∈ Ideal.span (Set.range x) ^ r) :
    w747735 k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) :=
  w317906 k x D hD r f hf

theorem w824035 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {f : R} (hf : f ∈ Ideal.span (Set.range x) ^ r)
    (w641150 : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ r) :
    f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  have hgen : ∀ i, x i * D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    intro i
    have hx1 : x i ∈ Ideal.span (Set.range x) ^ 1 := by
      rw [pow_one]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h := Ideal.mul_mem_mul hx1 (w641150 i)
    rw [← pow_add, Nat.add_comm 1 r] at h
    exact h
  have h1 : w747735 k x D f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    rw [w844959]
    exact Ideal.sum_mem _ fun i _ => hgen i
  have h2 := w316068 k x D hD r hf
  have h3 : (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    have h := Submodule.sub_mem _ h1 h2
    simpa using h
  obtain ⟨u, hu⟩ := hr
  have key : (↑u⁻¹ : R) * ((r : R) * f) = f := by
    rw [← hu, ← mul_assoc, u.inv_mul, one_mul]
  rw [← key]
  exact Ideal.mul_mem_left _ _ h3

theorem w317166 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {I : Ideal R} (h1 : I ≤ Ideal.span (Set.range x) ^ r)
    (h2 : ¬ I ≤ Ideal.span (Set.range x) ^ (r + 1)) :
    ¬ w516337 k I ≤ Ideal.span (Set.range x) ^ r := by
  intro h
  apply h2
  intro f hf
  exact w824035 k x D hD hr (h1 hf)
    (fun i => h (w441353 k I (D i) hf))

theorem w187084 (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : R) := by
  have w143865 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((n : ℕ) : R) = algebraMap ℚ R ((n : ℕ) : ℚ) := (map_natCast (algebraMap ℚ R) n).symm
  refine ⟨⟨((n : ℕ) : R), algebraMap ℚ R ((n : ℚ)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [h, ← map_mul, mul_inv_cancel₀ w143865, map_one]
  · rw [h, ← map_mul, inv_mul_cancel₀ w143865, map_one]

private theorem w780515 (n : ℕ) (a : ℕ∞) (h1 : (n : ℕ∞) ≤ a)
    (h2 : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ a) : a = (n : ℕ∞) := by
  rcases eq_top_or_lt_top a with rfl | hlt
  · exact absurd le_top h2
  · lift a to ℕ using hlt.ne
    have hn : n ≤ a := by exact_mod_cast h1
    have hn2 : ¬ (n + 1 ≤ a) := by
      intro hc
      exact h2 (by exact_mod_cast hc)
    have ha : a = n := by omega
    exact_mod_cast ha

theorem w116360 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : w770989 I = (r : ℕ∞)) :
    w770989 (w516337 k I) = ((r - 1 : ℕ) : ℕ∞) := by
  have w988636 : I ≤ IsLocalRing.maximalIdeal R ^ r := (w620079 I r).mp hI.ge
  have w352170 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
    intro hc
    have h := (w620079 I (r + 1)).mpr hc
    rw [hI] at h
    have h' : r + 1 ≤ r := by exact_mod_cast h
    omega
  have w603954 : IsUnit ((r : ℕ) : R) := hunit r hr
  have hnot : ¬ w516337 k I ≤ Ideal.span (Set.range x) ^ r :=
    w317166 k x D hD w603954 (by rw [hx]; exact w988636) (by rw [hx]; exact w352170)
  have hle : w516337 k I ≤ IsLocalRing.maximalIdeal R ^ (r - 1) :=
    w768549 k w988636
  have h1 : ((r - 1 : ℕ) : ℕ∞) ≤ w770989 (w516337 k I) :=
    (w620079 _ (r - 1)).mpr hle
  have h2 : ¬ (((r - 1) + 1 : ℕ) : ℕ∞) ≤ w770989 (w516337 k I) := by
    intro hc
    have h := (w620079 _ ((r - 1) + 1)).mp hc
    apply hnot
    rw [hx]
    have w227885 : (r - 1) + 1 = r := by omega
    rwa [w227885] at h
  exact w780515 (r - 1) _ h1 h2

theorem w643612 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hI : w770989 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    w770989 (w307510 k j I) = ((r - j : ℕ) : ℕ∞) := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [w677239, Nat.sub_zero]
      exact hI
  | succ j ih =>
      intro hj
      have hj' : j ≤ r := by omega
      have w405475 := ih hj'
      have h1 : 1 ≤ r - j := by omega
      have h := w116360 k x D hD hx hunit h1 w405475
      rw [w280806]
      have heq : r - j - 1 = r - (j + 1) := by omega
      rwa [heq] at h

theorem w302897 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : w770989 I = (r : ℕ∞)) :
    w770989 (w516337 k I) = ((r - 1 : ℕ) : ℕ∞) :=
  w116360 k x D hD hx (fun _ hn => w187084 R hn) hr hI

theorem w380240 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hI : w770989 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    w770989 (w307510 k j I) = ((r - j : ℕ) : ℕ∞) :=
  w643612 k x D hD hx (fun _ hn => w187084 R hn) hI hj

end w947660
