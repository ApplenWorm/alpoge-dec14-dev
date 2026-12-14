import Mathlib
import P.M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.G.w743394

open Matrix

def v376252 {κ S : Type} [Fintype S] (f : κ → S → ℤ) : Matrix κ κ ℤ :=
  fun p q => ∑ x, f p x * f q x

theorem w611804 {κ S : Type} [Fintype κ] [DecidableEq κ] [Fintype S] (f : κ → S → ℤ)
    (hf : LinearIndependent ℚ (fun p x => (f p x : ℚ))) : (v376252 f).det ≠ 0 := by
  intro h
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hu0
  have key : ∀ p, ∑ q, (∑ x, f p x * f q x) * u q = 0 := fun p => by
    simpa [v376252, mulVec, dotProduct] using congrFun hu p
  have hsq : ∑ x, (∑ p, u p * f p x) * (∑ p, u p * f p x) = 0 := by
    have e : ∑ x, (∑ p, u p * f p x) * (∑ p, u p * f p x) =
        ∑ p, u p * ∑ q, (∑ x, f p x * f q x) * u q := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e]
    simp [key]
  have hx : ∀ x, ∑ p, u p * f p x = 0 := fun x =>
    (Finset.sum_mul_self_eq_zero_iff _ _).mp hsq x (Finset.mem_univ x)
  have hli := Fintype.linearIndependent_iff.mp hf (fun p => (u p : ℚ)) (by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast hx x)
  funext p
  exact_mod_cast hli p

theorem w981565 {κ S : Type} [Fintype κ] [DecidableEq κ] [Fintype S] (f : κ → S → ℤ)
    (g : S → ℤ)
    (hg : (fun x => (g x : ℚ)) ∈ Submodule.span ℚ (Set.range (fun p x => (f p x : ℚ)))) :
    ∀ x, ∑ p, (v376252 f).cramer (fun p => ∑ y, f p y * g y) p * f p x = (v376252 f).det * g x := by
  set c := (v376252 f).cramer (fun p => ∑ y, f p y * g y) with w839225
  have hc := Matrix.mulVec_cramer (v376252 f) (fun p => ∑ y, f p y * g y)
  set r : S → ℤ := fun x => ∑ p, c p * f p x - (v376252 f).det * g x with w350856
  have w118788 : ∀ q, ∑ x, f q x * r x = 0 := by
    intro q
    have h1 := congrFun hc q
    simp only [mulVec, dotProduct, v376252, Pi.smul_apply, smul_eq_mul] at h1
    have e : ∑ x, f q x * r x = ∑ p, (∑ x, f q x * f p x) * c p - (v376252 f).det * ∑ y, f q y * g y := by
      simp only [w350856, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
        ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        ring
    rw [e, h1, sub_self]
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hg
  have hr : ∀ x, (r x : ℚ) = ∑ p, ((c p : ℚ) - (v376252 f).det * γ p) * f p x := by
    intro x
    have := congrFun hγ x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [w350856, sub_mul, Finset.sum_sub_distrib]
    push_cast
    rw [← this, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hsq : ∑ x, (r x : ℚ) * r x = 0 := by
    calc ∑ x, (r x : ℚ) * r x
        = ∑ x, (∑ p, ((c p : ℚ) - (v376252 f).det * γ p) * f p x) * r x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hr x]
      _ = ∑ p, ((c p : ℚ) - (v376252 f).det * γ p) * ((∑ x, f p x * r x : ℤ) : ℚ) := by
          push_cast
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = 0 := by simp [w118788]
  intro x
  have h0 := (Finset.sum_mul_self_eq_zero_iff _ _).mp hsq x (Finset.mem_univ x)
  have w918091 : r x = 0 := by exact_mod_cast h0
  simp only [w350856] at w918091
  linarith

end w733392.G.w743394

namespace w733392.G.w743394

open Matrix

theorem w429600 {ι : Type} (v : ι →₀ ℤ) (x : ι) : |v x| ≤ (w733392.G.w316691 v : ℤ) := by
  classical
  unfold w733392.G.w316691
  push_cast
  by_cases hx : x ∈ v.support
  · have := Finset.single_le_sum (f := fun y => ((v y).natAbs : ℤ)) (fun y _ => by positivity) hx
    simpa [Int.natCast_natAbs] using this
  · rw [Finsupp.notMem_support_iff.mp hx]
    simp only [abs_zero]
    exact Finset.sum_nonneg fun y _ => by positivity

theorem w241843 {ι : Type} (v : ι →₀ ℤ) (S : Finset ι) (hS : v.support ⊆ S) :
    ∑ x : S, |v x| = (w733392.G.w316691 v : ℤ) := by
  classical
  unfold w733392.G.w316691
  push_cast
  rw [Finset.sum_coe_sort S (fun x => |v x|)]
  symm
  refine Finset.sum_subset hS fun x _ hx => ?_
  rw [Finsupp.notMem_support_iff.mp hx, abs_zero]

theorem w198332 {ι : Type} (h : ℕ) (v w : ι →₀ ℤ) (S : Finset ι) (hS : v.support ⊆ S)
    (w573381 : w733392.G.w316691 v ≤ 2 ^ h) (hw : w733392.G.w316691 w ≤ 2 ^ h) :
    |∑ x : S, v x * w x| ≤ 4 ^ h := by
  have hv' : (w733392.G.w316691 v : ℤ) ≤ 2 ^ h := by exact_mod_cast w573381
  have hw' : (w733392.G.w316691 w : ℤ) ≤ 2 ^ h := by exact_mod_cast hw
  calc |∑ x : S, v x * w x| ≤ ∑ x : S, |v x * w x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : S, |v x| * 2 ^ h := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((w429600 w x).trans hw') (abs_nonneg _)
    _ = (w733392.G.w316691 v : ℤ) * 2 ^ h := by rw [← Finset.sum_mul, w241843 v S hS]
    _ ≤ 2 ^ h * 2 ^ h := mul_le_mul_of_nonneg_right hv' (by positivity)
    _ = 4 ^ h := by rw [← mul_pow]; norm_num

theorem w785066 (n h k : ℕ) (hk : k ≤ n) :
    ((k.factorial • ((4 : ℤ) ^ h) ^ k : ℤ)) ≤ 2 ^ (n * (2 * h + n)) := by
  rw [nsmul_eq_mul]
  have h1 : k.factorial ≤ 2 ^ (n * n) := by
    calc k.factorial ≤ n.factorial := Nat.factorial_le hk
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  have h2 : ((4 : ℕ) ^ h) ^ k ≤ 2 ^ (2 * h * n) := by
    calc ((4 : ℕ) ^ h) ^ k ≤ ((4 : ℕ) ^ h) ^ n := Nat.pow_le_pow_right (by positivity) hk
      _ = 2 ^ (2 * h * n) := by rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_assoc]
  have h3 : k.factorial * ((4 : ℕ) ^ h) ^ k ≤ 2 ^ (n * (2 * h + n)) := by
    calc k.factorial * ((4 : ℕ) ^ h) ^ k ≤ 2 ^ (n * n) * 2 ^ (2 * h * n) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (n * (2 * h + n)) := by rw [← pow_add]; congr 1; ring
  exact_mod_cast h3

end w733392.G.w743394

namespace w733392.G

open Matrix

theorem w381672 : w733392.G.w557516 := by
  classical
  intro ι n h Ψ i₀ hnorm hex
  obtain ⟨v, w961853, w573381⟩ := hex
  set S : Finset ι := Finset.univ.biUnion fun i => (Ψ i).support with w677583
  have hsupp : ∀ i, (Ψ i).support ⊆ S := fun i x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have w579418 : ∀ x : ι, x ∉ S → ∀ i, Ψ i x = 0 := fun x hx i =>
    Finsupp.notMem_support_iff.mp fun h' => hx (hsupp i h')
  let w197815 : {i : Fin n // i ≠ i₀} → S → ℚ := fun u x => (Ψ u x : ℚ)
  obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent' ℚ w197815
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let f : κ → S → ℤ := fun p x => Ψ (a p) x
  have hfq : (fun p (x : S) => ((f p x : ℤ) : ℚ)) = w197815 ∘ a := rfl
  have hg : (fun x : S => ((Ψ i₀ x : ℤ) : ℚ)) ∈
      Submodule.span ℚ (Set.range (fun p (x : S) => ((f p x : ℤ) : ℚ))) := by
    rw [hfq, w477261]
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun u => -(v u) / v i₀, ?_⟩
    funext x
    have hx := w573381 x
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w197815]
    have e : ∑ u : {i : Fin n // i ≠ i₀}, -v u / v i₀ * (Ψ u x : ℚ) =
        -(∑ u : {i : Fin n // i ≠ i₀}, v u * (Ψ u x : ℚ)) / v i₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [e]
    field_simp
    linarith
  have w557112 := w743394.w611804 f hli
  have hrel := w743394.w981565 f (fun x => Ψ i₀ x) hg
  set G := w743394.v376252 f with w281082
  set c := G.cramer (fun p => ∑ y, f p y * Ψ i₀ y) with w839225
  have w023342 : ∀ i j : Fin n, |∑ x : S, Ψ i x * Ψ j x| ≤ 4 ^ h := fun i j =>
    w743394.w198332 h (Ψ i) (Ψ j) S (hsupp i) (hnorm i) (hnorm j)
  have hk : Fintype.card κ ≤ n := by
    have := Fintype.card_le_of_injective a ha
    simp only [Fintype.card_subtype_compl, Fintype.card_fin] at this
    omega
  have w873591 : |G.det| ≤ 2 ^ (n * (2 * h + n)) := by
    refine le_trans (Matrix.det_le (abv := AbsoluteValue.abs) (x := (4 : ℤ) ^ h) ?_)
      (w743394.w785066 n h _ hk)
    intro p q
    exact w023342 _ _
  have hcb : ∀ p, |c p| ≤ 2 ^ (n * (2 * h + n)) := by
    intro p
    rw [w839225, Matrix.cramer_apply]
    refine le_trans (Matrix.det_le (abv := AbsoluteValue.abs) (x := (4 : ℤ) ^ h) ?_)
      (w743394.w785066 n h _ hk)
    intro q r
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact w023342 _ _
    · exact w023342 _ _
  refine ⟨fun i => (if i = i₀ then G.det else 0) - ∑ p, if ((a p : Fin n)) = i then c p else 0,
    ?_, ?_, ?_⟩
  · have : ∀ p, ((a p : Fin n)) ≠ i₀ := fun p => (a p).2
    simpa [this] using w557112
  · intro i
    by_cases hi : i = i₀
    · simp only [hi]
      have : ∀ p, ((a p : Fin n)) ≠ i₀ := fun p => (a p).2
      simpa [this] using w873591
    · simp only [hi, if_false, zero_sub, abs_neg]
      by_cases hp : ∃ p, ((a p : Fin n)) = i
      · obtain ⟨p₀, hp₀⟩ := hp
        rw [Finset.sum_eq_single p₀]
        · simpa [hp₀] using hcb p₀
        · intro p _ w713276
          have : ((a p : Fin n)) ≠ i := fun h' => w713276 (ha (Subtype.ext (h'.trans hp₀.symm)))
          simp [this]
        · simp
      · push Not at hp
        simp [hp]
  · intro x
    have e : ∑ i, ((if i = i₀ then G.det else 0) - ∑ p, if ((a p : Fin n)) = i then c p else 0) * Ψ i x =
        G.det * Ψ i₀ x - ∑ p, c p * Ψ (a p) x := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp
    rw [e]
    by_cases hx : x ∈ S
    · have := hrel ⟨x, hx⟩
      simp only [f] at this
      linarith
    · simp [w579418 x hx]

end w733392.G
