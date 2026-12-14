module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580.w739280

def v272779 (H H' : ℕ) (x : Bool × Fin H') : ℤ := if x.1 then (H : ℤ) + x.2 + 1 else (x.2 : ℤ) + 1

def v108763 (p H' k : ℕ) : Finset (ZMod p) := (Finset.Icc (2 * H' + 1) (2 * H' + k)).image fun i : ℕ => (i : ZMod p)

theorem w777390 {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = b) (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b)
    (w539633 : b < p) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  rwa [Int.emod_eq_of_lt ha hap, Int.emod_eq_of_lt hb w539633] at h

theorem w571881 {H H' p : ℕ} [NeZero H'] {f : ℤ → ℝ} {C ζ : ℝ} (hf : ∀ x, |f x| ≤ C) (hHp : H ≤ p)
    (hζ : ((p - H : ℕ) : ℝ) ≤ ζ * H') :
    𝔼 x : Bool × Fin H', f (v272779 H H' x) ≤ 𝔼 j : Fin H', (f ((j : ℤ) + 1) + f ((j : ℤ) + 1 + p)) / 2 + C * ζ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have w837062 : (0 : ℝ) < H' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H')
  obtain ⟨s, rfl⟩ : ∃ s, p = H + s := ⟨p - H, by omega⟩
  have hs : (s : ℝ) ≤ ζ * H' := by simpa using hζ
  set g : ℕ → ℝ := fun j => f ((H : ℤ) + j + 1) with hg
  have hb : ∑ j ∈ Finset.range s, g j - ∑ j ∈ Finset.range s, g (H' + j) ≤ 2 * C * s := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range s, (g j - g (H' + j)) ≤ ∑ _j ∈ Finset.range s, 2 * C := by
          apply Finset.sum_le_sum
          intro j _
          have h1 := (le_abs_self (g j)).trans (hf _)
          have h2 := (neg_le_abs (g (H' + j))).trans (hf _)
          linarith
      _ = 2 * C * s := by simp [mul_comm]
  have e1 := Finset.sum_range_add g H' s
  have e2 := Finset.sum_range_add g s H'
  rw [add_comm H' s] at e1
  have w033192 : ∑ j ∈ Finset.range H', g j - ∑ j ∈ Finset.range H', g (s + j) ≤ 2 * C * s := by linarith
  have hA : ∑ x : Bool × Fin H', f (v272779 H H' x) =
      ∑ j ∈ Finset.range H', g j + ∑ j ∈ Finset.range H', f ((j : ℤ) + 1) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [v272779, if_true, Bool.false_eq_true, if_false]
    rw [Fin.sum_univ_eq_sum_range (fun j => g j), Fin.sum_univ_eq_sum_range (fun j => f ((j : ℤ) + 1))]
  have hR : ∑ j : Fin H', (f ((j : ℤ) + 1) + f ((j : ℤ) + 1 + ((H + s : ℕ) : ℤ))) / 2 =
      (∑ j ∈ Finset.range H', f ((j : ℤ) + 1) + ∑ j ∈ Finset.range H', g (s + j)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun j => f ((j : ℤ) + 1)),
      Fin.sum_univ_eq_sum_range (fun j => f ((j : ℤ) + 1 + ((H + s : ℕ) : ℤ)))]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    simp only [hg]
    congr 1
    push_cast
    ring
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hA, hR]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  have key : (∑ j ∈ Finset.range H', f ((j : ℤ) + 1) + ∑ j ∈ Finset.range H', g (s + j)) / 2 / (H' : ℝ) + C * ζ =
      ((∑ j ∈ Finset.range H', f ((j : ℤ) + 1) + ∑ j ∈ Finset.range H', g (s + j)) + 2 * C * ζ * H') /
        (2 * H') := by
    field_simp
  rw [key]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hs hC]

theorem w747597 {H H' p : ℕ} (w968852 : H' ≤ p) (c : ZMod p) :
    (Finset.univ.filter fun x : Bool × Fin H' => ((v272779 H H' x : ℤ) : ZMod p) = c).card ≤ 2 := by
  have key : ∀ b : Bool,
      ∑ j : Fin H', (if ((v272779 H H' (b, j) : ℤ) : ZMod p) = c then 1 else 0) ≤ 1 := by
    intro b
    rw [← Finset.card_filter, Finset.card_le_one]
    intro j hj j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    have h := hj.trans hj'.symm
    have hjl := j.isLt
    have w598857 := j'.isLt
    apply Fin.ext
    have hc : (((j : ℕ) : ℤ) : ZMod p) = (((j' : ℕ) : ℤ) : ZMod p) := by
      cases b <;> simp only [v272779, if_true, Bool.false_eq_true, if_false] at h <;> push_cast at h ⊢ <;>
        linear_combination h
    have := w777390 hc (by omega) (by omega) (by omega) (by omega)
    omega
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  have := key true
  have := key false
  omega

theorem w053384 {H H' p : ℕ} [NeZero H'] (hHp : H ≤ p) (w487474 : p ≤ H + H') (w968852 : H' ≤ p) (c : ZMod p) :
    ((Finset.univ.filter fun x : Bool × Fin H' => ((v272779 H H' x : ℤ) : ZMod p) = c).card : ℝ) /
      Fintype.card (Bool × Fin H') ≤ 1 / H' := by
  have w837062 : (0 : ℝ) < H' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H')
  have h2 : ((Finset.univ.filter fun x : Bool × Fin H' => ((v272779 H H' x : ℤ) : ZMod p) = c).card : ℝ) ≤ 2 := by
    exact_mod_cast w747597 w968852 c
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, div_le_div_iff₀ (by push_cast; linarith) w837062]
  push_cast
  nlinarith

theorem w247850 {H H' p k : ℕ} (hHp : H ≤ p) (w487474 : p ≤ H + H') (hk : 4 * H' + k ≤ p)
    (x : Bool × Fin H') : ((v272779 H H' x : ℤ) : ZMod p) ∉ v108763 p H' k := by
  intro hmem
  simp only [v108763, Finset.mem_image, Finset.mem_Icc] at hmem
  obtain ⟨i, ⟨hi1, w264240⟩, hi⟩ := hmem
  obtain ⟨b, j⟩ := x
  have hj := j.isLt
  cases b with
  | false =>
    have hc : ((i : ℤ) : ZMod p) = ((((j : ℕ) : ℤ) + 1 : ℤ) : ZMod p) := by
      simp only [v272779, Bool.false_eq_true, if_false] at hi
      push_cast at hi ⊢
      exact hi
    have := w777390 hc (by omega) (by omega) (by omega) (by omega)
    omega
  | true =>
    by_cases hlt : (H : ℤ) + ((j : ℕ) : ℤ) + 1 < p
    · have hc : ((i : ℤ) : ZMod p) = (((H : ℤ) + ((j : ℕ) : ℤ) + 1 : ℤ) : ZMod p) := by
        simp only [v272779, if_true] at hi
        push_cast at hi ⊢
        exact hi
      have := w777390 hc (by omega) (by omega) (by omega) hlt
      omega
    · have hc : ((i : ℤ) : ZMod p) = (((H : ℤ) + ((j : ℕ) : ℤ) + 1 - p : ℤ) : ZMod p) := by
        simp only [v272779, if_true] at hi
        push_cast at hi ⊢
        rw [ZMod.natCast_self, sub_zero]
        exact hi
      have := w777390 hc (by omega) (by omega) (by omega) (by omega)
      omega

theorem w308131 {H H' p : ℕ} [NeZero H'] (hHp : H ≤ p) (w487474 : p ≤ H + H') (w968852 : H' ≤ p) (k : ℕ) :
    ((Finset.univ.filter fun x : Fin k → Bool × Fin H' =>
        ¬ (Function.Injective (fun i => ((v272779 H H' (x i) : ℤ) : ZMod p)) ∧
          ∀ i, ((v272779 H H' (x i) : ℤ) : ZMod p) ≠ 0)).card : ℝ) /
      Fintype.card (Fin k → Bool × Fin H') ≤ k * (k + 1) / H' := by
  classical
  set φ : Bool × Fin H' → ZMod p := fun x => ((v272779 H H' x : ℤ) : ZMod p) with hφ
  have hα : Fintype.card (Bool × Fin H') = 2 * H' := by simp
  have fib : ∀ S : Finset (ZMod p), (Finset.univ.filter fun a : Bool × Fin H' => φ a ∈ S).card ≤ 2 * S.card := by
    intro S
    refine (Finset.card_le_mul_card_image (f := φ) _ 2 ?_).trans ?_
    · intro c _
      rw [Finset.filter_filter]
      refine (Finset.card_le_card ?_).trans (w747597 (H := H) w968852 c)
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.2
    · apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      exact ha
  have main : ∀ m : ℕ, 2 * H' * (Finset.univ.filter fun x : Fin m → Bool × Fin H' =>
      ¬ (Function.Injective (fun i => φ (x i)) ∧ ∀ i, φ (x i) ≠ 0)).card ≤ m * (m + 1) * (2 * H') ^ m := by
    intro m
    induction m with
    | zero =>
      simp [Function.Injective, Fin.forall_fin_zero_pi]
    | succ m ih =>
      set S : (Fin m → Bool × Fin H') → Finset (ZMod p) := fun z => insert 0 (Finset.univ.image fun i => φ (z i))
      have hS : ∀ z, (S z).card ≤ m + 1 := by
        intro z
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun i => φ (z i))
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      let e := Fin.consEquiv (fun _ : Fin (m + 1) => Bool × Fin H')
      have hsub : (Finset.univ.filter fun x : Fin (m + 1) → Bool × Fin H' =>
          ¬ (Function.Injective (fun i => φ (x i)) ∧ ∀ i, φ (x i) ≠ 0)) ⊆
          ((Finset.univ.filter fun y : (Bool × Fin H') × (Fin m → Bool × Fin H') =>
            ¬ (Function.Injective (fun i => φ (y.2 i)) ∧ ∀ i, φ (y.2 i) ≠ 0) ∨ φ y.1 ∈ S y.2).map
              e.toEmbedding) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_map_equiv]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hno
        push_neg at hno
        obtain ⟨⟨hinj, w713276⟩, hnot⟩ := hno
        apply hx
        have hy : e.symm x = (x 0, Fin.tail x) := rfl
        rw [hy] at hinj w713276 hnot
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hnot
        refine ⟨?_, ?_⟩
        · intro i j hij
          simp only at hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j => exact absurd hij.symm (hnot.2 j)
          | succ i =>
            cases j using Fin.cases with
            | zero => exact absurd hij (hnot.2 i)
            | succ j => exact congrArg Fin.succ (hinj hij)
        · intro i
          cases i using Fin.cases with
          | zero => exact hnot.1
          | succ i => exact w713276 i
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.filter_or] at hcard
      have h1 := Finset.card_union_le
        (Finset.univ.filter fun y : (Bool × Fin H') × (Fin m → Bool × Fin H') =>
          ¬ (Function.Injective (fun i => φ (y.2 i)) ∧ ∀ i, φ (y.2 i) ≠ 0))
        (Finset.univ.filter fun y : (Bool × Fin H') × (Fin m → Bool × Fin H') => φ y.1 ∈ S y.2)
      have w857782 : (Finset.univ.filter fun y : (Bool × Fin H') × (Fin m → Bool × Fin H') =>
          ¬ (Function.Injective (fun i => φ (y.2 i)) ∧ ∀ i, φ (y.2 i) ≠ 0)).card =
          2 * H' * (Finset.univ.filter fun x : Fin m → Bool × Fin H' =>
            ¬ (Function.Injective (fun i => φ (x i)) ∧ ∀ i, φ (x i) ≠ 0)).card := by
        simp only [Finset.card_filter]
        rw [Fintype.sum_prod_type]
        simp [hα]
      have w944431 : (Finset.univ.filter fun y : (Bool × Fin H') × (Fin m → Bool × Fin H') => φ y.1 ∈ S y.2).card ≤
          (2 * H') ^ m * (2 * (m + 1)) := by
        rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
        calc ∑ z : Fin m → Bool × Fin H', ∑ a : Bool × Fin H', (if φ a ∈ S z then 1 else 0)
            ≤ ∑ _z : Fin m → Bool × Fin H', 2 * (m + 1) := by
              apply Finset.sum_le_sum
              intro z _
              rw [← Finset.card_filter]
              exact (fib (S z)).trans (by have := hS z; omega)
          _ = (2 * H') ^ m * (2 * (m + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hα, Fintype.card_fin, smul_eq_mul]
      have hpos : 0 ≤ 2 * H' := Nat.zero_le _
      calc 2 * H' * (Finset.univ.filter fun x : Fin (m + 1) → Bool × Fin H' =>
            ¬ (Function.Injective (fun i => φ (x i)) ∧ ∀ i, φ (x i) ≠ 0)).card
          ≤ 2 * H' * (2 * H' * (Finset.univ.filter fun x : Fin m → Bool × Fin H' =>
            ¬ (Function.Injective (fun i => φ (x i)) ∧ ∀ i, φ (x i) ≠ 0)).card + (2 * H') ^ m * (2 * (m + 1))) :=
            Nat.mul_le_mul_left _ (hcard.trans (h1.trans (by rw [w857782]; exact Nat.add_le_add_left w944431 _)))
        _ ≤ 2 * H' * (m * (m + 1) * (2 * H') ^ m + (2 * H') ^ m * (2 * (m + 1))) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _)
        _ = (m + 1) * (m + 1 + 1) * (2 * H') ^ (m + 1) := by ring
  have w837062 : (0 : ℝ) < H' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H')
  have hm := main k
  rw [Fintype.card_fun, hα, Fintype.card_fin]
  have hm' : (2 * H' : ℝ) * ((Finset.univ.filter fun x : Fin k → Bool × Fin H' =>
      ¬ (Function.Injective (fun i => φ (x i)) ∧ ∀ i, φ (x i) ≠ 0)).card : ℝ) ≤
      k * (k + 1) * (2 * H' : ℝ) ^ k := by exact_mod_cast hm
  have hp : (0 : ℝ) < (2 * H' : ℝ) ^ k := pow_pos (by linarith) k
  push_cast
  rw [div_le_div_iff₀ hp w837062]
  nlinarith

theorem w063187 {p H' k : ℕ} (hk : 2 * H' + k ≤ p) : (v108763 p H' k).card = k := by
  unfold v108763
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    simp only at hij
    have hc : (((i : ℤ) - (2 * H' + 1) : ℤ) : ZMod p) = (((j : ℤ) - (2 * H' + 1) : ℤ) : ZMod p) := by
      push_cast
      rw [hij]
    have := w777390 hc (by omega) (by omega) (by omega) (by omega)
    omega

end w883580.w739280
