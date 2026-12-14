import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
section

noncomputable section
namespace w403962.w560503
open Matrix

variable {K : Type} [Field K]

theorem w035477 (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, abv (A i j) ≤ c) :
    abv A.det ≤ k n.factorial * c ^ n := by
  rw [Matrix.det_apply]
  have h := hk (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => Equiv.Perm.sign σ • ∏ i, A (σ i) i) (c ^ n) (pow_nonneg hc n) (fun σ _ => by
      rw [abv.map_units_int_smul, abv.map_prod]
      calc ∏ i, abv (A (σ i) i) ≤ ∏ _i : Fin n, c :=
            Finset.prod_le_prod₀ (fun i _ => abv.nonneg _) (fun i _ => hA _ _)
        _ = c ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

theorem w253333 (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (w532320 : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hA : ∀ i j, abv (A i j) ≤ c) (x : Fin n → K)
    {Y : ℝ} (w597482 : 0 ≤ Y) (hY : ∀ i, abv ((A *ᵥ x) i) ≤ Y) (i : Fin n) :
    abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n) * Y := by
  classical
  have hM : (0 : ℝ) ≤ max 1 c := le_max_of_le_left zero_le_one
  have hadj : ∀ a b, abv (A.adjugate a b) ≤ k n.factorial * max 1 c ^ n := by
    intro a b
    rw [Matrix.adjugate_apply]
    refine w035477 abv k hk _ hM fun r s => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · rw [Pi.single_apply]
      split_ifs
      · rw [abv.map_one]; exact le_max_left _ _
      · rw [abv.map_zero]; exact hM
    · exact (hA r s).trans (le_max_right _ _)
  have w619250 : A.adjugate *ᵥ (A *ᵥ x) = A.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heq : A.det * x i = ∑ j, A.adjugate i j * (A *ᵥ x) j := by
    have h := congrFun w619250 i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    rfl
  have hB : 0 ≤ k n.factorial * max 1 c ^ n * Y :=
    mul_nonneg (mul_nonneg (w532320 _) (pow_nonneg hM _)) w597482
  have h := hk (Finset.univ : Finset (Fin n)) (fun j => A.adjugate i j * (A *ᵥ x) j) _ hB
    (fun j _ => by
      rw [abv.map_mul]
      exact mul_le_mul (hadj i j) (hY j) (abv.nonneg _) (mul_nonneg (w532320 _) (pow_nonneg hM _)))
  rw [Finset.card_univ, Fintype.card_fin, ← heq, abv.map_mul] at h
  calc abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n * Y) := h
    _ = k n * (k n.factorial * max 1 c ^ n) * Y := by ring

theorem w462457 {q n : ℕ} (hnq : n ≤ q) (g : Fin q → ℝ) :
    ∃ fr : Fin n → Fin q, Function.Injective fr ∧ ∀ j, j ∉ Set.range fr → ∀ i, g (fr i) ≤ g j := by
  refine ⟨fun i => Tuple.sort g (Fin.castLE hnq i), fun a b h => ?_, fun j hj i => ?_⟩
  · exact Fin.castLE_injective hnq ((Tuple.sort g).injective h)
  · have hm : n ≤ ((Tuple.sort g).symm j : ℕ) := by
      by_contra hlt
      push_neg at hlt
      refine hj ⟨⟨_, hlt⟩, ?_⟩
      show Tuple.sort g (Fin.castLE hnq ⟨_, hlt⟩) = j
      rw [show Fin.castLE hnq ⟨_, hlt⟩ = (Tuple.sort g).symm j from Fin.ext rfl]
      exact Equiv.apply_symm_apply _ _
    have hle : Fin.castLE hnq i ≤ (Tuple.sort g).symm j := by
      rw [Fin.le_iff_val_le_val]
      exact le_trans (le_of_lt i.2) hm
    have h := Tuple.monotone_sort g hle
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

theorem w375555 (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (w532320 : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K) (x : Fin n → K) (hx : x ≠ 0)
    (w328808 : ∀ j, L j ⬝ᵥ x ≠ 0) (fr : Fin n → Fin q) (hfr : Function.Injective fr)
    (w387345 : ∀ j, j ∉ Set.range fr → ∀ i, abv (L (fr i) ⬝ᵥ x) ≤ abv (L j ⬝ᵥ x))
    (hD : 0 < abv (Matrix.of fun i j => L (fr i) j).det) (hκ : 0 < k n * k n.factorial) :
    ∑ j, Real.log ((⨆ i, abv (x i)) * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ∑ i, Real.log ((⨆ i', abv (x i')) / abv (L (fr i) ⬝ᵥ x)) +
        ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, ⨆ i, abv (L j i))) +
        ((q - n : ℕ) : ℝ) * (Real.log (k n * k n.factorial) -
          Real.log (abv (Matrix.of fun i j => L (fr i) j).det)) := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (fr i) j with w948971
  set w237649 : ℝ := ⨆ i, abv (x i) with w175648
  set M : ℝ := max 1 (⨆ j, ⨆ i, abv (L j i)) with w357003
  set κ : ℝ := k n * k n.factorial with w493070
  set D : ℝ := abv A.det with w134855
  have w374197 : 0 < w237649 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [w175648]
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (x i))) i)
  have w262360 : ∀ j, L j ≠ 0 := fun j h => w328808 j (by rw [h, zero_dotProduct])
  have w188591 : ∀ j, 0 < ⨆ i, abv (L j i) := by
    intro j
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (w262360 j)
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i)
  have w961425 : ∀ j, (⨆ i, abv (L j i)) ≤ M := fun j => by
    rw [w357003]
    exact le_max_of_le_right (le_ciSup (Finite.bddAbove_range (fun j => ⨆ i, abv (L j i))) j)
  have hM1 : 1 ≤ M := le_max_left _ _
  have w646646 : 0 < M := lt_of_lt_of_le one_pos hM1
  have w023342 : ∀ j i, abv (L j i) ≤ M := fun j i =>
    (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i).trans (w961425 j)
  have hpos : ∀ j, 0 < abv (L j ⬝ᵥ x) := fun j => abv.pos (w328808 j)
  have hsplit : ∀ j, Real.log (w237649 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      Real.log (w237649 / abv (L j ⬝ᵥ x)) + Real.log (⨆ i, abv (L j i)) := by
    intro j
    rw [mul_div_right_comm, Real.log_mul (div_pos w374197 (hpos j)).ne' (w188591 j).ne']
  have hframe : ∀ j, Real.log (w237649 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log (w237649 / abv (L j ⬝ᵥ x)) + Real.log M := by
    intro j
    rw [hsplit j]
    linarith [Real.log_le_log (w188591 j) (w961425 j)]
  have w077111 : ∀ j, j ∉ Set.range fr → Real.log (w237649 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log M + (Real.log κ + n * Real.log M - Real.log D) := by
    intro j hj
    have w652731 : ∀ i, D * abv (x i) ≤ κ * M ^ n * abv (L j ⬝ᵥ x) := by
      intro i
      have h := w253333 abv k w532320 hk A (c := M) (fun a b => w023342 (fr a) b) x
        (abv.nonneg _) (fun a => w387345 j hj a) i
      rw [max_eq_right hM1] at h
      calc D * abv (x i) ≤ k n * (k n.factorial * M ^ n) * abv (L j ⬝ᵥ x) := h
        _ = κ * M ^ n * abv (L j ⬝ᵥ x) := by rw [w493070]; ring
    have w648063 : w237649 ≤ κ * M ^ n * abv (L j ⬝ᵥ x) / D := by
      rw [w175648]
      exact ciSup_le fun i => (le_div_iff₀ hD).mpr (by rw [mul_comm]; exact w652731 i)
    have h1 : w237649 / abv (L j ⬝ᵥ x) ≤ κ * M ^ n / D := by
      rw [div_le_div_iff₀ (hpos j) hD]
      exact (le_div_iff₀ hD).mp w648063
    have h2 : Real.log (w237649 / abv (L j ⬝ᵥ x)) ≤ Real.log κ + n * Real.log M - Real.log D := by
      have h3 := Real.log_le_log (div_pos w374197 (hpos j)) h1
      rwa [Real.log_div (mul_pos hκ (pow_pos w646646 n)).ne' hD.ne', Real.log_mul hκ.ne' (pow_pos w646646
          n).ne',
        Real.log_pow] at h3
    rw [hsplit j]
    linarith [Real.log_le_log (w188591 j) (w961425 j)]
  set s : Finset (Fin q) := Finset.univ.image fr with w039754
  have hsum : ∑ j, Real.log (w237649 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      ∑ i, Real.log (w237649 * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) +
        ∑ j ∈ sᶜ, Real.log (w237649 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) := by
    rw [← Finset.sum_add_sum_compl s, w039754, Finset.sum_image (fun a _ b _ h => hfr h)]
  have hcard : sᶜ.card = q - n := by
    rw [Finset.card_compl, w039754, Finset.card_image_of_injective _ hfr, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hA1 : ∑ i, Real.log (w237649 * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) ≤
      ∑ i, Real.log (w237649 / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M := by
    calc _ ≤ ∑ i, (Real.log (w237649 / abv (L (fr i) ⬝ᵥ x)) + Real.log M) :=
          Finset.sum_le_sum fun i _ => hframe (fr i)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hA2 : ∑ j ∈ sᶜ, Real.log (w237649 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) := by
    calc _ ≤ ∑ _j ∈ sᶜ, (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) :=
          Finset.sum_le_sum fun j hj => w077111 j fun ⟨i, hi⟩ =>
            (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum]
  calc _ ≤ (∑ i, Real.log (w237649 / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M) +
        ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log
            D)) := add_le_add hA1 hA2
    _ = _ := by ring

end w403962.w560503
