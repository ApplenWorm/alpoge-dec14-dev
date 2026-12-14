import P.M38878

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w990668

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def w557560 (v : v973332 (fun _ : w056039 ι φ s => n)) : ℤ := ((w562748 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def w290419 : w548559.w560912 (v129527 K (fun _ : w056039 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (w557560 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : v129527 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem w455291 (a : v174850 (fun _ : w056039 ι φ s => n)) :
    Finsupp.weight (w557560 p n k τ) a = (w544844 p n k τ a : ℤ) := by
  rw [w544844, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [w557560]

theorem w149156 {F : v129527 K (fun _ : w056039 ι φ s => n)} {N : ℕ}
    (h : F ∈ (w290419 p K n k τ).F N) : F ∈ w067364 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [w067364, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [w455291] at h'
  exact_mod_cast h'

theorem w295339 (l : w056039 ι φ s) (m : ℕ) :
    w548559.w265716 (w290419 p K n k τ) (w562748 n k τ l) m (w317477 p (fun _ : w056039 ι φ s => n) K l) := by
  intro j _
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (w557560 p n k τ) (⟨(l, j), h⟩ : v973332 (fun _ : w056039 ι φ s => n)) using 1
    simp [w557560]
  · exact zero_mem _

theorem w288345 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (w927159 n k τ) a ≤ E) :
    Finsupp.weight (w562748 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι φ s) (E - Finsupp.weight (w927159 n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • w927159 n k τ l) + (E - Finsupp.weight (w927159 n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem w130970 (S : w056039 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (w562748 n k τ v : ℤ) = (Finsupp.weight (w562748 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ}

theorem w266792 (c : ℤ) : w548559.w265716 Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact w548559.w265716.v665726
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add w548559.w265716.v122109)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add w548559.w265716.v122109.v480196

theorem w693423 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, w548559.w265716 Φ (γ v) m (f v)) :
    w548559.w265716 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact w548559.w265716.v122109
  | insert v t w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end w990668

open w990668 in
theorem w788103 : w751055 := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply w149156
  have key : w548559.w265716 (w290419 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n k τ)
      (w110935 (w927159 n k τ) (ρ i) : ℤ) j (w307856 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [w307856, w913770, hom]
    rw [map_sum]
    refine w548559.w265716.v078602 fun a ha => ?_
    have hwt : Finsupp.weight (w927159 n k τ) a ≤ w110935 (w927159 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (w927159 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (w266792 _ |>.mul (w693423 _ _ _ (fun v => (w562748 n k τ v : ℤ))
      fun v _ => w295339 p _ n k τ v j)).v712382 ?_
    rw [zero_add, w130970, w288345 (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end w439130.E.w735106
