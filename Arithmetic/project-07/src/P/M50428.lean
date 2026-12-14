module
public import P.M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
namespace w659013
open w357961 w357961.w560388.w846893 MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem w130652 (ω : σ → ℝ) : (1 : v129527 K dep) ∈ w548977 p dep K ω 0 := by
  have h := w595802 (zero_mem (w548977 p dep K ω 0)) 0
  simpa using h

theorem w351428 {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → v129527 K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ w548977 p dep K ω (e i)) : ∏ i ∈ s, g i ∈ w548977 p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w130652 (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w256183 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w143506 (ω : σ → ℝ) (v : v973332 dep) : (X v : v129527 K dep) ∈ w548977 p dep K ω (ω v.1.1 * w269440 p v) := by
  rw [w423200]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), v957260, Finsupp.weight_single, one_smul]

theorem w437005 (ω : σ → ℝ) (x : K) : (C x : v129527 K dep) ∈ w548977 p dep K ω 0 := by
  rw [w423200]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, map_zero]

variable (p K dep) in
def w820784 (ω : σ → ℝ) (c : ℝ) : w548559.w560912 (v129527 K dep) where
  F γ := (w548977 p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using w130652 (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := w256183 ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem w311336 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : v129527 K dep} :
    x ∈ (w820784 p K dep ω c).F γ ↔ x ∈ w548977 p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev w783554 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    w548559.w560912 (v129527 K (fun _ : ι × Fin d => n)) :=
  w820784 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem w445574 (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem w753978 (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    w548559.w265716 (w783554 p K ι d n ω l) 1 m (w317477 p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [w311336]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · have hx := w143506 (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : v973332 (fun _ : ι × Fin d => n))
    rw [w445574]
    exact hx
  · exact zero_mem _

theorem w926788 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    w548559.w265716 (w783554 p K ι d n ω l) 0 m (WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [w311336, WittVector.map_coeff]
  simpa using w437005 (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem w931775 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    w548559.w265716 (w783554 p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c a) *
        w317477 p (fun _ : ι × Fin d => n) K (l, a)) :=
  w548559.w265716.v078602 fun a _ => ((w926788 ω l m (c a)).mul (w753978 ω l a m)).v712382 (zero_add 1)

theorem w376266 (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : v973332 (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        w317477 p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      w548977 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * w269440 p v) := by
  have h := w931775 (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [w311336, w445574] at h
  exact h
end lin
end w659013

open w357961 w357961.w560388.w846893 MvPolynomial w659013 in
theorem w688846 : w185250 := by
  intro p _ K _ ι d n c ω a
  simp only [w921185, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : v957260 p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * w269440 p v) := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact w351428 _ _ _ fun v _ => w595802 (w376266 ω c v) (a v)

end w439130
