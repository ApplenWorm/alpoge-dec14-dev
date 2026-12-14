module
public import P.M24844

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w667620 (hV : w189488) (O : v566686 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, v080867 O (x + y) = v080867 O x + v080867 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, v080867 O (x * y) = v080867 O x * v080867 O y) ∧
    ∀ c : F, v080867 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

private theorem w331018 (hV : w189488) (O : v566686 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ v080867 O (aeval t p) = p.eval (v080867 O t) := by
  obtain ⟨w081924, hmul, hc⟩ := w667620 hV O
  have w462571 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ v080867 O (t ^ n) = v080867 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, w081924 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (w462571 n).1, by rw [hmul _ ha _ (w462571 n).1, hc, (w462571 n).2]⟩

private theorem w963184 (hV : w189488) (O : v566686 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ v080867 O (∑ i ∈ s, f i) = ∑ i ∈ s, v080867 O (f i) := by
  classical
  obtain ⟨w081924, -, hc⟩ := w667620 hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [w081924 _ (hf a) _ ih.1, ih.2]⟩

private theorem w996269 (hV : w189488) (𝓑 : v354052 F K) (O : v566686 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (w637352 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    v080867 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (w758558 𝓑.m 𝓑.table l k a).eval (v080867 O 𝓑.t) * v080867 O (𝓑.ω a)) /
        (w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := w667620 hV O
  have w453135 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact w637352 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  obtain ⟨hδ, w527969⟩ := w331018 hV O ht (w887323 𝓑.m 𝓑.table)
  have w697374 : ∀ n : ℕ, aeval 𝓑.t (w887323 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      v080867 O (aeval 𝓑.t (w887323 𝓑.m 𝓑.table) ^ n) =
        (w887323 𝓑.m 𝓑.table).eval (v080867 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := w331018 hV O ht (w887323 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have w220495 : ∀ a, aeval 𝓑.t (w758558 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (w331018 hV O ht _).1 (hω a)
  have h := congrArg (v080867 O) (w345905 𝓑 l k)
  rw [hmul _ (w697374 (k + 1)).1 _ (w453135 k), (w697374 (k + 1)).2,
    (w963184 hV O Finset.univ _ w220495).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (w331018 hV O ht _).1 _ (hω a), (w331018 hV O ht _).2]

end Values

theorem w171493 : w382787 := by
  intro hV G G' hL hR F K _ _ _ _ 𝓑 P₀ y g H O hS hP l k
  obtain ⟨w886360, hdisc, w483853⟩ := hP
  obtain ⟨w686547, w175679⟩ := w483853 𝓑.t (Or.inl rfl)
  have hω : ∀ a, 𝓑.ω a ∈ O.1 ∧ ht (v080867 O (𝓑.ω a)) ≤ H := fun a =>
    w483853 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have w637352 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (w483853 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hH : 0 ≤ H := (w552000 _).trans w175679
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.w495396 l l' a h
      have := hS.w119525 l
      have := hS.w119525 l'
      omega
  rw [w996269 hV 𝓑 O w886360 w686547 (fun a => (hω a).1) w637352 hdisc l k]
  refine (w592108 hL.1 𝓑.m 𝓑.table g H (v080867 O 𝓑.t)
    (fun a => v080867 O (𝓑.ω a)) hm hd hS.table w175679 (fun a => (hω a).2) l k).trans ?_
  gcongr
  exact_mod_cast hL.2 (g + k)

end w387988.w897473
