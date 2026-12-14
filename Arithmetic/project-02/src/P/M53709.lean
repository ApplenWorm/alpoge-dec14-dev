module
public import P.M62924
public import P.M79652

@[expose] public section

noncomputable section
namespace w439130.v875870.w370858
open w439130.v875870 w439130.v875870.w667230 w439130.V Module

variable {k : Type} [Field k] {V : w667230 k}

variable (A : V.v211053)

theorem w128517 (m : ℕ) : A.w884518 m 0 := fun x => by
  rw [zero_mul]
  exact (w461946 x).zero_mem

theorem w970018 {m : ℕ} {f g : V.K} (hf : A.w884518 m f) (hg : A.w884518 m g) : A.w884518 m (f + g) := fun x => by
  rw [add_mul]
  exact (w461946 x).add_mem (hf x) (hg x)

theorem w936488 {m : ℕ} (c : k) {f : V.K} (hf : A.w884518 m f) : A.w884518 m (c • f) := fun x => by
  rw [Algebra.smul_def, mul_assoc]
  exact (w461946 x).mul_mem (w956822 x c) (hf x)

theorem w568342 {m m' : ℕ} {f g : V.K} (hf : A.w884518 m f) (hg : A.w884518 m' g) :
    A.w884518 (m + m') (f * g) := fun x => by
  rw [pow_add, mul_mul_mul_comm]
  exact (w461946 x).mul_mem (hf x) (hg x)

def v124024 (m : ℕ) : Submodule k V.K where
  carrier := {f | A.w884518 m f}
  add_mem' := w970018 A
  zero_mem' := w128517 A m
  smul_mem' c _ hf := w936488 A c hf

theorem w556487 (m : ℕ) : Submodule.span k {f | A.w884518 m f} = v124024 A m :=
  Submodule.span_eq (v124024 A m)

theorem w397416 (hA : A.w898903) : ∃ m, 0 < m ∧ ∃ f, f ≠ 0 ∧ A.w884518 m f := by
  obtain ⟨c, hc, w450980⟩ := hA
  obtain ⟨m, hm, hm1⟩ := (w450980.and_eventually (Filter.eventually_ge_atTop 1)).exists
  have w462571 : (1 : ℝ) ≤ (m : ℝ) ^ V.dim := one_le_pow₀ (by exact_mod_cast hm1)
  have hpos : (0 : ℝ) < finrank k (Submodule.span k {f | A.w884518 m f}) :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos w462571)) hm
  rw [w556487] at hpos
  have w713276 : v124024 A m ≠ ⊥ := fun h => by
    rw [h, finrank_bot, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, w029106⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  exact ⟨m, hm1, f, w029106, hf⟩

def w705298 : IntermediateField k V.K :=
  IntermediateField.adjoin k {f | ∃ m, 0 < m ∧ ∃ s s', A.w884518 m s ∧ A.w884518 m s' ∧ s' ≠ 0 ∧ f = s / s'}

theorem w043049 {m : ℕ} (hm : 0 < m) {s s' : V.K} (hs : A.w884518 m s) (hs' : A.w884518 m s')
    (h0 : s' ≠ 0) : s / s' ∈ w705298 A :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, s, s', hs, hs', h0, rfl⟩

end w439130.v875870.w370858
