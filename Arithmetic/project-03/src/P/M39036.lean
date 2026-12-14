module
public import P.M06728
public import P.M77348

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p]

namespace w794575
variable (M : w794575 p k K A) (E : α → A) (P : v921748 k K)

def w920740 (b : α) : Prop := M.red (E b) ≠ 0 ∧ ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red (E b))

def v024771 (φ : M.Lift) : Prop :=
  ∀ b, M.w920740 E P b → ∀ a, P.1 (φ.v645221 (E a * Ring.inverse (E b))) ≤ 1

def w557198 : Subalgebra (w274735 p k) A where
  carrier := {u | ∀ φ : M.Lift, M.v024771 E P φ → φ.hom u ∈ v756084 p P.1.integer}
  mul_mem' {u v} hu w573381 φ hφ := by
    rw [map_mul]
    exact Subring.mul_mem _ (hu φ hφ) (w573381 φ hφ)
  add_mem' {u v} hu w573381 φ hφ := by
    rw [map_add]
    exact Subring.add_mem _ (hu φ hφ) (w573381 φ hφ)
  algebraMap_mem' l φ _ := by
    rw [φ.w375067]
    exact w816095 (fun a => (Valuation.mem_integer_iff _ _).2 (w425345 P a)) l

def w636625 : Prop :=
  ∃ z ∈ M.w557198 E P, P.1 (w093574 k M.v929462 (M.red z)) = WithZero.exp (w963748 k M.v929462 P)

variable {M E P}

omit [CharP K p] in
private theorem w324169 {φ : M.Lift} {u : A} :
    φ.hom u ∈ v756084 p P.1.integer ↔ P.1 (M.red u) ≤ 1 ∧ P.1 (φ.v645221 u) ≤ 1 := by
  rw [w122485, φ.w312609, Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rfl

private theorem w423960 {φ : M.Lift} {u v w : A} (w573381 : φ.hom v ∈ v756084 p P.1.integer)
    (hv1 : P.1 (M.red v) = 1) (hw : φ.hom w ∈ v756084 p P.1.integer) (h : u * v = w) :
    φ.hom u ∈ v756084 p P.1.integer := by
  have hr : M.red v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hunit := M.w945283 v hr
  have hinv : φ.hom (Ring.inverse v) ∈ v756084 p P.1.integer := by
    refine w798337 w573381 (by rw [← map_mul, Ring.mul_inverse_cancel v hunit, map_one]) ?_
    rw [φ.w312609, Valuation.mem_integer_iff, M.w819424, map_inv₀, hv1, inv_one]
  have hu : u = w * Ring.inverse v := by
    rw [← h, mul_assoc, Ring.mul_inverse_cancel v hunit, mul_one]
  rw [hu, map_mul]
  exact Subring.mul_mem _ hw hinv

omit [CharP K p] in
private theorem w406365 {b : α} (hb : M.w920740 E P b) (a : α) :
    P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
  have h0 : 0 < P.1 (M.red (E b)) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hb.1
  rw [map_mul, M.w819424, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ h0]
  exact hb.2 a

omit [CharP K p] in
private theorem w156620 {φ : M.Lift} {b : α} (hb : M.w920740 E P b)
    (h : ∀ a, P.1 (φ.v645221 (E a * Ring.inverse (E b))) ≤ 1) (a : α) :
    φ.hom (E a * Ring.inverse (E b)) ∈ v756084 p P.1.integer :=
  w324169.2 ⟨w406365 hb a, h a⟩

omit [CharP K p] in
theorem w516121 {u : A} : u ∈ M.w557198 E P ↔
    ∀ φ : M.Lift, M.v024771 E P φ → P.1 (M.red u) ≤ 1 ∧ P.1 (φ.v645221 u) ≤ 1 :=
  forall_congr' fun _ => imp_congr_right fun _ => w324169

theorem w214498 {φ : M.Lift} {b : α} (hb : M.w920740 E P b)
    (h : ∀ a, P.1 (φ.v645221 (E a * Ring.inverse (E b))) ≤ 1) : M.v024771 E P φ := by
  intro b' hb' a
  have hunit := M.w945283 _ hb'.1
  have hv1 : P.1 (M.red (E b' * Ring.inverse (E b))) = 1 := by
    have h0 : P.1 (M.red (E b)) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hb.1
    rw [map_mul, M.w819424, map_mul, map_inv₀, le_antisymm (hb.2 b') (hb'.2 b), mul_inv_cancel₀ h0]
  have hm := w423960 (w156620 hb h b') hv1 (w156620 hb h a)
    (u := E a * Ring.inverse (E b')) (by rw [mul_assoc, ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ hunit, one_mul])
  exact (w324169.1 hm).2

omit [CharP K p] in
theorem w252680 {b : α} (hb : M.w920740 E P b) (a : α) :
    E a * Ring.inverse (E b) ∈ M.w557198 E P :=
  fun _ hφ => w156620 hb (hφ b hb) a

omit [CharP K p] in
theorem w106002 {b : α} (hb : M.w920740 E P b) {s : A}
    (hs : s ∈ Submodule.span (w274735 p k) (Set.range E)) : s * Ring.inverse (E b) ∈ M.w557198 E P := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact w252680 hb a
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul l x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx l

omit [CharP K p] in
theorem w759794 {b : α} (hb : M.w920740 E P b) {Φ : MvPolynomial α (w274735 p k)} {n : ℕ}
    (hΦ : Φ.IsHomogeneous n) : MvPolynomial.aeval E Φ * Ring.inverse (E b) ^ n ∈ M.w557198 E P := by
  rw [Φ.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hn : ∑ i ∈ d.support, d i = n := by
    have := hΦ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, mul_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [← mul_pow]
  exact Subalgebra.pow_mem _ (w252680 hb i) _

theorem w389495 {u v w : A} (w573381 : v ∈ M.w557198 E P) (hv1 : P.1 (M.red v) = 1)
    (hw : w ∈ M.w557198 E P) (h : u * v = w) : u ∈ M.w557198 E P :=
  fun φ hφ => w423960 (w573381 φ hφ) hv1 (hw φ hφ) h

omit [CharP K p] in
private theorem w097425 [IsAlgClosed k] [w523590 k K] (f : K) : {P : v921748 k K | 1 < P.1 f}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (v926655 hf).subset fun P hP => ne_of_gt hP

omit [CharP K p] in
theorem w507697 [IsAlgClosed k] [w523590 k K] [Finite α] (φ : M.Lift) :
    {P : v921748 k K | ¬M.v024771 E P φ}.Finite := by
  refine (Set.finite_iUnion fun a : α => Set.finite_iUnion fun b : α =>
    w097425 (φ.v645221 (E a * Ring.inverse (E b)))).subset fun P hP => ?_
  simp only [v024771, not_forall, not_le] at hP
  obtain ⟨b, _, a, h⟩ := hP
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, h⟩⟩

end w794575
end w439130.w250134
