import Mathlib
set_option autoImplicit false

namespace w740347.w196953.w396127
open Submodule
noncomputable section
section
variable {k L σ : Type} [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {p : ℕ} {z : σ → L}
omit [DecidableEq σ] in
theorem split (p : ℕ) (n : σ → ℕ) : ∏ i, z i ^ n i = (∏ i, z i ^ (n i / p)) ^ p * ∏ i, z i ^ (n i % p) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_add, Nat.div_add_mod']
theorem w648953 {D : Derivation k L L} {i : σ} (h : ∀ b, D (z b) = if i = b then 1 else 0) {a : L} (a0 : D a = 0) (n : σ → ℕ) :
    z i * D (a * ∏ j, z j ^ n j) = n i * (a * ∏ j, z j ^ n j) := by
  have e : D (∏ j ∈ Finset.univ.erase i, z j ^ n j) = 0 :=
    Finset.prod_induction _ (fun x => D x = 0) (fun x y a b => by simp [a, b]) (by simp) fun j m => by
      simp [h, (Finset.ne_of_mem_erase m).symm]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  generalize n i = m
  cases m <;> simp [a0, e, h]
  ring
variable [Fact p.Prime] [CharP L p]
variable (p z) in
def v034202 : ((σ → Fin p) → L) →+ L := AddMonoidHom.mk' (fun h => ∑ α, h α ^ p * ∏ i, z i ^ (α i).1) fun a b => by
  simp only [Pi.add_apply, add_pow_char, add_mul, Finset.sum_add_distrib]
theorem w430678 (α : σ → Fin p) (a : L) : v034202 p z (Pi.single α a) = a ^ p * ∏ i, z i ^ (α i).1 :=
  (Finset.sum_eq_single α (fun β _ n => by simp [n, (Fact.out : p.Prime).ne_zero]) (by simp)).trans (by simp)
theorem w612654 {D : σ → Derivation k L L} (h : ∀ a b, D a (z b) = if a = b then 1 else 0) : Function.Injective (v034202 p z) := by
  refine (injective_iff_map_eq_zero _).2 fun u e => funext fun α => ?_
  choose i hi using fun (β : {β // β ≠ α}) => Function.ne_iff.1 β.2
  have Q : ∀ s : Finset {β // β ≠ α}, ∑ γ, ((∏ β ∈ s, ((γ (i β)).1 - (β.1 (i β)).1 : ℤ) : ℤ) * u γ ^ p) * ∏ j, z j ^ (γ j).1 = 0 := fun s => by
    induction s using Finset.induction with
    | empty => simpa [v034202] using e
    | insert β s m ih =>
      have := congrArg (fun x => z (i β) * D (i β) x - (β.1 (i β)).1 * x) ih
      simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_zero, mul_zero, sub_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [w648953 (h _) (by rw [Derivation.leibniz, Derivation.map_intCast]; simp), Finset.prod_insert m]
      push_cast
      ring
  have := Q Finset.univ
  rw [Finset.sum_eq_single α (fun γ _ n => by rw [Finset.prod_eq_zero (Finset.mem_univ ⟨γ, n⟩) (sub_self _)]; simp) (by simp)] at this
  refine pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right
    (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ fun e => by simpa [e] using h j j))).resolve_left ?_)
  rw [Int.cast_prod]
  refine Finset.prod_ne_zero_iff.2 fun β _ e => hi β (Fin.ext ?_)
  rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast, Int.cast_natCast] at e
  exact (CharP.natCast_injOn_Iio L p (Fin.is_lt _) (Fin.is_lt _) e).symm
theorem w751042 [CharP k p] [PerfectField k] [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range z)) L] :
    Function.Surjective (v034202 p z) := by
  have p0 := (Fact.out : p.Prime).pos
  have mon : ∀ (a : L) (n : σ → ℕ), a ^ p * ∏ i, z i ^ n i ∈ (v034202 p z).range := fun a n =>
    ⟨_, (w430678 (fun i => ⟨_, Nat.mod_lt (n i) p0⟩) (a * ∏ i, z i ^ (n i / p))).trans (by rw [split p n, mul_pow, mul_assoc])⟩
  have w857491 : ∀ a : L, a ^ p ∈ (v034202 p z).range := fun a => by simpa using mon a 0
  let A : Subring L := { (v034202 p z).range with
    one_mem' := by simpa using w857491 1
    mul_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      change (∑ α, _) * (∑ α, _) ∈ (v034202 p z).range
      rw [Finset.sum_mul_sum]
      refine sum_mem fun α _ => sum_mem fun β _ => ?_
      convert mon (a α * b β) fun i => (α i).1 + (β i).1 using 1
      simp only [pow_add, Finset.prod_mul_distrib]
      ring }
  let M : Subfield L := { A with
    inv_mem' := fun x m => by
      by_cases e : x = 0
      · simp [e]
      · rw [show x⁻¹ = x⁻¹ ^ p * x ^ (p - 1) by rw [pow_sub₀ _ e p0, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero p e), pow_one]]
        exact A.mul_mem (w857491 x⁻¹) (A.pow_mem m (p - 1)) }
  have le : IntermediateField.adjoin k (Set.range z) ≤ M.toIntermediateField fun c => by
      obtain ⟨c, rfl⟩ := surjective_frobenius k p c
      rw [frobenius_def, map_pow]; exact w857491 _ := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    change z i ∈ (v034202 p z).range
    simpa [Pi.single_apply] using mon 1 (Pi.single i 1))
  let N : IntermediateField (IntermediateField.adjoin k (Set.range z)) L := M.toIntermediateField fun c => le c.2
  have : IsPurelyInseparable N L := (isPurelyInseparable_iff_pow_mem N p).2 fun x => ⟨1, ⟨x ^ p, w857491 x⟩, by simp⟩
  intro x
  obtain ⟨y, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable N L x
  exact y.2
end
theorem w881258 {K L : Type} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p] (x : L) :
    Algebra.trace K L (x ^ p) = Algebra.trace K L x ^ p := by
  have p0 := (Fact.out : p.Prime).ne_zero
  by_cases s : Algebra.IsSeparable K L
  · by_cases f : FiniteDimensional K L
    · apply (algebraMap K (AlgebraicClosure K)).injective
      simp only [map_pow, trace_eq_sum_embeddings, sum_pow_char]
    · rw [Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => f (Module.Finite.of_basis b)]
      simp [p0]
  · simp [Algebra.trace_eq_zero_of_not_isSeparable s, p0]
section
variable {k Ω L ι : Type} [Field k] [Field Ω] [Field L] [Algebra Ω L] [Fintype ι] {N : ι → Submodule Ω L}
open scoped Pointwise
theorem prod_eq : ∏ i, N i = span Ω (∏ i, (N i : Set L)) := by rw [← prod_span]; simp only [span_eq]
theorem v094816 {U : Submodule Ω L} (h : ∀ g : ι → L, (∀ i, g i ∈ N i) → ∏ i, g i ∈ U) : ∏ i, N i ≤ U := by
  rw [prod_eq, span_le]
  intro a m
  obtain ⟨g, m', rfl⟩ := (Set.mem_fintype_prod _ _).1 m
  exact h g m'
theorem w639185 {g : ι → L} (h : ∀ i, g i ∈ N i) : ∏ i, g i ∈ ∏ i, N i :=
  prod_eq (N := N) ▸ subset_span ((Set.mem_fintype_prod _ _).2 ⟨g, h, rfl⟩)
theorem w318077 {T : Submodule Ω L} (o : 1 ∈ T) {t : ι → L} (h : ∀ i, t i ∈ T) {p : ℕ} (γ : ι → Fin p) :
    ∏ i, t i ^ (γ i).1 ∈ T ^ (Fintype.card ι * p) := by
  rw [pow_mul', ← Finset.card_univ, ← Finset.prod_const]
  refine w639185 fun i => ?_
  simpa [← pow_add] using mul_mem_mul (pow_mem_pow T (h i) (γ i).1) (pow_mem_pow T o (p - (γ i).1))
theorem w139685 {X V : Submodule Ω L} {s c b : ℕ} (h : X * V ^ c = V ^ (s + c)) (l : c ≤ b) (n : ℕ) : X ^ n * V ^ b = V ^ (s * n + b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, add_left_comm, pow_add, ← mul_assoc, h]; ring
variable (Ω) [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
def v657442 : Submodule k L →* Submodule Ω L where
  toFun N := span Ω N
  map_one' := by rw [one_eq_span, span_span_of_tower, one_eq_span]
  map_mul' A B := by rw [mul_def, span_span_of_tower, span_mul_span]
theorem w840522 (s : Set L) : v657442 Ω (span k s) = span Ω s := span_span_of_tower ..
end
end
end w740347.w196953.w396127
