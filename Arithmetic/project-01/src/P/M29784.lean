import P.M50399

namespace w123946

open Matrix MvPolynomial w242173.K
namespace w136695

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : w811617 n → k}

def w041028 (n : Type) [Fintype n] : w811617 n →ₗ[ℚ] w811617 n →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ w419095
  (fun a b c => by simp only [w419095, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by simp only [w419095, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [w419095, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by simp only [w419095, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w584172 (a b : w811617 n) : w419095 a b = w041028 n a b := rfl

omit [DecidableEq n] in
theorem w403633 (a b : w811617 n) : w041028 n a b = -w041028 n b a := by
  simp only [← w584172, w419095, dotProduct_comm a.1, dotProduct_comm a.2]; ring

def w662402 (z : (n → ℤ) × (n → ℤ)) : w811617 n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem w230604 {l : w811617 n} : l ∈ w829584 n ↔ ∃ z, l = w662402 z := by
  simp only [w829584, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem w819346 {m : ℕ} (hm : m ≠ 0) (b : w529675 n m) :
    m • w837989 b = w662402 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [w837989, w662402] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem w454351 {m : ℕ} (hm : m ≠ 0) (b : w529675 n m) : m • w837989 b ∈ w829584 n :=
  w230604.2 ⟨_, w819346 hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem w681868 {a : w811617 n} (h : r • a ∈ w829584 n) : r ^ 2 • a ∈ w829584 n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem w924620 {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : w811617 n} (h : m • β = w662402 z) :
    ∃ b : w529675 n m, β - w837989 b ∈ w829584 n ∧ ∀ i, ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), w230604.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [w662402] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [w662402] using congrFun (congrArg Prod.snd h) i)

def T (e : ℚ → k) (θ : w811617 n → k) (A β : w811617 n) : k := e (w419095 β A) * θ (A + β)

variable (h : w702885 r e θ)
include h

theorem w265309 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem w506093 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, w265309 h]))

theorem w883577 {J : Type} (s : Finset J) (f : J → ℚ) : ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w265309 h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem w289849 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [w265309 h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by push_cast; ring] at this
    rw [← this, ih]

theorem w651700 (A β : w811617 n) : T e θ (-A) (-β) = T e θ A β := by
  rw [T, T, ← neg_add, h.even, w584172, w584172]
  simp

theorem v105993 (β : w811617 n) : T e θ 0 β = θ β := by
  rw [T, w584172, map_zero, w265309 h, zero_add, one_mul]

theorem w962024 {β β' : w811617 n} (hl : β - β' ∈ w829584 n) :
    ∃ u, u ≠ 0 ∧ ∀ A, T e θ A β = u * T e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + w419095 β' l), w506093 h _, fun A => ?_⟩
  rw [T, T, ← add_assoc, h.w443008 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [w584172, map_add, LinearMap.add_apply, w403633 l A]
  congr 2
  ring

theorem w404077 (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J] (w513829 : Fintype.card J = 2 * r)
    (β : J → w811617 n) (h₁ : ∀ j, r ^ 2 • β j ∈ w829584 n) (h₂ : r • ∑ j, β j ∈ w829584 n) :
    ∃ (κ : w529675 n r → k) (ι : w529675 n r → J → w529675 n (r ^ 2)), ∀ (A : J → w811617 n) (B : w811617 n),
      ∑ j, A j = r • B → ∏ j, T e θ (A j) (β j) = ∑ b, κ b * ∏ j, T e θ (A j - B) (w837989 (ι b j)) := by
  have w575353 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.w833144
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ w575353]⟩
  have : ∀ (b : w529675 n r) j, ∃ i : w529675 n (r ^ 2), ∃ u, ∀ A,
      T e θ A (β j - δ + w837989 b) = u * T e θ A (w837989 i) := fun b j => by
    obtain ⟨z, hz⟩ := w230604.1 (show r ^ 2 • (β j - δ + w837989 b) ∈ w829584 n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by rwa [sq, mul_smul, ← hδ])) (w681868 (w454351 hr b)))
    obtain ⟨i, h1, -⟩ := w924620 (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := w962024 h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - w419095 (w837989 b) (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq w513829).symm
  have s1 : ∀ (A : J → w811617 n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, w513829]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j => θ (A j - B + (β j - δ) + w837989 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ w575353]
    abel
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib, w883577 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have w694113 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [T, Finset.prod_mul_distrib, w883577 h, ← add_assoc] at w694113
  simp only [← add_assoc, add_sub_assoc'] at w694113 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← w694113]
  have w033666 : ∑ j, w419095 (β j) (A j) + (c b + w419095 (w837989 b) (-(r • (B + δ)))) =
      c b - w419095 (w837989 b) (r • δ) + ∑ j, w419095 (β j - δ + w837989 b) (A j - B) := by
    simp only [w584172, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, w513829]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, w033666, h.add]
  ring

end w136695

open w136695
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : w811617 (Fin 2) → k}
end w123946
