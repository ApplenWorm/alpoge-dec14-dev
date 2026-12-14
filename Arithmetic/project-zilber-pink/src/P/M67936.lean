import P.M68314

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix LieModule Module Complex
variable {L V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  {h e f x : L} {v : V} {k γ c : ℂ}

theorem w857491 (a : ⁅x, e⁆ = γ • e) (b : ⁅x, v⁆ = c • v) (n : ℕ) :
    ⁅x, (toEnd ℂ L V e ^ n) v⁆ = (c + n * γ) • (toEnd ℂ L V e ^ n) v := by
  induction n with
  | zero => simpa using b
  | succ n ih =>
    rw [pow_succ', End.mul_apply, toEnd_apply_apply, leibniz_lie, a, ih, smul_lie, lie_smul, ← add_smul]
    congr 1; push_cast; ring
variable [FiniteDimensional ℂ V]
theorem w938564 (t : IsSl2Triple h e f) (n : v ≠ 0) (a : ⁅h, v⁆ = k • v) : (∃ z : ℤ, k = z) ∧ ∀ j : ℕ, k = j → ∃ w : V, w ≠ 0 ∧
    ∀ (x : L) (γ c : ℂ), ⁅x, e⁆ = γ • e → ⁅x, f⁆ = -γ • f → ⁅x, v⁆ = c • v → ⁅x, w⁆ = (c - k * γ) • w := by
  obtain ⟨m, p, q⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => (toEnd ℂ L V e ^ m) v = 0) n
    (by_contra fun z => Set.infinite_of_injective_forall_mem (f := fun m : ℕ => k + 2 * m) (fun i j u => by simpa using u)
      (fun m => End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (t.lie_h_pow_toEnd_e a m), fun u => z ⟨m, u⟩⟩)
      (toEnd ℂ L V h).finite_hasEigenvalue)
  have P : t.HasPrimitiveVectorWith _ _ := ⟨p, t.lie_h_pow_toEnd_e a m, (IsSl2Triple.lie_e_pow_toEnd_e m).trans q⟩
  obtain ⟨N, u⟩ := P.exists_nat
  refine ⟨⟨N - 2 * m, by push_cast; linear_combination u⟩, fun j s => ⟨_, P.pow_toEnd_f_ne_zero_of_eq_nat (n := j + 2 * m)
    (i := j + m) (by rw [s]; push_cast; rfl) (by omega), fun x γ c b d g => ?_⟩⟩
  rw [w857491 d (w857491 b g m), s]; congr 1; push_cast; ring
theorem v791119 (t : IsSl2Triple h e f) (n : v ≠ 0) (a : ⁅h, v⁆ = k • v) : ∃ w : V, w ≠ 0 ∧
    ∀ (x : L) (γ c : ℂ), ⁅x, e⁆ = γ • e → ⁅x, f⁆ = -γ • f → ⁅x, v⁆ = c • v → ⁅x, w⁆ = (c - k * γ) • w := by
  obtain ⟨⟨z, u⟩, p⟩ := w938564 t n a
  obtain ⟨j, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact p j (by simpa using u)
  · obtain ⟨w, q, s⟩ := (w938564 t.symm n (k := -k) (by rw [neg_lie, a, neg_smul])).2 j (by simp [u])
    exact ⟨w, q, fun x γ c b d g => by rw [s x (-γ) c d (by rwa [neg_neg]) g, neg_mul_neg]⟩
theorem w959523 {ι : Type} (s : Finset ι) (H : ι → L) (a : ∀ i j, ⁅H i, H j⁆ = 0) (U : Submodule ℂ V) (n : U ≠ ⊥)
    (b : ∀ i, ∀ v ∈ U, ⁅H i, v⁆ ∈ U) : ∃ v ∈ U, v ≠ 0 ∧ ∀ i ∈ s, ∃ c : ℂ, ⁅H i, v⁆ = c • v := by
  classical
  induction s using Finset.induction generalizing U with
  | empty => simpa using U.ne_bot_iff.1 n
  | insert j s _ ih =>
    have := Submodule.nontrivial_iff_ne_bot.2 n
    obtain ⟨c, p⟩ := End.exists_eigenvalue ((toEnd ℂ L V (H j)).restrict (b j))
    obtain ⟨w, p⟩ := p.exists_hasEigenvector
    obtain ⟨v, m, z, q⟩ := ih (U ⊓ (toEnd ℂ L V (H j)).eigenspace c) ((Submodule.ne_bot_iff _).2 ⟨w, ⟨w.2,
      End.mem_eigenspace_iff.2 (congrArg Subtype.val p.apply_eq_smul)⟩, fun z => p.2 (Subtype.ext z)⟩) fun i v m =>
      ⟨b i v m.1, End.mem_eigenspace_iff.2 (by
        rw [toEnd_apply_apply, leibniz_lie, a, zero_lie, zero_add, show ⁅H j, v⁆ = _ from End.mem_eigenspace_iff.1 m.2, lie_smul])⟩
    exact ⟨v, m.1, z, Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨c, End.mem_eigenspace_iff.1 m.2⟩, q⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {E F : ι → L} (r : v667774 A E F) (t : ∀ i, A i i = 2)
  (ne : ∀ i, E i ≠ 0) {μ l : ι → ℤ}
variable (V A E F x μ l c) in
def w600207 (m : ι → ℤ) : Prop := ∃ w : V, w ≠ 0 ∧ (∀ j, ⁅⁅E j, F j⁆, w⁆ = (((l - m ᵥ* A) j : ℤ) : ℂ) • w) ∧
  ⁅x, w⁆ = (c - (m ⬝ᵥ μ : ℤ) * (2 * I)) • w
omit [DecidableEq ι] [FiniteDimensional ℂ V] [LieModule ℂ L V] in
theorem w600207.v224196 [LieModule ℂ L V] (s : ∀ w : V, ⁅x, ⁅x, w⁆⁆ = -w) {m m' : ι → ℤ} (a : w600207 V x c A E F μ l m)
    (b : w600207 V x c A E F μ l m') : (m - m') ⬝ᵥ μ ≤ 1 := by
  have k : ∀ m, w600207 V x c A E F μ l m → |c.im - (m ⬝ᵥ μ : ℤ) * 2| = 1 := fun m ⟨w, n, _, q⟩ => by
    have := s w
    rw [q, lie_smul, q, smul_smul, ← neg_one_smul ℂ w, ← I_mul_I] at this
    rcases mul_self_eq_mul_self_iff.1 (smul_left_injective ℂ n this) with u | u <;> have := congrArg im u <;> simp at this <;>
      simp [this]
  have p := abs_le.1 (k m a).le
  have q := abs_le.1 (k m' b).le
  rw [sub_dotProduct]
  exact Int.cast_le (R := ℝ).1 (by push_cast; linarith [p.1, q.2])
include r t ne
omit [Fintype ι] [DecidableEq ι] in
theorem v667774.v219263 (i : ι) : IsSl2Triple ⁅E i, F i⁆ (E i) (F i) :=
  ⟨fun z => ne i (by
    have := r.he i i
    rw [z, zero_lie, t, ← Int.cast_smul_eq_zsmul ℂ] at this
    simpa using this.symm), rfl, by simp [r.he, t, two_smul],
    by simp [r.hf, t, two_smul]⟩
omit [DecidableEq ι] in
theorem v667774.wt (i : ι) (z : toEnd ℂ L V (E i) ≠ 0) :
    ∃ l : ι → ℤ, l ≠ 0 ∧ ∃ v : V, v ≠ 0 ∧ ∀ j, ⁅⁅E j, F j⁆, v⁆ = (l j : ℂ) • v := by
  suffices ∃ U : Submodule ℂ V, U ≠ ⊥ ∧ (∀ j, ∀ v ∈ U, ⁅⁅E j, F j⁆, v⁆ ∈ U) ∧ ∀ v ∈ U, ⁅⁅E i, F i⁆, v⁆ = 0 → v = 0 by
    obtain ⟨U, a, b, d⟩ := this
    obtain ⟨v, m, n, q⟩ := w959523 Finset.univ _ (fun i j => r.v674267 j i) U a b
    choose c q using fun j => q j (Finset.mem_univ j)
    choose l u using fun j => (w938564 (r.v219263 t ne j) n (q j)).1
    exact ⟨l, fun y => n (d v m (by rw [q, u, y]; simp)), v, n, fun j => u j ▸ q j⟩
  let T := toEnd ℂ L V ⁅E i, F i⁆ + (2 : ℕ) • LinearMap.id
  have b : ∀ j (v : V), ⁅⁅E j, F j⁆, ⁅E i, v⁆⁆ = ⁅E i, ⁅⁅E j, F j⁆, v⁆ + A i j • v⁆ := fun j v => by
    rw [leibniz_lie, r.he, lie_add, zsmul_lie, lie_zsmul, add_comm]
  by_cases q : LinearMap.ker T = ⊥
  · have s : ∀ j, ∀ v ∈ LinearMap.range (toEnd ℂ L V (E i)), ⁅⁅E j, F j⁆, v⁆ ∈ LinearMap.range (toEnd ℂ L V (E i)) := by
      rintro j _ ⟨v, rfl⟩; exact ⟨_, (b j v).symm⟩
    refine ⟨_, mt LinearMap.range_eq_bot.1 z, s, fun v m y => congrArg Subtype.val ((injective_iff_map_eq_zero _).1
      ((LinearMap.injective_iff_surjective (f := (toEnd ℂ L V ⁅E i, F i⁆).restrict (s i))).2 ?_) ⟨v, m⟩ (Subtype.ext y))⟩
    rintro ⟨_, v, rfl⟩
    obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.1 (LinearMap.ker_eq_bot_iff_range_eq_top.1 q) v
    exact ⟨⟨_, v, rfl⟩, Subtype.ext ((b i v).trans (by rw [t, two_smul, ← two_smul ℕ]; rfl))⟩
  · refine ⟨_, q, fun j v (m : ⁅⁅E i, F i⁆, v⁆ + (2 : ℕ) • v = 0) =>
      show ⁅⁅E i, F i⁆, ⁅⁅E j, F j⁆, v⁆⁆ + (2 : ℕ) • ⁅⁅E j, F j⁆, v⁆ = 0 from ?_, fun v (m : ⁅⁅E i, F i⁆, v⁆ + (2 : ℕ) • v = 0) y => ?_⟩
    · rw [leibniz_lie, r.v674267, zero_lie, zero_add, ← lie_nsmul, ← lie_add, m, lie_zero]
    · simpa [y, ← Nat.cast_smul_eq_nsmul ℂ] using m
variable (a : ∀ i, ⁅x, E i⁆ = (μ i * (2 * I)) • E i ∧ ⁅x, F i⁆ = -(μ i * (2 * I)) • F i)
include a
omit r t ne [DecidableEq ι] in
theorem w600207.z (n : v ≠ 0) (q : ∀ j, ⁅⁅E j, F j⁆, v⁆ = (l j : ℂ) • v) : ∃ c, w600207 V x c A E F μ l 0 := by
  obtain ⟨w, m, z, p⟩ := w959523 {0} (fun _ : ℕ => x) (fun _ _ => lie_self x) (⨅ j, (toEnd ℂ L V ⁅E j, F j⁆).eigenspace (l j))
    ((Submodule.ne_bot_iff _).2 ⟨v, (Submodule.mem_iInf _).2 fun j => End.mem_eigenspace_iff.2 (q j), n⟩) fun _ w m =>
    (Submodule.mem_iInf _).2 fun j => End.mem_eigenspace_iff.2 (by
      rw [toEnd_apply_apply, leibniz_lie, ← lie_skew, leibniz_lie x (E j), (a j).1, (a j).2,
        show ⁅⁅E j, F j⁆, w⁆ = _ from End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 m j)]
      simp)
  obtain ⟨c, p⟩ := p 0 (by simp)
  exact ⟨c, w, z, fun j => by rw [zero_vecMul, sub_zero]; exact End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 m j),
    by simpa using p⟩
theorem w600207.s {m : ι → ℤ} (b : w600207 V x c A E F μ l m) (i : ι) : w600207 V x c A E F μ l (m + Pi.single i ((l - m ᵥ* A) i)) := by
  obtain ⟨w, n, p, q⟩ := b
  obtain ⟨w, n, s⟩ := v791119 (r.v219263 t ne i) n (p i)
  refine ⟨w, n, fun j => (s _ (A i j) _ (by rw [r.he, Int.cast_smul_eq_zsmul]) (by
    rw [r.hf, ← Int.cast_neg, Int.cast_smul_eq_zsmul]) (p j)).trans ?_, (s _ _ _ (a i).1 (a i).2 q).trans ?_⟩ <;> congr 1 <;>
    simp [add_vecMul] <;> ring
end w581521.LT.M
