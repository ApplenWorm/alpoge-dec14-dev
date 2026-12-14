module
public import P.M21319

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem w222091 {ι μ : Type} (t s : Matrix μ ι O) : v675756 ω (t + s) = v675756 ω t + v675756 ω s := by
  ext p q
  simp [v675756, add_mul]

omit [Fintype D] in
theorem w745637 {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    v675756 ω ((m : O) • t) = m • v675756 ω t := by
  ext p q
  simp only [v675756, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem w725968 {R : Type} [CommRing R] {M : v747052 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [v747052.Sub.v186788, v747052.Sub.v836936, v747052.Sub.v279948, v747052.Sub.v279948, v747052.Sub.v279948]
  rintro y ⟨x, hx, rfl⟩
  rw [w515163, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem w538229 {R : Type} [CommRing R] {M : v747052 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [v747052.Sub.v186788] at h ⊢
  rw [v747052.Sub.v279948]
  rintro y ⟨x, hx, rfl⟩
  have hx' := v747052.Sub.v998217.1 (h hx)
  refine v747052.Sub.v998217.2 fun k => ?_
  have hsum : (fun _ : Unit => v089970 M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [w830422, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem w990292 (a : O) : w711097 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  w538229 _ le_rfl

theorem w008902 (a : O) : w711097 T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.w944867 _ _ v556251.w909028

theorem w514781 {P : Nat.Primes} (hT : T.v001542 P) (N : ℕ) (a c : O) :
    w711097 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      w711097 T ω a (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : w711097 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      w711097 T ω a (T.o.pow (κ × D)) ⊔ w711097 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold w711097 w796711
    rw [add_smul, w222091]
    exact w725968 _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have w841431 : w711097 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      v747052.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (w711097 T ω c (T.o.pow (κ × D))) := by
    unfold w711097 w796711
    rw [v747052.Sub.v708928, mul_smul, w745637, Matrix.smul_mul, Matrix.one_mul]
  have w107972 : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [w841431, hT _ (w008902 T ω c) _ hm, w107972]
  exact (v556251.w369498 _ (w008902 T ω c) v556251.w909028).2 (w990292 T ω c)

theorem w155624 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) =
      w711097 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have w424931 : ∀ N : ℕ, w711097 T ω (ε (N + 1)) o ⊔ T.w857491 (N : ℝ) o = w711097 T ω (ε N) o ⊔ T.w857491 (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ w514781 T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact w514781 T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => w711097 T ω (ε N) o ⊔ T.w857491 (N : ℝ) o)
    (fun N => T.w830435 _ _ (w008902 T ω (ε N)))
    (fun N => by
      have hle : T.w857491 ((N + 1 : ℕ) : ℝ) o ≤ T.w857491 (N : ℝ) o :=
        v556251.w884251 (by push_cast; linarith) v556251.w909028
      show _ = w711097 T ω (ε (N + 1)) o ⊔ T.w857491 ((N + 1 : ℕ) : ℝ) o ⊔ T.w857491 (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, w424931])
  exact ⟨U, hU, hlim⟩

theorem w494330 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε) :
    ∃ u, w581611 T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@w155624 O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have w217862 := Classical.choose_spec (@w155624 O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨w217862.1, w217862.2⟩

end w883580.Field
