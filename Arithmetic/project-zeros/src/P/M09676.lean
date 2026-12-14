module
public import P.M21319
public import P.M02695

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w481121 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [v747052.Sub.v998217] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [w830422, Finset.sum_apply]

theorem w586772 (S : T.Sub (κ × D)) : w711097 T ω 1 S = S := by
  classical
  show v747052.Sub.map _ _ = _
  rw [one_smul, w487452, v747052.Sub.v117787]

theorem w122323 {R : Type} [CommRing R] {M : v747052 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [v747052.Sub.v186788, v747052.Sub.v836936]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w228837]
  exact Submodule.add_mem_sup (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩) (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩)

theorem w777612 (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω (a + b) S ≤ w711097 T ω a S ⊔ w711097 T ω b S := by
  classical
  show v747052.Sub.map _ _ ≤ v747052.Sub.map _ _ ⊔ v747052.Sub.map _ _
  rw [add_smul, w282934]
  exact w122323 _ _ S

theorem w353185 (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω a (w711097 T ω b S) = w711097 T ω (a * b) S := by
  classical
  show v747052.Sub.map _ (v747052.Sub.map _ _) = v747052.Sub.map _ _
  rw [v747052.Sub.v708928, ← w919850]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem w552217 [DecidableEq D] (q : ℤ) :
    v675756 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← w487452 ω]
  exact map_zsmul (AddMonoidHom.mk' (v675756 ω (ι := κ) (κ := κ)) (w282934 ω)) q 1

theorem w208926 (a : O) (r : ℝ) :
    w711097 T ω a (T.w857491 r (T.o.pow (κ × D))) ≤ T.w857491 r (T.o.pow (κ × D)) := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  show v747052.Sub.map _ _ ≤ _
  rw [← v556251.w956639 r _ w189081]
  exact (v556251.w369498 r (T.w944867 _ _ w189081) w189081).2 (w481121 T _)

theorem w727941 {p : ℕ} (hp : p.Prime) (hT : T.v001542 p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    w711097 T ω c (T.o.pow (κ × D)) ≤ T.w857491 (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  have w385885 : w711097 T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.w944867 _ _ w189081
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ w385885 _ hq
  have w573381 : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : w711097 T ω (((p : ℤ) ^ N : ℤ) : O) (w711097 T ω d (T.o.pow (κ × D))) =
      T.w857491 (N : ℝ) (w711097 T ω d (T.o.pow (κ × D))) := by
    show v747052.Sub.map _ _ = _
    rw [w552217, key, w573381]
  rw [mul_comm, ← w353185, hP, e1]
  exact (v556251.w369498 _ w385885 w189081).2 (w481121 T _)

theorem w902821 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : w581611 T ω ε u) (N : ℕ) :
    u κ ≤ w711097 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem w805499 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  have w187776 : T.w857491 ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact v556251.w033000 w189081
  exact (w902821 T ω hu 0).trans (sup_le (w481121 T _) w187776.le)

theorem w247350 {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : w581611 T ω ε u) : w937777 T ω (u κ) := by
  intro a
  have w682161 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine v556251.w733473 (T.w944867 _ _ w682161) w682161 fun n => ?_
  show _ ≤ u κ ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : w711097 T ω a (u κ) ≤ w711097 T ω a (w711097 T ω (ε n) (T.o.pow (κ × D))) ⊔
      w711097 T ω a (T.w857491 (n : ℝ) (T.o.pow (κ × D))) :=
    (v747052.Sub.v146988 _ (w902821 T ω hu n)).trans (v747052.Sub.v732127 _ _ _).le
  refine h1.trans (sup_le_sup ?_ (w208926 T ω a _))
  rw [w353185, mul_comm, ← w353185]
  exact v747052.Sub.v146988 _ (w481121 T _)

theorem w463971 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) :
    T.v229830 (u κ) ∧ w937777 T ω (u κ) := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  have w682161 : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := w805499 T ω hu
  refine ⟨⟨w682161, huo, fun t ht => ?_⟩, w247350 T ω hu⟩
  have w763924 : T.w857491 t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.w647272 t _ w189081
  have hSC : u κ ⊓ T.w857491 t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed w682161 w763924
  have w911481 : T.w857491 t (u κ) ∈ T.C (κ × D) := T.w647272 t _ w682161
  refine le_antisymm ?_ (le_inf (T.w181628 t ht _ w682161) ((v556251.w369498 t w682161 w189081).2 huo))
  refine v556251.w733473 hSC w911481 fun n => ?_
  show _ ≤ T.w857491 t (u κ) ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.w857491 t (T.o.pow (κ × D)) with hS
  have w929843 : T.w857491 (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.w647272 _ _ w189081
  have w355375 : w711097 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.w944867 _ _ w189081
  have w168253 : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : w711097 T ω (1 - ε n) S ≤ T.w857491 (n : ℝ) (T.o.pow (κ × D)) := by
    refine (v747052.Sub.v146988 _ (inf_le_left.trans (w902821 T ω hu n))).trans ?_
    refine (v747052.Sub.v732127 _ _ _).le.trans (sup_le ?_ (w208926 T ω _ _))
    show w711097 T ω (1 - ε n) (w711097 T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [w353185, mul_comm]
    exact w727941 T ω P.prop hT n w168253
  have hA : w711097 T ω (ε n) S ≤ T.w857491 t (u κ) ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : w711097 T ω (ε n) S ≤ T.w857491 t (w711097 T ω (ε n) (T.o.pow (κ × D))) := by
      refine (v747052.Sub.v146988 _ inf_le_right).trans (le_of_eq ?_)
      exact (v556251.w956639 t _ w189081).symm
    have h2 : T.w857491 t (w711097 T ω (ε n) (T.o.pow (κ × D))) ≤
        T.w857491 t (u κ ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D))) :=
      (v556251.w369498 t w355375 ((T.C (κ × D)).supClosed w682161 w929843)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.w857491 t (u κ ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D))) ≤
        T.w857491 t (u κ) ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D)) := by
      rw [v556251.w268126 t w682161 w929843, ← v556251.w571527 t _ w189081]
      exact sup_le_sup_left (v556251.w884251 (by linarith) w189081) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ w711097 T ω (ε n) S ⊔ w711097 T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = w711097 T ω (ε n + (1 - ε n)) S := by rw [h1, w586772]
      _ ≤ _ := w777612 T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end w883580.Field
