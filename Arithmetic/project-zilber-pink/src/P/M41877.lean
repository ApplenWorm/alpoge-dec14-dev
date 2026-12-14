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

theorem w683476 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [v747052.Sub.v998217] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [w830422, Finset.sum_apply]

theorem w275404 (S : T.Sub (κ × D)) : w711097 T ω 1 S = S := by
  classical
  show v747052.Sub.map _ _ = _
  rw [one_smul, w487452, v747052.Sub.v117787]

theorem w079240 {R : Type} [CommRing R] {M : v747052 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [v747052.Sub.v186788, v747052.Sub.v836936]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w228837]
  exact Submodule.add_mem_sup (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩) (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩)

theorem w499355 (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω (a + b) S ≤ w711097 T ω a S ⊔ w711097 T ω b S := by
  classical
  show v747052.Sub.map _ _ ≤ v747052.Sub.map _ _ ⊔ v747052.Sub.map _ _
  rw [add_smul, w282934]
  exact w079240 _ _ S

theorem w933811 (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω a (w711097 T ω b S) = w711097 T ω (a * b) S := by
  classical
  show v747052.Sub.map _ (v747052.Sub.map _ _) = v747052.Sub.map _ _
  rw [v747052.Sub.v708928, ← w919850]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem w628848 [DecidableEq D] (q : ℤ) :
    v675756 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← w487452 ω]
  exact map_zsmul (AddMonoidHom.mk' (v675756 ω (ι := κ) (κ := κ)) (w282934 ω)) q 1

theorem w629664 (a : O) (r : ℝ) :
    w711097 T ω a (T.w857491 r (T.o.pow (κ × D))) ≤ T.w857491 r (T.o.pow (κ × D)) := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  show v747052.Sub.map _ _ ≤ _
  rw [← v556251.w956639 r _ w189081]
  exact (v556251.w369498 r (T.w944867 _ _ w189081) w189081).2 (w683476 T _)

theorem w917581 {p : ℕ} (hp : p.Prime) (hT : T.v001542 p) (N : ℕ) {c : O}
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
    rw [w628848, key, w573381]
  rw [mul_comm, ← w933811, hP, e1]
  exact (v556251.w369498 _ w385885 w189081).2 (w683476 T _)

theorem w078285 {P : Nat.Primes} (hT : T.v001542 P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    w711097 T ω a (w711097 T ω b (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D))) ≤
      T.w857491 (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : w711097 T ω a (w711097 T ω b (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D))) =
      w711097 T ω a (w711097 T ω b (T.o.pow (κ × D))) ⊔ w711097 T ω a (T.w857491 (N : ℝ) (T.o.pow (κ × D))) :=
    v747052.Sub.v732127 _ _ _
  rw [hsup, w933811]
  exact sup_le (w917581 T ω P.prop hT N hab) (w629664 T ω a _)

theorem w980508 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  obtain ⟨w682161, huw⟩ := hu κ
  obtain ⟨w660051, w379588⟩ := hu' κ
  have w168253 : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have w293086 : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact w168253 N
  have hwu : ∀ N : ℕ, u κ ≤ w711097 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have w020452 : ∀ N : ℕ, u' κ ≤ w711097 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (w379588 N).le
  have w187776 : T.w857491 ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact v556251.w033000 w189081
  have w324163 : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (w683476 T _) w187776.le)
  have w412256 : u' κ ≤ T.o.pow (κ × D) :=
    (w020452 0).trans (sup_le (w683476 T _) w187776.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ w711097 T ω (ε N) S ⊔ w711097 T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = w711097 T ω (ε N + (1 - ε N)) S := by rw [h1, w275404]
      _ ≤ _ := w499355 T ω _ _ S
  refine ⟨le_antisymm (sup_le w324163 w412256) ?_, ?_⟩
  · refine v556251.w733473 w189081 ((T.C (κ × D)).supClosed w682161 w660051) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((w379588 n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed w682161 w660051
    refine le_antisymm (v556251.w733473 hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.w857491 (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (v747052.Sub.v146988 _ (inf_le_right.trans (w020452 n))).trans
        (w078285 T ω hT n (w168253 n))
    · exact (v747052.Sub.v146988 _ (inf_le_left.trans (hwu n))).trans
        (w078285 T ω hT n (w293086 n))

end w883580.Field
