module
public import P.M21319
public import P.M02695
public import P.M35296

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

namespace w956602

theorem w040616 (T : v556251) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [v747052.Sub.v186788, v747052.Sub.v836936]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  convert Submodule.add_mem_sup (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩) (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [v089970, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem w331781 {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    v675756 ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := w282934 ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, w282934, ih, w487452, Nat.cast_succ, add_smul, one_smul]

theorem w068169 (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem w660716 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω (a + b) S ≤ w711097 T ω a S ⊔ w711097 T ω b S := by
  classical
  simp only [w711097, w796711]
  rw [add_smul, w282934]
  exact w040616 T _ _ S

theorem w781127 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω (a * b) S = w711097 T ω a (w711097 T ω b S) := by
  classical
  simp only [w711097, w796711]
  rw [v747052.Sub.v708928, ← w919850, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem w326328 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.v001542 P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    w711097 T ω (n : O) S = T.w857491 (padicValInt P n) S := by
  classical
  simp only [w711097, w796711]
  rw [w331781]
  exact hT S hS n (by exact_mod_cast hn)

theorem w418286 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    w711097 T ω a S ∈ T.C (κ × D) := T.w944867 _ S hS

theorem w266699 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    w711097 T ω a S ≤ w711097 T ω a S' := v747052.Sub.v146988 _ h

theorem w744615 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    w711097 T ω a (S ⊔ S') = w711097 T ω a S ⊔ w711097 T ω a S' := v747052.Sub.v732127 _ _ _

theorem w229794 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    w711097 T ω a (T.w857491 r S) = T.w857491 r (w711097 T ω a S) :=
  (v556251.w956639 r _ hS).symm

theorem w594905 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    w711097 T ω a S ≤ T.o.pow (κ × D) := v517067.w112036 _ h

theorem w331534 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.v001542 P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    w711097 T ω c S ≤ T.w857491 N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := w418286 T ω y hS
  rw [mul_comm, ← Nat.cast_pow, w781127, w326328 T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    w068169]
  exact (v556251.w369498 _ hy v556251.w909028).2 (w594905 T ω y ho)

theorem w256489 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.v001542 P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    w711097 T ω c (u κ) ≤ T.w857491 N (T.o.pow (κ × D)) := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  calc w711097 T ω c (u κ)
      ≤ w711097 T ω c (w711097 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.w857491 N (T.o.pow (κ × D))) :=
        w266699 T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = w711097 T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.w857491 N (w711097 T ω c (T.o.pow (κ × D))) := by
        rw [w744615, w781127, w229794 T ω c _ w189081]
    _ ≤ T.w857491 N (T.o.pow (κ × D)) :=
        sup_le (w331534 T ω hT hc w189081 le_rfl)
          ((v556251.w369498 _ (w418286 T ω c w189081) w189081).2 (w594905 T ω c le_rfl))

end w956602

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open w956602 in
theorem w295307 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : w937777 T ω S) (φ : ℝ) (hle : S ≤ T.w857491 (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    w711097 T ω a S ≤ w711097 T ω b S := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  have w682161 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine v556251.w733473 (w418286 T ω a hS) (w418286 T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : w711097 T ω x S ≤ T.w857491 n (T.o.pow (κ × D)) :=
    calc w711097 T ω x S ≤ w711097 T ω x (T.w857491 (-φ) (u κ)) := w266699 T ω x hle
      _ = T.w857491 (-φ) (w711097 T ω x (u κ)) := w229794 T ω x _ w682161
      _ ≤ T.w857491 (-φ) (T.w857491 ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (v556251.w369498 _ (w418286 T ω x w682161) (T.w647272 _ _ w189081)).2 (w256489 T ω hT hu hx)
      _ = T.w857491 (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (v556251.w571527 _ _ w189081).symm
      _ ≤ T.w857491 n (T.o.pow (κ × D)) :=
          v556251.w884251 (by push_cast; linarith [Nat.le_ceil φ]) w189081
  simp only [v556251.w247121]
  calc w711097 T ω (b * c + x) S ≤ w711097 T ω (b * c) S ⊔ w711097 T ω x S := w660716 T ω _ _ S
    _ ≤ w711097 T ω b S ⊔ T.w857491 n (T.o.pow (κ × D)) := by
        rw [w781127]
        exact sup_le_sup (w266699 T ω b (hst c)) hxS

end w883580.Field
