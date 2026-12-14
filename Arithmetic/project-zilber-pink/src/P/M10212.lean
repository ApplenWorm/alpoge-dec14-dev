module
public import P.M21319
public import P.M02695
public import P.M35296

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w748796 (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    w796711 T ω t (w711097 T ω c (T.o.pow (κ × D)) ⊔ T.w857491 N (T.o.pow (κ × D))) ≤
      w711097 T ω c (T.o.pow (κ' × D)) ⊔ T.w857491 N (T.o.pow (κ' × D)) := by
  classical
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  have w011053 : T.o.pow (κ' × D) ∈ T.C (κ' × D) := v556251.w909028
  have hmo : (T.o.pow (κ × D)).map (v675756 ω t) ≤ T.o.pow (κ' × D) := v517067.w112036 _ le_rfl
  simp only [w711097, w796711]
  rw [v747052.Sub.v732127]
  refine sup_le_sup ?_ ?_
  · have e : v675756 ω t * v675756 ω (c • (1 : Matrix κ κ O)) = v675756 ω (c • (1 : Matrix κ' κ' O)) * v675756 ω t := by
      rw [← w919850, ← w919850, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [v747052.Sub.v708928, e, ← v747052.Sub.v708928]
    exact v747052.Sub.v146988 _ hmo
  · rw [← v556251.w956639 _ _ w189081]
    exact (v556251.w369498 _ (T.w944867 _ _ w189081) w011053).2 hmo

theorem w536938 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) (t : Matrix κ' κ O) :
    w796711 T ω t (u κ) ≤ u κ' := by
  have w682161 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine v556251.w733473 (T.w944867 _ _ w682161) (hu κ').1 fun n => ?_
  simp only [v556251.w247121]
  rw [(hu κ').2 n]
  calc w796711 T ω t (u κ) ≤ w796711 T ω t (u κ ⊔ T.w857491 n (T.o.pow (κ × D))) :=
        v747052.Sub.v146988 _ le_sup_left
    _ = w796711 T ω t (w711097 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.w857491 n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := w748796 T ω t (ε n) n

theorem w691215 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.w696799 Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have w189081 : T.o.pow (κ × D) ∈ T.C (κ × D) := v556251.w909028
  have w682161 : u κ ∈ T.C (κ × D) := (hu κ).1
  have w567300 : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ w682161
  have w054873 : ∀ n : ℕ, T.w247121 n (a.app g (u κ)) = T.w247121 n (u κ) := by
    intro n
    have w357838 : T.w857491 n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.w647272 _ _ w189081
    have hsC : w711097 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.w944867 _ _ w189081
    simp only [v556251.w247121]
    calc a.app g (u κ) ⊔ T.w857491 n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.w857491 n (T.o.pow (κ × D))) := by
          rw [a.sup g _ w682161 _ w357838, a.w103770]
      _ = a.app g (w711097 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.w857491 n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = w711097 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.w857491 n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ w357838, a.w103770]
          congr 1
          simp only [w711097, w796711]
          rw [a.map g _ _ w189081, a.o g]
      _ = u κ ⊔ T.w857491 n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (v556251.w733473 w567300 w682161 fun n => (w054873 n).symm ▸ le_sup_left)
    (v556251.w733473 w682161 w567300 fun n => (w054873 n) ▸ le_sup_left)

end w883580.Field
