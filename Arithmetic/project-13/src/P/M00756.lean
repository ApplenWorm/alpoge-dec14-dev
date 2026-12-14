import P.M22051

open scoped ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F}
namespace w145946

private theorem v632489 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : (B.pl ℓ).T.tov747052.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.w687794 ℓ (1 : Matrix ι ι ℤ) X
  rw [v747052.Sub.v117787] at h
  simpa [w837720] using h

private theorem w560156 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (w654578 : t' * t = 1) (X : (B.pl ℓ).T.tov747052.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, w654578, v632489]

private theorem w296820 (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.tov747052.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def w566756 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (w654578 : t' * t = 1) : (B.pl ℓ).T.tov747052.Sub ι ≃o (B.pl ℓ).T.tov747052.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := w560156 ℓ w654578
  right_inv := w560156 ℓ (mul_eq_one_comm.1 w654578)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, w296820 ℓ t⟩
    simpa only [Equiv.coe_fn_mk, w560156 ℓ w654578] using w296820 ℓ t' h

private theorem w536965 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (w654578 : t' * t = 1) (S : B.M.Sub ι) : B.w199037 ℓ (S.map (v341367 t)) = B.op ℓ t (B.w199037 ℓ S) := by
  refine le_antisymm ?_ (B.w432884 ℓ t S)
  have hS : (S.map (v341367 t)).map (v341367 t') = S := by
    rw [v747052.Sub.v708928, v341367, v341367, ← Matrix.map_mul, w654578,
        Matrix.map_one _ (map_zero _) (map_one _),
      v747052.Sub.v117787]
  calc B.w199037 ℓ (S.map (v341367 t))
      = B.op ℓ t (B.op ℓ t' (B.w199037 ℓ (S.map (v341367 t)))) :=
        (w560156 ℓ (mul_eq_one_comm.1 w654578) _).symm
    _ ≤ B.op ℓ t (B.w199037 ℓ ((S.map (v341367 t)).map (v341367 t'))) := w296820 ℓ t (B.w432884 ℓ t' _)
    _ = B.op ℓ t (B.w199037 ℓ S) := by rw [hS]

private theorem w475003 (h : w145946 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (w654578 : t' * t = 1) (X Y : (B.pl ℓ).T.tov747052.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.w473637 ℓ t X Y) ?_
  have := h.w473637 ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [w560156 ℓ w654578, w560156 ℓ w654578] at this

private theorem v627896 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (w654578 : t' * t = 1) (n : B.X ℓ) (hn : B.v776336 ℓ n) : B.op ℓ t (n.pt.1.pow ι) =
        n.pt.1.pow ι := by
  refine le_antisymm (B.w336883 ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) :=
        (w560156 ℓ (mul_eq_one_comm.1 w654578) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := w296820 ℓ t (B.w336883 ℓ t' n hn)

theorem w156650 (h : w145946 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (w654578 : t' * t = 1) (hn : B.v776336 ℓ n) :
    B.w689796 ℓ (S.map (v341367 t) : B.M.Sub ι) n = B.w689796 ℓ S n := by
  have hX := (B.w087250 ℓ S).1.1
  unfold w585747.w689796 v556251.w605439
  rw [w536965 ℓ w654578]
  congr 1
  funext φ
  unfold v556251.v498322
  rw [← h.w259108 ℓ t (-φ) hX]
  conv_lhs => rw [← v627896 ℓ w654578 n hn]
  have hinf := (w566756 ℓ w654578).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.w857491 (-φ) (B.w199037 ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, w475003 h ℓ w654578, w475003 h ℓ w654578]

end w145946

end w439130.w906888
