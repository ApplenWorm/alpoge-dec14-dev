import P.M31103
import P.M19542
import P.M08029

set_option autoImplicit false
noncomputable section
namespace w872523.P.w730902
open Matrix
open scoped Kronecker
open w810138.w645496 (w870640)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w492576 {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem w013105 {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : w581521.w418758.v231836 e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [w581521.w418758.w389470, w492576]

theorem w697145 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem w335847 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem w505870 {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem w632822 {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    v930430 R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => v930430 R a).submatrix id c := by
  ext; simp only [v930430, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : w870640) (L : w911996 (w409063 k) ι) (hm : w704268 k L) : w704268 k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, w513829, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := w581521.w418758.w739274 ε hs
  refine ⟨_, w581521.w418758.v231836 ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (w581521.w418758.w221971 ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← w581521.w418758.w589499 ε ℚ, ← w513829, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w013105, w632822, transpose_submatrix, blockDiagonal_transpose, w335847, w505870]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, w013105, w632822, Matrix.mul_neg, submatrix_mul_equiv, w697145]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * v930430 ℝ (φ i)) = -(fun _ : κ => v930430 ℝ (φ i) * w810138.w040329 τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨w581521.w418758.v231836 (w581521.w418758.w221971 ε) w603599 u, ⟨fun N => w581521.w418758.v231836 (w581521.w418758.w221971 ε) ℤ (u' N),
      w581521.w418758.w368214 ε w810138.w550940 hM, fun N => ?_⟩, fun i => ?_⟩
    · show (w581521.w418758.v231836 _ w603599 u).map (fun x : w603599 => x.1 N) = (w581521.w418758.v231836 _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [w581521.w418758.w148581 (w581521.w418758.w221971 ε) (fun x : w603599 => x.1 N) rfl u, w581521.w418758.w148581 (w581521.w418758.w221971 ε) _ Int.cast_zero (u' N)]
      exact congrArg (w581521.w418758.v231836 (w581521.w418758.w221971 ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [w013105, w632822, submatrix_mul_equiv, w697145]
      simp only [← blockDiagonal_mul, hu i]

end w872523.P.w730902

theorem w872523.P.w672774 (w210557 : w872523.w023956) : w872523.w480319 := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => w872523.P.w730902.w199353 w210557 k L L' hi hm, w872523.P.w730902.pow k L⟩
