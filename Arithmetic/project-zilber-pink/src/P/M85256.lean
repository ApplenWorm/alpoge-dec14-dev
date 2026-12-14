module
public import P.M06456

@[expose] public section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973 v483322 v462320)

theorem w895729 : w046125 := by
  intro w564485 p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', w795580, -, w000881⟩ := (w564485 p K n).2.2.2.2 k R hn hR
  refine ⟨R', w795580, ?_⟩
  let u : w300491 p (Option ζ) (w007973 K n (Option ζ)) := w317477 p (fun _ : Option ζ => n) K
  let Y : w300491 p ζ (w007973 K n (Option ζ)) := fun w => u (some w)
  let x' : w300491 p (Option ζ) (w007973 K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : v973332 fun _ : Option ζ => n) := by
    simp [u, w317477, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (w007973 K n (Option ζ))) :=
      ((algebraMap (w007973 K n (Option ζ)) (FractionRing (w007973 K n (Option ζ)))).comp
        (algebraMap K (w007973 K n (Option ζ)))).toAlgebra
    let φ : w007973 K n (Option ζ) →ₐ[K] FractionRing (w007973 K n (Option ζ)) :=
      { algebraMap (w007973 K n (Option ζ)) (FractionRing (w007973 K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (w007973 K n (Option ζ)) (FractionRing (w007973 K n (Option ζ))) h
    have e0 :
        (w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x' (some w) =
        w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x' none *
          w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) (x' none) *
          WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [w968919, w000881 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, w968919]
  intro S _ _ x y
  let z : w300491 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : w007973 K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact w920867 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [w968919, map_mul, map_pow, map_pow, w968919] at h1
  have e1 : ev K _ (w300491.map (ψ : w007973 K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : w007973 K n (Option ζ) →ₐ[K] S => f R') (w480998 fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : w007973 K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : w007973 K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (w300491.map (ψ : w007973 K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : w007973 K n ζ →ₐ[K] S => f R) (w480998 fun w => hu (some w))
  have w694113 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact w695311 z _
  rw [e1, e2, w694113] at h1
  exact h1

end w439130.V.v621234
