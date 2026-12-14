import P.M26491

noncomputable section

namespace w403962.w957938
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w112227 {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : w759676.w330045 K n ζ} {R' : w759676.w330045 K n (Option ζ)}
    (w000881 : ∀ (S : Type) [Field S] [Algebra K S] (x : w300491 p (Option ζ) S) (y : w300491 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : w300491 p (Option ζ) A) (y : w300491 p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((w300491.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [w968919, w000881, hc, map_mul, map_pow, map_pow, w968919]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [w300491.map, hx, map_mul]

theorem w053501 (w564485 : w759676.w025335) : w383949 := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', w795580, -, w000881⟩ := (w564485 p K n).2.2.2.2 k R hn hR
  refine ⟨R', w795580, fun S _ _ x y => ?_⟩
  let u : w300491 p (Option ζ) (w759676.w330045 K n (Option ζ)) := w317477 p (fun _ => n) K
  let v : w300491 p ζ (w759676.w330045 K n (Option ζ)) := fun w => u (some w)
  let u' : w300491 p (Option ζ) (w759676.w330045 K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : v973332 fun _ : Option ζ => n) := by
    simp [u, w317477, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    w112227 w000881 u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : w300491 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    w920867 (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [w968919]
    refine congrArg
        (fun f : w759676.w330045 K n (Option ζ) →ₐ[K] S => f R') (w480998 fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (w300491.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : w759676.w330045 K n ζ →ₐ[K] S => f R) (w480998 fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact w695311 z _
  rw [hx, key, map_mul, map_pow, map_pow, w968919, hy, hψ]

end w403962.w957938
