module

public import P.M75720
public import P.M16265

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w526214

open Polynomial w621536

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)
  {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A] (φ : K →ₐ[k] A)

theorem w458233 (f g : w708171 Y) : v812463 Y (f * g) = w438611 𝓑 (v812463 Y f) (v812463 Y g) :=
  w053504 Y (by rw [← w314262, w550489, w550489]; rfl)

theorem w080381 (f g : w708171 Y) : v812463 Y (f + g) = v812463 Y f + v812463 Y g :=
  w053504 Y (by rw [w952185, w550489, w550489]; rfl)

theorem w994278 (c : P.L) :
    v812463 Y (algebraMap P.L (w708171 Y) c) = fun l => if l = 0 then C c else 0 :=
  w053504 Y (by rw [w352870]; rfl)

def w583739 : w708171 Y →ₐ[P.L] A where
  toFun f := v248192 𝓑 φ (v812463 Y f)
  map_one' := by
    rw [← map_one (algebraMap P.L (w708171 Y)), w994278, w352870, map_one]
  map_mul' f g := by rw [w458233, w314262]
  map_zero' := by
    rw [← map_zero (algebraMap P.L (w708171 Y)), w994278, w352870, map_zero]
  map_add' f g := by rw [w080381, w952185]
  commutes' c := by rw [w994278, w352870]

theorem w762928 (a : Fin (𝓑.m + 1) → P.L[X]) (h : v248192 𝓑 Y.y a ∈ w708171 Y) :
    w583739 Y φ ⟨_, h⟩ = v248192 𝓑 φ a := by
  change v248192 𝓑 φ (v812463 Y ⟨_, h⟩) = _
  rw [w053504 Y rfl]

theorem w160215 (l : Fin (𝓑.m + 1)) : w583739 Y φ ⟨_, w168279 Y l⟩ = φ (𝓑.ω l) := by
  have h : v248192 𝓑 Y.y (fun j => if j = l then (1 : P.L[X]) else 0) = Y.y (𝓑.ω l) := by
    rw [v248192, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h' : v248192 𝓑 φ (fun j => if j = l then (1 : P.L[X]) else 0) = φ (𝓑.ω l) := by
    rw [v248192, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [← h', ← w762928 Y φ _ (h ▸ w168279 Y l)]
  congr 1
  exact Subtype.ext h.symm

theorem w873779 (q : P.L[X]) : w583739 Y φ ⟨_, w713358 Y q⟩ = aeval (φ 𝓑.t) q := by
  rw [← w092956 𝓑 φ q, ← w762928 Y φ _ ((w092956 𝓑 Y.y q).symm ▸ w713358 Y q)]
  congr 1
  exact Subtype.ext (w092956 𝓑 Y.y q).symm

theorem w400843 {A' : Type} [CommRing A'] [Algebra k A'] [Algebra P.L A'] [IsScalarTower k P.L A']
    (ψ : A →ₐ[P.L] A') (φ' : K →ₐ[k] A') (h : ∀ f, ψ (φ f) = φ' f) (f : w708171 Y) :
    ψ (w583739 Y φ f) = w583739 Y φ' f := by
  change ψ (v248192 𝓑 φ _) = v248192 𝓑 φ' _
  simp only [v248192, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algHom_apply, h]

def v080867 (p : 𝓑.v185394 ⊕ ι) : w708171 Y →ₐ[P.L] P.L := w583739 Y (P.x p)

def v393700 (p : 𝓑.v185394 ⊕ ι) : w708171 Y →ₐ[P.L] PowerSeries P.L := w583739 Y (w295682.w731897 𝓑.D (P.x p))

theorem w940111 (p : 𝓑.v185394 ⊕ ι) (f : w708171 Y) :
    PowerSeries.constantCoeff (v393700 Y p f) = v080867 Y p f := by
  let ψ : PowerSeries P.L →ₐ[P.L] P.L :=
    { PowerSeries.constantCoeff with commutes' := fun c => by simp }
  exact w400843 Y (w295682.w731897 𝓑.D (P.x p)) ψ (P.x p)
    (fun g => by
      change PowerSeries.constantCoeff _ = _
      simp [w295682.w501719, w295682.w186983]) f

end w526214
end w387988.w897473
