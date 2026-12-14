module

public import P.M96896

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w219305
open v747052 v747052.Sub w322504 w903466
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.w392143)

def w582376 (Y : Fin C.n → M.Sub ι) : C.w779923.Sub ι := w961244.v163401 C.w249132 (w306537 _ _) (w683382 Y)

theorem w623321 {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (w582376 C Y) = w683382 Y :=
  (w961244.w245937 _).trans (by
    rw [w876908, w876908, inf_eq_left.2 (w915278 ha), sup_eq_left.2 (w915278 hb)])

theorem w373321 (t : Matrix κ ι R) (X : C.w779923.Sub ι) : lift C (X.map t) =
    (lift C X).map (w190780 _ t) ⊔ w683382 fun j : Fin C.n => (C.c j.succ).pow κ :=
  (v205547 t X).trans (congrArg _ (w876908 _))

theorem w626915 (t : Matrix κ ι R) (X : C.w779923.Sub κ) : lift C (X.v663963 t) =
    (lift C X).v663963 (w190780 _ t) ⊓ w683382 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (w659900 t X).trans (congrArg _ (w876908 _))

abbrev v958648 (j : Fin C.n) : w322504.{u} R := M.w023390 _ _ (w405602 C j)

def w794665 (S : ∀ j, (v958648 C j).Sub ι) : C.w779923.Sub ι := w582376 C fun j => v834982 (S j)

theorem w798271 (S : ∀ j, (v958648 C j).Sub ι) : lift C (w794665 C S) = w683382 fun j => v834982 (S j) :=
  w623321 C (fun j => w543169 (S j)) fun j => w462574 (S j)

theorem w483038 (S T : ∀ j, (v958648 C j).Sub ι) : w794665 C (S ⊓ T) = w794665 C S ⊓ w794665 C T :=
  v253560 (by simp only [v451103, w798271, Pi.inf_apply, w754683, w297559])

theorem w626200 (S T : ∀ j, (v958648 C j).Sub ι) : w794665 C (S ⊔ T) = w794665 C S ⊔ w794665 C T :=
  v253560 (by simp only [v496914, w798271, Pi.sup_apply, w819697, w437535])

theorem w377703 : w794665 C (⊤ : ∀ j, (v958648 C j).Sub ι) = ⊤ :=
  v253560 (by simp only [v377980, w798271, Pi.top_apply, w433408])

theorem w509631 : w794665 C (⊥ : ∀ j, (v958648 C j).Sub ι) = ⊥ :=
  v253560 (by simp only [v693254, w798271, Pi.bot_apply, w535105])

theorem w071781 (t : Matrix κ ι R) (S : ∀ j, (v958648 C j).Sub ι) :
    w794665 C (fun j => (S j).map t) = (w794665 C S).map t :=
  v253560 (by simp only [w373321, w798271, w277115, w437535, w507480])

theorem w139979 (t : Matrix κ ι R) (S : ∀ j, (v958648 C j).Sub κ) :
    w794665 C (fun j => (S j).v663963 t) = (w794665 C S).v663963 t :=
  v253560 (by simp only [w626915, w798271, w278433, w297559, w016018])

theorem w072157 (S : ∀ j, (v958648 C j).Sub ι) : w553964 (w794665 C S) = ∑ j, w553964 (S j) := by
  simp only [w903508 C (w798271 C S), w718873]

theorem w261639 (S : M.Sub ι) : w794665 C (fun j => w991543 (w405602 C j) ι S) = C.w911254 ι S :=
  v253560 (by simp only [w798271, w645085, w704710]; rfl)

theorem w622392 {J : Type} {P : J → v747052.{u} R} {N : v747052.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.v663963 t (S j)) = (ψ κ S).v663963 t) :
    ∃ φ : (v747052.v361912 P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (w816899 S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (w596042 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (w156707 S)⟩
  · rw [← sup, ← w444222 A, ← w444222 B, ← w543126]; simp only [w156707]
  · dsimp only
    rw [← inf, ← w444222 A, ← w444222 B, ← w591502]; simp only [w156707]
  · dsimp only
    rw [← w302303, w156707, top]
  · dsimp only
    rw [← w326077, w156707, bot]
  · change ψ _ (w596042 (A.map t)) = (ψ _ (w596042 A)).map t
    rw [← map, ← w444222 A, ← w466645]; simp only [w156707]
  · change ψ _ (w596042 (A.v663963 t)) = (ψ _ (w596042 A)).v663963 t
    rw [← comap, ← w444222 A, ← w797968]; simp only [w156707]

theorem w220219 {J : Type} [Fintype J] {P : J → w322504.{u} R} (A : (w322504.v361912 P).Sub ι) :
    w553964 A = ∑ j, w553964 (M := P j) (w596042 A j) := by
  have bot : w596042 (N := fun j => (P j).tov747052) (⊥ : (w322504.v361912 P).Sub ι) = ⊥ :=
    (congrArg w596042 w326077.symm).trans (w156707 _)
  refine (ENNReal.toReal_sum fun j _ => w306537 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (w596042 A j) B).toReal) (congrFun bot j)

theorem w789160 : ∃ φ : (w322504.v361912 fun j => M.w023390 _ _ (w405602 C j)).tov747052.Hom C.w779923.tov747052, w289513 φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (w816899 fun j => w991543 (w405602 C j) ι S) = C.w911254 ι S := by
  obtain ⟨φ, hφ⟩ := w622392 (P := fun j => (v958648 C j).tov747052) (N := C.w779923.tov747052) (fun ι _ => w794665 C)
    (fun _ _ => w483038 C) (fun _ _ => w626200 C) (fun _ _ => w377703 C) (fun _ _ => w509631 C)
    (fun _ _ _ _ => w071781 C) fun _ _ _ _ => w139979 C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (w261639 C S)⟩
  have e : φ.app ι A = w794665 C (w596042 A) := (congrArg _ (w444222 A).symm).trans (hφ ι _)
  exact (congrArg w553964 e).trans ((w072157 C _).trans (w220219 A).symm)
end w219305

end w357961
