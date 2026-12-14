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
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  (C : M.w392143)

def w582376 (Y : Fin C.n → M.Sub ι) : C.w779923.Sub ι := w961244.v163401 C.w249132 (w306537 _ _) (w683382 Y)

theorem w623321 {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (w582376 C Y) = w683382 Y := by
  simp only [lift, w582376, w961244.w245937, w876908, ← w297559, ← w437535, inf_of_le_left,
    sup_of_le_left, ha, hb]

theorem w373321 (t : Matrix κ ι R) (X : C.w779923.Sub ι) : lift C (X.map t) =
    (lift C X).map (w190780 _ t) ⊔ w683382 fun j : Fin C.n => (C.c j.succ).pow κ :=
  (w219305.v205547 (M := M) t X).trans (by rw [w876908]; rfl)

theorem w626915 (t : Matrix κ ι R) (X : C.w779923.Sub κ) : lift C (X.v663963 t) =
    (lift C X).v663963 (w190780 _ t) ⊓ w683382 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (w219305.w659900 (M := M) t X).trans (by rw [w876908]; rfl)

abbrev v958648 (j : Fin C.n) : w322504.{u} R := M.w023390 _ _ (w405602 C j)

def w794665 (S : ∀ j, (v958648 C j).Sub ι) : C.w779923.Sub ι := w582376 C fun j => v834982 (S j)

theorem w798271 (S : ∀ j, (v958648 C j).Sub ι) :
    lift C (w794665 C S) = w683382 fun j => v834982 (S j) :=
  w623321 C (fun j => w543169 (S j)) (fun j => w462574 (S j))

theorem w483038 (S T : ∀ j, (v958648 C j).Sub ι) :
    w794665 C (S ⊓ T) = w794665 C S ⊓ w794665 C T :=
  v253560 (by simp only [v451103, w798271, Pi.inf_apply, w754683, w297559])

theorem w626200 (S T : ∀ j, (v958648 C j).Sub ι) :
    w794665 C (S ⊔ T) = w794665 C S ⊔ w794665 C T :=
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

theorem w261639 (S : M.Sub ι) :
    w794665 C (fun j => w991543 (w405602 C j) ι S) = C.w911254 ι S :=
  v253560 (by simp only [w798271, w645085, w704710]; rfl)

private theorem w087990 {J : Type} {P : J → v747052.{u} R} {A : (v747052.v361912 P).Sub ι}
    {S : ∀ j, (P j).Sub ι} (h : w816899 S = A) : w596042 A = S :=
  h ▸ w156707 S

theorem w622392 {J : Type} {P : J → v747052.{u} R} {N : v747052.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T)
    (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.v663963 t (S j)) = (ψ κ S).v663963 t) :
    ∃ φ : (v747052.v361912 P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (w816899 S) = ψ ι S := by
  refine ⟨⟨fun ι _ =>
    { toFun := fun A => ψ ι (w596042 A)
      map_sup' := fun A B =>
        (congrArg (ψ ι) (w087990 (by simp only [w543126, w444222]))).trans (sup ι _ _)
      map_inf' := fun A B =>
        (congrArg (ψ ι) (w087990 (by simp only [w591502, w444222]))).trans (inf ι _ _)
      map_top' := by simp only [← w302303, w156707, top]
      map_bot' := by simp only [← w326077, w156707, bot] },
    fun t A => (congrArg (ψ _) (w087990 (by simp only [w466645, w444222]))).trans
      (map _ _ t _),
    fun t B => (congrArg (ψ _) (w087990 (by simp only [w797968, w444222]))).trans
      (comap _ _ t _)⟩,
    fun ι _ S => congrArg (ψ ι) (w156707 S)⟩

theorem w220219 {J : Type} [Fintype J] {P : J → w322504.{u} R} (A : (w322504.v361912 P).Sub ι) :
    w553964 A = ∑ j, w553964 (M := P j) (w596042 A j) := by
  show (∑ j, (P j).rel (v747052.w596042 A j)
    (v747052.w596042 (⊥ : (v747052.v361912 fun j => (P j).tov747052).Sub ι) j)).toReal = _
  rw [← w326077, w156707, ENNReal.toReal_sum fun j _ => w322504.w306537 _ _]
  rfl

theorem w789160 :
    ∃ φ : (w322504.v361912 fun j => M.w023390 _ _ (w405602 C j)).tov747052.Hom C.w779923.tov747052, w289513 φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι),
      φ.app ι (w816899 fun j => w991543 (w405602 C j) ι S) = C.w911254 ι S := by
  obtain ⟨φ, hφ⟩ := w622392 (P := fun j => (v958648 C j).tov747052) (N := C.w779923.tov747052)
    (fun ι _ => w794665 C) (fun ι _ => w483038 C) (fun ι _ => w626200 C)
    (fun ι _ => w377703 C) (fun ι _ => w509631 C) (fun ι κ _ _ => w071781 C)
    (fun ι κ _ _ => w139979 C)
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (w261639 C S)⟩
  obtain ⟨S, rfl⟩ := w789351.2 A
  erw [hφ, w072157, w220219 (P := v958648 C) (w816899 S), w156707]
end w219305

end w357961
