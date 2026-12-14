module

public import P.M64110
public import P.M53795
public import P.M33755
import P.M11313

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504.v821677
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → w322504.{u} R} {N N' : w322504.{u} R}
  (U : v821677 𝒰 M N)
open w903466
abbrev v054060 (x : ∀ i, (M i).F) : N.F := (U.w521594 Unit).v054060 x
theorem v134199 (U' : v821677 𝒰 M' N') (φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052)
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) : ∃ Φ : N.tov747052.Hom N'.tov747052, w289513 Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.v500975 S) = U'.v500975 fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := v747052.Hom.w245750 φ
  have w217944 : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (v747052.w816899 S) = U'.v500975 fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.v478784 (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := v747052.w789351.2 A
    obtain ⟨T, rfl⟩ := v747052.w789351.2 B
    rw [w217944, w217944, w708050.w715616 U U' h e]
  have w680212 : ∀ ι [Fintype ι] S, Φ.app ι (U.v500975 S) = U'.v500975 fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (w217944 ι S)
  refine ⟨Φ, fun ι _ A => ?_, w680212⟩
  obtain ⟨S, rfl⟩ := U.w576980 A
  rw [w680212, U'.w303562, U.w303562]
  exact w024202 (h.mono fun i hi => hi ι (S i))
theorem w677320 {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, w696799 (G i) (M i)) : ∃ b : w696799 (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ w990904 hΦ using fun g : ∀ i, G i =>
    U.v134199 U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).w880008 (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, w990904⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.w576980 A
  · simp only [hΦ, Pi.one_apply, v747052.w696799.one]
  · simp only [hΦ, Pi.mul_apply, v747052.w696799.mul]
theorem w528792 {G : Type} [Group G] (a : ∀ i, w696799 G (M i)) : ∃ b : w696799 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.w677320 a
  ⟨b.v663963 (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem w209083 (U' : v821677 𝒰 M' N') (d : ∀ i, w976979 (M i) (M' i)) : ∃ D : w976979 N N',
    ∀ ι [Fintype ι] S, D.w779923 ι (U.v500975 S) = U'.v500975 fun i => (d i).w779923 ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.v500975 S) = U'.v500975 fun i => (d i).w779923 ι (S i) :=
    fun ι _ => ((U.w521594 ι).w364122 (U'.w521594 ι) (fun i => (d i).w779923 ι) 1 (.of_forall fun i =>
      ⟨((d i).w779923 ι).mono, fun a b _ => by simp only [w230914, w976979.w554937, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.w576980 A
    simp only [hF, w303562, w976979.w554937]
  · rw [← U.w263658, hF, ← U'.w263658]
    exact congrArg _ (funext fun i => (d i).w572680 ι)
  · obtain ⟨S, rfl⟩ := U.w576980 A
    rw [← w170083, hF, hF, ← w170083]
    exact U'.w566827 fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.w576980 A
    rw [← w239347, hF, hF, ← w239347]
    exact U'.w566827 fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.w576980 A
    obtain ⟨T, rfl⟩ := U.w576980 B
    simp only [← w894433, hF, w976979.w718561]
theorem w601121 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    w553964 (U.v500975 fun i => (d i).w779923 ι A) = w553964 A := by simp only [U.w303562, w976979.w554937, w644400]
def w954380 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) : w976979 M₀ N where
  w779923 ι _ := ⟨fun A => U.v500975 fun i => (d i).w779923 ι A, fun _ _ h => U.w566827 fun i => ((d i).w779923 ι).mono h⟩
  w554937 := U.w601121 d
  w572680 ι _ := (congrArg U.v500975 (funext fun i => (d i).w572680 ι)).trans U.w263658
  map_le t A := (U.w170083 t _).ge.trans (U.w566827 fun i => (d i).map_le t A)
  le_comap t B := (U.w566827 fun i => (d i).le_comap t B).trans (U.w239347 t _).le
  w718561 A B := (congrArg U.v500975 (funext fun i => (d i).w718561 A B)).trans (U.w894433 _ _)
theorem w258618 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.w954380 d).w779923 ι A = U.v500975 fun i => (d i).w779923 ι A := rfl
theorem w988071 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (x : M₀.F) : w560912.w307669 𝒰 fun i => (d i).w392085 x :=
  .w439627 (.of_forall fun i => (d i).w531824 x)
theorem w768032 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (x : M₀.F) :
    (U.w954380 d).w392085 x = U.v054060 fun i => (d i).w392085 x :=
  (U.w521594 Unit).w192404 (fun i => (d i).w779923 Unit) _ _ _ _ _ (fun _ => rfl) x
theorem w194911 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) {G : Type} [Group G] {a₀ : w696799 G M₀}
    {a : ∀ i, w696799 G (M i)} (h : ∀ i, (d i).w852154 a₀ (a i)) {b : w696799 G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((a i).hom g).app ι (S i)) :
    (U.w954380 d).w852154 a₀ b := fun g ι _ A => by
  rw [w258618, w258618, hb]; exact congrArg U.v500975 (funext fun i => h i g ι A)
def v798387 {M₀ : w322504.{u} R} (φ : ∀ i, M₀.tov747052.Hom (M i).tov747052) : M₀.tov747052.Hom N.tov747052 := U.hom.comp (v747052.Hom.w870400 φ)
theorem w462131 {M₀ : w322504.{u} R} (φ : ∀ i, M₀.tov747052.Hom (M i).tov747052) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.v798387 φ).app ι A = U.v500975 fun i => (φ i).app ι A := rfl
theorem w156494 {M₀ : w322504.{u} R} {φ : ∀ i, M₀.tov747052.Hom (M i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) : w289513 (U.v798387 φ) := fun ι _ A => by
  rw [w462131, w303562, w024202 (g := fun _ => w553964 A) (h.mono fun _ e => e ι A), w644400]
theorem w843028 (U' : v821677 𝒰 M' N') (d : ∀ i, w976979 (M i) (M' i)) {D : w976979 N N'}
    (hD : ∀ ι [Fintype ι] S, D.w779923 ι (U.v500975 S) = U'.v500975 fun i => (d i).w779923 ι (S i)) {x : ∀ i, (M i).F}
    (hx : w560912.w307669 𝒰 x) : D.w392085 (U.v054060 x) = U'.v054060 fun i => (d i).w392085 (x i) :=
  (U.w521594 Unit).w337423 (U'.w521594 Unit) (fun i => (d i).w779923 Unit) _ _ _ _ _ (hD Unit) hx
theorem w820520 {G : Type} [Group G] {b : w696799 G N} {g : G} {φ : ∀ i, (M i).tov747052.Hom (M i).tov747052}
    (h : ∀ i, w289513 (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.v500975 S) = U.v500975 fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : w560912.w307669 𝒰 x) : b.w392085 g (U.v054060 x) = U.v054060 fun i => w842033 (φ i) (h i Unit) (x i) :=
  (U.w521594 Unit).w337423 (U.w521594 Unit) _ (fun i => h i Unit) (fun i => (φ i).w922136) _ (b.w553964 g Unit)
    (b.hom g).w922136 hb hx
end w322504.v821677

end w357961
