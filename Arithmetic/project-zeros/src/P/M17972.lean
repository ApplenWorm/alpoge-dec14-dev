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
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → w322504.{u} R}
  {N N' : w322504.{u} R}
  (U : v821677 𝒰 M N)
open w903466
abbrev v054060 (x : ∀ i, (M i).F) : N.F := (U.w521594 Unit).v054060 x
private def v200859 (U' : v821677 𝒰 M' N') (φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N'.Sub ι :=
  U'.v500975 fun i => (φ i).app ι ((U.w576980 A).choose i)
private theorem w879190 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) {ι : Type} [Fintype ι] (S : ∀ i, (M i).Sub ι) :
    U.v200859 U' φ ι (U.v500975 S) = U'.v500975 fun i => (φ i).app ι (S i) :=
  w708050.w715616 U U' h (U.w576980 _).choose_spec
private def w760063 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) : N.tov747052.Hom N'.tov747052 where
  app ι _ :=
    { toFun := U.v200859 U' φ ι
      map_sup' := U.w576980.forall₂.2 fun S T => by
        simp [← U.w620613, U.w879190 U' h, ← U'.w620613, Pi.sup_def]
      map_inf' := U.w576980.forall₂.2 fun S T => by
        simp [← U.w341674, U.w879190 U' h, ← U'.w341674, Pi.inf_def]
      map_top' := by simp [← U.w263658, U.w879190 U' h, ← U'.w263658, Pi.top_def]
      map_bot' := by simp [← U.w971601, U.w879190 U' h, ← U'.w971601, Pi.bot_def] }
  w169061 t := U.w576980.forall.2 fun S => by
    simp [← U.w170083, U.w879190 U' h, ← U'.w170083, (φ _).w169061]
  w884161 t := U.w576980.forall.2 fun S => by
    simp [← U.w239347, U.w879190 U' h, ← U'.w239347, (φ _).w884161]
theorem v134199 (U' : v821677 𝒰 M' N') (φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052)
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) : ∃ Φ : N.tov747052.Hom N'.tov747052, w289513 Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.v500975 S) = U'.v500975 fun i => (φ i).app ι (S i) := by
  refine ⟨U.w760063 U' h, fun ι _ => U.w576980.forall.2 fun S => ?_,
    fun _ _ => U.w879190 U' h⟩
  simpa [w760063, U.w879190 U' h, U.w303562, U'.w303562] using
    w024202 (h.mono fun i hi => hi ι (S i))
private theorem w264869 {G : Type} [Group G] (φ : G → ∀ i, (M i).tov747052.Hom (M i).tov747052)
    (hk : ∀ g i, w289513 (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : w696799 G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.v500975 S) = U.v500975 fun i => (φ g i).app ι (S i) := by
  choose Φ w009612 hΦ using fun g => U.v134199 U (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, w553964 := w009612
           one := fun ι _ => U.w576980.forall.2 fun S => by simp [hΦ, h1]
           mul := fun g g' ι _ => U.w576980.forall.2 fun S => by simp [hΦ, hm] }, hΦ⟩
theorem w677320 {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, w696799 (G i) (M i)) :
    ∃ b : w696799 (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((a i).hom (g i)).app ι (S i) :=
  U.w264869 (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).w880008 (g i))
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul (g i) (g' i) ι A)
theorem w528792 {G : Type} [Group G] (a : ∀ i, w696799 G (M i)) : ∃ b : w696799 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((a i).hom g).app ι (S i) :=
  U.w264869 (G := G) (fun g i => (a i).hom g) (fun g i => (a i).w880008 g)
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul g g' ι A)
theorem w209083 (U' : v821677 𝒰 M' N') (d : ∀ i, w976979 (M i) (M' i)) : ∃ D : w976979 N N',
    ∀ ι [Fintype ι] S, D.w779923 ι (U.v500975 S) = U'.v500975 fun i => (d i).w779923 ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.w521594 ι).w364122 (U'.w521594 ι)
    (fun i => (d i).w779923 ι) 1 (.of_forall fun i => ⟨(d i).w779923 ι |>.monotone, fun A B _ => by
      simp [w230914, w976979.w554937]⟩)
  simp only [w900735] at hF
  refine ⟨⟨F, fun ι _ => U.w576980.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.w576980.forall.2 fun S => ?_, fun t => U.w576980.forall.2 fun S => ?_,
    U.w576980.forall.2 fun S => U.w576980.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.w303562, U'.w303562, w976979.w554937]
  · simp [← U.w263658, hF, ← U'.w263658, Pi.top_def, w976979.w572680]
  · simpa [hF, ← U.w170083, ← U'.w170083] using U'.w566827 fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.w239347, ← U'.w239347] using U'.w566827 fun i => (d i).le_comap t (S i)
  · simp [← U.w894433, hF, ← U'.w894433, w976979.w718561]
theorem w601121 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    w553964 (U.v500975 fun i => (d i).w779923 ι A) = w553964 A := by simp [U.w303562, w976979.w554937]
def w954380 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) : w976979 M₀ N where
  w779923 ι _ := ⟨fun A => U.v500975 fun i => (d i).w779923 ι A,
    fun _ _ h => U.w566827 fun i => ((d i).w779923 ι).mono h⟩
  w554937 := U.w601121 d
  w572680 ι _ := (congrArg U.v500975 (funext fun i => (d i).w572680 ι)).trans U.w263658
  map_le t A := (U.w170083 t _).symm.trans_le (U.w566827 fun i => (d i).map_le t A)
  le_comap t B := (U.w566827 fun i => (d i).le_comap t B).trans_eq (U.w239347 t _)
  w718561 A B := (congrArg U.v500975 (funext fun i => (d i).w718561 A B)).trans (U.w894433 _ _)
theorem w258618 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.w954380 d).w779923 ι A = U.v500975 fun i => (d i).w779923 ι A := rfl
theorem w988071 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (x : M₀.F) :
    w560912.w307669 𝒰 fun i => (d i).w392085 x :=
  w560912.w307669.w439627 (Filter.Eventually.of_forall fun i => (d i).w531824 x)
theorem w768032 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) (x : M₀.F) :
    (U.w954380 d).w392085 x = U.v054060 fun i => (d i).w392085 x :=
  (U.w521594 Unit).w192404 _ _ _ _ _ _ (fun _ => (U.w900735 _).symm) x
theorem w194911 {M₀ : w322504.{u} R} (d : ∀ i, w976979 M₀ (M i)) {G : Type} [Group G] {a₀ : w696799 G M₀}
    {a : ∀ i, w696799 G (M i)} (h : ∀ i, (d i).w852154 a₀ (a i)) {b : w696799 G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((a i).hom g).app ι (S i)) :
    (U.w954380 d).w852154 a₀ b := fun g ι _ A =>
  (congrArg U.v500975 (funext fun i => h i g ι A)).trans (hb g ι _).symm
def v798387 {M₀ : w322504.{u} R} (φ : ∀ i, M₀.tov747052.Hom (M i).tov747052) : M₀.tov747052.Hom N.tov747052 :=
  U.hom.comp (v747052.Hom.w870400 φ)
theorem w462131 {M₀ : w322504.{u} R} (φ : ∀ i, M₀.tov747052.Hom (M i).tov747052) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.v798387 φ).app ι A = U.v500975 fun i => (φ i).app ι A := rfl
theorem w156494 {M₀ : w322504.{u} R} {φ : ∀ i, M₀.tov747052.Hom (M i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) : w289513 (U.v798387 φ) := fun ι _ A => by
  rw [w462131, U.w303562, w024202 (g := fun _ => w553964 A) (h.mono fun i hi => hi ι A), w644400]
theorem w843028 (U' : v821677 𝒰 M' N') (d : ∀ i, w976979 (M i) (M' i)) {D : w976979 N N'}
    (hD : ∀ ι [Fintype ι] S, D.w779923 ι (U.v500975 S) = U'.v500975 fun i => (d i).w779923 ι (S i)) {x : ∀ i, (M i).F}
    (hx : w560912.w307669 𝒰 x) : D.w392085 (U.v054060 x) = U'.v054060 fun i => (d i).w392085 (x i) :=
  (U.w521594 Unit).w337423 (U'.w521594 Unit) _ _ _ _ _ _ (fun a => by simpa using hD Unit a) hx
theorem w820520 {G : Type} [Group G] {b : w696799 G N} {g : G} {φ : ∀ i, (M i).tov747052.Hom (M i).tov747052}
    (h : ∀ i, w289513 (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.v500975 S) = U.v500975 fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : w560912.w307669 𝒰 x) :
    b.w392085 g (U.v054060 x) = U.v054060 fun i => w842033 (φ i) (h i Unit) (x i) :=
  (U.w521594 Unit).w337423 (U.w521594 Unit) _ _ _ _ (b.w553964 g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simpa using hb a) hx
end w322504.v821677

end w357961
