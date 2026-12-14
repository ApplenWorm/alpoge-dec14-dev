module
public import P.M17735
public import P.M35659
public import P.M52081
public import P.M80899

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem w530795.w480488 {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T) (hm : M.v296260 = 1) :
    ∃ w893878 : M.F → T.X, Continuous w893878 ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.w857491 (-β) (b.w199037 (y.step β))) (w893878 y).pt.1 := by
  exact T.w480488 (𝔏 := M.Sub Unit) hm b.w199037 (fun S => (b.pure S).1) fun S => (b.pure S).2

def w530795.v485645 {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T) (hm : M.v296260 = 1) : w877358 (M.Sub Unit) where
  T := T
  w136977 := hm
  w199037 := b.w199037
  pure S := (b.pure S).1
  w324993 S := (b.pure S).2
  B := Set.univ
  w014900 := haveI : Nonempty T.X := ⟨(b.w480488 hm).choose 0⟩; w248633.v003294
  w893878 := (b.w480488 hm).choose
  w662393 _ := trivial
  w197083 := (b.w480488 hm).choose_spec.1
  w255624 := (b.w480488 hm).choose_spec.2

theorem v359527.w606551 (Z : v359527) : Nonempty v746865 := by
  let D : ∀ ℓ : Nat.Primes, Z.v349236 ℓ := fun ℓ => (Z.w391324 ℓ.2).some
  let R : ∀ P : Nat.Primes, v760493 Z.w554418 (D P).w546284 (w637941 P) :=
    fun P => (v359527.v349236.w826864 P (D P)).some
  have hm : Z.M.v296260 = 1 := Z.w554418.mass
  exact ⟨{ Z.w554418 with
    prod := Z.prod
    dense := fun ι _ S ε hε => by
      have h : S ∈ Z.M.w056596 (w437487 w142571.v818032 Z.F) ι := (Z.gen ι).symm ▸ Set.mem_univ S
      exact h ε hε
    pl := fun ℓ => (D ℓ).w546284.v485645 hm
    w174101 := fun _ => rfl
    w282760 := fun ℓ => v359527.v349236.w391798 ℓ.2 (D ℓ)
    w199037 := fun ℓ => (D ℓ).w546284.w199037
    w922226 := fun _ _ => rfl
    w087250 := fun ℓ _ _ S => (D ℓ).w546284.pure S
    w789482 := fun ℓ _ _ _ _ => (D ℓ).w546284.w530411
    w373948 := fun ℓ _ _ _ _ => (D ℓ).w546284.comap
    w536965 := fun ℓ _ _ _ _ => (D ℓ).w546284.map
    w167406 := fun ℓ => (D ℓ).act
    w378212 := fun ℓ g ι _ S => v359527.v349236.w774904 ℓ.2 (D ℓ) g S
    w626813 := Z.w909562 D
    res := fun P => (R P).res
    red := fun P => (R P).red
    w884336 := fun P => (R P).w884336
    w391139 := fun P => (R P).w391139
    w009409 := fun P => (R P).w009409
    w099784 := fun P => (R P).w099784
    w738573 := fun P => (R P).w738573 }⟩

theorem w811547 (m : v827334) : Nonempty v746865 :=
  let ⟨n⟩ := m.w879574.w347637
  let ⟨p⟩ := n.w457598
  let ⟨z⟩ := p.w912216
  z.w606551

end w357961
