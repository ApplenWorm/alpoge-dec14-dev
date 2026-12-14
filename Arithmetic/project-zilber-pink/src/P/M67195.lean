module

public import P.M27266
import P.M01327

@[expose] public section

noncomputable section
namespace w357961

theorem v359527.w793857 (Z : v359527) : ∃ A : v746865, ∀ ℓ : Nat.Primes, ∀ U ∈ A.v160903, ∀ U' ∈ A.v160903,
    A.w199037 ℓ (U ⊔ U') = A.w199037 ℓ U ⊔ A.w199037 ℓ U' := by
  have D : ∀ ℓ : Nat.Primes, Z.v349236 ℓ := fun ℓ => (Z.w391324 ℓ.2).some
  have r : ∀ P : Nat.Primes, v760493 Z.w554418 (D P).w546284 (w637941 P) :=
    fun P => ((D P).w826864 P).some
  refine ⟨{
    tow058570 := Z.w554418
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).w546284.v485645 Z.rep.mass
    w174101 := fun _ => rfl
    w282760 := fun ℓ => (D ℓ).w391798 ℓ.2
    w199037 := fun ℓ => (D ℓ).w546284.w199037
    w922226 := fun _ _ => rfl
    w087250 := fun ℓ => (D ℓ).w546284.pure
    w789482 := fun ℓ => (D ℓ).w546284.w530411
    w373948 := fun ℓ => (D ℓ).w546284.comap
    w536965 := fun ℓ => (D ℓ).w546284.map
    w167406 := fun ℓ => (D ℓ).act
    w378212 := fun ℓ g _ _ S => (D ℓ).w774904 ℓ.2 g S
    w626813 := Z.w909562 D
    res := fun P => (r P).res
    red := fun P => (r P).red
    w884336 := fun P => (r P).w884336
    w391139 := fun P => (r P).w391139
    w009409 := fun P => (r P).w009409
    w099784 := fun P => (r P).w099784
    w738573 := fun P => (r P).w738573 }, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact v359527.v349236.w984169 ℓ.2 (D ℓ) hx hx' a a'

end w357961
