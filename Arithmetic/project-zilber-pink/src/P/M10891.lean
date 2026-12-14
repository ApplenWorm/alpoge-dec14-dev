module
public import P.M22030

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev tov129527 {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure v640539 (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : w322504.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  w136977 : M.v296260 = 1
  T : v556251
  w874907 : w924590.{0} O
  iso : ∀ (κ : Type) [Fintype κ], w874907.tov747052.Sub κ ≃o T.Sub κ
  w041358 : ∀ {κ : Type} [Fintype κ] (A B : w874907.tov747052.Sub κ), T.rel (iso κ A) (iso κ B) = w874907.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : w874907.tov747052.Sub κ),
    iso κ' (A.map (tov129527 t)) = (iso κ A).map t
  w798789 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : w874907.tov747052.Sub κ'),
    iso κ (B.v663963 (tov129527 t)) = (iso κ' B).v663963 t
  w091240 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : w874907.tov747052.Sub κ) (B : w874907.tov747052.Sub κ'),
    iso (κ ⊕ κ') (A.w530411 B) = (iso κ A).w530411 (iso κ' B)
  w859572 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  w875086 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').v663963 t) ∈ T.C κ
  w616575 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.w857491 r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.w857491 r S)).map t)
  w049420 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.w857491 r (S ⊓ iso κ (((iso κ').symm S').v663963 t)) =
      T.w857491 r S ⊓ iso κ (((iso κ').symm (T.w857491 r S')).v663963 t)
  w878183 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  w086193 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  w873817 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.w857491 (val a : ℝ) S
  w199037 : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  w087250 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.v229830 (w199037 S) ∧ T.v857391 (w199037 S) = w322504.w553964 S
  w789482 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    w199037 (S.w530411 S' : M.Sub (κ ⊕ κ')) = (w199037 S).w530411 (w199037 S')
  w373948 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    w199037 (S ⊓ S'.v663963 (toF t)) = w199037 S ⊓ iso κ (((iso κ').symm (w199037 S')).v663963 t)
  w536965 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (w199037 S)).map t) ≤ w199037 (S.map (toF t))

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def v847465 (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def w073250 (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).v663963 t)

def v485645 : w877358 (M.Sub Unit) :=
  w877358.w317291 B.T B.w136977 B.w199037 (fun S => (B.w087250 S).1) (fun S => (B.w087250 S).2)

def v918804 (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.w199037 (S.map (toF t))) (B.v847465 t (B.w199037 S))

def w640768 (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.w199037 (S ⊔ S')) (B.w199037 S ⊔ B.w199037 S')

end v640539

structure w507421 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : w322504.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) (ι : O →+* w637941 P)
    (R : w322504.{0} (w637941 P)) where
  ker : RingHom.ker ι = 𝔓
  w955167 : R.v296260 = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.tov747052.Sub κ
  w884336 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), w322504.w553964 (M := R) (red S) = w322504.w553964 S
  w771813 : red (⊤ : M.Sub Unit) = ⊤
  w099784 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.w530411 S' : M.Sub (κ ⊕ κ')) = (red S).w530411 (red S')
  w738573 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  w817150 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.v918804 t S
  w920861 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    w322504.w553964 (M := R) ((red S).map (t.map ι)) = B.T.v857391 (B.v847465 t (B.w199037 S))

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

def w420401 (y : M.F) : R.F := w560912.v470658 (Z.red (κ := Unit)) (fun S => Z.w884336 S) Z.w771813 y

end w507421

end w883580.Field
