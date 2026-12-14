import P.M87777
import P.M47063
import P.M83699

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w903466 NumberField Module v896959

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* v608917 P

def Pair.v163401 {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* w637941 π.1 := WittVector.constantCoeff.comp π.2

def w281456 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* v608917 P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* v608917 P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* v608917 P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def w347031 (A : v746865) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (w637941 P)) (S : A.M.Sub ι),
    w322504.w553964 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      w322504.w553964 (M := (A.res P).M) ((A.red P S).map t)

def w963912 : Prop := Nonempty v746865 → ∃ A : v746865, w347031 A

abbrev v341367 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure w585747 (A : v746865) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends w058570 𝔽 where
  pl : Nat.Primes → w877358 (M.Sub Unit)
  w174101 : ∀ ℓ, (pl ℓ).B = Set.univ
  w282760 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    v747052.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.w857491 (padicValInt ℓ q) S
  w199037 : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.tov747052.Sub ι
  w922226 : ∀ ℓ S, w199037 ℓ S = (pl ℓ).w199037 S
  w087250 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.v229830 (w199037 ℓ S) ∧ (pl ℓ).T.v857391 (w199037 ℓ S) = w322504.w553964 S
  w789482 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    w199037 ℓ (S.w530411 S' : M.Sub (ι ⊕ κ)) = (w199037 ℓ S).w530411 (w199037 ℓ S')
  w373948 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    w199037 ℓ (S ⊓ S'.v663963 (w837720 𝔽 t)) = w199037 ℓ S ⊓ (w199037 ℓ S').v663963 t
  w167406 : ∀ ℓ, (pl ℓ).T.w696799 (w354531 v642603)
  w378212 : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (w167406 ℓ).app g (w199037 ℓ S) = w199037 ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.tov747052.Sub ι → (pl ℓ).T.tov747052.Sub κ
  w687794 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (w837720 (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  w432884 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (w199037 ℓ S) ≤ w199037 ℓ (S.map (v341367 t))
  w455992 : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (w199037 ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * w322504.w553964 S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  w884336 : ∀ π {ι} [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := (A.res π.1).M) (red π S) = w322504.w553964 S
  w009409 : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  w099784 : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.w530411 S' : M.Sub (ι ⊕ κ)) = (red π S).w530411 (red π S')
  w026524 : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.v163401) ≤ red π (S.map (v341367 t))
  w738573 : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* v608917 P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (w837720 𝔽 t))) ((red ⟨P, τ⟩ S).map (w837720 _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (w199037 P (S.map (w837720 𝔽 t))) ((w199037 P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  w258405 : ∀ U, w322504.w553964 (ext U) = w322504.w553964 U
  ext_top : ext ⊤ = ⊤
  w376335 : ∀ U, A.v968609 U → tow058570.v968609 (ext U)
  w027194 : ∀ π U, red π (ext U) = A.red π.1 U

namespace w585747
variable {A : v746865} {F : Type} [Field F] [NumberField F] (B : w585747 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def w546686 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.w199037 ℓ (S.map (w837720 F t))) ((B.w199037 ℓ S).map t)
def w752167 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.w546686 ℓ t S
def v918804 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.w546686 ℓ t S).toReal
theorem w058615 (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  w694147.w614521 (L := (A.res π.1).M.Sub Unit) (((B.w884336 π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def w420401 (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  w560912.v470658 (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.w884336 π) (B.w058615 π) y
def w236950 (y : A.M.F) : B.M.F := w560912.v470658 (L' := B.M.Sub Unit) B.ext B.w258405 B.ext_top y
def w152852 (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.tow058570.v968609 (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.tow738040.X
instance (ℓ : Nat.Primes) : MulAction (w354531 v642603) (B.X ℓ) := (B.w167406 ℓ).v670625
instance (ℓ : Nat.Primes) : IsIsometricSMul (w354531 v642603) (B.X ℓ) := ⟨(B.w167406 ℓ).w733720⟩
abbrev w362792 (g : w354531 v642603) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def w640768 (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.w199037 ℓ (S ⊔ S')) (B.w199037 ℓ S ⊔ B.w199037 ℓ S')).toReal
def v759745 (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.w640768 ℓ S S'
def w628717 (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.v759745 S S' - Real.log q * B.w640768 q S S'
def v345744 (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.w199037 ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.w199037 ℓ (y.step a ⊓ z.step (c - a)))).toReal
def w689796 (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.w605439 (B.w199037 ℓ S) n.pt.1
def w928336 (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.w199037 ℓ U) (B.w199037 ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def w955899 (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.w928336 ℓ a U U'
def w299765 (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).v885041 x) - w530770 x.w219048 z.w219048
structure w494126 (k : ℕ) extends w904492.v999155 B.M k where
  w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = w837720 F (w858857 v)
  one : ∀ v, (w858857 v).det = 1
  fin : ∀ v, B.w152852 (z v)
  H : ℕ
  bound : ∀ v, v232916 (w858857 v) ≤ H
def w494126.w540751 {B : w585747 A F} {k} (E : B.w494126 k) (π : Pair F) (E' : w904492.v999155 (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = w837720 _ (E.w858857 v)) ∧ (∀ v, E'.z v = B.w420401 π (E.z v)) ∧ E'.R = E.R
end w585747

def w691912 {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  w370835 a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def w848556 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F

structure w122334 {A : v746865} (d : v622112 A) {F : Type} [Field F] [NumberField F] (B : w585747 A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.v968609 S → B.w752167 t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.v968609 S → deg S ≤ 0
  w530411 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.v968609 S → B.v968609 S' →
    deg (S.w530411 S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.v968609 S →
    deg (S.map (w223589 F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.v968609 S → deg ((B.act.hom g).app ι S) = deg S
  w373349 : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.v968609 S → Function.Injective g.mulVec →
    deg S + B.v918804 g S - w322504.w553964 S * Real.log (v232916 g) - w522081 g ≤ deg (S.map (w837720 F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.v968609 S →
    deg S + B.v918804 (w179921 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.v663963 (w837720 F (w788089 ι κ)) : B.M.Sub κ) + deg (S.map (w837720 F (w179921 ι κ)) : B.M.Sub ι)
  w120347 : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.v968609 S → Function.Injective g.mulVec →
    (∀ k i, w168457 (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + w848556 F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (v341367 g) : B.M.Sub ι)
  w625635 : ∀ U, A.v968609 U → deg (B.ext U) = d.deg U

def w422618 : Prop := ∀ (A : v746865) (d : v622112 A) (F : Type) [Field F] [NumberField F], w347031 A →
  ∃ B : w585747 A F, Nonempty (w122334 d B)

end w439130.w906888
