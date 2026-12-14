import P.M69616

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

def v110816 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def w499643 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure w073616 (T T' : v556251) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (w499643 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.v663963 t) = (e κ S).v663963 (w499643 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  w857491 : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.w857491 t S) = T.w857491 t (e ι S)

def w644126 : Prop := ∀ (T : v556251) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : v556251, Nonempty (w073616 T T' n)

def w078573 : Prop := ∀ (T T' : v556251) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : w073616 T T' n)
  (a : T.w696799 (w354531 v642603)), ∃ a' : T'.w696799 (w354531 v642603), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure w558936 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : w322504.{0} ℚ)
    (N : w322504.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  w553964 : ∀ {ι} [Fintype ι] (S : N.Sub ι), w322504.w553964 (e ι S) = Fintype.card n * w322504.w553964 S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (v110816 b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.v663963 t) = (e κ S).v663963 (v110816 b t)
  w069986 : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (v110816 b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def w578047 : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : w322504.{0} ℚ), ∃ N : w322504.{0} 𝔽, Nonempty (w558936 b M N)

structure w493996 (A : w058570 ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : w058570 𝔽
  st : w558936 b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  w196184 : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = v747052.Sub.v361912 fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def w195214 : Prop := w578047 → ∀ (A : w058570 ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (w493996 A 𝔽 ω)

section w836271
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω)

def w493996.w243578 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.v968609 S → A.v968609 (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.v968609 U → E.B.v968609 (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.v968609 S' ∧ w919496.v560712 S S' < ε

def w493996.w524539 (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.w546686 ℓ (v110816 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * w322504.w553964 S)

def w306335 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (w637941 π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.v163401 (ω i.2) else 0

def w493996.v040221 (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (w306335 ω π ι)

def w493996.w377954 : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  w322504.w553964 (M := (A.res π.1).M) (E.v040221 π S) = w322504.w553964 S

def w493996.w174967 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.v040221 π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.v040221 π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.v040221 π (S.w530411 S' : E.B.M.Sub (ι ⊕ κ)) = (E.v040221 π S).w530411 (E.v040221 π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.v040221 π S).map (t.map π.v163401) ≤ E.v040221 π (S.map (v341367 t))) ∧
  ∀ U, E.v040221 π (E.ext Unit U) = A.red π.1 U

def w493996.w354275 : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* v608917 P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.v040221 ⟨P, τ⟩ (S.map (w837720 𝔽 t))) ((E.v040221 ⟨P, τ⟩ S).map (w837720 _ t)) ≤
      A.w546686 P (w499643 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end w836271

def w242321 (Q : ∀ {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    w493996 A.tow058570 𝔽 ω → Prop) : Prop :=
  ∀ (A : v746865) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : w493996 A.tow058570 𝔽 ω), Q E

def w958682 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * w168457 a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * v023688 q) → ∀ a, a ≠ 0 → χ a = c * w370835 a

def w112421 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* v608917 P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.v163401 ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* v608917 P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def w699353 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* w637941 P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* v608917 P, Pair.v163401 ⟨P, τ⟩ = ψ

def w216110 : Prop := w112421 → w699353 → w281456
def w505718 : Prop := w242321 fun E => E.w243578
def w786476 : Prop := w958682 → w505718 → w242321 fun E => E.w524539 fun _ _ S => E.B.v968609 S
def w486599 : Prop := w505718 → (w242321 fun E => E.w524539 fun _ _ S => E.B.v968609 S) →
  w242321 fun E => E.w524539 fun _ _ _ => True
def w417017 : Prop := w112421 → (w242321 fun E => E.w524539 fun _ _ _ => True) →
  w242321 fun {A} _ _ _ _ E => w347031 A → E.w377954
def w086621 : Prop := w242321 fun E => E.w174967
def w825581 : Prop := w112421 → w242321 fun E => E.w354275

structure w419459 {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : w585747 A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : w558936 b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.v968609 S → A.v968609 (st.e ι S)
  w196184 : ∀ U, st.e Unit (B.ext U) = v747052.Sub.v361912 fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.w546686 ℓ t S = A.w546686 ℓ (w499643 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def w316862 : Prop := w644126 → w078573 → w242321 fun {A} {𝔽} _ _ {ω} E => E.w243578 →
  (E.w524539 fun _ _ _ => True) → E.w377954 → E.w174967 → E.w354275 →
  ∃ B : w585747 A 𝔽, Nonempty (w419459 (ω := ω) B)

def w351675 : Prop := ∀ (A : v746865) (d : v622112 A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : w585747 A 𝔽), w826149 𝔽 ω → w419459 (ω := ω) B →
  Nonempty (w122334 d B)

theorem w351831 (basis : w426500) (power : w644126) (act : w078573) (w050415 : w578047)
    (w780036 : w195214) (char : w958682) (prime : w112421) (w395860 : w505718) (w169351 : w786476)
    (w537118 : w486599) (w072722 : w417017) (rw : w086621) (w398963 : w825581) (arith : w316862)
    (degree : w351675) : w422618 := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := w780036 w050415 A.tow058570 𝔽 ω
  have all := w537118 w395860 (w169351 char w395860)
  obtain ⟨B, ⟨w721986⟩⟩ := arith power act A 𝔽 ω E (w395860 A 𝔽 ω E) (all A 𝔽 ω E) (w072722 prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (w398963 prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good w721986⟩

end w439130.w906888
