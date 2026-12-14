import P.M85181
set_option autoImplicit false

noncomputable section
namespace w249175
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive w439130.w611278 w439130.w611278.w681870
open w439130.w611278.w864268 (w331436)

abbrev w186652 := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : w186652} {A : w864268 K} {m r : ℕ}

def v251885 {R : Type} [CommRing R] {i : K →+* R} (P : A.v566686 i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure v106995 (A : w864268 K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.v566686 e) i j k, v251885 P (U i) → v251885 P (U j) →
    w331436 (toMul P).left _ (s j k) = w331436 (toMul P).left _ (s j i) * w331436 (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.v566686 e) j, v251885 P (U j) → v251885 Q (U j) →
    (∀ i, w331436 (toMul P).left _ (s j i) = w331436 (toMul Q).left _ (s j i)) → P = Q

abbrev v542217 (A : w864268 K) : Type := A.v566686 (RingHom.id K)

def module (S : Set (v542217 A)) : AddSubgroup (v542217 A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def v129616 (S : Set (v542217 A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ v251885 Q O

variable [NumberField K] (c : v106995 A m)

def v106995.v319926 (P : v542217 A) : ℝ :=
  (⨆ j, Height.logHeight fun i => w331436 (toMul P).left _ (c.s j i)) / finrank ℚ K

def v106995.v599583 (P : v542217 A) : ℝ := limUnder atTop fun n : ℕ => c.v319926 (n • P) / n ^ 2

def v106995.v675756 (P : Fin r → v542217 A) : ℝ :=
  (Matrix.of fun i j => (c.v599583 (P i + P j) - c.v599583 (P i) - c.v599583 (P j)) / 2).det

def w098372 (A : w864268 K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.w428201 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : w219925 K A.v777681 A.dim, ω.v703907 →
    (v133500 K A.v777681 fun L' K' _ _ _ _ _ => w249072 ω (w170831 L' (𝓞 L') (ω.w876779 L' K')) H) ∧
    ω.w309385 ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : w611878 A (𝓞 K), w561494.w481522 𝒩 ∨ IsProper 𝒩.hom →
      w249072 ω (𝒩.w036980 (ω.w876779 K A.v777681)) H

def v783589 (T : ∀ {K : w186652} [NumberField K] {A : w864268 K} {m : ℕ}, v106995 A m → ℕ → Prop) : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (m : ℕ) (c : v106995 A m), T c (ack 32 (A.dim + finrank ℚ K))

def w662277 : Prop := v783589 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, v129616 {P} → w098372 A (B * c.v599583 P)

def w389455 : Prop := v783589 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, v129616 {P | c.v599583 P ≤ t} → w098372 A (B * t)

def w551207 : Prop := v783589 fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.v599583 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (v542217 A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.v599583 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def v442581 : Prop := v783589 fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → v542217 A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.v675756 P ∧ (A.dim ≠ 0 → v129616 (Set.range P) → w098372 A ((B * r) ^ r * c.v675756 P))

def v286976 : Prop := ∀ (K : w186652) [NumberField K] (g : ℕ) (H : ℝ), ∃ l : List (w864268 K),
  ∀ A : w864268 K, A.dim = g → w098372 A H → ∃ A' ∈ l, ∃ f : A.toOver ≅ A'.toOver, IsMonHom f.hom

def w731238 : Prop := (v783589 fun c _ => ∀ P, Tendsto (fun n : ℕ => c.v319926 (n • P) / n ^ 2) atTop (nhds (c.v599583 P)) ∧
    ∀ Q, c.v599583 (P + Q) + c.v599583 (P - Q) = 2 * c.v599583 P + 2 * c.v599583 Q) ∧
  ∀ (K : w186652) [NumberField K] (A : w864268 K), (∃ m, Nonempty (v106995 A m)) ∧
    ∃ ω : w219925 K A.v777681 A.dim, ω.v703907

end w249175
