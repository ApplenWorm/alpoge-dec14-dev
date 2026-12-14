module
public import P.M60335

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

def w091295 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] [Algebra B T] [LinearOrder ι]
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    v100749.w712523 (v100749.w266051 𝔞 (Unit →₀ T)) (v100749.w058857 𝔞 (Unit →₀ T)) q m →
      w365327 (𝔞.map (MvPolynomial.map (algebraMap B T))) q m

def w827358 : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] (y : ι → K) (j : T →ₐ[B] L), Function.Injective j →
    (∀ c, Module.Flat B (w667821 B y c)) → w844371 B L y → w844371 B T y

def w925967 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K),
    (∀ a, y a ≠ 0) → w844371 B T y → w391430 B T y

def w146929 : Prop :=
  ∀ (B K ι T A : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing A] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι) (x : T →+* A) (e : w667821 B y o →+* A),
    w391430 B T y → (∀ b, e (algebraMap B _ b) = x (algebraMap B T b)) →
      ∃ e' : w709580 T (w270602 B T hy o) o →+* A, ∀ w, e' (algebraMap T _ w) = x w

def w197039 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (c : ι), (∀ a, y a ≠ 0) → w371276 B y →
    RingHom.ker (aeval (R := T) fun a =>
      (1 : T) ⊗ₜ[B] (⟨_, w834210 y a c⟩ : w667821 B y c)) =
        w688765 B T y ⊔ Ideal.span {X c - 1}

def w768123 : Prop :=
  ∀ (T ι : Type) [CommRing T] (𝔟 : Ideal (MvPolynomial ι T)) (c : ι) (d : ℕ)
    (G : MvPolynomial ι T), (∀ H ∈ 𝔟, ∀ m, homogeneousComponent m H ∈ 𝔟) → G.IsHomogeneous d →
    G ∈ 𝔟 ⊔ Ideal.span {X c - 1} → ∃ N : ℕ, X c ^ N * G ∈ 𝔟

def w742487 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] (φ : B →+* T) (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ H ∈ 𝔞, ∀ m, homogeneousComponent m H ∈ 𝔞) →
      ∀ H ∈ 𝔞.map (MvPolynomial.map φ), ∀ m, homogeneousComponent m H ∈ 𝔞.map (MvPolynomial.map φ)

def w119031 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι), w371276 B y → w391430 B T y →
      w462873 (w688765 B T y) (w270602 B T hy o)

def w590873 : Prop :=
  w197039 → w768123 → w742487 → w119031

def w929471 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ), w371276 B y →
    (∀ G : MvPolynomial ι T, G.IsHomogeneous m →
      aeval (fun a => (w270602 B T hy o a : T ⊗[B] w208618 B y)) G = 0 →
        G ∈ w688765 B T y) →
      Function.Injective ((w342159 B y o m).baseChange T)

def w786793 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ) (z : T ⊗[B] w208618 B y),
    (z ∈ LinearMap.range ((w342159 B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (w270602 B T hy o a : T ⊗[B] w208618 B y)) G = z) ∧
    (z ∈ LinearMap.range ((w342159 B y o m).baseChange T) → ∀ c,
      (((w270602 B T hy o c)⁻¹ : (T ⊗[B] w208618 B y)ˣ) : T ⊗[B] w208618 B y) ^ m * z ∈
        w709580 T (w270602 B T hy o) c)

def w843553 : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] [Fintype ι] [LinearOrder ι] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι)
    (n : ℕ) (j : T →ₐ[B] L) (e : w667821 B y o →+* L), Function.Injective j →
    (∀ b, e (algebraMap B _ b) = algebraMap B L b) → w371276 B y →
    (∀ c, Module.Flat B (w667821 B y c)) → w844371 B L y →
    (∀ q m, n ≤ m → w365327 (w688765 B T y) q m) → v407544 B T hy o n

theorem w005358 (h₁ : w827358) (h₂ : w925967) (h₃ : w146929)
    (h₄ : w119031) (h₅ : w929471) (h₆ : w786793) (h₇ : w247953)
    (h₈ : w933240) : w843553 := by
  intro B K ι T L _ _ _ _ _ _ _ _ _ y hy o n j e hj he hg hf hr w573381
  have : Nonempty ι := ⟨o⟩
  have hc := h₂ B K ι T y hy (h₁ B K ι T L y j hj hf hr)
  have hx := h₄ B K ι T y hy o hg hc
  refine ⟨fun a b hab => ?_, hc, hx, w573381, fun m hm =>
    ⟨h₅ B K ι T y hy o m hg (h₈ _ _ _ _ _ m hx (w573381 0 m hm)), fun z =>
      ⟨fun hz => (h₆ B K ι T y hy o m z).1.2 (h₇ _ _ _ _ _ m hx (w573381 1 m hm) z hz),
        (h₆ B K ι T y hy o m z).2⟩⟩⟩
  obtain ⟨e', w681963⟩ := h₃ B K ι T L y hy o j e hc fun b => by simp [he]
  refine hj ((w681963 a).symm.trans (Eq.trans ?_ (w681963 b)))
  exact congrArg e' (Subtype.ext hab)

end w439130.w611278.w141474
