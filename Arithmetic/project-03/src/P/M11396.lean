module
public import P.M87218

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']

def v533563 (π : w689945 F B) (π' : w689945 F B') {𝒟 : w857924 F B T}
    {w767104 : w857924 F B' T'} (φ : 𝒟.w374186 w767104) : Prop :=
  (∀ v : w208618 B F.coord, (φ.w582446 v : K) = v) ∧
    (∀ t (v : w208618 B F.coord), φ.onFun (t ⊗ₜ v) = φ.w830426 t ⊗ₜ φ.w582446 v) ∧ ∀ b i,
      algebraMap B' T' (π'.v668546 b * φ.onBase (π.w382116.minor π.base)) * φ.matrix b i =
        algebraMap B' T' (φ.onBase (π.v010477 π'.base b i))

def w143745 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : w689945 F B') (𝒟 : w857924 F B T) (w767104 : w857924 F B' T')
    (β : B →ₐ[R] B') (j : T →+* T'), (∀ b, algebraMap B' K (β b) = algebraMap B K b) →
    (∀ b, j (algebraMap B T b) = algebraMap B' T' (β b)) → π.w141924 𝒟 → π'.w141924 w767104 →
      ∃ φ : 𝒟.w374186 w767104, φ.onBase = β ∧ φ.w830426 = j ∧ v533563 π π' φ

def w816183 : Prop := w278623 → w408109 → w963287 → w143745

def w486388 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : w689945 F B') (𝒟 : w857924 F B T) (w767104 : w857924 F B' T')
    (μ : w351196 𝒟) (μ' : w351196 w767104) (φ : 𝒟.w374186 w767104), w479461 F B T →
    π.w141924 𝒟 → π'.w141924 w767104 → π.w367345 μ → π'.w367345 μ' →
    (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) → v533563 π π' φ →
      μ.v414766 μ' φ.tow556910 1 1

def w557623 : Prop := w278623 → w486388

def w161079 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : w689945 F B') (𝒟 : w857924 F B T) (w767104 : w857924 F B' T')
    (φ : 𝒟.w374186 w767104), 0 < g → (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) →
    v533563 π π' φ → φ.matrix.det = 1

def w182851 : Prop := w278623 → w161079

def w110070 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : w689945 F B),
    (∀ E, F.scale (algebraMap R K (F.minor E)) =
      2 ^ (F.w463037 + g * F.w719261) * algebraMap R K (F.minor E)) ∧
    ∀ E j f, F.scale (π.w382116.field E j f) =
      2 ^ (F.w463037 + (g - 1) * F.w719261) * π.w382116.field E j (F.scale f)

def w994629 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : w558219 R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h →
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ ∧
    AddSubgroup.closure (⋃ d : ℤ, {v : w208618 B F.coord | F.scale v = 2 ^ d * (v : K)}) = ⊤ ∧
    ∀ c (v : w208618 B F.coord), (v : K) ∈ w667821 B F.coord c → v ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : w208618 B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ w667821 B F.coord c})

def w071592 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : w558219 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : w689945 F B) (𝒟 : w857924 F B T)
    (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h → π.w141924 𝒟 →
      ∃ Γ : 𝒟.v700250, w518590 Γ

theorem w931124 (h₁ : w994629) (h₂ : v001272) (h₃ : w963287) :
    w071592 := by
  intro R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ e he hs
  obtain ⟨g₁, g₂, g₃⟩ := h₁ R K g F B h e he
  have hc := (h₃ B K _ F.coord F.w867504 F.origin).1
  refine ⟨⟨fun d => {b | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b},
    fun d => {v | F.scale v = 2 ^ d * (v : K)}, fun _ _ hb => hb, g₁, g₂, fun c v w573381 => ?_,
    h₂ _ K (w208618 B F.coord).val.toRingHom F.scale Subtype.val_injective g₂⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [hs.2.2.1] at w573381 ⊢
  exact AddSubgroup.closure_mono (Set.inter_subset_inter_right _ fun w hw => (hc c w).2 hw)
    (g₃ c v ((hc c v).1 w573381))

def w067123 {𝒟 : w857924 F B T} (t : Tˣ) (φ : 𝒟.w556910 𝒟) : Prop :=
  (∀ (d : ℤ) (r : T) (v : w208618 B F.coord), F.scale v = 2 ^ d * (v : K) →
    φ.onFun (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * φ.w830426 r) ⊗ₜ v) ∧
    φ.matrix = Matrix.diagonal fun i => ((t ^ (-w924379 F i) : Tˣ) : T)

def w510136 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : w558219 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : w689945 F B) (𝒟 : w857924 F B T)
    (h : R) [IsLocalization.Away h B] (Γ : 𝒟.v700250) (t : Tˣ) (σ : T →+* T),
    π.w141924 𝒟 → w518590 Γ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap B T (algebraMap R B r)) = (t : T) ^ d * algebraMap B T (algebraMap R B r)) →
      ∃ φ : 𝒟.w556910 𝒟, φ.w830426 = σ ∧ w067123 t φ

def w885828 : Prop := w110070 → w408109 → w510136

def w177074 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [CommRing T]
    [Algebra B T] (π : w689945 F B) (𝒟 : w857924 F B T) (μ : w351196 𝒟) (t : Tˣ)
    (φ : 𝒟.w556910 𝒟), 0 < g → w479461 F B T → π.w141924 𝒟 → π.w367345 μ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.w830426 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r)) → w067123 t φ →
      μ.v414766 μ φ 1 ((t ^ (F.w341637 + F.w463037 + (g - 1 : ℤ) * F.w719261) :
        Tˣ) : T) ∧ φ.matrix.det = ((t ^ (-F.w463037 : ℤ) : Tˣ) : T)

def w594589 : Prop := w110070 → w177074

end w439130.w611278.w141474
