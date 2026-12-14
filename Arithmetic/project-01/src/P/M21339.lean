import P.M75164
import P.M30595

set_option autoImplicit false
noncomputable section
namespace w581521.Lie
open Matrix Complex
variable {n : ℕ} (L : w148367 n)

def w059037 (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, w059037 L R x y ∈ U
def v298013 {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def w814766 (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def v142819 (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (w814766 L J * (1 - ad L ℝ b ^ 2)).PosDef}
def w389865 (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def w596062 (J b : Fin n → ℝ) : Fin n → ℂ := v337716 b + I • v337716 (w059037 L ℝ J b)
def w100606 (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure w387038 (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  w358304 : ∀ a a', a ≠ a' → w059037 L ℝ (c a) (c a') = 0 ∧ w059037 L ℝ (c a) (w059037 L ℝ (c a') J) = 0
  w692204 : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def w846000 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  w387038 L J b t c ∧ (b ∈ v142819 L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, w059037 L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def w725101 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, Set.BijOn (w389865 L J) (v142819 L J) (v202846 L J) ∧ Convex ℝ (v142819 L J) ∧
  Bornology.IsBounded (v142819 L J) ∧ IsClosed (v202846 L J) ∧ Module.finrank ℝ (pp L J) = 2 * w293545 L J ∧
  (∀ J' ∈ v202846 L J, ∃ Y ∈ pp L J, v298013 L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ v142819 L J, v298013 L (w100606 L (w596062 L J b)) ∧ (∀ B, w012146 L J J B → w012146 L J (w389865 L J b) (w100606 L (w596062 L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, w059037 L ℝ J x ∈ U) → (w389865 L J b - J ∈ U ↔ b ∈ U)
def w264051 : Prop := ∀ D : w063846, ∀ y ∈ D.X, v202846 D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ v142819 D.L y,
  D.co y (w389865 D.L y b) = w596062 D.L y b ∧ D.w062698 (w596062 D.L y b) y (w389865 D.L y b)
def w876214 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ b ∈ v142819 L J, ∀ s (t : Fin s → ℝ) c, w387038 L J b t c → ∀ B, w012146 L J J B →
  ((w100606 L (w596062 L J b) * of B)ᴴ * w825663 L ℂ * (w100606 L (w596062 L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ w825663 L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * w825663 L ℂ * of B).det
def w410146 : Prop := ∀ n (L : w148367 n) (K : Type) [Field K] [CharZero K], (w715738 L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, v298013 L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive w038703 (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : w038703 ϖ 0
  | s (m : ι → ℤ) (i : ι) : w038703 ϖ m → w038703 ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def v375591 (v : ι → ℤ) : Prop := ∃ i m, w038703 A (A i) m ∧ v = Pi.single i 1 - m
def w301072 (μ : ι → ℤ) : Prop := ∀ v, v375591 A v → |v ⬝ᵥ μ| ≤ 1
def w404317 (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ w301072 Aᵀ ϖ
def w464435 (μ μ' : ι → ℤ) : Prop := ∃ m, w038703 Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def v033979 (ϖ μ : ι → ℤ) : Prop := ∀ m m', w038703 A ϖ m → w038703 A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure w661643 : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, w404317 A ϖ ∧ ∀ μ ∈ 𝓜, v033979 A ϖ μ
end
open CartanMatrix in
def w318776 : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), w661643 M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def w832049 : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), w661643 M → (∀ μ ∈ 𝓜, w301072 M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def w296332 (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure w290982 (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  w133764 : w661643 A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, w059037 L ℂ (w059037 L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → w059037 L ℂ (e i) (f j) = 0)
  w375690 : ∀ (σ : ℂ ≃+* ℂ) i, w059037 L ℂ (v337716 J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, w059037 L ℂ (σ ∘ w059037 L ℂ (e i) (f i)) (w059037 L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  w001567 : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    w059037 L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def w290982.v359527 {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : w290982 L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, w059037 L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ w059037 L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def v114827 : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, w059037 L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def v200799 {m : ℕ} (L' : w148367 m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def w041377 {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def w763747 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, v114827 L → ∃ J' ∈ v202846 L J, ∃ E r A, w296332 E ∧
  ∃ P : w290982 L J' E (r := r) A ⊤, ∀ σ, w301072 A (P.μ σ)
def w745613 : Prop := ∀ m (L' : w148367 m), ∀ J' ∈ w715738 L', ∀ E' r A (P' : w290982 L' J' E' (r := r) A ⊤) E, w296332 E' → w296332 E → E' ≤ E →
  ∃ (n : ℕ) (L : w148367 n) (φ : Matrix (Fin n) (Fin m) ℤ), v200799 L L' φ ∧ w041377 φ *ᵥ J' ∈ w715738 L ∧
    ∃ P : w290982 L (w041377 φ *ᵥ J') E A ⊤, P.v359527 ∧ P.μ = P'.μ
def w042696 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ E r A (P : w290982 L J E (r := r) A ⊤), w296332 E → P.v359527 →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, w464435 A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ v202846 L J, ∃ P' : w290982 L J' E A ⊤, P'.v359527 ∧ P'.μ = μ
def w696546 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ E r A (P : w290982 L J E (r := r) A ⊤), w296332 E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (w174642.v748001 L J g m))
structure w426908 (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  w524655 : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : w290982 L J E A U), 3 ≤ r ∧ P.v359527 ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, v375591 A v ∧ v375591 A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ v375591 A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, v298013 L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ v202846 L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def w356848 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ E r A (P : w290982 L J E (r := r) A ⊤), w296332 E → P.v359527 → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ v202846 L J, ∃ U₁ U₂, w426908 L J' E U₁ ∧ w426908 L J' E U₂ ∧ ∃ y, w059037 L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def w122655 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ E r A U (P : w290982 L J E (r := r) A U), w296332 E →
  ∃ (m : ℕ) (L' : w148367 m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ w715738 L', v200799 L L' φ ∧ ad L ℝ (J - w041377 φ *ᵥ J') * w041377 φ = 0 ∧
    (∀ x, w684624 x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + w041377 φ *ᵥ (y - J')) '' v202846 L' J' = {x ∈ v202846 L J | x - J ∈ w398963 U} ∧
    (∃ q : ℚ, 0 < q ∧ (w041377 φ)ᵀ * w825663 L ℝ * w041377 φ = q • w825663 L' ℝ) ∧ ∃ P' : w290982 L' J' E A ⊤, P'.μ = P.μ ∧ (P.v359527 → P'.v359527)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def v062926 (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def v259673 (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | w301072 b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def v035323 (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | v062926 x = ⊤}
end
def w142417 (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def w677806 : Prop := w142417 fun {𝔤 _ _ H _} b => ∀ 𝔥, v035323 H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ v259673 b 𝔥, μ ≠ 0) → ¬ Ab b.A (v259673 b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, v062926 x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ v062926 x
def v824674 : Prop := w142417 fun {𝔤 _ _ _ r} b => ∀ ϖ, w404317 b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ w038703 b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def v265048 : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def w473844 : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (w148367 n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, v265048 L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end w581521.Lie
