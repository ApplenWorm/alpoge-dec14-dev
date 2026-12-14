import P.M48103
import P.M02356

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter
open w810138 (w300491 w143928 w478944 w890648 w536605)
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852 w903345)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w892357
def _root_.w740358.w292993 (w568087 : ℕ) (Q : ∀ (g r _M : ℕ) (_ : w228282.Sub r) (B : w892357 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  w056784.w541745 w568087 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (w228768 𝒟.θ θ)
def _root_.w740358.w981113 (w568087 : ℕ) (S : w911996) (Q : ∀ (g r _M : ℕ) (_ : w228282.Sub r) (B : w892357 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  w056784.w541745 w568087 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : w892357 g, Q g r M 𝔲 B _ (w228768 𝒟.θ ((S.C B.D).θ M))
def _root_.w740358.w282578 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, w810138.F.v827334 (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, w478944 (θ x) (θ z) ↔ z ∈ w059429 M (v460018 (w228282.v482476 _ 𝔲, ⊥) x)
def _root_.w740358.w809032 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun g r M 𝔲 B _ _ θ => ∀ l x, w496948 l x → w228282.v482476 g 𝔲 ≤ l.1 →
  w810138.F.w989219 (B.X r) (w810138.F.w357546 θ) (w059429 M (v460018 l x)) ∧
    w810138.F.dim (B.X r) (w810138.F.w357546 θ) (w059429 M (v460018 l x)) + Module.finrank ℚ 𝔲 = w457948 l x
def _root_.w740358.w925510 (w568087 : ℕ) : Prop := ∀ g, w056784.w054713 w568087 g fun M => 3 ∣ M → ∀ r (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, w676963 x → (∀ t ∈ Metric.ball (0 : ℂ) 1, w228768 (w228282.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, w496948 l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) ∧ ∀ a b,
    w890648 a (fun t => Sum.elim (w536605 (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    w890648 b (fun t => w810138.F.v343061 (w228768 (w228282.co M) θ) c₀ (x t)) → w457948 l (x 0) + 1 ≤ a + b
def _root_.w740358.w663183 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), w810138.F.v556251 (B.X r) (w810138.F.w357546 θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ w810138.F.dim (B.X r) (w810138.F.w357546 θ) (v657442 M 𝔲 p) = k ∧ w228282.w642562.w775760 𝔲 N s.1 p.1 ∧ w219439 B.E N (B.v687841 p) (B.v687841 s)) →
    (∀ p ∈ F, ∀ q ∈ F, w478944 (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V p
def _root_.w740358.w054491 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun _ r M 𝔲 B _ _ θ => w810138.F.v347552 (B.X r) θ (v657442 M 𝔲) (w632472 M)
def _root_.w740358.w238545 (w568087 : ℕ) (S : w911996) : Prop := w740358.w981113 w568087 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ w810138.F.Spec (B.X r) θ (w060384 M 𝔲) (v657442 M 𝔲) (w632472 M) ζ
def _root_.w740358.w653445 (w568087 : ℕ) (S : w911996) : Prop := w740358.w981113 w568087 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  w810138.F.v556251 (B.X r) (w810138.F.w704162 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, w810138.F.w047238 K d (θ p) →
    ¬ w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V p → w632472 M (v657442 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      w810138.F.v089376 (B.X r) θ σ p p' ∧ (w903345 𝔲 c p'.1 ∨ H.v721114 B.D p'.2 c)
end w175273
end
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter Topology Metric MvPolynomial w892357
open w810138 (w300491 w478944 w890648 w536605)
open w810138.F (w357546 w704162 w340002)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.w740358.w523886 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun _ r _ _ B _ _ θ => ∀ W, w234091.w056596 B.E 3 W → w810138.F.v556251 (B.X r) (w357546 θ) {x ∈ B.X r | B.v687841 x ∈ W}
def _root_.w740358.w074711 (w568087 : ℕ) (S : w911996) : Prop := w740358.w981113 w568087 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', w810138.F.v089376 (B.X r) θ σ x x') ∧ ∀ x', w810138.F.v089376 (B.X r) θ σ x x' → ∃ u, (S.C B.E).w180751 σ (B.v687841 x) (B.v687841 x') u
def _root_.w740358.w512508 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun g r M 𝔲 B _ _ θ => ∀ V (Z : w228282.w380327 g r M 𝔲) (x : ℂ → B.P r), w810138.F.v556251 (B.X r) (w357546 θ) V → w676963 x →
  (x 0).1 ∈ Z.v129527 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, w496948 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) → w890648 (1 + w457948 (l ⊓ w240665 𝔲 (x 0)) (x 0)) fun t => v811181 (x t)) →
    w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V (x 0)
def _root_.w740358.w955022 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun _ r M 𝔲 B _ _ θ => ∀ V, w810138.F.v556251 (B.X r) (w357546 θ) V → ∀ p ∈ V,
  ¬ w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V p → w228282.w642562.w740649 𝔲 {T | (T, p.2) ∈ V} p.1
def _root_.w740358.w294480 (w568087 : ℕ) (Q : ∀ (g r M : ℕ) (𝔲 : w228282.Sub r) (_ : w228282.v974137 g r M 𝔲) (B : w892357 g) (κ : Type) [Fintype κ], (w295602 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  w056784.w541745 w568087 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def _root_.w740358.w918180 (w568087 : ℕ) : Prop := w740358.w294480 w568087 fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, w810138.F.v827334 (B.X r) (w228768 (w228282.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, w810138.F.v556251 (B.X r) (w704162 (w228768 𝒟.θ θ) K) W ↔
      w810138.F.v556251 (B.X r) (w704162 (w228768 (w228282.co M) θ) K) W ∧ ∀ x ∈ W, v460018 (w228282.v482476 g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, w228282.v857391 K (w228768 𝒟.θ θ x) ≤ w228282.v857391 K (w228768 (w228282.co M) θ x) ∧
      w228282.v857391 K (w228768 (w228282.co M) θ x) ≤ w228282.v857391 K (w228768 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (v460018 (w228282.v482476 g 𝔲, ⊥) x ⊆ w810138.F.v807956 (B.X r) (w228768 (w228282.co M) θ) K x →
        w228282.v857391 K (w228768 (w228282.co M) θ x) = w228282.v857391 K (w228768 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, w228282.w419489 γ → ∀ δ ∈ B.D.w499190 3, w810138.F.w003027 (B.X r) (w357546 (w228768 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = v481252 γ δ x
def _root_.w740358.w653414 (w568087 : ℕ) : Prop := ∀ g, w056784.w054713 w568087 g fun M => ∀ r (𝔩 : w810138.Lie (g + r)) T, w228282.w496948 𝔩 T →
  w810138.F.v556251 (w228282.w982834 g r) (w357546 (w228282.co M)) (w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 𝔩 T))
def _root_.w740358.w896972 (w568087 : ℕ) : Prop := w740358.w294480 w568087 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, w496948 l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ v460018 l x, w228282.v857391 K (w228768 (w228282.co M) θ z) ≤ w457948 l x
def _root_.w740358.w062083 (w568087 : ℕ) : Prop := w432984 → w436873 → w968803 → w740358.w918180 w568087 → w390167 → w740358.w896972 w568087 → w740358.w809032 w568087
def _root_.w740358.w988841 (w568087 : ℕ) : Prop := w573373 → w432984 → w257035 → w436873 → w968803 → w093973 → w930873 → w740358.w282578 w568087 → w740358.w918180 w568087 → w740358.w809032 w568087 → w882513 → w823841 → ∀ S, w740358.w074711 w568087 S → w740358.w238545 w568087 S
def _root_.w740358.w954978 (w568087 : ℕ) : Prop := ∀ g, w056784.w054713 w568087 g fun M => 3 ∣ M → ∀ r 𝔲 w036708 (𝒟 : w228282.v974137 g r M 𝔲) (w767104 : w228282.v974137 g r M w036708) (B B' : w892357 g) (E₂ : w063846) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : w295602 B.D.n ℝ → κ → ℂ) (θ' : w295602 B'.D.n ℝ → κ' → ℂ) 𝒯 w942810 (K : Subfield ℂ),
  w234091.w028215 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' w942810 → w340002 ≤ K → (∀ y, B.D.w296332 y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.w296332 y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, w228282.w668408 𝔥 Y → ∃ T T', Y = w228282.w228578 T T' ∧
    ∀ Z ∈ w228282.v460018 (w228282.v482476 g 𝔲) T, ∀ Z' ∈ w228282.v460018 (w228282.v482476 g w036708) T', w228282.w668408 𝔥 (w228282.w228578 Z Z')) →
  w810138.F.v556251 (B.X r ×ˢ B'.X r) (w704162 (fun x (i : _ × _) => w228768 𝒟.θ θ x.1 i.1 * w228768 w767104.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ w059429 M {p.1}, ∃ z' ∈ w059429 M {p.2}, v033979 B B' e₂ 𝔥 G z z'}
def _root_.w740358.w608910 (w568087 : ℕ) : Prop := w492672 → w432984 → w257035 → w436873 → w093973 → w740358.w282578 w568087 → w740358.w918180 w568087 → w740358.w809032 w568087 → w616915 → w740358.w512508 w568087 → w477166 → w740358.w663183 w568087 ∧ w740358.w054491 w568087
def _root_.w740358.w558847 (w568087 : ℕ) (Q : ∀ (S : w911996) (g M : ℕ), (∀ a : w529675 g M, w417289 S a) → w529675 g M → Prop) : Prop :=
  ∀ (S : w911996) g, w056784.w054713 w568087 g fun M => 3 ∣ M → ∀ f a, Q S g M f a
def _root_.w740358.w282450 (w568087 : ℕ) : Prop := w740358.w558847 w568087 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, w496948 l x₀ → w228282.v482476 g a.𝔲 ≤ l.1 →
  ∃ 𝔮 w271382 w200115 w056375 t, ∃ (E' : w063846), ∃ e', ∃ h : w234091.w028215 (E := E') e', w228282.v811615 𝔮 l.1 w271382 w200115 ∧
    (∀ x, w496948 l x → w228282.w668408 𝔮 x.1 ∧ w457948 l x = w457948 l x₀ ∧ ∃ x', w812906 l w271382 t x x') ∧
    ∃ R : (f a).v657442.v667774 (f ⟨a.r, w200115, w056375, a.B.up h⟩).v657442, R.lam + Module.finrank ℚ a.𝔲 = w457948 l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ w059429 M {p}, ∃ x' ∈ w059429 (B := a.B.up h) M {p'}, w812906 l w271382 t x x'
def _root_.w740358.w176406 (w568087 : ℕ) : Prop := w740358.w292993 w568087 fun _ r M 𝔲 B _ _ θ => w810138.F.w755641 (B.X r) (w357546 θ) (w930344 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  w810138.F.w989219 (B.X r) (w357546 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, w810138.F.v556251 (B.X r) (w357546 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
end w175273
end
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter Topology Metric MvPolynomial w892357
open w810138 (w300491 w478944 w890648 w613553)
open w810138.w468798 (w612121 sym w598045)
open w810138.F (w357546 v343061)
open w581521.v783488 (w207321 w369767 w591428 w027251 w925139 w052118 w919917)
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.w740358.w683756 (w568087 : ℕ) : Prop := w056784.w541745 w568087 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : w870640) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ w228282.w982834 g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    w228282.w642562.w882505 M ∈ k → (∀ i, w022064 (𝒟.θ T) i ∈ k) → w228282.w642562.w703009 M T k₁ y → w228282.w642562.w536022 M 𝔲 T → w228282.w642562.w740649 𝔲 V T →
    w654877 k (w228282.w642562.v261831 M 𝔲 T) t → ht y ≤ C * (w909225 k + t + Module.finrank ℚ k + ht a)
end w175273
end
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter Topology w892357
open w810138 (w300491 w478944)
open w810138.F (w357546)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.w740358.w944105 (w568087 : ℕ) (Q : ∀ (n : ℕ) (D : w194980 n) (_ : w295602 n ℂ) (κ : Type) [Fintype κ], (w295602 n ℂ → κ → ℂ) → Subgroup (w473129 n) → Prop) : Prop :=
  w740358.w292993 w568087 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : v200799 D μ₀ r B 𝔲) Γ, μ₀ ∈ w715738 D → e.v854328 M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def _root_.w740358.w549248 (w568087 : ℕ) : Prop := w740358.w944105 w568087 fun _ D μ₀ _ _ Θ _ => ∀ W, w810138.F.v556251 (v202846 D μ₀) (w357546 Θ) W → w810138.F.v556251 (v202846 D μ₀) (w414667 D μ₀) W
def _root_.w740358.w772392 (w568087 : ℕ) : Prop := w740358.w944105 w568087 fun _ D μ₀ _ _ Θ Γ => ∀ W, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) W → w810138.F.v556251 (v202846 D μ₀) (w357546 Θ) W
end w175273
end
namespace w740358
def w217989 (w568087 : ℕ) : Prop := ∀ g, w056784.w054713 w568087 g fun M => ∀ r, w228282.w642562.w860403 g r M fun _ _ _ => True
structure w084172 (w568087 : ℕ) : Prop where
  (good : w228282.w928204 w568087) (w248965 : w228282.w676879 w568087) (pair : w228282.w977105 w568087) (as : w228282.w039645 w568087)
end w740358
