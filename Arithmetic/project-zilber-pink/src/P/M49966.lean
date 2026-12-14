import P.M18392
import P.M23627
import P.M34855
import P.M52665
import P.M71941

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter Topology Metric MvPolynomial w892357
open w810138 (w300491 w478944 w890648 w613553)
open w810138.w468798 (w612121 sym w598045)
open w810138.F (w357546 v343061)
open w581521.v783488 (w207321 w369767 w591428 w027251 w925139 w052118 w919917)
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure w551701 {g : ℕ} (B : w892357 g) (r L M : ℕ) where
  c : v783488.w122178 B.D
  ε : w228282.w457624 g r L →* ℤˣ
  a : w228282.w457624 g r L × B.D.w499190 M → (w612121 (g + r) ⊕ Fin c.N → ℂ) → w612121 (g + r) ⊕ Fin c.N → ℂ
  ρ : w228282.w457624 g r L × B.D.w499190 M →* Matrix (w613553 (g + r) ⊕ Fin B.D.n) (w613553 (g + r) ⊕ Fin B.D.n) ℤ
  (w418446 w193074 : Matrix (w613553 (g + r) ⊕ Fin B.D.n) (w613553 (g + r) ⊕ Fin B.D.n) (MvPolynomial (w612121 (g + r) ⊕ Fin c.N) ℂ))
  op : IsOpen {v : w612121 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ w228282.w468798.w679305 g r ∧ v ∘ .inr ∈ c.Ω}
  law : ∀ v ∈ {v : w612121 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ w228282.w468798.w679305 g r ∧ v ∘ .inr ∈ c.Ω}, a 1 v = v ∧ ∀ γ,
    a γ v ∈ {v : w612121 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ w228282.w468798.w679305 g r ∧ v ∘ .inr ∈ c.Ω} ∧ AnalyticAt ℂ (a γ) v ∧
      ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : w193074 * w418446 = 1 ∧ fromBlocks (fromBlocks 0 0 0 1 : w810138.v460876 (g + r) ℂ) 0 0 (B.D.v132842 B.D.y₀) *
    fromBlocks (fromBlocks 0 0 0 1 : w810138.v460876 (g + r) ℂ) 0 0 (B.D.v132842 B.D.y₀) = fromBlocks (fromBlocks 0 0 0 1) 0 0 (B.D.v132842 B.D.y₀)
  ha : ∀ γ v, a γ v = Sum.elim (w810138.w468798.w177209 γ.1.1 (v ∘ .inl)) (c.cd (v089970 γ.2.1 (c.pt (v ∘ .inr)))) ∧
    ρ γ = fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1
  hT : ∀ v, w418446.map (eval v) = fromBlocks (fromBlocks 1 (sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (c.B *ᵥ v ∘ .inr)) ∧
    w193074.map (eval v) = fromBlocks (fromBlocks 1 (-sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (-(c.B *ᵥ v ∘ .inr)))
section
variable {g r L M : ℕ} {B : w892357 g} (G : w551701 B r L M)
abbrev w551701.w281695 : w207321 := ⟨_, _, _, _, G.a, G.ρ, G.w418446, G.w193074, _, G.op, G.law, G.inv⟩
def w551701.v749107 (v : w612121 (g + r) ⊕ Fin G.c.N → ℂ) : B.P r := (sym (v ∘ .inl), G.c.pt (v ∘ .inr))
end
def w373930 (Q : ∀ (g r L M : ℕ) (B : w892357 g), w551701 B r L M → Prop) : Prop := ∀ g, w810138.w143928 fun L => ∀ r M B G, 3 ∣ L → 0 < M → 3 ∣ M → Q g r L M B G
def w266326 : Prop := ∀ g r L M (B : w892357 g) ε, ∃ G : w551701 B r L M, G.ε = ε
def w583124 : Prop := ∀ g r L M M' (B : w892357 g) c₀ (X : w228282.w468798.w122178 g r M' L c₀) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯 k₀,
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → ∀ x ∈ B.X r, w810138.w468798.w074208 x.1 ∈ X.U.Ω → θ x.2 k₀ ≠ 0 →
  ∃ (G : w551701 B r L M) (U : w369767 G.w281695 (Fin X.n ⊕ Option κ)) (v₁ : _) (C : w591428 U v₁), G.v749107 v₁ = x ∧ U.Γ = ⊤ ∧ v783488.v405171 U ∧
    (∃ P, v783488.w067645 U P) ∧ (∀ v ∈ U.Ω, v ∘ .inl ∈ X.U.Ω ∧ U.x v ∘ .inl = X.U.x (v ∘ .inl) ∧ θ (G.v749107 v).2 k₀ ≠ 0 ∧
      ∀ k, U.x v (.inr (some k)) = v343061 θ k₀ (G.v749107 v).2 k) ∧ (∀ p, ∃ k, C.f (.inr p) = .inr (some k)) ∧
    (∀ p, C.f (.inl p) = .inl (X.C.f p)) ∧ ∀ v ∈ C.W, ∃ Y, C.G v = fromBlocks (X.C.w517287 (v ∘ .inl)) 0 0 Y
def w637248 : Prop := w373930 fun _ _ _ _ B G => ∃ R : H.w682678 B.E G.w281695, ∀ j v, R.pt j v = B.v687841 (G.v749107 v)
def w563077 : Prop := w373930 fun g _ _ _ B G => ∃ R : w027251 G.w281695 ((w613553 g ⊕ Fin B.D.n) ⊕ Unit),
  (∀ γ, R.ρ γ = fromBlocks (fromBlocks (w228282.w769232 γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
    ∀ v, R.K v = fromBlocks (fromBlocks (w810138.w040329 (w228282.v918804 (G.v749107 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.v749107 v).2)) 0 0 0
def w875892 : Prop := w373930 fun _ _ _ _ B G => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G.w281695 d e)) Γ
  (𝔥 : Submodule ℂ (v783488.v460876 G.w281695 ℂ)), w925139 h S Γ → IsConnected S → w598045 𝔥 → (∀ γ ∈ Γ, w810138.w468798.w337852 𝔥 (w919917 ℂ γ)) →
  (∀ b ∈ 𝔥, b.toBlocks₁₂ = 0 ∧ b.toBlocks₂₁ = 0) → ∃ U : w508236 B.E.n, (∀ p ∈ S, B.E.v970510 U (B.v687841 (G.v749107 p.2.1)) ∧
    ∀ q ∈ S, B.v687841 (G.v749107 q.2.1) ∈ B.E.v460018 U (B.v687841 (G.v749107 p.2.1))) ∧
    ∀ a, w234091.v780494 B.e 0 a ∈ U → fromBlocks 0 0 0 ((ad B.D.L ℚ a).map (Rat.cast : ℚ → ℂ)) ∈ 𝔥
def w270065 : Prop := v783488.w511764 → H.w847444 → w637248 → w563077 → w875892
def w834761 : Prop := w228282.w468798.w510082 → w228282.w468798.w793860 → v783488.w502376 → v783488.w447469 → v783488.w518247 → v783488.w811879 → w436873 → w093973 → w291254 → w583124 → w875892 → w925510

def w595740 : Prop := w294480 fun g r M _ _ B κ _ θ => ∃ L, ∃ G : w551701 B r L M, ∀ x₁ ∈ B.X r, ∃ (c₀ : w228282.w247873 g r M × κ) (m : ℕ) (e : w228282.w247873 g r M × κ → Fin m)
  (Ω : Set (v783488.w541248 G.w281695)) (φ : v783488.w541248 G.w281695 → Fin m → ℂ) (H : v783488.w541248 G.w281695 → v783488.v460876 G.w281695 ℂ) (X : v783488.w612121 G.w281695 → v783488.w541248 G.w281695 → v783488.w541248 G.w281695)
  (a : v783488.w612121 G.w281695 → Fin m → MvPolynomial (Fin m) ℂ) (C : v783488.w612121 G.w281695 → v783488.v460876 G.w281695 (MvPolynomial (Fin m) ℂ)) (h : B.P r → ℂ),
  h ∈ w357546 (w228768 (w228282.co L) θ) ∧ h x₁ ≠ 0 ∧ Ω = {v ∈ G.w281695.X | h (G.v749107 v) ≠ 0} ∧ AnalyticOnNhd ℂ φ Ω ∧
  (∀ z, (∀ f, (∀ v ∈ Ω, eval (φ v) f = 0) → eval z f = 0) → z ∈ φ '' Ω) ∧ ∀ v ∈ Ω, w228768 (w228282.co M) θ (G.v749107 v) c₀ ≠ 0 ∧
    φ v ∘ e = v343061 (w228768 (w228282.co M) θ) c₀ (G.v749107 v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧ v783488.v173046 v (H v)⁻¹ ∧
    (H v).toBlocks₁₂ = 0 ∧ (H v).toBlocks₂₁ = 0 ∧ (∀ z, ∃ s : v783488.w612121 G.w281695 → ℂ, z = ∑ k, s k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => φ v o) v (X k v) = eval (φ v) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((C k).map (eval (φ v)) * H v) p q
def w889083 : Prop := w294480 fun _ r M _ _ B _ _ θ => ∀ V, w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, w810138.F.w061664 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w930344 M ⊥) V W → ∃ l ∈ 𝒰, ∃ x, w496948 l x ∧
    IsLeast {Z | w930344 M ⊥ Z ∧ W ⊆ Z} (w059429 M (v460018 l x))
def w605788 : Prop := G.w706111 → w432984 → w436873 → w968803 → w093973 → w918180 → w809032 → w176406 → w954978 → w583124 → w925510 → w595740 → w889083
def w807955 : Prop := w432984 → w436873 → w093973 → w918180 → w809032 → w176406 → w889083 → w142869

def w683756 : Prop := w228282.w820043 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : w870640) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ w228282.w982834 g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    w228282.w642562.w882505 M ∈ k → (∀ i, w022064 (𝒟.θ T) i ∈ k) → w228282.w642562.w703009 M T k₁ y → w228282.w642562.w536022 M 𝔲 T → w228282.w642562.w740649 𝔲 V T →
    w654877 k (w228282.w642562.v261831 M 𝔲 T) t → ht y ≤ C * (w909225 k + t + Module.finrank ℚ k + ht a)
def w235611 : Prop := ∀ (D : w063846) (C : D.v410370) M, 0 < M → 3 ∣ M → ∃ (c : ℝ) (N : ℕ), 0 < N ∧ ∀ y ∈ D.X, ∀ (k : w870640) [NumberField k]
  (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k → (∀ i, (η i : ℂ) = w022064 (C.θ M y) i) →
  (∃ ξ, w830832 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 →
    w337852 (w022064 (C.θ M y)) (w022064 (C.θ M y')) O → w337852 (w022064 (C.θ 3 y)) (w022064 (C.θ 3 y')) O ∧
      (¬ H.w839332 C y O → y' ∈ w059429 (D.w499190 3) {y} → y' ∈ w059429 (D.w499190 M) {y})
def w929357 : Prop := w228282.w642562.w217989 → w228282.w642562.w078665 → w683756 → w970778 → w235611 → w432984 → w436873 → w511574 → w282578 → w809032 → w955022 → w663183 →
  ∀ S, w074711 S → w238545 S → w360744 S → w999093 S → w483112 S → w650551 S → w653445 S
def w354506 : Prop := Z.w993617 → Z.w449556 → Z.w681056 → Z.w994896 → Z.w098449 → w970778 → ∀ S, w999093 S
def w661643 {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) (v : w427199 D.n ℤ) : Prop :=
  ∀ σ u, C.w180751 σ y y u → ∀ M, 0 < M → w217210 M (u M * v) (v * u M)
def w345746 (D : w063846) (y : w295602 D.n ℝ) (v w : w427199 D.n ℤ) : Prop := ∃ (V : w508236 D.n) (N : ℕ) (p : w427199 D.n ℤ) (q : ℚ), D.v970510 V y ∧ D.v547096 V N p ∧
  w.map (Int.cast : ℤ → ℚ) = q • ∑ i, ∑ j, (p.map (Int.cast : ℤ → ℚ) * (w825663 D.L ℚ)⁻¹) i j •
    ⁅ad D.L ℚ (Pi.single i 1), ⁅ad D.L ℚ (Pi.single j 1), v.map (Int.cast : ℤ → ℚ)⁆⁆
def w840362 : Prop := ∀ (D : w063846) (C : D.v410370) y v w, w661643 C y v → w345746 D y v w → w661643 C y w
def w958191 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → w427199 D.n ℤ) (B : ℝ), D.w496948 U y → D.v547096 U N v → 2 ≤ B →
  (∀ i, w810138.w527224.w488775 B (x i)) → w399875.Stab (w399875.w387423 y y) (Set.range x) → ∃ V, D.v970510 V y ∧
    (∀ a ∈ D.pp y, a ∈ w398963 V ↔ ∀ z : w427199 D.n ℝ, (∀ i, Commute (w399875.w678029 (x i)) z) → w399875.w387423 a a z = 0) ∧
    ((∀ a ∈ w398963 V, w399875.w387423 a a (w399875.w678029 v) = 0) ∨ ∃ (w : w427199 D.n ℤ) (m : ℕ), w345746 D y v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ i, Commute (H.w293067 l (x i)) (H.w293067 l w)) → l ∣ m)
end w175273
