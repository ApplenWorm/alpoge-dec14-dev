import P.M46262
import P.M16108

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w022443 w046834 v163401 w889322 v968609 w688599 w849500 w383030 v166931)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

structure w322632 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : v574918 (g + r) → F) : Prop where
  pure : w810138.w527224.w911996 h ζ fun a => u (v504839 a)
  even : ∀ a, u (-a) = u a
  w443008 : ∀ a n, u (a + (2 * h) • v504839 n) = ζ (4 * h ^ 2 * v458770 n + 2 * h * v657442 (v504839 n) a) * u a
  low : ∀ a j, u (a + low ℤ g j) = ζ (v657442 (low ℤ g j) a) * u a
  w404077 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → 2 ^ g * (u a * u b * u c * u d) = ∑ e : w613553 g → Fin 2,
    ζ (2 * h * v657442 y (v504839 (v229546 e))) * (u (a + y + h • v504839 (v229546 e)) * u (b + y + h • v504839 (v229546 e)) * u (c + y + h • v504839 (v229546 e)) *
      u (d + y + h • v504839 (v229546 e)))
  nz : ∀ a, ∃ e, u (a + h • v504839 e) ≠ 0
def w055004 : Prop := ∀ g r (h : ℕ), 0 < h → ∀ T ∈ w982834 g r, w322632 h (w977481 h) fun a => v956908 T fun i => (a i : ℚ) / (2 * h)
def v139598 (L : ℕ) (a : v460876 (g + r) ℤ) : Prop := w217070 32 (w769232 a) 1 ∧
  w217070 (32 * L ^ 2) (aᵀ * J (Fin (g + r)) ℤ * a) (J (Fin (g + r)) ℤ) ∧
  ∀ j, a (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 ∧ ∀ i, (16 : ℤ) ∣ a (w694113 g r (.inl i)) (.inr (Fin.natAdd g j))
def w161820 (c₀ : w529675 g M) (T : w300491 (g + r)) (O : ValuationSubring ℂ) : Prop := (∀ c, F.v343061 (w228282.co M) (none, c₀) T c ∈ O) ∧
  ∃ U : Finset (w247873 g r M), w161086 U ∧ ∀ c ∈ U, O.valuation (F.v343061 (w228282.co M) (none, c₀) T c) = 1
def w085977 : Prop := ∀ g r M (L : ℕ) (c₀ : w529675 g M), 64 ∣ M → Odd L → ∀ T ∈ w982834 g r, ∀ (κ : ℂ) (O : ValuationSubring ℂ)
  (a b : v460876 (g + r) ℤ), O.valuation (M * L : ℂ) = 1 → O.valuation κ = 1 → w161820 c₀ T O → v139598 L a → v139598 L b →
  (∀ x, w720778 L x → O.valuation (w204465 L c₀ T (a *ᵥ x) - κ * w204465 L c₀ T (b *ᵥ x)) < 1) → w217070 L a b ∧
    ((∃ e : ℕ, κ ^ (M * L) ^ e = 1) → ∀ x, w720778 L x → w204465 L c₀ T (a *ᵥ x) = κ * w204465 L c₀ T (b *ᵥ x))
def w785727 : Prop := ∀ g r M, Lw g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : w529675 g M), ∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r,
  w228282.co M T (none, c₀) ≠ 0 → σ (w642562.w882505 M) = w642562.w882505 M → (∀ c, σ (F.v343061 (w228282.co M) (none, c₀) T c) = F.v343061 (w228282.co M) (none, c₀) T' c) →
  ∃ u, w219914 σ T T' u ∧ ∃ k : ℕ, ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → (σ (w977481 (2 * L) 1) = w977481 (2 * L) 1 → v139598 L (u N)) ∧
    ∀ a, σ (w204465 L c₀ T a) = w642562.w882505 M ^ k * w204465 L c₀ T' (u N *ᵥ a)
def w360912 : Prop := ∀ g r M, Lw g M → ∀ (c₀ : w529675 g M) (γ : w467740 (g + r)), γ ∈ w457624 g r M → w217070 4 (w769232 γ.1) 1 → v568754 M γ ∧
  (∀ L, v139598 L γ.1) ∧ ∃ k : ℕ, ∀ T ∈ w982834 g r, w228282.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L →
    (∀ a, w204465 L c₀ T a = w642562.w882505 M ^ k * w204465 L c₀ (v089970 γ.1 T) (γ.1 *ᵥ a)) ∧
    (w217070 (32 * L ^ 2 * M ^ 2) γ.1 1 → w204465 L c₀ (v089970 γ.1 T) = w204465 L c₀ T)
def w550070 : Prop := ∀ g r M m, Lw g M → ∀ (I : w611616 g r M m) c₀ a T T' (S : Fin m → ℂ) C X 𝔲 (L : ℕ) (O : ValuationSubring ℂ) σ,
  w588642 I c₀ T T' S → Is I C X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → w886607 𝔲 → Odd L → O.valuation (M * L : ℂ) = 1 →
  (∀ i, S i ∈ O) → w521768 O σ → (∀ c, σ (S (I.u c)) = S (I.u' c)) →
    w902096 L (v549765 L 𝔲 T T' (.inl a)) (S I.ζ) (S I.z) (w204465 L c₀ T) (w204465 L c₀ T') O (.inl a : w642718 g r M)
def w903031 : Prop := ∀ g r M, Lw g M → ∀ (c₀ : w529675 g M) (T : w300491 (g + r)) (k : w870640) [NumberField k] y 𝔲 (l n a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), w703009 M T k y → w228282.co M T (none, c₀) ≠ 0 → w886607 𝔲 → l.Prime → M + 2 * (g + r) < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N, ∃ s : ℤ, IsCoprime s ((l ^ n : ℕ) : ℤ) ∧ w685173 (l ^ n) N ∧ w761908 (l ^ n) (w902915 𝔲 T) N ∧
    ∀ a η D j, w405956 (l ^ n) z (w204465 (l ^ n) c₀ T) O a η D j → w993658 (l ^ n) N s a D j

section
variable {n : ℕ} {𝕃 : Type} [Field 𝕃] [CharZero 𝕃]
structure w892023 (g r : ℕ) (𝕃 : Type) [Field 𝕃] where
  ζ : ℕ → ℤ → 𝕃
  (U U' : ℕ → v574918 (g + r) → 𝕃)
  j : 𝕃 →+* ℂ
  (T T' : w300491 (g + r))
def w892023.w186797 (G : w892023 g r 𝕃) (c₀ : w529675 g M) (w : 𝕃) (e L : ℕ) (φ : 𝕃 → ℂ) (T T' : w300491 (g + r)) : Prop :=
  (∀ k, φ (G.ζ L k) = w977481 (2 * L) k) ∧ ∀ a, w720778 L a →
    φ (w ^ e * G.U L a) = φ w ^ e * w204465 L c₀ T a ∧ φ (w ^ e * G.U' L a) = φ w ^ e * w204465 L c₀ T' a
def w892023.v364617 (G : w892023 g r 𝕃) (I : w611616 g r M m) (c₀ : w529675 g M) (ξ : Fin m → 𝕃) : Prop := w588642 I c₀ G.T G.T' (fun i => G.j (ξ i)) ∧
  ∀ L, Odd L → (∀ k, G.j (G.ζ L k) = w977481 (2 * L) k) ∧ ∀ a, G.j (G.U L a) = w204465 L c₀ G.T a ∧ G.j (G.U' L a) = w204465 L c₀ G.T' a
def w892023.K (G : w892023 g r 𝕃) (L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) : IntermediateField (v436134 T) 𝕃 :=
  IntermediateField.adjoin (v436134 T) (Set.range ξ ∪ Set.range (G.ζ L) ∪ G.U L '' {a | w720778 L a} ∪ G.U' L '' {a | w720778 L a})
structure w063846 (I : w611616 g r M m) (C : ℕ) (t : w642718 g r M) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃)
    (ev : w377109 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : v827334 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, w418758 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  ty : Is I C X ξ t
  ne : S I.z ≠ 0
abbrev TM (g r n m : ℕ) := w052118 (w354531 g r) (Option (Fin n)) (Fin m)
structure w351293 (I : w611616 g r M m) (c₀ : w529675 g M) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (c Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ)
    (S : Set (TM g r n m)) (Γ : Subgroup (w467740 (w354531 g r))) (ρ : Bool → Γ →* w467740 (g + r)) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  w321856 : w775528 c Y (v132272 J) S Γ ρ
  st : ∀ j γ, v568754 M (ρ j γ)
  w715738 : ∀ p ∈ S, w588642 I c₀ (w210497 false p.2.1) (w210497 true p.2.1) p.2.2 ∧ ∃ φ : w377109 T →+* ℂ,
    p.1 = w364621 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : 𝕃 ≃ₐ[v436134 T] 𝕃) i, σ (ξ i) ≠ ξ i → ∃ b ∈ w377109 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * w059768 T J) ^ k
def w265173 (G : w892023 g r 𝕃) (c₀ : w529675 g M) (e L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (φ : 𝕃 → ℂ) (p : TM g r n m) : Prop :=
  p.1 = w364621 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.w186797 c₀ (T 0) e L φ (w210497 false p.2.1) (w210497 true p.2.1)
end
def w655999 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  w063846 I C t S X Z T ξ ev N → w588642 I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, w351293 I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = w364621 (fun i => val ev (T i)) ∧ w210497 false p.2.1 = T₁ ∧ w210497 true p.2.1 = T₂ ∧ p.2.2 = S
def w867174 : Prop := ∀ g r M m n, Lw g M → ∃ c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : w892023 g r 𝕃) (L : ℕ), w063846 I C t S X Z T ξ ev N → Odd L → G.v364617 I c₀ ξ → (∀ k, G.ζ L k ∈ w455416 T) ∧
  (∀ a, w720778 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ w455416 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ w455416 T) ∧ FiniteDimensional (v436134 T) (G.K L T ξ) ∧
  Module.finrank (v436134 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (v436134 T) (Set.range x) ∧ ∀ i, w357067 T (x i) (X ^ c) (2 ^ X ^ c)
def w192008 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ
  (G : w892023 g r 𝕃) (l : ℕ), w063846 I C t S X Z T ξ ev N → w351293 I c₀ T ξ c Y J 𝒮 Γ ρ → Odd l → G.v364617 I c₀ ξ →
    v405171 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J)
def w284500 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ,
  w063846 I C t S X Z T ξ ev N → w351293 I c₀ T ξ c Y J 𝒮 Γ ρ → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ (G : w892023 g r 𝕃) (e₀ : ℕ),
    G.v364617 I c₀ ξ ∧ G.T = w210497 false p₀.2.1 ∧ G.T' = w210497 true p₀.2.1 ∧ p₀.1 = w364621 (fun i => G.j (T i)) ∧ ∀ L, Odd L → ∀ e, e₀ ≤ e →
      (∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w265173 G c₀ e L T ξ (val φ) p) ∧
      (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : 𝕃 ≃ₐ[v436134 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ w265173 G c₀ e L T ξ (fun a => G.j (σ a)) p) ∧
      ∀ σ : 𝕃 ≃ₐ[v436134 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, w265173 G c₀ e L T ξ (fun a => G.j (σ a)) p
def w578065 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮 Γ ρ
  s y k β w443008 R, w063846 I C t S X Z T ξ ev N → w351293 I c₀ T ξ c Y J 𝒮 Γ ρ → w369169 (w965520 (v132272 J)) 𝒮 Γ ρ Y s y k β w443008 R → ∀ i,
    (∀ j, w849500 s y fun u => (β i u).2 j) ∧ ((∃ q, 0 < q ∧ w383030 (fun u => (β i u).2 I.z) q) →
      ∃ κ, w931005 ρ (fun u => (β i u).1) κ (R i) t)
def w357213 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮
  (Γ : Subgroup (w467740 (w354531 g r))) ρ s y k β w443008 R i (γ : Γ) κ u₀ O (l n₀ : ℕ) 𝓗, w063846 I C t S X Z T ξ ev N →
  w351293 I c₀ T ξ c Y J 𝒮 Γ ρ → w369169 (w965520 (v132272 J)) 𝒮 Γ ρ Y s y k β w443008 R → v166931 s y u₀ O → O.valuation ((β i u₀).2 I.z) < 1 →
  w931005 ρ (fun u => (β i u).1) κ (R i) t → l.Prime → M + Y < l → (∀ a b, w249114 (l ^ n₀) t.isLeft a b → 𝓗 b → 𝓗 a) →
    let q := w468274 γ.1 (β i u₀)
    (v747052 (l ^ n₀) 𝓗 (q.2 I.ζ) (q.2 I.z) (w204465 (l ^ n₀) c₀ (w210497 false q.1)) (w204465 (l ^ n₀) c₀ (w210497 true q.1)) O t ↔
      𝓗 (w691979 ρ κ (R i) γ t))
def w167719 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ C t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N (L e : ℕ)
  (G : w892023 g r 𝕃) 𝓗 (w : ValuationSubring ℂ) (O : ValuationSubring 𝕃), w063846 I C t S X Z T ξ ev N → w588642 I c₀ T₁ T₂ S → Odd L →
  G.v364617 I c₀ ξ → G.w186797 c₀ (T 0) e L (val ev) T₁ T₂ → (∀ a, w720778 L a → T 0 ^ e * G.U L a ∈ w377109 T ∧ T 0 ^ e * G.U' L a ∈ w377109 T) →
  val ev (T 0) ≠ 0 → w.valuation (M * N : ℂ) = 1 → (∀ i, S i ∈ w) → w902096 L 𝓗 (S I.ζ) (S I.z) (w204465 L c₀ T₁) (w204465 L c₀ T₂) w t →
  w250134.Over (w059768 T) (MvPolynomial.X 0) O → O.valuation (ξ I.z) < 1 → w688599 T (G.K L T ξ) ev w O →
  (t.isLeft → w870515 L (ξ I.ζ) (G.U L) (G.U' L) O M) → v747052 L 𝓗 (ξ I.ζ) (ξ I.z) (G.U L) (G.U' L) O t
def w083532 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : w611616 g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), w063846 I C t S X Z T ξ ev N → w588642 I c₀ T₁ T₂ S → X ^ c ≤ Z → w886607 𝔲 →
  Module.finrank ℚ (w902915 𝔲 T₁) = Module.finrank ℚ (w902915 𝔲 T₂) → v426013 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (w219439 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < w219439 ∧
    w219439 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → X ^ c < l → ∃ (n₀ e : ℕ) (G : w892023 g r 𝕃) (w521630 : w377109 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[v436134 T] 𝕃)), 0 < n₀ ∧ w063846 I C t S X Z T ξ w521630 N ∧ G.v364617 I c₀ ξ ∧
      G.w186797 c₀ (T 0) e (l ^ n₀) (val w521630) T₁ T₂ ∧
      (∀ a, w720778 (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ w377109 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ w377109 T) ∧
      v405171 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ w250134.Over (w059768 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (v436134 T) (G.K l T ξ) ∧ v795985 O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[v436134 T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → w870515 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (w810138.w527224.v132842 O σ) M) ∧
        (v747052 (l ^ n₀) (v549765 (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (w810138.w527224.v132842 O σ) t → v163401 (G.K l T ξ) σ ∈ 𝓑)
def w655209 : Prop := w520961 → w655999 → w867174 → w192008 → w284500 → w578065 → w357213 → w360912 → w810138.w527224.w964849 → w810138.w527224.w840114 → w810138.w527224.w547983 →
  w810138.w527224.w947552 → w810138.w527224.w837773 → w083532
def w252722 : Prop := w250134.w197067 → w250134.w092639 → w250134.w907405 → w810138.w527224.w243048 → w083532 → w867174 → w167719 → w810138.w527224.w642110 → w810138.w527224.w026662 → w404009 → w930260 →
  w810138.w527224.w687109 → w510955
def w072000 : Prop := w380013 → w510955 → w550070 → w785727 → w460226 → w810138.w527224.w102575 → w930260 → w701186 → w363719 → w962156
def w398138 : Prop := w510955 → w903031 → w930260 → w971503 → w907858 → w294783
end w228282.w642562
