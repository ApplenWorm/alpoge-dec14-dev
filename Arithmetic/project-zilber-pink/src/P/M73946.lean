import P.M42106
import P.M16108

set_option autoImplicit false
noncomputable section
namespace w175273.R
open Matrix Complex MvPolynomial w581521 w581521.H w581521.w063846 NumberField
open w810138.w250134 (w455416 w377109 v436134 val w059768 v405171 v795985)
open w810138.w527224 (v074912 w965520 w046834 v163401)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 w925139 w467740)
open w228282.w642562 (w022064 ht w654877 w337852)
abbrev v921748 := ValuationSubring ℂ → Prop
def w779472 (D : w063846) (y : w295602 D.n ℝ) (v : w427199 D.n ℤ) : Submodule ℤ (w427199 D.n ℤ) := Submodule.span ℤ {w | w345746 D y v w}
def w797647 : Prop := ∀ (D : w063846) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : w207321) (R : w682678 D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 g (Option d) e)) (Γ : Subgroup (w467740 g)), 2 ≤ X → v074912 X h →
  MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, w217210 4 (R.ρ j γ).1.1 1) → w080832 X S Γ →
  w864335 R c₀ X S → ∃ r y n β w443008 T, w482298 R (w965520 h) S Γ X r y n β w443008 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.w499190 3), w261936 D U (R.pt false s.2.1) → D.v547096 U N v →
      v721114 D (R.pt false s.2.1) (X ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∃ w ∈ w779472 D (R.pt false s.2.1) v, ∀ i v',
          ((∃ b, w977758 D (fun u => R.pt false (β i u).1) b ∧ w977758 D (fun u => R.pt true (β i u).1) (v089970 (κ i).1 b)) →
            R.pt true s.2.1 ≠ v089970 (κ i).1 (R.pt false s.2.1) → w046834 K c fun γ : Γ => lam R l (w293067 l w) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → w046834 K c fun γ : Γ => lam R l (w293067 l w) v' (κ i) (T i) γ false)
def w249175 : Prop := w608355 fun D C ζ => ∀ m n, w988602 C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : v167553 C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), w704127 I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  w261936 D U (x false) → D.v547096 U N₀ v →
  v721114 D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (w219439 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < w219439 ∧ w219439 ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : w046264 C ζ m₀ l Y), l.Prime → ¬ l ∣ w219439 → 2 ≤ Y → ∃ w ∈ w779472 D (x false) v,
    ∃ (G : w892023 Λ L) (w521630 : w377109 T →+* ℂ) (O : ValuationSubring L), w704127 I ζ x S X Z T ξ w521630 N ∧ G.v364617 I ξ ∧ G.w186797 I (val w521630) x ∧
      v405171 T (G.K T ξ) (T 0 * aeval T J) ∧ w810138.w250134.Over (w059768 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, v667774 Λ G.U (w810138.w527224.v132842 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[v436134 T] L), B.card * K ≤ c * Module.finrank (v436134 T) (G.K T ξ) ∧ v795985 O B ∧
        ∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ (ξ I.z)) < 1 → v747052 Λ (w293067 l w) v' ξ G.U (w810138.w527224.v132842 O σ) I.t → v163401 (G.K T ξ) σ ∈ B
def w806987 {D : w063846} {C : D.v410370} {m : ℕ} (I : v167553 C m) (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → w295602 D.n ℝ) {k : w870640} (y : Fin m → k) (𝒬 : v921748) : Prop :=
  (∀ O, 𝒬 O → (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1) ∧
  ∀ l Y (Λ : w046264 C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ N₁ : ℕ, 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ v, w661643 C (x false) v → ∃ v',
    ∀ O O' : ValuationSubring ℂ, 𝒬 O → (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → O.valuation (N₁ : ℂ) = 1 →
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → w902096 I Λ (w293067 l v) v' P x (fun i => y i) O' I.t
def w447711 : Prop := w608355 fun D C ζ => ∀ m₀ m c₁, w988602 C → w790695 C ζ m₀ → w170503 C → ∃ c : ℕ, ∀ (I : v167553 C m) x (k : w870640) [NumberField k]
  (y : Fin m → k) (P : ℕ) 𝒬, w588642 I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → 2 ≤ P → w806987 I ζ m₀ c₁ P x y 𝒬 →
  v721114 D (x false) (P ^ c) ∨ w654877 k 𝒬 (ht y / P + P ^ c)
open Classical in
def w001338 : Prop := w608355 fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (v343061 (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : v167553 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : w870640) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : v921748),
    w145762 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → w588642 I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    w806987 I ζ m₀ c P x y 𝒬
def w236753 (t : Bool) : Prop := w608355 fun D C ζ => ∀ m₀, ∃ m c : ℕ, ∀ y y' (k : w870640) [NumberField k] ξ (P : ℕ), w830832 C y k ξ → C.w231743 k y' → 2 ≤ P →
  ∃ ℱ : Finset v921748, ℱ.card ≤ P ^ c ∧ w654877 k (fun O => (w839332 C y O ↔ ¬ t) ∧
      (t → w337852 (w022064 (C.θ 3 y)) (w022064 (C.θ 3 y')) O ∧ y' ∉ w059429 (D.w499190 3) {y}) ∧ ∀ 𝒬 ∈ ℱ, ¬ 𝒬 O) (ht ξ / P + P ^ c) ∧
    ∀ 𝒬 ∈ ℱ, ∃ (I : v167553 C m) (x : _) (k' : w870640) (_ : NumberField k') (η : Fin m → k'), k ≤ k' ∧ x false = y ∧ w588642 I ζ x (fun i => η i) ∧
      η I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c * Module.finrank ℚ k ∧ ht η ≤ P ^ c * (ht ξ + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' η ∧ w806987 I ζ m₀ c P' x η 𝒬
def w807955 : Prop := w958191 → w797647
def w805224 : Prop := w797647 → w249175
def w875239 : Prop := w228282.w642562.w930260 → w228282.w642562.w404009 → w840362 → w249175 → w447711
def w846295 : Prop := w228282.w642562.w930260 → w228282.w642562.v019152 → w001338 → w236753 false
def w807701 : Prop := w228282.w642562.w930260 → w447711 → w236753 true → w236753 false → ∀ S : w911996, (∀ D, w170503 (S.C D)) → w084010 S → v116446 S → w360744 S
end w175273.R
