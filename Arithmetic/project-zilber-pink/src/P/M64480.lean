import P.M25832
import P.M94563
import P.M96084
import P.M96394

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 Matrix Complex MvPolynomial
open w810138.w468798 (w541248 w612121 sym w074208 w901389)
open w810138.N (w794850 v040221)
open w810138.w645496 (w870640 w231743 v489348 v512875)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w524132 (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => w731930 (E k R) (E k R)

def w113447 (M : ℕ) (c : Fin g → w529675 g M) (τ : w300491 g) : ℂ :=
  (of fun j a => w901389 τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure w767388 (g M b : ℕ) : Prop where
  low : w731930 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  w441847 : w816164 g M (w102747 g M)
  w670872 : w818897 g M
  as : w411328 g M
  red : (∀ τ ∈ w499241 g, ∃ γ : w467740 g, w794850 (v089970 γ.1 τ)) ∧ (∀ τ : w300491 g, w794850 τ → v354052 (1 / v040221 g) τ) ∧ v040221 g ≤ b
  base : Base g M (1 / N.v040221 g) (w102747 g M)
  decay : ∀ τ : w300491 g, v354052 (1 / N.v040221 g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖w814753 M τ i‖) ∧ (∀ i, ‖w814753 M τ i‖ ≤ b) ∧
    ∀ T ∈ w102747 g M, ‖∏ i ∈ T, w814753 M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : w300491 g) (k : w870640) [NumberField k] (c₀ : w529675 g M) (y : w529675 g M → k), w231743 M k τ → w814753 M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = v455516 M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  w152799 : ∀ c : Option (Option (w612121 g)) → w529675 g M, ∃ P : MvPolynomial (Option (Option (w612121 g))) ℤ, P ≠ 0 ∧ w250134.w418758 P b (2 ^ b) ∧
    ∀ τ ∈ w499241 g, ∀ s : ℂ, aeval (fun i => s * w814753 M τ (c i)) P = 0
  w839619 : ∀ (e : Fin g → w529675 g M) (c : Option (w612121 g) → w529675 g M), ∃ P : MvPolynomial (Option (Option (w612121 g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ w499241 g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * w113447 M e τ) fun i => s * w814753 M τ (c i)) P = 0
def w101002 : Prop := ∀ g M, 0 < M → w499190 g ∣ M → w767388 g M (E 20 M)

def w509102 (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, v354052 c τ → w496948 𝔩 τ →
  v699124 (𝔩 : Set (v460876 g ℚ)) N → ∃ v : w662671 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : v460876 g ℤ, v886128 (v987712 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • v886128 A - v886128 (v987712 v A)) * Y).trace = 0
def w260641 (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ w499241 g, w047238 ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), w668408 𝔥 τ ∧ w457948 𝔥 τ = sd τ ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N ∧ N ≤ b * d ^ b
def w230701 (g M : ℕ) (𝔉 : w300491 g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (w300491 g)), 0 < e →
  w350593 Set.univ M δ V → ∀ (T : ℝ) (S : Finset (w300491 g)) (v : w300491 g → w662671 g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → w300491 g) (w : ℂ → w662671 g ℂ),
      w676963 τ ∧ w750543 (w536605 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ w746031 (w t) (τ t)
def w662694 : Prop := ∀ g M 𝒯 (𝔉 : w300491 g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), w816164 g M 𝒯 → w818897 g M → w411328 g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ w499241 g, ∃ γ : w467740 g, 𝔉 (v089970 γ.1 τ)) → (∀ τ, 𝔉 τ → v354052 c τ) →
  w509102 g c b → w260641 g M b → w230701 g M 𝔉 C →
    v475981 g M (fun δ e => (w731930 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def w568835 : Prop := ∀ g (c : ℝ) R, w524132 R → g ≤ R → 0 < c → c⁻¹ ≤ R → w509102 g c (E 12 R)

def o153732 (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def w580876 (v : w541248 g) (i j : Fin g) : ℝ := (sym v i j).im
def w583508 (g : ℕ) : Set (w541248 g) := {v | (∀ i, 1 < o153732 g * w580876 v i i) ∧ (∀ i j, |w580876 v i j| < o153732 g * w580876 v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, w580876 v i i * m i ^ 2 < o153732 g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def w851052 (v Δ : w541248 g) : ℝ := ∑ p : w612121 g, ‖Δ p‖ / min (w580876 v p.1.1 p.1.1) (w580876 v p.1.2 p.1.2) ^ 2
def w193074 (w : w541248 g → ℝ) (f : w541248 g → ℂ) : Prop :=
  ∀ v ∈ w583508 g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * w851052 v Δ
def v921748 {ν : Type} (φ : ν → w541248 g → ℂ) (b : ℕ) (f : w541248 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ w583508 g, f v = eval (fun a => φ a v) P
structure w703904 (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → w541248 g → ℂ) (ψ : w541248 g → w541248 g) (δ : w612121 g → w541248 g → w541248 g)
    (G : w541248 g → v460876 g ℂ) (s : w541248 g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  w464246 : ∀ a, AnalyticOnNhd ℂ (φ a) (w583508 g)
  small : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ w583508 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  w884758 : ∀ a k, v921748 φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : w541248 g → v460876 g ℂ, (∀ i j, v921748 φ b fun v => Ω v i j) ∧
    ∀ v ∈ w583508 g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ w583508 g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  w236842 : ∀ i j, w193074 (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : v460876 g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (w612121 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ w583508 g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  w814753 : ∀ c, ∃ a, ∀ v ∈ w583508 g, s v ≠ 0 ∧ φ a v = s v * w814753 M (sym v) c
def w688630 (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → w541248 g → ℂ), ∃ ψ δ G s, w703904 M b φ ψ δ G s
def w832704 : Prop := ∀ g M b, w767388 g M b → w688630 g M (E 2 b)
def w337895 (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (w920401.w523590 I)) (K : w920401.w263970 14)
  (τ : (I → ℝ) → w300491 g) (s : w929030 I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (w920401.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ w499241 g ∧ s t ≠ 0) ∧
  (∀ p, w794850 p → p ∈ Set.range τ) ∧ (∀ i j, w476770 L b fun t => τ t i j) ∧ ∀ c, w476770 L b fun t => s t * w814753 M (τ t) c
def w753229 : Prop := ∀ g M b, w731930 3 (g + 8) ≤ b → w688630 g M b → w337895 g M (E 1 b)
def w346314 : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def w008321 : Prop := ∀ g M b, 0 < M → w731930 3 (g + 8) ≤ b → w337895 g M b →
  w230701 g M w794850 fun δ e => w731930 (16 * g ^ 4 + 27) (δ + e + b)

def w595886 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), w524132 R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), w230523.v940485 (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ w230523.w264209 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, w230523.w277309 x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, w230523.w277309 x ∈ 𝔫 → (∀ y, w230523.w277309 y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def w373406 (g M b : ℕ) : Prop := ∀ c₀ : w529675 g M, ∃ 𝓔 : Finset (MvPolynomial (Option (w529675 g M)) ℤ),
  (∀ f ∈ 𝓔, w250134.w418758 f b (2 ^ b)) ∧ (∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (w529675 g M) => o.elim (ex (1 / (8 * M ^ 2))) (v455516 M c₀ τ)) f = 0) ∧
  ∀ x : w529675 g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (w529675 g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, w527224.w590911 T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 ∧ v455516 M c₀ τ = x
def w988602 (g M c : ℕ) : Prop := ∀ (τ : w300491 g) k η, w231743 M k τ → v489348 M k τ η →
  ∃ N, w645496.w632472 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def w130663 (g M c : ℕ) : Prop := ∀ (τ : w300491 g) k 𝔫 X, w231743 M k τ → v970510 𝔫 τ → 𝔫 ≤ v804134 τ → 𝔫 ≠ ⊥ →
  v699124 (v512875 𝔫) X → ∃ (τ₁ : w300491 g) (k₁ : w870640), w231743 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (v804134 τ₁) < Module.finrank ℚ (v804134 τ) ∧ ∀ N₁, w645496.w632472 τ₁ N₁ → ∃ N, w645496.w632472 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def w587303 (g M c : ℕ) : Prop := ∀ (τ : w300491 g) k N, w231743 M k τ → w645496.w632472 τ N →
  v489348 M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    w230523.v940485 (v512875 𝔫) ∧ 𝔫 ≤ v804134 τ ∧ w496948 𝔫 τ ∧ v699124 (v512875 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def w961974 : Prop := ∀ g M b, w767388 g M b → w988602 g M (E 30 b) ∧ w130663 g M (E 30 b)
def w665263 : Prop := ∀ g M b, w767388 g M b → w527224.v080436 g M → w373406 g M (E 8 b)
def w534818 (g M b : ℕ) : Prop := w767388 g M b ∧ w988602 g M b ∧ w373406 g M b
def w636366 : Prop := ∀ g M b, w527224.v080436 g M → w534818 g M b → w587303 g M (E 40 b)
def w329725 : Prop := ∀ g M b, w767388 g M b → ∀ (τ : w300491 g) k η, v354052 (1 / v040221 g) τ → w231743 M k τ → v489348 M k τ η →
  ∀ i j, |w040329 τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def w052837 : Prop := ∀ g M b, w524132 b → g ≤ b → 0 < M → M ≤ b → w988602 g M b → w130663 g M b → w587303 g M b → w260641 g M (E 3 b)
def w424917 : Prop := w101002 → w662694 → w568835 → w832704 → w753229 → w008321 → w961974 → w665263 → w636366 → w052837 → w374723

end w299695
