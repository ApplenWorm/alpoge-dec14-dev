import P.M88588
import P.M94773

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev w772616 (g r : ℕ) (R : Type) := Matrix (w613553 g) (Fin r) R
abbrev w599178 (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def w694113 (g r : ℕ) : w613553 g ⊕ (Fin r ⊕ Fin r) ≃ w613553 (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def w683382 (a : v460876 g R) (v : w772616 g r R) (v' : Matrix (Fin r) (w613553 g) R) (S c d : w599178 r R) : v460876 (g + r) R :=
  reindex (w694113 g r) (w694113 g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def v602622 (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) : v460876 (g + r) R :=
  w683382 a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def w601501 (p q : w772616 g r R) : w599178 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def v453658 (γ : v460876 g R) (b : w772616 g r R) (c : w599178 r R) : v460876 (g + r) R :=
  w683382 γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def w821985 (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def v708981 {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def w343542 {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def v749107 (τ : w300491 g) (v : w772616 g r ℝ) (s : w300491 r) : w300491 (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (w805591 τ * v708981 v) (w805591 τ * v708981 v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((v708981 v.toRows₂)ᵀ * (w805591 τ * v708981 v) + (w805591 τ * v708981 v)ᵀ * v708981 v.toRows₂)))
def w476996 (T : w300491 (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def w340883 (T : w300491 (g + r)) : w772616 g r ℝ :=
  fromRows ((w476996 T).map re - (v918804 T).map re * (((v918804 T).map im)⁻¹ * (w476996 T).map im))
    (-(((v918804 T).map im)⁻¹ * (w476996 T).map im))
def w833695 (T : w300491 (g + r)) : w300491 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((v708981 (w340883 T).toRows₂)ᵀ * w476996 T + (w476996 T)ᵀ * v708981 (w340883 T).toRows₂)
def v879467 (α : v460876 (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def v918797 (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | v602622 0 a (0 : w772616 g r ℚ) 0 ∈ 𝔩}
def v527400 (𝔩 : Lie (g + r)) : Submodule ℚ (w772616 g r ℚ) := Submodule.span ℚ {v | v602622 0 0 v 0 ∈ 𝔩}
def v638756 (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | v602622 0 0 (0 : w772616 g r ℚ) S ∈ 𝔩}
def v599993 (g r : ℕ) : v460876 (g + r) ℚ := v602622 1 0 (0 : w772616 g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = v602622 c a v S}
def w279396 (𝔥 : Lie g) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) : Prop := w522554 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, w601501 v v' ∈ L
def w481299 {G : ℕ} (𝔩 : Lie G) (T : w300491 G) : Submodule ℂ (w300491 G) :=
  Submodule.span ℂ ((fun A => w805591 T * toC A * w073643 T) '' (𝔩 : Set (v460876 G ℚ)))
def w869835 (c : ℝ) (T : w300491 (g + r)) : Prop :=
  T ∈ w982834 g r ∧ v354052 c (v918804 T) ∧ (∀ i j, |w340883 T i j| ≤ 1) ∧ ∀ i j, |(w833695 T i j).re| ≤ 1
def w591806 {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure w225557 (𝔩 : Lie (g + r)) (T : w300491 (g + r)) (D : Set (Fin (w457948 𝔩 T) → ℂ))
    (Φ : (Fin (w457948 𝔩 T) → ℂ) → w300491 (g + r)) (Ξ : Fin (w457948 𝔩 T) → w300491 (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = v460018 𝔩 T
  w464246 : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : w300491 (g + r), k.det ≠ 0 ∧ w073643 (Φ w) * k = w676138 T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : w300491 (g + r), Δ ∈ w481299 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, w496948 𝔨 T → ∃ U : Submodule ℂ (Fin (w457948 𝔩 T) → ℂ), Module.finrank ℂ U = w457948 (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ v460018 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ w481299 𝔨 T ↔ y ∈ U
def w496204 {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) : v460876 ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((w573246 g₁ r₁ g r).sumCongr (w573246 g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : w300491 (g + r)) : w300491 (g + r') :=
  v749107 (v918804 T) (w340883 T * w343542 D) ((v708981 (w343542 D))ᵀ * w833695 T * v708981 (w343542 D))
def v132842 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, v602622 c a v S ∈ 𝔩 ∧ A = v602622 c a (v * D) (Dᵀ * S * D)}

def w819929 : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : v460876 g R) (v v' : w772616 g r R) (S S' : w599178 r R),
    v602622 c a v S + t • v602622 c' a' v' S' = v602622 (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (v602622 c a v S = v602622 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ w769232 (v602622 c a v S) = a ∧
    (w601501 v v').IsSymm ∧ (w238469 a → w238469 a' → v602622 c a v S * v602622 c' a' v' S' - v602622 c' a' v' S' * v602622 c a v S =
      v602622 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (w601501 v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : v460876 (g + r) R) (c : R), (w238469 A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, w238469 a ∧ S.IsSymm ∧ A = v602622 c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ v482476 g 𝔲 ↔ ∃ S ∈ 𝔲, A = v602622 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (w772616 g r ℚ)) L, w279396 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = v602622 c a v S) ∧
    v918797 (mk ε 𝔥 B L) = 𝔥 ∧ v527400 (mk ε 𝔥 B L) = B ∧ v638756 (mk ε 𝔥 B L) = L
def w867821 : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : v460876 (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = v453658 γ b c) ∧ v453658 1 (0 : w772616 g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : w772616 g r R) c, w769232 (v453658 γ b c) = γ ∧
      (∀ γ' b' c', v453658 γ b c * v453658 γ' b' c' = v453658 (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • w601501 b (γ * b'))) ∧
      ∀ t a v S, w238469 a → v453658 γ b c * v602622 t a v S = v602622 t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + w601501 b (γ * v) - (2 : R)⁻¹ • w601501 b (γ * a * γ⁻¹ * b) + (2 * t) • c) * v453658 γ b c) ∧
  (∃ P : Subgroup (w467740 (g + r)), ∀ γ, γ ∈ P ↔ w419489 γ) ∧
  (∀ γ : w467740 (g + r), w419489 γ → v879467 (v886128 γ.1) ∧ ∃ (γ₀ : w467740 g) (b : w772616 g r ℤ) (c : w599178 r ℤ), γ₀.1 = w769232 γ.1 ∧
    v886128 γ.1 = v453658 (v886128 γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : w467740 g) (b : w772616 g r ℤ) (x : w599178 r ℝ), x.IsSymm → ∃ γ : w467740 (g + r), w419489 γ ∧ ∃ c : w599178 r ℚ,
    v886128 γ.1 = v453658 (v886128 γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def w907858 : Prop := ∀ g r, (∀ T ∈ w982834 g r, v749107 (v918804 T) (w340883 T) (w833695 T) = T ∧ (w833695 T).IsSymm ∧
    (T ∈ w499241 (g + r) ↔ ((w833695 T).map im).PosDef) ∧ ∀ S, T + v394629 g S = v749107 (v918804 T) (w340883 T) (w833695 T + S)) ∧
  (∀ τ ∈ w499241 g, ∀ (v : w772616 g r ℝ) s, s.IsSymm → v749107 τ v s ∈ w982834 g r ∧ v918804 (v749107 τ v s) = τ ∧ w340883 (v749107 τ v s) = v ∧
    w833695 (v749107 τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → w913766 (v453658 γ b c) (v749107 τ v s) =
      v749107 (w913766 γ τ) (toR γ * v + w343542 b) (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * v)))) ∧
  (∀ γ : w467740 (g + r), w419489 γ → ∀ T, (den γ.1 T).det = (den (w769232 γ.1) (v918804 T)).det) ∧
  ContinuousOn w340883 (w982834 g r) ∧ ContinuousOn w833695 (w982834 g r) ∧
  (Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r => v749107 p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)) → ∀ T ∈ w982834 g r, ∃ γ, w419489 γ ∧ w869835 c (v089970 γ.1 T)
def w781981 : Prop := ∀ g r, ∀ T ∈ w982834 g r, (w676138 T).det ≠ 0 ∧ (∀ A, w576305 T A ↔ A = w779923 T) ∧
  w779923 T = v602622 I (v708981 (w040329 (v918804 T))) (I • v708981 (w340883 T) - v708981 (w040329 (v918804 T) * w340883 T))
    ((2 * I) • w833695 T - (2 : ℂ)⁻¹ • v708981 (w601501 (w340883 T) (w040329 (v918804 T) * w340883 T))) ∧
  ∀ α, v879467 α → w913766 α T ∈ w982834 g r ∧ w779923 (w913766 α T) = toC α * w779923 T * (toC α)⁻¹ ∧
    ∀ β, v879467 β → w913766 (β * α) T = w913766 β (w913766 α T)
def w008834 : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), v015092 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, v015092 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ w155687 A) ∧ ∀ T ∈ w982834 g r, w668408 𝔭 T ∧ v460018 𝔭 T = w982834 g r ∧
    w457948 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ w982834 g r, w668408 (v804134 T) T ∧ (∀ 𝔥, w779923 T ∈ v015092 𝔥 → v804134 T ≤ 𝔥) ∧ (∀ 𝔥, w668408 𝔥 T → w496948 𝔥 T ∧ v460018 𝔥 T = w224530 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, w155687 A) → (w496948 𝔩 T ↔ v804134 T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ w224530 𝔥 → ∃ w643958, w668408 w643958 T ∧ w224530 w643958 = w224530 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → w668408 (w240665 𝔲 T) T ∧ w496948 (v482476 g 𝔲) T ∧ w457948 (v482476 g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      v460018 (v482476 g 𝔲) T = {T' | ∃ S ∈ w821985 ℂ 𝔲, T' = T + v394629 g S}
def w573018 : Prop := ∀ g r (α : v460876 (g + r) ℚ), v879467 α → v879467 α⁻¹ ∧ (∀ 𝔲 : Sub r, w773707 α (v482476 g 𝔲) (v482476 g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ w982834 g r, w773707 α (w240665 𝔲 T) (w240665 𝔲 (w913766 α T))) ∧ ∀ 𝔩 w431854, w773707 α 𝔩 w431854 →
    (∀ γ : w467740 (g + r), α = v886128 γ.1 → ∀ N, w117227 𝔩 N → w117227 w431854 N) ∧ (∀ A, A ∈ v537254 𝔩 → (∀ B ∈ 𝔩, w155687 B) → α * A * α⁻¹ ∈ v537254 w431854) ∧
    ∀ T ∈ w982834 g r, (w496948 𝔩 T → w496948 w431854 (w913766 α T)) ∧ (w668408 𝔩 T → w668408 w431854 (w913766 α T)) ∧
      w913766 α '' v460018 𝔩 T = v460018 w431854 (w913766 α T) ∧ w457948 w431854 (w913766 α T) = w457948 𝔩 T
def w537219 : Prop := ∀ g r, ∀ T ∈ w982834 g r, (∃ v₀ s₀, s₀.IsSymm ∧ v599993 g r ∈ v804134 (w913766 (v453658 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, w279396 𝔥 B L → (w668408 (mk true 𝔥 B L) T ↔ w810138.w668408 𝔥 (v918804 T) ∧ w340883 T ∈ w821985 ℝ B ∧ w833695 T ∈ w821985 ℂ L) ∧
    (w496948 (mk false 𝔥 B L) T ↔ w810138.w496948 𝔥 (v918804 T) ∧ (∀ b ∈ B, w040329 (v918804 T) * w343542 b ∈ w821985 ℝ B ∧ w601501 (w340883 T) (w343542 b) ∈ w821985 ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * w340883 T ∈ w821985 ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, w155687 A) → v599993 g r ∈ 𝔩.normalizer → w279396 (v918797 𝔩) (v527400 𝔩) (v638756 𝔩) ∧
    mk false (v918797 𝔩) (v527400 𝔩) (v638756 𝔩) ≤ 𝔩 ∧ (v599993 g r ∈ 𝔩 → 𝔩 = mk true (v918797 𝔩) (v527400 𝔩) (v638756 𝔩)) ∧
    (w496948 𝔩 T → w496948 (mk false (v918797 𝔩) (v527400 𝔩) (v638756 𝔩)) T ∧
      v460018 𝔩 T = {T' ∈ w982834 g r | v918804 T' ∈ w810138.v460018 (v918797 𝔩) (v918804 T) ∧ w340883 T' - w340883 T ∈ w821985 ℝ (v527400 𝔩) ∧
        w833695 T' - w833695 T ∈ w821985 ℂ (v638756 𝔩)} ∧
      2 * w457948 𝔩 T = 2 * w810138.w457948 (v918797 𝔩) (v918804 T) + Module.finrank ℚ (v527400 𝔩) + 2 * Module.finrank ℚ (v638756 𝔩))) ∧
  (v599993 g r ∈ v804134 T → v918797 (v804134 T) = w810138.v804134 (v918804 T))
def w858415 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, w496948 𝔩 T → ∃ D Φ Ξ, w225557 𝔩 T D Φ Ξ
def w149117 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, w496948 𝔩 T → T ∈ v460018 𝔩 T ∧
  (∀ T' ∈ v460018 𝔩 T, w496948 𝔩 T' ∧ v460018 𝔩 T' = v460018 𝔩 T ∧ w457948 𝔩 T' = w457948 𝔩 T) ∧
  (∀ T' ∈ w982834 g r, T' ∈ closure (v460018 𝔩 T) → T' ∈ v460018 𝔩 T) ∧
  (∀ 𝔨, w496948 𝔨 T → w496948 (𝔩 ⊓ 𝔨) T ∧ v460018 (𝔩 ⊓ 𝔨) T = v460018 𝔩 T ∩ v460018 𝔨 T ∧ w481299 (𝔩 ⊓ 𝔨) T = w481299 𝔩 T ⊓ w481299 𝔨 T ∧
    (v460018 𝔩 T ⊆ v460018 𝔨 T ↔ w457948 𝔩 T ≤ w457948 (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → w496948 (𝔩 ⊔ 𝔨) T ∧
      w457948 (𝔩 ⊔ 𝔨) T + w457948 (𝔩 ⊓ 𝔨) T = w457948 𝔩 T + w457948 𝔨 T)) ∧
  (∀ S : w599178 r ℚ, v394629 g (v708981 (w343542 S)) ∈ w481299 𝔩 T → v602622 0 0 0 S ∈ 𝔩)
def w122004 : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → w300491 (g + r))
  (𝒳 : Set (Set (w300491 (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, w496948 𝔩 T ∧ X = v460018 𝔩 T) → β '' D ⊆ w982834 g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def w363719 : Prop := ∀ g₁ r₁ g r, (∀ (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)),
    (w228578 s T ∈ w982834 _ _ ↔ s ∈ w982834 g₁ r₁ ∧ T ∈ w982834 g r) ∧ (∀ c, w869835 c s → w869835 c T → w869835 c (w228578 s T)) ∧
    (w228578 s T ∈ w982834 _ _ → w779923 (w228578 s T) = w496204 (w779923 s) (w779923 T))) ∧
  (∀ (γ₁ : w467740 (g₁ + r₁)) (γ : w467740 (g + r)), w419489 γ₁ → w419489 γ → ∃ δ, w419489 δ ∧ δ.1 = w496204 γ₁.1 γ.1 ∧
    ∀ s ∈ w982834 g₁ r₁, ∀ T ∈ w982834 g r, v089970 δ.1 (w228578 s T) = w228578 (v089970 γ₁.1 s) (v089970 γ.1 T)) ∧
  (∀ 𝔥 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)), w668408 𝔥 (w228578 s T) → ∃ 𝔨, w496948 𝔨 T ∧
    v460018 𝔨 T = {T' | w668408 𝔥 (w228578 s T')} ∧ ∀ Δ, Δ ∈ w481299 𝔨 T ↔ w228578 0 Δ ∈ w481299 𝔥 (w228578 s T)) ∧
  ∀ 𝔮 𝔟 w271382 : Lie (g + r), (∀ A ∈ 𝔮, w155687 A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → w271382 ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, w668408 𝔥 X ↔ ∃ T T', X = w228578 T T' ∧ w668408 𝔮 T ∧ w668408 w271382 T' ∧ T' ∈ v460018 𝔟 T
def w116636 : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ w982834 g r, pull D T ∈ w982834 g r' ∧
    v804134 (pull D T) = v132842 D (v804134 T) ∧ w476996 (pull D T) = w476996 T * v708981 (w343542 D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (v708981 (w343542 D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * v708981 (w343542 D) ∧
    ∀ 𝔩, w496948 𝔩 T → w496948 (v132842 D 𝔩) (pull D T) ∧ pull D '' v460018 𝔩 T = v460018 (v132842 D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, v482476 g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        w457948 (v132842 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ w457948 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, w155687 A) → ∀ A, A ∈ v132842 D 𝔩 ↔ ∃ c a v S, v602622 c a v S ∈ 𝔩 ∧ A = v602622 c a (v * D) (Dᵀ * S * D)

def w690693 : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def w414082 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w496948 𝔩 T → w117227 𝔩 N →
  ∃ (q : ℕ) (v₀ : w772616 g r ℤ) (s₀ : w599178 r ℤ) (w431854 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    w773707 (v453658 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) w431854 𝔩 ∧ v599993 g r ∈ w431854.normalizer ∧
    (w668408 𝔩 T → v599993 g r ∈ w431854) ∧ w591806 (v918797 w431854).toSubmodule ((N + 2) ^ e) ∧ w591806 (v527400 w431854) ((N + 2) ^ e) ∧
    w591806 (v638756 w431854) ((N + 2) ^ e)
def w572068 : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, w117227 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, w869835 c T → w117227 𝔩 N →
    (w668408 𝔩 T → 𝔩 ∈ 𝒩) ∧ (w496948 𝔩 T → ∃ w431854 ∈ 𝒩, w431854 ≤ 𝔩 ∧ w496948 w431854 T ∧ v460018 w431854 T = v460018 𝔩 T ∧ ∀ 𝔲, v482476 g 𝔲 ≤ 𝔩 → v482476 g 𝔲 ≤ w431854)) ∧
  ∀ (Γ : Subgroup (w467740 (g + r))) 𝔥 T, (∀ γ ∈ Γ, w419489 γ) → w668408 𝔥 T →
    ∀ T' ∈ w982834 g r, T' ∈ closure (w059429 Γ (v460018 𝔥 T)) → T' ∈ w059429 Γ (v460018 𝔥 T)
def w744651 : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, w810138.w496948 𝔫 τ → ∃ τ' ∈ w810138.v460018 𝔫 τ, w040329 τ' * toR t = toR t * w040329 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → w040329 τ' * toR A = toR A * w040329 τ'
def w883798 : Prop := ∀ g r (𝔮 𝔟 w271382 : Lie (g + r)) (𝔲 w200115 : Sub r) a a', v811615 𝔮 𝔟 w271382 w200115 → v482476 g 𝔲 ≤ 𝔟 → w668408 𝔮 a →
  a' ∈ v460018 𝔟 a → w668408 w271382 a' →
    w457948 (w240665 w200115 a') a' + w457948 (𝔟 ⊓ w240665 𝔲 a) a = w457948 (w240665 𝔲 a) a + Module.finrank ℚ w200115 ∧
    w457948 w271382 a' + w457948 𝔟 a = w457948 𝔮 a + Module.finrank ℚ w200115 ∧ v460018 𝔟 a ∩ v460018 w271382 a' = v460018 (v482476 g w200115) a'
end w228282
