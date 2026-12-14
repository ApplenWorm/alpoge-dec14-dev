import P.M88753
import P.M54694

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev v297605 (G : ℕ) := Fin G × Fin G
def v676901 {G : ℕ} (T : w300491 G) (p : v297605 G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def w836985 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def w978083 {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def v680926 {κ : Type} {G : ℕ} (η : w300491 G → κ → ℂ) (T Δ : w300491 G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure w007973 (g r M : ℕ) where
  n : ℕ
  c₀ : w247873 g r M
  Ω : Set (w300491 (g + r))
  φ : w300491 (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  w361913 : Countable k₀ ∧ F.w340002 ≤ k₀
  op : ∀ T ∈ Ω, T ∈ w982834 g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[w982834 g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : w300491 (g + r) in 𝓝[w982834 g r] T, φ T' = ψ T'
def w007973.η {M : ℕ} (𝒥 : w007973 g r M) (T : w300491 (g + r)) : v297605 (g + r) ⊕ w247873 g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (v676901 T) (Sum.elim (F.v343061 (co M) 𝒥.c₀ T) (𝒥.φ T))
def w007973.w468798 {M : ℕ} (𝒥 : w007973 g r M) : Prop :=
  ∀ (z : ℕ) (ξ : v297605 (g + r) ⊕ w247873 g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : w300491 (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (v680926 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.v343061 (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, w496948 𝔫 T ∧
      (∀ j, ∃ Δ ∈ w481299 𝔫 T, v680926 (F.v343061 (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      w457948 𝔫 T + z ≤ w836985 C (fun p => ξ (.inl p)) + v857391 C (co M T) ∧
      (∃ T₀ ∈ v460018 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, w668408 𝔮 T₁ → F.v807956 (w982834 g r) (co M) C T ⊆ w059429 (w457624 g r M) (v460018 𝔮 T₁) →
        ∃ γ ∈ w457624 g r M, ∃ w557982, w773707 (v886128 γ.1) 𝔫 w557982 ∧ w557982 ≤ 𝔮 ∧ w668408 𝔮 (v089970 γ.1 T)
def w152808 : Prop := ∀ g, w143928 fun M => ∀ r, ∃ 𝒮 : Set (w007973 g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.w468798) ∧
  ∀ T ∈ w982834 g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def w719631 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, w978083 K 𝒰 x ξ) ∧ ∀ ξ, w978083 K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, w978083 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def w078078 : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ w005195 : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * w005195 k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = w005195 k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ w836985 C x
def w780877 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → w300491 (g + r)),
  Countable K → F.w340002 ≤ K → (∀ m, p m ∈ w982834 g r) →
  (∀ p' : ℕ → w300491 (g + r), (∀ m, p' m ∈ w982834 g r) → ∃ q ∈ w982834 g r, ∃ q' ∈ w982834 g r, ∃ c₀ w870404, co M q c₀ ≠ 0 ∧
    co M q' w870404 ≠ 0 ∧ w978083 K 𝒰 (fun m => Sum.elim (F.v343061 (co M) c₀ (p m)) (F.v343061 (co M) w870404 (p' m)))
      (Sum.elim (F.v343061 (co M) c₀ q) (F.v343061 (co M) w870404 q'))) ∧
  ∀ 𝔲 (D : v974137 g r M 𝔲), (∀ q ∈ w982834 g r, ∀ c₀, co M q c₀ ≠ 0 →
      w978083 K 𝒰 (fun m => F.v343061 (co M) c₀ (p m)) (F.v343061 (co M) c₀ q) → D.w977758 K 𝒰 p q) ∧
    ∀ q, D.w977758 K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.v807956 K q) ∧ ∀ q', D.w977758 K 𝒰 p q' → D.v807956 K q' = D.v807956 K q
def w703110 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ 𝔲 (D : v974137 g r M 𝔲) 𝔮,
  v482476 g 𝔲 ≤ 𝔮 → ∀ p, w668408 𝔮 p →
  ∃ (β : (Fin (D.w627172 p) → ℂ) → w300491 (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.w627172 p) → ℂ) ρ, w668408 𝔮 (β w) ∧ β w ∈ D.v807956 F.w340002 p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ w481299 (v482476 g 𝔲) (β w) → y = 0

def w270554 : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (w300491 (g + r))) (v : w300491 (g + r) → ι → ℤ)
    (f : β → MvPolynomial (w247873 g r M) ℂ) (R : L → MvPolynomial (ι ⊕ v297605 (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, w869835 c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (v676901 p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → v297605 (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : w300491 (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * v676901 Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (v676901 T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (v676901 (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (v676901 p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * v676901 p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → w300491 (g + r)) (d : ℂ → ι → ℂ), w481202 T ∧ w750543 d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ w890648 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (v676901 (T t))) (R l) = 0
def w439201 {G : ℕ} (U : Set (v460876 G ℂ)) (T : w300491 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => w805591 T * A * w073643 T) '' U))
def w928543 {G : ℕ} (U : Set (v460876 G ℂ)) (T : w300491 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (w805591 T * A, A * w073643 T)) '' U))
def w705103 : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, w668408 𝔥 T₀ →
    (∀ T ∈ w982834 g r, w668408 𝔥 T ↔ w439201 (v015092 𝔥) T ≤ w439201 (v015092 𝔥) T₀ ∧ w928543 (v015092 𝔥) T ≤ w928543 (v015092 𝔥) T₀) ∧
    (∀ T Δ : w300491 (g + r), fromBlocks 0 Δ 0 0 ∈ v015092 𝔥 →
      w439201 (v015092 𝔥) (T + Δ) = w439201 (v015092 𝔥) T ∧ w928543 (v015092 𝔥) (T + Δ) = w928543 (v015092 𝔥) T) ∧
    w805591 T₀ * w779923 T₀ * w073643 T₀ = 0 ∧ ∀ Δ : w300491 (g + r),
      (w805591 Δ - w805591 0) * w779923 T₀ * w073643 T₀ + w805591 T₀ * w779923 T₀ * (w073643 Δ - w073643 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, w869835 c T → w668408 𝔥 T →
    ∃ Y ∈ v015092 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : v460876 (g + r) ℂ) i j - Y i j‖ ≤ C
def w177050 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def w749181 : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, w496948 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (v297605 (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ v460018 𝔩 T₀, eval (v676901 T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (v676901 (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ w481299 𝔩 T₀
def w209466 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, w869835 c T → w668408 𝔥 T → w117227 𝔥 N →
  ∃ (h l : w613553 (g + r) × w613553 (g + r) → v460876 (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    v015092 𝔥 = Submodule.span ℂ (Set.range fun k => toC (v886128 (h k))) ∧
    ∀ Y, Y ∈ v015092 𝔥 ↔ ∀ k, (toC (v886128 (l k)) * Y).trace = 0
def w704043 : Prop := w820043 fun g r M 𝔲 D => ∀ V (Z : w380327 g r M 𝔲) (T : ℂ → w300491 (g + r)), F.v556251 (w982834 g r) D.w357546 V →
  w481202 T → T 0 ∈ Z.v129527 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, w496948 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ v460018 𝔩 (T 0)) →
    w890648 (1 + w457948 (𝔩 ⊓ w240665 𝔲 (T 0)) (T 0)) (w536605 T)) → D.v383889 V (T 0)
def w718683 : Prop := w820043 fun g r _ _ D => ∀ V, F.v556251 (w982834 g r) D.w357546 V → ∀ p ∈ w982834 g r,
  (∀ p' ∈ w982834 g r, w478944 (D.θ p) (D.θ p') → D.v657442 p' = D.v657442 p ∧ (D.v383889 V p' → D.v383889 V p)) ∧
  ∀ γ, w419489 γ → F.v556251 (w982834 g r) D.w357546 (v089970 γ.1 '' V) ∧ D.v657442 (v089970 γ.1 p) = v089970 γ.1 '' D.v657442 p ∧
    (D.v383889 (v089970 γ.1 '' V) (v089970 γ.1 p) → D.v383889 V p)
def w943397 : Prop := w820043 fun g r _ _ D => F.v347552 (w982834 g r) D.θ D.v657442 D.w632472

def w140385 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ,
  F.v827334 X θ 𝒯 → F.Spec X θ w060384 sp w632472 ζ → F.v347552 X θ sp w632472 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.v556251 X (F.w704162 θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.v343061 θ c₀ p i)) ∧ ¬ F.v383889 X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.v089376 X θ σ p p' → ∀ d, F.w047238 E d (θ p') →
        w632472 (sp p') (c * d ^ k)}.Finite
def v597811 (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def v602423 {n : ℕ} (T : w300491 (g + r)) (w : Fin n → ℂ) : w300491 (g + (r + n)) :=
  pull (v597811 r n) T + v394629 g (diagonal (Fin.addCases (fun _ => 0) w))
def v240138 (cls : w263970) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, w668408 𝔮 T ∧ v482476 g 𝔲 ≤ 𝔮 ∧ V ∩ w982834 g r ⊆ w059429 (w457624 g r M) (v460018 𝔮 T) ∧ cls g r M 𝔲 (w059429 (w457624 g r M) (v460018 𝔮 T))) ∧
  (∀ 𝔮 w735951 𝔟 T, w668408 w735951 T → w735951 ≤ 𝔮 → w668408 𝔮 T → V = w059429 (w457624 g r M) (v460018 𝔮 T) → 𝔟 ≤ w735951 → w735951 ≤ 𝔟.normalizer →
    v482476 g 𝔲 ≤ 𝔟 → ∃ w271382 w200115, v811615 w735951 𝔟 w271382 w200115 ∧ cls g r M w200115 V) ∧
  ∀ n (w036708 : Sub (r + n)), (∀ S', S' ∈ w036708 ↔ ∃ S ∈ 𝔲, S' = (v597811 r n)ᵀ * S * v597811 r n) →
    ∃ 𝔮 T₀, w668408 𝔮 T₀ ∧ v482476 g w036708 ≤ 𝔮 ∧ cls g (r + n) M w036708 (w059429 (w457624 g (r + n) M) (v460018 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ w982834 g r, ∃ γ ∈ w457624 g r M, ∀ w : Fin n → ℂ, w668408 𝔮 (v602423 (v089970 γ.1 T) w)
def w296086 : Prop := v240138 v783589
def w226838 : Prop := ∀ cls, v240138 cls → w506229 cls → w811879 cls
def w303248 : Prop := w820043 fun g r M 𝔲 D => ∀ (n : ℕ) (w036708 : Sub (r + n)) (D' : v974137 g (r + n) M w036708) (κ : Fin n → ℂ),
  (∀ S', S' ∈ w036708 ↔ ∃ S ∈ 𝔲, S' = (v597811 r n)ᵀ * S * v597811 r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : w247873 g (r + n) M → w247873 g r M) (t : w247873 g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ w982834 g r, v602423 T (w k) ∈ w982834 g (r + n) ∧ ∀ i, co M (v602423 T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ w982834 g r, (∀ k, D'.w627172 (v602423 T (w k)) = v857391 K (D.θ T) + n ∧
      w457948 (w240665 w036708 (v602423 T (w k))) (v602423 T (w k)) ≤ w457948 (w240665 𝔲 T) T + n) ∧
    ∃ k, w457948 (w240665 𝔲 T) T + n ≤ w457948 (w240665 w036708 (v602423 T (w k))) (v602423 T (w k))
def w160539 : Prop := ∀ cls, v240138 cls → w811879 cls → w668875 cls

def w588623 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ (f : w300491 (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ w982834 g r} →
  (∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ w982834 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.v556251 (w982834 g r) (F.w357546 (co M)) {T ∈ w982834 g r | f T = 0}
def w925875 : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (w060384 : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (w203621 : Set A' → Prop) (φ : Set A → Set A'), F.w937705 X' 𝓕' → F.w755641 X' 𝓕' w203621 → w060384 X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.v556251 X 𝓕 W} {W' | F.v556251 X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.v556251 X 𝓕 W → F.v556251 X 𝓕 W₁ → F.v556251 X 𝓕 (W ∪ W₁)) → F.v556251 X 𝓕 ∅ →
  (∀ S, w060384 S ↔ F.v556251 X 𝓕 S ∧ w203621 (φ S)) →
  F.w937705 X 𝓕 ∧ F.w755641 X 𝓕 w060384 ∧ F.v043199 X 𝓕 X = F.v043199 X' 𝓕' (φ X) ∧
    ((∀ V', F.w989219 X' 𝓕' V' → V' ⊆ φ X → {W | F.w061664 X' 𝓕' w203621 V' W}.Finite) → F.w485932 X 𝓕 w060384)
def w479949 : Prop := w668875 v783589 → w631412
def w697867 : Prop := w668875 w169089 → w191911
theorem w501027 (h : w668875 v783589) : w668875 w169089 := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end w228282
