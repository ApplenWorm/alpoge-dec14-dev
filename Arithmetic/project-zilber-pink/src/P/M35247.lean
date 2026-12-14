import P.M71329
import P.M24435
import P.M34645
import P.M36557
import P.M54230

set_option autoImplicit false
noncomputable section
namespace w399838.w561525
open w581521 w581521.w063846 Matrix MvPolynomial Filter Topology
open w810138 (w478944)
open W (v699051 w748115 v426578 w039537 w093127)
open w926680 (w380327 w816164 Span)
open w240050 (w773707 w151962 w053045 w872068 w705121 w052118 w113903)

def w119390 {κ : Type} (b : ℕ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w123946 b (s * x i)
section
variable (F : ℕ → ℕ) (D : w063846) {κ : Type} {r : ℕ}
def w145145 (B : ℕ) (y : w295602 D.n ℝ) : Prop := D.w296332 y ∧ w436018 ℝ B y
def Val (R : ℕ) (u : w295602 D.n ℝ → κ → ℂ) : Prop := ∀ B ≥ R, ∀ y, w145145 D B y → w119390 (F B) (u y)
def w670450 (f : w295602 D.n ℝ → κ → ℂ) : Prop := LinearIndependent ℂ fun i (y : D.X) => f y i
def w806956 [Fintype κ] (k : ℕ) (u : w295602 D.n ℝ → κ → ℂ) : Prop := 0 < k ∧ ∀ j f, D.w387038 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
structure w161096 (R : ℕ) : Prop where
  sd : w224615 D R
  dim : ∀ B ≥ R, ∀ Γ k n (f : _ → Fin n → ℂ), w816164 D Γ B → (∀ i, w380327 D Γ 1 k (f · i)) → w670450 D f → n ≤ F B * (k + 1) ^ v426578 D
  w345994 : ∀ B ≥ R, ∀ Γ, ∀ k ≤ B, ∀ f, w816164 D Γ B → w380327 D Γ 1 k f → (∀ y, w145145 D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0
  gen : ∀ B ≥ R, ∀ M, v080436 M B → w317122 D M (F B)
structure w619618 (B : ℕ) (Γ : Subgroup (w473129 D.n)) (k : ℕ) (u : w295602 D.n ℝ → Fin r → ℂ) : Prop where
  sz : w816164 D Γ (F B) ∧ k + r ≤ F B ∧ Val F D B u
  w357546 : (∀ i, w380327 D Γ 1 k (u · i)) ∧ w806956 D k u
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, w478944 (u x) (u x') → ∃ γ ∈ Γ, x' = v089970 γ x
def w170516 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, v080436 M B → ∃ Γ ≤ D.w499190 M, ∃ k r u, w619618 (r := r) F D B Γ k u
def w890150 (M w : ℕ) {r : ℕ} (η : w295602 D.n ℝ → Fin r → ℂ) : Prop := w670450 D η ∧ w581521.v568754.w654877 D M η w
def v753664 (P : ∀ (_ _ : ℕ) {r : ℕ}, (w295602 D.n ℝ → Fin r → ℂ) → Prop) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M m, v080436 M B → 0 < m → m ≤ B →
  ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ F B ∧ P M w η ∧ Val F D B η
def w625294 (c : w295602 D.n ℝ) (α : w427199 D.n ℚ) : Prop := w872068 D α ∧ w093127 α ∈ W.w997872 D ∧ w039537 α c = c ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), π ≠ 0 ∧
  O.valuation π < 1 ∧ LinearMap.range (D.pm c).mulVecLin ≤ ⨆ l, ⨆ _ : O.valuation l = O.valuation π,
    Module.End.eigenspace (w240050.v083616 D α).mulVecLin l
def w539048 (R : ℕ) : Prop := ∃ t, ∀ B ≥ R, (∀ Γ, ∀ k ≤ B, ∀ f, w816164 D Γ B → w380327 D Γ 1 k f → (∀ l y, w926680.w925012 D (F B) t l → w039537 l y = y →
    W.w467740 D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0) ∧ ∀ M, v080436 M B → ∃ w, (∀ r (z : _ → Fin r → ℂ), w670450 D z → Span D D.X (D.w387038 M w) z →
  W.v200799 D M w z (F B)) ∧ ∀ B' ≥ B, ∃ (r : ℕ) (z : _ → Fin r → ℂ) (w' : ℕ) (v : _), w670450 D z ∧ Span D D.X (D.w387038 M w) z ∧ w' ≤ F B ∧
    w569026.w534867 D (D.w499190 M) w' v ∧ ∀ l y, w926680.w925012 D B' t l → w039537 l y = y → W.w467740 D B' y → v y ≠ 0 → w119390 (F B') (z y)
def w706121 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, v080436 M B → ∃ (w r : ℕ) (z : _ → Fin r → ℂ), W.v200799 D M w z (F B) ∧ Val F D B z
def w309431 (K : ℂ → Prop) (j : ℕ) (η : w295602 D.n ℝ → Fin r → ℂ) (f : w295602 D.n ℝ → κ → ℂ) : Prop := ∃ (t : ℂ) (P : κ → MvPolynomial (Fin r) ℂ),
  t ≠ 0 ∧ ∀ i, (P i).IsHomogeneous j ∧ (∀ m, K ((P i).coeff m)) ∧ ∀ y ∈ D.X, f y i = t * eval (η y) (P i)
def w644741 (a : ℕ) (θ : w295602 D.n ℝ → κ → ℂ) (y : w295602 D.n ℝ) (I : Fin a → κ) : ℂ := ∏ l, θ y (I l)
end
variable (F : ℕ → ℕ)

def w576488 : Prop := ∀ D R, w224615 D R → v699051 D → (∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)) ∨
  ∃ D' ι, w224615 D' (F R) ∧ v699051 D' ∧ w599178 (F R) ι ∧ w748115 D D' ι (F R) (F R) ∧ w539048 F D' (F R)
def w087063 : Prop := ∀ D R, w224615 D R → v699051 D → (∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)) → w170516 F D R
def w986109 : Prop := ∀ D R, w224615 D R → v699051 D → w161096 F D R
def w221024 : Prop := ∀ D R y, w224615 D R → W.w467740 D R y → (∃ γ ∈ D.w499190 3, w145145 D (F R) (v089970 γ y)) ∧
  ∀ α, D.v463352 D α → w599178 R α → w599178 R α⁻¹ → W.w467740 D (F R) (w039537 α y)
def w924324 : Prop := ∀ D R, w224615 D R → ∃ (m : ℕ) (E : Fin m → w063846) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, w224615 (E j) (F R) ∧ v699051 (E j) ∧ w599178 (F R) (π j) ∧ w599178 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ ∀ y ∈ D.X, ∑ j, w039537 (ι j * π j) y = y

def w446624 : Prop := ∀ (e Δ : ℕ) (Y κ : Type) [Fintype κ] (X : Set Y) (z : Y → κ → ℂ), let V := fun P => ∀ y ∈ X, eval (z y) P = 0
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → V (P * P') → V P ∨ V P') →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) → LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) →
    n ≤ Δ * (j + 1) ^ e) → (∃ L : Matrix (Fin (e + 1)) κ ℂ, W.v658437 X fun y => L *ᵥ z y) → ∀ x,
  (∀ j ≤ Δ * (e + 1) ^ e, ∀ P, P.IsHomogeneous j → V P → eval x P = 0) → ∀ j P, P.IsHomogeneous j → V P → eval x P = 0
def w007594 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) x, w524132 R → Fintype.card σ ≤ R → w671894 R S → S x →
  (∀ᶠ x' in 𝓝[≠] x, ¬ S x') → w436018 ℂ (A 15 R) x
def w013658 : Prop := ∀ (n : ℕ) (l : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (O : ValuationSubring ℂ) (π a : ℂ), π ≠ 0 → O.valuation π < 1 →
  (∀ i, O.valuation (l i) = O.valuation π) → AnalyticAt ℂ f 0 → (∀ᶠ v in 𝓝 0, f (l * v) = a * f v) →
  (a = 1 → ∀ᶠ v in 𝓝 0, f v = f 0) ∧ (O.valuation a = O.valuation π → ∀ᶠ v in 𝓝 0, f v = fderiv ℂ f 0 v)
def w919074 : Prop := ∀ (D : w063846) Γ Y k r (a b : _ → Fin r → ℂ), w816164 D Γ Y → (∀ i, w380327 D Γ 1 k (a · i) ∧ w380327 D Γ 1 k (b · i)) → w806956 D k b →
  (∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) → ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y
def w157879 : Prop := ∀ G (D : w063846) B Γ k r (u : _ → Fin r → ℂ) j f, w619618 G D B Γ k u → w380327 D Γ 1 (k * j) f → W.Int D.X Set.univ j f u ∧
  ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (u y) Q ≠ 0) ∧
    ∀ y ∈ D.X, f y * eval (u y) Q = eval (u y) P
def w412022 : Prop := ∀ D R c, w224615 D R → w145145 D R c → ∃ α, w599178 (F R) α ∧ w599178 (F R) α⁻¹ ∧ w625294 D c α

def w309057 (P : ∀ D : w063846, ℕ → Prop) : Prop := ∀ D R, w161096 F D R → P D R
def w224932 : Prop := w309057 F fun D R => w539048 F D R → w706121 (w733626 F) D R
def w424432 : Prop := ∀ D D' ι R, w224615 D R → w224615 D' R → v699051 D → v699051 D' → w599178 R ι → w748115 D D' ι R R → w706121 F D' R → w170516 (w733626 F) D R
def w956105 : Prop := w924324 F → w883958 F → (∀ D R, w224615 D R → v699051 D → w161096 F D R ∧ w170516 F D R) → ∀ D R, w224615 D R → w161096 (w733626 F) D R ∧ w170516 (w733626 F) D R
def w116636 : Prop := w309057 F fun D R => w170516 F D R → v753664 (w733626 F) D (w890150 D) R
def w054992 : Prop := w309057 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j s (f : _ → Fin s → ℂ), v080436 M B → w + r + j + s ≤ B → w890150 D M w η →
  Val F D B η → (∀ i, D.w387038 M (w * j) (f · i)) → w806956 D (w * j) f → Val F D B f → w309431 D (w123946 (w733626 F B)) j η f
def w580855 : Prop := w309057 F fun D R => v753664 F D (w890150 D) R → ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) β, v080436 M B → w + r ≤ B → w890150 D M w η →
  Val F D B η → W.w053045 D β → w309431 D (w123946 (w733626 F B)) (w * (v426578 D + 1) + 1) η fun y I => W.v778588 D β (fun x => η x ∘ I) y ^ w
def w831318 : Prop := ∀ (D : w063846) M w r (η : _ → Fin r → ℂ) (T : Finset (Fin r)), 0 < M → 3 ∣ M → w890150 D M w η →
  (∀ i ∈ T, w964983.w488775 D w (η · i)) → (∀ y ∈ D.X, ∃ i ∈ T, η y i ≠ 0) → D.Base M η (T.image ({·}))
def w574332 : Prop := w309057 F fun D R => v753664 F D (w890150 D) R → v753664 (w733626 (w733626 F)) D w053045 R

def w944105 (P : ∀ (D D' : w063846) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : w295602 D'.n ℝ), ℕ → ℕ → Prop) : Prop :=
  ∀ D D' α z M' R, w224615 D R → w224615 D' R → v080436 M' R → w599178 R α → w436018 ℝ R z → w271790 D D' α z → P D D' α z M' R
def w496632 : Prop := w944105 fun D D' α z M' R => ∃ Γ, w816164 D Γ (F R) ∧ ∀ γ ∈ Γ, ∃ γ' ∈ D'.w499190 M', v089970 γ' z = z ∧
  ∀ y ∈ D.X, ∀ x, w039537 (w430843 γ' * α - α * w430843 γ) (ad D.L ℝ y *ᵥ x) = 0
def w698515 : Prop := w944105 fun D D' α z M' R => ∃ Γ q k G, w816164 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ (∃ y ∈ D.X, G y ≠ 0) ∧ D.w750543 G ∧
  ∀ w f, D'.w387038 M' (q * w) f → w380327 D Γ 1 (k * w) fun y => G y ^ w * f (w343542 α *ᵥ y + z)
def w447751 : Prop := w698515 F → w944105 fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), w161096 F D R → v080436 M R →
  w + r + w' + r' ≤ R → w053045 M w θ → w053045 M' w' θ' → Val F D R θ → Val F D' R θ' → w671894 (w733626 F R) (w547025 D.X θ fun y => θ' (w343542 α *ᵥ y + z))

def w025473 : Prop := ∀ (D : w063846) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → w053045 M k θ → ∀ y ∈ D.X, ∀ O ∈ 𝓝[D.X] y, ∀ᶠ p in 𝓝 (θ y),
  (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → ∃ x ∈ O, w478944 (θ x) p
def w780447 {D : w063846} {κ : Type} (σ : ℂ ≃+* ℂ) (η : w295602 D.n ℝ → κ → ℂ) : Prop :=
  ∀ y ∈ D.X, (∃ x ∈ D.X, w478944 (σ ∘ η y) (η x)) ∧ ∃ x ∈ D.X, w478944 (σ ∘ η x) (η y)
def w954633 : Prop := w240050.w914087 fun {D} K k {_} θ => ∀ (c : w773707 D) θ' S, w240050.v522024 D S → IsPreconnected S → c.y' ∈ S → K.w031389 c k θ θ' → w780447 c.σ θ →
  (∀ x ∈ S, (∀ i, w240050.w608761 D (θ' · i) x) ∧ (∃ y ∈ D.X, w478944 (θ' x) (θ y)) ∧ ∃ I : _ → _, w234091.v778588 K.tow122178 (fun i y => θ' y (I i)) x ≠ 0) →
  ∀ x ∈ S, ∀ y ∈ D.X, w478944 (θ' x) (c.σ ∘ θ y) → ∃ d : w773707 D, d.y = y ∧ w240050.w588642 K k θ θ' c.σ x d
def w018890 : Prop := w240050.w914087 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), D.w296332 D.y₀ → w625294 D D.y₀ α → w705121 D e → 0 < N →
  3 ∣ N → w053045 N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (D.y₀ i) = D.y₀ i ∧ ∀ j, σ (e i j) = e i j) → w478944 (σ ∘ η D.y₀) (η D.y₀) →
  w780447 σ η → w309431 D (fun z => σ z = z) 1 η (w644741 D a θ) →
  w309431 D (fun z => σ z = z) 1 η (w644741 D a (w113903 D α k θ)) → w052118 σ fun c => K.w031389 c k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.w031389 c (k * a) η (t • η)
structure w886607 (D : w063846) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, w295602 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ w053045 M (w M) (η M)
def w161820 {D : w063846} (K : w151962 D) (Y : w886607 D) (N : ℕ) (c : w773707 D) : Prop := K.w031389 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.w499190 3, ∀ i, K.J c (Y.w M) (w964983.v276258 D γ (Y.w M) (Y.η M · i)) (t • w964983.v276258 D γ (Y.w M) (Y.η M · i))
def w943200 {D : w063846} (Y : w886607 D) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, v080436 M B → Y.w M + Y.r M ≤ F B ∧ Val F D B (Y.η M)
def w409063 (b : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z, w123946 b z → σ z = z
def w160463 : Prop := w309057 F fun D R => D.w296332 D.y₀ → v753664 F D w053045 R → ∀ K Y, w943200 F Y R → ∀ B ≥ R, ∀ N, v080436 N B → ∀ σ, w409063 (w733626 (w733626 F) B) σ → w052118 σ (w161820 (D := D) K Y N)
def w809085 : Prop := w309057 F fun D R => ∀ K Y, (∀ B ≥ R, ∀ N, v080436 N B → ∀ σ, w409063 (F B) σ → w052118 σ (w161820 (D := D) K Y N)) → ∃ C : D.v410370,
  C.r = Y.r ∧ C.θ ≍ Y.η ∧ ∀ B ≥ R, ∀ M, v080436 M B → w123946 (w733626 F B) (C.ζ M) ∧ ∀ T ∈ C.𝒯 M, T.card = 1
def w791217 : Prop := ∀ (D : w063846) c (h : c ∈ w715738 D.L) (C : v410370 ⟨D.n, D.L, c, h⟩), c ∈ D.X → ∃ (C' : D.v410370) (e : C'.r = C.r), C'.ζ = C.ζ ∧ C'.𝒯 ≍ C.𝒯 ∧
  ∀ M, 0 < M → 3 ∣ M → ‖C'.θ M D.y₀‖ = 1 ∧ (∀ y ∈ D.X, w478944 (C'.θ M y) (C.θ M y ∘ Fin.cast (congrFun e M))) ∧
    ∀ k, w053045 M k (C.θ M) → w053045 M k (C'.θ M)
def w424917 : Prop := w265480 F → w576488 F → w087063 F → w986109 F → w924324 F → w883958 F → w698515 F → (∀ G, w265480 G → F ≤ G → w224932 G ∧ w424432 G ∧ w956105 G ∧ w116636 G ∧ w574332 G ∧ w447751 G ∧
  w160463 G ∧ w809085 G) → w791217 → w811516 (w733626^[20] F)
def w937554 : Prop := ∀ (D : w063846) R M w r (θ : _ → Fin r → ℂ) β w183258, w224615 D R → v080436 M R → w + r ≤ R → w053045 M w θ → W.w053045 D β → w123946 R w183258 → w671894 R (w547025 D.X θ θ) →
  w309431 D (w123946 R) (w * (v426578 D + 1) + 1) θ (fun y I => W.v778588 D β (fun x => θ x ∘ I) y ^ w) → ∃ (s : ℕ) (ϑ : Fin s → _) (ζ : ℂ) (P : Fin s → MvPolynomial (Fin r) ℂ),
    v827334 D.L D.y₀ ϑ M (A 20 R) ζ ∧ w183258 ∈ IntermediateField.adjoin ℚ {ζ} ∧ (∀ i, v071449 (A 1 R) (P i)) ∧
      ∀ y B, w012146 D.L D.y₀ y B → w478944 (fun i => eval (θ y) (P i)) (ϑ · B)

end w399838.w561525
