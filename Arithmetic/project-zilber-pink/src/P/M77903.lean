import P.M31693
import P.M26497
import P.M57049
import P.M96979
import P.M94563

set_option autoImplicit false
noncomputable section
namespace w399838.v999912
open w581521 w581521.w063846 Matrix MvPolynomial Complex Filter Topology
open scoped Real

def w337895 {a : ℕ} {ι : Type} (g : V a → ι → ℂ) (b : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
  (L : List (w920401.w523590 J)) (K : w920401.w263970 14) (z : (J → ℝ) → V a), Fintype.card J ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : J ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S → K.ok S (L.map (w920401.pull e))) ∧
  Continuous z ∧ Function.Injective z ∧ Set.range z = w720778 a ∧ ∀ i, w299695.w476770 L b fun t => g (z t) i
def w024631 : Prop := ∀ s (ζ : V s) R a n q m (f : V a → V m) (G : V a → w290106 n q) G' T (κ : w892880 n), w524132 R → m ≤ R → w417231 R (w544874 1000 a) f →
  (∀ i, w822690 ζ R (w544874 1000 a) (f · i)) → v974137 R G G' T → w911996 R (fun z => Fin.append (f (w221971 z)) (w221971 z)) G → κ.det ≠ 0 →
  (∀ i k, v921748 R (w229600 (3 / 4) a) (fun z => f (w221971 z)) fun z => ((G z)ᵀ * κ * G z : w892880 q) i k) →
  w337895 (fun z => Sum.elim (f (w221971 z)) fun p : Fin n × Fin q => G z p.1 p.2) (A 3 R)

def w857491 (b : ℕ) (x : ℝ) : ℝ := (b * (1 + x)) ^ b
section
variable (D : w063846)
def v565840 (y : w295602 D.n ℝ) (e : w295602 D.n ℂ) : ℝ := (star e ⬝ᵥ (D.w569409 y).map ofReal *ᵥ e).re
structure w207321 (b : ℕ) : Prop where
  w942729 : w524132 b ∧ v721114 D.L b
  w480093 : ∀ (β : ℂ → w295602 D.n ℝ) z (ρ : ℝ), Set.MapsTo β (Metric.ball z ρ) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (Metric.ball z ρ) → ∀ t ∈ Metric.ball z ρ, H.Eqv D ((ρ / (ρ - ‖t - z‖)) ^ b) (β z) (β t)
  w902978 : ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, v565840 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ b * v565840 D y (D.pm y *ᵥ e)
structure w239167 (K : w240050.w151962 D) (b : ℕ) : Prop where
  sz : ‖D.y₀‖ ≤ b ∧ ∀ i p, ‖K.A p i‖ ≤ b ∧ ‖K.B i p‖ ≤ b
  w283160 : ∀ y ∈ D.X, ‖K.cd y‖ ≤ b ∧ ∀ v ∈ Metric.closedBall (K.cd y) (w857491 b ‖y‖)⁻¹, v ∈ K.Ω ∧ ‖K.pt v - y‖ ≤ 1
  mid : ∃ e Ψ : w427199 D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.w046811 D.y₀ = 0 ∧
    Ψ * ((w825663 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
      e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.v132842 D.y₀)) = 1 ∧ ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b
def w559729 {q : ℕ} (S₀ : w892880 q) (S₁ : w290106 q D.n) (y : w295602 D.n ℝ) (G : w290106 D.n q) : Prop := S₁ * D.v132842 D.y₀ = S₁ ∧
  (∀ v, D.v132842 y *ᵥ v = v ↔ ∃ u, (G * S₁) *ᵥ u = v) ∧ ∀ v, D.pm y *ᵥ v = 0 ↔ ∃ u, (G * S₀) *ᵥ u = v
structure w751243 (M : ℕ) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) {r : ℕ} (O : Set (w295602 D.n ℝ))
    (ψ : w295602 D.n ℝ → V r) : Prop where
  op : r ≤ b ∧ ∀ y ∈ O, y ∈ D.X ∧ O ∈ 𝓝[D.X] y ∧ ∀ i, w240050.w608761 D (ψ · i) y
  inv : ∀ γ ∈ D.w499190 M, ∀ y ∈ O, v089970 γ y ∈ O ∧ ψ (v089970 γ y) = ψ y
  w456816 : ∃ ι : κ → Fin r, ∀ y ∈ O, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ y i = c * ψ y (ι i)
  im : ∀ y ∈ O, ∀ p, (∀ Q, w417379 ζ b Q → (eval (ψ y) Q = 0 ↔ eval p Q = 0)) → p ∈ ψ '' O
  w305471 : ∀ y ∈ O, ∃ γ ∈ D.w499190 M, ‖v089970 γ y‖ ≤ w857491 b ‖ψ y‖
structure w196953 (M b : ℕ) {r q : ℕ} (O : Set (w295602 D.n ℝ)) (ψ : w295602 D.n ℝ → V r) (G : w295602 D.n ℝ → w290106 D.n q) (G' : w295602 D.n ℝ → w290106 q D.n)
    (S₀ : w892880 q) (S₁ : w290106 q D.n) : Prop where
  w499379 : q ≤ b ∧ ∀ y ∈ O, ∀ i k, w240050.w608761 D (G · i k) y ∧ w240050.w608761 D (G' · k i) y
  inv : ∀ γ ∈ D.w499190 M, (w964983.v930430 D γ - 1) ^ 3 = 0 → ∀ y ∈ O, G (v089970 γ y) = w964983.v930430 D γ * G y ∧ G' (v089970 γ y) * w964983.v930430 D γ = G' y
  fl : ∀ y ∈ O, G y * G' y = 1 ∧ w559729 D S₀ S₁ y (G y)
  w107538 : ∃ Ω : Fin r → w427199 q (MvPolynomial (Fin r) ℂ), (∀ l i k, (Ω l i k).totalDegree ≤ b) ∧ ∀ β : ℂ → w295602 D.n ℝ,
    (∀ᶠ u in 𝓝 0, β u ∈ O) → AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0 → ∀ i k, deriv (fun u => G (β u) i k) 0 =
      (G (β 0) * ∑ l, deriv (fun u => ψ (β u) l) 0 • (Ω l).map (eval (ψ (β 0))) : w290106 D.n q) i k
  w656176 : ∃ Γ : w427199 q (MvPolynomial (Fin r) ℂ), (∀ i k, (Γ i k).totalDegree ≤ b) ∧
    ∀ y ∈ O, (G y)ᵀ * w825663 D.L ℂ * G y = Γ.map (eval (ψ y))
  w779923 : ∀ y ∈ O, ∀ i k, ‖G y i k‖ ≤ w857491 b (‖y‖ + ‖ψ y‖) ∧ ‖G' y k i‖ ≤ w857491 b (‖y‖ + ‖ψ y‖)
def w013798 (M : ℕ) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop := ∃ 𝒪 : Finset (Set (w295602 D.n ℝ)), 𝒪.card ≤ b ∧
  (∀ y ∈ D.X, ∃ O ∈ 𝒪, y ∈ O) ∧ ∀ O ∈ 𝒪, ∃ (r q : ℕ) (ψ : w295602 D.n ℝ → V r) (G : _ → w290106 D.n q), ∃ G' S₀ S₁,
    w751243 D M θ ζ b O ψ ∧ w196953 D M b O ψ G G' S₀ S₁
variable {D} {a : ℕ}
def w949109 (M : ℕ) (y : V a → w295602 D.n ℝ) (T : Fin a → w473129 D.n) : Prop := 3 ∣ M ∧ Set.MapsTo y (w229600 1 a) D.X ∧
  AnalyticOnNhd ℂ (fun z => D.co D.y₀ (y z)) (w229600 1 a) ∧
    ∀ j, T j ∈ D.w499190 M ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ z ∈ w229600 1 a, y (z + Pi.single j 1) = v089970 (T j) (y z)
def w366591 (N : Fin a → w295602 D.n ℚ) (z : V a) : w295602 D.n ℂ := ∑ j, z j • v337716 (w729349 (N j))
def w146726 (R : ℕ) (N : Fin a → w295602 D.n ℚ) : Prop := a ≤ R ∧ w599178 R (Matrix.of N) ∧
  ∀ i j k, ad D.L ℚ (N i) *ᵥ N j = 0 ∧ ad D.L ℚ (N i) * ad D.L ℚ (N j) * ad D.L ℚ (N k) = 0
def v010796 (e : w295602 D.n ℝ) : Prop := ∀ w : ℂ, 0 ≤ w.im → ∀ x ∈ D.X, ∃ y, D.w062698 (w • v337716 e) x y
def w279396 {K : Type} [Field K] (e h f : w295602 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
def w514300 (h : w295602 D.n ℝ) (l : ℤ) (w : w295602 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (l : ℝ) • w
def w987681 (R : ℕ) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ ∃ P : w427199 D.n ℤ, P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ R) ∧
  ∃ χ, w810138.w654877 (1 / R) ((w810138.w163463 P)ᵀ * D.w569409 y * w810138.w163463 P) χ
end

def w976268 : Prop := w911354 fun D M _ _ θ => ∀ s (ζ : V s) b r O (ψ : _ → V r) a (g : V a → V r), w751243 D M θ ζ b O ψ →
  AnalyticOnNhd ℂ g (w544874 1000 a) → Set.MapsTo g (w544874 1000 a) (ψ '' O) → ∀ y₁ ∈ O, ψ y₁ = g 1 →
    ∃ y T, w949109 M y T ∧ y 0 = y₁ ∧ ∀ z ∈ w229600 1 a, y z ∈ O ∧ ψ (y z) = g (w221971 z)
def w460411 : Prop := ∀ (D : w063846) M R a (y : V a → w295602 D.n ℝ) T, w207321 D R → a ≤ R → w949109 M y T → ‖y 0‖ ≤ R → ∃ N, w146726 (A 1 R) N ∧
  (∀ j, w964983.v930430 D (T j) = D.e2 (v337716 (w729349 (N j))) ∧ w421579 (A 1 R) (T j)) ∧ ∀ z ∈ w229600 (3 / 4) a, ‖y z‖ ≤ A 1 R * (1 + ‖z‖) ^ A 1 R
def w184742 : Prop := ∀ (D : w063846) e, ad D.L ℝ e ^ 3 = 0 → ∀ x ∈ D.X, (∀ w : ℂ, 0 ≤ w.im → ∃ y, D.w062698 (w • v337716 e) x y) → v010796 e
def w759576 : Prop := ∀ (D : w063846) M R R' a q (y : V a → w295602 D.n ℝ) T N (G : _ → w290106 D.n q) G' S₀ S₁, w207321 D R → w949109 M y T → ‖y 0‖ ≤ R → w146726 R N →
  (∀ j, w964983.v930430 D (T j) = D.e2 (v337716 (w729349 (N j)))) → v974137 R' G G' (fun j => w964983.v930430 D (T j)) →
  (∀ z ∈ w229600 (3 / 4) a, w559729 D S₀ S₁ (y z) (G z)) → (∀ j, v010796 (w729349 (N j))) ∧ ∀ z : V a,
    (∀ j, |(z j).re| ≤ 1 ∧ 0 ≤ (z j).im) → ∃ x ∈ D.X, ‖x‖ ≤ A 1 R ∧ D.w062698 (w366591 N fun j => I * (z j).im) x (y z)
def v575289 : Prop := ∀ (D : w063846) R e, w207321 D R → ad D.L ℝ e ^ 3 = 0 → v010796 e → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.X, ∀ y, D.w062698 ((I * t) • v337716 e) x y →
  (∀ v, v565840 D y (D.pm y *ᵥ D.e2 ((I * t) • v337716 e) *ᵥ v) ≤ R * v565840 D x v) ∧ t ^ 2 * v565840 D y (v337716 e) ≤ A 1 R
def v532899 : Prop := ∀ (D : w063846) (R : ℕ) (e h f y : w295602 D.n ℝ) (t : ℝ), w524132 R → v721114 D.L R → y ∈ w715738 D.L → w279396 e h f →
  ‖e‖ ≤ R → ‖h‖ ≤ R → ‖f‖ ≤ R → 0 ≤ t → (∀ v, v565840 D y (D.pm y *ᵥ D.e2 ((I * t) • v337716 e) *ᵥ v) ≤ R * ‖v‖ ^ 2) →
    ∀ l w, w514300 h l w → v565840 D y (v337716 w) * (1 + t) ^ l ≤ w731930 4 R * ‖w‖ ^ 2
def w399875 : Prop := ∀ (D : w063846) (e h f : w295602 D.n ℝ), w279396 e h f → v010796 e → ∀ x ∈ D.X, ∃ w₁ w₂, w514300 h 1 w₁ ∧ w514300 h 2 w₂ ∧
  ∀ u y, w514300 h 2 u → D.w062698 (I • v337716 u) x y → w581521.N.w456816 D y *ᵥ (h + w₁ + w₂) = -(h + w₁ + w₂)
def w310994 : Prop := ∀ (D : w063846) R a (N : Fin a → w295602 D.n ℚ), w524132 R → v721114 D.L R → w146726 R N → (∀ j, v010796 (w729349 (N j))) →
  ∃ (h f : Fin a → w295602 D.n ℚ) (P : w427199 D.n ℤ) (l : Fin a → Fin D.n → ℤ), w599178 (A 1 R) (Matrix.of h) ∧ w599178 (A 1 R) (Matrix.of f) ∧
    P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, w279396 (∑ j ∈ Finset.Iic k, N j) (h k) (f k) ∧
      (∀ j ≤ k, w514300 (w729349 (h k)) 2 (w729349 (N j))) ∧ (∀ j, w514300 (w729349 (h k)) 0 (w729349 (h j))) ∧
        ∀ i, w514300 (w729349 (h k)) (l k i) (w729349 (w684624 (Pᵀ i))) ∧ ∀ j, 0 < l k i → 0 ≤ l j i
def w943397 : Prop := ∀ (D : w063846) R a (N : Fin a → w295602 D.n ℚ), w207321 D R → w146726 R N → (∀ j, v010796 (w729349 (N j))) → ∀ t : Fin a → ℝ,
  (∀ j, 0 ≤ t j) → ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y, D.w062698 (w366591 N fun j => I * t j) x y → w987681 (A 3 R) y
def w820545 : Prop := ∀ n R (Q : w427199 n ℝ) (U : w427199 n ℤ) χ χ', w524132 R → n ≤ R → U.det ≠ 0 → |U.det| ≤ R → w810138.w654877 (1 / R) Q χ →
  w810138.w654877 (1 / R) ((w810138.w163463 U)ᵀ * Q * w810138.w163463 U) χ' → ∀ i j, |U i j| ≤ A 1 R
def w931662 : Prop := w911354 fun D M _ _ θ => ∀ R 𝔉 c P, w524132 R → D.n ≤ R → w421579 R P →
  (∀ y ∈ D.X, ∃ γ ∈ D.w499190 M, 𝔉 (v089970 γ y) ∧ w987681 R (v089970 γ y)) → w399838.F.w230701 D θ 𝔉 c → w399838.F.w230701 D θ (D.v035323 P (1 / R)) fun δ e => A 3 R * c δ e
def w171515 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) M b a m q (y : V a → w295602 D.n ℝ) T (g : V a → V m) (ι : κ → Fin m)
  (G : V a → w290106 D.n q) S₀ S₁, w524132 b → D.n ≤ b → w949109 M y T → AnalyticOnNhd ℂ g (w720778 a) → (∀ i k, AnalyticOnNhd ℂ (G · i k) (w720778 a)) →
  (∀ z ∈ w720778 a, (∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ (y z) i = c * g z (ι i)) ∧ w559729 D S₀ S₁ (y z) (G z) ∧ ∀ᶠ w in 𝓝[≠] z, y w ≠ y z) →
  w337895 (fun z => Sum.elim (g z) fun p : Fin D.n × Fin q => G z p.1 p.2) b →
  w399838.F.w230701 D θ (· ∈ y '' w720778 a) fun δ e => w731930 (D.n ^ 2 + 40) (δ + e + b)
def w424917 : Prop := w911354 fun D M _ _ θ => ∀ s (ζ : V s) F b, w580223 ζ F → w207321 D b → w013798 D M θ ζ b →
  ∀ P, w421579 b P → w399838.F.w230701 D θ (D.v035323 P (1 / b)) (v778588 D.n (v023688 (w733626 F) b))
def w846000 : Prop := ∀ (D : w063846) (K : w240050.w151962 D) M b k r (θ : w295602 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r), w524132 b → v721114 D.L b → w239167 D K b →
  0 < k → k ≤ b → r ≤ b → (∀ i, D.w387038 M k (θ · i)) →
  (∀ j f, D.w387038 M (k * j) f → ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) →
  (∀ y ∈ D.X, ‖θ y‖ ≤ w857491 b ‖y‖ ∧ 1 ≤ w857491 b ‖y‖ * ‖θ y‖) → let W := w234091.v778588 K.tow122178 fun i x => θ x (J i)
  D.w387038 M (k * (K.N + 1) + 1) W ∧ ∃ (q : ℕ) (G : _ → w290106 D.n q), ∃ G' S₀ S₁, w196953 D M (A 1 b) {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}
    (fun y => (Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / W y ^ k) fun i => θ y i / θ y (J 0) : V (r + 1))) G G' S₀ S₁
def w456900 : Prop := ∀ (D : w063846) M M' b r r' q O O' (ψ : _ → V r) (ψ' : _ → V r') (G : _ → w290106 D.n q) G' S₀ S₁
  (Q : Fin r → MvPolynomial (Fin r') ℂ), w524132 b → M ∣ M' → O' ⊆ O → w196953 D M b O ψ G G' S₀ S₁ → (∀ l, (Q l).totalDegree ≤ b) →
  (∀ y ∈ O', y ∈ D.X ∧ (∀ i, w240050.w608761 D (ψ' · i) y) ∧ (∀ l, ψ y l = eval (ψ' y) (Q l)) ∧ ‖ψ y‖ ≤ w857491 b (‖y‖ + ‖ψ' y‖)) →
    ∀ b', A 1 b ≤ b' → w196953 D M' b' O' ψ' G G' S₀ S₁
def w889083 : Prop := ∀ D : w063846, ∃ K, ∀ᶠ b in atTop, w207321 D b ∧ w239167 D K b
def w327609 : Prop := w911354 fun D M _ _ θ => ∃ (s : ℕ) (ζ : V s), ∀ᶠ b in atTop, w013798 D M θ ζ b
def w629973 : Prop := w424917 → w233269 → w889083 → w327609 → w581521.w883958 → w581521.w112019 → w121733
def w296383 (F : ℕ → ℕ) : Prop := ∀ D R b, w224615 D R → F R ≤ b → w207321 D b ∧ ∃ K : w240050.w151962 D, w436018 ℂ b K.B ∧ w239167 D K b
def w617246 (F : ℕ → ℕ) : Prop := w189009 fun D C M R => ∃ ζ : ℂ, w123946 (F R) ζ ∧ ∀ b, F R ≤ b → w013798 D M (C.θ M) ![ζ] b

end w399838.v999912
