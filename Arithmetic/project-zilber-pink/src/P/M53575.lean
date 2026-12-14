import P.M73067

set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix Complex Filter Topology Classical
open w692049 (w793557 w277309 w962158 Eqv v080436 v155653)
open W (w039537 w748115 v699051)
open w926680 (v782114 w871141)
open E (w870640 v419327 w265173 w625294 v734540 w767836 w137743)
open w581521.Lie (v298013 w059037)
open w581521.Top (w976102 w488272)
variable (S : w911996)

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K]
abbrev w579530 (n : ℕ) (K : Type) [Field K] := Submodule K (w295602 n K)
def wt (h : w295602 n K) (i : ℤ) : w579530 n K := Module.End.eigenspace (ad L K h).mulVecLin i
def v817048 (h : w295602 n K) : w579530 n K := ⨆ i, wt L h i
def w831843 (V : w579530 n K) : w579530 n K := ⨅ b ∈ V, V.comap (ad L K b).mulVecLin
def w415322 (I : w579530 n K) : Prop := Minimal (fun V => V ≠ ⊥ ∧ w831843 L V = ⊤) I
def w219048 (I : w579530 n K) (a : w295602 n K) : Set (w295602 n K) := {s ∈ I | ad L K s ∈ Algebra.adjoin K {ad L K a}}
structure v212767 (I w206272 : w579530 n K) (a h : w295602 n K) (w643958 : w579530 n K) : Prop where
  w779923 : h ∈ I ∧ v817048 L h = ⊤ ∧ w643958 ≤ I ⊓ wt L h 0 ∧ w643958 ≠ I ∧ Lie.Sub L w643958
  le : w206272 ≤ w643958 ⊔ ⨆ i > 0, wt L h i ∧ w643958 ≤ w206272 ⊔ Submodule.span K (w219048 L I a) ⊔ ⨆ i > 0, wt L h i
  red : ∀ b ∈ w643958, (∀ b' ∈ w643958, b ⬝ᵥ w825663 L K *ᵥ b' = 0) → b = 0
  tor : (minpoly K (ad L K a)).Separable ∧ (∀ b, b ∈ w219048 L I a ↔ b ∈ w643958 ∧ w059037 L K a b = 0) ∧
    w219048 L I a ⊆ Submodule.span K {s ∈ w219048 L I a | v817048 L s = ⊤}
def Pair (I : w579530 n K) (a : w295602 n K) (w643958 : w579530 n K) : Prop := ∃ x ∈ w219048 L I a, ¬ I ≤ v817048 L x ∧ ∃ 𝔰 ≤ I ⊓ v817048 L x, w643958 ≤ w831843 L 𝔰 ∧
  ∃ Z ∈ 𝔰, Z ≠ 0 ∧ IsNilpotent (ad L K Z)
end
def w046856 (P : ∀ {n : ℕ} (_ : w148367 n) (K : Type) [Field K], w579530 n K → Prop) : Prop := ∀ n (L : w148367 n) (K : Type) [Field K]
  [CharZero K] [IsAlgClosed K] I, (w715738 L).Nonempty → w415322 L I → P L K I
def w505629 : Prop := w046856 fun L K _ I => ∀ w206272 < I, ∀ a ∈ w206272, Lie.Sub L w206272 → w206272 ≠ ⊥ → (minpoly K (ad L K a)).Separable →
  (∀ b ∈ w206272, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard) → ∃ h w643958, v212767 L I w206272 a h w643958
def w985757 : Prop := w046856 fun {n} L K _ I => ∀ w206272 a h w643958, v212767 L I w206272 a h w643958 → ∀ b ∈ w206272, ∃ x ∈ w219048 L I a, ∀ (m : ℕ)
  (ρ : w295602 n K →ₗ[K] w427199 m K), (∀ u v, ρ (w059037 L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def w985221 (D : w063846) (y : w295602 D.n ℝ) {K : Type} [Field K] (ε : w427199 D.n K) (w206272 : w579530 D.n K) : Prop := ∀ σ : ℂ ≃+* K,
  ∃ (s : ℕ) (Z : Fin s → w295602 D.n ℂ), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
    ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • v337716 y))) ∈ w206272
def v785893 (D : w063846) {K : Type} [Field K] (ε : w427199 D.n K) : Prop := ε * ε = ε ∧ (∀ a, ε * ad D.L K a = ad D.L K a * ε) ∧
  w415322 D.L (LinearMap.range ε.mulVecLin)
abbrev w564480 (l : ℕ) [Fact l.Prime] := PadicAlgCl l
def w232631 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] (ε : w427199 D.n (w564480 l)) w206272 a h w643958, ∀ y ∈ D.X, v699051 D →
  (¬ ∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)) → v785893 D ε → v212767 D.L (LinearMap.range ε.mulVecLin) w206272 a h w643958 → w985221 D y ε w206272 →
  Pair D.L (LinearMap.range ε.mulVecLin) a w643958

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def w827376 (x : w295602 n ℚ) : w295602 n ℚ_[l] := fun i => x i
def w693447 {m : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ_[l] := α.map Rat.cast
def v324100 (ε : w427199 n (w564480 l)) (V : Set (w295602 n ℚ_[l])) : w579530 n (w564480 l) :=
  Submodule.span (w564480 l) {b | ∃ a ∈ V, b = ε *ᵥ (algebraMap ℚ_[l] (w564480 l) ∘ a)}
def w490593 (L : w148367 n) (g : w427199 n ℚ_[l]) : Prop := v298013 L g ∧ w732326 1 g ∧ w732326 1 g⁻¹
def v139598 (𝔥 : w579530 n ℚ_[l]) (m : ℕ) (g : w427199 n ℚ_[l]) : Prop := ∀ a ∈ 𝔥, ‖a‖ ≤ 1 → ∃ b ∈ 𝔥, ‖g *ᵥ a - b‖ ≤ (l : ℝ) ^ (-m : ℤ)
variable (D : w063846) (M : ℕ) (ε : w427199 D.n ℚ_[l])
def w627390 : Set (w427199 D.n ℚ) := {α ∈ w265173 D l M | w732326 1 (ε + (1 - ε) * v734540 α) ∧ w732326 1 (ε + (1 - ε) * v734540 α⁻¹)}
def w083006 (A : Set (w427199 n ℚ)) : Prop := ∃ j, ∀ α ∈ A, w962158 (l ^ j) α
def v893965 (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ w083006 (l := l) {α ∈ w627390 D M ε | w039537 α y = y} ∧
  ∀ U, D.v970510 U y → U ≠ ⊥ → U ≠ ⊤ → w083006 (l := l) {α ∈ w627390 D M ε | U.map α.mulVecLin = U}
def w900565 (g : w427199 D.n ℚ_[l]) : Prop := ∀ ω ∈ W.w137743 D, g * v734540 ω = v734540 ω * g
def v921748 : Prop := v785893 D ε ∧ w732326 1 ε
def w693383 : Prop := ∃ c : ℝ, ∀ 𝒞 : Subgroup (GL (Fin D.n) ℚ_[l]), (∃ R, ∀ g ∈ 𝒞, w732326 R g.1) →
  (∀ g ∈ 𝒞, v298013 D.L g.1 ∧ w900565 D g.1 ∧ w732326 1 ((1 - ε) * g.1)) → ∃ β ∈ w627390 D M ε, ∀ g ∈ 𝒞, w732326 c (v734540 β * g.1 * v734540 β⁻¹)
def w565168 : Prop := ∃ h, ε *ᵥ h = h ∧ v817048 D.L h = ⊤ ∧ ∀ b, ε *ᵥ b = b → w059037 D.L ℚ_[l] h b = 0 → b ∈ Submodule.span ℚ_[l]
  {v | ∃ ω ∈ W.w137743 D, ∃ s, v817048 D.L s = ⊤ ∧ w059037 D.L ℚ_[l] h s = 0 ∧ (∀ b', w059037 D.L ℚ_[l] h b' = 0 → w059037 D.L ℚ_[l] s b' = 0) ∧ v = v734540 ω *ᵥ s}
end
def w734571 (D : w063846) (M : ℕ) (W : Set (w295602 D.n ℝ)) : Prop := w810138.F.w989219 D.X {f | ∃ k, D.w387038 M k f} W
def w095298 (P : ∀ (D : w063846) (l : ℕ) [Fact l.Prime], ℕ → w427199 D.n ℚ_[l] → Prop) : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] M ε,
  v699051 D → 3 ≤ M → M.Coprime l → 3 ∣ M * l → v921748 D ε → P D l M ε
def w938007 : Prop := ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] (g : w427199 n ℚ_[l]), (w715738 L).Nonempty → w490593 L g → (∃ a, w435135 L g a) ∧
  ∀ a, w435135 L g a → ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} ∧ (∀ a', w435135 L g a' → ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a) ∧
    (w625294 (l : ℝ)⁻¹ g 1 → g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a})
def w008321 : Prop := ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] (𝔥 : w579530 n ℚ_[l]) (T : w427199 n ℚ_[l]), (w715738 L).Nonempty → v298013 L T →
  IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ w831843 L 𝔥) → ∀ r > 0, ∃ d c : ℕ, ∀ m,
    (∃ s : Finset (w427199 n ℚ_[l]), l ^ (m * (d + 1)) ≤ c * s.card ∧ ∀ g ∈ s, w490593 L g ∧ w625294 r g 1 ∧ ∀ g' ∈ s, v139598 𝔥 m (g⁻¹ * g') → g = g') ∧
    ∃ s : Finset (w427199 n ℚ_[l]), s.card ≤ c * l ^ (m * d) ∧ ∀ g, w490593 L g → g * T = T * g → ∃ g' ∈ s, w490593 L g' ∧ v139598 𝔥 m (g'⁻¹ * g)
def w960828 : Prop := w476069.v783589 fun H _ _ => ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], ∃ c : ℝ, ∀ g, v298013 H.L g →
  ∃ a b, ∃ t ∈ w476069.T H (⊤ : Subring K), v298013 H.L a ∧ v298013 H.L b ∧ g = a * t * b ∧ w732326 c a ∧ w732326 c b
def w033312 : Prop := w095298 fun D _ _ M ε => w976102 D ∨ (∃ D₀ ι X, w976102 D₀ ∧ w748115 D₀ D ι 1 X) → w565168 D ε → w693383 D M ε
def w660895 : Prop := ∀ (D : w063846) M 𝒲 τ, v699051 D → 0 < M → 3 ∣ M → w234091.w056596 D M 𝒲 → 𝒲.Nonempty → D.v463352 D τ → (∃ x ∈ D.X, w039537 τ x = x) →
  ¬ IsOfFinOrder τ → w039537 τ '' 𝒲 ⊆ 𝒲 → 𝒲 = D.X
def w820824 : Prop := w095298 fun D l _ M ε => ∀ j 𝒲, w234091.w056596 D (M * l ^ (j + 1)) 𝒲 → 𝒲.Nonempty → 𝒲 ≠ D.X →
  w083006 (l := l) {α ∈ w627390 D M ε | w039537 α '' 𝒲 ⊆ 𝒲}
def w028297 : Prop := w095298 fun D l _ M ε => ∀ y j W, v893965 D M ε y → w734571 D (M * l ^ (j + 1)) W → y ∈ W → W ≠ D.X →
  w083006 (l := l) {α ∈ w627390 D M ε | ∃ j' W', w734571 D (M * l ^ (j + 1 + j')) W' ∧ w059429 (D.w499190 (M * l ^ (j + 1))) W' = W ∧ w039537 α '' W' ⊆ W}
def w950072 : Prop := w095298 fun D l _ M ε => w693383 D M ε → ∃ c : ℕ, ∀ y j j' W W' (A : Finset (w427199 D.n ℚ)), v893965 D M ε y →
  w734571 D (M * l ^ (j + 1)) W → w734571 D (M * l ^ (j + 1 + j')) W' → w059429 (D.w499190 (M * l ^ (j + 1))) W' = W → y ∈ W → W ≠ D.X →
  (∀ α ∈ A, α ∈ w627390 D M ε ∧ w039537 α '' W' ⊆ W ∧ ∀ β ∈ A, w962158 1 (α * β⁻¹) → α = β) → ∃ k₀ > 0, ∃ C, ∀ k C',
    ∃ m, A.card * k ^ w810138.F.dim D.X {f | ∃ k, D.w387038 (M * l ^ (j + 1)) k f} W ≤ c * m ∧
      (k₀ ∣ k + C' → C ≤ C' → w112245 (v208596 D (D.w499190 (M * l ^ (j + 1))) (k + C')) W m)
def w679278 : Prop := w095298 fun D l _ M ε => ∀ (Z : w295602 D.n ℚ_[l]) w₀ r (z : _ → Fin r → ℂ) Δ, W.v200799 D 3 w₀ z Δ → w693383 D M ε → ε *ᵥ Z = Z →
  Z ≠ 0 → IsNilpotent (ad D.L ℚ_[l] Z) → ∃ c : ℕ, ∀ y w f (B : ℕ), v893965 D M ε y → D.w387038 3 w f → (∃ b ∈ D.X, f b ≠ 0) →
    (∀ (s : ℚ_[l]), ∀ α ∈ w265173 D l M, ‖s‖ ≤ l ^ B → w625294 1 (v734540 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 → f (w039537 α y) = 0) →
    l ^ B ≤ (w + 2) ^ c

structure w342987 {D₀ : w063846} (U₀ : w508236 D₀.n) (y : w295602 D₀.n ℝ) (k : w870640) {l : ℕ} [Fact l.Prime] {p : ℕ} (v : w793557 p) (E : ℕ) (x : w295602 D₀.n ℝ)
    (w : ℕ → w473129 D₀.n) (𝔱 : w508236 D₀.n) (W : w427199 D₀.n ℚ_[l]) : Prop where
  w996675 : w488272 D₀ U₀ ∧ v782114 D₀ ∧ D₀.v804134 y = U₀ ∧ Minimal (fun V => D₀.v970510 V y ∧ V ≠ ⊥) U₀ ∧ p.Coprime (15 * l)
  pt : (S.C D₀).w231743 k y ∧ (S.C D₀).w231743 k x ∧ D₀.w668408 𝔱 x ∧ D₀.w481399 𝔱 = 𝔱
  w265582 : ∀ j, w j ∈ D₀.w499190 3 ∧ w217210 (l ^ j) (w j).1 (w (j + 1)).1 ∧ v155653 (S.C D₀) v E ((15 * l ^ j) ^ 3) (v089970 (w (3 * j)) x) y
  lim : Tendsto (fun j => v734540 (w277309 (w j).1)) atTop (𝓝 W)
def w606974 : Prop := ∀ (D₀ : w063846) U₀ y k (l : ℕ) [Fact l.Prime] (ε : w427199 D₀.n (w564480 l)), w488272 D₀ U₀ → v782114 D₀ → D₀.v804134 y = U₀ →
  Minimal (fun V => D₀.v970510 V y ∧ V ≠ ⊥) U₀ → (S.C D₀).w231743 k y → v785893 D₀ ε → let w203660 := v324100 ε (v056009 l (S.C D₀) k y)
  ∃ k' p, ∃ v : w793557 p, ∃ E x w, ∃ (𝔱 : w508236 D₀.n) (W : w427199 D₀.n ℚ_[l]) (w206272 : _), ∃ a ∈ w203660 ⊓ v324100 ε (W.mulVec '' (w827376 '' (𝔱 : Set _))), w342987 S U₀ y k' v E x w 𝔱 W ∧
    v056009 l (S.C D₀) k' y = v056009 l (S.C D₀) k y ∧ w203660 ≠ ⊥ ∧ w203660 ≤ w206272 ∧ w206272 ≤ LinearMap.range ε.mulVecLin ⊓ w831843 D₀.L w203660 ∧
    Lie.Sub D₀.L w206272 ∧ w985221 D₀ y ε w206272 ∧ ∀ b ∈ w206272, (spectrum (w564480 l) (ad D₀.L _ b)).ncard ≤ (spectrum (w564480 l) (ad D₀.L _ a)).ncard
structure w438664 {D₀ D : w063846} (ι : w271790 D₀ D) {l : ℕ} [Fact l.Prime] (𝔩 : w579530 D₀.n ℚ_[l]) (𝔱 : w508236 D₀.n) (W : w427199 D₀.n ℚ_[l])
    (ε : w427199 D.n ℚ_[l]) (t : w427199 D.n ℚ) (W' : w427199 D.n ℚ_[l]) (𝔥 𝔰 : w579530 D.n ℚ_[l]) (h Z : w295602 D.n ℚ_[l]) : Prop where
  w910061 : v699051 D ∧ (∃ X, w748115 D₀ D ι 1 X) ∧ v921748 D ε ∧ ∀ a, w684624 a ∈ Submodule.span ℤ {v | ∃ z x, w137743 D ⊤ z ∧ v = w277309 z *ᵥ ι *ᵥ w684624 x}
  tor : D.Hom D t ∧ IsOfFinOrder t ∧ w900565 (l := l) D (v734540 t) ∧ (∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) ∧ w490593 D.L W' ∧ w900565 D W' ∧ W' * w693447 ι = w693447 ι * W
  w511153 : (∃ ε', v921748 D ε' ∧ ε * ε' = 0 ∧ 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ w581521.W.w137743 D, ∃ a ∈ 𝔩, b = ε' *ᵥ v734540 ω *ᵥ w693447 ι *ᵥ a}) ∧
    𝔥.map (W' * v734540 t * W'⁻¹).mulVecLin = 𝔥 ∧ ∃ a, (W' * v734540 t * W'⁻¹) *ᵥ a - a ∉ w831843 D.L 𝔥
  w248306 : v817048 D.L h = ⊤ ∧ (∀ a ∈ insert h (𝔰 : Set _), ε *ᵥ a = a ∧ (W' * v734540 t * W'⁻¹) *ᵥ a = a) ∧ Z ∈ 𝔰 ∧ Z ≠ 0 ∧
    IsNilpotent (ad D.L ℚ_[l] Z) ∧ ∀ a ∈ 𝔩, ε *ᵥ w693447 ι *ᵥ a ∈ wt D.L h 0 ⊓ w831843 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i
def w189586 : Prop := ∀ (D : w063846) U₀ U y, v699051 D → Top.w042895 D U₀ → Minimal (fun V => D.v970510 V y ∧ V ≠ ⊥) U₀ → D.v804134 y = U₀ →
  D.v970510 U y → U ≠ ⊥ → ∃ F₄ : Subalgebra ℚ (w427199 D.n ℚ), ↑F₄ ⊆ W.w137743 D ∧
    U = Submodule.span ℚ {b | ∃ ω ∈ F₄, ∃ a ∈ U₀, b = ω *ᵥ a} ∧ ∃ (m : ℕ) (e : Fin m → w295602 D.n ℚ), (∀ i, e i ∈ U₀) ∧
      (∀ a ∈ U, ∃ ω : Fin m → _, (∀ i, ω i ∈ F₄) ∧ a = ∑ i, ω i *ᵥ e i) ∧
        ∀ ω : Fin m → _, (∀ i, ω i ∈ W.w137743 D) → ∑ i, ω i *ᵥ e i = 0 → ω = 0
def w159674 (P : ∀ {D₀ : w063846}, w295602 D₀.n ℝ → w870640 → ∀ (l : ℕ) [Fact l.Prime], ℕ → w295602 D₀.n ℝ → (ℕ → w473129 D₀.n) → w508236 D₀.n → w427199 D₀.n ℚ_[l] → Prop) :
    Prop := ∀ (D₀ : w063846) U₀ y k (l : ℕ) [Fact l.Prime] p (v : w793557 p) E x w 𝔱 W, w342987 S (D₀ := D₀) U₀ y k v E x w 𝔱 W → P y k l p x w 𝔱 W
def w025473 : Prop := w159674 S fun {D₀} y k l _ _ _ _ 𝔱 W => ∀ (ε₀ : w427199 D₀.n (w564480 l)) w206272 a h₀ w643958, v785893 D₀ ε₀ → let w203660 := v324100 ε₀ (v056009 l (S.C D₀) k y)
  let I := LinearMap.range ε₀.mulVecLin
  a ∈ w203660 ⊓ v324100 ε₀ (W.mulVec '' (w827376 '' (𝔱 : Set _))) → w203660 ≠ ⊥ → w203660 ≠ I → w203660 ≤ w206272 → w203660 ≤ w831843 D₀.L w203660 → v212767 D₀.L I w206272 a h₀ w643958 → Pair D₀.L I a w643958 →
  ∃ D ι ε t W' 𝔥 𝔰 h Z, w438664 (D := D) ι (v056009 l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z ∧ w565168 D ε ∧
    ∀ M, 3 ≤ M → M.Coprime l → ∀ α ∈ w627390 D M ε, v893965 D M ε (w039537 (α * ι) y)
section
variable {D₀ D : w063846} (ι : w271790 D₀ D) (k : w870640) (y x : w295602 D₀.n ℝ) (Γ : Subgroup (w473129 D.n)) (N M : ℕ) (A : Finset (w271790 D₀ D))
def w761908 : Prop := ∀ u, v419327 (S.C D) k (w039537 ι y) u → ∀ γ ∈ Γ, ∃ γ' ∈ Γ, w217210 N (u N * γ.1) (γ'.1 * u N)
def w632472 : Set (w295602 D.n ℝ) := {b | ∃ α ∈ A, ∃ γ₀ ∈ D₀.w499190 3, ∃ u u₀, v419327 (S.C D₀) k y u ∧ v419327 (S.C D₀) k x u₀ ∧
  w217210 (M ^ 3) (u (M ^ 3) * γ₀.1) (u₀ (M ^ 3)) ∧ b = w039537 α (v089970 γ₀ x)}
end
def w945429 : Prop := ∀ D₀ D (ι : w271790 D₀ D), w976102 D₀ → v782114 D₀ → ∃ c : ℕ, ∀ (X : ℝ) Γ N M A k x y p (v : w793557 p) (E d : ℕ),
  w460300 Γ M (insert ι A) D.n X → w816164 D Γ N → N ∣ M → (∀ b ∈ ({x, y} : Set _), (S.C D₀).w231743 k b ∧ (S.C D₀).v489348 k b X) →
  (S.C D).w231743 k (w039537 ι y) → (Module.finrank ℚ k + E + p : ℝ) ≤ X → M.Coprime p → v155653 (S.C D₀) v E (M ^ 3) x y →
  w761908 S ι k y Γ N → v523025 D Γ (w632472 S k y x M A) d → d * X ^ c < Γ.relIndex (D.w499190 3) →
  ∃ (w : ℕ) (f : w295602 D.n ℝ → ℂ), (w : ℝ) ≤ (N + X) ^ c ∧ D.w387038 3 w f ∧ (∃ b ∈ D.X, f b ≠ 0) ∧ ∀ α ∈ A, f (w039537 α y) = 0
def w690068 : Prop := w159674 S fun {D₀} y k l _ _ x w 𝔱 W => ∀ D ι ε t W' 𝔥 𝔰 h Z M₀,
  w438664 (D := D) ι (v056009 l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z → M₀ ∣ 15 → 3 ≤ M₀ → M₀.Coprime l → 3 ∣ M₀ * l →
  ∃ k', k ≤ k' ∧ (S.C D).w231743 k' (w039537 ι y) ∧ ∀ (c : ℕ) (X₀ : ℝ), ∃ X ≥ X₀, ∃ Γ N j A B d, ∃ α₀ ∈ w627390 D M₀ ε,
    w460300 Γ (15 * l ^ j) (insert ι A) D.n X ∧ w816164 D Γ N ∧ N ∣ 15 * l ^ j ∧ w761908 S ι k' y Γ N ∧
    v523025 D Γ (w632472 S k' y (v089970 (w (3 * j)) x) (15 * l ^ j) A) d ∧ d * X ^ c < Γ.relIndex (D.w499190 3) ∧ (N + X + 2) ^ c < (l : ℝ) ^ (B : ℕ) ∧
    ∀ s : ℚ_[l], ∀ α ∈ w265173 D l M₀, ‖s‖ ≤ l ^ B → w625294 1 (v734540 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 →
      ∃ γ ∈ D.w499190 3, ∃ β ∈ A, α * α₀ * ι = w277309 γ.1 * β
def w416405 : Prop := ∀ (D₀ : w063846) U₀ y k (l : ℕ) [Fact l.Prime] (ε : w427199 D₀.n (w564480 l)), w488272 D₀ U₀ → v782114 D₀ → D₀.v804134 y = U₀ →
  Minimal (fun V => D₀.v970510 V y ∧ V ≠ ⊥) U₀ → (S.C D₀).w231743 k y → v785893 D₀ ε → let w203660 := v324100 ε (v056009 l (S.C D₀) k y)
  let I := LinearMap.range ε.mulVecLin
  w203660 = I ∨ ∃ w206272 a h w643958, w203660 ≤ w206272 ∧ w206272 ≤ w831843 D₀.L w203660 ∧ a ∈ w203660 ∧ w985221 D₀ y ε w206272 ∧ v212767 D₀.L I w206272 a h w643958 ∧ ¬ Pair D₀.L I a w643958
def w642215 : Prop := w926680.w926431 S → w606974 S → w505629 → w025473 S → w033312 → w690068 S → w945429 S → w679278 → w416405 S
def w816626 : Prop := Ext S → w101737 → w938007 → w232631 → w416405 S → w275183 S
end w581521.w209888
