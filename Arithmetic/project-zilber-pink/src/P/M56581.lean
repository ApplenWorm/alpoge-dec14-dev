import P.M78877
import P.M34731
import P.M94474

set_option autoImplicit false
noncomputable section
namespace w399838.C
open Matrix MvPolynomial NumberField w581521 w581521.w704916
open w397618 (w534253 w057085 Is w340002)
open w933418 (v088177 w132440 w176095 v083616)
open w240050 (w151962)
open w167885 (w128585 w559729 w445784 w568236 w957932)
open M (w976467 w594299 w467740 v132643 w618418 w220291 w413139 v893965)

section
variable (R : ℕ) {σ B : Type} [Fintype σ] [CommRing B] (ρ : σ → B)
def w901829 (a : B) : Prop := ∃ P, w117227 R P ∧ a = aeval ρ P
def w495851 : Prop := Fintype.card σ ≤ R ∧ Subring.closure (Set.range ρ) = ⊤ ∧ w671894 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ
def w947586 {N n : ℕ} (P : w544874 B N n) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := w495851 R ρ ∧
  (∀ b, w901829 R ρ (P.t b) ∧ (∀ i, w901829 R ρ (P.d b (ρ i))) ∧ ∀ i, w901829 R ρ (P.l b i) ∧ ∀ j, w901829 R ρ (P.Γ b i j)) ∧
  (∀ i, w901829 R ρ (P.h i) ∧ ∀ j k, w901829 R ρ (P.c i j k)) ∧ ∀ Q ∈ 𝒬, (P.τ Q).totalDegree ≤ R ∧ ∀ e, w901829 R ρ ((P.τ Q).coeff e)
end
def w146923 (N R : ℕ) {s : v088177} {σ B : Type} [CommRing B] (ρ : σ → B) (P : w544874 B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → (N : B) ∉ 𝔪 → ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : w427199 s.N U) (n : ℕ)
    (υ : Fin n → U) (q : Ideal U), IsUnit (N : U) ∧ ι.Etale ∧ v463352 P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ w495851 R υ ∧ (∀ i, w901829 R υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → w915899 P ι g d a → (∀ i, w901829 R υ (d (υ i))) ∧ ∀ i, w901829 R υ (a i)
def w842945 (N₀ : ℕ) {s : v088177} {B : Type} [CommRing B] (P : w544874 B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : B →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : w427199 s.N U) (y : U →+* k), ι.Etale ∧ v463352 P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
structure w705984 (R : ℕ) (s : v088177) {l : ℕ} (H : w692049.w555103 s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop
    extends w681938 s H μ 𝒬 where
  sz : v721114 s.L R ∧ l ≤ R ∧ (∀ i a, |H.wt i a| ≤ R) ∧ (∀ a, |μ a| ≤ R) ∧ ∀ Q ∈ 𝒬, w117227 R Q
  out : ∃ S : Finset (w427199 s.N ℚ), (∀ δ ∈ S, ∀ i j, w123946 R (δ i j)) ∧ ∀ g, Lie.v298013 H.L g → ∃ δ ∈ S, ∃ k ∈ w476069.G H ⊤ ⊤, g = k * v083616 δ
  lang : ∀ (p e : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → R < p → 0 < e → ∀ g : w427199 s.N k, Lie.v298013 H.L g →
    Commute g (w454723 s k) → (∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : w427199 s.N k, Lie.v298013 H.L u ∧
      Commute u (w454723 s k) ∧ (∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u
variable (F : ℕ → ℕ)
def w317678 (Q : ∀ (_ : ℕ) {σ B : Type} [Fintype σ] [CommRing B], (σ → B) → Prop) : Prop :=
  ∀ R (σ B : Type) [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] (ρ : σ → B), w524132 R → w495851 R ρ → Q R ρ
def w758521 : Prop := w317678 fun R _ B _ _ ρ => ∀ (ι : Type) [Fintype ι] (a : ι → B) b, Fintype.card ι ≤ R → (∀ i, w901829 R ρ (a i)) → w901829 R ρ b →
  (∀ x : B →+* ℂ, (∀ i, x (a i) = 0) → x b = 0) → ∃ N e : ℕ, 0 < N ∧ N ≤ F R ∧ e ≤ F R ∧ ∃ c : ι → B, (∀ i, w901829 (F R) ρ (c i)) ∧
    N * b ^ e = ∑ i, c i * a i
def w850626 : Prop := w317678 fun R _ B _ _ ρ => ∀ n (t : Fin n → B) (N : ℕ), (∀ b, w901829 R ρ (t b)) → 0 < N →
  w957932 (algebraMap B (Localization.Away (N : B)) ∘ t) → w957932 (algebraMap B (Localization.Away ((F R).factorial : B)) ∘ t)
def w152561 : Prop := w317678 fun R _ B _ _ ρ => ∀ (s : v088177) l (H : w692049.w555103 s.N l) μ 𝒬 (P : w544874 B s.N s.m), w705984 R s H μ 𝒬 → P.v364617 → w947586 R ρ P 𝒬 →
  (∀ ε : B →+* ℂ, ∃ g, v463352 P 𝒬 ε g) → w957932 (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t) →
    ∀ N, 0 < N → (F R).factorial ∣ N → w842945 N P 𝒬 ∧ w146923 N (F N) ρ P 𝒬
def w894079 : Prop := ∀ R N (s : v088177) (σ B B' : Type) [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalization.Away (N : B) B'] (ρ : σ → B)
  (P : w544874 B s.N s.m) P' 𝒬, P.w938593 (algebraMap B B') 𝒬 P' → w146923 N R ρ P 𝒬 →
    w146923 1 R (algebraMap B B' ∘ ρ) P' 𝒬
def w892023 (R : ℕ) {K : w559729} (ζ : 𝓞 K) : Prop := w123946 R ζ ∧ K = .adjoin ℚ {((ζ : K) : ℂ)}
def w092158 : Prop := ∀ R, w524132 R → ∃ (ζ : 𝓞 (w976467 R)) (N : ℕ), 0 < N ∧ N ≤ F R ∧ w892023 (F R) ζ ∧
  (∀ z, w123946 R z → w901829 (F R) ![((ζ : w976467 R) : ℂ), (N : ℂ)⁻¹] z) ∧ (∀ a : 𝓞 (w976467 R), ((a : w976467 R) : ℂ) ∈ Subring.closure {((ζ : w976467 R) : ℂ), (N : ℂ)⁻¹}) ∧
    Ab (F R) fun p V => ∀ a ∈ w976467 R, V.valuation a < 1 → a / p ∈ V

def w625294 (D : w063846) (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) : Prop := w343542 α *ᵥ y = y ∧ ∃ (V : ValuationSubring ℂ) (e : ℂ), e ≠ 0 ∧ V.valuation e < 1 ∧
  LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation e, Module.End.eigenspace (v083616 α).mulVecLin l
section
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n : ℕ} (c : w704916.v405338 μ n)
def v376252 (w : List (Fin n)) (b : Fin n) (w' : List (Fin n)) (b' : Fin n) : μ.M := c.row w b ⬝ᵥ (w825663 D.L μ.M)⁻¹ *ᵥ c.row w' b'
def w639445 (a : μ.M) : Prop := ∀ γ ∈ D.w499190 3, ∀ π, μ.w209100 (w430843 γ) π → π a = a
end
def w958060 : Prop := ∀ (D : w063846) (W : Submodule ℂ (w295602 D.n ℂ)), (∀ x, w176945 D x → x ∈ W) → (∀ γ ∈ D.w499190 3, ∀ x ∈ W, v083616 (w430843 γ) *ᵥ x ∈ W) →
  ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W
def w121271 : Prop := w944105 fun {D _} μ {n} c => ∀ N α π y (P : w544874 μ.M N n) (e Z : w427199 N μ.M) (w : Fin N → List (Fin n)) (b : Fin N → Fin n),
  D.v463352 D α → w625294 D α y → μ.w209100 α π → c.w799124 y → (∀ i, P.t i = c.t i ∧ w639445 (c.t i) ∧ ∀ a, P.d i a = c.δ i a) →
  (∀ i j, (P.l i j ∈ μ.O y ∧ w639445 (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ w639445 (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ w639445 (Z j k)) →
  Z * (of fun i => P.w324956 (w i) (b i)) = 1 → (P.l.map (μ.val y)).rank = n →
  (∀ i, e.map (P.d i) + e * P.Γ i = P.v748064 π.toRingHom (P.d i) * e) → P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l →
    ∀ u a, c.row u a = (P.w324956 u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i)
def w850244 : Prop := w095298 fun {_ D} o _ {_} μ ψ {n} a c x L => ∀ s E₀, w439279 D s E₀ → ∃ (P : w544874 L s.N n) (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n),
  P.v364617 ∧ a.v753664 P ∧ Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i)) ∧ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧
    ∀ i, (w i).length ≤ 2 ∧ P.w324956 (w i) (b i) = Pi.single i 1 ∧ (P.h i = 0 ∨ P.h i = -1)
def w849801 : Prop := w944105 fun {D _} μ {n} c => ∀ N (A : Type) [CommRing A] (P : w544874 A N n) (φ : A →+* μ.M) 𝓔, Real c P φ 𝓔 →
  𝓔 * (w825663 D.L μ.M)⁻¹ * 𝓔ᵀ * (of fun i j => φ (P.c i * P.c j).trace) = 1 ∧
    ∀ b j k, φ ((P.l b ᵥ* P.c j) k) = φ (∑ i, (P.l i k * P.w324956 [i] b j - P.l i j * P.w324956 [i] b k))
def w367078 : Prop := w817750 fun {T D} o m => ∀ (K : w151962 D) (h : K.N = T.n), ∃ t : ℂ, t ≠ 0 ∧ ∀ I, ∀ y ∈ D.X, T.ev (o.sec y) (m.J I) =
  t * w234091.v778588 K.tow122178 (fun i x => T.ev (o.sec x) (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k
abbrev w689164 (n : ℕ) := (Fin 3 → Option (Fin n)) × Fin n
def v489123 {n : ℕ} (u : w689164 n) : List (Fin n) := (List.ofFn u.1).reduceOption
section
variable (R : ℕ) {T : w534253} {D : w063846} (o : w057085 T D) (m : T.w558391)
def w943200 : Prop := D.n ≤ R ∧ w618418 m R ∧ ∃ x g, w625294 D (o.mat g) (o.pr x) ∧ w220291 m R x ∧ w413139 m R m g
def w997872 (ξ : T.X) (ε : T.F →+* ℂ) : Prop := v893965 ξ ∧ ∀ f, Val ⊥ ξ f (ε f)
def w878349 {n : ℕ} (a : w688233 m n) (S : T.R → Prop) (f : T.F) : Prop := ∃ e ≤ R, ∃ Φ ∈ T.v062926 m.Γ, S Φ ∧
  T.v593690 (e * (T.k * (T.n + 1) + 2)) Φ ∧ T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ
end
def w714109 (Q : ∀ {T : w534253} (_ : T.w558391) (_ : ℕ), T.X → (T.F →+* ℂ) → Prop) : Prop := M.w133799 fun _ m R => ∀ ξ ε, w997872 ξ ε → Q m R ξ ε
def w176375 : Prop := w714109 fun {_} m R ξ ε => ∀ n (a : w688233 m n) i f, a.w231743 ξ → w816339 ℂ R (w594299 m ξ) (ε f) → w816339 ℂ (F R) (w594299 m ξ) (ε (a.d i f))
def w721651 : Prop := w714109 fun {T} m R ξ ε => ∀ (ι : Type) [Fintype ι] (f : ι → T.F), Fintype.card ι ≤ R → w816339 ℂ R (w594299 m ξ) (ε ∘ f) →
  ∃ S : (ι → ℂ) → Prop, w671894 (F R) S ∧ S (ε ∘ f) ∧ ∀ v, S v → ∃ x, ∀ i, Val ⊥ x (f i) (v i)
def w861704 : Prop := w714109 fun {T} m R ξ ε => ∀ D (o : w057085 T D) (K : w151962 D) (μ : w018474 K) ψ n (a a' : w688233 m n) (c c' : w704916.v405338 μ n) g π, w758121 μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ψ (a'.t b) = c'.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → μ.w209100 (o.mat g) π →
  w413139 m R m g → a.w231743 ξ → a'.w231743 ξ → ∃ κ : w689164 n → w689164 n → T.F, w816339 ℂ (F R) (w594299 m ξ) (fun u v => ε (κ u v)) ∧
    (∀ x, a.w231743 x → a'.w231743 (g • x) → ∀ u v, ∃ z, Val ⊥ x (κ u v) z) ∧ ∀ u, (π ∘ c'.row (v489123 u) u.2) ᵥ* (v083616 (o.mat g)).map (algebraMap ℂ μ.M) =
      ∑ v, ψ (κ u v) • c.row (v489123 v) v.2
def w170348 (Q : ∀ {T : w534253} {D : w063846} (_ : w057085 T D) (m : T.w558391) (_ : ℕ) (s : v088177) (_ : Matrix (Fin s.N) (Fin D.n) ℂ) {K : w151962 D} {μ : w018474 K}
    (_ : T.F →+* μ.M), w688233 m s.m → w704916.v405338 μ s.m → Prop) : Prop := w817750 fun {_ D} o m => ∀ R s E₀ (K : w151962 D) (μ : w018474 K) ψ (a : w688233 m s.m)
  (c : w704916.v405338 μ s.m), w943200 R o m → w439279 D s E₀ → w758121 μ o m ψ → (∃ x, a.w231743 x) → (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) →
    (∀ x, a.w231743 x → c.w799124 (o.pr x)) → Q o m R s E₀ ψ a c
def w979360 (S : ∀ {T : w534253}, T.w558391 → ℕ → T.R → Prop) : Prop := w170348 fun {_ _} _ m R _ _ _ _ ψ a c => ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 →
  ∃ f, ψ f = v376252 c w b w' b' ∧ w878349 (F R) m a (S m (F R)) f
def v511044 (S : ∀ {T : w534253}, T.w558391 → ℕ → T.R → Prop) : Prop := w170348 fun {_ D} _ m R s E₀ _ μ ψ a c => ∀ l (H : w692049.w555103 s.N l) ν 𝒬, w705984 R s H ν 𝒬 →
  ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), (∀ i, (w i).length ≤ 2) → ∀ Q ∈ 𝒬, ∀ e, ∃ f, w878349 (F R) m a (S m (F R)) f ∧
    ψ f = (w582664 (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M) * (w825663 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) Q).coeff e
def w190270 : Prop := w979360 F (fun _ _ _ => True) ∧ v511044 F fun _ _ _ => True
def w098734 : Prop := w979360 F w467740
def w020478 : Prop := v511044 F w467740
def w081170 : Prop := w817750 fun {T D} o m => ∀ R s l (H : w692049.w555103 s.N l) ν 𝒬 E₀ R' (q : Fin 2 → w340002), w943200 R o m → w705984 R s H ν 𝒬 → w439279 D s E₀ →
  F R ≤ R' → (∀ i, w123946 R' (q i)) → (∀ z, w123946 (F R) z → w901829 R' q z) → ∃ (r : ℕ) (a : Fin r → v930451 o m H 𝒬 E₀), (∀ x, D.w296332 (o.pr x) → w851393 x) ∧
    (∀ i j, w940399 (a i) (a j)) ∧ (∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, w467740 m (F R) (b j)) ∧ m.v454453 c ^ k = ∑ j, b j * (a j).u) ∧
    ∀ j, ↑(a j).cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → (a j).A, w947586 (F R') ρ (a j).P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap w340002 T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z ((a j).I 0))

section
variable (R : ℕ) {D : w063846} {C : D.v410370} {s : v088177} {K : w559729}
def w294455 {N : ℕ} (g : w132440 C s K N) : Prop := ∃ (n : ℕ) (υ : Fin n → g.R) (ζ : 𝓞 K), w495851 R υ ∧ w892023 R ζ ∧ w901829 R υ (g.o ζ) ∧ (∀ l, w901829 R υ (g.f l)) ∧
  ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, w901829 R υ (g.d b (υ i))) ∧ ∀ i, w901829 R υ (g.A b i)
def w247625 (W : w128585 D C s K) : Prop := W.k ≤ R ∧ ∃ ζ, w892023 R ζ ∧ ∀ j, (∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) ∧
  ∃ ρ : Option (Fin (C.r 3)) → W.S j, (∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) ∧ w146923 1 R ρ (W.P j) W.𝒬
end
def w007885 : Prop := w817750 fun {T D} o m => ∀ (C : D.v410370) ε R s l (H : w692049.w555103 s.N l) ν 𝒬 E₀, Is o 1 C 3 m → w464112.w900565 C o m ε →
  w943200 R o m → w705984 R s H ν 𝒬 → w439279 D s E₀ → w123946 R (C.ζ 3) → ∃ R' ≤ F R, ∃ N₀ ≤ F R, R ≤ R' ∧ 0 < N₀ ∧ R.factorial ∣ N₀ ∧
    ∃ (W : w128585 D C s (w976467 R')) (ψ : W.F ≃+* T.F), w247625 (F R) W ∧ w445784 o m ε W ψ ∧
    (∀ p (v : w933418.v921748 p), p.Prime → ¬ p ∣ N₀ → ∀ a ∈ w976467 R', v.V.valuation a < 1 → a / p ∈ v.V) ∧
    ∀ G : W.w706838 H N₀ → W.w706838 H N₀, w568236 (G · |>.fin) ∧ w568236 (G · |>.gen) ∧ w568236 (G · |>.w511153) ∧ w568236 (G · |>.w368920) ∧
      w568236 (G · |>.w657628) ∧ w568236 (G · |>.fr) ∧ w568236 (G · |>.w754461) ∧ w568236 (G · |>.hk)
def w236255 : Prop := w167885.w558999 fun {_ C s _} W _ _ N => ∀ R, w247625 R W → W.w298189 N → ∃ 𝒢, W.w369261 N 𝒢 ∧ w176095 C s 𝒢 ∧ ∀ g ∈ 𝒢, w294455 R g

end w399838.C
