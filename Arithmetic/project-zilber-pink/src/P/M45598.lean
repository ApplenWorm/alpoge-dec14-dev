import P.M32103
import P.M99344

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 w555103)
open Lie (v298013)

section
variable (p : ℕ) {n l m : ℕ} (H : w555103 n l) (μ : Fin l → ℤ) (Λ : w476069.v574918 l) {A R : Type} [CommRing A] [CommRing R]
def w231902 (g : w427199 n A) : Prop := v298013 H.L g ∧ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def w925180 (g : w427199 n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → g i j = 0
def w237790 (A : Type) [CommRing A] : w427199 n A := diagonal fun i => (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat
def w102026 (G : w427199 n A) : Prop := ∃ g, w231902 H Λ g ∧ G = w237790 p H μ A * g
def w697109 (φ : A →+* A) (G G' c : w427199 n A) : Prop := G' * c = c.map φ * G
def w644965 (G : w427199 n A) : A := (G.submatrix (fun i : {i // H.wt i ⬝ᵥ μ = 1} => i.1) fun i => i.1).det
def w135607 (X : w295602 n A) : Prop := ∀ i, X i ≠ 0 → H.wt i ⬝ᵥ μ = -1 ∧ H.wt i ∈ Λ
def ex (X : w295602 n A) : w427199 n A := 1 + ad H.L A X + Ring.inverse (2 : A) • ad H.L A X ^ 2
def v974137 (I : Ideal A) (x x' : R →+* A) : Prop := ∀ f, x' f - x f ∈ I
def w590302 (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (Ideal.span {(p : A)}) A
def Lift (φ : A →+* A) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : A)}
def w544874 (I : Ideal A) (π : A) : Prop := IsRegular (p : A) ∧ IsRegular π ∧ IsAdicComplete I A ∧ (p : A) ∈ I ∧ π ∈ I ∧
  ∃ q : ℕ → A, (∀ j, (j + 1).factorial • q j = π ^ j) ∧ (∀ j, q (j + 1) ∈ I) ∧ ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ I ^ k
structure w151962 (n m : ℕ) (R : Type) [CommRing R] where
  t : Fin m → R
  d : Fin m → Derivation ℤ R R
  A : Fin m → w295602 n R
  φ : R →+* R
  G : w427199 n R
variable (a : w151962 n m R)
structure w151962.v364617 : Prop where
  pad : w590302 p R ∧ Lift p a.φ
  w368920 : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (τ : Fin m → B),
    (∀ i, τ i - x (a.t i) ∈ I) → ∃! x', v974137 I x x' ∧ ∀ i, x' (a.t i) = τ i
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  w642268 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
  w076561 : ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (Matrix.of fun i j => a.A i (e j).1).det
  flat : ∀ i, a.G.map (a.d i) + a.G * ad H.L R (a.A i) =
    ad H.L R (∑ j, a.d i (a.φ (a.t j)) • fun c => a.φ (a.A j c)) * a.G
  wn : w102026 p H μ Λ a.G
def w324956 : List (Fin m) → w427199 n R
  | [] => 1
  | i :: s => (w324956 s).map (a.d i) + w324956 s * ad H.L R (a.A i)
def w568236 (I : Ideal A) (x x' : R →+* A) (Y : w427199 n A) : Prop := v974137 I x x' ∧ ∃ q : (Fin m → ℕ) → A,
  (∀ J, (∏ i, (J i).factorial) • q J = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i) ∧ ∀ k, ∀ᶠ N in Filter.atTop,
    w476069.w095252 (I ^ k) Y (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      q J • (w324956 H a ((List.finRange m).flatMap fun i => List.replicate (J i) i)).map x)
def w664428 (φ : A →+* A) (x : R →+* A) (G : w427199 n A) : Prop :=
  ∃ Y, w568236 H a (Ideal.span {(p : A)}) (x.comp a.φ) (φ.comp x) Y ∧ G = Y * a.G.map x
end
def w280016 (Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop) : Prop :=
  w476069.v783589 fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c

instance (q : Nat.Primes) : Fact q.1.Prime := ⟨q.2⟩
abbrev w119390 (p : ℕ) := ∀ q : {q : Nat.Primes // q.1 ≠ p}, ℚ_[q.1.1]
structure w681938 where
  s : w933418.v088177
  l : ℕ
  H : w555103 s.N l
  μ : Fin l → ℤ
  hH : w476069.Std H ∧ H.L = s.L ∧ ∀ a, H.wt a ⬝ᵥ μ + 1 = (s.w a : ℕ)
structure Loc (p : ℕ) extends w681938 where
  v : w793557 p
  cp : w293723.w686899 v
  w : w933418.v921748 p
  w285451 : ∀ x, x ∈ w.V ↔ v.ν x ≤ 1
  K : Subfield ℂ
  σ : K ≃+* K
  hK : (∀ x, (σ x : ℂ) = v.σ x) ∧ ∀ x, x ∈ K ↔ ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}, v.ν (x - b) < ε
  ϖ : Kˣ
  hϖ : ϖ.1 = p
section
variable {p : ℕ} (e : Loc p)
def Loc.W : ValuationSubring e.K := e.w.V.comap e.K.subtype
def Loc.ι : e.W →+* e.w.V := (e.K.subtype.comp e.W.subtype).codRestrict e.w.V fun a => a.2
def Loc.w836620 : e.W →+* e.W := (e.σ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
  (e.w285451 _).2 (((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1).trans_le ((e.w285451 _).1 a.2))
def Loc.w698149 (Λ : w476069.v574918 e.l) (μ' : Fin e.l → ℤ) (b h : w427199 e.s.N e.K) : Prop := h ∈ w476069.G e.H Λ ⊤ ∧
  w293723.w875043 e.H Λ e.W.toSubring e.ϖ μ' (h⁻¹ * b * h.map e.σ)
def Loc.w539019 (b : w427199 e.s.N e.K) : ℕ → w427199 e.s.N e.K → w427199 e.s.N e.K
  | 0, h => h
  | N + 1, h => b * (Loc.w539019 b N h).map e.σ
def Loc.w117227 (N : ℕ) (g : w427199 e.s.N e.K) : Prop := ∀ i j, (p : e.K) ^ N * g i j ∈ e.W
def Loc.w660190 (h h' : w427199 e.s.N e.K) : Prop := ∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, h' = h * k
end
structure w837581 (D : w063846) (C : D.v410370) extends w681938 where
  r : ℕ
  N₀ : ℕ
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (w933418.w132440 C s K₁ N₀)
  𝔱 : w508236 D.n
  w641148 : w933418.w524132 D D.y₀ 𝔱
  w672876 : r.Prime ∧ 0 < N₀ ∧ 3 * r ∣ N₀ ∧ w933418.w176095 C s 𝒢
  l₀ : ℕ
  H₀ : w555103 D.n l₀
  P₀ : w427199 D.n ℂ
  w763651 : w476069.Std H₀ ∧ IsUnit P₀ ∧ (∀ i j, IsAlgebraic ℚ (P₀ i j)) ∧ (∀ x, P₀ * ad H₀.L ℂ x = ad D.L ℂ (P₀ *ᵥ x) * P₀) ∧
    ∀ x, w476069.w111766 H₀ x → P₀ *ᵥ x ∈ Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ)))
structure w579524 (D : w063846) (C : D.v410370) (p : ℕ) [Fact p.Prime] extends Loc p, w837581 D C where
  δ : w427199 D.n ℚ
  𝒜 : ∀ M, Set (w933418.w289150 w C s M)
  Φ : ∀ {M} (a : w933418.w289150 w C s M), (a.R →+* a.R) → w427199 s.N a.R
  fix : ¬ p ∣ N₀ ∧ (∀ a ∈ K₁, v.σ a = a) ∧ ∀ i j, v.σ (P₀ i j) = P₀ i j
  w883369 : w933418.w396890 w C r 3 D.y₀ 𝔱 δ
  w369873 : w933418.w241921 w C s H 𝒜 Φ 𝒢 r 3 D.y₀ 𝔱 δ
  w236842 : ∀ d α y, w933418.w940399 D D d α → w933418.w605271 w C y → w933418.w605271 w C (w933418.v159054 α y)
  cm : ∀ y ∈ D.X, D.sd y = 0 → w933418.w605271 w C y
  w080042 : ¬ r ∣ 3
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p)
abbrev w387038 := Matrix (Fin e.s.N) (Fin D.n) ℂ
def w579524.v157470 {M : ℕ} (a : w933418.w289150 e.w C e.s M) (φ : a.R →+* a.R) : w151962 e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, e.Φ a φ⟩
def w342685 {n : ℕ} (p : ℕ) (α : w427199 n ℚ) : w427199 n (w119390 p) := α.map fun x _ => (x : ℚ_[_])
def w929197 {n : ℕ} (M : ℕ) (a b : w427199 n (w119390 p)) : Prop := ∀ i j q, ‖(a - b) i j q‖ ≤ ‖(M : ℚ_[q.1.1])‖
def w977758 {n : ℕ} (u : ℕ → w427199 n ℤ) (a : w427199 n (w119390 p)) : Prop := ∀ M, 0 < M → M.Coprime p → w929197 M (w342685 p (w933418.w277309 (u M))) a
variable (D p) in
def w234091 : Set (w427199 D.n (w119390 p)) := {a | ∃ d α k, w933418.w940399 D D d α ∧ a = w342685 p α * k ∧
  ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.w499190 3, w929197 M (w342685 p (w430843 γ)) k}
variable (D p) in
def w784683 (M : ℕ) : Set (w427199 D.n (w119390 p)) := {k | k ∈ w234091 D p ∧ w929197 M k 1 ∧ w929197 1 k⁻¹ 0}
def w579524.w611110 : Set (w427199 D.n (w119390 p)) := {a | ∃ d α, ∃ k ∈ w784683 D p 3, w933418.w940399 D D d α ∧ a = w342685 p α * k ∧
  ∀ c ∈ e.𝒜 3, ∀ x y E, c.w662836 x y E → ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E * w933418.v083616 α = g * E}
structure w300491 where
  y : w295602 D.n ℝ
  a : w427199 D.n (w119390 p)
  E : w387038 e
variable {e}
def w300491.v364617 (P : w300491 e) : Prop := w933418.w605271 e.w C P.y ∧ P.a ∈ w234091 D p
def w300491.v475459 (P : w300491 e) (η : w427199 D.n (w119390 p)) : w300491 e := ⟨P.y, P.a * η, P.E⟩
def w300491.v099498 (g : w427199 e.s.N e.K) (P : w300491 e) : w300491 e := ⟨P.y, P.a, g.map e.K.subtype * P.E⟩
def w737117 (d : ℕ) (P Q : w300491 e) : Prop := ∃ α, w933418.w940399 D D d α ∧ Q.y = w933418.v159054 α P.y ∧ Q.a = w342685 p α * P.a ∧ Q.E * w933418.v083616 α = P.E
def Eq (P Q : w300491 e) : Prop := ∃ d, d.Coprime p ∧ w737117 d P Q
def w588642 (P : w300491 e) (c : w933418.w289150 e.w C e.s 3) (x : c.R →+* e.w.V) (h : w427199 e.s.N ℂ) : Prop := c ∈ e.𝒜 3 ∧ P.v364617 ∧
  ∃ Q, Eq P Q ∧ Q.a ∈ w784683 D p 3 ∧ ∃ E₀, c.w662836 x Q.y E₀ ∧ Q.E = h * E₀
def v035323 (P Q : w300491 e) : Prop := ∃ P' Q', Eq P P' ∧ Eq Q Q' ∧ P'.a ∈ w784683 D p 3 ∧ ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.w499190 3,
  w933418.w467740 e.w C (3 * M) 0 (v089970 γ P'.y) Q'.y ∧ w929197 (3 * M) (w342685 p (w430843 γ) * P'.a) Q'.a
def w625294 (P Q : w300491 e) : Prop := v035323 P Q ∧ ∃ c x x' h φ, ∃ (π : e.w.V) (Y : w427199 e.s.N e.w.V), w588642 P c x (h * Y.map e.w.V.subtype) ∧
  w588642 Q c x' h ∧ e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹ ∧ w568236 e.H (e.v157470 c φ) (Ideal.span {π}) x x' Y
def w704268 (P : w300491 e) (h b : w427199 e.s.N e.K) : Prop := h ∈ w476069.G e.H ⊤ ⊤ ∧ ∃ (c : w933418.w289150 e.w C e.s 3) (x : c.R →+* e.W),
  w588642 P c (e.ι.comp x) (h.map e.K.subtype) ∧ ∃ φ G, w933418.Lift c φ ∧ w664428 p e.H (e.v157470 c φ) e.w836620 x G ∧
    b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
structure v930162 (Λ : w476069.v574918 e.l) (P : w300491 e) where
  m : ℕ
  a : w151962 e.s.N m (MvPowerSeries (Fin m) e.W)
  ok : a.v364617 p e.H e.μ Λ ∧ (∀ i, a.t i = .X i ∧ a.φ (.X i) = .X i ^ p) ∧ ∀ x, a.φ (.C x) = .C (e.w836620 x)
  c : w933418.w289150 e.w C e.s 3
  F : c.R →+* MvPowerSeries (Fin m) e.W
  k : w427199 e.s.N (MvPowerSeries (Fin m) e.W)
  iso : v298013 e.H.L k ∧ w925180 e.H e.μ k ∧ ∃ φ G, w933418.Lift c φ ∧ w664428 p e.H (e.v157470 c φ) a.φ F G ∧ w697109 a.φ G a.G k
  h : w427199 e.s.N e.K
  w332229 : h ∈ w476069.G e.H Λ ⊤ ∧ ∃ P₀, w625294 P P₀ ∧ w588642 P₀ c (e.ι.comp (MvPowerSeries.constantCoeff.comp F))
    (h.map e.K.subtype * k.map fun f => ((MvPowerSeries.constantCoeff f : e.W) : e.K).1)
def v930162.w662836 {Λ : w476069.v574918 e.l} {P : w300491 e} (Δ : v930162 Λ P) (ρ : ℝ) (U : w300491 e) (ev : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V)
    (g : w427199 e.s.N ℂ) : Prop := v035323 P U ∧ (∀ x, ev (.C x) = e.ι x) ∧ (∀ i, e.v.ν (ev (.X i)).1 ≤ ρ) ∧ ρ < 1 ∧
  g ∈ w476069.G e.H Λ ⊤ ∧ w588642 U Δ.c (ev.comp Δ.F) (g * Δ.k.map fun f => (ev f).1)
def w773707 (τ : ℂ ≃+* ℂ) (P Q : w300491 e) : Prop := ∃ c x x' h, w588642 P c x h ∧ w588642 Q c x' (h.map τ) ∧ (∀ f, (x' f : ℂ) = τ (x f)) ∧
  ∃ y' u u' E, C.w180751 τ P.y y' u ∧ w977758 u u' ∧ Eq ⟨y', u' * P.a, E⟩ Q
variable (e)
structure w702952 (c : ℕ) (Y : ℕ → w300491 e → w427199 e.s.N e.K → w300491 e → Prop) : Prop where
  ex : ∀ N P h b h', w704268 P h b → e.w698149 ⊤ e.μ b h' → e.w117227 N (h⁻¹ * h') → ∃ Q, Y N P h' Q
  mk' : ∀ N P h b h' Q, w704268 P h b → Y N P h' Q → ∃ h'', w704268 Q h'' b ∧ e.w660190 (e.w539019 b N h') h''
  uniq : ∀ N P P' h' h'' Q Q', Y N P h' Q → Y N P' h'' Q' → w625294 P P' → e.w660190 h' h'' → w625294 Q Q'
  hk : ∀ N P h' Q, ∀ η ∈ e.w611110, Y N P h' Q → Y N (P.v475459 η) h' (Q.v475459 η)
  fr : ∀ N P h' Q, ∀ g ∈ w476069.G e.H ⊤ ⊤, Y N P h' Q → Y N (P.v099498 g) (g * h') (Q.v099498 g)
  w391106 : ∀ N P h' Q P' Q', Y N P h' Q → w773707 e.v.σ P P' → w773707 e.v.σ Q Q' → Y N P' (h'.map e.σ) Q'
  w756910 : ∀ N P h b h' Q Λ (Δ : v930162 Λ P) (Δ' : v930162 Λ Q), w704268 P h b → Y N P h' Q → e.w698149 Λ e.μ b Δ.h → e.w698149 Λ e.μ b h' →
    ∃ U U' ev w521630 g, Δ.w662836 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧ Δ'.w662836 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' w521630 g ∧
      w737117 (p ^ (2 * N)) U U' ∧ ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def w632955 (Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop) : Prop :=
  ∀ (D : w063846) (C : D.v410370) (g : w837581 D C), Top.w976102 D → ∃ c, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D C p), e.tow837581 = g → c < p → Q e c
def w278467 : Prop := w632955 fun e c => ∃ Y, w702952 e c Y

end w581521.w380013
