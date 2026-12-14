import P.M33622
import P.M83538

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix MvPowerSeries

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p}
section
variable {L : ℕ} (a a' : w933418.w289150 e.w 𝒞 e.s L) {A : Type} [CommRing A]
def w773156 (φ : A →+* A) (G : w427199 e.s.N A) (x : a.R →+* A) (k : w427199 e.s.N A) : Prop :=
  ∃ φ₀, w933418.Lift a φ₀ ∧ w889322 p e.H e.μ ⊤ (e.v157470 a φ₀) φ G x k
def w964814 (I : Ideal A) (x x' : a.R →+* A) (Y : w427199 e.s.N A) : Prop := ∀ φ₀, w568236 e.H (e.v157470 a φ₀) I x x' Y
def w535948 (P : w300491 e) (x : a.R →+* e.W) (h : w427199 e.s.N e.K) (k : w427199 e.s.N e.W) : Prop :=
  ∃ E₀, a.w662836 (e.ι.comp x) P.y E₀ ∧ P.E = e.C (h * k.map e.W.subtype) * E₀
def w758121 (N : ℕ) (κ : w427199 D.n (w119390 p)) (j : e.W →+* A) (x : a.R →+* A) (x'' : a'.R →+* A) (Γ : w427199 e.s.N A) : Prop :=
  ∃ x' Y, w964814 a' (Ideal.span {(p : A)}) x'' x' Y ∧ w760293 e N a a' κ j x x' (Y * Γ)
variable (r : w682062 e.toLoc)
def w854281 (P : w300491 e) (h : w427199 e.s.N e.K) (G : w427199 e.s.N (w413510 1 e.W)) (f : a.R →+* w413510 1 e.W) (k : w427199 e.s.N (w413510 1 e.W)) : Prop :=
  w773156 a r.φ₁ G f k ∧ w535948 a P (constantCoeff.comp f) h (k.map constantCoeff)
def w967104 (N : ℕ) (κ : w427199 D.n (w119390 p)) (f : a.R →+* w413510 1 e.W) (f' : a'.R →+* w413510 1 e.W) (Γ : w427199 e.s.N (w413510 1 e.W)) : Prop :=
  w758121 a a' N κ (r.ι.comp C) (r.ι.comp f) (r.ι.comp f') (Γ.map r.ι)
end
structure w691908 (r : w682062 e.toLoc) (N : ℕ) where
  b : w427199 e.s.N e.K
  h : w427199 e.s.N e.K
  h' : w427199 e.s.N e.K
  G : w427199 e.s.N (w413510 1 e.W)
  G' : w427199 e.s.N (w413510 1 e.W)
  Γ : w427199 e.s.N (w413510 1 e.W)
  ok : w051209 e.toLoc r ⊤ N b h h' G G' Γ
def w196953 (P : w300491 e) (h b : w427199 e.s.N e.K) : Prop := ∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, w925180 e.H e.μ k ∧ w704268 P (h * k) b
variable {r : w682062 e.toLoc} {N : ℕ} (𝔞 : w691908 r N)
def w691908.v155653 {L : ℕ} (a a' : w933418.w289150 e.w 𝒞 e.s L) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (P Q : w300491 e) : Prop :=
  a ∈ e.𝒜 L ∧ a' ∈ e.𝒜 L ∧ P.a ∈ w784683 D p 3 ∧ Q.a ∈ w784683 D p 3 ∧ ∃ f k f' k', constantCoeff.comp f = x ∧ constantCoeff.comp f' = x' ∧
    w854281 a r P 𝔞.h 𝔞.G f k ∧ w854281 a' r Q (e.w539019 𝔞.b N 𝔞.h') (𝔞.G'.map (r.φ₁ ^ N : _ →+* _)) f' k' ∧
    w967104 a a' r N (Q.a * P.a⁻¹) f f' (k'⁻¹ * w684781 r.φ₁ 𝔞.G 𝔞.Γ N * k)
def w691908.w588642 (M : ℕ) (P Q : w300491 e) : Prop := ∃ P' Q' a a' x x', Eq P P' ∧ Eq Q Q' ∧ 𝔞.v155653 (L := 3 * M ^ 2) a a' x x' P' Q'
def w691908.v568754 (P Q : w300491 e) : Prop := w196953 P 𝔞.h 𝔞.b ∧ w196953 Q (e.w539019 𝔞.b N 𝔞.h') 𝔞.b ∧ ∀ M : ℕ, M.Coprime p → 𝔞.w588642 M P Q
variable (r) in
def w744239 (N : ℕ) (P : w300491 e) (h' : w427199 e.s.N e.K) (Q : w300491 e) : Prop := ∃ (𝔞 : w691908 r N) (P₁ Q₁ : w300491 e), w625294 P P₁ ∧ w625294 Q₁ Q ∧
  (∃ h, w704268 Q h 𝔞.b) ∧ e.w660190 h' 𝔞.h' ∧ 𝔞.v568754 P₁ Q₁
def w890798 (Q : ∀ {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D 𝒞 p), w682062 e.toLoc → ℕ → Prop) : Prop :=
  w632955 fun e c => ∀ r, Q e r c

def w931461 : Prop := w632955 fun e _ => w608355 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  w933418.Over c a' η g 1 → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → w682678 e c j x' →
  w760293 e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → w760293 e N a c κ j x x' Γ
def w433442 : Prop := w632955 fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (v017302 e N a a' κ j x x' Γ → v017302 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → v017302 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → v017302 e N a a' κ j x x' Γ) ∧
    (v795985 p β → IsRegular (p : B) → w760293 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → w760293 e N a a' κ j x x' Γ)) ∧
  (w760293 e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), w760293 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (w590302 p A → v017302 e N a a' κ j x x' Γ ∧ w925180 e.H e.μ Γ) ∧ (∀ κ', w929197 L κ κ' → w760293 e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ w784683 D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ w784683 D p 3 →
      w933418.w940399 D D d α → w933418.w940399 D D d α' → w933418.Over a b η g α → w933418.Over a' b' η' g' α' → κ' * w342685 p α = w342685 p α' * κ →
      w760293 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def w594689 : Prop := w632955 fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → w933418.w940399 D D d α →
  w933418.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, w590302 p A → Lift p φ →
    (w773156 a φ G x (k * g.1.map x) ↔ w773156 b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, w544874 p I π → v974137 (Ideal.span {π}) x x' →
    w964814 a I x x' Y → w964814 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def w228005 : Prop := w632955 fun {D _ p _} e _ => (∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α x x₀, w933418.Over a b η g α →
    RingHom.comp x η = e.ι.comp x₀ → ∃ x₁, x = e.ι.comp x₁) ∧
  ∀ (P : w300491 e) h b G₀, w196953 P h b → e.w696482 ⊤ b h G₀ → P.a ∈ w784683 D p 3 → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E,
    a.w662836 x P.y E → ∃ x₀ k, x = e.ι.comp x₀ ∧ w535948 a P x₀ h k ∧ w773156 a e.w836620 G₀ x₀ k
def w531988 : Prop := w890798 fun {_ _ p _} e r _ => w473265 e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, w967104 a a' r N κ f f' (k'⁻¹ * Γ * k) → w938593 p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), w231902 e.H ⊤ l ∧ w925180 e.H e.μ l) →
  r.w875754 ⊤ j Γ → 2 * j ≤ d → ∀ (i : w413510 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, v974137 (Ideal.span {π}) (i.comp f') x' ∧ w964814 a' (Ideal.span {u}) (i.comp f') x' Y ∧
    w760293 e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.w820043 d t ev → ∃ α y, w279396 e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def w362864 : Prop := w890798 fun {D _ p _} e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) (P : w300491 e), w196953 P 𝔞.h 𝔞.b → P.a ∈ w784683 D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.w662836 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.v155653 a a' x x' P Q
def w032172 : Prop := w890798 fun {D _ p _} e r _ => ∀ N (𝔞 : w691908 r N) L, ∀ a a' x x' P Q, 𝔞.v155653 (L := 3 * L) a a' x x' P Q → L.Coprime p →
  (∀ L' d, ∀ b ∈ e.𝒜 (3 * L'), ∀ b' ∈ e.𝒜 (3 * L'), ∀ η g α η' g' α' θ (P' Q' : w300491 e), Nat.Coprime d p → L' * d ^ 2 ∣ L →
    w933418.w940399 D D d α → w933418.w940399 D D d α' → w933418.Over a b η g α → w933418.Over a' b' η' g' α' → P'.a ∈ w784683 D p 3 → Q'.a ∈ w784683 D p 3 →
    P'.y = w933418.v159054 α P.y ∧ P'.a = w342685 p α * P.a * θ ∧ P'.E * w933418.v083616 α = P.E → Q'.y = w933418.v159054 α' Q.y ∧ Q'.a = w342685 p α' * Q.a * θ ∧
    Q'.E * w933418.v083616 α' = Q.E → 𝔞.v155653 b b' (x.comp η) (x'.comp η') P' Q') ∧
  (∀ c ∈ e.𝒜 (3 * L), ∀ η g x'' E, w933418.Over c a' η g 1 → RingHom.comp x'' η = x' → c.w662836 (e.ι.comp x'') Q.y E → 𝔞.v155653 a c x x'' P Q) ∧
  ∀ k ∈ w784683 D p (3 * L), 𝔞.v155653 a a' x x' P (Q.v475459 k)
def w882954 : Prop := w890798 fun {D _ p _} e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) L a a₁ a₂ x x₁ x₂ P Q₁ Q₂, L.Coprime p →
  𝔞.v155653 (L := 3 * L) a a₁ x x₁ P Q₁ → 𝔞.v155653 a a₂ x x₂ P Q₂ → ∃ k ∈ w784683 D p (3 * L), Eq Q₁ (Q₂.v475459 k)
def w167394 : Prop := w890798 fun {D _ p _} e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) (M : ℕ) (P Q : w300491 e), M.Coprime p → w196953 P 𝔞.h 𝔞.b → 𝔞.w588642 M P Q →
  P.a ∈ w784683 D p 3 → Q.a ∈ w784683 D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.w662836 x P.y E → a'.w662836 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.v155653 a a' x₀ x₀' P Q
def w111595 : Prop := w890798 fun e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) (P : w300491 e), w196953 P 𝔞.h 𝔞.b → (∃ Q, 𝔞.v568754 P Q) ∧
  ∀ Q Q', 𝔞.v568754 P Q → 𝔞.v568754 P Q' → Eq Q Q'
def w925875 : Prop := w632955 fun {D _ p _} e _ => w473265 e → w608355 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ w784683 D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, w590302 p B → Lift p ψ →
  v795985 p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  w394300 e a ψ x G → w394300 e a' ψ x' G' → IsUnit (w644965 e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → w135607 e.H e.μ ⊤ Z →
  w925180 e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  w758121 a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → w758121 a a' N κ i x x' Γ
def w230509 : Prop := w890798 fun e r _ => w473265 e → ∀ N (𝔞 𝔟 : w691908 r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.v568754 P Q → 𝔟.v568754 P Q
def w397094 : Prop := w890798 fun e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) P Q P' Q' h h' G₀', 𝔞.v568754 P Q → w625294 P P' → w625294 Q Q' → w196953 P' h 𝔞.b →
  e.w696482 ⊤ 𝔞.b h' G₀' → e.w660190 𝔞.h' h' → w196953 Q' (e.w539019 𝔞.b N h') 𝔞.b → ∃ 𝔟 : w691908 r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.v568754 P' Q'
def w597563 : Prop := w632955 fun e _ => ∀ (P : w300491 e) h b, (w196953 P h b → (∃ G, e.w696482 ⊤ b h G) ∧ (∀ Q, Eq P Q → w196953 Q h b) ∧
    (∀ η ∈ e.w611110, w196953 (P.v475459 η) h b) ∧ ∀ N h' G, e.w696482 ⊤ b h' G → e.w696482 ⊤ b (e.w539019 b N h') (G.map (e.w836620 ^ N : _ →+* _))) ∧
  ∀ h' G, w704268 P h b → e.w660190 h h' → e.w696482 ⊤ b h' G → ∃ Q, w625294 P Q ∧ w196953 Q h' b
def w823943 : Prop := w890798 fun e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) P Q, 𝔞.v568754 P Q → (∀ η ∈ e.w611110, 𝔞.v568754 (P.v475459 η) (Q.v475459 η)) ∧
  ∀ g ∈ w476069.G e.H ⊤ ⊤, ∃ 𝔟 : w691908 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.v568754 (P.v099498 g) (Q.v099498 g)
def w953919 : Prop := w890798 fun e r _ => ∀ N (𝔞 : w691908 r N) P Q P' Q', 𝔞.v568754 P Q → w773707 e.v.σ P P' → w773707 e.v.σ Q Q' →
  ∃ 𝔟 : w691908 r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.v568754 P' Q'
def w511265 : Prop := w890798 fun {_ _ p _} e r c => w473265 e → ∀ N P h b h' Q Λ (Δ : v930162 Λ P) (Δ' : v930162 Λ Q), w704268 P h b → w744239 r N P h' Q →
  e.w698149 Λ e.μ b Δ.h → e.w698149 Λ e.μ b h' → ∃ U U' ev w521630 g, Δ.w662836 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.w662836 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' w521630 g ∧ w737117 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def w365010 : Prop := w476069.w243048 → w460388 → w600981 → w030628 → w513712 → w049651 → w874511 → w597563 → w111595 → w230509 → w397094 → w823943 → w953919 → w511265 → w278467

end w581521.w380013
