import P.M73631
import P.M91580
import P.M57200
import P.M55112
import P.M96394

set_option autoImplicit false
noncomputable section
namespace w581521.w234091
open Matrix Complex MvPolynomial w581521.w063846
open w810138 (w478944)
open w810138.F (w357546 w373349)
open w581521.v783488 (w122178)

structure w494702 (D : w063846) where
  w180751 : D.w704268
  wf : ∀ σ y y' u, w180751 σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ w217210 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      w217210 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, w180751 (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.w499190 3, y' = v089970 γ y ∧ ∀ N, 0 < N → w217210 N (u N) γ.1
  inv : ∀ σ y y' u, w180751 σ y y' u → ∃ u', w180751 σ.symm y' y u' ∧ ∀ N, 0 < N → w217210 N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', w180751 σ y y' u → w180751 σ' y' y'' u' → w180751 (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → w180751 σ y y' u → ∀ x ∈ D.X, ∃ x' v, w180751 σ x x' v ∧ w217210 M (v M) (u M)
section
variable {D D' E : w063846} {n n' : ℕ}
def w964141 (C : D.v410370) : w494702 D := ⟨C.w180751, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def w494702.w202300 (T : w494702 D) (σ : ℂ ≃+* ℂ) (u : ℕ → w427199 D.n ℤ) (N : ℕ) (x x' : w295602 D.n ℝ) : Prop :=
  ∃ v, T.w180751 σ x x' v ∧ w217210 N (v N) (u N)
def w494702.w730679 (T : w494702 D) (σ : ℂ ≃+* ℂ) (u : ℕ → w427199 D.n ℤ) (B S : Set (w295602 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.w202300 σ u N x x'
def w056596 (D : w063846) (M : ℕ) (W : Set (w295602 D.n ℝ)) : Prop := w810138.F.v556251 D.X D.w414667 W ∧ w059429 (D.w499190 M) W = W
def w129986 (T : w494702 D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.w180751 σ y y' u → ∀ W, w056596 D M W → w056596 D M (w373349 (T.w202300 σ u M) W)
structure w696482 (D : w063846) (u u' : ℕ → w427199 D.n ℤ) : Prop where
  w555095 : ∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N') ∧ w217210 N (u' N) (u' N')
  w059037 : ∀ N, 0 < N → ∀ a, w217210 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    w217210 N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → w217210 N (u' N * u N) 1 ∧ w217210 N (u N * u' N) 1
def w528174 (u : ℕ → w427199 n ℤ) (a a' : w295602 n ℚ) : Prop := ∃ (d : ℕ) (A A' : w295602 n ℤ), 0 < d ∧ w684624 A = (d : ℚ) • a ∧
  w684624 A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def w693517 (u : ℕ → w427199 n ℤ) (u₁ : ℕ → w427199 n' ℤ) (U : w508236 n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, w684624 a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def v027078 (D : w063846) {R : Type} [CommRing R] (a b : w295602 D.n R) : R := a ⬝ᵥ w825663 D.L R *ᵥ b
def w776185 (D : w063846) (y : w295602 D.n ℝ) (a : w295602 D.n ℚ) : Prop := ad D.L ℝ y *ᵥ w729349 a = 0
def w949582 (D D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def w287700 (D D' : w063846) (U : w508236 D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : w295602 D.n ℝ) (y₁ : w295602 D'.n ℝ) : Prop :=
  D.v970510 U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ w729349 (α *ᵥ x) = w343542 α *ᵥ (ad D.L ℝ y *ᵥ w729349 x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def v780494 {R : Type} (x : w295602 D.n R) (x' : w295602 D'.n R) : w295602 E.n R := Sum.elim x x' ∘ e.symm
def w283160 {R : Type} [Zero R] (A : w427199 D.n R) (B : w427199 D'.n R) : w427199 E.n R := reindex e e (fromBlocks A 0 0 B)
def w028215 : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (v780494 e x x') = w283160 e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', v780494 e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = v780494 e D.y₀ D'.y₀
def w970258 (T : w494702 D) (T' : w494702 D') (P : w494702 E) : Prop := ∀ σ z z' w, P.w180751 σ z z' w ↔ ∃ x y u x' y' u',
  T.w180751 σ x y u ∧ T'.w180751 σ x' y' u' ∧ z = v780494 e x x' ∧ z' = v780494 e y y' ∧ ∀ N, 0 < N → w217210 N (w N) (w283160 e (u N) (u' N))
def w228768 {κ κ' : Type} (θ : w295602 D.n ℝ → κ → ℂ) (θ' : w295602 D'.n ℝ → κ' → ℂ) (z : w295602 E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def w265480 (U : w508236 D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : w508236 E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = v780494 e x (α *ᵥ x)
def Pair (T : w494702 D) (T' : w494702 D') : Prop :=
  ∃ (E : w063846) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : w494702 E), w028215 e ∧ w970258 e T T' P ∧ w129986 P
end

def w931733 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : w063846) u u', w696482 D u u' → ∀ U U', v743419 u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', v743419 u V V' → v743419 u (U ⊓ V) (U' ⊓ V') ∧ v743419 u (U ⊔ V) (U' ⊔ V')) ∧ v743419 u (D.w107538 U) (D.w107538 U') ∧
  v743419 u' (D.w481399 U') (D.w481399 U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → v743419 u' U' U ∧
    ∀ N v N', D.v547096 U N v → D.v699124 U' N' → ∃ v', D.v547096 U' N v' ∧ ∀ M, 0 < M → w217210 M (u M * v) (v' * u M))
def w692049 : Prop := ∀ (D : w063846) u u', w696482 D u u' → (∀ a a', w528174 u a a' → w528174 u' a' a ∧ (∀ c : ℚ, w528174 u (c • a) (c • a')) ∧
    (∀ b b', w528174 u b b' → w528174 u (a + b) (a' + b') ∧ w528174 u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ v027078 D a b = v027078 D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', v743419 u U U' → a ∈ U → a' ∈ U') ∧ w502244 u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = w684624 A → ∃ A', a' = w684624 A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : w508236 D.n, (∀ a ∈ U, ∃ a' ∈ U', w528174 u a a') → v743419 u U U') ∧
  (∀ a B, w502244 u u (ad D.L ℚ a) B → ∃ a', w528174 u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), w502244 u u α β → w502244 u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def w971240 : Prop := ∀ (D D' : w063846) u u' v v' α, w696482 D u u' → w696482 D' v v' →
  (∀ β, w502244 u v α β → β.rank = α.rank ∧ (w949582 D D' α → w949582 D D' β)) ∧ ∀ U U' β, w693517 u v U α β → v743419 u U U' →
    (v743419 u' U' U → v743419 v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ v743419 v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, w528174 u a a ∧ ∃ b, w528174 v (α *ᵥ a) b) →
      ∃ β₁, w502244 u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def v132643 : Prop := ∀ (D : w063846) (T : w494702 D) σ y y' u, T.w180751 σ y y' u → (∃ u', w696482 D u u' ∧ T.w180751 σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.w202300 σ u N x x' ↔ T.w202300 σ.symm u' N x' x) ∧
  (∀ γ ∈ D.w499190 3, ∀ y'' u'', T.w180751 σ (v089970 γ y) y'' u'' → ∃ β ∈ D.w499190 3, y'' = v089970 β y' ∧
    ∀ N, 0 < N → w217210 N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.w499190 3, T.w180751 σ y (v089970 γ y') (fun N => γ.1 * u N) ∧ T.w180751 σ (v089970 γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.w202300 σ u M x x' → (∀ N, N ∣ M → T.w202300 σ u N x x') ∧
    ∀ z z', T.w202300 σ u M z z' → (z ∈ w059429 (D.w499190 M) {x} ↔ z' ∈ w059429 (D.w499190 M) {x'})

def w756489 : Prop := w911354 fun D M _ _ θ => ∀ (T : w494702 D) σ y y' u, w129986 T → T.w180751 σ y y' u → ∀ W, w810138.F.v556251 D.X (w357546 θ) W →
  w810138.F.v556251 D.X (w357546 θ) (w373349 (T.w202300 σ u M) W) ∧ (∀ x x', T.w202300 σ u M x x' → (x ∈ W ↔ x' ∈ w373349 (T.w202300 σ u M) W)) ∧
    (w810138.F.w989219 D.X (w357546 θ) W → w810138.F.w989219 D.X (w357546 θ) (w373349 (T.w202300 σ u M) W)) ∧
    w810138.F.v043199 D.X (w357546 θ) (w373349 (T.w202300 σ u M) W) = w810138.F.v043199 D.X (w357546 θ) W
def v739701 : Prop := ∀ (D : w063846) (C : D.v410370), w129986 (w964141 C)
def w790561 : Prop := ∀ (D : w063846) (T : w494702 D) σ x' x u U y B, w129986 T → T.w180751 σ x' x u → D.w496948 U y → x' ∈ B → B ⊆ D.X → D.w346320 B →
  (∀ b ∈ B, ∃ z ∈ w059429 (D.w499190 3) (D.v460018 U y), T.w202300 σ u 3 b z) →
    ∃ γ ∈ D.w499190 3, x ∈ v089970 γ '' D.v460018 U y ∧ T.w730679 σ u B (v089970 γ '' D.v460018 U y)
def w998768 : Prop := ∀ (D : w063846) (T : w494702 D) σ x' x u U U' B, T.w180751 σ x' x u → D.v970510 U x → D.v893965 (D.v460018 U x) x →
  x' ∈ B → T.w730679 σ u B (D.v460018 U x) → D.v970510 U' x' → D.v858877 B U' → v743419 u U' U
def w930921 : Prop := ∀ (D : w063846) (T : w494702 D) σ y' y u₀ U y₀, w129986 T → T.w180751 σ y' y u₀ → D.v970510 U y₀ → ∃ U' x' x u,
  D.v970510 U' x' ∧ D.v893965 (D.v460018 U y₀) x ∧ T.w180751 σ x' x u ∧ v743419 u U' U ∧
    w373349 (flip (T.w202300 σ u₀ 3)) (w059429 (D.w499190 3) (D.v460018 U y₀)) ⊆ w059429 (D.w499190 3) (D.v460018 U' x')
def w825489 : Prop := ∀ (D : w063846) (T : w494702 D) σ y y' u U, w129986 T → T.w180751 σ y y' u → D.v970510 U y → ∃ U', D.v970510 U' y' ∧
  v743419 u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.w457948 U' y' = D.w457948 U y ∧
    ∀ x ∈ D.v460018 U y, ∃ x' ∈ D.v460018 U' y', ∃ v, T.w180751 σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.w499190 3,
      v089970 γ '' D.v460018 U' y' = D.v460018 U' y' ∧ w217210 N (v N) (γ.1 * u N)

def v499387 : Prop := ∀ D D' : w063846, ∃ (E : w063846) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), w028215 e
def w335149 (P : ∀ D D' E : w063846, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, w028215 e → P D D' E e
def w689893 : Prop := w335149 fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.w499190 M ↔ ∃ a ∈ D.w499190 M, ∃ b ∈ D'.w499190 M, γ.1 = w283160 e a.1 b.1)) ∧
  (∀ (a : w473129 D.n) (b : w473129 D'.n), ∃ γ : w473129 E.n, γ.1 = w283160 e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (v780494 e x x') = v780494 e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.w825404 (w283160 e g g') (v780494 e x x') = D.w825404 g x * D'.w825404 g' x'
def w508730 : Prop := w335149 fun D D' E e => ∀ (T : w494702 D) (T' : w494702 D'), ∃ P : w494702 E, w970258 e T T' P
def w232284 : Prop := w335149 fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯
  (θ' : w295602 D'.n ℝ → κ' → ℂ) w942810, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' w942810 → ∀ W, w056596 E M W ↔ w810138.F.v556251 E.X (w357546 (w228768 e θ θ')) W
def w516496 : Prop := ∀ (D D' : w063846) (C : D.v410370) (C' : D'.v410370), Pair (w964141 C) (w964141 C')
def w903891 : Prop := ∀ (D : w063846) U y, D.w496948 U y → ∀ x, x ∈ D.v460018 U y ↔ ∃ Y ∈ w398963 U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def w244553 : Prop := ∀ (D D' : w063846) U α y y₁, w287700 D D' U α y y₁ → ∀ x ∈ D.v460018 U y, y₁ + w343542 α *ᵥ (x - y) ∈ D'.X
def w628073 : Prop := w335149 fun D D' E e => (∀ U α, ∃ G, w265480 e U α G) ∧
  (∀ G : w508236 E.n, (∀ x', v780494 e 0 x' ∈ G → x' = 0) → ∃ U α, w265480 e U α G) ∧ ∀ U α G, w265480 e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', v780494 e x x' ∈ w398963 G ↔ x ∈ w398963 U ∧ x' = w343542 α *ᵥ x) ∧
    ∀ y y₁, E.v970510 G (v780494 e y y₁) ↔ w287700 D D' U α y y₁
def w293095 : Prop := ∀ (D D' : w063846) (T : w494702 D) (T' : w494702 D') σ U α y y' u y₁ w206125 v, Pair T T' → w287700 D D' U α y y₁ →
  T.w180751 σ y y' u → T'.w180751 σ y₁ w206125 v → ∃ U' β, w287700 D D' U' β y' w206125 ∧ v743419 u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ w693517 u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.v460018 U y, ∃ x' ∈ D.v460018 U' y',
      T.w202300 σ u N x x' ∧ T'.w202300 σ v N (y₁ + w343542 α *ᵥ (x - y)) (w206125 + w343542 β *ᵥ (x' - y'))
def w792789 : Prop := ∀ D : w063846, (∃ U, IsCompl U (D.w481399 U) ∧ (∀ a, a ∈ D.w481399 U ↔ ∀ x ∈ D.X, w776185 D x a) ∧
    ∀ y ∈ D.X, D.v970510 U y ∧ y ∈ w398963 U ∧ ∀ V, D.v970510 V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.w481399 (D.v804134 y) ↔ w776185 D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ v027078 D z z → z = 0) ∧ ∀ U, D.w107538 U = U → ∀ a ∈ w398963 U, ∀ z ∈ w398963 (D.w481399 U), v027078 D a z = 0
def w294633 : Prop := ∀ (D D' : w063846) β, D.v463352 D' β → (w343542 β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.w499190 M', ∃ γ' ∈ D'.w499190 M, w430843 γ' * β = β * w430843 γ
def w369767 {D D' : w063846} (T : w494702 D) (T' : w494702 D') (σ : ℂ ≃+* ℂ) (u : ℕ → w427199 D.n ℤ) (v : ℕ → w427199 D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.w202300 σ u M' x x' → T'.w202300 σ v M (w343542 α *ᵥ x) (w343542 β *ᵥ x')
def w678707 : Prop := ∀ (D D' : w063846) (T : w494702 D) (T' : w494702 D') σ α y y' y'' u v, Pair T T' → D.v463352 D' α → T.w180751 σ y y' u →
  T'.w180751 σ (w343542 α *ᵥ y) y'' v → ∃ β, D.v463352 D' β ∧ w502244 u v α β ∧ y'' = w343542 β *ᵥ y' ∧ w369767 T T' σ u v α β

def w540499 : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def w538196 : Prop := ∀ (D : w063846), ∀ y ∈ D.X, ∀ a, w776185 D y a → ∃ (α : w427199 D.n ℚ) (Q : Polynomial ℚ), D.v463352 D α ∧ w343542 α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def w424230 : Prop := ∀ (D : w063846) (T : w494702 D) σ y y' u a, Pair T T → T.w180751 σ y y' u → w776185 D y a → ∃ a', w776185 D y' a' ∧ w528174 u a a'
def v778588 {D : w063846} (c : w122178 D) (f : Fin (c.N + 1) → w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def w023450 : Prop := w911354 fun D _ κ _ θ => ∀ c : w122178 D, ∀ y ∈ D.X, c.N = D.w457948 ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, v778588 c (fun i x => θ x (I i)) y ≠ 0
def w563233 : Prop := ∀ (D : w063846) (C : D.v410370) (c : w122178 D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → w295602 D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.w180751 σ y y' u → (∀ i, D.w387038 M w (F i) ∧ D.w387038 M w (F' i)) →
  (∀ x x', C.w202300 σ u M x x' → w478944 (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (v778588 c (F ∘ I) y) * v778588 c (F' ∘ J) y' = σ (v778588 c (F ∘ J) y) * v778588 c (F' ∘ I) y'
def SL : Prop := ∀ (D : w063846) α, D.v463352 D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.w387038 M k f →
    D.w387038 M' k fun x => f (w343542 α *ᵥ x) / D.w825404 (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : w122178 D, ∀ y ∈ D.X,
  D.w825404 (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (w343542 α *ᵥ c.pt v)) (c.cd y) ∧ (w343542 α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (w343542 α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def w856818 : Prop := ∀ (D : w063846) (C : D.v410370) σ α β y y' u, D.v463352 D α → D.v463352 D β → w343542 α *ᵥ y = y → w343542 β *ᵥ y' = y' →
  C.w180751 σ y y' u → w369767 (w964141 C) (w964141 C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def w220669 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u a a', C.w180751 σ y y' u → w776185 D y a → w528174 u a a' →
  σ (I * (v027078 D y (w729349 a) : ℝ)) = I * (v027078 D y' (w729349 a') : ℝ)
def w280799 : Prop := v132643 → K → w692049 → w792789 → w516496 → w424230 → w220669 → F.w600746
def w887087 : Prop := F.w311857 → F.w973823 → F.w814132 → F.w753698 → F.w406020 → F.w171972 → v132643 → K → v739701 → w825489 → F.w600746 → w573373
def w145489 : Prop := F.w814132 → v132643 → K → w692049 → w971240 → w792789 → w244553 → w516496 → w293095 → w424230 → w220669 → w365847
def w465279 : Prop := w931733 → v132643 → w692049 → w792789 → w516496 → w424230 → w700457
def w706953 : Prop := ∀ (D : w063846) (C : D.v410370) σ y u U, C.w180751 σ y y u → D.v970510 U y → v743419 u U U
def w001289 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u, C.w180751 σ y y' u → ∀ z : w427199 D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → w217210 N (u N * z) (z * u N)
def w988841 : Prop := w810138.F.w410957 → w810138.F.w513889 → F.w249175 → F.w753698 → F.w997614 → F.w406020 → F.w298796 → F.w321718 → v568754.w444342 → w883958 → w655437 → w573373 → w701412
def w356848 : Prop := w335149 fun D D' E e => ∀ (C : D.v410370) (C' : D'.v410370) M U α G y y₁, 0 < M → 3 ∣ M → w287700 D D' U α y y₁ →
  w265480 e U α G → w810138.F.w989219 E.X (w357546 (w228768 e (C.θ M) (C'.θ M))) (w059429 (E.w499190 M) (E.v460018 G (v780494 e y y₁))) ∧ (D.w296332 y → D'.w296332 y₁ →
    w810138.F.w174506 (w228768 e (C.θ M) (C'.θ M)) w810138.F.w340002 (w059429 (E.w499190 M) (E.v460018 G (v780494 e y y₁))))

def w591806 {n : ℕ} (U : w508236 n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}
def w568142 (D : w063846) (U V : w508236 D.n) : w508236 D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def w290982 (D : w063846) (U : w508236 D.n) (t : w295602 D.n ℤ) (y : w295602 D.n ℝ) : Prop := w684624 t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ w684624 t = 0 → w776185 D y a
def w453409 : Prop := ∀ D : w063846, ∃ t : w295602 D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -v027078 D (w729349 (w684624 t)) x
def v999912 : Prop := ∀ (D : w063846) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -v027078 D (w729349 (w684624 t)) x) → D.w496948 U y → D.v547096 U N v →
  ∃ y₁ ∈ D.v460018 U y, w290982 D U (v *ᵥ t) y₁
def w481345 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ U X, w591806 U X → (∀ y, D.w496948 U y → ∃ N ≤ (X + 2) ^ c, D.v699124 U N) ∧
  ∀ V, w591806 V X → w591806 (U ⊓ V) ((X + 2) ^ c) ∧ w591806 (w568142 D U V) ((X + 2) ^ c)
def w175482 : Prop := ∀ (D : w063846) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : w427199 D.n ℤ) (ν : ℝ), D.v035323 P c x → D.v035323 P' c x' →
  (w810138.w163463 A)ᵀ * D.w569409 x' = D.w569409 x * w810138.w163463 B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def w074002 : Prop := ∀ (D : w063846) (C : D.v410370) σ y u U t y₁, C.w180751 σ y y u → D.v970510 U y → y₁ ∈ D.v460018 U y → w290982 D U t y₁ →
  ∃ t' x v, x ∈ D.v460018 U y ∧ C.w180751 σ y₁ x v ∧ w290982 D U t' x ∧ v027078 D t' t' = v027078 D t t
def w561525 : Prop := ∀ (D : w063846) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.v035323 P c y → D.v970510 U y → D.v699124 U X →
  ∃ S : Finset (w295602 D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.v460018 U y, ∀ γ ∈ D.w499190 3, w290982 D U t x → |v027078 D t t| ≤ Y →
    D.v035323 P' c (v089970 γ x) → v089970 γ x ∈ S
def w276988 : Prop := ∀ (D : w063846) (C : D.v410370) k y, C.w231743 k y → (∀ γ ∈ D.w499190 3, C.w231743 k (v089970 γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.w180751 σ y y u) ∧ ∀ x (S : Finset (w295602 D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.w180751 σ x x' v) →
      ∃ k₁, C.w231743 k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def v206540 : Prop := ∀ D : w063846, (∀ U t y x, D.v970510 U y → U ≤ D.v804134 y → U ≠ ⊥ → x ∈ D.v460018 U y → w290982 D U t x → D.v804134 x < D.v804134 y) ∧
  ∀ y ∈ D.X, (∃ N, D.w632472 y N) ∧ ∀ N, D.w632472 y N → (∀ γ ∈ D.w499190 3, D.w632472 (v089970 γ y) N) ∧
    ∃ U, D.w668408 U y ∧ D.w457948 U y = D.sd y ∧ D.v699124 U N
def w811975 : Prop := ∀ D : w063846, ∃ k : ℕ, ∀ U y x X N₁, D.w496948 U y → U ≤ D.v804134 y → x ∈ D.v460018 U y → D.v699124 U X → D.w632472 x N₁ →
  ∃ N, D.w632472 y N ∧ N ≤ (X + N₁ + 2) ^ k
def w270490 : Prop := w883958 → w112019 → F.w249175 → F.w997614 → v132643 → w453409 → v999912 → w074002 → w561525 → w276988 → v206540 → w811975 → ∀ S, w927362 S
def w056016 : Prop := w810138.w645496.w206792 → F.w321718 → v206540 → w213610

def w568521 {g : ℕ} (D : w063846) (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ) (π : w810138.w300491 g → w295602 D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, w810138.w238469 A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = w684624 b) ↔ ∃ B, ρ a = w810138.v886128 B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (w810138.w499241 g) D.X ∧
  ∀ τ ∈ w810138.w499241 g, w810138.w040329 τ = (2 : ℝ) • ∑ i, π τ i • w810138.toR (ρ (Pi.single i 1))
def w159674 (P : ∀ (g : ℕ) (D : w063846), (w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ) → (w810138.w300491 g → w295602 D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, w568521 D ρ π → P g D ρ π
def w833556 : Prop := ∀ g, ∃ (D : w063846) (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ), ∃ π, w568521 D ρ π
def w416950 : Prop := w159674 fun g D ρ _ => ∀ γ, w323984 D.L D.y₀ γ → ∃ β : w810138.w467740 g, ∀ a, ρ (w430843 γ *ᵥ a) * w810138.v886128 β.1 = w810138.v886128 β.1 * ρ a
def w799837 {g : ℕ} {D : w063846} (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ) (π : w810138.w300491 g → w295602 D.n ℝ) (T : w494702 D) : Prop := ∀ σ x x' u,
  T.w180751 σ x x' u ↔ w217210 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : w810138.w467740 g, w810138.w180751 σ τ τ' v ∧ x = π τ ∧ x' = π (w810138.v089970 β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, w810138.v886128 A = ρ (w684624 a) → w810138.v886128 B = ρ (w684624 (u N *ᵥ a)) → w810138.w217070 N (β.1 * v N * A) (B * (β.1 * v N))
def w334258 : Prop := w159674 fun _ D ρ π => ∃ T : w494702 D, w799837 ρ π T ∧ ∀ σ τ τ' v, w810138.w180751 σ τ τ' v → w810138.w217070 3 (v 3) 1 →
  ∃ u, T.w180751 σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, w810138.v886128 A = ρ (w684624 a) → w810138.v886128 B = ρ (w684624 (u N *ᵥ a)) →
    w810138.w217070 N (v N * A) (B * v N)
structure w817237 (D : w063846) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) : Prop where
  w357546 : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.w387038 M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, w478944 (θ y) (θ y') → y' ∈ w059429 (D.w499190 M) {y}
  w729444 : ∀ y, D.w676963 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  w749805 : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ w059429 (D.w499190 M') K
def w166946 : Prop := ∀ (D : w063846) M M' k (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ), w817237 D M M' k θ →
  ∀ W, w056596 D M W → w810138.F.v556251 D.X (w357546 θ) W
def v959244 : Prop := w335149 fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : w295602 D.n ℝ → κ → ℂ)
  (θ' : w295602 D'.n ℝ → κ' → ℂ), w817237 D M M' k θ → w817237 D' M M' k' θ' → w817237 E M M' (k * k')
    (w228768 e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def w164613 : Prop := w159674 fun _ D ρ π => ∀ T, w799837 ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : w295602 D.n ℝ → Fin r → ℂ),
  w817237 D M M' k θ ∧ ∀ σ y y' u, T.w180751 σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.w202300 σ u M' x x' → w478944 (fun i => σ (θ x i)) (A *ᵥ θ x')
def w418758 : Prop := w159674 fun _ _ ρ π => ∀ T, w799837 ρ π T → ∀ (D : w063846) (C : D.v410370), Pair (w964141 C) T
def w439917 : Prop := v132643 → K → w971240 → w293095 → w833556 → w334258 → w418758 → w183055
end w581521.w234091
