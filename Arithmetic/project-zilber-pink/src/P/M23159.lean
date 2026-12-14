import P.M71291

set_option autoImplicit false
noncomputable section
namespace w581521.v132643
open Matrix MvPolynomial w581521.w397618 w581521.w397618.w534253
open w810138 (w478944)
open w933418 (w940399 v159054 w277309 v083616)

structure w272355 where
  Y : Type
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [w225675 : IsIntegrallyClosed H]
  ev : Y → H →ₐ[ℂ] ℂ
  cm : Set Y
  den : ∀ f, (∀ y ∈ cm, ev y f = 0) → f = 0
  n : ℕ
  d : Fin n → Derivation ℂ H H
  G : Type
  [grp : Group G]
  [act : MulAction G Y]
  π : G →* (H ≃ₐ[ℂ] H)
  w151792 : ∀ g f y, ev (g • y) (π g f) = ev y f
  w483388 : ∀ g : G, ∀ y ∈ cm, g • y ∈ cm
  j : G → H
  ch : ∀ g, ∃ A : Matrix (Fin n) (Fin n) H, A.det = j g ∧ ∀ f p, d p (π g f) = ∑ q, A p q * π g (d q f)
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
attribute [instance] w272355.ring w272355.dom w272355.alg w272355.w225675 w272355.grp w272355.act
namespace w272355
variable (a : w272355)
def w387038 (A : Subgroup a.G) (w : ℕ) (f : a.H) : Prop := ∀ g ∈ A, a.j g ^ w * a.π g f = f
def v778588 (f : Fin (a.n + 1) → a.H) : a.H :=
  (Matrix.of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H).det
structure w053045 (Γ : Subgroup a.G) (w : ℕ) {κ : Type} (θ : κ → a.H) : Prop where
  op : Γ ∈ a.Op ∧ 0 < w
  full : ∀ i f, a.w387038 Γ (w * i) f ↔ ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous i ∧ f = aeval θ P
  alg : ∀ y ∈ a.cm, ∀ i l, a.ev y (θ i) / a.ev y (θ l) ∈ w340002
  w619114 : ∀ I, ∃ Q : MvPolynomial κ w340002, Q.IsHomogeneous ((a.n + 1) * w + 1) ∧ a.v778588 (θ ∘ I) ^ w = aeval θ (map (algebraMap w340002 ℂ) Q)
  wz : ∀ y, ∃ I, a.ev y (θ (I 0) * a.v778588 (θ ∘ I)) ≠ 0
def w415338 (k : ℕ) : Prop := (∃ (Γ : _) (w r e : ℕ) (θ : Fin r → a.H), a.w053045 Γ w θ ∧ k = w * (e + 1)) ∧ ∀ A ∈ a.Op,
  (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → a.H), a.w053045 Γ w θ) ∧ ∀ w (f : Option (Fin (a.n + 1)) → a.H), (∀ o, a.w387038 A w (f o)) →
    ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0
structure w794653 (Γ : Subgroup a.G) (w : ℕ) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) : Prop
    extends a.w053045 Γ w θ where
  idx : ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  w603763 : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.w387038 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  model : w810138.F.v827334 Set.univ (fun y i => a.ev y (θ i)) 𝒯
structure w704268 (σ : ℂ ≃+* ℂ) (Γ : ℕ → Subgroup a.G) (ℛ : ℕ → a.Y → a.Y → Prop) : Prop where
  cof : ∀ A ∈ a.Op, ∃ N, 0 < N ∧ Γ N ≤ A
  tot : ∀ N, 0 < N → (∀ y, ∃ y', ℛ N y y') ∧ (∀ y', ∃ y, ℛ N y y') ∧
    ∀ y y', ℛ N y y' → (y ∈ a.cm ↔ y' ∈ a.cm) ∧ ∀ L, L ∣ N → ℛ L y y'
  lin : ∀ N, 0 < N → ∃ (w r : ℕ) (θ : Fin r → a.H) (B : Matrix (Fin r) (Fin r) ℂ), a.w053045 (Γ N) w θ ∧ B.det ≠ 0 ∧
    ∀ y y', ℛ N y y' → w478944 (fun i => σ (a.ev y (θ i))) (B *ᵥ fun i => a.ev y' (θ i))
structure w528174 (T : w534253) where
  pt : ℂˣ × a.Y ≃ T.X
  g : a.G ≃* T.G
  sc : ∀ (s t : ℂˣ) y, s • pt (t, y) = pt (s * t, y)
  act : ∀ γ y, ∃ s : ℂˣ, pt (1, γ • y) = s • g γ • pt (1, y) ∧ s.1 = a.ev (γ • y) (a.j γ) ^ T.k
  op : ∀ A, A ∈ T.Op ↔ A.comap g.toMonoidHom ∈ a.Op
  can : T.w878729 ∧ T.n = a.n
  w499379 : ∀ b, ∃ f, ∀ y, a.ev y f = T.ev (pt (1, y)) b
  w357546 : ∀ A ∈ a.Op, ∀ i f, a.w387038 A (T.k * i) f → ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R),
    (∀ e, T.v593690 i (b e) ∧ ∀ γ ∈ A, T.ρ (g γ) (b e) = b e) ∧ ∀ y, a.ev y f = ∑ e, c e * T.ev (pt (1, y)) (b e)
  w457948 : ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e, a.w794653 Γ w θ 𝒯 → T.k = w * (e + 1) →
    ∃ (m : T.w558391) (ε : m.κ ≃ (Fin (e + 1) → κ)), (∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ) ∧
      (∀ y i, T.ev (pt (1, y)) (m.z i) = ∏ l, a.ev y (θ (ε i l))) ∧ (∀ A ∈ 𝒯, A.card ≤ m.e) ∧
      (∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l) ∧
      ∃ E : Finset w340002, ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.w704268 σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
        (∀ y y', ℛ 1 y y' → w478944 (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.w926396 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
          ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
            ∃ s : ℂˣ, T.w737117 σ Φ A (pt (t, y)) (s • pt (t', y'))
end w272355
def w981201 : Prop := ∀ (a : w272355) (k : ℕ), a.w415338 k → ∃ T : w534253, T.k = k ∧ Nonempty (a.w528174 T)
def w120082 : Prop := ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (f b : (Fin n → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω → AnalyticOnNhd ℂ f Ω →
  AnalyticOnNhd ℂ b Ω → (∃ v ∈ Ω, b v ≠ 0) → (∀ v ∈ Ω, ∃ C : ℝ, ∀ᶠ u in nhds v, ‖f u‖ ≤ C * ‖b u‖) →
    ∃ h, AnalyticOnNhd ℂ h Ω ∧ ∀ v ∈ Ω, f v = b v * h v
def w868753 : Prop := ∀ (D D' : w063846) d α, w940399 D D' d α → ∃ j ∈ D.w414667, j⁻¹ ∈ D.w414667 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ (D = D' → α ≍ (1 : w427199 D.n ℚ) → j = 1) ∧
  (∀ f ∈ D'.w414667, (fun y => f (v159054 α y)) ∈ D.w414667) ∧ (∀ g g', D.v463352 D g → D'.v463352 D' g' → α * g = g' * α → ∀ y ∈ D.X,
    D'.w825404 (v083616 g') (v159054 α y) * j y = j (v159054 g y) * D.w825404 (v083616 g) y) ∧ ∀ (c : v783488.w122178 D) (c' : v783488.w122178 D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ),
      s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.w414667) → ∀ y ∈ D.X, w234091.v778588 c (fun i x => f i (v159054 α x)) y * j y = s * w234091.v778588 c' (f ∘ Fin.cast e) (v159054 α y)
def w415626 : Prop := ∀ (D : w063846) (C : D.v410370) M, 0 < M → 3 ∣ M → ∃ (T : w534253) (o : w057085 T D) (m : T.w558391), Is o 1 C M m ∧
  v568754.w654877 D M (C.θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin (C.r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * C.θ M y (ε i)
def w467242 : Prop := w981201 → w120082 → w868753 → w930257 ∧ w415626

def w329567 : Prop := v169275.w714109 fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.w862183 V A → ∀ h ∈ m.A V ⊤, (∃ x, m.w300491 V x ∧ V.valuation (T.ev x h) = 1) →
  ∀ (l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.v062926 A) →
    (∀ x, m.w300491 V x → m.v542217 w340002 x → V.valuation (T.ev x h) = 1 → ∑ i, a i * T.ev x (f i) ∈ V) → ∀ c ∈ m.χ,
      ∃ (N r : ℕ) (a' : Fin r → V) (b : Fin r → m.B V A), ∀ x,
        T.ev x (m.v454453 c) ^ N * ∑ i, a i * T.ev x (f i) = ∑ i, (a' i).1 * T.ev x (b i).1
def w968467 : Prop := ∀ (T : w534253) (D D' : w063846) (o : w057085 T D) α (C : D'.v410370) M₀ m M w, (∃ d, w940399 D D' d α) → 0 < M₀ → 3 ∣ M₀ → Is o α C M₀ m →
  0 < M → 3 ∣ M → v568754.w654877 D' M (C.θ M) w → ∀ A : Subgroup T.G, (∀ g, g ∈ A ↔ ∃ γ ∈ D'.w499190 M, α * o.mat g = w277309 γ.1 * α) →
    ∃ (b : (Fin T.k → Fin (C.r M)) → T.R) (s : T.X → ℂ),
    (∀ I, T.v593690 w (b I) ∧ b I ∈ T.v062926 A ∧ ∀ x, s x ≠ 0 ∧ T.ev x (b I) = s x * ∏ l, C.θ M (v159054 α (o.pr x)) (I l)) ∧
    ∀ j, ∀ f ∈ T.v062926 A, T.v593690 (w * j) f → ∃ P : MvPolynomial _ w340002, P.IsHomogeneous j ∧ f = aeval b P

end w581521.v132643
