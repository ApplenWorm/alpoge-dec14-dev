import P.M20259
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev v383305 := unitInterval

def w312634 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → v996760 g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def w976268 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → v996760 g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def w109474 : Prop := w468798.w526187 → w976268
def w276613 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  w775528 h S → (∀ (f : C(v383305, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(v383305, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(v383305 × v383305, d → ℂ)) (a c : C(v383305, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(v383305, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def w805170 : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → w615345 P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ w717044 P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def w042696 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), w775528 h S → (w095070 h b o).Finite → w615345 (w095070 h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ w717044 (w095070 h b o) ρ, t ∉ w095070 h b ((1 - s) • o + s • o')) →
  JoinedIn (w628036 S b o Set.univ) (0, q) (0, q') → JoinedIn (w628036 S b o' (w717044 (w095070 h b o) ρ)) (0, q) (0, q')
def w274480 : Prop := w276613 → w805170 → w042696
def w771909 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (w095070 h b o).Finite ∧ (w095070 h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → w953472 h b o
def w028416 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (w095070 h b o).Finite) → w953472 h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, w615345 (w095070 h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ w717044 (w095070 h b o) ρ, t ∉ w095070 h b o'
def w123512 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), w775528 h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → w953472 h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (w628036 S b o Set.univ) (0, q) (0, q') → JoinedIn (w628036 S b o' Set.univ) (0, q) (0, q')
def w425352 : Prop := w468798.w183544 → w771909 → w028416 → w042696 → w123512
def w613543 : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def w614027 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), w775528 h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (w628036 S b (x - b) Set.univ) (1, σ x) (0, q)
def w825130 : Prop := w276613 → w771909 → w614027
def w422311 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)) (b o : d → ℂ), w925139 h S Γ → w539166 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → w953472 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (w628036 S b o Set.univ) (0, q) (0, q')
def w140994 : Prop := w468798.w710860 → w468798.w451262 → w123512 → w613543 → w614027 → w422311

def w883580 : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → w175802 r k a b → w175802 r m a b) ∧ (w175802 r k a b → w175802 r m b c → w175802 r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → w175802 r k a b → w175802 r k b a) ∧ (r a b ↔ w175802 r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → w175802 r k a b → w175802 r' k (f a) (f b)) ∧
  (w175802 (w175802 r k) m a b → w175802 r (m * k) a b)
def w511574 : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → w175802 (w092135 P) k a (a + x * u)
def w616915 : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → w615345 P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ w717044 P ρ → C * Y ^ 2 ≤ k → w175802 (w092135 P) k t 0
def w161625 : Prop := w883580 → w511574 → w616915
def w481345 : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F w385834 : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ w385834, ∃ f ∈ F, w175802 r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w385834 ∧ y ∈ w385834) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | w175802 r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, w175802 r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def w582107 : Prop := w883580 → w481345
def w036620 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)) (b o : d → ℂ), w925139 h S Γ → w539166 S → (w095070 h b o).Finite → (w095070 h b o).Nonempty →
  ∃ σ : ℂ × v996760 g e → ℂ → v996760 g e, let P := w095070 h b o
    let el : ℂ × v996760 g e → w901829 g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × v996760 g e → ℂ × v996760 g e → Prop := fun p q => w092135 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ w628036 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ v393366 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, w468274 γ p.2) (q.1, w468274 γ q.2)) ∧
      ∀ γ ∈ Γ, v393366 (el (p.1, w468274 γ p.2)) ((el p).map (w177209 γ))) ∧
    ∀ A p q, JoinedIn (w628036 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w628036 S b o A ∧ y ∈ w628036 S b o A) p q
def w465956 : Prop := w468798.w153466 → w468798.w710860 → w312634 → w976268 → w036620
def w764888 : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) (b o : d → ℂ) (ρ Y : ℝ), w925139 h S Γ → w539166 S → (w095070 h b o).Finite →
  (w095070 h b o).Nonempty → w615345 (w095070 h b o) ρ → 1 ≤ Y → ((w095070 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  w080832 Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (w628036 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : w901829 g) (k : ℕ), a.v014755 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | w175802 v393366 k a (a.map (w177209 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', w175802 v393366 k a a' ∧ a'.β a'.c = w177209 γ q.1
def w877252 : Prop := w468798.w153466 → w468798.w451262 → w883580 → w042696 → w616915 → w481345 → w036620 → w764888
end w810138.w527224
