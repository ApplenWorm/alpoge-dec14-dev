import P.M85070
import P.M55930
set_option autoImplicit false

noncomputable section
namespace w249175
open Module Filter Matrix
open Fintype (card)
abbrev Q := AlgebraicClosure ℚ
abbrev w036667 := IntermediateField ℚ Q
abbrev w294945 := AbsoluteValue Q ℝ
def w731930 (k R : ℕ) : ℕ := (2 ^ ·)^[20 * k] (R + 65536)
section w395860
variable {ι κ T D : Type}
def ht [Finite ι] (x : ι → Q) : ℝ :=
  sSup {r | ∃ (F : w036667) (_ : NumberField F) (y : ι → F), x = (fun i => (y i : Q)) ∧ r = Height.logHeight y / finrank ℚ F}
def v122109 (x : ι → Q) : Option ι → Q := fun o => o.elim 1 x
def w478944 (x y : ι → Q) : Prop := ∃ c : Q, c ≠ 0 ∧ x = c • y
def w231743 (k : w036667) (x : ι → Q) : Prop := ∀ i, x i ∈ k
def w878349 (k : w036667) (x : ι → Q) : Prop := ∃ y, w231743 k y ∧ w478944 x y
def v558972 (v : w294945) (x : ι → Q) : ℝ := ⨆ i, v (x i)
open Classical in
def wt (v : w294945) (C : ℕ) : ℝ := if IsNonarchimedean v then 1 else C
def w401430 (x : ι → Q) (y : κ → Q) : ι × κ → Q := fun p => x p.1 * y p.2
def v454453 (e : ℕ) (x : ι → Q) : (Fin e → ι) → Q := fun w => ∏ s, x (w s)
abbrev w387038 (e : ℕ) (ι : Type) := (Fin e → ι) → Q
abbrev w403676 (ι : Type) := Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) Q
variable [Fintype ι] [Fintype κ] [AddCommGroup T] [AddCommGroup D]
def v008408 (L : w403676 ι) (x y : ι → Q) : ι × ι → Q := L *ᵥ w401430 (v454453 2 x) (v454453 2 y)
structure v176951 (x : T → ι → Q) (L : w403676 ι) : Prop where
  ne : ∀ a, x a ≠ 0
  add : ∀ a b, w478944 (v008408 L (x a) (x b)) (w401430 (x (a + b)) (x (a - b)))
def v307400 (ξ : D → ι → Q) (L : w403676 ι) : Prop := ∀ a b, v008408 L (ξ a) (ξ b) = w401430 (ξ (a + b)) (ξ (a - b))
omit [AddCommGroup T] in
def v510590 (x : T → ι → Q) (S : Set T) : Set T := {b | ∀ e (p : w387038 e ι), (∀ a ∈ S, p ⬝ᵥ v454453 e (x a) = 0) → p ⬝ᵥ v454453 e (x b) = 0}
def w689164 (S : Set T) (n : ℕ) : Set T := {a | ∃ l : List T, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S ∨ -b ∈ S) ∧ l.sum = a}
def w626589 (h : T → ℝ) (a : T) : ℝ := limUnder atTop fun n : ℕ => h (n • a) / n ^ 2
def w217499 (q : T → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b
def w483981 (h : T → ℝ) : Prop := (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (nhds (w626589 h a))) ∧ w217499 (w626589 h)
omit [AddCommGroup D] in
def w632181 (ξ : D → ι → Q) (H : ℝ) : Prop := ∀ n (a : Fin n → D), ht (fun p : Fin n × ι => ξ (a p.1) p.2) ≤ H
omit [AddCommGroup T] [Fintype ι] in
def w929671 (x : T → ι → Q) (P : MvPolynomial ι Q) : Prop := ∀ a (c : Q), P.eval (c • x a) = 0
omit [AddCommGroup T] [Fintype ι] in
structure w704041 (x : T → ι → Q) : Prop where
  w403806 : ∀ P P', w929671 x (P * P') → w929671 x P ∨ w929671 x P'
  lin : ∀ P, w929671 x P → P.IsHomogeneous 1 → P = 0
  w831843 : ∀ P P' n (c : Fin n → MvPolynomial ι Q), ¬ w929671 x P' → (∀ i, (c i).IsHomogeneous (n - i)) →
    w929671 x (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ w929671 x (P - L * P')
omit [AddCommGroup T] in
def v468098 (β : ℕ) (x : T → ι → Q) : Prop :=
  ∀ y ≠ 0, (∀ p : w387038 β ι, (∀ a, p ⬝ᵥ v454453 β (x a) = 0) → p ⬝ᵥ v454453 β y = 0) → ∃ a, w478944 y (x a)
structure v261831 (k : w036667) (R : ℕ) (ξ : D → ι → Q) : Prop where
  exact : ∃ L, v307400 ξ L
  fin : ∀ a, (Set.range fun n : ℕ => ξ (n • a)).Finite
  w670872 : ∀ (s : Q ≃ₐ[k] Q) (a b : D), ∃ U : D →+ D, ∀ m n : ℤ, s ∘ ξ (m • a + n • b) = ξ (U (m • a + n • b))
  w429416 : ∃ (o : ι) (n : ℕ) (t : Fin n → D), 0 < n ∧ n ≤ R ∧ (∀ a i, ∃ a' ζ, IsOfFinOrder ζ ∧ ξ a i = ζ * ξ a' o) ∧
    ∀ a, ∃ ζ : Fin n → Q, (∀ j, IsOfFinOrder (ζ j)) ∧ ∑ j, ζ j * ξ (a + t j) o = n * ξ a o ∧
      ∀ i ≠ o, ∑ j, ζ j * ξ (a + t j) i = 0
structure w794653 (k : w036667) (R β : ℕ) (x : T → ι → Q) (ξ : D → ι → Q) (τ : D →+ T) : Prop where
  fd : FiniteDimensional ℚ k
  le : card ι + β + 5 ≤ R ∧ 0 < β ∧ 2 ≤ card ι
  inj : ∀ a b, w478944 (x a) (x b) → a = b
  par : ∀ a, w478944 (ξ a) (x (τ a))
  dense : ∀ b, b ∈ v510590 x (Set.range τ)
  ext : ∀ L, v307400 ξ L → v176951 x L
  cut : v468098 β x
  w455305 : w704041 x
  tor : v261831 k R ξ
structure w273579 (k : w036667) {β : ℕ} (x : T → ι → Q) (ξ : D → ι → Q) (L : w403676 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q) : Prop where
  w824653 : ∀ i, w231743 k (L i)
  w625833 : ∀ i, w231743 k (G i)
  exact : ∃ c ∈ k, v307400 ξ (c • L)
  w778835 : v176951 x L
  cut : ∀ y ≠ 0, G *ᵥ v454453 β y = 0 ↔ ∃ a, w478944 y (x a)
omit [Fintype ι] [Fintype κ] in
def co {α α' : Type} (F : Matrix ι α Q) (G : Matrix κ α' Q) : Option ((ι × α) ⊕ (κ × α')) → Q :=
  v122109 (Sum.elim (fun p => F p.1 p.2) fun p => G p.1 p.2)
def w773707 (β : ℕ) (ξ : D → ι → Q) (H : ℝ) : Prop := ∃ (u : (ι → Q) ≃ₗ[Q] ι → Q) (r : ℕ) (F : Matrix ι (Fin 4 → ι) Q)
  (G : Matrix (Fin r) (Fin β → ι) Q), ht (co F G) ≤ H ∧ (∀ y, G *ᵥ v454453 β y = 0 → F *ᵥ v454453 4 y = 0 → y = 0) ∧
    ∀ a, G *ᵥ v454453 β (u (ξ a)) = 0 ∧ F *ᵥ v454453 4 (u (ξ a)) = u (ξ (2 • a))
omit [AddCommGroup T] in
def w767388 (v : w294945) (x : T → ι → Q) (L : w403676 ι) : Prop :=
  (∀ i j, v (L i j) ≤ 1) ∧ ∀ a, v558972 v (x a) ^ 4 ≤ v558972 v (v008408 L (x a) (x a))
omit [Fintype ι] in
def w217070 (v : w294945) (x y : ι → Q) : Prop := ∀ i j, v (x i * y j - x j * y i) < v558972 v x * v558972 v y
def w932892 (H : ℝ) (P : w294945 → Prop) : Prop := ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : w294945, IsNonarchimedean v → v N = 1 → P v
def v376252 {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ := (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det
end w395860
def w944105 (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], w036667 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) → Prop) :
    Prop := ∀ (ι T D : Type) [Fintype ι] [AddCommGroup T] [AddCommGroup D] k R β (x : T → ι → Q) (ξ : D → ι → Q) τ,
  w794653 k R β x ξ τ → P k R β x ξ

def w573538 : Prop := (∀ k k' R R', k ≤ k' → R ≤ R' → w731930 k R ≤ w731930 k' R') ∧ (∀ k R, R + 65536 ≤ w731930 k R) ∧
  (∀ k R x, x ≤ w731930 k R → (x ^ x ^ x ^ x ^ x).factorial ≤ w731930 (k + 1) R) ∧ (∀ k k' R, w731930 k (w731930 k' R) ≤ w731930 (k + k' + 1) R) ∧
  (∀ k ≤ 99, ∀ R, 0 < R → w731930 k R ≤ ack 5 R) ∧ ∀ j R, 5 ≤ j → 2 ≤ R → ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) ∧
    w731930 9 (ack j (w731930 9 R)) ≤ ack (j + 1) R
def v931748 : Prop := ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Q) (y : ι → F),
  ht (i ∘ y) = Height.logHeight y / finrank ℚ F
def w678707 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), 0 ≤ ht x ∧ (∀ x', w478944 x x' → ht x = ht x') ∧
  (∀ s : Q →+* Q, ht (s ∘ x) = ht x) ∧ (x ≠ 0 → y ≠ 0 → ht (w401430 x y) = ht x + ht y) ∧ (∀ e, ht (v454453 e x) = e * ht x) ∧
  ((∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) → ht y ≤ ht x) ∧ ht (v122109 (Sum.elim x y)) ≤ ht (v122109 x) + ht (v122109 y) ∧
  ∀ a : Matrix κ ι Q, ht (a *ᵥ x) ≤ ht (fun p : κ × ι => a p.1 p.2) + ht x + Real.log (card ι)
def w062234 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (x : ι → Q) (y : κ → Q) (z : μ → Q) (Δ : Q) (a b C : ℕ),
  Δ ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < C → (∀ v : w294945, v Δ * v558972 v x ^ a ≤ wt v C * v558972 v y ^ b * v558972 v z) → a * ht x ≤ Real.log C + b * ht y + ht z
def w435401 : Prop := ∀ (ι : Type) [Fintype ι] (k : w036667) (x : ι → Q), FiniteDimensional ℚ k → w231743 k x →
  w932892 (finrank ℚ k * ht (v122109 x)) fun v => ∀ i, v (x i) ≤ 1
def w392073 : Prop := ∀ (ι : Type) [Fintype ι] (R : ℕ) (S : Set (MvPolynomial ι Q)), card ι ≤ R →
  (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ w731930 1 R, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S
def w435170 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (R δ β : ℕ) (F : Matrix κ (Fin δ → ι) Q)
  (G : Matrix μ (Fin β → ι) Q), card ι + δ + β ≤ R → (∀ y, G *ᵥ v454453 β y = 0 → F *ᵥ v454453 δ y = 0 → y = 0) → ∃ Δ ≠ 0,
    (∀ k, w231743 k (co F G) → Δ ∈ k) ∧ ∀ v : w294945, v Δ ≤ wt v (w731930 2 R) * v558972 v (co F G) ^ w731930 2 R ∧ ∀ y ≠ 0, G *ᵥ v454453 β y = 0 →
      v Δ * v558972 v y ^ δ ≤ wt v (w731930 2 R) * v558972 v (co F G) ^ w731930 2 R * v558972 v (F *ᵥ v454453 δ y)
def w013658 : Prop := ∀ (α ι : Type) [Fintype ι] (k : w036667) (r : α → ι → Q), (∀ (s : Q ≃ₐ[k] Q) a, ∃ a', w478944 (s ∘ r a) (r a')) →
  ∃ G : Matrix ι ι Q, (∀ i, w231743 k (G i)) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) ↔ p ∈ Submodule.span Q (Set.range G)) ∧
    ∀ H : ℝ, 0 ≤ H → (∀ a, ht (r a) ≤ H) → ∀ i, ht (v122109 (G i)) ≤ card ι * (H + card ι)
def w864606 : Prop := ∀ (α ι : Type) [Fintype ι] (k : w036667) (R : ℕ) (H : ℝ) (Y : α → ι → Q), FiniteDimensional ℚ k →
  card ι ≤ R → 0 ≤ H → (∀ a, w231743 k (Y a) ∧ ht (v122109 (Y a)) ≤ H) → w932892 (finrank ℚ k * w731930 1 R * (H + 1)) fun v => ∀ i j,
    (∀ a, (∀ l, v (Y a l) ≤ 1) → v (Y a i - Y a j) < 1) → ∀ y ∈ Submodule.span Q (Set.range Y), y ≠ 0 → v (y i - y j) < v558972 v y
def w865545 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : Q →+* ℂ) (S : Set (MvPolynomial (ι ⊕ κ) ℂ)),
  (∀ P ∈ S, ∃ n, P.IsHomogeneous n) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ Sum.inl = 0 ∨ y ∘ Sum.inr = 0 → y = 0) →
    ∃ C : ℝ, ∀ (a : ι → Q) (b : κ → Q) (s t : ℂ), s • (e ∘ a) ≠ 0 →
      (∀ P ∈ S, P.eval (Sum.elim (s • (e ∘ a)) (t • (e ∘ b))) = 0) → |ht a - ht b| ≤ C

def w665054 : Prop := ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
  (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) → w483981 h ∧ ∀ a, |h a + h (-a) - 2 * w626589 h a| ≤ 4 * C
def v675595 : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ), w217499 q → (∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) ∧
  (∀ a b, IsOfFinAddOrder b → q (a + b) = q a) ∧ ∀ S n (t : ℝ), 0 ≤ t → (∀ a ∈ S, q a ≤ t) → ∀ a ∈ w689164 S n, q a ≤ n ^ 2 * t
def w108477 : Prop := ∀ (T : Type) [AddCommGroup T] (U : Submodule Q (T → Q)) (Z S : Set T) (n : ℕ), FiniteDimensional Q U →
  finrank Q U ≤ n → (∀ b, ∃ E ⊆ (U : Set (T → Q)), ∀ a, a + b ∈ Z ↔ ∀ f ∈ E, f a = 0) → w689164 S n ⊆ Z →
    (AddSubgroup.closure S : Set T) ⊆ Z
def w183713 : Prop := ∀ (ι κ T : Type) [Fintype ι] [Fintype κ] [AddCommGroup T] (x : T → ι → Q) (y : T → κ → Q) L L' e e' p S,
  v176951 x L → v176951 y L' → (∀ a ∈ w689164 S ((2 * e + 1) ^ card ι * (2 * e' + 1) ^ card κ), p ⬝ᵥ w401430 (v454453 e (x a)) (v454453 e' (y a)) = 0) →
    ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ w401430 (v454453 e (x a)) (v454453 e' (y a)) = 0
def w214240 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L, v176951 x L →
  (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = v510590 x Γ) ∧
    ∀ k, (∀ i, w231743 k (L i)) → ∀ a b, w878349 k (x a) → w878349 k (x b) → w878349 k (x (a + b)) ∧ w878349 k (x (a - b))
def w973852 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (v : w294945) (n : ℕ) a b, v176951 x L →
  IsNonarchimedean v → w767388 v x L → v n = 1 → n • (a - b) = 0 → w217070 v (x a) (x b) → w478944 (x (a - b)) (x 0)
def w008321 : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B : ℕ), w217499 q → {a | B * q a ≤ 1}.encard ≤ B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B ^ 3 * q a) ∧ ∀ (r t : ℕ) (Γ : AddSubgroup T), Module.rank ℤ Γ ≤ r →
    {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ)
def w883798 : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ), 0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) → ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det
def w672629 : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T), w217499 q → 0 < B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P → 1 ≤ (B * r) ^ r * v376252 q P ∧
    ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * v376252 q P ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}
def w716099 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ S : AddSubgroup E),
  DiscreteTopology Λ → Submodule.span ℝ (Λ : Set E) = ⊤ → Λ ≤ S → IsClosed (S : Set E) → ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U
def w624149 : Prop := ∀ (g : ℕ) (p q b : (Fin g → ℂ) → ℂ), Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b →
  (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q

def v824674 : Prop := w944105 fun {ι _ _} _ _ _ k R β x ξ => ∃ (L : w403676 ι) (G : Matrix (Fin β → ι) _ Q), w273579 k x ξ L G ∧ w878349 k (x 0) ∧
  ∀ H, w632181 ξ H → ht (co L G) ≤ w731930 1 R * (H + 1)
def w625077 (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], w036667 → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) →
    w403676 ι → ℝ → Prop) : Prop := w944105 fun {ι _ _} _ _ _ k R β x ξ =>
  ∀ (L : w403676 ι) (G : Matrix (Fin β → ι) _ Q), w273579 k x ξ L G → P k R β x ξ L (ht (co L G))
def w741569 : Prop := w625077 fun _ R _ x _ _ H => w483981 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ w626589 (ht ∘ x) a + w731930 3 R * (H + 1)
def w681509 : Prop := w625077 fun k R _ x _ L H => w932892 (finrank ℚ k * w731930 3 R * (H + 1)) fun v => w767388 v x L
def Lw (R d B : ℕ) : Prop := ∀ M β r, 1 ≤ M → M + 4 + β ≤ R → ∀ (K : Type) [Field K] [NumberField K] (f : w740347.Y.v974137 K M 4 β r),
  finrank ℚ K ≤ d → f.w704041 → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : w740347.Y.v974137 K M 4 β r') (H : MvPolynomial (Fin (M + 1)) K),
    f.v089376 u g ∧ (∃ e ≤ B, H.IsHomogeneous e) ∧ ¬ f.w929671 (H.map (algebraMap K _)) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.w662836 x → H.eval x ≠ 0 → ∃ B' ≤ B, 1 + g.size ≤ B' * f.v599583 x
def w687506 : Prop := w625077 fun {ι _ _} _ _ _ k R β x ξ _ _ => ∀ d B, finrank ℚ k ≤ d → Lw R d B → ∃ (H : ℝ) (e : ℕ) (p : w387038 e ι),
  w773707 β ξ H ∧ e ≤ B ∧ (∃ a, p ⬝ᵥ v454453 e (x a) ≠ 0) ∧ ∀ a, w878349 k (x a) → p ⬝ᵥ v454453 e (x a) ≠ 0 → 1 + H ≤ d * B * w626589 (ht ∘ x) a
def w601553 : Prop := w858682.v721114 → w944105 fun k R _ x _ =>
  {a | w878349 k (x a) ∧ (ack 8 (R + finrank ℚ k) : ℕ) * w626589 (ht ∘ x) a ≤ 1}.encard ≤ (ack 8 (R + finrank ℚ k) : ℕ)
def w245643 : Prop := w944105 fun _ R β _ ξ => ∀ H, w773707 β ξ H → 0 ≤ H ∧ w632181 ξ (w731930 3 R * (H + 1))
def w335341 : Prop := w944105 fun {_ T _} _ _ _ k R _ x ξ => (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = v510590 x Γ) ∧
  ∀ d B S (t : ℝ), finrank ℚ k ≤ d → Lw R d B → 0 ≤ t → (∀ a ∈ S, w878349 k (x a) ∧ w626589 (ht ∘ x) a ≤ t) →
    (∀ b, b ∈ v510590 x (AddSubgroup.closure S)) → 1 ≤ (B + 2 * d) ^ w731930 4 R * t ∧ w632181 ξ ((B + 2 * d) ^ w731930 4 R * t)
def w523965 : Prop := w944105 fun {ι T _} _ _ _ k R _ x ξ => ∀ (K : w036667) (G : Type) [AddCommGroup G] (ρ : (Q ≃ₐ[K] Q) → G ≃+ G) (ψ : G →+ T)
  (S : Set G) (t H : ℝ), Function.Injective ψ → 0 ≤ t → w632181 ξ H → (∀ a ∈ S, (∀ s, ρ s a = a) ∧ w878349 k (x (ψ a)) ∧ w626589 (ht ∘ x) (ψ a) ≤ t) →
    w932892 (finrank ℚ k ^ 3 * w731930 5 R * (H + t + 1)) fun v => ∀ (s : Q ≃ₐ[K] Q) (n : ℕ) b, (∀ z, v z ≤ 1 → v (s z - z) < 1) → v n = 1 → n • b = 0 →
      b ∈ v510590 (fun a => w401430 (x (ψ (ρ s a))) (s ∘ x (ψ a))) (AddSubgroup.closure S) → ρ s b = b
theorem w114095 (h : w464343.w795810) (R d : ℕ) : Lw R d (ack 7 (R + d)) := fun M β r m l K _ _ f k p =>
  have n := ack_mono_right 7 (Nat.add_le_add l k)
  let ⟨r', u, g, H, a, ⟨e, b, b'⟩, c, c'⟩ := h M 4 β r m (by norm_num) K f p
  ⟨r', u, g, H, a, ⟨e, b.trans n, b'⟩, c, fun x x0 x1 w838305 => ⟨_, n, c' x x0 x1 w838305⟩⟩

end w249175
