import P.M16327
import P.M55780
import P.M56965

namespace w595962

open w242173.K Matrix w807688 NumberField IntermediateField

def w019135 (g k : ℕ) : ℕ := 16 * k * w100696 g (16 * k)

def w557413 (n : ℕ) (u : w340002) (v : Set w340002) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def w667936 (n : ℕ) {g : ℕ} (y : w529675 (Fin g) 8 → w340002) : Prop :=
  ∀ a b : w529675 (Fin g) 8, w557413 n (y a) (y '' {b' | ∃ t, w561525.up b' = w561525.up b + 2 • t})

def w992508 (n : ℕ) (z : w340002) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (γ : RingAut w340002),
  n < p → w963085 ι 1 γ → γ z = z

def v322236 {g N M s : ℕ} (w : w529675 (Fin g) s → w529675 (Fin g) N → w340002) : Prop := ∃ (e : w340002 →+* ℂ) (Ω : _) (κ : ℂ),
  w421579 Ω ∧ κ ≠ 0 ∧ ∀ l b, v779970 N Ω (v422919 M (w561525.up l)) b = κ * e (w l b)

structure w838412 (g k m : ℕ) where
  classes : Set (w529675 (Fin g) k)
  table : w529675 (Fin g) (16 * k * w019135 g k) → w529675 (Fin g) (16 * k) → w340002
  w071700 : w529675 (Fin g) 8 → w340002
  value : Fin m → w529675 (Fin g) (16 * k * w019135 g k) → w340002
  origin : Fin m → w340002
  w382262 : List ((Fin (w100696 g (16 * k)) → Fin m) → w340002)

namespace w838412
variable {g k m : ℕ} (c : w838412 g k m)

def w779492 (b : w529675 (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (w561525.up b).1 ⬝ᵥ (w561525.up a).2 - (w561525.up b).2 ⬝ᵥ (w561525.up a).1

structure v225906 (K : w870640) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, w561525.up a = 0
  w551539 : v322236 (M := w019135 g k) c.table
  w223354 : Submodule.span w340002 (Set.range c.value) = Submodule.span w340002 ((fun b l => c.table l b) '' {b | c.w779492 b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔ v ∈ Submodule.span w340002 {Q | Q ∈ c.w382262}
  w129731 : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.w382262, ∀ μ, Q μ ∈ K
  zero : ∀ l, w561525.up l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', w561525.up b' = (2 * k) • w561525.up b → c.table l b' = c.w071700 b
  w442916 : w667936 n c.w071700
  w595605 : ∀ l, ∀ a ∈ c.classes, ∀ t, w561525.up l = (4 * w019135 g k) • (w561525.up a + k • t) →
    ∀ i j, w992508 n (c.value i l / c.value j l)

def v721114 (H : ℕ) : Prop := k + m + c.w382262.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.w382262, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def w012522 {K : w870640} (A : w589644 K) : Prop := ∃ ch : w874488 A.X (Fin m), ch.w375031 (0 : w207321 A).v207258 c.origin ∧
  ∀ y : Fin m → w340002, (∃ P : w207321 A, ch.w375031 P.v207258 y) ↔ y ≠ 0 ∧ ∀ Q ∈ c.w382262, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end w838412

def w842928 : Prop := ∀ g k m (c : w838412 g k m) (K : w870640) [NumberField K] n, 2 ≤ n → c.v225906 K n →
  ∃ A : w589644 K, w205631 g n A ∧ c.w012522 A

def w429499 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : w870640) [NumberField K] n (A : w589644 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → w205631 (β n) n A →
    ∃ k m, ∃ c : w838412 (dim A) k m, c.v225906 K n ∧ c.v721114 (H n) ∧ c.w012522 A

def w979083 : Prop := ∀ [Primcodable w340002], w196296 → ∃ R : (w340002 × ℕ) × ℕ × ℕ → List w965667,
  Computable R ∧ ∀ α n g H, (∀ x ∈ R ((α, n), g, H), ∃ k m, ∃ c : w838412 g k m, c.v225906 ℚ⟮α⟯ n ∧
    ∀ A : w589644 ℚ⟮α⟯, c.w012522 A → w807485 x A) ∧ ∀ k m (c : w838412 g k m), c.v225906 ℚ⟮α⟯ n → c.v721114 H →
      ∃ x ∈ R ((α, n), g, H), ∀ A : w589644 ℚ⟮α⟯, c.w012522 A → w807485 x A

def w299474 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (e : w340002 →+* ℂ) g (F : w683817 A e g) Ω k n
  (y : w529675 (Fin g) 8 → w340002), 2 ≤ n → k ≠ 0 → w041200 F.exp.ker Ω k → v760179 e y (w071700 8 Ω) →
  (w205631 g n A ↔ w667936 n y ∧ ∀ (w : w793557 K) (E : v200799 w) (s : v419327 K) (P : w207321 A), n < E.p →
    w963085 E.e 1 s.1 → 4 • P = 0 → s • P = P)

def w908731 : Prop := ∀ (K : w870640) [NumberField K] (e : w340002 →+* ℂ) (g m : ℕ) (f : (Fin g → ℂ) → Fin m → ℂ) Λ,
  w100347 f Λ → (∀ σ : w807688.v050344 (e '' K), (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') →
  ∃ (A : w589644 K) (F : w683817 A e g) (c : w874488 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
    (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, v760179 e y (f z) → ∃ P, w300491.map A e rfl P = F.exp (T z)) ∧
      (∀ (P : w207321 A) y z, w300491.map A e rfl P = F.exp (T z) → (c.w375031 P.v207258 y ↔ v760179 e y (f z))) ∧
      ∀ (P : w207321 A) (y : Fin m → w340002) (s : v419327 K), c.w375031 P.v207258 y →
        (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j)

def w176208 : Prop := ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : v748001 g k C Γ) F, X.v907411 F →
  F ∈ Submodule.span ℂ (Set.range X.v414582)

def w030554 : Prop := ∀ (L : w870640) [NumberField L] (n : ℕ),
  (∀ z ∈ L, w992508 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

def w865754 {g r : ℕ} (b : w529675 (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

noncomputable def w151806 (t : ℕ) (w : List w340002) (i : Fin t) : w340002 := w.getD i 0

structure w495676 [Primcodable w340002] : Prop where
  table : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List w340002) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧ x.1.2.1 ∣ x.1.2.2 ∧
    v322236 (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (w865754 l) []).getD (w865754 b) 0
  w075092 : ComputablePred fun x : ℕ × w340002 × List w340002 => w557413 x.1 x.2.1 {z | z ∈ x.2.2}
  w595605 : ComputablePred fun x : ℕ × w340002 => w992508 x.1 x.2
  w688782 : ComputablePred fun x : w340002 × w340002 => x.2 ∈ ℚ⟮x.1⟯
  span : ComputablePred fun x : ℕ × List w340002 × List (List w340002) =>
    w151806 x.1 x.2.1 ∈ Submodule.span w340002 (w151806 x.1 '' {r | r ∈ x.2.2})
  kernel : ComputablePred fun x : ℕ × List (List w340002) × List (List w340002) => ∀ v : Fin x.1 → w340002,
    (∀ r ∈ x.2.1, v ⬝ᵥ w151806 x.1 r = 0) ↔ v ∈ Submodule.span w340002 (w151806 x.1 '' {r | r ∈ x.2.2})

end w595962
