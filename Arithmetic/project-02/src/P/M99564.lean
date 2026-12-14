import P.M38850
import P.M63603

noncomputable section

namespace w439130.w893729

open Module w902588 NumberField w848704 v010040
open scoped Classical

abbrev v190655 (g J : ℕ) : Type := Fin (dim g 2 + 1) × (Fin (dim g 2) → Fin (J + 1)) × Fin (J + 2)

namespace v190655

variable {g J : ℕ} (κ : v190655 g J)

def ν : ℕ := κ.1

def m (j : ℕ) : ℕ := if h : j < dim g 2 then κ.2.1 ⟨j, h⟩ + 1 else 1

def α : ℝ := (κ.2.2 : ℕ) / (J + 1)

def z : ℝ := κ.α ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ)

def w159855 : ℝ := (2 * g - 2) * (1 - κ.α) + 3 * κ.z

theorem w458584 : κ.ν ≤ dim g 2 := Nat.le_of_lt_succ κ.1.2

theorem v654092 (j : ℕ) : 0 < κ.m j := by unfold m; split_ifs <;> omega

theorem w206267 (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold m; split_ifs with h
  exacts [(κ.2.1 ⟨j, h⟩).2, by omega]

theorem w078998 : 0 ≤ κ.α := by unfold α; positivity

theorem w228776 : κ.α ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ κ.2.2.2)

theorem w672183 : 0 ≤ κ.z := by unfold z; positivity

end v190655

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r g : ℕ} (b : Fin s → k)
  (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k)

def w024438 (J : ℕ) (u : Fin r → Fin s → k) (y : ℝ) : Prop := ∃ (κ : v190655 g J) (θ : ℝ), 0 ≤ θ ∧
  v692232 v X b n₀ n₁ G q κ.ν u 0 θ ∧ w739545 v X n₀ n₁ G q κ.ν κ.m 0 ∧
    (2 * g - 2) * (max θ (v798554 v b u 1 - κ.α * v918804 v q) + v798554 v b u r - v798554 v b u 1) + 3 * κ.z * v918804 v q ≤ y

structure w262278 (ν : ℕ) (m : ℕ → ℕ) : Prop where
  wr : ∀ i i' l, w067722 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) (fun j => if j < ν then v q ^ m j else 1)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, w067722 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1))
    (fun j => if ν ≤ i ∧ j < ν then v q else 1) (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

variable {F K : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n : ℕ} (C : w209440 F K n)

def w972721 (g n₀ n₁ N₀ J m : ℕ) (X : Frame w687479 K) {s : ℕ} (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K) {r : ℕ}
    (u : Fin r → Fin s → w687479) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span w687479 (.range f) = X.R m 0 → ∃ Z : Finset w687479, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E w687479] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue w687479 ℝ → ℝ), (∀ a ∈ Z, w231743 E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ v673867 n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → w877358 w687479 K, (∀ j, (Q j).v494659 0 X.x) →
    Real.exp (l v) * w881399 v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * v798554 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * v798554 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : w687479) = 1 ∧ ∃ ν : Fin g,
    w024438 (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) J u (y (T.fin v))) →
    T.v333875 l ≤ m * (m - 1) / 2 * T.v333875 y + finrank ℚ E * (A + ε * h)

def w132768 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K] (C : w209440 F K n), w236986 w687479 K = g →
    ∃ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      v721114 C g n₀ n₁ N₀ X b e A₀ ∧ w303889 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → w687479), w678714 p b u → ∀ ε > 0,
        w972721 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + A J m s n' p ε)

section

variable [NumberField F] (X : Frame w687479 K) (g : ℕ) (l : FinitePlace F) (ν : ℕ)

def w236742 (G : ∀ w, Fin (dim g w) → K) : Prop := ∃ T : Finset (Set K),
  (∀ w ≥ 2, Submodule.span w687479 (.range (G w)) = X.R w 0 ∧ ∀ j, C.v542217 F (G w j)) ∧
  ∀ v : AbsoluteValue w687479 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → w687479) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, w070328 V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, w070328 V v → ∃ θ, θ ≠ 0 ∧ w483372 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.v542217 F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap w687479 K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → w483372 X V.nonunits 2 (G 2 j))

theorem w633503 : w163250 C X g l ν ↔ ∃ G, w236742 C X g l ν G := Iff.rfl

def w308266 (m : ℕ → ℕ) : Prop := ∃ G, w236742 C X g l ν G ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
  ∀ (q : F) (v : AbsoluteValue w687479 ℝ), v010040.w652623 v l → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
    w262278 v X n₀ n₁ G (up q) ν m

def w179684 (J : ℕ) (y : ℝ) : Prop := 2 * g - 2 ≤ y ∨ ∃ κ : v190655 g J, w308266 C X g l κ.ν κ.m ∧ κ.w159855 ≤ y

end

def w633787 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K]
    (C : w209440 F K n), finrank ℚ F ≤ d → w236986 w687479 K = g → ∃ (Y : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V : ℝ),
      w566199 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ w303889 Y b g ((N₀ + 1) ^ 2) V ∧ w066914 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          w231743 F ≤ w231743 E → (∀ l, w179684 C Y g l J (R l)) →
          LinearIndependent w687479 f → Submodule.span w687479 (.range f) = Y.R m 0 → v468383 C Y m f γ γ' →
            w907786 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * v558972 l) + (2 * g - 2 + ε) * v341924 F) / finrank ℚ F + ε * C.H) + A)

end w439130.w893729
