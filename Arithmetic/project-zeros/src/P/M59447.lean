module

public import P.M86898

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w205903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

abbrev Spec (k r : ℕ) : Type := Fin k ⊕ Fin (r - k - 1)

def v585129 (k r : ℕ) : Option (Spec k r ⊕ Unit) → ℕ
  | none => k
  | some (.inr _) => k + 1
  | some (.inl (.inl i)) => i
  | some (.inl (.inr i)) => k + (i + 2)

def w491099 (F : E.w168529) (k j : ℕ) : w131897 → w778835 E.w.D (F.S.N j) :=
  if j < k then F.X.X' j else F.X.X j

abbrev w772727 (F : E.w168529) (k : ℕ) : Type :=
  ((i : Fin k) → w778835 E.w.D (F.S.N i)) × ((i : Fin (F.S.r - k - 1)) → w778835 E.w.D (F.S.N (k + (i + 2))))

def T₀ (F : E.w168529) (k : ℕ) : w131897 → w772727 F k :=
  fun ω => ((fun i => F.X.X' i ω), fun i => F.X.X (k + (i + 2)) ω)

def w340002 (F : E.w168529) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : ℕ := F.S.N (v585129 k F.S.r (some γ))

instance w157716 (F : E.w168529) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : NeZero (w340002 F k γ) := by
  unfold w340002; infer_instance

def w434347 (F : E.w168529) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : w131897 → w778835 E.w.D (w340002 F k γ) :=
  w491099 F k (v585129 k F.S.r (some γ))

def v512875 (F : E.w168529) (k : ℕ) : Option (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun p => F.e (v585129 k F.S.r p.1) p.2

def w380554 (E : w541013 L) (i : ℕ) : ℝ := E.g.β * Real.exp ((((i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)

theorem w606565 (F : E.w168529) {k : ℕ} (hk : k < F.r) (α : Option (Spec k F.S.r ⊕ Unit)) :
    v585129 k F.S.r α ≤ F.r := by
  have hr := F.r_eq
  rcases α with _ | ((i | i) | u)
  · exact hk.le
  · have := i.isLt; simp only [v585129]; omega
  · have := i.isLt; simp only [v585129]; omega
  · simp only [v585129]; omega

theorem w748587 (F : E.w168529) (k : ℕ) : w491099 F k k = F.X.X k := by
  simp [w491099]

theorem w188970 (F : E.w168529) (k : ℕ) : w491099 F (k + 1) k = F.X.X' k := by
  simp [w491099]

theorem w849676 (F : E.w168529) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) :
    w491099 F (k + 1) (v585129 k F.S.r (some γ)) = w491099 F k (v585129 k F.S.r (some γ)) := by
  rcases γ with (i | i) | u
  · have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + 1 := by omega
    simp only [v585129, w491099, h1, h2, if_true]
  · have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
    have h2 : ¬ k + ((i : ℕ) + 2) < k + 1 := by omega
    simp only [v585129, w491099, h1, h2, if_false]
  · have h1 : ¬ k + 1 < k := by omega
    have h2 : ¬ k + 1 < k + 1 := by omega
    simp only [v585129, w491099, h1, h2, if_false]

theorem w198746 (F : E.w168529) (k : ℕ) : w434347 F k (.inr ()) = F.X.X (k + 1) := by
  have h1 : ¬ k + 1 < k := by omega
  simp only [w434347, v585129, w491099, h1, if_false] <;> rfl

theorem w810351 (F : E.w168529) (k : ℕ) (i : Fin k) : w434347 F k (.inl (.inl i)) = F.X.X' i := by
  have h1 : (i : ℕ) < k := i.isLt
  simp only [w434347, v585129, w491099, h1, if_true] <;> rfl

theorem w480525 (F : E.w168529) (k : ℕ) (i : Fin (F.S.r - k - 1)) :
    w434347 F k (.inl (.inr i)) = F.X.X (k + ((i : ℕ) + 2)) := by
  have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
  simp only [w434347, v585129, w491099, h1, if_false] <;> rfl

end w920300.w541013.w346616.w205903

end
