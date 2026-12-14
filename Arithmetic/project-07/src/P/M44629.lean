module
public import P.M15303

@[expose] public section

noncomputable section
namespace w387988.w530595.v801307
open NumberField Height Real Module Polynomial IntermediateField w439130.V.w618655 w439130.w642147 w387988.w897473

def w756211 (P : ℚ[X][X]) (J : ℝ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J ∧ P.evalEval z.1 z.2 = 0

def w478429 (Q : ℚ[X][X] → Prop) (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (K : Type) [Field K] [Algebra ℚ K]
  (P : ℚ[X][X]) (x y : K) (T : Finset (ℚ × ℚ)), 0 ≤ J → w030724 ℚ K → 1 ≤ w236986 ℚ K → w887255 P x y → w027929 P n →
    P.IsPrimitive → Q P → w756211 P J T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

def w905922 (G : ℕ → ℕ) : Prop := w478429 (fun _ => True) G

def w662390 {k : Type} [Field k] (S : k → Prop) (d n : ℕ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℚ), w868847 S d n A B ∧ w868847 S d n A' B ∧
    (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z.1 ∉ E →
      B.eval (z.1 : k) ≠ 0 ∧ (A'.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)) ^ 2 =
        ∏ a, (A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k) - e a)

def w816580 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (s : K), w030724 ℚ K → ℚ⟮s⟯ = ⊤ → w236986 ℚ K = 0

def w072280 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (n : ℕ) (J : ℝ)
  (T : Finset (ℚ × ℚ)), P.Monic → w887255 P x y → w236986 ℚ K = 1 → w027929 P n → P.evalEval x₀ y₀ = 0 →
    (derivative P).evalEval x₀ y₀ ≠ 0 → w756211 P J T →
      w662390 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def w023300 (G : ℕ → ℕ) : Prop := ∀ (d n : ℕ) (J : ℝ) (T : Finset (ℚ × ℚ)), d ≤ n → 1 ≤ J →
  (∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J) → w662390 (k := AlgebraicClosure ℚ) (fun _ => True) d n T →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), w769429 (G n) (G n * J) F ∧
      w662390 (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def w957346 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → w027929 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0}.encard ≤ (16 * n ^ 3 : ℕ)

def w239489 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (ℚ × ℚ)) (F : Type) [Field F]
  [NumberField F], 1 ≤ J → P.Monic → Irreducible P → w027929 P n → w756211 P J T → w769429 n J F →
    w662390 (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure w836271 : Prop where
  line : w283900 → w816580
  model : w152914 → w910153 → w583915 → w172633 → w816580 → w072280
  w973558 : ∀ G G', Lift G G' → w830581 G → w023300 G'
  common : w957346
  w047426 : w957346 → w994334 → ∀ G G', Lift G G' → w878718 G → w239489 G'
  monic : w072280 → w957346 → ∀ G G', Lift G G' → w174758 G → w023300 G → w239489 G →
    w478429 Monic G'
  w381272 : ∀ G G', Lift G G' → w478429 Monic G → w905922 G'

theorem w836271.w627467 (s : w836271) (w199792 : w283900) (branch : w152914) (w045661 : w910153)
    (w686491 : w583915) (fraction : w172633) (meet : w994334) {G : ℕ → ℕ} (h : w767388 G) (zero : w830581 G)
    (count : w878718 G) (high : w855058 G w174758) : w855058 (w126701^[3] G) w905922 := by
  have up : ∀ i {G'}, (∀ b, w126701^[i + 1] G b ≤ G' b) → Lift (w126701^[i] G) G' := fun i _ hG => v383889.lift (i := 0)
    ⟨h.w812168 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' w126701]; exact hG b⟩
  have u₁ := up 0 (h.w375972 1 0)
  exact fun _ hG => s.w381272 _ _ (up 2 hG) (s.monic (s.model branch w045661 w686491 fraction (s.line w199792))
    s.common _ _ (up 1 (h.w375972 2 0)) (high _ (h.w375972 0 1)) (s.w973558 _ _ u₁ zero)
      (s.w047426 s.common meet _ _ u₁ count))

end w387988.w530595.v801307
