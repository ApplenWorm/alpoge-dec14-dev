import P.M53115
import P.M90662

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Height Module Real w439130.V.w618655 w374723 v746865

abbrev w877358 (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace w877358
variable {F : Type} [Field F] [NumberField F]

def norm : w877358 F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def w370835 : w877358 F → ℝ
  | .inl _ => 0
  | .inr v => log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : w877358 F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

open Classical in
def w625083 {ι : Type} (w : w877358 F) (u : ι → F) : ℝ := if ∃ i, w.norm (u i) ≠ 1 then w.w370835 else 0
end w877358

def v038148 (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

structure w267866 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def w267866.val {K F : Type} [Field K] [Field F] (z : w267866 K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

section
variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]

def w741585 (v : E → ℝ) (T : Set E) : Prop := ∀ a ∈ IntermediateField.adjoin F T, ∃ b : F, v a = v (algebraMap F E b)

def w280338 [NumberField E] (v : FinitePlace E) (c : ℝ) : Prop :=
  ∃ a ≠ (0 : F), v (algebraMap F E a) < 1 ∧ c ≤ w877358.w370835 (.inr v) + log (v (algebraMap F E a))
end

namespace w523590
variable {n : ℕ} (X : w523590 n) {E : Type} [Field E] (z : w267866 X.K E)

def w597018 (e : ℕ) : Prop := ∀ f, w854558 e X.τ f → f ∈ z.A
def w012146 (s : ℕ) (u : Fin n → X.K) : Prop := (∀ l, w854558 s X.τ (u l)) ∧ w927390 X.D u ≠ 0
def Over (F : Type) [Field F] [Algebra F E] (s : ℕ) : Prop := n ≤ s ∧ (∀ l, z.val (X.τ l) ∈ (algebraMap F E).range) ∧
  ∃ (r : ℕ) (w : Fin r → X.K), X.w889322 s w ∧ gen w = ⊤ ∧ IntermediateField.adjoin F (Set.range (z.val ∘ w)) = ⊤

variable [NumberField E]

def v319926 : ℝ := logHeight (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E)
def v535315 (w : w877358 E) (u : Fin n → X.K) : ℝ := log (w.norm (z.val (w927390 X.D u))) - w.w625083 (z.val ∘ u)
def w045661 (w : w877358 E) (m : ℕ) (b : X.K) : ℝ := log⁺ (w.norm (z.val b)) + 2 * m * ∑ l, log⁺ (w.norm (z.val (X.τ l)))
def w588642 (P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop) (val : X.K → E) (w : w877358 E) (s m : ℕ) (b : X.K) : Prop :=
  b ≠ 0 ∧ w854558 s X.τ b ∧ ∃ (r : ℕ) (t : Fin r → X.K), X.w889322 s t ∧ (∀ j, w.norm (val (t j)) ≤ 1) ∧ P t m b
def w419391 (F : Type) [Field F] [Algebra F E] (v : FinitePlace E) (s m : ℕ) (b : X.K) : Prop :=
  ∃ (Y : w523590 n) (ι : Y.K →+* X.K) (r : ℕ) (w : Fin r → Y.K) (b' : Y.K), ι ∘ Y.τ = X.τ ∧ Y.w889322 s w ∧ gen w = ⊤ ∧
    w741585 F v (Set.range (z.val ∘ ι ∘ w)) ∧ ι b' = b ∧ Y.w588642 Y.w455119 (z.val ∘ ι) (.inr v) s m b'
end w523590

def w110534 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : w877358 F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : w877358 F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.w370835 ∧
    (w.bound N ≠ 1 → w.w370835 ≤ log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : w877358 F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : w877358 F, log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : w877358 F, log (w.bound N) = 2 * finrank ℚ F * log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : w877358 F, log (⨆ i, w.norm (x i))

def v476997 : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E),
  (∃ ϖ ≠ (0 : E), v ϖ < 1 ∧ log (v ϖ) = -w877358.w370835 (.inr v) ∧ ∀ x, v x < 1 → v x ≤ v ϖ) ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F E], ∃ (w : FinitePlace F) (k : ℕ), 0 < k ∧ v ∈ v834982 E {w} ∧
    ∀ x, v (algebraMap F E x) = w x ^ k

def w091326 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (v : FinitePlace E)
  (T : Set E) (θ : E) (P : Polynomial E), w741585 F v T → P.Monic →
  (∀ i, P.coeff i ∈ IntermediateField.adjoin F T ∧ v (P.coeff i) ≤ 1) → P.eval θ = 0 → v (P.derivative.eval θ) = 1 →
    w741585 F v (insert θ T)

def w279984 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (S : Set (FinitePlace F)) (N : ℕ), S.Finite → 0 < N → ∃ c : FinitePlace E → ℝ, c.support.Finite ∧
    (∀ v, (v ∈ v834982 E S ∨ v (N : E) ≠ 1 → c v = w877358.w370835 (.inr v)) ∧ (w741585 F v Set.univ → 0 ≤ c v) ∧
      ∀ c', w280338 F v c' → c' ≤ c v) ∧
    ∑ᶠ v, c v + log |(discr E : ℝ)| ≤
      finrank F E * (w563039 S + log |(discr F : ℝ)|) + finrank ℚ E * (log N + log (finrank F E))

variable (G : ℕ → ℕ)

def w641364 : Prop := ∀ (s n r : ℕ) (X : w523590 n) (x : Fin (r + 1) → X.K), x 0 = 1 → (∀ b, x b ≠ 0) → gen x = ⊤ →
  (∀ l, ∃ b, x b = X.τ l) → X.w889322 s x → ∀ (E : Type) [Field E] [NumberField E] (z : w267866 X.K E),
  X.w597018 z (G (s + finrank ℚ E)) → w536890 (G (s + finrank ℚ E)) (z.val ∘ X.τ) ∨ ∀ ℓ : w877358 E → ℝ,
    ℓ.support.Finite → (∀ w, ∃ u, X.w012146 s u ∧ ℓ w ≤ X.v535315 z w u + log (w.bound (v038148 s))) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ x) + (log |(discr E : ℝ)| + G (s + finrank ℚ E))

def w438819 : Prop := ∀ (s n m : ℕ) (X : w523590 n) (b : X.K) (E : Type) [Field E] [NumberField E] (z : w267866 X.K E)
  (w : w877358 E), w678714 s X.τ → m ≤ s → X.w597018 z (G s) →
  (X.w588642 X.w611105 z.val w s m b → ∃ u, X.w012146 (G s) u ∧
    log (w.norm (z.val b)) ≤ m * (X.v535315 z w u + w.w370835) + log (w.bound (v038148 (G s)))) ∧
  (X.w588642 X.w455119 z.val w s m b → ∃ u, X.w012146 (G s) u ∧
    log (w.norm (z.val b)) ≤ m * X.v535315 z w u + log (w.bound (v038148 (G s))) + X.w045661 z w m b / (s + 1))

def w189488 : Prop := ∀ (s n : ℕ) (X : w523590 n) (E : Type) [Field E] (z : w267866 X.K E), n ≤ s → X.w597018 z (G s) →
  ¬ w536890 s (z.val ∘ X.τ) ∧ (∀ x ≠ (0 : X.K), w854558 s X.τ x → z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → X.K), (∀ i, w854558 s X.τ (w i)) →
    (∀ p : MvPolynomial ι ℤ, z.val (aeval w p) = aeval (z.val ∘ w) p ∧
      (v992012 s p → aeval (z.val ∘ w) p = 0 → aeval w p = 0)) ∧
    (Fintype.card ι ≤ s → ∀ x ∈ gen w, w854558 s X.τ x → z.val x ∈ Subfield.closure (Set.range (z.val ∘ w)))

def w618751 : Prop := ∀ (s n : ℕ) (X : w523590 n) (E : Type) [Field E] [NumberField E] (z : w267866 X.K E), n ≤ s →
  X.w597018 z (G s) → ∃ c : w877358 E → ℝ, c.support.Finite ∧ ∑ᶠ w, c w ≤ G s * (finrank ℚ E + X.v319926 z) ∧
    ∀ w, 0 ≤ c w ∧ ∀ x, w854558 s X.τ x → log (w.norm (z.val x)) ≤ c w

def w615578 : Prop := ∀ (s n : ℕ) (X : w523590 n) (E : Type) [Field E] [NumberField E] (z : w267866 X.K E) (v : FinitePlace E)
  (u : Fin n → X.K) (x : X.K), w678714 s X.τ → X.w597018 z (G s) → v ((G s).factorial : E) = 1 → X.w012146 s u →
  (∀ l, v (z.val (u l)) = 1) → w854558 s X.τ x → 1 < v (z.val x) → ∃ u' c, X.w012146 (G s) u' ∧ c ∈ gen u ∧
    w854558 (G s) X.τ c ∧ w927390 X.D u = c * w927390 X.D u' ∧ v (z.val c) < 1

def w423311 : Prop := ∀ (s n : ℕ) (X : w523590 n) (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E]
  (z : w267866 X.K E) (v : FinitePlace E), X.Over z F s → X.w597018 z (G s) →
  (∀ x, w854558 (G s) X.τ x → v (z.val x) ≤ 1) → w741585 F v Set.univ

def w438641 : Prop := ∀ (s n m : ℕ) (X : w523590 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : w267866 X.K E) (v : FinitePlace E), n ≤ s → m ≤ s → X.w597018 z (G s) →
  v ((G s).factorial : E) = 1 → X.w419391 z F v s m b → ∃ u c, X.w012146 (G s) u ∧
    w741585 F v (Set.range (z.val ∘ u)) ∧ (c = 0 ∧ (∀ l, v (z.val (u l)) = 1) ∨ w280338 F v c) ∧
      log (v (z.val b)) ≤ m * (X.v535315 z (.inr v) u + c) + X.w045661 z (.inr v) m b / (s + 1)

def w652785 : Prop := ∀ (s n m : ℕ) (X : w523590 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : w267866 X.K E) (v : FinitePlace E), X.Over z F s → m ≤ s → X.w597018 z (G s) →
  v ((G s).factorial : E) = 1 → X.w419391 z F v s m b → ∃ u c, X.w012146 (G s) u ∧
    (c = 0 ∧ w741585 F v Set.univ ∨ w280338 F v c) ∧
      log (v (z.val b)) ≤ m * (X.v535315 z (.inr v) u + c) + X.w045661 z (.inr v) m b / (s + 1)

def w058302 : Prop := ∀ (s n : ℕ) (X : w523590 n) (E : Type) [Field E] [NumberField E] (z : w267866 X.K E), w678714 s X.τ →
  finrank ℚ E ≤ s → X.w597018 z (G s) → ∀ ℓ : w877358 E → ℝ, ℓ.support.Finite →
    (∀ w, ∃ u, X.w012146 s u ∧ ℓ w ≤ X.v535315 z w u + log (w.bound (v038148 s))) →
      ∑ᶠ w, ℓ w ≤ X.v319926 z / (s + 1) + log |(discr E : ℝ)| + G s

def w734745 : Prop := ∀ s : ℕ, ∃ N : ℕ, s.factorial ∣ N ∧ ∀ (n m : ℕ) (X : w523590 n) (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (z : w267866 X.K E) (S : Set (FinitePlace F))
  (b : w877358 E → X.K), X.Over z F s → 0 < m → m ≤ s → finrank ℚ E ≤ s → X.w597018 z (G s) → S.Finite →
  {w : w877358 E | w.norm (z.val (b w)) ≠ 1}.Finite → (∀ v, X.w588642 X.w611105 z.val (.inl v) s m (b (.inl v))) →
  (∀ v : FinitePlace E, (v ∈ v834982 E S ∨ v (N : E) ≠ 1 → X.w588642 X.w611105 z.val (.inr v) s m (b (.inr v))) ∧
    (v ∉ v834982 E S → v (N : E) = 1 → X.w419391 z F v s m (b (.inr v)))) →
    ∑ᶠ w : w877358 E, log (w.norm (z.val (b w))) ≤
      m * (finrank F E * (w563039 S + log |(discr F : ℝ)|)) + X.v319926 z + G s

def w801895 : Prop := w920195 → w754696 → w897473.w711672 → v476997 → w279984
def w081035 : Prop := v476997 → w091326
def w644813 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w189488 G'
def w586658 : Prop := w110534 → ∀ G G', Lift G G' → v462320 G → w189488 G → w618751 G'
def w289137 : Prop := w739132 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w615578 G'
def w796395 : Prop := w091326 → ∀ G G', Lift G G' → v074912.v602443 G → v717933 G → w189488 G →
  w423311 G'
def w135956 : Prop := w524718 → v476997 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w438819 G →
  w438641 G'
def w245509 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w615578 G → w423311 G →
  w438641 G → w652785 G'
def w525346 : Prop := w110534 → w654715 → ∀ G G', Lift G G' → w189488 G → w618751 G → w641364 G →
  w058302 G'
def w989642 : Prop := w110534 → w524718 → w279984 → ∀ G G', Lift G G' → w618751 G → w438819 G →
  w652785 G → w058302 G → w734745 G'

end w439130.w705092.Cone
