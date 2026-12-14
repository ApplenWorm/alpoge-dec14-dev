module
public import P.M78429
public import P.M54094

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w805659
open w351061 NumberField Height MvPolynomial Module

def w602274 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : w874488.v748001 P m 0 f),
    w260337 g P T → w855163 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w913216 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.w372658 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w709527 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : w874488.v748001 P m 0 f),
    w260337 g P T → w855163 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w913216 g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      w440010 P.x y → w536890 (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.w372658 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def w210951 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), w596923 g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def w797880 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  w260337 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, w913216 g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, v992012 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def w229476 : Prop := ∀ G G', Lift G G' → w332159 G → w210951 G'
def w101074 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → Field.w659887 G → w210951 G →
  w797880 G'
def w782317 : Prop := ∀ G G', Lift G G' → w797880 G → w368785 G (w300917 G) → w602274 G' (w300917 G')
def w921417 : Prop := ∀ G G', Lift G G' → w797880 G → w214750.w622430 G G → w709527 G' G'
def w295528 : Prop := ∀ e C, w602274 e C → w610495

theorem w715003 (size : w588281) (height : w003633) (point : Field.w975875) (root : w229476)
    (sections : w101074) {G : ℕ → ℕ} (h : w767388 G) : w855058 (w126701 (w126701^[3] G)) w797880 := by
  have la : w855058 (w126701^[3] G) v074912.v602443 := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.w812168 3
  generalize w126701^[3] G = H at la h₃
  replace la : w855058 H^[99 ^ 0] v074912.v602443 := la
  have he := h₃.w858901 0 fun _ h' => height _ _ h'
  have w613781 := h₃.w858901 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have w723876 := h₃.w858901 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.w858901 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (w613781.at h₃ 2) (w723876.at h₃ 2)).next h₃

end w439130.V.w618655.w805659
