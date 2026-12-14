module
public import P.M68380

@[expose] public section

namespace w439130.w329409
def w068828 : ℕ → ℕ := V.w618655.w126701^[3] V.w214750.w958404
def w647761 : ℕ → ℕ := V.w618655.w126701^[3] V.w214750.w888625
end w439130.w329409

noncomputable section
namespace w439130.w329409
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.w056610

def w450465 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w906782 g P T m k f → (∀ i, P.w248041 m k (f i)) →
    (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
      w536890 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w941595 (E : w198150) (O : ValuationSubring E.K) (L : Set E.K) (g : ℕ) {ι : Type} (ξ : ι → E.K)
    (R : Subalgebra ℚ E.K) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ L, w854558 g E.y s → s ∈ O → s ∈ R) ∧
    ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
      (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ L, w854558 g E.y s → IsIntegral R (D s / s)

def w918775 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → v (d q / q) ≤ 1 → ∀ x : K, v (d x / x) ≤ 1
def w683003 (Q : ∀ (K : Type) [Field K] [CharZero K], Subalgebra ℚ K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) (D : Derivation ℚ K K) (H x : K) (N : ℕ), Q K R → R.FG →
    (∀ r ∈ R, IsIntegral R (D r)) → H ∈ R → H ≠ 0 → IsIntegral R (D H / H) → IsAlgebraic R x →
      IsIntegral R (H ^ N * (D x / x)) → IsIntegral R (D x / x)
def v715117 (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) : Prop :=
  (⊤ : IntermediateField ℚ K).FG ∧ ∀ x : K, IsAlgebraic R x

variable (G : ℕ → ℕ)

def w196772 : Prop := w450465 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def w891731 : Prop := w450465 (w300917 G) fun g m d L => m * (L / d) + G (g + d)
def w771771 : Prop :=
  w375652 (fun _ P m f => ∀ i, P.w248041 m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def w278115 : Prop :=
  w375652 (fun _ P m f => ∀ i, P.w248041 m 0 (f i)) G (w300917 G) fun g d L => G g * (L / d) + G (g + d)
def w684600 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  w260337 g P T → (∀ i, P.w248041 m k (f i)) → w461013 (G g) P m k f

def w583400 : Prop := ∀ (E : w198150) (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ] (c : γ → E.K)
  (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.w889322 g c → w941595 E O (gen c) (G g) ξ R →
    ∃ R', w941595 E O {x | IsAlgebraic (gen c) x} g ξ R'
def w790875 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ]
  (c : Option γ → E.K) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.w889322 g c →
    Transcendental (gen (c ∘ some)) (c none) → w941595 E O {x | IsAlgebraic (gen (c ∘ some)) x} (G g) ξ R →
      ∃ α R', IsAlgebraic (gen (c ∘ some)) α ∧ w854558 (G g) E.y (c none - α) ∧
        w941595 E O (gen c) g (fun o : Option ι => o.elim (c none - α) ξ) R'
def w363371 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ),
  (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), IsTranscendenceBasis ℚ ξ ∧
      (∀ j, w854558 (G g) E.y (ξ j)) ∧ w941595 E O Set.univ g ξ R
def w219635 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (A : Set E.K) (h u s s' : E.K)
  (N : ℕ) (D : Derivation ℚ E.K E.K), (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    (∀ a ∈ insert h A, w854558 g E.y a ∧ a ∈ O) → h ≠ 0 → O.valuation s = 1 → O.valuation s' = 1 →
    (∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ Algebra.adjoin ℚ A) →
      w014991 E O False D Set.univ (G g) → D u / u ∈ O

def w805332 : Prop := w850248.w657585 → w918775 → w683003 v715117
def w570266 : Prop := w683003 v715117 → w683003 fun _ _ _ _ => True
def w983540 : Prop := (w683003 fun _ _ _ _ => True) → ∀ G G', Lift G G' → v074912.v602443 G → w242247 G →
  w761419 G → w583400 G'
def w283610 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w688094 G → w790875 G'
def w509501 : Prop := ∀ G G', v383889 1 G G' → v074912.v602443 G → w583400 G → w790875 G → w363371 G'
def w755278 : Prop := w850248.w248227 → w850248.w469660 → (w683003 fun _ _ _ _ => True) →
  ∀ G, w363371 G → w219635 G
def w937647 : Prop := w850248.w248227 → w850248.w469660 → ∀ G G', Lift G G' → v074912.v602443 G →
  w242247 G → w281902 G → w219635 G → w684600 G'
def w434137 : Prop := ∀ G L G', Lift G G' → (∀ b, L b ≤ G b) → w684600 G →
  (w386600 L → w196772 G') ∧ (w622430 L → w891731 G') ∧
    (w910345 L → w771771 G') ∧ (w625251 L → w278115 G')

structure w997902 : Prop where
  pole : w850248.w657585
  dual : w850248.w248227
  ext : w850248.w469660
  w810432 : w585111
  root : w082989
  minpoly : w240355
  factor : w382002
  w363672 : ∀ G G', v383889 1 G G' → v074912.v602443 G → w810085 G → w761419 G → w281902 G'
  w617252 : w011933

structure w836271 : Prop where
  place : w918775
  finite : w805332
  pole : w570266
  w363672 : w983540
  simple : w283610
  model : w509501
  unit : w755278
  w667054 : w937647
  w067306 : w434137

variable {G} in
theorem w955460 (k : w997902) (s : w836271) (h₀ : w767388 G) (w727006 : w855058 G v074912.v602443) :
    w855058 (w126701 (w126701 G))^[99 ^ 1] w684600 := by
  replace w727006 : w855058 G^[99 ^ 0] v074912.v602443 := w727006
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have w951349 := s.pole (s.finite k.pole s.place)
  have ce := h₀.w858901 0 fun _ h => k.w810432 _ _ h
  have w723876 := h₀.w858901 0 fun _ h => k.root _ _ h (w727006.at h₀ 0)
  have m768693 := h₀.w858901 0 fun _ h => k.minpoly _ _ h (w727006.at h₀ 0)
  have fa := h₀.w858901 1 fun _ h => k.factor _ _ h (w727006.at h₀ 1) (w723876.at h₀ 1)
  have al := h₀.w858901 1 fun _ h => s.w363672 w951349 _ _ h (w727006.at h₀ 1) (ce.at h₀ 1) (m768693.at h₀ 1)
  have w233073 := h₀.w858901 2 fun _ h => s.simple _ _ h (w727006.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have w097175 := h₁.w049585 fun _ h => s.model _ _ h ((w727006.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((w233073.next h₀).at h₁ 0)
  have w085426 := h₁.w049585 fun _ h => k.w363672 _ _ h ((w727006.next h₀).at h₁ 0) ((w723876.next h₀).at h₁ 0)
    ((m768693.next h₀).at h₁ 0)
  exact h₂.w858901 0 fun _ h => s.w667054 k.dual k.ext _ _ h (((w727006.next h₀).next h₁).at h₂ 0)
    (((ce.next h₀).next h₁).at h₂ 0) (w085426.at h₂ 0) (s.unit k.dual k.ext w951349 _ (w097175.at h₂ 0))

variable {G} in
theorem w039100 (k : w997902) (s : w836271) (h₀ : w767388 G) (w727006 : w855058 G v074912.v602443) : w684600 (w126701^[3] G) ∧
    (w386600 (w126701 G) → w196772 (w126701^[3] G)) ∧ (w622430 (w126701 G) → w891731 (w126701^[3] G)) ∧
    (w910345 (w126701 G) → w771771 (w126701^[3] G)) ∧
    (w625251 (w126701 G) → w278115 (w126701^[3] G)) := by
  have fr := w955460 k s h₀ w727006
  have three : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[3] G = f (f (f G)) := fun _ => rfl
  rw [three]
  have h₁ := h₀.w126701
  have low := h₁.w464388
  have h₂ := h₁.w126701
  generalize w126701 (w126701 G) = H at fr low h₂
  exact ⟨fr _ (h₂.w111181 (by norm_num)),
    s.w067306 _ _ _ (h₂.w059522 1 (h₂.w111181 (by norm_num)))
      (fun b => (low b).trans (h₂.w991492 (i := 0) (by norm_num) b)) (fr.at h₂ 1)⟩

def w451509 : Prop := (Computable w068828 ∧ w684600 w068828 ∧ w196772 w068828 ∧ w771771 w068828) ∧
  Computable w647761 ∧ w891731 w647761 ∧ w278115 w647761

theorem w034730 (k : w997902) (s : w836271) (weak : v689195) (w771921 : w056610.w564828) (w : w211980) (e : w313652) :
    w451509 := by
  have three : ∀ {H : ℕ → ℕ}, Computable H → Computable (w126701^[3] H) := fun h =>
    k.w617252 _ (k.w617252 _ (k.w617252 _ h))
  have a := w039100 k s w.1 fun _ h => (w.2.2 _ h).w505422.1
  have b := w039100 k s e.1 fun _ h => (e.2.2 _ h).weak.w505422.1
  unfold v689195 w685127 at weak
  unfold w056610.w564828 w093235 at w771921
  unfold w451509 w068828 w647761
  exact ⟨⟨three w.2.1, a.1, a.2.1 weak.2.1, a.2.2.2.1 weak.2.2.1⟩, three e.2.1, b.2.2.1 w771921.2.1, b.2.2.2.2 w771921.2.2⟩

end w439130.w329409
