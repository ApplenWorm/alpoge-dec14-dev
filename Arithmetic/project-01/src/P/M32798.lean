import P.M45727

set_option autoImplicit false
noncomputable section
namespace w722121
open MvPolynomial w848704 Filter Topology

section maps
variable {k : Type} [Field k] {N d : ℕ}

abbrev v174850 (N d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (N + 1))) d
abbrev v405338 (N d : ℕ) : Type := Fin (N + 1) × v174850 N d
def w382262 (f : v405338 N d → k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k := ∑ α : v174850 N d, monomial α.1 (f (i, α))
def v987712 (f : v405338 N d → k) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (w382262 f i)
def v879065 (N d : ℕ) (k : Type) [Field k] : Set (v405338 N d → k) := {f | ∀ x, v987712 f x = 0 → x = 0}
def v089376 (f g : v405338 N d → k) : Prop :=
  ∃ γ : (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k), ∀ x, v987712 g (γ x) = γ (v987712 f x)
def v511422 (f : v405338 N d → k) : MvPolynomial (Fin (N + 1)) k := (Matrix.of fun i j => pderiv j (w382262 f i)).det
def w105671 (f : v405338 N d → k) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) k, P ≠ 0 ∧ ∀ x, eval x (v511422 f) = 0 → ∀ n, eval ((v987712 f)^[n] x) P = 0
def w691742 (f : v405338 N d → k) (P Q : MvPolynomial (Fin (N + 1)) k) : Prop :=
  ∀ x, (∀ y, v987712 f y = x → eval y (v511422 f) ≠ 0) → eval x Q = ∏ᶠ y ∈ {y | v987712 f y = x}, eval y P
def push (f : v405338 N d → k) (P : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  Classical.epsilon (w691742 f P)
def spec (f : v405338 N d → k) (n : ℕ) : Set k :=
  {J | ∃ x, x ≠ 0 ∧ (v987712 f)^[n] x = x ∧ J = ∏ i ∈ Finset.range n, eval ((v987712 f)^[i] x) (v511422 f)}
def w424521 (Y : Set (v405338 N d → k)) : Prop :=
  w508020 (v879065 N d k) Y ∧ dim Y = 1 ∧ (∀ f ∈ Y, ∀ g ∈ Y, spec f = spec g) ∧ ∃ f ∈ Y, ∃ g ∈ Y, ¬ v089376 f g
def w305943 (N d : ℕ) (k : Type) [Field k] : Set (v405338 N d → k) := ⋃₀ {Y | w424521 Y}
def v440608 (N d : ℕ) (k : Type) [Field k] : v405338 N d → k := fun p => if p.2.1 = Finsupp.single p.1 d then 1 else 0
def v630427 (f : v405338 1 d → k) : Prop := ∃ q : MvPolynomial (Fin 2) k,
  q.IsHomogeneous 4 ∧ Squarefree q ∧ v511422 f ^ 2 * q = C ((d : k) ^ 3) * bind₁ (w382262 f) q
end maps

section w580392
variable {N d : ℕ}
def w766182 (f : v405338 N d → w687479) (n : ℕ) : ℝ :=
  v319926 (fun α : ((push f)^[n] (v511422 f)).support => ((push f)^[n] (v511422 f)).coeff α) / (d : ℝ) ^ ((N + 1) * n)
def w854758 (f : v405338 N d → w687479) : ℝ := limUnder atTop (w766182 f)
def w245098 (f : v405338 N d → w687479) : ℝ := sInf (v319926 '' {g | v089376 f g})
def w047238 (f : v405338 N d → w687479) (D : ℕ) : Prop := ∃ T : Fin D → v405338 N d → w687479, ∀ σ : w687479 ≃+* w687479, ∃ j, v089376 (σ ∘ f) (T j)
end w580392

def w451606 : Prop := ∀ N d, 2 ≤ d → ∀ f ∈ v879065 N d w687479, (∀ P, ∃! Q, w691742 f P Q) ∧
  Tendsto (w766182 f) atTop (𝓝 (w854758 f)) ∧ (∀ g, v089376 f g → w854758 g = w854758 f) ∧ (w105671 f → w854758 f = 0)
def w545488 : Prop := ∀ N d, 2 ≤ d → ∀ (m : ℕ) (P : Fin (m + 1) → MvPolynomial (v405338 N d) w687479),
  (∀ f ∈ v879065 N d w687479, eval f (P 0) ≠ 0 ∧ (∀ g, v089376 f g → ∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) ∧
    ∃ T : Finset (v405338 N d → w687479), ∀ g ∈ v879065 N d w687479,
      (∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) → ∃ t ∈ T, v089376 g t) →
  ∃ C : ℝ, ∀ f ∈ v879065 N d w687479,
    w245098 f ≤ C * v319926 (fun j => eval f (P j)) + C ∧ v319926 (fun j => eval f (P j)) ≤ C * w245098 f + C
def v963597 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ), 2 ≤ d →
  v556251 (v879065 N d k) (w305943 N d k) ∧ v440608 N d k ∈ v879065 N d k \ w305943 N d k
def w397846 : Prop := ∀ N d, 2 ≤ d → ∃ C : ℝ, ∀ f ∈ v879065 N d w687479,
  w854758 f ≤ C * w245098 f + C ∧ (f ∉ w305943 N d w687479 → w245098 f ≤ C * w854758 f + C)
def w564828 : Prop := ∀ N d, 2 ≤ d → ∀ Y : Set (v405338 N d → w687479), w424521 Y → ∀ C : ℝ, {f ∈ Y | C * w854758 f + C < w245098 f}.Infinite
def v949511 : Prop := ∀ N d, 2 ≤ d → ∀ (D : ℕ) (b : ℝ), ∃ T : Finset (v405338 N d → w687479),
  ∀ f ∈ v879065 N d w687479 \ w305943 N d w687479, w047238 f D → (w854758 f ≤ b ∨ w105671 f) → ∃ t ∈ T, v089376 f t

def v690086 : Prop := w451606 ∧ w545488 ∧ v963597 ∧ w397846 ∧ w564828 ∧ v949511

def w393165 : Prop := ∀ d, 2 ≤ d → ∀ f ∈ v879065 1 d w687479, ∀ (c : Fin (2 * d - 2) → Fin 2 → w687479),
  v511422 f = ∏ j, (C (c j 1) * X 0 - C (c j 0) * X 1) →
  Tendsto (fun n : ℕ => ∑ j, v319926 ((v987712 f)^[n] (c j)) / (d : ℝ) ^ n) atTop (𝓝 (w854758 f))
def v084879 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → ∀ f ∈ w305943 1 d k, v630427 f

end w722121
