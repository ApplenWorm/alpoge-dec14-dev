module
public import P.M88090
public import P.M26075

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open NumberField Module w439130.V.w618655 w439130.v875870

def w662566 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s) (K A : V.v211053)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.v074912 g →
    K.w943873 (φ • w667230.v633096 𝒜.τ) → w854558 g 𝒜.τ φ → (∀ i, 𝒜.w148481 g K i (κ i)) →
    A.w206788 m σ → m ≤ g → (∀ l, w854558 g 𝒜.τ (σ l)) → (∀ i, 𝒜.w148481 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    w536890 (e g j (finrank ℚ F)) (P.v080867 ∘ 𝒜.τ) ∨
    ∀ (c : w877358 F → Fin (q + 1)) (T : Finset (w877358 F)) (D : T → V.v211053) (h : T → V.K),
      (∀ w, 𝒜.w912014 P w (c w)) → (∀ w, (D w).w417471 ∧ 𝒜.w148481 g (D w) (c w) (h w)) →
      (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.v080867 (h w))) - w.1.w370835) ≤
        1 / (j + 1) * (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

theorem w662566.w395759 {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h : w662566 e err) :
    w253412 (fun g => e g g) fun g => err g g := fun g => h g g

def w544595 (b j : ℕ) : ℕ := w351061.w719260 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

def w182471 : Prop := w662566 (fun g j d => w544595 (g + d) j) fun g j d L => L + w544595 (g + d) j

end w439130.V.w121505
