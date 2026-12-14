module
public import P.M47823
public import P.M80188

@[expose] public section

namespace w439130.v875870
def w704379 : ℕ → ℕ := V.w618655.w126701^[2] V.w214750.w888625
def w958404 : ℕ → ℕ := V.w618655.w126701^[2] V.w214750.w958404
def v038148 (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end w439130.v875870

noncomputable section
namespace w439130.v875870
open NumberField Module w439130.V.w618655 w439130.V.w214750

namespace w667230
variable {k : Type} [Field k] [NumberField k] (V : w667230 k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure v420879 (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  w817967 : ∀ i, w462873 (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  w891976 : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def v420879.τ (𝒜 : V.v420879 q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def v420879.v074912 (𝒜 : V.v420879 q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, w854558 g 𝒜.τ (𝒜.t i j)

def v420879.w148481 (𝒜 : V.v420879 q s) (g : ℕ) (D : V.v211053) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.w660656 (𝒜.U i) f ∧ w854558 g 𝒜.τ f

def v420879.w912014 (𝒜 : V.v420879 q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.v080867 (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ B

def v211053.w206788 (A : V.v211053) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.w884518 m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end w667230

def w253412 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s) (K A : V.v211053)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.v074912 g →
    K.w943873 (φ • w667230.v633096 𝒜.τ) → w854558 g 𝒜.τ φ → (∀ i, 𝒜.w148481 g K i (κ i)) →
    A.w206788 m σ → m ≤ g → (∀ l, w854558 g 𝒜.τ (σ l)) → (∀ i, 𝒜.w148481 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    w536890 (e g (finrank ℚ F)) (P.v080867 ∘ 𝒜.τ) ∨
    ∀ (c : w877358 F → Fin (q + 1)) (T : Finset (w877358 F)) (D : T → V.v211053) (h : T → V.K),
      (∀ w, 𝒜.w912014 P w (c w)) → (∀ w, (D w).w417471 ∧ 𝒜.w148481 g (D w) (c w) (h w)) →
      (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.v080867 (h w))) - w.1.w370835) ≤
        1 / (g + 1) * (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def w413179 : Prop := w253412 (w300917 G) fun g d L => L + G (g + d)
def w935896 : Prop := w253412 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def w096485 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s), 𝒜.v074912 g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    w536890 (G g) (P.v080867 ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.w912014 P w i → ∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ w.bound (v038148 (G g))

def w451509 : Prop := (Computable w704379 ∧ w413179 w704379) ∧
  Computable w958404 ∧ w935896 w958404 ∧ w096485 w958404

end w439130.v875870
