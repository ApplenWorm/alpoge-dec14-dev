module

public import P.M91226
public import P.M74183

@[expose] public section

noncomputable section
open scoped NumberField

namespace w920300.v705012.w067431
open w357961 w357961.w080701 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

def w379008 (G : w865716 b c) (t : 𝓞 L) (y : ∀ k : ℕ, w778835 D (G.w990750 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => w136914 b (w909024 b (G.w990750 (G.n - (j + 1)))
      (w136914 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * w379008 G t y j))

theorem w657578 (G : w865716 b c) (top : w131897 → 𝓞 L) (ω : w131897) (j : ℕ) :
    G.w698976 top j ω = w379008 G (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [w865716.w698976, w379008, ih]

theorem w231261 (G : w865716 b c) (t : 𝓞 L) {y y' : ∀ k : ℕ, w778835 D (G.w990750 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : w379008 G t y j = w379008 G t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [w379008, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

theorem w005045 (G : w865716 b c) (t : 𝓞 L) (y : ∀ k : ℕ, w778835 D (G.w990750 k)) {k : ℕ} (hk : k < G.n) :
    w379008 G t y (G.n - k) = w136914 b (w909024 b (G.w990750 k) (w136914 b (y k) + G.π k * w379008 G t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

theorem w163798 (G : w865716 b c) (t : 𝓞 L) (y : ∀ k : ℕ, w778835 D (G.w990750 k)) {k : ℕ} (hk : k < G.n) :
    w909024 b (G.w990750 k) (w379008 G t y (G.n - k)) = y k + w909024 b (G.w990750 k) (G.π k * w379008 G t y (G.n - (k + 1))) := by
  rw [w005045 G t y hk, w147857, w575385, w147857]

def w675043 (G : w865716 b c) (x : (k : Fin G.n) → w778835 D (G.w990750 k)) : ∀ k : ℕ, w778835 D (G.w990750 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

def v054334 (G : w865716 b c) (t : 𝓞 L) (x : (k : Fin G.n) → w778835 D (G.w990750 k)) : (k : Fin G.n) → w778835 D (G.w990750 k) :=
  fun k => w909024 b (G.w990750 k) (w379008 G t (w675043 G x) (G.n - k))

theorem w406033 (G : w865716 b c) (t : 𝓞 L) : Function.Injective (v054334 G t) := by
  intro x x' hx
  have key : ∀ k : Fin G.n, w379008 G t (w675043 G x) (G.n - k) = w379008 G t (w675043 G x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [v054334, w005045 G t _ k.2, w147857] at e ⊢
    rw [e]
  have w415429 : ∀ k : Fin G.n,
      w379008 G t (w675043 G x) (G.n - (k + 1)) = w379008 G t (w675043 G x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  funext k
  have e := congrFun hx k
  simp only [v054334] at e
  rw [w163798 G t (w675043 G x) k.2, w163798 G t (w675043 G x') k.2, w415429 k] at e
  have e' := add_right_cancel e
  simpa [w675043, k.2] using e'

end w920300.v705012.w067431

namespace w920300.v705012.w878412
open w357961 w357961.w080701 w883580 w883580.Field w883580.Field.v690086 w920300.v705012 w920300.v705012.w552089

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w301637 (w : w178017 L) (G : w865716 (w.v072991 1) w.w809109)
    (w829812 : w131897 → w778835 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ))) (w666257 : w829812 = G.R ∨ ∃ j < G.N, w829812 = G.w007812 j)
    (c' : ℤ) : w369767 fun o (k : Fin G.n) => w909024 (w.v072991 1) (G.w990750 k) (G.small (w625435 w c' w829812) k o) := by
  classical
  let E : w131897 → ((k : Fin G.n) → w778835 w.D (G.w990750 k)) := fun ω k => G.X k ω
  have hU : w357961.w080701.w369767 (w357961.w080701.v908891 E (fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω)))) := G.w405995
  obtain ⟨hE, -, hI⟩ := w357961.w080701.w250976.1 hU
  have w418712 : w357961.w080701.Indep E w829812 := by
    refine w357961.w080701.Indep.mono hI (w357961.w080701.w063112.w656511 E) ?_
    intro ω ω' h
    rcases w666257 with rfl | ⟨j, hj, rfl⟩
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => (t.2.2 ⟨j, hj⟩).1) h
  let e : w778835 w.D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') →
      ((k : Fin G.n) → w778835 w.D (G.w990750 k)) ≃ ((k : Fin G.n) → w778835 w.D (G.w990750 k)) := fun z =>
    Equiv.ofBijective (w067431.v054334 G ((c' : 𝓞 L) * w136914 (w.v072991 1) z))
      (w067431.w406033 G _).bijective_of_finite
  have w800729 := (w357961.w080701.Indep.w381272 hE w418712 e).1
  convert w800729 using 1
  funext o k
  show w909024 (w.v072991 1) (G.w990750 k) (G.small (w625435 w c' w829812) k o) =
    w067431.v054334 G ((c' : 𝓞 L) * w136914 (w.v072991 1) (w829812 o)) (E o) k
  simp only [w067431.v054334, w865716.small, w067431.w657578]
  congr 1
  exact w067431.w231261 G _ (by omega) (fun m _ hm => by simp [w067431.w675043, hm, E])

end w920300.v705012.w878412
