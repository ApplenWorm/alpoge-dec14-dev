module
public import P.M08549

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace w865716
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem w264918 (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (w212115 : ℝ)
    (law : w358406 b c) (he : 1 ≤ e) (w612669 : 1 ≤ w212115) (hπ : ∀ k, NumberField.house (π k : L) ≤ w212115)
    (hu : c ^ 4 * w212115 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * w212115 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : w131897 → Δ) (w901225 : Loc Z₀) :
    ∃ G : w865716 b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.w212115 = w212115 ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := w357961.w080701.w264918
    (((k : Fin n) → w778835 D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × w778835 D B₀ ×
      w778835 D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → w778835 D ((q₀ : ℕ) ^ (2 * e * n) * R') × w778835 D B₀)) w901225
  let G : w865716 b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, w212115 := w212115, law := law,
      w473216 := he, w992280 := w612669, w671160 := hπ, le_u := hu, w761746 := hB, w680596 := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      w007812 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      w065886 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      w405995 := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end w865716
end w883580.Field
