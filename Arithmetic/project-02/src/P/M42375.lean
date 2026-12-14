module
public import P.M89751
public import P.M67277

@[expose] public section

noncomputable section
namespace w439130.w777336.Dual
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870
  w439130.w056610 w439130.w534333
open w439130.w056610.w637777 (w064691 w974408 w461297 w968506)

theorem w813400 (hS : w534333.w991617) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : w260337 g P T) : w790775 (g + 1) P T := by
  have hinj : Function.Injective T := fun i j h => hP.2.1.injective (congrArg P.x h)
  have hn : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hinj
  have hM : P.M + 1 ≤ g + 1 := by have := hP.1; omega
  refine ⟨(hS P.K P.n (P.x ∘ T)).1 (g + 1) ⟨hP.2.1, by omega, P.M + 1, hM, P.x,
    fun b => w968506 (Nat.le_succ g) (hP.2.2.1 b), P.w501751⟩, by omega, hM⟩

theorem w280188 {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (w083319 : ∀ u : Fin P.n → P.K, P.w965591 u = (w064691 P b).w965591 u * δ)
    (h : w287141 P m k f) : w287141 (w064691 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have w513829 := w083319 u
  refine ⟨u, fun h0 => hu (by rw [w513829]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (w064691 P b).w965591 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (w064691 P b).w965591 u ^ m) = f / (P.x c ^ k * P.w965591 u ^ m) := by
    rw [w513829]
    ring
  rw [e]
  exact hmem

theorem w284972 (hS : w534333.w991617) {s : ℕ → ℕ} {N : ℕ → ℕ+} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (w282145 : w798252 s N e err) {g m k r : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K}
    (hB : w906782 g P T m k f) (hF : ∀ i, w287141 P m k (f i)) (F : Type) [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (hy : w440010 P.x y) :
    w536890 (e g (finrank ℚ F)) (y ∘ T) ∨
      ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K) (z : v294081 P.K F), δ ≠ 0 ∧
        w790775 (g + 1) (w064691 P b) T ∧ w798481.w360299 (w064691 P b) T ∧
        w906782 g (w064691 P b) T m k (fun i => f i / δ ^ m) ∧
        (∀ i, w287141 (w064691 P b) m k (f i / δ ^ m)) ∧ z.val ∘ P.x = y ∧
        v407544 (s g) (N g) (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) (w064691 P b) T z := by
  obtain ⟨b, δ, hδ, hD, w083319⟩ := w974408 P T hB.1
  have hT : w790775 (g + 1) (w064691 P b) T := w813400 hS hB.1
  rcases w282145 g (w064691 P b) T hT hB.1 hD F y hy with hE | ⟨z, hzy, hz⟩
  · exact Or.inl hE
  exact Or.inr ⟨b, δ, z, hδ, hT, hD, w461297 w083319 hB, fun i => w280188 w083319 (hF i),
    hzy, hz⟩

end w439130.w777336.Dual
