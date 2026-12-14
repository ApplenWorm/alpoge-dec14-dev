module
public import P.M48164
public import P.M08715
public import P.M28366
public import P.M93660
public import P.M10057
public import P.M14974
public import P.M13212

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w920300.w047857 w920300.Filter

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem w439101 (hT : w648824.w841544 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ)
    (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {y : w889322 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hyR : v477383.v542217 y sc.G sc.G o)
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (w716559 : ∀ P, Eqv (yp P))
    (hy : v922859 sc τ' y yp ε) :
    sc.ω.w953472 (ε + w648824.v670591 sc 1) fun P =>
      ∀ E : w131897 → σ → ZMod ((P : ℕ) ^ sc.n), w369767 E → w225675 (w962033 (yp P E)) ≤ ε + 4 * o + w648824.v670591 sc 1 := by
  classical
  obtain ⟨Z, w512847, -⟩ := w264918 ((∀ α, ZMod (q α)) × (∀ α, ZMod (q α))) (Z := fun _ : w131897 => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : w131897 → ∀ α, ZMod (q α) := fun o => (Z o).1 with w057948
  set X : w131897 → ∀ α, ZMod (q α) := fun o => (Z o).2 with w660390
  have w611673 : w369767 fun o => (A o, X o) := w512847
  have hX : w369767 X := w949131 w611673
  have hM := v052466.w953472.v873474 sc.ω (w267412.w987357 w716559 hy)
    (w983046.w422603 hT hΛ hX (y.mean X hX) (y.fix X hX) ho (hyR X hX))
  refine v052466.w953472.mono sc.ω hM le_rfl ?_
  rintro P w572634 ⟨hg, hr⟩ E hE
  obtain ⟨-, w849025, w870515, w004449, -, w669738, -⟩ := w176952.w509506 ((P : ℕ) ^ sc.n) w611673
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
  have w597482 : (0 : ℝ) ≤ sc.Y ^ sc.n := (Nat.cast_nonneg _).trans hm
  have w125084 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' := fun α => by
    have w190203 : (0 : ℝ) < q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ w190203]
    nlinarith [hq α]
  have w379526 : w369767 w870515 := w949131 w004449
  have hd := hg X hX w870515 w379526 fun α => (w669738 α).trans (w125084 α)
  rw [w181844.w898336 (w716559 P) hE w379526]
  have h0 : (w.core P).v133105 0 = 0 := by
    simpa [w381257] using w883580.w544622 (w.core P) (∅ : Finset Unit) fun _ => 0
  have hn : w225675 (w962033 (yp P w870515)) = w225675 (w962033 ((w.core P).v133105 (yp P w870515))) := by
    rw [← w883580.w286544]
    unfold w225675
    rw [← h0, (w.core P).w188693.dist_eq]
  rw [hn]
  have hl := w849039.w188791 ((w.core P).v133105 (yp P w870515)) (w.A.w420401 P (y.Y X))
  rw [dist_comm] at hd
  linarith

end w920300.v359527
