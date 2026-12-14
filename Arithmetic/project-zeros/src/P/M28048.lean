module
public import P.M05742
public import P.M41928
public import P.M44948
public import P.M90789
public import P.M94378
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w906253
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)

theorem w521873 {σ Δ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, w883580.w849085 n (A α)) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) {Y : w131897 → Δ} (hY : Indep E Y) :
    w530770 (w851296 W (v908891 E Y)) (w883580.Cone.v896483 S n A E) = ∑ α, w883580.Cone.v296260 p n (A α) := by
  have w745764 := (w834876 (E := fun α ω => E ω α)).1 hE
  have key := w890687 (Z := fun α ω => E ω α) (Z' := Y) w745764.2 hY
    (fun α => (S.w152097 (w745764.1 α)).1.w734597) (fun α x hx => (S.w152097 (w745764.1 α)).2 x hx)
    (x := fun α => w851296 W fun ω => E ω α) (x' := fun α => w883580.w255659 S n (A α) fun ω => E ω α)
    (fun α => Cone.gen (Or.inr (Or.inr rfl))) (fun α => w883580.Cone.w616143 S (hA α))
    (w866599 hY.2.1) ((w140289 Y).1.zero)
  have w707145 : w851296 W E = w381257 Finset.univ fun α => w851296 W fun ω => E ω α :=
    w845605 (e := fun α ω => E ω α) hE Finset.univ fun ω ω' => by
      simp only [Finset.mem_univ, true_implies]
      exact funext_iff
  have hsum := key.2.2.1
  rw [w360789, w087532, add_zero] at hsum
  rw [(w878789 hY).1, w707145, w883580.Cone.v896483, hsum]
  exact Finset.sum_congr rfl fun α _ => w883580.Cone.w611898 S (hA α) (w745764.1 α)

end w920300.w047857.w906253
