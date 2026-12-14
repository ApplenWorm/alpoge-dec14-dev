module
public import P.M39079
public import P.M31066
public import P.M25480
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace w883580.Field.v690086.w998853
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)

def w736284 (θ : w700772) : w778835 w.D (w340002 (.inr w696289.j)) :=
  open Classical in if h : ∃ o, w696289.T₁ o = θ then w696289.U (.inr w696289.j) h.choose else 0

theorem w110721 (o : w131897) : w736284 w696289 (w696289.T₁ o) = w696289.U (.inr w696289.j) o := by
  have h : ∃ o', w696289.T₁ o' = w696289.T₁ o := ⟨o, rfl⟩
  unfold w736284
  rw [dif_pos h]
  exact w696289.w380393 w696289.j _ _ h.choose_spec

def w672152 (v : ℤ) (θ : w743383 × w700772) : w778835 w.D N :=
  w909024 (w.v072991 1) N ((v : 𝓞 L) * w136914 (w.v072991 1) (w736284 w696289 θ.2))

theorem w276980 (v : ℤ) : w248530 w696289 v = fun o => w696289.X o + w672152 w696289 v (w696289.T₀ o, w696289.T₁ o) := by
  funext o
  simp only [w248530, w178017.w425505, w251105, w672152, w178017.w623945, w110721]

theorem w287994 (v : ℤ) : w369767 (w248530 w696289 v) := by
  have h : w369767 (v908891 w696289.X fun o => (w696289.T₀ o, w696289.T₁ o)) := w696289.w405995
  rw [w276980]
  exact (h.w153800 (w672152 w696289 v)).v206528

theorem w597044 {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (w573381 : |v| ≤ (k : ℤ) + 2) (x : w778835 D q) :
    w154501 b ((v : O) * w136914 b x) ≤ (k + 2) * q := by
  unfold w154501
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * w136914 b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, w136914, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact w573381
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem w852783 (v : ℤ) {k : ℕ} (w573381 : |v| ≤ (k : ℤ) + 2) :
    v780494 (fun o => w.w623945 1 (w248530 w696289 v) o ≠ w.w623945 1 w696289.X o + (v : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * w340002 (.inr w696289.j) : ℕ)) : ℝ) / N := by
  have h : w369767 (v908891 w696289.X fun o => (w696289.T₀ o, w696289.T₁ o)) := w696289.w405995
  have hi : Indep w696289.X fun o => (v : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o := by
    refine v724198.w667195 h.v255836 fun o o' w882716 => ?_
    have h1 : w696289.T₁ o = w696289.T₁ o' := congrArg Prod.snd w882716
    have h2 := w696289.w380393 w696289.j o o' h1
    simp only [w178017.w623945, h2]
  exact w155340 (w.v072991 1) h.v206528 hi fun o => w597044 (w.v072991 1) v w573381 _

end w883580.Field.v690086.w998853
