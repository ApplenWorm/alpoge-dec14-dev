module

public import P.M22798
public import P.M42479
public import P.M74183
public import P.M72875

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w873539
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w882159 (w : w178017 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' N : ℕ} [NeZero q] [NeZero q']
    [NeZero (N * (q / N))] (w854262 : N ≤ q) (X : w131897 → w778835 w.D q') (w975236 : κ → w131897 → w778835 w.D q)
    (hU : w369767 (v908891 X fun o k => w975236 k o)) :
    ∃ w882611 : κ → w131897 → w778835 w.D (N * (q / N)), w369767 (v908891 X fun o k => w882611 k o) ∧
      v780494 (fun o => ∃ k j, ((w882611 k o j).val : ℕ) ≠ (w975236 k o j).val) ≤
        Fintype.card κ * Fintype.card w.D * (N : ℝ) / q := by
  classical
  have w595136 : N ≠ 0 := fun h => NeZero.ne (N * (q / N)) (by simp [h])
  have w094685 : N * (q / N) ≤ q := Nat.mul_div_le q N
  obtain ⟨Θ, hΘ, w713276, f, hf⟩ := v476373.w357400 (D := κ × w.D) w094685
  let Y : w131897 → w778835 (κ × w.D) q := fun o p => w975236 p.1 o p.2
  let w752523 : w131897 → w778835 w.D q' × w778835 (κ × w.D) q := fun o => (X o, Y o)
  have w019127 : w369767 w752523 :=
    w063112.w523873 hU (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod q)).symm)
  obtain ⟨W, hW, w603770⟩ := v476373.w161858 (σ := Unit) (fun _ => w752523) (fun _ => w019127.1) Θ
  have hE : w369767 (fun o (_ : Unit) => w752523 o) :=
    w063112.w523873 w019127 (Equiv.funUnique Unit (w778835 w.D q' × w778835 (κ × w.D) q)).symm
  have w565702 := w357961.w080701.w181844.w291054 hE hW w603770
  let e2 : (Unit → w778835 w.D q' × w778835 (κ × w.D) q) × Θ ≃ (w778835 (κ × w.D) q × Θ) × w778835 w.D q' :=
    { toFun := fun a => (((a.1 ()).2, a.2), (a.1 ()).1)
      invFun := fun b => (fun _ => (b.2, b.1.1), b.1.2)
      left_inv := fun a => Prod.ext (funext fun u => by cases u; rfl) rfl
      right_inv := fun b => rfl }
  have hYW : w369767 (v908891 (v908891 Y W) X) := w063112.w523873 w565702 e2
  obtain ⟨hu, hpr⟩ := hf Y W X hYW
  refine ⟨fun k o j => f (Y o) (W o) (k, j), ?_, ?_⟩
  · exact w063112.w523873 hu ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod (N * (q / N))))))
  · have w000881 : (fun o => ∃ k j, ((f (Y o) (W o) (k, j)).val : ℕ) ≠ (w975236 k o j).val) =
        (fun o => ∃ p : κ × w.D, (f (Y o) (W o) p).val ≠ (Y o p).val) := by
      funext o
      exact propext ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
    rw [w000881]
    refine hpr.trans ?_
    rw [Fintype.card_prod]
    have w480655 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w245098 : (q : ℝ) - (N : ℝ) * ((q / N : ℕ) : ℝ) ≤ N := by
      have h1 : q % N + N * (q / N) = q := Nat.mod_add_div q N
      have h2 : q % N < N := Nat.mod_lt q (Nat.pos_of_ne_zero w595136)
      have h3 : ((q % N : ℕ) : ℝ) + (N : ℝ) * ((q / N : ℕ) : ℝ) = q := by exact_mod_cast h1
      have h4 : ((q % N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2.le
      linarith
    push_cast
    refine div_le_div_of_nonneg_right ?_ w480655.le
    exact mul_le_mul_of_nonneg_left w245098 (by positivity)

end w920300.v476373.w873539
