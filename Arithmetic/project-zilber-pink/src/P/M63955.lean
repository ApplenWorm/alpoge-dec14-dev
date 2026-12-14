module
public import P.M10682
public import P.M14505
public import P.M10057
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 w904492

section w739280
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem w526083 {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    w926984 p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = w512847 p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold w512847
  rw [Int.cast_zero]

end w739280

variable {Y N' H' k : ℕ} {G : Subgroup w328301} [Fintype G]

theorem w740125 (w : w178017) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (Ê : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (w837062 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (x : Fin k → (Bool × Fin H') × G)
    (w926297 : (w871523 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN w837062 hk ht hθ hθ₁ x).w767388 P) :
    (w871523 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN w837062 hk ht hθ hθ₁ x).w747386 P (w.A.res P)
        (w.v896483 P n ![om, om] Ê) =
      (w.core P).v133105 (((k : ℝ) * t).toNNReal⁻¹ •
        (w504988 (P : ℕ) (w102199 (P : ℕ) Y H' G)
          (w733407 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (w000129 Y N') G) (w837065 Y H' hk x)).v892529
          ((0 : w702044 (P : ℕ)) : OnePoint (w702044 (P : ℕ)))) := by
  set D := w871523 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN w837062 hk ht hθ hθ₁ x with hD
  set x' := w837065 Y H' hk x with hx'
  set c : Fin k → ℤ := fun j => w739280.v272779 Y H' (x' j).1 with hc
  have w101753 : ∀ j, D.w858857 j = !![1, -(c j); 0, 1] := fun j => rfl
  have w925635 : ∀ j, D.v272779 P j = (((c j : ℤ) : w637941 P) : OnePoint (w637941 P)) := by
    intro j
    simp [w064777.v272779, w101753]
  have w394419 : ∀ j, w102199 (P : ℕ) Y H' G (x' j) = (((c j : ℤ) : w702044 (P : ℕ)) : OnePoint (w702044 (P : ℕ))) := by
    intro j
    simp [w102199, v343061, hc]
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply w926297.1
    exact (w925635 a).trans ((congrArg _ hab).trans (w925635 b).symm)
  have hu : w.v896483 P n ![om, om] Ê = (w.core P).v133105 (w255659 (w.sys P h7) n om (Ê 0)) ⊞₂
      (w.core P).v133105 (w255659 (w.sys P h7) n om (Ê 1)) := by
    simp only [w178017.v896483, w352282.w540025, w178017.v439092, dif_pos h7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have w262054 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have w117999 : ∀ j, (w.A.res P).F (D.w491632 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : w328301) • w457746 (w.A.res P) (w000129 Y N')) := by
    intro j
    show (w.A.res P).F (((w142571.w747705 ⊤ (w000129 Y N')).v563462 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : w328301).1) = _
    obtain ⟨I, hI⟩ := w497121 (w000129 Y N')
    have hps : ((w142571.w747705 ⊤ (w000129 Y N')).v563462 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).v818032 := ⟨I, hI.v563462 w262054⟩
    rw [← w058570.w692932 _ _ hps, w058570.scale _ _ _ hθ.ne' ⟨I, hI⟩, w058570.w527087,
      w058570.v050755]
    rfl
  have w833458 : (fun j => t.toNNReal • ((w.v896483 P n ![om, om] Ê ⊞₂ (w.A.res P).F (D.w780036 j)) ⊞₂
      (w.A.res P).F (D.w491632 j))) = fun j => (w.core P).v133105
        (w733407 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (w000129 Y N') G (x' j)) := by
    funext j
    rw [w117999 j, hu]
    simp only [w733407, w753808, Core.w460046, Core.w046540, Core.w436187, w847150,
      Core.w740514 (w.core P) (w151757 _ _ _)]
    rfl
  unfold w064777.w747386 w504988
  rw [w865830, Core.w460046]
  congr 1
  refine (w526083 (P : ℕ) (D.v272779 P) c w925635 (fun j => t.toNNReal • ((w.v896483 P n ![om, om] Ê ⊞₂
    (w.A.res P).F (D.w780036 j)) ⊞₂ (w.A.res P).F (D.w491632 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).v133105 (w526083 (P : ℕ) (fun j => w102199 (P : ℕ) Y H' G (x' j)) c w394419
    fun j => w733407 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (w000129 Y N') G (x' j))).symm
  rw [w233226 (w.core P) c hinj]
  exact congrArg (fun z => w512847 (P : ℕ) c z 0) w833458

end w883580
