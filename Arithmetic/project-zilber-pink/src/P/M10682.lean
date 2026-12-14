module
public import P.M92251
public import P.M96857
public import P.M14505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {Y N' H' k : ℕ} {G : Subgroup w328301} [Fintype G]

def w818511 (hk : k ≤ H') : Fin k → (Bool × Fin H') × G :=
  fun j => ((false, ⟨j, lt_of_lt_of_le j.2 hk⟩), 1)

open Classical in
def w837065 (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) : Fin k → (Bool × Fin H') × G :=
  if Function.Injective (fun j => w739280.v272779 Y H' (x j).1) then x else w818511 hk

namespace w701817

theorem w376127 (Y N' : ℕ) {r : ℝ} (h : r ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) :
    r ≤ Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2) :=
  h.trans (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem w280153 (Y H' : ℕ) (y : Bool × Fin H') : 1 ≤ w739280.v272779 Y H' y := by
  unfold w739280.v272779; split_ifs <;> omega

theorem w068910 (Y H' : ℕ) (y : Bool × Fin H') : w739280.v272779 Y H' y ≤ Y + H' := by
  have := y.2.2
  unfold w739280.v272779; split_ifs <;> omega

omit [Fintype G] in
theorem w993109 (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) :
    Function.Injective (fun j => w739280.v272779 Y H' (w837065 Y H' hk x j).1) := by
  unfold w837065
  split_ifs with h
  · exact h
  · intro i j hij
    simp only [w818511, w739280.v272779, Bool.false_eq_true, ite_false] at hij
    exact Fin.ext (by omega)

theorem w533065 (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : w328301) :
    (((w142571.w747705 ⊤ (w000129 Y N')).v563462 θ).move g.1).v818032 :=
  w982588.move (w982588.scale (w497121 _) (by exact_mod_cast hθ)) g.2

end w701817

open w701817 in
def w871523 (A : v746865) (Y N' H' : ℕ) (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N') (w837062 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) :
    w064777 A (2 * Y) t (k * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  w858857 j := !![1, -w739280.v272779 Y H' (w837065 Y H' hk x j).1; 0, 1]
  det_eq j := by simp [Matrix.det_fin_two]
  w560302 i j hij := by
    intro h
    apply hij
    apply w993109 Y H' hk x
    simp at h
    show w739280.v272779 Y H' (w837065 Y H' hk x i).1 = w739280.v272779 Y H' (w837065 Y H' hk x j).1
    omega
  sup_le j := by
    have h1 := w280153 Y H' (w837065 Y H' hk x j).1
    have h2 := w701817.w068910 Y H' (w837065 Y H' hk x j).1
    have h3 : ((w739280.v272779 Y H' (w837065 Y H' hk x j).1).natAbs : ℤ) = w739280.v272779 Y H' (w837065 Y H' hk x j).1 :=
      Int.natAbs_of_nonneg (by omega)
    unfold v232916
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega
  w685644 := rfl
  w780036 j := w142571.F (Setoid.ker (w932078 Y N' (w739280.v272779 Y H' (w837065 Y H' hk x j).1)))
  w491632 j := ((w142571.w747705 ⊤ (w000129 Y N')).v563462 θ).move ((w837065 Y H' hk x j).2 : w328301).1
  plus j := ⟨w437213 (w151757 _ _ _), w533065 Y N' hθ _⟩
  w847700 j := by
    have hR := w339918 A.tow058570 hY hN
    refine ⟨w376127 Y N' (hR.2.1 _), ?_⟩
    have hs : ((w142571.w747705 ⊤ (w000129 Y N')).v563462 θ).v818032 :=
      w982588.scale (w497121 _) (by exact_mod_cast hθ)
    have g2 := ((w837065 Y H' hk x j).2 : w328301).2
    show w225675 (A.F (((w142571.w747705 ⊤ (w000129 Y N')).v563462 θ).move ((w837065 Y H' hk x j).2 : w328301).1)) ≤ _
    rw [(w058570.w292090 _ (w533065 Y N' hθ _)).2, hs.w381395 g2,
      (w497121 _).w946668 (by exact_mod_cast hθ), ← (w058570.w292090 A.tow058570 (w497121 _)).2]
    have h0 : 0 ≤ w225675 (A.F (w142571.w747705 ⊤ (w000129 Y N'))) := dist_nonneg
    refine w376127 Y N' ?_
    calc (θ : ℝ) * w225675 (A.F (w142571.w747705 ⊤ (w000129 Y N')))
        ≤ 1 * w225675 (A.F (w142571.w747705 ⊤ (w000129 Y N'))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
      _ = w225675 (w457746 A.tow058570 (w000129 Y N')) := one_mul _
      _ ≤ _ := hR.2.2
  read j := by
    have := w280153 Y H' (w837065 Y H' hk x j).1
    simp
    omega

private theorem w183676 (A : v746865) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (w837062 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) (P : Nat.Primes)
    (j : Fin k) :
    (w871523 A Y N' H' t θ hY hN w837062 hk ht hθ hθ₁ x).v272779 P j =
      ((algebraMap (ZMod (P : ℕ)) (w637941 P) ((w739280.v272779 Y H' (w837065 Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :
        w637941 P) : OnePoint (w637941 P)) := by
  rw [map_intCast]
  simp [w871523, w064777.v272779]

private theorem w291160 {P : Nat.Primes} (w498202 : Y ≤ (P : ℕ)) (w768970 : (P : ℕ) ≤ Y + H')
    (w465220 : 4 * H' + k ≤ (P : ℕ)) (y : Fin k → (Bool × Fin H') × G) :
    w618067 (w102199 (P : ℕ) Y H' G) (w739813 (P : ℕ) H' k) y ↔
      Function.Injective (fun j => ((w739280.v272779 Y H' (y j).1 : ℤ) : ZMod (P : ℕ))) ∧
        ∀ j, ((w739280.v272779 Y H' (y j).1 : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (w702044 (P : ℕ)) c : w702044 (P : ℕ)) : OnePoint (w702044 (P : ℕ)))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (w702044 (P : ℕ))).injective
  unfold w618067
  refine and_congr ⟨fun h i j hij => h (by simp only [Function.comp, w102199, hij]), fun h => hinj.comp h⟩
    (forall_congr' fun j => ⟨?_, fun h0 => ⟨_, rfl, w739280.w247850 w498202 w768970 w465220 _, h0⟩⟩)
  rintro ⟨c, hcs, -, hc0⟩ h0
  exact hc0 ((hinj hcs).symm.trans h0)

theorem w199137 (A : v746865) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (w837062 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) {P : Nat.Primes} (w498202 : Y ≤ (P : ℕ)) (w768970 : (P : ℕ) ≤ Y + H')
    (w465220 : 4 * H' + k ≤ (P : ℕ)) (x : Fin k → (Bool × Fin H') × G) :
    (w871523 A Y N' H' t θ hY hN w837062 hk ht hθ hθ₁ x).w767388 P ↔
      w618067 (w102199 (P : ℕ) Y H' G) (w739813 (P : ℕ) H' k) (w837065 Y H' hk x) := by
  rw [w291160 w498202 w768970 w465220]
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (w637941 P) c : w637941 P) : OnePoint (w637941 P))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective
  have hf : (w871523 A Y N' H' t θ hY hN w837062 hk ht hθ hθ₁ x).v272779 P = fun j => (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (w637941 P) c : w637941 P) : OnePoint (w637941 P)))
        ((w739280.v272779 Y H' (w837065 Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :=
    funext fun j => w183676 A hY hN w837062 hk ht hθ hθ₁ x P j
  unfold w064777.w767388
  rw [hf]
  refine and_congr (hinj.of_comp_iff _) (forall_congr' fun j => ?_)
  have h0 : ((0 : w637941 P) : OnePoint (w637941 P)) = (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (w637941 P) c : w637941 P) : OnePoint (w637941 P))) 0 := by simp
  rw [h0]
  exact hinj.ne_iff

theorem w252553 {P : Nat.Primes} (hk : k ≤ H') {x : Fin k → (Bool × Fin H') × G}
    (hx : w618067 (w102199 (P : ℕ) Y H' G) (w739813 (P : ℕ) H' k) x) : w837065 Y H' hk x = x := by
  unfold w837065
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, w102199, hij]

open Classical in
theorem w345553 [NeZero H'] {P : Nat.Primes} (w837062 : H' ≤ Y) (hk : k ≤ H') (w498202 : Y ≤ (P : ℕ))
    (w768970 : (P : ℕ) ≤ Y + H') (w465220 : 4 * H' + k ≤ (P : ℕ)) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
        ¬ w618067 (w102199 (P : ℕ) Y H' G) (w739813 (P : ℕ) H' k) x).card : ℝ) /
      Fintype.card (Fin k → (Bool × Fin H') × G) ≤ (k : ℝ) * (k + 1) / H' := by
  set w839332 : (Fin k → Bool × Fin H') → Prop := fun a =>
    ¬ (Function.Injective (fun i => ((w739280.v272779 Y H' (a i) : ℤ) : ZMod (P : ℕ))) ∧
      ∀ i, ((w739280.v272779 Y H' (a i) : ℤ) : ZMod (P : ℕ)) ≠ 0) with w967068
  have w494584 : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
      ¬ w618067 (w102199 (P : ℕ) Y H' G) (w739813 (P : ℕ) H' k) x) =
      Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => w839332 (fun i => (x i).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w291160 w498202 w768970 w465220, w967068]
  have hcard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => w839332 (fun i => (x i).1)).card =
      (Finset.univ.filter w839332).card * Fintype.card (Fin k → G) := by
    rw [← Finset.card_univ (α := Fin k → G), ← Finset.card_product]
    refine Finset.card_nbij' (fun x => (fun i => (x i).1, fun i => (x i).2))
      (fun w085426 i => (w085426.1 i, w085426.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hx ⊢
      exact hx
    · intro w085426 hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hab ⊢
      exact hab
    · intro x _
      rfl
    · intro w085426 _
      rfl
  have w247210 : Fintype.card (Fin k → (Bool × Fin H') × G) =
      Fintype.card (Fin k → Bool × Fin H') * Fintype.card (Fin k → G) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  have hG : 0 < Fintype.card (Fin k → G) := Fintype.card_pos
  rw [w494584, hcard, w247210]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG.ne')]
  convert w739280.w308131 (H := Y) (p := (P : ℕ)) (by omega) (by omega) (by omega) k using 3

end w883580
