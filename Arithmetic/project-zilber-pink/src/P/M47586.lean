module
public import P.M57983
public import P.M81353
public import P.M62594
public import P.M10057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017) {sc : w816080}

theorem w545005 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) : w369767 (fun ω (_ : Unit) => E ω) := by
  obtain ⟨⟨I, hI⟩, hpr⟩ := hE
  refine ⟨⟨I, ?_⟩, fun c => ?_⟩
  · intro x y h
    funext u
    exact hI h
  · have w181343 : (fun ω => (fun _ : Unit => E ω) = c) = fun ω => E ω = c () := by
      funext ω
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    rw [w181343, hpr, Fintype.card_fun, Fintype.card_unit, pow_one]

theorem w178017.w044005 (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (B : w036615) :
    -w883580.Cone.v296260 P n a ≤ w530770 (w.v439092 P n a E) (B.v480196 (w.A.res P)) := by
  unfold w178017.v439092
  rw [dif_pos hP]
  have hneg : B.v480196 (w.A.res P) = (w.core P).v133105 (B.v480196 (w.core P).W') := by
    unfold w036615.v480196
    rw [(w.core P).w436187, w847150 (w.core P)]
  rw [hneg, ((w.core P).w870966 _ _).1]
  have h := w883580.Cone.w135128 (w.sys P hP) (σ := Unit) (A := fun _ => a) (F := fun ω _ => E ω)
    (fun _ => ha) (w545005 hE) B
  simpa [w883580.Cone.v896483, w381257] using h

theorem w178017.w514595.w810628 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    {X : w131897 → ZMod q} (hX : w369767 X) (B : w036615) :
    sc.ω.w953472 sc.e fun P => dist (w.A.w420401 P (J.Y X)) (w.A.w420401 P (B.v480196 w.A.tow058570)) ≤
      sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.A.tow058570) ^ 2 + 2 * w604244 sc.n a) := by
  have hN : sc.ω.w953472 sc.e _ := J.names X hX
  refine v052466.w953472.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨E, hE⟩ := J.w949213 w hX hP
  have h1 := hQ E hE
  have w418967 : w.A.w420401 P (B.v480196 w.A.tow058570) = B.v480196 (w.A.res P) := by
    unfold w036615.v480196
    rw [w484024, w292716]
  have hnB : w225675 (B.v480196 (w.A.res P)) = w225675 (B.v480196 w.A.tow058570) := by
    rw [← w418967]; exact v746865.w466093 P _
  rw [w418967]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  have hpos := w.w044005 P h7 J.w321324 hE.w405995 B
  have w749115 : w883580.Cone.v296260 P sc.n a = w604244 sc.n a :=
    w551062 w.w012600 P J.w321324.1 J.supp (sc.w694196 P hP).1
  rw [w749115] at hpos
  have hnc : w225675 (w.v439092 P sc.n a E) ≤ w225675 (J.Y X) + sc.e := by
    have w631905 := dist_triangle (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) 0
    have w860464 : dist (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : w225675 (w.v439092 P sc.n a E) = dist (w.v439092 P sc.n a E) 0 := rfl
    have hr0 : w225675 (w.A.w420401 P (J.Y X)) = dist (w.A.w420401 P (J.Y X)) 0 := rfl
    have hr : w225675 (w.A.w420401 P (J.Y X)) = w225675 (J.Y X) := v746865.w466093 P _
    linarith
  have hdc : dist (w.v439092 P sc.n a E) (B.v480196 (w.A.res P)) ≤
      √((w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.A.tow058570) ^ 2 + 2 * w604244 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [v758105, hnB]
    have h0 := w603083 (w.v439092 P sc.n a E)
    nlinarith
  calc dist (w.A.w420401 P (J.Y X)) (B.v480196 (w.A.res P))
      ≤ dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) + dist (w.v439092 P sc.n a E) (B.v480196 (w.A.res P)) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.A.tow058570) ^ 2 + 2 * w604244 sc.n a) :=
        add_le_add h1 hdc

end w883580
