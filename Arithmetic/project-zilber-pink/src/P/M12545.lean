module
public import P.M42796
public import P.M70818
public import P.M30483
public import P.M47586

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080}

theorem w178017.w044005 (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (B : w036615) :
    -w883580.Cone.v296260 P n a ≤ w530770 (w.v886128.v439092 P n a E) (B.v480196 (w.A.res P)) :=
  w.v886128.w044005 P hP ha hE B

theorem w178017.w514595.w810628 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) {X : w131897 → w778835 w.D q} (hX : w369767 X) (B : w036615) :
    sc.ω.w953472 sc.e fun P => dist (w.v040221 P (J.Y X)) (w.v040221 P (B.v480196 w.W)) ≤
      sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.W) ^ 2 + 2 * w604244 sc.n a) := by
  have hN : sc.ω.w953472 sc.e _ := J.names X hX
  refine v052466.w953472.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp : P ∈ w.w467740 := J.w131364 (Finset.mem_coe.2 hP)
  obtain ⟨E, w076856⟩ := w.w104564 hSp (n := sc.n) (β := β) hX
  have hE : w.w625872 P sc.n sc.τ E (fun o => w136914 (w.v072991 β) (X o)) := by
    refine w625872.mono w076856 ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have w773064 : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 w768970 _
    have w046396 := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
    have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w773064
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.v886128.v439092 P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.v040221 P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have w418967 : w.v040221 P (B.v480196 w.W) = B.v480196 (w.A.res P) := by
    unfold w036615.v480196
    rw [w.w437036 hSp, w.w772923 hSp]
  have hnB : w225675 (B.v480196 (w.A.res P)) = w225675 (B.v480196 w.W) := by
    rw [← w418967]; exact (w.w986725 hSp _).2
  rw [w418967]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  have w749115 : w883580.Cone.v296260 P sc.n a = w604244 sc.n a :=
    w551062 w.w012600 P J.w321324.1 J.supp (sc.w694196 P hP).1
  have hpos : -w604244 sc.n a ≤ w530770 c (B.v480196 (w.A.res P)) := by
    subst hc
    have h := w.w044005 P h7 J.w321324 (w625872.w405995 hE) B
    rw [w749115] at h
    exact h
  have hnc : w225675 c ≤ w225675 (J.Y X) + sc.e := by
    have w631905 := dist_triangle c (w.v040221 P (J.Y X)) 0
    have w860464 : dist c (w.v040221 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : w225675 c = dist c 0 := rfl
    have hr0 : w225675 (w.v040221 P (J.Y X)) = dist (w.v040221 P (J.Y X)) 0 := rfl
    have hr : w225675 (w.v040221 P (J.Y X)) = w225675 (J.Y X) := (w.w986725 hSp _).2
    linarith
  have hdc : dist c (B.v480196 (w.A.res P)) ≤
      √((w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.W) ^ 2 + 2 * w604244 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [v758105, hnB]
    have h0 := w603083 c
    nlinarith
  calc dist (w.v040221 P (J.Y X)) (B.v480196 (w.A.res P))
      ≤ dist (w.v040221 P (J.Y X)) c + dist c (B.v480196 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.W) ^ 2 + 2 * w604244 sc.n a) :=
        add_le_add h1 hdc

end w883580.Field.v690086
