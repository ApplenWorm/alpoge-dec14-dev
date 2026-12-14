module
public import P.M30483
public import P.M42796
public import P.M32419
public import P.M73993
public import P.M81353
public import P.M52545

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w357961.w080701.w063112 w357961.w080701.v724198 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w876483 (w : w178017 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : w131897 → w778835 w.D q} (hX : w369767 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : w131897 → ZMod ((P : ℕ) ^ n))
      (Q : w131897 → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → w778835 w.D q),
      Function.Injective dec ∧ w369767 (v908891 E Q) ∧
        w.w625872 P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.w623945 β X) ∧
        v780494 (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let w094317 : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have w815779 : w369767 (fun o (_ : Unit) => X o) := w523873 hX (w094317 _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, w418967, hU, -, hpr⟩ :=
    w327327 w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) w815779 (w307206 ())
      (w873154 w815779.1) hP (n := n) (fun _ => hm)
  have hUp : w369767 (v908891 (E ()) (Q ())) := by
    exact w523873 hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨w812984 hUp, le_trans (w344807 ?_) (hpr ())⟩,
    hpr ()⟩
  intro o w713276 heq
  apply w713276
  show E () o = w.w293067 P n (w136914 (w.v072991 β) (X o))
  rw [heq, w418967]

theorem w962730 {K : Type} [Field K] (W : w058570 K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (w554030 : Function.Injective dec)
    (E : w131897 → Γ) (Q : w131897 → Θ) :
    w851296 W (fun o => dec (E o, Q o)) = w851296 W (v908891 E Q) := by
  refine w715882 (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact w554030 h

theorem w178017.w760780 (w : w178017 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Δ : Type} {Z : w131897 → Δ}
    (w478534 : Indep E Z) : w530770 (w851296 (w.A.res P) (v908891 E Z)) (w.v886128.v439092 P n a E) = w883580.Cone.v296260 P n a :=
  w.v886128.w760780 P hP ha hE w478534

theorem w178017.w514595.w331730 (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a) {X : w131897 → w778835 w.D q} (hX : w369767 X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (w.w623945 β X) →
      dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E) ≤ sc.e) :
    ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n), dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E) ≤ sc.e ∧
      |w530770 (w851296 (w.A.res P) X) (w.v886128.v439092 P sc.n a E) - w604244 sc.n a| ≤
        (w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.w467740 := J.w131364 hP
  have hT := sc.w487912
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have hτ := sc.w282656
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w006016 : sc.lo ≤ P := (sc.w694196 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 w768970 _
  have w597482 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 w768970) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w046396 := J.hat
  have w515559 : sc.Y ^ sc.n ≤ sc.τ * q := by
    have w754179 : sc.Y ^ sc.n ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
      have : (1 : ℝ) ≤ 10 * (Fintype.card w.D : ℝ) := by linarith
      nlinarith
    linarith
  have w239805 := sc.w840497
  have w251178 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one w404670]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have w125084 : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, _, _, _, E, w398590, dec, hinj, w089491, w515585, w587630⟩ := w876483 w (β := β) hSp hX w125084
  have w551961 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (⟨w515585.1, le_trans w515585.2 w551961⟩), ?_⟩
  have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  have w167591 : Indep E w398590 := (w250976.mp w089491).2.2
  have w141339 := w.w760780 P w134757 J.w321324 (w812984 w089491) w167591
  rw [w551062 w.w012600 P J.w321324.1 J.supp w006016, ← w962730 (w.A.res P) dec hinj E w398590] at w141339
  have w286708 : Loc (fun o => dec (E o, w398590 o)) := w089491.1.comp dec
  have hcard : Real.log (Fintype.card (w778835 w.D q)) ≤ sc.T := by
    rw [w.w024311]; push_cast; rw [Real.log_pow]; exact J.w221366
  have w267994 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ w404670]; nlinarith
  have w807921 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) w267994 4
  have w491949 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have w628694 := w545772 (w.A.res P) hX.1 w286708 w587630 w491949 hcard
  have w596599 := w569581 hT he he1 (by positivity) (le_trans w551961 w239805)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.v886128.v439092 P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at w141339
  have hnc : w225675 (c) ≤ w225675 (J.Y X) + sc.e := by
    have w631905 := dist_triangle (c) (w.v040221 P (J.Y X)) 0
    have w860464 : dist (c) (w.v040221 P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨w515585.1, le_trans w515585.2 w551961⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : w225675 (w.v040221 P (J.Y X)) = w225675 (J.Y X) := (w.w986725 hSp (J.Y X)).2
    have hr' : dist (w.v040221 P (J.Y X)) 0 = w225675 (J.Y X) := hr
    calc w225675 (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.v040221 P (J.Y X)) + dist (w.v040221 P (J.Y X)) 0 := w631905
      _ ≤ sc.e + w225675 (J.Y X) := add_le_add w860464 hr'.le
      _ = w225675 (J.Y X) + sc.e := add_comm _ _
  have habs := w357961.w903466.w366186 (c) (w851296 (w.A.res P) X)
    (w851296 (w.A.res P) fun o => dec (E o, w398590 o))
  rw [w044525 (c), w044525 (c), w141339] at habs
  have hdist : dist (w851296 (w.A.res P) X) (w851296 (w.A.res P) fun o => dec (E o, w398590 o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * w176568 ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := w628694
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have w190548 : 0 ≤ w225675 (J.Y X) + sc.e := by have := w603083 (J.Y X); linarith
  calc _ ≤ w225675 (c) * dist (w851296 (w.A.res P) X)
        (w851296 (w.A.res P) fun o => dec (E o, w398590 o)) := habs
    _ ≤ (w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg w190548

end w883580.Field.v690086
