import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w346489 {α : Type} (f : α → ℕ) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (w346489 f h).trans (Nat.le_add_left _ _)

private theorem w253472 {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (w546358 : w702482) (hAnd : w457454)
    (w590955 : w354875) {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.w953472 (sz x * c) (r x)) → S.w953472 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => w546358 S 0 _ (fun _ => True) _ (w590955 S _ fun _ _ => trivial) (by simp)
      (fun _ _ _ x hx => absurd hx (by simp))
  | x :: l, h => by
    refine w546358 S _ _ _ _ (hAnd S _ _ _ _ (h x (List.mem_cons.2 (Or.inl rfl)))
      (w253472 S w546358 hAnd w590955 sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem w358047 : w708268 := by
  intro w763812 w920829 w002935 w855470 w791201 A d n ι _ _ K dep τ a hK hS V 𝒲 M w034648 hsum hM w417679
  obtain ⟨-, -, -, -, -, -, -, w546358, hAnd, -, w169809, w590955, -, w097063, -⟩ := w763812.w454235
  have hμ : 0 ≤ K.μ := hK.w837146
  have w601594 : ∀ x ∈ 𝒲, K.S.w953472 (w756867 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, w395727 ((P : ℕ) ^ n) a.F E (90 * K.π) →
        w919496.v560712 (A.red P (x.eval V.val)) (x.eval fun i => a.w411932 i.y i.s i.t (i.β * K.sig) P E) ≤
          w756867 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : w756867 x ≤ K.Q := (w346489 w756867 hx).trans hsum
    have w004267 : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.w695891 (by norm_num)
    have w240261 : w756867 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at w004267; omega
    have w602375 := (w855470 a hK hS).1 V.val (fun i => a.w411932 i.y i.s i.t (i.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (w689164.v783589.mono (fun i hi => ((w791201 a hK hS V).2 i hi).2) (w034648 x hx)) w240261
    exact w546358 K.S _ _ _ _ w602375.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have w264725 := w253472 K.S w546358 hAnd w590955 w756867 (4 * K.μ) _ 𝒲 w601594
  have hdvd := w097063 K.S M (K.Q * K.J) hM w417679
  have w713276 : K.S.w953472 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have w887369 := (w002935 K hK a.F a.F a.w975828 1 a.w024166 (fun α => (a.size α).2) (w920829 K dep τ hK hS).card.2.2).1
  obtain ⟨P, w755951, ⟨⟨w310906, w551916⟩, w158248⟩, E, hE⟩ :=
    w169809 K.S _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ w264725 hdvd) w713276) w887369) (hK.w259079 (by
      have h1 : ((𝒲.map w756867).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have h2 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.v321964 (i := 1) (j := 20) (by norm_num)) hK.w705503.le
        rw [pow_one] at this
        exact this.trans hK.w547924
      have h3 : 1 ≤ K.μ := hK.w284973
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.w189020 (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.w311877]) hμ
      linarith))
  refine ⟨P, w755951, w158248, w551916.1, E, hE.1, fun x hx => ?_⟩
  have hd := (w310906 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [hK.w987722.1])⟩
  have w573381 : w919496.val (A.red P (x.eval V.val)) = w919496.val (x.eval V.val) := A.w884336 P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.w654653 4) (hK.v321964 (by norm_num))
  rw [← w573381]
  refine (w919496.w318761 _ _).trans (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end w439130.E.w816080
