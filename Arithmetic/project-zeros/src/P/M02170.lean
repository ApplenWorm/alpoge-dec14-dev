module

public import P.M82553
public import P.M56219
public import P.M40553

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w108736

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter w920300.Filter.w052702

theorem w256254 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    w688599 p 1 X (fun _ => 1) (some 0) ∧ w555703 (1 : (ZMod p)[X]) X = 1 := by
  have hl : w555703 (1 : (ZMod p)[X]) X = 1 := w632659.w123757
  refine ⟨⟨isCoprime_one_left, hl.ge, fun v _ => ?_, ?_⟩, hl⟩
  · obtain ⟨h1, h2⟩ := w632659.w977583 (1 : (ZMod p)[X]) X _ (w632659.w671950 _)
    refine ⟨h1, ?_⟩
    rw [h2, hl, w632659.w397805]
  · rw [w632659.w977780, w632659.w671950]

theorem w651498 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (e : Fin 3 → ℕ) (d : ℕ) (hsum : ∑ v, e v = 2 * d + 1)
    (w286148 : ∀ v v', v ≠ v' → d < e v + e v') :
    ∃ (f g : (ZMod p)[X]) (e' : Fin 3 → ℕ) (t : v617641), w688599 p f g e' t ∧ (∀ v, e' v ≤ e v) ∧
      ∑ v, e v + 2 * w555703 f g + 1 ≤ 2 * ∑ v, e' v := by
  classical
  have w401818 : ∑ x ∈ w747023 p, e (w812163 p x) = 2 * d + 1 := by
    rw [w632659.w923632 (p := p) (fun v => e v)]; exact hsum
  have w974147 : ∀ x ∈ w747023 p, ∀ y ∈ w747023 p, x ≠ y → d < e (w812163 p x) + e (w812163 p y) := by
    intro x hx y hy hxy
    refine w286148 _ _ fun h => hxy ?_
    rw [← w632659.w013365 hx, ← w632659.w013365 hy, h]
  obtain ⟨f, g, hcop, w717103, w824242, c, hc, hN⟩ :=
    w920300.w209100.v074849 (w747023 p) (w632659.w724982 (p := p)) (fun x => e (w812163 p x)) d w401818 w974147
  obtain ⟨e', w681963⟩ : ∃ e' : Fin 3 → ℕ, ∀ v, e' v = e v - c (v617641.v500975 p (v253188 v)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := w632659.w505798 (p := p) (w689577 f g (v617641.v500975 p (some 0)))
  refine ⟨f, g, e', t, ⟨hcop, w717103, fun v w573381 => ?_, ?_⟩, fun v => by rw [w681963]; exact Nat.sub_le _ _, ?_⟩
  · rw [w681963] at w573381 ⊢
    have hlt : c (v617641.v500975 p (v253188 v)) < e (w812163 p (v617641.v500975 p (v253188 v))) := by
      rw [w632659.w098058 (p := p)]; omega
    obtain ⟨w107972, w472461⟩ := (hN _ (w632659.w983727 v)).2 hlt
    obtain ⟨h1, h2⟩ := w632659.w977583 f g _ w107972
    refine ⟨h1, ?_⟩
    rw [h2]
    rw [w632659.w098058 (p := p)] at w472461
    exact w472461
  · rw [ht, w632659.w977780]
  · have w133564 : ∑ x ∈ w747023 p, c x = ∑ v, c (v617641.v500975 p (v253188 v)) := by
      rw [← w632659.w923632 (p := p) (fun v => c (v617641.v500975 p (v253188 v)))]
      exact Finset.sum_congr rfl fun x hx => by rw [w632659.w013365 hx]
    have key : ∑ v, e v ≤ ∑ v, e' v + ∑ v, c (v617641.v500975 p (v253188 v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by rw [w681963]; omega
    rw [w133564] at hc
    omega

end w920300.Filter.w108736
