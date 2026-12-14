module

public import P.M29647

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w631581
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

structure v949032 (X P₀ : v287062 a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → v287062 a
  Q : ℝ → v287062 a
  w402789 : v874542 P₀ X
  base : ∀ t ∈ D, v874542 (E t) X
  w659434 : ∀ t ∈ D, v874542 (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, v874542 (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  w775305 : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → w087324 (E s) (E t) = w087324 (E s) (E s)
  bot : ∀ t ∈ D, t < lo → w087324 (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, w499469 P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace v949032
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : v287062 a} {lo : ℝ} {D : Set ℝ} (R : v949032 X P₀ lo D)
theorem w652589 {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : w087324 (R.E s) (R.E s) ≤ w087324 (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).w064953 (R.compat s hs t ht) (w863753 _)
  rwa [R.w775305 s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w907776 {t} (ht : t ∈ D) {W} (h₀ : v874542 P₀ W) (h : v874542 (R.E t) W) : v874542 (R.Q t) W :=
  (R.sum t ht).v670676 h₀ (w915175 h _)

theorem v403238 {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, w977758 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, v874542 (R.E (u k)) W) → v874542 Y W := by
  let G : ℕ → ℝ := fun k => w087324 (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.w652589 (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact w400360 _⟩
  have w680367 : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [w915120, R.w775305 _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := w645728 _ (fun m k => R.compat _ (hD m) _ (hD k)) w680367
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem w750599 (hD : Dense D) : ∃ R' : v949032 X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => w087324 (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu w913254 hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE w131366 using fun t => R.v403238 (hu t).antitone fun k => (w913254 t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (w913254 t k).2
  have w951289 : ∀ t k, t < u t k := fun t k => (w913254 t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have w930378 : ∀ t, ∀ d ∈ D, v874542 (E t) (R.E d) := fun t d hd => w131366 t _ fun k => R.compat _ (uD t k) d hd
  have w879939 : ∀ s t, v874542 (E s) (E t) := fun s t => w131366 s _ fun k => (w930378 t _ (uD s k)).symm
  have c₀ : ∀ t, v874542 (E t) P₀ := fun t => w131366 t _ fun k => R.w659434 _ (uD t k)
  have w144888 : ∀ t m k, v874542 (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    w152813 ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (w144888 t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => w863753 _) (hE t) (v506958 _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    w152813 (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (w951289 t k).le)) (fun _ _ => w863753 _)
      (fun _ k => R.compat d hd _ (uD t k)) (w144888 t) (v506958 _) (hE t)
  have w529693 : ∀ t, ∀ d ∈ D, t < d → w087324 (E t) (R.E d) = w087324 (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).w087324 _) ((hE t).w946482.congr'
      ((ev h).mono fun k hk => (R.w775305 _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → w087324 (E t) (E t) ≤ w087324 (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).w946482 ((ev h).mono fun k hk => R.w652589 (uD t k) hd hk.le)
  have hs : ∀ t, v874542 P₀ (((p : ℝ≥0) - 1) • E t) := fun t => w017564 (c₀ t).symm _
  have hQ : ∀ t, w977758 (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    w500075 (fun k => R.sum _ (uD t k)) (w467018 _) (v506958 _) (w589713 tendsto_const_nhds (hE t))
  have w576678 : ∀ t k, v874542 (R.Q (u t k)) X := fun t k => R.w907776 (uD t k) R.w402789 (R.base _ (uD t k))
  have w920079 : ∀ t m k, v874542 (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.w907776 (uD t m) (R.w907776 (uD t k) (w863753 _) (R.w659434 _ (uD t k))).symm
      (R.w907776 (uD t k) (R.w659434 _ (uD t m)).symm (w144888 t k m)).symm
  let R' : v949032 X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      w402789 := R.w402789
      base := fun t _ => w131366 t _ fun k => R.base _ (uD t k)
      w659434 := fun t _ => c₀ t
      compat := fun s _ t _ => w879939 s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.v419109 _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (w879939 s t)
      w775305 := fun s _ t _ h => by
        have := (hE t).w087324 (E s)
        simp only [w902473 _ (E s), w529693 s _ (uD t _) (h.trans_lt (w951289 t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (w400360 _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (w951289 t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => w467018 _
      lower := fun t _ =>
        w152813 (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (w863753 X).smul _ _)
          (fun _ k => w915175 (w576678 t k).symm _) (w920079 t)
          (w589713 ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (v506958 X)) (hQ t)
      upper := fun t _ h =>
        w152813 (.of_forall fun k => R.upper _ (uD t k) (h.trans (w951289 t k).le)) (w920079 t)
          (fun m _ => w017564 (w576678 t m) _) (fun _ _ => (w863753 X).smul _ _) (hQ t)
          (w589713 ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (v506958 X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.w652589 trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).w946482.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (w951289 t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end v949032

end w357961.w080701.w631581
