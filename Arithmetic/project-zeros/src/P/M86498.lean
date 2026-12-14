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

theorem w652589 {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    w087324 (R.E s) (R.E s) ≤ w087324 (R.E t) (R.E t) := by
  obtain ⟨W, hW⟩ := R.mono s hs t ht h
  have hc := R.compat s hs t ht
  have w448513 : v874542 W (R.E t) := hW.w748853 hc (w863753 _)
  linarith [hW.w087324 hc w448513, w448513.w190131, R.w775305 s hs t ht h]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w907776 {t} (ht : t ∈ D) {W} (h₀ : v874542 P₀ W) (h : v874542 (R.E t) W) :
    v874542 (R.Q t) W :=
  (R.sum t ht).v670676 h₀ (w915175 h _)
theorem v403238 {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, w977758 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, v874542 (R.E (u k)) W) → v874542 Y W := by
  have hu : CauchySeq fun k => w087324 (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.w652589 (hD _) (hD _) (hu' h)) ⟨0, by rintro _ ⟨k, rfl⟩; exact w400360 _⟩).cauchySeq
  have hd : ∀ m n, dist ((R.E (u m)).f 0) ((R.E (u n)).f 0) ^ 2 ≤
      dist (w087324 (R.E (u m)) (R.E (u m))) (w087324 (R.E (u n)) (R.E (u n))) := fun m n => by
    rw [w915120, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.w775305 _ (hD m) _ (hD n) h]
      exact le_abs.2 (Or.inr (by linarith))
    · rw [w902473 (R.E (u m)) (R.E (u n)), R.w775305 _ (hD n) _ (hD m) h]
      exact le_abs.2 (Or.inl (by linarith))
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ((hd m n).trans_lt (hN m hm n hn))⟩
  obtain ⟨Y, h₁, h₂, h₃⟩ := w645728 _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem w750599 (hD : Dense D) : ∃ R' : v949032 X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => w087324 (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hσ w404064 w795788 using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E' w745764 hc using fun t => R.v403238 (hσ t).antitone fun k => (w404064 t k).2
  have ev : ∀ t s, t < s → ∀ᶠ k in atTop, σ t k < s := fun t s h =>
    (w795788 t).eventually (gt_mem_nhds h)
  have hK : ∀ t, ∀ s ∈ D, t < s → w087324 (E' t) (E' t) ≤ w087324 (R.E s) (R.E s) := fun t s hs h =>
    le_of_tendsto (w745764 t).w946482 ((ev t s h).mono fun k hk => R.w652589 (w404064 t k).2 hs hk.le)
  have hmono : Monotone fun t => w087324 (E' t) (E' t) := fun t t' h =>
    ge_of_tendsto (w745764 t').w946482 (Eventually.of_forall fun k =>
      hK t _ (w404064 t' k).2 (h.trans_lt (w404064 t' k).1))
  have w879939 : ∀ t W, (∀ s ∈ D, v874542 (R.E s) W) → v874542 (E' t) W := fun t W h =>
    hc t W fun k => h _ (w404064 t k).2
  have w930378 : ∀ t t' m n, v874542 (R.E (σ t m)) (R.E (σ t' n)) := fun t t' m n =>
    R.compat _ (w404064 t m).2 _ (w404064 t' n).2
  have w530770 : ∀ s t, s < t → w087324 (E' s) (E' t) = w087324 (E' s) (E' s) := fun s t h => by
    have h₁ : ∀ r ∈ D, r < t → w087324 (E' t) (R.E r) = w087324 (R.E r) (R.E r) := fun r hr w098450 =>
      tendsto_nhds_unique ((w745764 t).w087324 _) (tendsto_const_nhds.congr fun k =>
        (R.w775305 r hr _ (w404064 t k).2 (w098450.trans (w404064 t k).1).le).symm.trans (w902473 _ _))
    exact tendsto_nhds_unique ((w745764 s).w087324 (E' t)) ((w745764 s).w946482.congr'
      ((ev s t h).mono fun k hk => (h₁ _ (w404064 s k).2 hk).symm.trans (w902473 _ _)))
  have w576678 : ∀ s ∈ D, v874542 (R.Q s) X := fun s hs => R.w907776 hs R.w402789 (R.base s hs)
  have w920079 : ∀ t m n, v874542 (R.Q (σ t m)) (R.Q (σ t n)) := fun t m n =>
    R.w907776 (w404064 t m).2 (R.w907776 (w404064 t n).2 (w863753 P₀) (R.w659434 _ (w404064 t n).2)).symm
      (R.w907776 (w404064 t n).2 (R.w659434 _ (w404064 t m).2).symm (w930378 t t n m)).symm
  have w593578 : ∀ t, v874542 P₀ (((p : ℝ≥0) - 1) • E' t) := fun t =>
    w017564 (w879939 t P₀ R.w659434).symm _
  have hQ : ∀ t, w977758 (fun k => R.Q (σ t k)) (P₀.box _ (w593578 t)) := fun t =>
    w500075 (fun k => R.sum _ (w404064 t k).2) (w467018 _) (v506958 P₀)
      (w589713 tendsto_const_nhds (w745764 t))
  refine ⟨⟨E', fun t => P₀.box _ (w593578 t), R.w402789, fun t _ => w879939 t X R.base,
    fun t _ => w879939 t P₀ R.w659434, fun s _ t _ => w879939 s _ fun r hr =>
      (w879939 t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_,
    fun s _ t _ h => h.eq_or_lt.elim (fun e => by rw [e]) (w530770 s t), fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => w467018 _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact Le.v419109 _
    exact w152813 ((ev s t h).mono fun k hk =>
      R.mono _ (w404064 s k).2 _ (w404064 t k).2 (hk.trans (w404064 t k).1).le)
      (w930378 s s) (w930378 s t) (w930378 t t) (w745764 s) (w745764 t)
  · exact tendsto_nhds_unique (w745764 t).w946482 (tendsto_const_nhds.congr'
      ((ev t lo h).mono fun k hk => (R.bot _ (w404064 t k).2 hk).symm))
  · have e := fun k => R.top _ (w404064 t k).2 (h.trans (w404064 t k).1.le)
    exact ⟨tendsto_nhds_unique (w745764 t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (w745764 t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact w152813 (Eventually.of_forall fun k => R.lower _ (w404064 t k).2)
      (fun _ _ => (w863753 X).smul _ _)
      (fun _ n => w915175 (w576678 _ (w404064 t n).2).symm _) (w920079 t)
      (w589713 ((continuous_real_toNNReal.tendsto _).comp ((w795788 t).min tendsto_const_nhds))
        (v506958 X)) (hQ t)
  · exact w152813 (Eventually.of_forall fun k => R.upper _ (w404064 t k).2 (h.trans (w404064 t k).1.le))
      (w920079 t) (fun m _ => w017564 (w576678 _ (w404064 t m).2) _)
      (fun _ _ => (w863753 X).smul _ _) (hQ t)
      (w589713 ((continuous_real_toNNReal.tendsto _).comp ((w795788 t).const_mul _)) (v506958 X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' =>
    hb.trans_le (hmono ht'), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((w745764 t).w946482.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (w404064 t k).1)] with t' ht'
  exact (hK t' _ (w404064 t k).2 ht').trans_lt hk
end v949032

end w357961.w080701.w631581
