module

public import P.M52896
public import P.M07601

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace w357961.w226869
open w142571 w932335
set_option warn.classDefReducibility false

section w206673
variable {N N' : Type} [w855532 N] [DecidableEq N] [w855532 N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : w142571 N} {A A' : v257026 N' → v257026 N}

def w056483 (A : v257026 N' → v257026 N) (x : w142571 N) : w142571 N' := v036057 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem v698166 (A : v257026 N' → v257026 N) : Monotone (Setoid.comap A : v973332 N → v973332 N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem w789605 (h : x.w892331 I) (hA : w253013 J ≤ Setoid.comap A (w253013 I)) :
    (w056483 A x).v887503 ∧ (w056483 A x).w892331 J := by
  refine w353690 ((v698166 A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (v698166 A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem w641786 (I : Finset N) (b : (n : I) → Fin (w855532.size (n : N))) :
    (fun n : I => v973109 I b n) = b := funext fun n => dite_eq_left n.2

theorem w416399 {ω : v257026 N} {b : (n : I) → Fin (w855532.size (n : N))} :
    w253013 I ω (v973109 I b) ↔ (fun n : I => ω n) = b := by
  rw [w253013, Setoid.ker_def, w641786]

theorem w976547 (I : Finset N) (ω : v257026 N) : w253013 I ω (v973109 I fun n => ω n) :=
  w416399.2 rfl

omit [DecidableEq N] in
theorem w287386 (J : Finset N') (A : v257026 N' → v257026 N) (Y : v973332 N) :
    w536605 J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (v973109 J a)) := by
  rw [w035656]
  exact w684151 fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem w165585 (J : Finset N') (A A' : v257026 N' → v257026 N) (Y : v973332 N) :
    w536605 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - w536605 J (Setoid.comap A' Y) =
      w589353 (fun a => Quotient.mk Y (A (v973109 J a))) fun a => Quotient.mk Y (A' (v973109 J a)) := by
  rw [w589353, w287386 J A', w035656]
  congr 1
  refine w684151 fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem w022468 (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : v257026 N' → v257026 N) (Y : v973332 N), Y.w662836 I → w631387 J (fun ω => ¬ w253013 I (A ω) (A' ω)) ≤ δ →
      w938749 J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := w455721 (Fintype.card ((n : I) → Fin (w855532.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have w755921 : ∀ A A' : v257026 N' → v257026 N, w631387 J (fun ω => ¬ w253013 I (A ω) (A' ω)) ≤ δ →
      √(w536605 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - w536605 J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, w165585]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (v973109 I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (w976547 I _))).symm⟩)
      ((w344807 fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := w755921 A A' hp
  have h₂ := w755921 A' A ((w344807 fun a ne e => ne ((w253013 I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [w938749]
  linarith

theorem w669690 (m : w915910 N') (h : x.w892331 I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : v257026 N' → v257026 N), w253013 J ≤ Setoid.comap A (w253013 I) → w253013 J ≤ Setoid.comap A' (w253013 I) →
      w631387 J (fun ω => ¬ w253013 I (A ω) (A' ω)) ≤ δ → dist (m.F (w056483 A x)) (m.F (w056483 A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := w022468 (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine v691460 m (w789605 h hA).1 (w789605 h hA').1 (w789605 h hA).2 (w789605 h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [w056483, w056483, w187229 _ (pos.trans ht), w187229 _ (pos.trans ht), this]
    rfl
  · rw [w056483, w056483, w187229 _ ht, w187229 _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem w941946 (A : v257026 N' → v257026 N) (g : Equiv.Perm (v257026 N')) (x : w142571 N) :
    (w056483 A x).move g = w056483 (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [w142571.move, w056483, v036057, ht, ite_true]
    exact (w359708.w627128 g).map_bot
  · rw [w142571.move, w056483, w056483, w187229 _ ht, w187229 _ ht]; rfl

theorem w451670 (J : Finset N') (A : v257026 N' → v257026 N) {Y : v973332 N} (hY : Y.w662836 I) :
    w536605 J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (w855532.size (n : N)))) := by
  rw [w287386]
  refine (w415776 (Z := fun a (n : I) => A (v973109 J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact w340130 _

theorem w320901 (hx : x.v887503) (h : x.w892331 I) {x' : w142571 N} (hx' : x'.v887503) (h' : x'.w892331 I) {L : ℝ}
    (hL : ∀ t, 0 < t → w536605 I (x t) ≤ L) :
    w401833 I x x' = ∫ r in Set.Ioc 0 L, sSup (v834982 I x r) * sSup (v834982 I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → w536605 I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (v834982 I x r) * sSup (v834982 I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (v834982 I x r) * sSup (v834982 I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : v834982 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => w757052 I (h.pos t ht), w401833,
    intervalIntegral.integral_of_le (w482438 _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [w748756 hx h hr.1, w748756 hx' h' hr.1]

theorem w591225 (h : x.w892331 I) : AntitoneOn (fun r => sSup (v834982 I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (w373457 h hr) ⟨ht.1, le.trans ht.2⟩) (w803453 r)

theorem w573521 (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (v834982 I x r) ≤ T := Real.sSup_le (fun _ ht => w429418 h hT hr ht) h₀

theorem w856092 (A : v257026 N' → v257026 N) (hA' : w253013 J ≤ Setoid.comap A' (w253013 I)) :
    ∃ h, Renaming h J ∧ w631387 J (fun ω => ¬ w253013 I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (w855532.size (n : N)), |v780494 (fun a => (fun n : I => A (v973109 J a) n) = b) -
        v780494 fun a => (fun n : I => A' (v973109 J a) n) = b| := by
  obtain ⟨e, he⟩ := w220230 (fun a (n : I) => A (v973109 J a) n) fun a (n : I) => A' (v973109 J a) n
  obtain ⟨h, w876644, hh⟩ := w707871 J e
  have key : ∀ a, ¬ w253013 I (A (v973109 J a)) (A' (h (v973109 J a))) →
      (fun n : I => A' (v973109 J (e a)) n) ≠ fun n : I => A (v973109 J a) n := fun a ne eq => by
    have h₁ : w253013 J (h (v973109 J a)) (v973109 J (e a)) :=
      w416399.2 (funext fun n => by rw [hh, w641786])
    have h₂ : w253013 I (A' (v973109 J (e a))) (A (v973109 J a)) := eq
    exact ne ((w253013 I).symm ((w253013 I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, w876644.v308409, (w344807 key).trans he⟩
end w206673

variable {I : Finset v642603} {x x' : w142571 v642603}

theorem w020657 (k : ℕ) (x : w142571 v642603) : x.pull k = w056483 (v642603.approx k) x := rfl

theorem w820327 (k : ℕ) (h : x.w892331 I) : (x.pull k).v887503 ∧ (x.pull k).w892331 (v642603.v923614 k I) :=
  w789605 h (w148986 subset_rfl)

theorem w091683 (I : Finset v642603) (b : (n : I) → Fin (w855532.size (n : v642603))) :
    Tendsto (fun k => v780494 fun a => (fun n : I => v642603.approx k (v973109 (v642603.v923614 k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))) :=
  (w522300 I (v973109 I b)).congr fun _ => w262259 fun _ => w416399

theorem w140902 {g : Equiv.Perm (v257026 v642603)} (hg : Renaming g I)
    (b : (n : I) → Fin (w855532.size (n : v642603))) :
    Tendsto (fun k => v780494 fun a => (fun n : I => g.symm (v642603.approx k (v973109 (v642603.v923614 k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))) := by
  refine (w522300 I (g (v973109 I b))).congr fun k => w262259 fun a => .trans ?_ w416399
  exact ⟨fun e => by simpa using hg.v308409.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem w004957 {Y : v973332 v642603} (hY : Y.w662836 I) :
    Tendsto (fun k => w536605 (v642603.v923614 k I) (Setoid.comap (v642603.approx k) Y)) atTop (𝓝 (w536605 I Y)) := by
  rw [w035656 I Y]
  refine (w689912 _ (w091683 I) fun b => Quotient.mk Y (v973109 I b)).congr fun k => ?_
  rw [w287386]
  congr 1
  exact funext fun a => (Quotient.sound (hY (w976547 I _))).symm

theorem w205611 (h : x.w892331 I) {r : ℝ} (hr : r ∉ w536605 I '' Set.range x) :
    ∀ᶠ k in atTop, v834982 (v642603.v923614 k I) (x.pull k) r = v834982 I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, v973332.w662836 Y I →
      (r ≤ w536605 (v642603.v923614 k I) (Setoid.comap (v642603.approx k) Y) ↔ r ≤ w536605 I Y) := fun Y hY => by
    by_cases on : v973332.w662836 Y I
    · rcases lt_or_gt_of_ne (show r ≠ w536605 I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((w004957 on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((w004957 on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k w937026 => absurd w937026 on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [w020657, w056483, w187229 _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem v305056 (h : x.w892331 I) (h' : x'.w892331 I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem w053655 (hx : x.v887503) (hx' : x'.v887503) (h : x.w892331 I) (h' : x'.w892331 I) :
    Tendsto (fun k => w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (w401833 I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))
  obtain ⟨T, hT, top, top'⟩ := v305056 h h'
  have bound : ∀ {y : w142571 v642603}, y.w892331 I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (v834982 (v642603.v923614 k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (w803453 r)]
    exact w573521 (w820327 k hy).2.mono hT.le (by rw [w020657, w056483, w187229 _ hT, e]; rfl) hr
  have w766448 : ∀ {y : w142571 v642603}, y.w892331 I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (v834982 (v642603.v923614 k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((w591225 (w820327 k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [w320901 (L := L) hx h hx' h' fun t ht => w451670 I id (h.pos t ht)]
  simp only [fun k => w320901 (L := L) (w820327 k h).1 (w820327 k h).2 (w820327 k h').1
    (w820327 k h').2 fun t ht => by rw [w020657, w056483, w187229 _ ht]; exact w451670 _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (w766448 h k).mul (w766448 h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (w536605 I)).union (h'.finite.image (w536605 I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [w205611 h hr.1, w205611 h' hr.2] with k e e'
    rw [e, e']

theorem w595061 {g : Equiv.Perm (v257026 v642603)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (v257026 w656522), (∀ k, Renaming (h k) (v642603.v923614 k I)) ∧
      Tendsto (fun k => w631387 (v642603.v923614 k I) fun ω =>
        ¬ w253013 I (g.symm (v642603.approx k ω)) (v642603.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h w876644 le using fun k => w856092 (g.symm ∘ v642603.approx k)
    (w148986 (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((w140902 hg b).sub (w091683 I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, w876644, squeeze_zero (fun k => w814336 _) le lim⟩

end w357961.w226869
