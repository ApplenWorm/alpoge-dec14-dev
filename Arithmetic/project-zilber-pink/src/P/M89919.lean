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
  fun _ _ h _ _ hab => h hab

private theorem w413314 {M : Type} [w855532 M] {K : Finset M} {u v : v257026 M} :
    w253013 K u v ↔ (fun n : K => u n) = fun n : K => v n := Iff.rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem w431582 (A : v257026 N' → v257026 N) : Setoid.comap A (⊤ : v973332 N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => trivial

omit [DecidableEq N] [DecidableEq N'] in
private theorem w591899 {t : ℝ} (ht : 0 < t) : w056483 A x t = Setoid.comap A (x t) :=
  w187229 _ ht

omit [DecidableEq N] in
theorem w789605 (h : x.w892331 I) (hA : w253013 J ≤ Setoid.comap A (w253013 I)) :
    (w056483 A x).v887503 ∧ (w056483 A x).w892331 J :=
  w353690 ((v698166 A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t => (h.left t).imp fun _ ⟨hε, hs⟩ =>
      ⟨hε, fun s hs' => congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht => (congrArg _ ht).trans (w431582 A))
    fun t ht => hA.trans (v698166 A (h.pos t ht))

theorem w641786 (I : Finset N) (b : (n : I) → Fin (w855532.size (n : N))) :
    (fun n : I => v973109 I b n) = b := by
  funext n
  simp [v973109]

theorem w416399 {ω : v257026 N} {b : (n : I) → Fin (w855532.size (n : N))} :
    w253013 I ω (v973109 I b) ↔ (fun n : I => ω n) = b := by
  rw [w413314, w641786]

theorem w976547 (I : Finset N) (ω : v257026 N) : w253013 I ω (v973109 I fun n => ω n) :=
  w416399.2 rfl

omit [DecidableEq N] in
theorem w287386 (J : Finset N') (A : v257026 N' → v257026 N) (Y : v973332 N) :
    w536605 J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (v973109 J a)) :=
  (w035656 J _).trans (w684151 fun _ _ => by
    simp only [Quotient.eq]
    rfl)

omit [DecidableEq N] in
theorem w165585 (J : Finset N') (A A' : v257026 N' → v257026 N) (Y : v973332 N) :
    w536605 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - w536605 J (Setoid.comap A' Y) =
      w589353 (fun a => Quotient.mk Y (A (v973109 J a))) fun a => Quotient.mk Y (A' (v973109 J a)) := by
  rw [w287386 J A' Y, w035656, w589353]
  congr 1
  exact w684151 fun _ _ => by
    simp only [Prod.ext_iff, Quotient.eq]
    rfl

theorem w022468 (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : v257026 N' → v257026 N) (Y : v973332 N), Y.w662836 I → w631387 J (fun ω => ¬ w253013 I (A ω) (A' ω)) ≤ δ →
      w938749 J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hF⟩ := w455721 (Fintype.card ((n : I) → Fin (w855532.size (n : N))))
    (pow_pos (half_pos hε) 2)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have key : ∀ B B' : v257026 N' → v257026 N, w631387 J (fun ω => ¬ w253013 I (B ω) (B' ω)) ≤ δ →
      √(w536605 J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - w536605 J (Setoid.comap B' Y)) ≤ ε / 2 := by
    intro B B' hB
    rw [w165585, Real.sqrt_le_left (half_pos hε).le]
    exact (hF _ _ (Finset.univ.image fun b => Quotient.mk Y (v973109 I b))
      (Finset.card_image_le.trans_eq Finset.card_univ)
      (fun a => Finset.mem_image.2 ⟨fun n : I => B (v973109 J a) n, Finset.mem_univ _,
        (Quotient.sound (hY (w976547 I _))).symm⟩)
      ((w344807 fun _ h hf => h (Quotient.sound (hY hf))).trans hB))
  have h2 := key A' A ((w262259 fun _ => not_congr ⟨(w253013 I).symm, (w253013 I).symm⟩).trans_le hp)
  rw [inf_comm] at h2
  unfold w938749
  linarith [key A A' hp]

theorem w669690 (m : w915910 N') (h : x.w892331 I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : v257026 N' → v257026 N),
      w253013 J ≤ Setoid.comap A (w253013 I) → w253013 J ≤ Setoid.comap A' (w253013 I) →
      w631387 J (fun ω => ¬ w253013 I (A ω) (A' ω)) ≤ δ →
      dist (m.F (w056483 A x)) (m.F (w056483 A' x)) ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, hg⟩ := w022468 (N' := N') I (div_pos hε hT)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  obtain ⟨c, o⟩ := w789605 h hA
  obtain ⟨c', o'⟩ := w789605 h hA'
  refine (v691460 m (T := max t₀ 1) (ε := ε / max t₀ 1) c c' o o' hT.le (fun t ht => ?_)
    fun t ht => ?_).trans_eq (by field_simp)
  · simp only [w591899 (hT.trans ht), w431582,
      top_unique (ht₀.symm.trans_le (h.mono ((le_max_left _ _).trans ht.le)))]
  · simp only [w591899 ht]
    exact hg J A A' (x t) (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem w941946 (A : v257026 N' → v257026 N) (g : Equiv.Perm (v257026 N')) (x : w142571 N) :
    (w056483 A x).move g = w056483 (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [w142571.move, w056483, v036057, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h => g.symm.injective h
  · simp only [w142571.move, w056483, v036057, ite_eq_right ht]
    rfl

theorem w451670 (J : Finset N') (A : v257026 N' → v257026 N) {Y : v973332 N} (hY : Y.w662836 I) :
    w536605 J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (w855532.size (n : N)))) := by
  rw [w287386]
  exact (w415776 (Z := fun a => fun n : I => A (v973109 J a) n)
    fun a a' h => Quotient.sound (hY h)).trans (w340130 _)

theorem w320901 (hx : x.v887503) (h : x.w892331 I) {x' : w142571 N} (hx' : x'.v887503) (h' : x'.w892331 I)
    {L : ℝ} (hL : ∀ t, 0 < t → w536605 I (x t) ≤ L) :
    w401833 I x x' = ∫ r in Set.Ioc 0 L, sSup (v834982 I x r) * sSup (v834982 I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (w536605 I (w253013 I))),
      sSup (v834982 I x r) * sSup (v834982 I x' r) = 0 := fun M r hr => by
    rw [Set.eq_empty_of_forall_notMem (s := v834982 I x r) fun t ⟨ht, w098450⟩ => hr.2 ⟨hr.1.1,
      le_min (w098450.trans (hL t ht)) (w098450.trans (w757052 I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [w401833, intervalIntegral.integral_of_le (w482438 _ _)]
  calc _ = ∫ r in Set.Ioc 0 (w536605 I (w253013 I)), sSup (v834982 I x r) * sSup (v834982 I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [w748756 hx h hr.1, w748756 hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

theorem w591225 (h : x.w892331 I) :
    AntitoneOn (fun r => sSup (v834982 I x r)) (Set.Ioi 0) := by
  intro r hr r' _ hrr'
  dsimp only
  rcases (v834982 I x r').eq_empty_or_nonempty with e | e
  · rw [e, Real.sSup_empty]
    exact w803453 r
  · exact csSup_le_csSup (w373457 h hr) e fun t ht => ⟨ht.1, hrr'.trans ht.2⟩

theorem w573521 (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (v834982 I x r) ≤ T :=
  Real.sSup_le (fun _ ht => w429418 h hT hr ht) h₀

private def w644019 (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (w855532.size (n : N')))) :
    Equiv.Perm (v257026 N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J => ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J => ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]
  right_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]

private theorem w943181 (e : Equiv.Perm ((n : J) → Fin (w855532.size (n : N'))))
    (ω : v257026 N') :
    (fun m : J => w644019 J e ω m) = e fun m : J => ω m := funext fun m => dite_eq_left m.2

theorem w856092 (A : v257026 N' → v257026 N) (hA' : w253013 J ≤ Setoid.comap A' (w253013 I)) :
    ∃ h, Renaming h J ∧ w631387 J (fun ω => ¬ w253013 I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (w855532.size (n : N)),
        |v780494 (fun a => (fun n : I => A (v973109 J a) n) = b) -
          v780494 fun a => (fun n : I => A' (v973109 J a) n) = b| := by
  obtain ⟨e, he⟩ := w220230 (fun a => fun n : I => A (v973109 J a) n)
    fun a => fun n : I => A' (v973109 J a) n
  refine ⟨w644019 J e.symm, ⟨fun ω => w359708.w741378.2 fun n hn => dite_eq_right hn, fun ω ω' hω =>
    w413314.2 (by rw [w943181, w943181, w413314.1 hω])⟩,
    (w262259 fun a => ?_).trans_le he⟩
  have h1 : w253013 I (A' ((w644019 J e.symm).symm (v973109 J a))) (A' (v973109 J (e a))) :=
    hA' (w416399.2 ((w943181 e _).trans (congrArg e (w641786 J a))))
  dsimp only
  rw [w413314, w413314.1 h1, eq_comm]

private theorem w531231 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (u : v257026 N)
    (b : (n : I) → Fin (w855532.size (n : N))) :
    (fun n : I => g.symm u n) = b ↔ (fun n : I => u n) = fun n : I => g (v973109 I b) n := by
  have key : ∀ v : v257026 N, (fun n : I => v n) = fun n : I => g (v973109 I fun n : I => g.symm v n) n :=
    fun v => by
      have := hg.2 _ _ (w976547 I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c => fun n : I => g (v973109 I c) n :=
    Finite.injective_iff_surjective.2 fun d => ⟨_, (key _).symm.trans (w641786 I d)⟩
  exact ⟨fun hb => hb ▸ key u, fun hu => inj ((key u).symm.trans hu)⟩
end w206673

variable {I : Finset v642603} {x x' : w142571 v642603}

theorem w020657 (k : ℕ) (x : w142571 v642603) : x.pull k = w056483 (v642603.approx k) x := rfl

theorem w820327 (k : ℕ) (h : x.w892331 I) : (x.pull k).v887503 ∧ (x.pull k).w892331 (v642603.v923614 k I) :=
  w789605 h (w148986 subset_rfl)

theorem w091683 (I : Finset v642603) (b : (n : I) → Fin (w855532.size (n : v642603))) :
    Tendsto (fun k => v780494 fun a => (fun n : I => v642603.approx k (v973109 (v642603.v923614 k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))) := by
  simpa only [w631387, w416399] using w522300 I (v973109 I b)

theorem w140902 {g : Equiv.Perm (v257026 v642603)} (hg : Renaming g I)
    (b : (n : I) → Fin (w855532.size (n : v642603))) :
    Tendsto (fun k => v780494 fun a =>
        (fun n : I => g.symm (v642603.approx k (v973109 (v642603.v923614 k I) a)) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))) :=
  (w091683 I fun n : I => g (v973109 I b) n).congr fun _ =>
    w262259 fun _ => (w531231 hg _ b).symm

theorem w004957 {Y : v973332 v642603} (hY : Y.w662836 I) :
    Tendsto (fun k => w536605 (v642603.v923614 k I) (Setoid.comap (v642603.approx k) Y)) atTop
      (𝓝 (w536605 I Y)) := by
  rw [w035656]
  refine (w689912 (fun k (a : (n : v642603.v923614 k I) → Fin (w855532.size (n : w656522))) =>
    fun n : I => v642603.approx k (v973109 (v642603.v923614 k I) a) n) (w091683 I)
    fun b => Quotient.mk Y (v973109 I b)).congr fun k => ?_
  rw [w287386]
  exact congrArg H <| funext fun _ => (Quotient.sound (hY (w976547 I _))).symm

theorem w205611 (h : x.w892331 I) {r : ℝ} (hr : r ∉ w536605 I '' Set.range x) :
    ∀ᶠ k in atTop, v834982 (v642603.v923614 k I) (x.pull k) r = v834982 I x r := by
  have w000881 : ∀ Y ∈ Set.range x ∩ {Y | v973332.w662836 Y I}, ∀ᶠ k in atTop,
      (r ≤ w536605 (v642603.v923614 k I) (Setoid.comap (v642603.approx k) Y) ↔ r ≤ w536605 I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e => hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ w536605 I (x t)) with hl | hl
    · exact ((w004957 hY).eventually (lt_mem_nhds hl)).mono fun k hk =>
        iff_of_true hk.le hl.le
    · exact ((w004957 hY).eventually (gt_mem_nhds hl)).mono fun k hk =>
        iff_of_false hk.not_ge hl.not_ge
  refine ((Filter.eventually_all_finite (h.finite.inter_of_left _)).2 w000881).mono fun k hk =>
    Set.ext fun t => ?_
  simp only [v834982, Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [w020657, w591899 ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

theorem v305056 (h : x.w892331 I) (h' : x'.w892331 I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  exact ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))),
    top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩

theorem w053655 (hx : x.v887503) (hx' : x'.v887503) (h : x.w892331 I) (h' : x'.w892331 I) :
    Tendsto (fun k => w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (w401833 I x x')) := by
  obtain ⟨T, hT, w254762, w445256⟩ := v305056 h h'
  set L := Real.log (Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))
  have top : ∀ {y : w142571 v642603}, y.w892331 I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (v834982 (v642603.v923614 k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr => by
    rw [Real.norm_of_nonneg (w803453 r)]
    exact w573521 (w820327 k hy).2.mono hT.le
      (by rw [w020657, w591899 hT, hyT, w431582]) hr
  have w766448 : ∀ {y : w142571 w656522} {J : Finset w656522}, y.w892331 J →
      AEMeasurable (fun r => sSup (v834982 J y r)) (volume.restrict (Set.Ioc 0 L)) := fun hy =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((w591225 hy).mono Set.Ioc_subset_Ioi_self)
  rw [w320901 hx h hx' h' (L := L) fun t ht => w451670 I id (h.pos t ht)]
  refine Tendsto.congr (fun k => (w320901 (w820327 k h).1 (w820327 k h).2
    (w820327 k h').1 (w820327 k h').2 (L := L) fun t ht => ?_).symm) ?_
  · rw [w020657, w591899 ht]
    exact w451670 _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T)
    (fun k => ((w766448 (w820327 k h).2).mul (w766448 (w820327 k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h w254762 k r hr.1) (top h' w445256 k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (w536605 I)).union
      (h'.finite.image (w536605 I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((w205611 h fun e => hr (Or.inl e)).and
      (w205611 h' fun e => hr (Or.inr e))).mono fun k hk => by
        simp only [hk.1, hk.2])

theorem w595061 {g : Equiv.Perm (v257026 v642603)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (v257026 w656522), (∀ k, Renaming (h k) (v642603.v923614 k I)) ∧
      Tendsto (fun k => w631387 (v642603.v923614 k I) fun ω =>
        ¬ w253013 I (g.symm (v642603.approx k ω)) (v642603.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k => w856092 (J := v642603.v923614 k I) (I := I)
    (fun ω => g.symm (v642603.approx k ω)) (w148986 (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k => w814336 _) hb ?_⟩
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ =>
    ((w140902 hg b).sub (w091683 I b)).abs

end w357961.w226869
