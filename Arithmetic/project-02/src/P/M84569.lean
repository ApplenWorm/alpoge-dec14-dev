import P.M28213
import P.M92295
import P.M98765

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w494574.w561867
open w439130.w705092.Order w439130.w705092.v256363 w439130.w705092.w823593 Complex w704017

variable {k d n : ℕ}


private lemma w900905 {E : Set ℝ} (hE : E.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ E, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hE.sdiff (t := {c})).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs w890153 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, w890153⟩

private lemma w680276 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    v394181 (insert i P) = v394181 P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [v394181, v333374]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private lemma w023552 (hW : w014962) (w513829 : w924574) (hP : w734492) (Q : w653334 k d n)
    (u : w514595 k (d + 2) n) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop} (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable)
    (w752278 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (w557215 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4))
    (p : Fin (d + n + 2)) (hp : Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (Q.S.Y (v388146 (Q.ε' u p) j) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  classical
  have hk : 0 < k := Q.pos
  have w485400 := ((w513829 k d n Q).2 u).2.2
  have w338499 := hW (d + n) (Fin k) (Q.ε' u)
  have w153808 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.re - β₀.re ∧ T.re - β₀.re < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (T - β₀)) h)
  have w118760 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.im - β₀.im ∧ T.im - β₀.im < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (T - β₀)) h)
  have w800715 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, w799124 u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hAx hxB hxl
    have hadm : w668408 u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hAx, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by simp only; linarith⟩ fun hm => ?_
        have := (w153808 hm).1
        simp only at this
        linarith
      · refine hreg _ ⟨hx'.1, le_trans hx'.2 hxB⟩ fun hm => ?_
        have := (w118760 hm).1
        simp only at this
        linarith
    have key : ∀ S : Finset (Fin (d + n + 2)), (∀ q ∈ S, (Q.R'.y (Q.all u) q).re ∈
        Ioo (β₀.re - r / 2) x ∧ (Q.R'.y (Q.all u) q).im < β₀.im - r / 2) → v394181 S = 1 := by
      intro S hS
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨h1, h2⟩ := hS q hq
        have hb := w557215 q ⟨h1.1.le, by linarith [h1.2]⟩
        have := (w118760 hb).1
        linarith
      subst this
      simp [v394181, v333374]
    ext v
    rw [w485400 _ _ _ v hadm, key _ fun q hq => by simpa using hq, (w338499 v).2.1]
    rfl
  have hfin : {T | ¬(u.1.1.F T).Separable}.Finite := ((hP k (d + 2) hk).2.2 u.1.1).2.1
  set w056195 : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range (Q.R'.y (Q.all u)) with w502759
  have w179044 : w056195.Finite := hfin.union (finite_range _)
  set c := (Q.R'.y (Q.all u) p).re with hc
  set e := (Q.R'.y (Q.all u) p).im with he
  obtain ⟨δ, hδ, w328243⟩ := w900905 (w179044.image Complex.re) c
  obtain ⟨η, hη, w427851⟩ := w900905 (w179044.image Complex.im) e
  set δ' := min (δ / 2) (r / 8) with w472162
  set η' := min (η / 2) (r / 8) with w018422
  have w604623 : 0 < δ' := lt_min (by linarith) (by linarith)
  have w731433 : 0 < η' := lt_min (by linarith) (by linarith)
  have w059560 : δ' ≤ δ / 2 := min_le_left _ _
  have w284668 : δ' ≤ r / 8 := min_le_right _ _
  have w502804 : η' ≤ η / 2 := min_le_left _ _
  have w496868 : η' ≤ r / 8 := min_le_right _ _
  have w180670 := w153808 hp
  have w982047 := w118760 hp
  have w875314 : ∀ T ∈ w056195, |T.re - c| < δ → T.re = c := by
    intro T hT hlt
    by_contra w713276
    have := w328243 _ ⟨T, hT, rfl⟩ w713276
    linarith
  have w405492 : ∀ T ∈ w056195, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra w713276
    have := w427851 _ ⟨T, hT, rfl⟩ w713276
    linarith
  have w706694 : ∀ x, x ≠ c → |x - c| < δ → ∀ τ, w799124 u.1.1 x τ := by
    intro x hxc w319412 τ
    by_contra hT
    exact hxc (w875314 ⟨x, τ⟩ (Or.inl hT) w319412)
  have hadm : ∀ h, h ≠ e → |h - e| < η → w668408 u.1.1 (c - δ') (c + δ') h := by
    intro h w805536 w356085
    refine ⟨by linarith, fun τ => ⟨w706694 _ (by linarith) ?_ τ, w706694 _ (by linarith) ?_ τ⟩, fun x _ => ?_⟩
    · rw [show c - δ' - c = -δ' by ring, abs_neg, abs_of_pos w604623]; linarith
    · rw [show c + δ' - c = δ' by ring, abs_of_pos w604623]; linarith
    · by_contra hT
      exact w805536 (w405492 ⟨x, h⟩ (Or.inl hT) w356085)
  have w671926 : w668408 u.1.1 (c - δ') (c + δ') (e - η') :=
    hadm _ (by linarith) (by rw [show e - η' - e = -η' by ring, abs_neg, abs_of_pos w731433]; linarith)
  have hA1 : w668408 u.1.1 (c - δ') (c + δ') (e + η') :=
    hadm _ (by linarith) (by rw [show e + η' - e = η' by ring, abs_of_pos w731433]; linarith)
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun q q' h =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [h])
  have hcol : ∀ q, (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') → (Q.R'.y (Q.all u) q).re = c :=
    fun q hq => w875314 _ (Or.inr ⟨q, rfl⟩) (abs_sub_lt_iff.2 ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hsplit : ∀ S₁ S₀ : Finset (Fin (d + n + 2)),
      (∀ q, q ∈ S₁ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e + η') →
      (∀ q, q ∈ S₀ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e - η') →
      v394181 S₁ = v394181 S₀ * gen p := by
    intro S₁ S₀ h1 h0
    have hlt : ∀ q ∈ S₀, q < p := by
      intro q hq
      obtain ⟨w094685, w423175⟩ := (h0 q).1 hq
      apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hcol q w094685, by simp only; linarith⟩)
    have w627888 : S₁ = insert p S₀ := by
      ext q
      rw [Finset.mem_insert, h1, h0]
      constructor
      · rintro ⟨w094685, w423175⟩
        by_cases w221290 : (Q.R'.y (Q.all u) q).im = e
        · exact Or.inl (hinj (Complex.ext (hcol q w094685) w221290))
        · refine Or.inr ⟨w094685, ?_⟩
          by_contra w112245
          have h3 := w427851 _ ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩ w221290
          have h4 : |(Q.R'.y (Q.all u) q).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          linarith
      · rintro (rfl | ⟨w094685, w423175⟩)
        · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        · exact ⟨w094685, by linarith⟩
    rw [w627888, w680276 hlt]
  have hM : ∀ v, Q.S.M u.1.1 (c - δ') (c + δ') (e + η') v =
      v388146 (Q.ε' u p) (Q.S.M u.1.1 (c - δ') (c + δ') (e - η') v) := by
    intro v
    rw [w485400 _ _ _ v hA1, w485400 _ _ _ v w671926, hsplit _ _ (fun q => ?_) (fun q => ?_),
      (((w338499 v).2.2.2.2 _).1 _).1, ((w338499 _).2.2.2.1 p).1]
    · simp
    · simp
  have hx : β₀.re - r / 2 ≤ c - δ' := by linarith
  have hx' : c + δ' ≤ β₀.re + r / 2 := by linarith
  have e1 := w385260 Q.S u.1.1 hr hsep hreg w752278 w800715 hx hx' hA1
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  have e0 := w385260 Q.S u.1.1 hr hsep hreg w752278 w800715 hx hx' w671926
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  rw [hM, Equiv.apply_symm_apply] at e1
  rw [Equiv.apply_symm_apply] at e0
  exact e1.trans e0.symm

private lemma w803717 {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Ioo (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private lemma w179783 {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (w795422 : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ δ > 0, ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
  have w000881 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
    refine (eventually_all_finset _).2 fun t ht => ?_
    have h := w795422 t (Finset.mem_range.1 ht)
    have hm : (0 : ℝ) < min ((β t).re - a t) (a (t + 1) - (β t).re) := lt_min (by linarith [h.1]) (by linarith [h.2])
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
    exact ⟨by linarith [hδ.2, min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)],
      by linarith [hδ.2, min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]⟩
  obtain ⟨δ, h1, h2⟩ := (w000881.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun t ht => h1 t (Finset.mem_range.2 ht)⟩

private lemma w602879 (T β : ℂ) : |T.re - β.re| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private lemma w695778 (T β : ℂ) : |T.im - β.im| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

private lemma w767301 {D : ℕ} (S : Finset (Fin D)) (h : S = ∅) : v394181 S = 1 := by
  subst h
  simp [v394181, v333374]

private lemma w167926 (i : Fin n) :
    Continuous fun w : w490443 k d n => (w.1.F (w.2 i).1).eval (w.2 i).2 := by
  simp only [w827112.w301692]
  fun_prop

private lemma w311656 (w265778 : w897473) (w513829 : w924574) (Q : w653334 k d n)
    {u₀ : w490443 k (d + 2) n} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (w469651 : v916798 u₀.1 L a β)
    (w167635 : ∀ i, ∃ t < L, (u₀.2 i).1 = β t) {δ : ℝ} (hδ : 0 < δ)
    (w865852 : ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) {t : ℕ} (ht : t < L) :
    ∀ᶠ w in 𝓝 u₀, ∀ (u : w514595 k (d + 2) n), u.1 = w → ∀ col i i',
      w828779 (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t → col (Q.m u i') = t →
      ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ v121055 {p | col p = t}, v380217 (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
        u₀.2 i = u₀.2 i' := by
  have hk : 0 < k := Q.pos
  have hP : w734492 := w265778.w972456
  have hW : w014962 := w265778.w246779.w649264
  set β₀ := β t with hβ₀
  set P : ℂ → Prop := fun z => (u₀.1.F β₀).IsRoot z with w799076
  have hfin : {z | P z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (((hP k (d + 2) hk).2.2 u₀.1).1 β₀).1.ne_zero
  obtain ⟨ρ, hρ, hsep⟩ := w034299 hfin
  have hroots := w243010 w265778.w130481 hk u₀.1 β₀ hρ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hroots
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hroots
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  set r := min r₁ δ with hr
  have hr0 : 0 < r := lt_min hr₁ hδ
  have w389663 : r ≤ r₁ := min_le_left _ _
  have w197401 : r ≤ δ := min_le_right _ _
  set ε₀ := min (min (r / 4) δ) ρ with hε₀
  have w417085 : 0 < ε₀ := lt_min (lt_min (by linarith) hδ) hρ
  have hε₁ : ε₀ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have w534038 : ε₀ ≤ ρ := min_le_right _ _
  have w926895 : ∀ᶠ w : w490443 k (d + 2) n in 𝓝 u₀, pa w.1 := (continuous_fst.tendsto u₀).eventually hpa
  have E2 : ∀ᶠ w : w490443 k (d + 2) n in 𝓝 u₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) →
      T ∉ ball β₀ (r / 4) → (w.1.F T).Separable :=
    (continuous_fst.tendsto u₀).eventually (w503850 hP hk w469651 t (by linarith))
  have w209888 : ∀ᶠ w : w490443 k (d + 2) n in 𝓝 u₀, ∀ i, dist (w.2 i) (u₀.2 i) < ε₀ :=
    eventually_all.2 fun i => ((((continuous_apply i).comp continuous_snd).tendsto u₀).eventually
      (ball_mem_nhds _ w417085)).mono fun w hw => mem_ball.1 hw
  have w608183 : ∀ᶠ w : w490443 k (d + 2) n in 𝓝 u₀, ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 →
      (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2 := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · exact Eventually.of_forall fun _ _ => h0
    · have w918091 : (u₀.1.F (u₀.2 i).1).eval (u₀.2 i).2 ≠ 0 := h0
      exact ((w167926 (k := k) (d := d + 2) i).continuousAt.eventually_ne w918091).mono
        fun w hw hr => absurd hr hw
  filter_upwards [w926895, E2, w209888, w608183] with w h1 h2 h3 h4
  intro u huw col i i' hcol hi hi' v w573381 g hg hd
  subst huw
  have hA : a t + δ < β₀.re ∧ β₀.re + δ < a (t + 1) := w865852 t ht
  have hfst : ∀ i₀, dist (u.1.2 i₀).1 (u₀.2 i₀).1 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_left _ _) this
  have hsnd : ∀ i₀, dist (u.1.2 i₀).2 (u₀.2 i₀).2 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_right _ _) this
  have w015246 : ∀ i₀, (Q.R'.y (Q.all u) (Q.m u i₀)).re ∈ Ioo (a t) (a (t + 1)) →
      (u₀.2 i₀).1 = β₀ ∧ (u.1.2 i₀).1 ∈ ball β₀ (r / 4) := by
    intro i₀ w795422
    obtain ⟨s, hs, w671154⟩ := w167635 i₀
    have w110546 := w602879 (u.1.2 i₀).1 (u₀.2 i₀).1
    have hds := w865852 s hs
    rw [w671154] at w110546
    have w660186 : (u.1.2 i₀).1.re ∈ Ioo (a s) (a (s + 1)) := by
      have := hfst i₀
      rw [w671154] at this
      constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt w110546 (lt_of_lt_of_le this hε₂))]
    rw [(Q.point u i₀).1] at w795422
    have hst : s = t := w803717 w469651.1 w660186 w795422
    rw [hst] at w671154
    refine ⟨w671154, ?_⟩
    rw [mem_ball]
    have := hfst i₀
    rw [w671154] at this
    exact lt_of_lt_of_le this hε₁

  have w557215 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Ioo (a t) (a (t + 1)) → Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := by
    intro p w795422
    by_cases hj : p ∈ range (Q.j u)
    · obtain ⟨i₀, rfl⟩ := hj
      rw [Q.branch u i₀] at w795422 ⊢
      by_contra hb
      exact (Q.edges u.w482450).2.1 i₀ (h2 _ (Ioo_subset_Icc_self w795422) hb)
    · obtain ⟨i₀, rfl⟩ := (Q.cover u p).1 hj
      have := (w015246 i₀ w795422).2
      rwa [(Q.point u i₀).1]
  have hsq : ∀ x, x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → x ∈ Ioo (a t) (a (t + 1)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable := fun T hT hb => h2 T (Ioo_subset_Icc_self (hsq _ hT)) hb
  have w356937 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := fun p hp => w557215 p (hsq _ hp)
  have w752278 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ :=
    fun T hT Y hY => hpab h1 (hball T (ball_subset_ball w389663 hT)) Y hY
  have w800715 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, w799124 u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hx1 hx2 hxl
    have hadm : w668408 u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hx1, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by linarith⟩ fun hb => ?_
        have := w602879 ⟨β₀.re - r / 2, τ⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
      · refine hreg _ ⟨hx'.1, hx'.2.trans hx2⟩ fun hb => ?_
        have := w695778 ⟨x', β₀.im - r / 2⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
    refine Equiv.ext fun v => ?_
    rw [((w513829 k d n Q).2 u).2.2 _ _ _ v hadm, w767301 _ (Finset.eq_empty_of_forall_notMem fun p hp => ?_)]
    · simpa using (hW (d + n) (Fin k) (Q.ε' u) v).2.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hb := w356937 p ⟨hp.1.1.le, hp.1.2.le.trans hx2⟩
      have := w695778 (Q.R'.y (Q.all u) p) β₀
      rw [mem_ball] at hb
      linarith [(abs_lt.1 (lt_of_le_of_lt this hb)).1, hp.2]
  have hsub : ∀ g ∈ v121055 ({p | col p = t} : Finset (Fin (d + n + 2))), ∀ j z, P z →
      (dist (Q.S.Y (v380217 (Q.ε' u) j g) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
        dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro j z hz
      rw [((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.1 p).1]
      refine w023552 hW w513829 hP Q u hr0 hsep hreg w752278 w356937 p ?_ j hz
      have hcp : col p = t := by simpa using hp
      apply w557215
      have := (hcol.2 p).2
      rwa [hcp] at this
    | one =>
      intro j z hz
      rw [(hW (d + n) (Fin k) (Q.ε' u) j).2.1]
    | mul x y _ _ hx hy =>
      intro j z hz
      rw [(((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x).1 y).1, hy _ _ hz, hx _ _ hz]
    | inv x _ hx =>
      intro j z hz
      have e : v380217 (Q.ε' u) (v380217 (Q.ε' u) j x⁻¹) x = j := by
        rw [← (((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x⁻¹).1 x).1, inv_mul_cancel,
          (hW (d + n) (Fin k) (Q.ε' u) j).2.1]
      have := hx (v380217 (Q.ε' u) j x⁻¹) z hz
      rw [e] at this
      exact this.symm
  obtain ⟨-, w554971, w731994, w513758⟩ := (Q.point u i)
  obtain ⟨-, w958925, w544552, w881823⟩ := (Q.point u i')
  have w011100 : (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i)).2
    rwa [hi] at this
  have w775487 : (Q.R'.y (Q.all u) (Q.m u i')).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i')).2
    rwa [hi'] at this
  obtain ⟨hTi, w521748⟩ := w015246 i w011100
  obtain ⟨w632190, w329337⟩ := w015246 i' w775487
  have hv' : v = w554971 := by
    rw [w513758] at w573381
    simpa using w573381
  have hd' : v380217 (Q.ε' u) v g = w958925 := by
    rw [w881823] at hd
    simpa using hd
  have hPi : P (u₀.2 i).2 := by
    have := h4 i (u.2.2.1 i).2.2
    rwa [hTi] at this
  have w713307 : P (u₀.2 i').2 := by
    have := h4 i' (u.2.2.1 i').2.2
    rwa [w632190] at this
  have r1 := w389420 Q.S u.1.1 hk hr0 hP hsep hreg w752278 w800715 w521748 w731994 hPi
    ((hsnd i).trans_le w534038)
  have r2 := w389420 Q.S u.1.1 hk hr0 hP hsep hreg w752278 w800715 w329337 w544552 w713307
    ((hsnd i').trans_le w534038)
  have w080042 := (hsub g hg w554971 _ hPi).2 r1
  rw [← hv', hd'] at w080042
  have hz : (u₀.2 i).2 = (u₀.2 i').2 := by
    by_contra w713276
    have h5 := hsep _ _ hPi w713307 w713276
    have w911673 := dist_triangle_left (u₀.2 i).2 (u₀.2 i').2 (Q.S.Y w958925 (u.1.1, β₀.re - r / 2, β₀.im - r / 2))
    linarith
  exact Prod.ext (hTi.trans w632190.symm) hz

theorem w536306 : w592747 := by
  intro w265778 _ w513829 _ k d n Q u₀ L a β w965095
  obtain ⟨w469651, w167635⟩ := w965095
  obtain ⟨δ, hδ, w865852⟩ := w179783 w469651.2.1
  refine ⟨_, (eventually_all_finset (Finset.range L)).2 fun t ht =>
    w311656 w265778 w513829 Q w469651 w167635 hδ w865852 (Finset.mem_range.1 ht), ?_⟩
  intro u hu col t i i' hcol hi hi' v w573381 g hg hd
  have ht : t < L := hi ▸ (hcol.2 (Q.m u i)).1
  exact hu t (Finset.mem_range.2 ht) u rfl col i i' hcol hi hi' v w573381 g hg hd

end w439130.w705092.w494574.w561867
