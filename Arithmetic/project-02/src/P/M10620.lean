import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w823593
open w439130.w705092.Order w439130.w705092.v256363

variable {k d L : ℕ} {u₀ : w209440 k d} {a : ℕ → ℝ} {β : ℕ → ℂ}

private lemma w157128 (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Icc (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone h
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone h
    linarith [hs.1, ht.2]

private lemma w704156 (h : v916798 u₀ L a β) {x y : ℝ} {t : ℕ} (hx : x ∈ Icc (a t) (a (t + 1)))
    (hreg : ¬w799124 u₀ x y) : t < L ∧ (⟨x, y⟩ : ℂ) = β t := by
  obtain ⟨s, hs, he⟩ := h.2.2 ⟨x, y⟩ (Or.inl hreg)
  have w795422 := h.2.1 s hs
  rw [← he] at w795422
  obtain rfl := w157128 h.1 w795422 hx
  exact ⟨hs, he⟩

private lemma w603362 (hP : w734492) (hk : 0 < k) (h : v916798 u₀ L a β) {T : ℂ}
    (hT : ∀ t < L, T ≠ β t) : u₀.w192684 T := by
  obtain ⟨-, -, hu⟩ := hP k d hk
  obtain ⟨-, -, -, w751357, -⟩ := hu u₀
  have hsep : (u₀.F T).Separable := by
    by_contra hs
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inl hs)
    exact hT t ht rfl
  have w432456 : ¬(v730958 u₀.2).IsRoot T := by
    intro hr
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inr hr)
    exact hT t ht rfl
  exact ⟨k, w751357 T hsep, by rw [rootMultiplicity_eq_zero w432456, zero_add]⟩

private lemma w530577 (hO : v153663) (hk : 0 < k) (S : Frame k d) (h : v916798 u₀ L a β) {t : ℕ}
    (ht : t < L) : w668408 u₀ (a t) (a (t + 1)) ((β t).im + 1) ∧
      u₀.w744116 (β t) (Nat.card (Quot fun v w => S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w)) := by
  have w795422 := h.2.1 t ht
  have hab : a t ≤ a (t + 1) := (h.1 (Nat.lt_succ_self t)).le
  have w573381 : ∀ y, w799124 u₀ (a t) y ∧ w799124 u₀ (a (t + 1)) y := by
    intro y
    constructor
    · by_contra hr
      have he : a t = (β t).re := by simpa using congrArg Complex.re (w704156 h ⟨le_rfl, hab⟩ hr).2
      linarith [w795422.1]
    · by_contra hr
      have he : a (t + 1) = (β t).re := by
        simpa using congrArg Complex.re (w704156 h ⟨hab, le_rfl⟩ hr).2
      linarith [w795422.2]
  have hadm : ∀ c, c ≠ (β t).im → w668408 u₀ (a t) (a (t + 1)) c := by
    intro c hc
    refine ⟨hab, w573381, fun x hx => ?_⟩
    by_contra hr
    exact hc (by simpa using congrArg Complex.im (w704156 h hx hr).2)
  obtain ⟨c, w800715, hc⟩ := ((S.low u₀).and (eventually_lt_atBot (β t).im)).exists
  have w313712 := hO k d S u₀ (a t) (a (t + 1)) c ((β t).im + 1) (β t) hk w795422 ⟨hc, by linarith⟩ (by
    intro x hx y hxy
    by_contra hr
    have he := (w704156 h hx hr).2
    have h1 : x = (β t).re := by simpa using congrArg Complex.re he
    have h2 : y = (β t).im := by simpa using congrArg Complex.im he
    rcases hxy with hxy | ⟨-, hy⟩
    · exact hxy h1
    · exact hy h2)
  rw [w800715 _ _ (hadm c hc.ne), inv_one, mul_one] at w313712
  exact ⟨hadm _ (by linarith), w313712.1⟩

private lemma w493453 {n : ℕ} {p : ℂ[X]} (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = n := by
    rw [← Multiset.coe_card, hl, IsAlgClosed.card_roots_eq_natDegree, hn]
  subst hlen
  refine ⟨fun i => l[i.1], ?_⟩
  have w428092 := List.ofFn_getElem_eq_map l (fun a => X - C a)
  rw [← List.prod_ofFn, w428092]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree, ← hl]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma w701908 {n : ℕ} {y y' z : Fin n → ℂ} {p q : ℂ[X]} {P : ℂ → Prop}
    [DecidablePred P] {c : ℂ} (hp : p = ∏ i, (X - C (y i))) (hq : q = ∏ i, (X - C (y' i)))
    (hz : q = ∏ i, (X - C (z i))) (hP : ∀ j, P (y' j) ↔ y j = c) :
    (Finset.univ.filter fun i => P (z i)).card = p.rootMultiplicity c := by
  classical
  have hroots : ∀ f : Fin n → ℂ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have : (∏ i, (X - C (f i))) = ((Finset.univ.val.map f).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have h1 : (Finset.univ.filter fun i => P (z i)).card = Multiset.countP P (Finset.univ.val.map z) := by
    rw [Multiset.countP_map]
    rfl
  have h2 : Multiset.countP P (Finset.univ.val.map y') = Multiset.count c (Finset.univ.val.map y) := by
    rw [Multiset.countP_map, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun j _ => (hP j).trans eq_comm
  rw [h1, ← hroots z, ← hz, hq, hroots y', h2, ← hroots y, ← hp, count_roots]

private lemma w553794 {u : w209440 k d} {T : ℂ} {m n : ℕ} (hm : u.w744116 T m)
    (hn : u.w744116 T n) : m = n := by
  obtain ⟨r, hr⟩ := (hm.and hn).exists
  exact hr.1.symm.trans hr.2

private lemma w253431 (h : v916798 u₀ L a β) : ∃ δ > 0,
    (∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
  have w000881 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
    refine ((eventually_all_finset _).2 fun t ht => ?_).and ?_
    · have hb := h.2.1 t (Finset.mem_range.1 ht)
      filter_upwards [nhdsWithin_le_nhds
        ((eventually_lt_nhds (sub_pos.2 hb.1)).and (eventually_lt_nhds (sub_pos.2 hb.2)))] with δ hδ
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    · exact nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ, w522544⟩ := (w000881.and self_mem_nhdsWithin).exists
  exact ⟨δ, w522544, fun t ht => hδ.1 t (Finset.mem_range.2 ht), hδ.2⟩

theorem w912936 : w111462 := by
  intro w062701 w155938 w810774 w711520 w313416 k d Q u₀ L a β w469651
  refine ⟨fun T hT => w603362 w810774 Q.pos w469651 hT, ?_⟩
  obtain ⟨δ, hδ, w865852, hδ1⟩ := w253431 w469651
  have hball : ∀ s < L, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a s) (a (s + 1)) ∧ w.im < (β s).im + 1 := by
    intro s hs w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (w - β s)))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (w - β s)))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    obtain ⟨w350689, w158765⟩ := w865852 s hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hmonic, w795580, -, -, w752278⟩ := w155938 (d + 2) u₀.2
  obtain ⟨y, hy⟩ := w493453 hmonic w795580
  have hcol := fun t (ht : t < L) => w530577 w313416 Q.pos Q.S w469651 ht
  have hloc : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Finset.range L, w668408 u (a t) (a (t + 1)) ((β t).im + 1) ∧
      Q.S.M u (a t) (a (t + 1)) ((β t).im + 1) = Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) :=
    (eventually_all_finset _).2 fun t ht =>
      (w711520 k (d + 2) Q.S u₀ _ _ _ Q.pos (hcol t (Finset.mem_range.1 ht)).1).2.2
  refine ⟨_, ((continuous_snd.tendsto u₀).eventually (w752278 y hy δ hδ)).and hloc, fun u hu => ?_⟩
  obtain ⟨⟨y', hy', hyy'⟩, hM⟩ := hu
  classical
  set z := Q.R.y u.v717013
  have w904699 : v730958 u.1.2 = ∏ i, (X - C (z i)) := Q.R.prod u.v717013
  have w928946 : ∀ j, ∃ s < L, y j = β s := fun j => w469651.2.2 _ (Or.inr (by
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)))
  have w141121 : ∀ i, ∃ j, z i = y' j := by
    intro i
    have hr : (∏ j, (X - C (y' j))).IsRoot (z i) := by
      rw [← hy', w904699, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨j, -, hj⟩ := hr
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  have w123145 : ∀ j, ∃ s < L, y j = β s ∧ y' j ∈ ball (β s) δ := by
    intro j
    obtain ⟨s, hs, w336925⟩ := w928946 j
    refine ⟨s, hs, w336925, ?_⟩
    rw [mem_ball, dist_eq_norm, ← w336925]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hyy'
  have huniq : ∀ s < L, ∀ t, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a t) (a (t + 1)) → s = t := by
    intro s hs t w hw hwt
    exact (w157128 w469651.1 hwt (Ioo_subset_Icc_self (hball s hs w hw).1)).symm
  have w397168 : ∀ i, ∃ s, s < L ∧ z i ∈ ball (β s) δ := by
    intro i
    obtain ⟨j, hj⟩ := w141121 i
    obtain ⟨s, hs, -, hb⟩ := w123145 j
    exact ⟨s, hs, hj ▸ hb⟩
  choose col w539611 w989045 using w397168
  have w258533 : ∀ t < L, ∀ i, col i = t ↔ z i ∈ ball (β t) δ := by
    intro t ht i
    constructor
    · rintro rfl
      exact w989045 i
    · intro hb
      exact huniq _ (w539611 i) t _ (w989045 i) (hball t ht _ hb).1
  have hS : ∀ t < L, (Finset.univ.filter fun i => col i = t) =
      Q.R.at u {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < (β t).im + 1} := by
    intro t ht
    ext i
    simp only [v352400.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact hball _ (w539611 i) _ (w989045 i)
    · rintro ⟨h1, -⟩
      exact huniq _ (w539611 i) t _ (w989045 i) h1
  refine ⟨col, ⟨fun i j hij => ?_, fun i => ⟨w539611 i, (hball _ (w539611 i) _ (w989045 i)).1⟩⟩, fun t ht => ?_⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle := (Q.R.sorted u.v717013).monotone hij
    rw [Prod.Lex.toLex_le_toLex] at hle
    have w795422 : (z i).re ≤ (z j).re := by
      rcases hle with hle | ⟨hle, -⟩
      · exact hle.le
      · exact hle.le
    have hi := (hball _ (w539611 i) _ (w989045 i)).1
    have hj := (hball _ (w539611 j) _ (w989045 j)).1
    have : a (col j + 1) ≤ a (col i) := w469651.1.monotone hlt
    linarith [hi.1, hj.2]
  have hcard : (Finset.univ.filter fun i => col i = t).card = (v730958 u₀.2).rootMultiplicity (β t) := by
    rw [Finset.filter_congr fun i _ => w258533 t ht i]
    refine w701908 (P := (· ∈ ball (β t) δ)) hy hy' w904699 fun j => ?_
    obtain ⟨s, hs, w336925, hb⟩ := w123145 j
    constructor
    · intro w268762
      obtain rfl := huniq s hs t _ hb (hball t ht _ w268762).1
      exact w336925
    · intro w268762
      rw [← w268762, w336925]
      exact hb
  have hrel : (fun v w => Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w) =
      fun v w => v380217 (Q.ε u) v (v394181 (Finset.univ.filter fun i => col i = t)) = w := by
    funext v w
    obtain ⟨hA, w262441⟩ := hM t (Finset.mem_range.2 ht)
    rw [← w262441, (Q.edges u).2.2 _ _ _ v hA, hS t ht]
  have w751357 : u₀.w744116 (β t) (w639045 (Q.ε u) (Finset.univ.filter fun i => col i = t)) := by
    unfold w639045
    rw [← hrel]
    exact (hcol t ht).2
  refine ⟨hcard, w751357, ?_⟩
  rw [← w062701.w560707 d (Fin k) (Q.ε u) _ (Q.edges u).1.1, Fintype.card_fin, hcard]
  constructor
  · rintro ⟨n, hn, hnk⟩
    rwa [w553794 w751357 hn]
  · intro hk
    exact ⟨_, w751357, hk⟩

end w439130.w705092.w823593
