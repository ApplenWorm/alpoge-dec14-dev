import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w632648

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def w883779 {ι : Type} (z : F) (s : Finset ι) (e : ι → ℤ) (d : ι → k) : F :=
  ∑ j ∈ s, algebraMap k F (d j) * z ^ e j

private noncomputable def w253215 {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    LaurentSeries k :=
  ∑ j ∈ s, HahnSeries.single (e j) (d j)

private def w540850 (n : ℤ) (x : LaurentSeries k) : Prop := ∀ i < n, x.coeff i = 0

section Laurent

private lemma w767481 {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) (i : ℤ) :
    (w253215 s e d).coeff i = ∑ j ∈ s with e j = i, d j := by
  rw [w253215, HahnSeries.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma w170045 {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ}
    (h : ∀ j ∈ s, m ≤ e j) : w540850 m (w253215 s e d) := by
  intro i hi
  rw [w767481]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have := h j hj.1
  omega

private lemma w259656 {m n : ℤ} {x : LaurentSeries k} (hmn : m ≤ n) (h : w540850 n x) :
    w540850 m x := fun i hi => h i (lt_of_lt_of_le hi hmn)

private lemma w867952 {n : ℤ} {x y : LaurentSeries k} (hx : w540850 n x)
    (hy : w540850 n y) : w540850 n (x + y) := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

private lemma w851436 {n : ℤ} {x y : LaurentSeries k} (hx : w540850 n x)
    (hy : w540850 n y) : w540850 n (x - y) := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

private lemma w634367 {m n : ℤ} {x y : LaurentSeries k} (hx : w540850 m x)
    (hy : w540850 n y) : w540850 (m + n) (x * y) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  rw [HahnSeries.mem_support] at hp1 hp2
  have h1 : m ≤ p.1 := not_lt.1 fun h => hp1 (hx _ h)
  have h2 : n ≤ p.2 := not_lt.1 fun h => hp2 (hy _ h)
  omega

private lemma w229830 {x y : LaurentSeries k} (h : ∀ N, w540850 N (x - y)) : x = y := by
  ext i
  have := h (i + 1) i (lt_add_one i)
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at this

private lemma w889371 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    w253215 s e d * w253215 t e' d' =
      w253215 (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [w253215, Finset.sum_mul_sum, Finset.sum_product, HahnSeries.single_mul_single]

private lemma w656501 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    w253215 s e d + w253215 t e' d' =
      w253215 (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [w253215, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

end Laurent

variable (P : w877358 k F)

section w930170

private lemma v511322 : P.v121985 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.w600707 0 = 0 := by
    unfold w877358.w600707
    rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  simp [w877358.v121985, h0]

private lemma w726307 {z : F} (hz : P.v121985 z = 1) : z ≠ 0 := by
  rintro rfl
  rw [v511322] at hz
  exact zero_ne_one hz

private lemma w826404 {m n : ℤ} {a : F} (hmn : m ≤ n) (h : P.v494659 n a) : P.v494659 m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hmn h)

variable [w030724 k F]

private lemma v976526 (hC : w620385) : P.v121985 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma w674486 (hM : w458836) (hC : w620385) {z : F} (hz : P.v121985 z = 1) (n : ℤ) :
    P.v121985 (z ^ n) = n := by
  have w333658 := w726307 P hz
  have w083233 : ∀ m : ℕ, P.v121985 (z ^ m) = m := by
    intro m
    induction m with
    | zero => simpa using v976526 P hC
    | succ m ih =>
      rw [pow_succ, hM k F P _ _ (pow_ne_zero _ w333658) w333658, ih, hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using w083233 m
  · have h1 : z ^ (-(m : ℤ)) * z ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ w333658)]
    have h2 := hM k F P (z ^ (-(m : ℤ))) (z ^ m) (zpow_ne_zero _ w333658) (pow_ne_zero _ w333658)
    rw [h1, v976526 P hC, w083233] at h2
    omega

private lemma w058150 (hM : w458836) {m n : ℤ} {a b : F} (ha : P.v494659 m a) (hb : P.v494659 n b) :
    P.v494659 (m + n) (a * b) := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases w277002 : b = 0
  · exact Or.inl (by simp [w277002])
  right
  rw [hM k F P a b a0 w277002]
  have h1 := ha.resolve_left a0
  have h2 := hb.resolve_left w277002
  omega

private lemma w979428 (hC : w620385) (c : k) : P.v494659 0 (algebraMap k F c) := by
  by_cases c0 : c = 0
  · exact Or.inl (by simp [c0])
  · exact Or.inr (hC k F P c c0).ge

private lemma w972826 (hM : w458836) (hC : w620385) {z : F} (hz : P.v121985 z = 1) (n : ℤ) :
    P.v494659 n (z ^ n) := by
  exact Or.inr (w674486 P hM hC hz n).ge

private lemma w479887 (hA : w290944) {ι : Type} {n : ℤ} (s : Finset ι) (x : ι → F)
    (h : ∀ j ∈ s, P.v494659 n (x j)) : P.v494659 n (∑ j ∈ s, x j) := by
  exact Finset.sum_induction x (P.v494659 n) (fun a b ha hb => hA k F P n a b ha hb) (Or.inl rfl) h

private lemma w737409 (hM : w458836) (hA : w290944) (hC : w620385) {z : F} (hz : P.v121985 z = 1)
    {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ} (h : ∀ j ∈ s, m ≤ e j) :
    P.v494659 m (w883779 z s e d) := by
  refine w479887 P hA s _ fun j hj => ?_
  have := w058150 P hM (w979428 P hC (d j)) (w972826 P hM hC hz (e j))
  rw [zero_add] at this
  exact w826404 P (h j hj) this

private lemma w736475 (hM : w458836) (hC : w620385) {z : F} (hz : P.v121985 z = 1) {N : ℤ}
    {a : F} (ha : P.v494659 N a) : ∃ g, P.v494659 0 g ∧ a = z ^ N * g := by
  have w333658 := w726307 P hz
  refine ⟨z ^ (-N) * a, ?_, ?_⟩
  · have := w058150 P hM (w972826 P hM hC hz (-N)) ha
    rwa [neg_add_cancel] at this
  · rw [← mul_assoc, ← zpow_add₀ w333658, add_neg_cancel, zpow_zero, one_mul]

end w930170

private lemma w050551 {z : F} (hz : z ≠ 0) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (e : ι → ℤ) (e' : κ → ℤ) (d : ι → k) (d' : κ → k) :
    w883779 z s e d * w883779 z t e' d' =
      w883779 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [w883779, Finset.sum_mul_sum, Finset.sum_product, map_mul, zpow_add₀ hz]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma w340378 (z : F) {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    w883779 z s e d + w883779 z t e' d' =
      w883779 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [w883779, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

private lemma v018103 (z f : F) (i : ℤ) : (P.v891008 z f).coeff i = P.v010477 z i f := by
  have h : (Function.support fun i => P.v010477 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.v121985 f, fun i hi => ?_⟩).isPWO
    by_contra hlt
    exact hi (by simp [w877358.v010477, not_le.1 hlt])
  unfold w877358.v891008
  simp only [h, ↓reduceDIte]

private lemma w339866 (z f : F) : w540850 (P.v121985 f) (P.v891008 z f) := by
  intro i hi
  rw [v018103]
  simp [w877358.v010477, hi]

variable [w030724 k F]

private lemma w732722 (hU : w573024) (hM : w458836) (hA : w290944) (hC : w620385) {z : F}
    (hz : P.v121985 z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F} {N : ℤ}
    (h : P.v494659 N (f - w883779 z s e d)) (i : ℤ) (hi : i < N) :
    P.v010477 z i f = ∑ j ∈ s with e j = i, d j := by
  obtain ⟨m0, hm0⟩ := (s.image e).bddBelow
  have w960645 : ∀ j ∈ s, m0 ≤ e j := fun j hj =>
    hm0 (Finset.mem_coe.2 (Finset.mem_image_of_mem e hj))
  obtain ⟨c, hc⟩ : ∃ c : ℤ → k, ∀ i, c i = ∑ j ∈ s with e j = i, d j := ⟨_, fun _ => rfl⟩
  have hsplit : w883779 z s e d = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) +
      ∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j := by
    rw [w883779, ← Finset.sum_filter_add_sum_filter_not s (fun j => e j < N)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun j => e j < N))
      (t := Finset.Ico (min N m0) N) (g := e) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hc, map_sum, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
      · exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [(Finset.mem_filter.1 hj).2]
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]
      exact ⟨le_trans (min_le_right _ _) (w960645 j hj.1), hj.2⟩
  have w220781 : P.v494659 N (∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j) := by
    refine w479887 P hA _ _ fun j hj => ?_
    have := w058150 P hM (w979428 P hC (d j)) (w972826 P hM hC hz (e j))
    rw [zero_add] at this
    exact w826404 P (not_lt.1 (Finset.mem_filter.1 hj).2) this
  obtain ⟨g, hg, w566702⟩ := w736475 P hM hC hz (hA k F P N _ _ h w220781)
  have hfeq : f = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) + z ^ N * g := by
    rw [← w566702, hsplit]
    ring
  obtain ⟨w800715, hmid⟩ := hU k F P z f g (min N m0) N c hz hg (min_le_left _ _) hfeq
  rw [← hc]
  by_cases w588651 : i < min N m0
  · rw [w800715 i w588651, hc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := w960645 j (Finset.mem_filter.1 hj).1
    have h2 := (Finset.mem_filter.1 hj).2
    have h3 : min N m0 ≤ m0 := min_le_right _ _
    omega
  · exact hmid i (Finset.mem_Ico.2 ⟨not_lt.1 w588651, hi⟩)

private lemma w903164 (hU : w573024) (hM : w458836) (hA : w290944) (hC : w620385)
    {z : F} (hz : P.v121985 z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F}
    {N : ℤ} (h : P.v494659 N (f - w883779 z s e d)) :
    w540850 N (P.v891008 z f - w253215 s e d) := by
  intro i hi
  rw [HahnSeries.coeff_sub, v018103, w767481, w732722 P hU hM hA hC hz h i hi,
    sub_self]

private lemma w686740 (hU : w573024) (hM : w458836) (hA : w290944) (hC : w620385) {z : F}
    (hz : P.v121985 z = 1) {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    P.v891008 z (w883779 z s e d) = w253215 s e d := by
  refine w229830 fun N => w903164 P hU hM hA hC hz ?_
  rw [sub_self]
  exact Or.inl rfl

private lemma w999874 (hM : w458836) (hC : w620385) (hV : w424825) {z : F} (hz : P.v121985 z = 1)
    (f : F) (N : ℤ) : ∃ (s : Finset ℕ) (e : ℕ → ℤ) (d : ℕ → k),
      (∀ j ∈ s, P.v121985 f ≤ e j) ∧ P.v494659 N (f - w883779 z s e d) := by
  have w333658 := w726307 P hz
  have key : ∀ n : ℕ, P.v494659 0 (P.v706487 z f n) ∧
      f - w883779 z (Finset.range n) (fun j => P.v121985 f + j) (fun j => P.val (P.v706487 z f j)) =
        z ^ (P.v121985 f + n) * P.v706487 z f n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P.v494659 0 (f * z ^ (-P.v121985 f))
        by_cases w085608 : f = 0
        · exact Or.inl (by simp [w085608])
        · have := w058150 P hM (Or.inr le_rfl : P.v494659 (P.v121985 f) f) (w972826 P hM hC hz (-P.v121985 f))
          rwa [add_neg_cancel] at this
      · simp only [w883779, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero]
        show f = z ^ P.v121985 f * (f * z ^ (-P.v121985 f))
        rw [mul_comm, mul_assoc, ← zpow_add₀ w333658, neg_add_cancel, zpow_zero, mul_one]
    | succ n ih =>
      obtain ⟨hr, heq⟩ := ih
      refine ⟨?_, ?_⟩
      · show P.v494659 0 ((P.v706487 z f n - algebraMap k F (P.val (P.v706487 z f n))) / z)
        rw [div_eq_mul_inv, ← zpow_neg_one]
        have := w058150 P hM (hV k F P _ hr) (w972826 P hM hC hz (-1))
        rwa [add_neg_cancel] at this
      · have hs : w883779 z (Finset.range (n + 1)) (fun j => P.v121985 f + j)
            (fun j => P.val (P.v706487 z f j)) =
            w883779 z (Finset.range n) (fun j => P.v121985 f + j) (fun j => P.val (P.v706487 z f j)) +
              algebraMap k F (P.val (P.v706487 z f n)) * z ^ (P.v121985 f + n) := by
          simp only [w883779, Finset.sum_range_succ]
        rw [hs, ← sub_sub, heq]
        show _ = z ^ (P.v121985 f + ((n + 1 : ℕ) : ℤ)) *
          ((P.v706487 z f n - algebraMap k F (P.val (P.v706487 z f n))) / z)
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ w333658]
        field_simp
  refine ⟨Finset.range (N - P.v121985 f).toNat, fun j => P.v121985 f + j, fun j => P.val (P.v706487 z f j),
    fun j _ => by dsimp only; omega, ?_⟩
  obtain ⟨hr, heq⟩ := key (N - P.v121985 f).toNat
  rw [heq]
  have := w058150 P hM (w972826 P hM hC hz (P.v121985 f + (N - P.v121985 f).toNat)) hr
  rw [add_zero] at this
  exact w826404 P (by omega) this

private lemma w518838 (hU : w573024) (hM : w458836) (hA : w290944) (hC : w620385)
    (hV : w424825) {z : F} (hz : P.v121985 z = 1) (f g : F) :
    P.v891008 z (f + g) = P.v891008 z f + P.v891008 z g := by
  refine w229830 fun N => ?_
  obtain ⟨s, e, d, -, hf⟩ := w999874 P hM hC hV hz f N
  obtain ⟨t, e', d', -, hg⟩ := w999874 P hM hC hV hz g N
  have hfg : P.v494659 N (f + g - w883779 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d')) := by
    rw [← w340378]
    have := hA k F P N _ _ hf hg
    rwa [show f - w883779 z s e d + (g - w883779 z t e' d') =
      f + g - (w883779 z s e d + w883779 z t e' d') by ring] at this
  have h3 := w903164 P hU hM hA hC hz hfg
  rw [← w656501] at h3
  have key : ∀ A B C S T : LaurentSeries k,
      A - (B + C) = (A - (S + T)) - ((B - S) + (C - T)) := by
    intros
    ring
  rw [key _ _ _ (w253215 s e d) (w253215 t e' d')]
  exact w851436 h3 (w867952 (w903164 P hU hM hA hC hz hf)
    (w903164 P hU hM hA hC hz hg))

private lemma v031728 (hU : w573024) (hM : w458836) (hA : w290944) (hC : w620385)
    (hV : w424825) {z : F} (hz : P.v121985 z = 1) (f g : F) :
    P.v891008 z (f * g) = P.v891008 z f * P.v891008 z g := by
  refine w229830 fun N => ?_
  have w333658 := w726307 P hz
  obtain ⟨s, e, d, w671154, hf⟩ := w999874 P hM hC hV hz f (N - min (P.v121985 f) (P.v121985 g))
  obtain ⟨t, e', d', -, hg⟩ := w999874 P hM hC hV hz g (N - min (P.v121985 f) (P.v121985 g))
  have hfg : P.v494659 N (f * g -
      w883779 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2)) := by
    rw [← w050551 w333658]
    have e1 := w826404 P (show N ≤ N - min (P.v121985 f) (P.v121985 g) + P.v121985 g by omega) (w058150 P hM hf (Or.inr le_rfl : P.v494659 (P.v121985 g) g))
    have e2 := w826404 P (show N ≤ P.v121985 f + (N - min (P.v121985 f) (P.v121985 g)) by omega) (w058150 P hM (w737409 P hM hA hC hz d w671154) hg)
    have := hA k F P N _ _ e1 e2
    rwa [show (f - w883779 z s e d) * g + w883779 z s e d * (g - w883779 z t e' d') =
      f * g - w883779 z s e d * w883779 z t e' d' by ring] at this
  have h3 := w903164 P hU hM hA hC hz hfg
  rw [← w889371] at h3
  have h1 := w259656 (show N ≤ N - min (P.v121985 f) (P.v121985 g) + P.v121985 g by omega)
    (w634367 (w903164 P hU hM hA hC hz hf) (w339866 P z g))
  have h2 := w259656 (show N ≤ P.v121985 f + (N - min (P.v121985 f) (P.v121985 g)) by omega)
    (w634367 (w170045 d w671154) (w903164 P hU hM hA hC hz hg))
  have key : ∀ A B C S T : LaurentSeries k,
      A - B * C = (A - S * T) - ((B - S) * C + S * (C - T)) := by
    intros
    ring
  rw [key _ _ _ (w253215 s e d) (w253215 t e' d')]
  exact w851436 h3 (w867952 h1 h2)

private lemma w352449 (hU : w573024) (hM : w458836) (hA : w290944) (hC : w620385)
    {z : F} (hz : P.v121985 z = 1) (c : k) :
    P.v891008 z (algebraMap k F c) = algebraMap k (LaurentSeries k) c := by
  have h := w686740 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 0) (fun _ => c)
  simp only [w883779, w253215, Finset.sum_singleton, zpow_zero, mul_one] at h
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

private lemma w092665 (hU : w573024) (hM : w458836) (hA : w290944) (hC : w620385)
    {z : F} (hz : P.v121985 z = 1) : P.v891008 z z = HahnSeries.single (1 : ℤ) (1 : k) := by
  have h := w686740 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 1) (fun _ => (1 : k))
  simpa [w883779, w253215] using h

end w632648

open w632648 in
theorem w546584 : w904052 := by
  intro _ hU hM hA hC _ hV k F _ _ _ _ P z hz
  refine ⟨{ toFun := P.v891008 z
            map_one' := ?_
            map_mul' := v031728 P hU hM hA hC hV hz
            map_zero' := ?_
            map_add' := w518838 P hU hM hA hC hV hz
            commutes' := w352449 P hU hM hA hC hz }, fun _ => rfl,
    w092665 P hU hM hA hC hz⟩
  · simpa using w352449 P hU hM hA hC hz 1
  · simpa using w352449 P hU hM hA hC hz 0

end w439130.w902588
