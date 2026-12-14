module

public import P.M24852
public import P.M12953

@[expose] public section

noncomputable section
namespace w357961.v174784.w998952
variable {I I' : Finset w656522} {x x' : w142571 w656522}

theorem w956492 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : v257026 w656522) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (w359708.w741378.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => w359708.w741378.2 fun n hn => hoff ω n hn,
    fun ω ω' h => w359708.w947243.2 fun n hn => ?_⟩
  let η : v257026 w656522 := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := w359708.w947243.1 (hg.2 η (g.symm ω')
        (w359708.w947243.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, w359708.w947243.1 h m hm]
    · rw [w359708.w741378.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

theorem w279465 (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → v973332.w662836 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : w338030 I x := by
  have hon : x.w892331 I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [w142571.v377247, neg t ht, bot_sup_eq, Setoid.inf_iff_and, w359708.w947243, w359708.w741378] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem w261579 (h : w338030 I x) (hI : I ⊆ I') : w338030 I' x := ⟨h.1, w359708.w423538 h.2 hI⟩

theorem w356567 (I : Finset w656522) : w338030 I w142571.v665726 :=
  ⟨⟨⟨∅, w359708.w413883⟩, fun t ht => by simp [w359708.v036177, ht]⟩,
    w359708.w423538 w359708.w413883 (Finset.empty_subset I)⟩

theorem w649537 (h : w338030 I x) {y : ℝ} (hy : 0 < y) : w338030 I (x.v563462 y) := by
  refine w279465 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [w142571.v563462, hy.ne', ht]⟩

theorem w902887 (x : w142571 w656522) : w745815 x 0 = w142571.v665726 := by simp [w745815]

theorem w090674 (h : w338030 I x) (y : ℝ) : w338030 I (w745815 x y) := by
  unfold w745815; split_ifs with hy
  exacts [w356567 I, w649537 h (not_le.1 hy)]

theorem w086548 (h : x.v887503) (y : ℝ) : (w745815 x y).v887503 :=
  let ⟨_, hI⟩ := h.1; (w090674 ⟨h, hI⟩ y).1

private theorem w824663 (h : w338030 I x) (h' : w338030 I x') : w338030 I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold w142571.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine w279465 (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem w301955 (h : w338030 I x) (h' : w338030 I' x') : w338030 (I ∪ I') (x.add x') :=
  w824663 (w261579 h Finset.subset_union_left) (w261579 h' Finset.subset_union_right)

theorem w099556 (h : w338030 I x) {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) :
    w338030 I (x.move g) := by
  have hon := w359708.w887638 h.2 hg (w956492 hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show w359708.w627128 g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem v617602 (x : w142571 w656522) : x.add w142571.v665726 = x ∧ w142571.v665726.add x = x := by
  constructor <;> funext t <;> unfold w142571.add <;> split_ifs <;> simp [w359708.v036177, *]

theorem w903153 (g : Equiv.Perm (v257026 w656522)) : (w142571.v665726 : w142571 w656522).move g = w142571.v665726 := by
  funext t
  show w359708.w627128 g _ = _
  rw [w359708.v036177]
  split_ifs <;> simp

theorem w228204 (x : w142571 w656522) (g : Equiv.Perm (v257026 w656522)) (y : ℝ) :
    w745815 (x.move g) y = (w745815 x y).move g := by
  unfold w745815; split_ifs
  exacts [(w903153 g).symm, rfl]

theorem w721492 (x x' : w142571 w656522) (y : ℝ) : w745815 (x.add x') y = (w745815 x y).add (w745815 x' y) := by
  unfold w745815; split_ifs with hy
  · exact (v617602 _).1.symm
  · funext t
    simp [w142571.add, w142571.v563462, div_le_iff₀ (not_le.1 hy)]

theorem w443841 (h : x.w892331 I) : w142571.w882850 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun w082701 => sup_le_sup_right (h.mono w082701) _)⟩

theorem w392374 (I : Finset w656522) (x : w142571 w656522) : 0 ≤ w142571.w401833 I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end w357961.v174784.w998952
