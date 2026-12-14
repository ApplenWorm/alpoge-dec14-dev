module

public import P.M24852
public import P.M12953

@[expose] public section

noncomputable section
namespace w357961.v174784.w998952
variable {I I' : Finset w656522} {x x' : w142571 w656522}

theorem w956492 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, v187697 I (g.symm ω) ω := fun ω => (v187697 I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : v257026 w656522 := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : w253013 I η (g.symm ω') := w359708.w947243.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [w359708.w947243.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (w359708.w947243.1 e n hn).symm
    · rw [w359708.w741378.1 (hg.1 η) n hn, ← w359708.w741378.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem w918819 (I : Finset w656522) : w253013 I ⊓ v187697 I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [w359708.w947243.1 e.1 n hn, w359708.w741378.1 e.2 n hn]

theorem w279465 (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → v973332.w662836 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : w338030 I x := by
  have on : x.w892331 I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [w142571.v377247, neg t ht, bot_sup_eq, w918819] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem w261579 (h : w338030 I x) (hI : I ⊆ I') : w338030 I' x := ⟨h.1, w359708.w423538 h.2 hI⟩

theorem w356567 (I : Finset w656522) : w338030 I w142571.v665726 :=
  w261579 ⟨⟨⟨∅, w359708.w413883⟩, fun t ht => by rw [w359708.v036177, ite_eq_left ht]⟩, w359708.w413883⟩
    (Finset.empty_subset I)

theorem w649537 (h : w338030 I x) {y : ℝ} (hy : 0 < y) : w338030 I (x.v563462 y) := by
  refine w279465 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [w142571.v563462, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem w902887 (x : w142571 w656522) : w745815 x 0 = w142571.v665726 := ite_eq_left le_rfl

theorem w090674 (h : w338030 I x) (y : ℝ) : w338030 I (w745815 x y) := by
  unfold w745815
  split_ifs with hy
  exacts [w356567 I, w649537 h (not_le.1 hy)]

theorem w086548 (h : x.v887503) (y : ℝ) : (w745815 x y).v887503 :=
  let ⟨_, on⟩ := h.1
  (w090674 ⟨h, on⟩ y).1

private theorem w824663 (h : w338030 I x) (h' : w338030 I x') : w338030 I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [w142571.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine w279465 (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have w305471 := hs.1
    simp only [sub_lt_comm, lt_min_iff] at w305471
    rw [pos s (by linarith [w305471.1]), pos t ht, eq s ⟨by linarith [w305471.2.1], hs.2⟩,
      eq' s ⟨by linarith [w305471.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem w301955 (h : w338030 I x) (h' : w338030 I' x') : w338030 (I ∪ I') (x.add x') :=
  w824663 (w261579 h Finset.subset_union_left) (w261579 h' Finset.subset_union_right)

theorem w099556 (h : w338030 I x) {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) : w338030 I (x.move g) := by
  have on := w359708.w887638 h.2 hg (w956492 hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [w142571.move, h.1.2 t ht]
  exact (w359708.w627128 g).map_bot

theorem v617602 (x : w142571 w656522) : x.add w142571.v665726 = x ∧ w142571.v665726.add x = x := by
  constructor <;> funext t <;> rw [w142571.add, w359708.v036177] <;> split_ifs <;> simp

theorem w903153 (g : Equiv.Perm (v257026 w656522)) : (w142571.v665726 : w142571 w656522).move g = w142571.v665726 := by
  funext t
  rw [w142571.move, w359708.v036177]
  split_ifs
  exacts [(w359708.w627128 g).map_bot, (w359708.w627128 g).map_top]

theorem w228204 (x : w142571 w656522) (g : Equiv.Perm (v257026 w656522)) (y : ℝ) : w745815 (x.move g) y = (w745815 x y).move g := by
  unfold w745815
  split_ifs
  exacts [(w903153 g).symm, rfl]

theorem w721492 (x x' : w142571 w656522) (y : ℝ) : w745815 (x.add x') y = (w745815 x y).add (w745815 x' y) := by
  unfold w745815
  split_ifs with hy
  · exact (v617602 _).1.symm
  · funext t
    simp only [w142571.add, w142571.v563462, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem w443841 (h : x.w892331 I) : w142571.w882850 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem w482438 (I : Finset w656522) (Y : v973332 w656522) : 0 ≤ w536605 I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem w392374 (I : Finset w656522) (x : w142571 w656522) : 0 ≤ w142571.w401833 I x x :=
  intervalIntegral.integral_nonneg (w482438 I _) fun _ _ => mul_self_nonneg _

end w357961.v174784.w998952
