module

public import P.M31343
public import P.M12953

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace w357961.w226869
open w903466 w142571
set_option warn.classDefReducibility false

variable {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {x y w : w142571 N}

omit [DecidableEq N] in
theorem w845438 (h : x.w892331 I) {t : ℝ} (ht : 0 < t) : x.v377247 I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem w922731 (hx : x.v887503) {t : ℝ} (ht : t ≤ 0) : x.v377247 I t = w253013 I := by
  rw [w142571.v377247, hx.2 t ht, bot_sup_eq]

theorem w918819 (I : Finset N) : w253013 I ⊓ v187697 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then w359708.w947243.1 e.1 n hn else w359708.w741378.1 e.2 n hn

def v036057 (φ : ℝ → v973332 N) : w142571 N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem w187229 (φ : ℝ → v973332 N) {t : ℝ} (ht : 0 < t) : v036057 φ t = φ t := ite_eq_right ht.not_ge

theorem w353690 {φ : ℝ → v973332 N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).w662836 I) : (v036057 φ).v887503 ∧ (v036057 φ).w892331 I := by
  have neg : ∀ t ≤ 0, v036057 φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (v036057 φ).w892331 I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [w187229 φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [w187229 φ hs, w187229 φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (w187229 φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [w187229 φ ht, w187229 φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [w187229 φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [w142571.v377247, neg t ht, bot_sup_eq, w918819]

def v834982 (I : Finset N) (x : w142571 N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ w536605 I (x t)}

theorem w429418 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ v834982 I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, w844830] at h₂
  exact absurd hr h₂.not_gt

theorem w373457 (h : x.w892331 I) {r : ℝ} (hr : 0 < r) : BddAbove (v834982 I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => w429418 h.mono hT hr ht⟩

theorem w803453 (r : ℝ) : 0 ≤ sSup (v834982 I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem w748756 (hx : x.v887503) (h : x.w892331 I) {r : ℝ} (hr : 0 < r) : x.v538031 I r = sSup (v834982 I x r) := by
  rw [w142571.v538031]
  rcases le_or_gt r (w536605 I (w253013 I)) with hle | hgt
  · have w181343 : {t | r ≤ w536605 I (x.v377247 I t)} = Set.Iic 0 ∪ v834982 I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [w922731 hx ht, hle, ht]
      · simp [w845438 h ht, v834982, ht]
    rw [w181343]
    rcases (v834982 I x r).eq_empty_or_nonempty with he | w713276
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (w373457 h hr) w713276, csSup_Iic]
      exact max_eq_right (w803453 r)
  · congr 1
    ext t
    have h₁ : w536605 I (x.v377247 I t) < r := (w757052 I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [w845438 h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem w261709 (x : w142571 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.v563462 ξ).v538031 I r = ξ * x.v538031 I r := by
  rw [w142571.v538031, w142571.v538031, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem w892687 (m : w915910 N) (hw : w.v887503) (hx : x.v887503) (hy : y.v887503) (w355409 : w882850 I w x)
    (w961203 : w882850 I w y) (w037897 : w882850 I x y)
    (h : ∀ r, 0 < r → w.v538031 I r = x.v538031 I r + y.v538031 I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := w159699.v075138 m.mass w348829 m.normal
  have key : ∀ {x y : w142571 N}, x.v887503 → y.v887503 → w882850 I w x → w882850 I x y →
      (∀ r, 0 < r → w.v538031 I r = x.v538031 I r + y.v538031 I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy w355409 w037897 h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have w187560 := (w355409.v563462 one_pos two_pos).1
    rw [w142571.w955736] at w187560
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (w348829.scale hx two_pos) w187560).2.1,
      (two I _ _ hx hy w037897).2.1, w368385, w368385]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (w482438 _ _)] at hr
    rw [w261709 x two_pos, h r hr.1]
    push_cast
    ring
  refine w903466.w167761 (key hx hy w355409 w037897 h) ?_
  rw [key hy hx w961203 w037897.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem w827819 (hw : Monotone w) (hx : x.v887503) (hy : y.v887503) (w667871 : x.w892331 I) (w649853 : y.w892331 I)
    (w482496 : ∀ t, 0 < t → ∃ s, x t = w s) (w885804 : ∀ t, 0 < t → ∃ s, y t = w s) : w882850 I x y := by
  refine ⟨w667871, w649853, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [w922731 hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [w922731 hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := w482496 s hs
  obtain ⟨t', ht'⟩ := w885804 t ht
  rw [w845438 w667871 hs, w845438 w649853 ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def w433116 (a : ℝ) (x : w142571 N) : w142571 N := v036057 fun t => x (t + a)

theorem w660696 (h : x.w892331 I) {a : ℝ} (ha : 0 ≤ a) : (w433116 a x).v887503 ∧ (w433116 a x).w892331 I := by
  refine w353690 (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem w292471 (Y : v973332 N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (w142571.F Y).v563462 a t = if t ≤ a then Y else ⊤ := by
  simp only [w142571.v563462, w142571.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem w572101 (h : x.w892331 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (v834982 I x r) = sSup (v834982 I ((w142571.F (x a)).v563462 a) r) + sSup (v834982 I (w433116 a x) r) := by
  have w195025 : ∀ t, t ∈ v834982 I (w433116 a x) r ↔ 0 < t ∧ r ≤ w536605 I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [w433116, w187229 _ ht]
  have w306517 : ∀ t, t ∈ v834982 I ((w142571.F (x a)).v563462 a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ w536605 I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [w292471 _ ha ht]
    split_ifs with w630299
    · simp [w630299]
    · simp [w630299, w844830, hr]
  rcases le_or_gt r (w536605 I (x a)) with hle | hgt
  · have head : v834982 I ((w142571.F (x a)).v563462 a) r = Set.Ioc 0 a := by
      ext t; simp [w306517, hle]
    have ha' : a ∈ v834982 I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with w630299 | w630299
      · linarith [w803453 (I := I) (x := w433116 a x) r]
      · have : t - a ∈ v834982 I (w433116 a x) r := (w195025 _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (w373457 (w660696 h ha.le).2 hr) this]
    · have bdd := w373457 h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [w195025] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → w536605 I (x t) < r := fun t ht => by
      rcases le_or_gt t a with w630299 | w630299
      · rwa [first t ht w630299]
      · exact (w757052 I (h.mono w630299.le)).trans_lt hgt
    have e₁ : v834982 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : v834982 I ((w142571.F (x a)).v563462 a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((w306517 t).1 ht).2
    have e₃ : v834982 I (w433116 a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((w195025 t).1 ht).2
    simp [e₁, e₂, e₃]

theorem w660813 (m : w915910 N) (hx : x.v887503) (h : x.w892331 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (w142571.F (x a))) ⊞₂ m.F (w433116 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((w142571.F (x a)).v563462 a).v887503 := w348829.scale (w687185 hY) ha'
  have w220368 := (w861120 hY).v563462 ha'
  obtain ⟨tail, w160803⟩ := w660696 h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (w142571.F (x a)).v563462 a t = x s := fun t ht => by
    rw [w292471 _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, w433116 a x t = x s := fun t ht => ⟨t + a, w187229 _ ht⟩
  rw [← ((w159699.v075138 m.mass w348829 m.normal).2.1 _ (w687185 hY)).2.2.2 a ha.ne']
  refine w892687 m hx head tail (w827819 h.mono hx head h w220368 v₀ v₁)
    (w827819 h.mono hx tail h w160803 v₀ v₂)
    (w827819 h.mono head tail w220368 w160803 v₁ v₂) fun r hr => ?_
  rw [w748756 hx h hr, w748756 head w220368 hr, w748756 tail w160803 hr, w572101 h ha' first hr]

end w357961.w226869
