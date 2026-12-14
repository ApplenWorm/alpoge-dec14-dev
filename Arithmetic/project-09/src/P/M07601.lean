module

public import P.M89046

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w226869
open w903466 w142571

variable {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {x x' : w142571 N}

def w938749 (I : Finset N) (Y Y' : v973332 N) : ℝ := √(w536605 I (Y ⊓ Y') - w536605 I Y') + √(w536605 I (Y ⊓ Y') - w536605 I Y)

theorem w861443 (I : Finset N) (Y Y' : v973332 N) : 0 ≤ w938749 I Y Y' := by unfold w938749; positivity

theorem w195843 (I : Finset N) (Y : v973332 N) : w938749 I Y Y = 0 := by simp [w938749]

theorem w791454 (m : w915910 N) {Z Y : v973332 N} (w512847 : Z.w662836 I) (le : Z ≤ Y) :
    dist (m.F (w142571.F Z)) (m.F (w142571.F Y)) = √(w536605 I Z - w536605 I Y) := by
  have hY : Y.w662836 I := w512847.trans le
  rw [((w159699.v075138 m.mass w348829 m.normal).2.2 I _ _ (w687185 w512847) (w687185 hY)
    (w617725 w512847 le).1).2.1]
  have sq := w705745 (w861120 w512847) (w861120 hY)
  rw [(w617725 w512847 le_rfl).2, (w617725 hY le_rfl).2, (w617725 w512847 le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ w368385 I (w142571.F Z) (w142571.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring

theorem w153329 (m : w915910 N) {Y Y' : v973332 N} (hY : Y.w662836 I) (hY' : Y'.w662836 I) :
    dist (m.F (w142571.F Y)) (m.F (w142571.F Y')) ≤ w938749 I Y Y' := by
  have w512847 : (Y ⊓ Y').w662836 I := le_inf hY hY'
  rw [w938749, ← w791454 m w512847 inf_le_left, ← w791454 m w512847 inf_le_right, add_comm]
  exact dist_triangle_left _ _ _

def w189010 (x : w142571 N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem w189010.mono {B B' : Finset ℝ} (h : w189010 x B) (le : B ⊆ B') : w189010 x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')

omit [DecidableEq N] in
theorem w211849 (h : x.w892331 I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ w189010 x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt : ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun w592256 => ne (le_antisymm (h.mono hst) ((h.mono w592256).trans hr.le))
  have bdd : BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have w718680 : s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le w718680⟩) with hlt | hle
  · exact hlt.not_ge w718680
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, w714305⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨w714305, (lt r hr).le⟩))

omit [DecidableEq N] in
theorem w189010.w433116 {B : Finset ℝ} (h : w189010 x B) {a : ℝ} (ha : 0 ≤ a) :
    w189010 (w433116 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [w226869.w433116, w187229 _ hs, w187229 _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b w224255 => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b - a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, w224255⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith

omit [DecidableEq N] in
theorem w189010.v584922 (h : w189010 x ∅) (on : x.w892331 I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))

theorem w605594 {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have eq₁ : Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂ : Set.EqOn g (fun t => f (t + a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁ : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂ : IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]

theorem w660645 (m : w915910 N) (n : ℕ) : ∀ {x x' : w142571 N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.v887503 → x'.v887503 → x.w892331 I → x'.w892331 I → w189010 x B → w189010 x' B →
    IntegrableOn (fun t => w938749 I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, w938749 I (x t) (x' t) := by
  have base : ∀ {x x' : w142571 N}, x.v887503 → x'.v887503 → x.w892331 I → x'.w892331 I → w189010 x ∅ → w189010 x' ∅ →
      IntegrableOn (fun t => w938749 I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, w938749 I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have : x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.v584922 h ht, hB'.v584922 h' ht]
    simp [this, w195843]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha : 0 < a := pos a mem
    have first : ∀ {y : w142571 N}, w189010 y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht w630299 =>
      hy t a ht w630299 fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (w660696 h ha.le).1 (w660696 h' ha.le).1 (w660696 h ha.le).2 (w660696 h' ha.le).2
      (hB.w433116 ha.le) (hB'.w433116 ha.le)
    obtain ⟨w318804, eq⟩ := w605594 (f := fun t => w938749 I (x t) (x' t)) (c := w938749 I (x a) (x' a)) ha
      (fun t ht w630299 => by rw [first hB t ht w630299, first hB' t ht w630299])
      (fun t ht => by rw [w433116, w433116, w187229 _ ht, w187229 _ ht]) int
    refine ⟨w318804, ?_⟩
    rw [eq, w660813 m hx h (a := ⟨a, ha.le⟩) ha (first hB), w660813 m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (w933315 _ _ _ _).trans (add_le_add ?_ le)
    exact (w903466.v039638 _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (w153329 m (h.pos a ha) (h'.pos a ha)) ha.le)

theorem v591684 (m : w915910 N) (hx : x.v887503) (hx' : x'.v887503) (h : x.w892331 I) (h' : x'.w892331 I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, w938749 I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := w211849 h
  obtain ⟨B', pos', hB'⟩ := w211849 h'
  exact (w660645 m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2

theorem v691460 (m : w915910 N) (hx : x.v887503) (hx' : x'.v887503) (h : x.w892331 I) (h' : x'.w892331 I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → w938749 I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (v591684 m hx hx' h h').trans ?_
  have le : ∫ t in Set.Ioi 0, w938749 I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => w861443 _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, w195843]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]

end w357961.w226869
