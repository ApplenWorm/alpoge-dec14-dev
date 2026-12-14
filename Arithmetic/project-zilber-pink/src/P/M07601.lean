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

theorem w861443 (I : Finset N) (Y Y' : v973332 N) : 0 ≤ w938749 I Y Y' :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem w195843 (I : Finset N) (Y : v973332 N) : w938749 I Y Y = 0 := by simp [w938749]

theorem w791454 (m : w915910 N) {Z Y : v973332 N} (w512847 : Z.w662836 I) (le : Z ≤ Y) :
    dist (m.F (w142571.F Z)) (m.F (w142571.F Y)) = √(w536605 I Z - w536605 I Y) := by
  obtain ⟨hc, w655231⟩ := w617725 w512847 le
  have sq : dist (m.F (w142571.F Z)) (m.F (w142571.F Y)) ^ 2 = w536605 I Z - w536605 I Y := by
    rw [m.rep.w075569 w348829 m.w218559 (w687185 w512847) (w687185 (w512847.trans le)) hc, w705745 hc.1 hc.2.1,
      (w617725 w512847 le_rfl).2, (w617725 (w512847.trans le) le_rfl).2, w655231]
    ring
  rw [← sq, Real.sqrt_sq dist_nonneg]

theorem w153329 (m : w915910 N) {Y Y' : v973332 N} (hY : Y.w662836 I) (hY' : Y'.w662836 I) :
    dist (m.F (w142571.F Y)) (m.F (w142571.F Y')) ≤ w938749 I Y Y' := by
  have hm : (Y ⊓ Y').w662836 I := le_inf hY hY'
  refine (dist_triangle_left _ _ (m.F (w142571.F (Y ⊓ Y')))).trans_eq ?_
  rw [w791454 m hm inf_le_left, w791454 m hm inf_le_right, w938749, add_comm]

def w189010 (x : w142571 N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem w189010.mono {B B' : Finset ℝ} (h : w189010 x B) (le : B ⊆ B') : w189010 x B' :=
  fun s t hs hst hB => h s t hs hst fun b hb => hB b (le hb)

omit [DecidableEq N] in
theorem w211849 (h : x.w892331 I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ w189010 x B := by
  classical
  obtain ⟨mono, fin, left, -, -, -, -⟩ := h
  refine ⟨(fin.toFinset.image fun v => sSup {u | x u = v}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hB => ?_⟩
  by_contra w713276
  set S : Set ℝ := {u | x u = x s}
  have below : ∀ u ∈ S, u < t := fun u hu =>
    lt_of_not_ge fun hut => w713276 (le_antisymm (mono hst) (hu ▸ mono hut))
  have ne : S.Nonempty := ⟨s, rfl⟩
  have ub : t ∈ upperBounds S := fun u hu => (below u hu).le
  have hs' : s ≤ sSup S := le_csSup ⟨t, ub⟩ rfl
  have lt : sSup S < t := by
    refine (csSup_le ne ub).lt_of_ne fun e => ?_
    obtain ⟨ε, hε, hc⟩ := left t
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ne (show t - ε < sSup S by linarith)
    exact w713276 (hu.symm.trans (hc u ⟨hut, ub hu⟩))
  rcases hB _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, fin.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩,
    hs.trans_le hs'⟩) with h1 | h1 <;> linarith

omit [DecidableEq N] in
theorem w189010.w433116 {B : Finset ℝ} (h : w189010 x B) {a : ℝ} (ha : 0 ≤ a) :
    w189010 (w433116 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hB
  show v036057 (fun t => x (t + a)) s = v036057 (fun t => x (t + a)) t
  rw [w187229 _ hs, w187229 _ (hs.trans_le hst)]
  refine h (s + a) (t + a) (by linarith) (by linarith) fun b hb => ?_
  rcases eq_or_ne b a with rfl | hba
  · left; linarith
  rcases hB (b - a) (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩) with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

omit [DecidableEq N] in
theorem w189010.v584922 (h : w189010 x ∅) (on : x.w892331 I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left t T) (by simp)]
  exact top_unique (hT ▸ on.mono (le_max_right t T))

theorem w605594 {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have h1 : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => (first t ht.1 ht.2).symm) measurableSet_Ioc
  have shift : (Set.Ioi a).indicator f = fun t => (Set.Ioi 0).indicator g (t - a) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos]
    split_ifs with ht
    · rw [tail _ (sub_pos.2 ht), sub_add_cancel]
    · rfl
  have h2 : IntegrableOn f (Set.Ioi a) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, shift]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hg).comp_sub_right a
  have split : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha.le
  refine ⟨split ▸ h1.union h2, ?_⟩
  rw [← split, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc fun t ht => first t ht.1 ht.2, setIntegral_const,
    ← integral_indicator measurableSet_Ioi, shift, integral_sub_right_eq_self (fun t => (Set.Ioi 0).indicator g t) a,
    integral_indicator measurableSet_Ioi, split]
  simp [measureReal_def, ha.le]

theorem w660645 (m : w915910 N) (n : ℕ) : ∀ {x x' : w142571 N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.v887503 → x'.v887503 → x.w892331 I → x'.w892331 I → w189010 x B → w189010 x' B →
      IntegrableOn (fun t => w938749 I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, w938749 I (x t) (x' t) := by
  induction n with
  | zero =>
    intro x x' B hB _ hx hx' h h' b b'
    obtain rfl : B = ∅ := by simpa using hB
    obtain rfl : x = x' := funext fun t => (le_or_gt t 0).elim (fun ht => by rw [hx.2 t ht, hx'.2 t ht])
      fun ht => by rw [b.v584922 h ht, b'.v584922 h' ht]
    simp [w195843]
  | succ n ih =>
    intro x x' B hB pos hx hx' h h' b b'
    rcases B.eq_empty_or_nonempty with rfl | w713276
    · exact ih ∅ (by simp) pos hx hx' h h' b b'
    set a := B.min' w713276
    have ha : 0 < a := pos a (B.min'_mem w713276)
    have first : ∀ {y : w142571 N}, w189010 y B → ∀ t : ℝ, 0 < t → t ≤ a → y t = y a :=
      fun hy t ht w630299 => hy t a ht w630299 fun c hc => Or.inr (B.min'_le c hc)
    have card : ((B.erase a).image (· - a)).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (B.min'_mem w713276)]; omega)
    have pos' : ∀ c ∈ (B.erase a).image (· - a), 0 < c := by
      simp only [Finset.forall_mem_image, Finset.mem_erase, sub_pos]
      exact fun c ⟨hca, hc⟩ => (B.min'_le c hc).lt_of_ne' hca
    obtain ⟨rc, w156232⟩ := w660696 h ha.le
    obtain ⟨w797114, rh'⟩ := w660696 h' ha.le
    obtain ⟨int, le⟩ := ih _ card pos' rc w797114 w156232 rh' (b.w433116 ha.le) (b'.w433116 ha.le)
    obtain ⟨fint, w185030⟩ := w605594 (f := fun t => w938749 I (x t) (x' t)) (c := w938749 I (x a) (x' a)) ha
      (fun t ht w630299 => by simp only [first b t ht w630299, first b' t ht w630299])
      (fun t ht => by simp only [w226869.w433116, w187229 _ ht]) int
    refine ⟨fint, ?_⟩
    rw [w660813 m hx h (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b),
      w660813 m hx' h' (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b'), w185030]
    refine (w933315 _ _ _ _).trans (add_le_add ?_ le)
    erw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left (w153329 m (h.pos a ha) (h'.pos a ha)) ha.le

theorem v591684 (m : w915910 N) (hx : x.v887503) (hx' : x'.v887503) (h : x.w892331 I) (h' : x'.w892331 I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, w938749 I (x t) (x' t) := by
  obtain ⟨B, hB, w279451⟩ := w211849 h
  obtain ⟨B', hB', w601419⟩ := w211849 h'
  exact (w660645 m _ (B ∪ B') le_rfl
    (fun b hb => (Finset.mem_union.1 hb).elim (hB b) (hB' b)) hx hx' h h'
    (w279451.mono Finset.subset_union_left) (w601419.mono Finset.subset_union_right)).2

theorem v691460 (m : w915910 N) (hx : x.v887503) (hx' : x'.v887503) (h : x.w892331 I) (h' : x'.w892331 I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → w938749 I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (v591684 m hx hx' h h').trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 T) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_]
  · refine (Real.le_norm_self _).trans <|
      (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t ht => ?_).trans_eq
        (by simp [measureReal_def, hT, mul_comm])
    rw [Real.norm_of_nonneg (w861443 I _ _)]
    exact close t ht.1
  · rw [top t (lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩), w195843]

end w357961.w226869
