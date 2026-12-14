module
public import P.M91256
public import P.M94873
import P.M16751
import P.M80197
import all P.M26719

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w558297
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def w043184 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : v873289 W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : w583508 W n := w901719 D n (w043184 γ j)

theorem w228020 {γ : ℝ → ℝ≥0} (h : w485894 p γ) (j i : ℕ) : w485894 p (w043184 γ j i) := by
  unfold w043184
  split_ifs
  exacts [h, w695525.w766684]

variable {D : v873289 W} [W.IsDense] {E : w131897 → ZMod (p ^ n)}

theorem w335412 (hp : 7 ≤ p) (hE : w369767 E) {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') (hj : j ≤ n) :
    w530770 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * w025060 p γ γ' := by
  rw [low, low, (w625531 (w228020 h j) (w228020 h' j') 1 hE).2.2, D.w288990 (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => w025060 p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [w043184, h₁, h₂, ite_true, w025060]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [w043184, h₁.not_gt]

theorem w535709 (D : v873289 W) (hE : w369767 E) :
    ∃ w264715, w560912.w880964 (w532075 W n E) w264715 ∧ ∀ y ∈ w695525.w604208 D E, w560912.w746031 (w532075 W n E) w264715 y := by
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨w224517, -, -, w990904, -⟩ := w802348 (D := D) hE hB
  refine ⟨_, w224517, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact w990904 γ hγ

omit [W.IsDense] in
theorem w619282 {γ : ℝ → ℝ≥0} (h : w485894 p γ) (j : ℕ) : low D n γ j E ∈ w695525.w604208 D E :=
  ⟨_, w228020 h j, rfl⟩

section One
variable (h : w080701.w478944 p η l) (L : w057328 D η l)
include h
theorem w601602 (hj : j ≤ n) (hE : w369767 E) : w623087 (w532075 W n E) ((L.G j).up n E) (low D n (w609296 η l) j E) :=
  ((L.good j).w649889 h hj).2.2.2.2.2 E hE
theorem w303705 (hj : j ≤ n) (hE : w369767 E) : w225675 ((L.G j).up n E) ^ 2 = j * v489123 η :=
  (L.good j).w803044 h (w551233.w185481 hj hE)
theorem w021580 (hj : j ≤ n) (hE : w369767 E) {u : W.M.F} (hu : v050344 E u) : 0 ≤ w530770 ((L.G j).up n E) u :=
  w398690 ((L.good j).w649889 h hj).1 ((L.good j).w649889 h hj).2.1 hE (hu.w982659 hE.1)
theorem w478570 (hj : j ≤ n) (hE : w369767 E) {y : w583508 W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * v489123 η ≤ w530770 ((L.G j).up n E) (y E) := by
  obtain ⟨w228972, -, w328156, -⟩ := (L.good j).w649889 h hj
  have := w504155 (ϱ := 1) w228972 (by simpa only [one_smul] using w328156) hE.1 (f := id) hE (hy.v062926 hE)
    (w405072.1 (v171196.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, w303705 h L hj hE] at this
theorem w681039 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (w695525.w860638.2 (L.w968797 h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using w551233.w227277 h (L.good j') hj hG' hE
end One

section Two
variable (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (L : w057328 D η l) (L' : w057328 D η' l')
include h h'
theorem w307558 (hj : j ≤ n) (hj' : j' ≤ n) (hE : w369767 E) :
    w530770 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * w025060 p (w609296 η l) (w609296 η' l') := by
  obtain ⟨w264715, w224517, w990904⟩ := w535709 D hE
  rw [← w335412 (D := D) h.w868376 hE (w856684 η l) (w856684 η' l') hj]
  exact (w885876 w224517 (w990904 _ (w619282 (w856684 η l) j)) (w990904 _ (w619282 (w856684 η' l') j'))
    (w601602 h L hj hE) (w601602 h' L' hj' hE)).1
theorem w544564 (sub : w247121 η' l' ⊆ w247121 η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : w369767 E) :
    j * v489123 η' ≤ w530770 ((L'.G j).up n E) ((L.G j').up n E) := by
  have w228972 := fun i (hi : i ≤ n) => w551233.w990687 hi (L'.good i).w228972
  have top := (w551233.w990687 hj' (L.good j').w228972).eqv
  exact w478570 h' L' (hj.trans hj') hE top (Le.trans (w228972 j (hj.trans hj')).eqv (w228972 j' hj') top
    (L'.w968797 h' hj hj') (w551233.w968797 hj' (v707039 h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem w970058 (h : w080701.w478944 p η l) : 0 < lo η l := mul_pos (by linarith [h.w079641]) (by linarith [h.w173977])
omit [Fact p.Prime] in
theorem w762590 (h : w080701.w478944 p η l) : lo η l < v579514 η l := by rw [lo, v579514]; nlinarith [h.w512593, h.w079641]
omit [Fact p.Prime] in
theorem v576431 (h : w080701.w478944 p η l) : 5 * v579514 η l < 6 * lo η l := by rw [lo, v579514]; nlinarith [h.w173977, h.w079641]
omit [Fact p.Prime] in
theorem w242376 (h : w080701.w478944 p η l) : v489123 η = Real.log (v579514 η l) - Real.log (lo η l) := by
  have w702372 : l ≠ 0 := ne_of_gt (by linarith [h.w079641])
  rw [← Real.log_div ((w970058 h).trans (w762590 h)).ne' (w970058 h).ne', lo, v579514, mul_div_mul_left _ _ w702372, v489123]

omit [Fact p.Prime] in
theorem w304009 (η l η' l' μ : ℝ) : (w609296 η l μ * w609296 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (v579514 η l) (v579514 η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ w247121 η l <;> by_cases b : μ ∈ w247121 η' l' <;> simp [w609296, a, b, ← w247121.eq_1]
theorem w312083 (h : min (v579514 η l) (v579514 η' l') ≤ max (lo η l) (lo η' l')) :
    w025060 p (w609296 η l) (w609296 η' l') = 0 := by
  simp [w025060, w304009, Set.Ioo_eq_empty h.not_gt]
theorem w049690 (h : w080701.w478944 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : v579514 η'' l'' = min (v579514 η l) (v579514 η' l')) : w025060 p (w609296 η l) (w609296 η' l') = v489123 η'' := by
  rw [← h.w172837.1, w025060]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [w304009, ← a, ← b]
  by_cases c : μ ∈ w247121 η'' l'' <;> simp [w609296, c, ← w247121.eq_1]

theorem w035912 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (h'' : w080701.w478944 p η'' l'') (L : w057328 D η l)
    (L' : w057328 D η' l') (L'' : w057328 D η'' l'') (a : lo η' l' = lo η l) (b : v579514 η' l' = lo η'' l'')
    (c : v579514 η'' l'' = v579514 η l) (hj : j ≤ n) (hE : w369767 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : w247121 η' l' ⊆ w247121 η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (w762590 h'').le)
  have w042486 : w247121 η'' l'' ⊆ w247121 η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (w762590 h').le) c.le
  have h₁ := w544564 h h' L L' sub' le_rfl hj hE
  have h₂ := w544564 h h'' L L'' w042486 le_rfl hj hE
  have h₃ := w307558 h' h'' L' L'' hj hj hE
  rw [w312083 ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := w828581 ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : v489123 η = v489123 η' + v489123 η'' := by rw [w242376 h, w242376 h', w242376 h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [v758105, w909958, w303705 h L hj hE, w303705 h' L' hj hE, w303705 h'' L'' hj hE, add]
  rw [w044525] at h₁ h₂
  linarith

variable (D) in
theorem w869576 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ v579514 η l) : ∃ η' l', w080701.w478944 p η' l' ∧ lo η' l' = a ∧ v579514 η' l' = b ∧ Nonempty (w057328 D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (w762590 h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := w219428 h.w868376 (h₁.trans ha) hab (hb.trans h₂) (by linarith [v576431 h])
  exact ⟨η', l', h', e₁, e₂, w481693 h'⟩

def w098372 (L' : w057328 D η' l') (L : w057328 D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : w131897 → ZMod (p ^ n)⦄, w369767 E → ∀ ⦃u : W.M.F⦄, v050344 E u →
    w530770 u ((L'.G j).up n E) ≤ w530770 u ((L.G j).up n E)

theorem w425425 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (h'' : w080701.w478944 p η'' l'') (L : w057328 D η l)
    (L' : w057328 D η' l') (L'' : w057328 D η'' l'') (a : lo η' l' = lo η l) (b : v579514 η' l' = lo η'' l'')
    (c : v579514 η'' l'' = v579514 η l) : w098372 L' L ∧ w098372 L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [w035912 h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (w828581 _ _ _)
  · exact le_add_of_nonneg_right (w044525 u _ ▸ w021580 h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (w044525 u _ ▸ w021580 h' L' hj hE hu)

theorem v403238 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) (L : w057328 D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < v579514 η l) :
    ∃ η' l', w080701.w478944 p η' l' ∧ lo η' l' = a ∧ v579514 η' l' = v579514 η l ∧ ∃ L' : w057328 D η' l', w098372 L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := w869576 D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := w869576 D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (w425425 h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem w681988 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) (L : w057328 D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ v579514 η l) :
    ∃ η' l', w080701.w478944 p η' l' ∧ lo η' l' = lo η l ∧ v579514 η' l' = b ∧ ∃ L' : w057328 D η' l', w098372 L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := w869576 D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := w869576 D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (w425425 h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem w080226 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (hI : w247121 η l ⊆ v383305 p) (L : w057328 D η l)
    (L' : w057328 D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : w369767 E) :
    j * w025060 p (w609296 η l) (w609296 η' l') ≤ w530770 ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (w551233.w990687 hj' (L'.good j').w228972).eqv.v062926 hE
  rcases le_or_gt (min (v579514 η l) (v579514 η' l')) (max (lo η l) (lo η' l')) with w231040 | lt
  · rw [w312083 w231040, mul_zero]
    exact w021580 h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, w975583⟩ := v403238 h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : w247121 η₁ l₁ ⊆ v383305 p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, w441267⟩ := w681988 h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : w247121 η₂ l₂ ⊆ w247121 η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [w049690 h₂ (a₂.trans a₁) b₂, w044525]
  exact ((w544564 h' h₂ L' L₂ sub hj hj' hE).trans_eq (w044525 _ _)).trans
    ((w441267 (hj.trans hj') hE fix).trans (w975583 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem w317289 (γ γ' : ℝ → ℝ≥0) : w025060 p γ γ' = w025060 p γ' γ := by simp only [w025060, mul_comm]

theorem w843773 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (hI : w247121 η l ⊆ v383305 p) (hI' : w247121 η' l' ⊆ v383305 p)
    (L : w057328 D η l) (L' : w057328 D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : w369767 E) :
    w530770 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * w025060 p (w609296 η l) (w609296 η' l') := by
  refine le_antisymm (w307558 h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact w080226 h h' hI L L' le hj' hE
  · rw [min_eq_right le, w317289, w044525]
    exact w080226 h' h hI' L' L le hj hE

end w357961.w560388.w558297
