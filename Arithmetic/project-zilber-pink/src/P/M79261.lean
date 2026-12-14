module
public import P.M22600
public import P.M18918
import P.M21432
import P.M08120
import all P.M15952

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.w558297
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def w043184 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : v873289 W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : w583508 W n := w901719 D n (w043184 γ j)

theorem w228020 {γ : ℝ → ℝ≥0} (h : w485894 p γ) (j i : ℕ) : w485894 p (w043184 γ j i) := by
  unfold w043184
  split_ifs
  exacts [h, w695525.w766684]

omit [Fact p.Prime] in
private theorem w148308 (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (w043184 γ j i μ * w043184 γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [w043184, lt_min_iff]
  split_ifs <;> simp_all

variable {D : v873289 W} [W.IsDense] {E : w131897 → ZMod (p ^ n)}

theorem w335412 (hp : 7 ≤ p) (hE : w369767 E) {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ')
    (hj : j ≤ n) :
    w530770 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * w025060 p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (w043184 γ j i μ * w043184 γ' j' i μ : ℝ) ∂w099946 p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [w148308, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (w625531 (w228020 h j) (w228020 h' j') 1 hE).2.2, D.w288990 (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => w025060 p γ γ') fun i hi => by
      simp only [w148308, Finset.mem_range.1 hi, ↓reduceIte, w025060],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem w535709 (D : v873289 W) (hE : w369767 E) :
    ∃ w264715, w560912.w880964 (w532075 W n E) w264715 ∧ ∀ y ∈ w695525.w604208 D E, w560912.w746031 (w532075 W n E) w264715 y := by
  obtain ⟨B, hB⟩ := hE.w763413
  obtain ⟨w224517, -, -, w990904, -⟩ := w802348 (D := D) hE hB
  exact ⟨_, w224517, fun _ ⟨γ, hγ, e⟩ => e ▸ w990904 γ hγ⟩

omit [W.IsDense] in
theorem w619282 {γ : ℝ → ℝ≥0} (h : w485894 p γ) (j : ℕ) : low D n γ j E ∈ w695525.w604208 D E :=
  ⟨w043184 γ j, w228020 h j, rfl⟩

section One
variable (h : w080701.w478944 p η l) (L : w057328 D η l)
include h
theorem w601602 (hj : j ≤ n) (hE : w369767 E) :
    w623087 (w532075 W n E) ((L.G j).up n E) (low D n (w609296 η l) j E) :=
  ((L.good j).w649889 h hj).2.2.2.2.2 E hE

theorem w303705 (hj : j ≤ n) (hE : w369767 E) : w225675 ((L.G j).up n E) ^ 2 = j * v489123 η :=
  (L.good j).w803044 h (w551233.w185481 hj hE)

theorem w021580 (hj : j ≤ n) (hE : w369767 E) {u : W.M.F} (hu : v050344 E u) :
    0 ≤ w530770 ((L.G j).up n E) u :=
  w398690 ((L.good j).w649889 h hj).1 ((L.good j).w649889 h hj).2.1 hE (hu.w982659 hE.1)

theorem w478570 (hj : j ≤ n) (hE : w369767 E) {y : w583508 W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * v489123 η ≤ w530770 ((L.G j).up n E) (y E) := by
  obtain ⟨w228972, -, w963061, -⟩ := (L.good j).w649889 h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, w303705 h L hj hE] using
    w504155 (δ := 0) w228972 (ϱ := 1) (by simpa only [one_smul] using w963061) hE.1
      (f := id) hE (hy.v062926 hE) ((w405072.1 (v171196.1 le)) E hE)

theorem w681039 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (w695525.w860638.2 (w057328.w968797 h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' w745764 => ?_
    simpa using w551233.w227277 h (L.good j') hj hG' w745764

end One

section Two
variable (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (L : w057328 D η l)
  (L' : w057328 D η' l')
include h h'
theorem w307558 (hj : j ≤ n) (hj' : j' ≤ n) (hE : w369767 E) :
    w530770 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * w025060 p (w609296 η l) (w609296 η' l') := by
  obtain ⟨w264715, w224517, w990904⟩ := w535709 D hE
  rw [← w335412 (D := D) h.w868376 hE (w856684 η l) (w856684 η' l') hj]
  exact (w885876 w224517 (w990904 _ (w619282 (w856684 η l) j))
    (w990904 _ (w619282 (w856684 η' l') j')) (w601602 h L hj hE) (w601602 h' L' hj' hE)).1

theorem w544564 (sub : w247121 η' l' ⊆ w247121 η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : w369767 E) :
    j * v489123 η' ≤ w530770 ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').w649889 h hj'
  refine w478570 h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').w649889 h' hj').1 r.1.eqv
    (w057328.w968797 h' L' hj hj') (w551233.w968797 hj' (w357961.w560388.v707039 h h' sub L L' j')))
  exact ((L'.good j).w649889 h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem w970058 (h : w080701.w478944 p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.w173977, h.v596482]

omit [Fact p.Prime] in
theorem w762590 (h : w080701.w478944 p η l) : lo η l < v579514 η l := by
  rw [lo, v579514]; nlinarith [h.w512593, h.v596482]

omit [Fact p.Prime] in
theorem v576431 (h : w080701.w478944 p η l) : 5 * v579514 η l < 6 * lo η l := by
  rw [lo, v579514]; nlinarith [h.w173977, h.v596482]

omit [Fact p.Prime] in
theorem w242376 (h : w080701.w478944 p η l) : v489123 η = Real.log (v579514 η l) - Real.log (lo η l) := by
  rw [← Real.log_div (w970058 h |>.trans (w762590 h)).ne' (w970058 h).ne', v489123, v579514, lo,
    mul_div_mul_left _ _ (by linarith [h.v596482] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem w304009 (η l η' l' μ : ℝ) : (w609296 η l μ * w609296 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (v579514 η l) (v579514 η' l'))).indicator 1 μ := by
  simp only [w609296, w247121, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem w312083 (h : min (v579514 η l) (v579514 η' l') ≤ max (lo η l) (lo η' l')) :
    w025060 p (w609296 η l) (w609296 η' l') = 0 := by
  simp only [w025060, w304009, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem w049690 (h : w080701.w478944 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : v579514 η'' l'' = min (v579514 η l) (v579514 η' l')) : w025060 p (w609296 η l) (w609296 η' l') = v489123 η'' := by
  rw [w025060, ← h.w172837.1]
  congr 1
  funext μ
  rw [w304009, ← a, ← b]
  simp only [w609296, w247121, Set.indicator_apply]
  split_ifs <;> simp

theorem w035912 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l')
    (h'' : w080701.w478944 p η'' l'') (L : w057328 D η l) (L' : w057328 D η' l')
    (L'' : w057328 D η'' l'') (a : lo η' l' = lo η l) (b : v579514 η' l' = lo η'' l'')
    (c : v579514 η'' l'' = v579514 η l) (hj : j ≤ n) (hE : w369767 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    w544564 h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [w762590 h''])) le_rfl hj hE
  have s'' :=
    w544564 h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [w762590 h']) c.le) le_rfl hj hE
  have x := w307558 h' h'' L' L'' hj hj hE
  rw [w312083 (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * v489123 η = j * v489123 η' + j * v489123 η'' := by
    rw [w242376 h, w242376 h', w242376 h'', a, b, c]; ring
  have d := v758105 ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [w909958, w303705 h L hj hE, w303705 h' L' hj hE, w303705 h'' L'' hj hE] at d
  have w279451 := w828581 ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [w044525 _ ((L'.G j).up n E), w044525 _ ((L''.G j).up n E)] at w279451
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem w869576 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ v579514 η l) :
    ∃ η' l', w080701.w478944 p η' l' ∧ lo η' l' = a ∧ v579514 η' l' = b ∧ Nonempty (w057328 D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (w762590 h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    w219428 h.w868376 (by linarith) hab (by linarith) (by linarith [v576431 h])
  exact ⟨η', l', h', e, e', w481693 h'⟩

def w098372 (L' : w057328 D η' l') (L : w057328 D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : w131897 → ZMod (p ^ n)⦄, w369767 E → ∀ ⦃u : W.M.F⦄, v050344 E u →
    w530770 u ((L'.G j).up n E) ≤ w530770 u ((L.G j).up n E)

theorem w425425 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l')
    (h'' : w080701.w478944 p η'' l'') (L : w057328 D η l) (L' : w057328 D η' l')
    (L'' : w057328 D η'' l'') (a : lo η' l' = lo η l) (b : v579514 η' l' = lo η'' l'')
    (c : v579514 η'' l'' = v579514 η l) : w098372 L' L ∧ w098372 L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [w035912 h h' h'' L L' L'' a b c hj hE] <;>
    linarith [w828581 u ((L'.G j).up n E) ((L''.G j).up n E), w021580 h'' L'' hj hE hu,
      w021580 h' L' hj hE hu, w044525 u ((L''.G j).up n E), w044525 u ((L'.G j).up n E)]

theorem v403238 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) (L : w057328 D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < v579514 η l) :
    ∃ η' l', w080701.w478944 p η' l' ∧ lo η' l' = a ∧ v579514 η' l' = v579514 η l ∧
      ∃ L' : w057328 D η' l', w098372 L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := w869576 D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := w869576 D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (w425425 h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem w681988 (h : w080701.w478944 p η l) (hI : w247121 η l ⊆ v383305 p) (L : w057328 D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ v579514 η l) :
    ∃ η' l', w080701.w478944 p η' l' ∧ lo η' l' = lo η l ∧ v579514 η' l' = b ∧
      ∃ L' : w057328 D η' l', w098372 L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := w869576 D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := w869576 D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (w425425 h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem w080226 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (hI : w247121 η l ⊆ v383305 p)
    (L : w057328 D η l) (L' : w057328 D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : w369767 E) :
    j * w025060 p (w609296 η l) (w609296 η' l') ≤ w530770 ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').w649889 h' hj').1.eqv.v062926 hE
  by_cases hd : min (v579514 η l) (v579514 η' l') ≤ max (lo η l) (lo η' l')
  · rw [w312083 hd, mul_zero]
    exact w021580 h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    v403238 h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : w247121 η₁ l₁ ⊆ w247121 η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    w681988 h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := w544564 h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [w049690 h₂ (e₂.trans e₁) f₂, w044525]
  exact (s.trans_eq (w044525 _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem w317289 (γ γ' : ℝ → ℝ≥0) : w025060 p γ γ' = w025060 p γ' γ := by
  simp only [w025060, mul_comm]

theorem w843773 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (hI : w247121 η l ⊆ v383305 p)
    (hI' : w247121 η' l' ⊆ v383305 p) (L : w057328 D η l) (L' : w057328 D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : w369767 E) :
    w530770 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * w025060 p (w609296 η l) (w609296 η' l') := by
  refine le_antisymm (w307558 h h' L L' hj hj' hE) ?_
  rcases le_total j j' with w610183 | w610183
  · rw [min_eq_left w610183]
    exact w080226 h h' hI L L' w610183 hj' hE
  · rw [min_eq_right w610183, w044525, w317289]
    exact w080226 h' h hI' L' L w610183 hj hE

end w357961.w534253.w357961.w560388.w558297
