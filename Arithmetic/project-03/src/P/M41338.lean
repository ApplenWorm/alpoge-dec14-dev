module

public import P.M19127
public import P.M50951
import P.M49463

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

def v825352 (f : M.tov747052.w775052) : M.Sub Unit := v747052.Sub.v945542 f ⊤
def Stab (f : M.tov747052.w775052) (S : M.Sub Unit) : Prop := S.v945542 f ≤ S
theorem w221558 (u : M.tov747052.w775052ˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    w322504.w553964 (M := M) (S.v945542 u.1) = w322504.w553964 S := by
  obtain ⟨φ, hφ, h⟩ := w322504.w353791 u
  rw [← h, hφ ι S]
theorem w547876 (u : M.tov747052.w775052ˣ) : ∃ φ : M.tov747052.Hom M.tov747052,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.v945542 u.1 := v747052.w353791 u
def w960654 (u : M.tov747052.w775052ˣ) : M.tov747052.Hom M.tov747052 := (w547876 u).choose
theorem w158848 (u : M.tov747052.w775052ˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (w960654 u).app ι S = S.v945542 u.1 :=
  (w547876 u).choose_spec ι S
theorem w577193 (u : M.tov747052.w775052ˣ) (S : M.Sub Unit) : w322504.w553964 (M := M) ((w960654 u).app Unit S) = w322504.w553964 S := by
  rw [w158848, w221558]
def w610807 (u : M.tov747052.w775052ˣ) (x : M.F) : M.F := w322504.w842033 (w960654 u) (w577193 u) x
theorem w440119 (u : M.tov747052.w775052ˣ) (x : M.F) (a : ℝ) : (w610807 u x).step a = (x.step a).v945542 u.1 :=
  w158848 u Unit _
theorem w543881 (u u' : M.tov747052.w775052ˣ) (x : M.F) : w610807 (u * u') x = w610807 u (w610807 u' x) :=
  w560912.ext (funext fun a => by simp only [w440119, Units.val_mul, v747052.Sub.w135733])
theorem w836857 (u : M.tov747052.w775052ˣ) (x y : M.F) : w610807 u (x ⊞₂ y) = w610807 u x ⊞₂ w610807 u y := w322504.w127528 _ _ x y
theorem w777593 (u : M.tov747052.w775052ˣ) (c : ℝ≥0) (x : M.F) : w610807 u (c • x) = c • w610807 u x := w322504.w919229 _ _ c x
theorem w767119 (u : M.tov747052.w775052ˣ) (x y : M.F) : w530770 (w610807 u x) (w610807 u y) = w530770 x y := w322504.w948989 _ _ x y
theorem w551076 {u : M.tov747052.w775052ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : w610807 u x = x :=
  w560912.ext (funext fun a => (w440119 u x a).trans (w322504.w481802 (h a) (w221558 u _).ge))

section Calculus
variable {e f g : M.tov747052.w775052} {S : M.Sub Unit}
theorem w613999 (f g : M.tov747052.w775052) : v825352 (f * g) = (v825352 g).v945542 f := v747052.Sub.w135733 f g ⊤
theorem w675749 (f g : M.tov747052.w775052) : v825352 (f * g) ≤ v825352 f := v747052.Sub.w571547 f g
theorem w278915 (f g : M.tov747052.w775052) : v825352 (f + g) ≤ v825352 f ⊔ v825352 g := v747052.Sub.w588601 f g ⊤
theorem w305339 : v825352 f = ⊥ ↔ f = 0 := v747052.Sub.w924329
theorem w210015 (he : e * e = e) : v825352 f ≤ v825352 e ↔ e * f = f := v747052.Sub.w827412 he
theorem w291878 (f : M.tov747052.w775052) (S : M.Sub Unit) : S.v945542 f ≤ v825352 f := v747052.Sub.w316784 f le_top
theorem w832570 (f : M.tov747052.w775052) : w322504.w553964 (v825352 f) = w322504.v857391 f := rfl

theorem Stab.v665726 (S : M.Sub Unit) : Stab 0 S := (v747052.Sub.w661116 S).trans_le bot_le
theorem Stab.v122109 (S : M.Sub Unit) : Stab 1 S := (v747052.Sub.w830938 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (v747052.Sub.w135733 f g S).trans_le ((v747052.Sub.w316784 f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (v747052.Sub.w588601 f g S).trans (sup_le hf hg)
theorem Stab.v121055 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (v747052.Sub.w712659 f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (v747052.Sub.w245241 c f S).trans hf
theorem Stab.v078602 {J : Type*} {s : Finset J} {a : J → M.tov747052.w775052} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := v747052.Sub.w962122 h

theorem w521557 {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, w322504.v857391 f ≤ r n) : f = 0 :=
  w322504.w794152.1 (le_antisymm (ge_of_tendsto hr h) (w322504.w445682 f))
end Calculus

structure w067741 (M : w322504.{0} K) where
  π : ℤ → M.tov747052.w775052
  idem : ∀ i, π i * π i = π i
  w775305 : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, v825352 (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * w322504.w553964 (v825352 (π i))
namespace w067741
variable (G : w067741 M)
def v494659 (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, v825352 (G.π l)
def v269580 (i : ℤ) : M.Sub Unit := ⨆ l < i, v825352 (G.π l)
def w083006 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem w425475 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.w775305 i j h]

theorem w087908 (a : ℤ → M.tov747052.w775052) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.w775305 j i h, mul_zero],
    mul_assoc, G.idem]

theorem w251827 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.w087908 1 hi

theorem w615180 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.w251827 (h hi)

theorem w912097 : Tendsto (fun s : Finset ℤ => w322504.v857391 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.w615180 subset_rfl
  have mono : Monotone fun s : Finset ℤ => v825352 (∑ i ∈ s, G.π i) := fun s t h =>
    (w210015 (idem t)).2 (G.w615180 h)
  have top : ⨆ s : Finset ℤ, v825352 (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (w694147.w446637 mono).const_sub M.v296260
  rw [top, w322504.w230914, ← w322504.v296260, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (w322504.w472516 (v747052.Sub.w551292 (idem s))).symm

theorem w626800 : Summable fun i : ℤ => w322504.w553964 (v825352 (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (w322504.w847496 _)]
  exact le_mul_of_one_le_left (w322504.w847496 _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem w067739 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * w322504.w553964 (v825352 (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.w626800.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (w322504.w847496 _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (w322504.w847496 _)

theorem w357731 (f : M.tov747052.w775052) : v825352 f = ⨆ i, v825352 (f * G.π i) := by
  simp only [w613999, ← w322504.w989222, G.total]
  rfl

theorem w061948 {f g : M.tov747052.w775052} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← w305339, G.w357731]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, w305339]

theorem w068013 {f g : M.tov747052.w775052} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (w521557 G.w912097 (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (w322504.w606456 _ _).1

theorem v378646 (a : ℤ → M.tov747052.w775052) : ∃ u : M.tov747052.w775052, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := w322504.w509447 (fun i => a i * G.π i)
    (G.w626800.of_nonneg_of_le (fun _ => w322504.w445682 _) fun i => (w322504.w606456 _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (w521557 hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.w087908 a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (w322504.w606456 _ _).1

def v688623 (f : ℤ → K) : M.tov747052.w775052 := (G.v378646 fun i => f i • 1).choose
theorem w984951 (f : ℤ → K) (i : ℤ) : G.v688623 f * G.π i = f i • G.π i := by
  rw [v688623, (G.v378646 fun i => f i • 1).choose_spec i, smul_one_mul]
theorem w459284 (f : ℤ → K) (i : ℤ) : G.π i * G.v688623 f = f i • G.π i := G.w061948 fun j => by
  rw [mul_assoc, w984951, mul_smul_comm, smul_mul_assoc, w425475]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem w105532 (f g : ℤ → K) : G.v688623 (f * g) = G.v688623 f * G.v688623 g := G.w061948 fun i => by
  rw [mul_assoc, w984951, w984951, mul_smul_comm, w984951, smul_smul, Pi.mul_apply, mul_comm]
theorem w249843 (f g : ℤ → K) : G.v688623 (f + g) = G.v688623 f + G.v688623 g := G.w061948 fun i => by
  rw [add_mul, w984951, w984951, w984951, Pi.add_apply, add_smul]
theorem w817256 (c : K) (f : ℤ → K) : G.v688623 (c • f) = c • G.v688623 f := G.w061948 fun i => by
  rw [smul_mul_assoc, w984951, w984951, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem w181547 : G.v688623 1 = 1 := G.w061948 fun i => by rw [w984951, Pi.one_apply, one_smul, one_mul]

theorem w768415 {f : M.tov747052.w775052} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine w322504.w372272 (l := atTop) (T := fun s => v825352 ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => w322504.w847496 _) (fun s => ?_)
      (by simpa using G.w912097.add G.w912097)
    exact (w322504.w776086 _ _).trans (add_le_add (w322504.w606456 _ _).1 (w322504.w606456 _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.v078602 fun j _ => Stab.v078602 fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (v747052.Sub.w588601 _ _ S).trans (sup_le_sup block (w291878 _ S))

theorem w505550 {f : M.tov747052.w775052} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (w606335 : ∀ i, Stab (G.π i) S) : Stab f S := G.w768415 h

theorem w522434 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.v688623 f) S :=
  G.w768415 fun i j => by rw [w459284]; exact ((hS i).smul _).mul (hS j)

def v780494 (s : Set ℤ) : M.tov747052.w775052 := G.v688623 (s.indicator 1)

open Classical in
theorem w936783 (s : Set ℤ) (i : ℤ) : G.v780494 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [v780494, w984951, Set.indicator_apply]
  split_ifs <;> simp

theorem w051792 (s t : Set ℤ) : G.v780494 s * G.v780494 t = G.v780494 (s ∩ t) := by rw [v780494, v780494, v780494, ← w105532, Set.inter_indicator_one]
theorem w020030 (s : Set ℤ) : G.v780494 s * G.v780494 s = G.v780494 s := by rw [w051792, Set.inter_self]
theorem w622687 (s : Set ℤ) : 1 - G.v780494 s = G.v780494 sᶜ := by
  rw [sub_eq_iff_eq_add, v780494, v780494, ← w249843, Set.indicator_compl_add_self, w181547]
theorem w861796 (i : ℤ) : G.v780494 {i} = G.π i := G.w061948 fun j => by
  rw [w936783, w425475]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem w537022 (i : ℤ) : G.v780494 (Set.Ici i) - G.v780494 (Set.Ici (i + 1)) = G.π i := by
  rw [← G.w861796, sub_eq_iff_eq_add, v780494, v780494, v780494, ← w249843, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem w554909 (f : M.tov747052.w775052) (s : Set ℤ) : (v825352 (G.v780494 s)).v945542 f = ⨆ l ∈ s, v825352 (f * G.π l) := by
  rw [← w613999, G.w357731]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, w936783]
  split_ifs with h <;> simp [h, w305339]

theorem w983829 (s : Set ℤ) : v825352 (G.v780494 s) = ⨆ l ∈ s, v825352 (G.π l) := by
  simpa only [v747052.Sub.w830938, one_mul] using G.w554909 1 s
theorem w390620 (i : ℤ) : G.v494659 i = v825352 (G.v780494 (Set.Ici i)) := (G.w983829 _).symm
theorem v255247 (i : ℤ) : G.v269580 i = v825352 (G.v780494 (Set.Iio i)) := (G.w983829 _).symm
theorem w474072 : Antitone G.v494659 := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem v512986 : Monotone G.v269580 := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem w773080 {i l : ℤ} (h : i ≤ l) : v825352 (G.π l) ≤ G.v494659 i := le_iSup₂_of_le l h le_rfl
theorem w746417 {i l : ℤ} (h : l < i) : v825352 (G.π l) ≤ G.v269580 i := le_iSup₂_of_le l h le_rfl

theorem v538817 (i : ℤ) : IsCompl (G.v494659 i) (G.v269580 i) := by
  rw [w390620, v255247, ← Set.compl_Ici, ← w622687]
  exact v747052.Sub.w551292 (G.w020030 _)

theorem w388229 (f : M.tov747052.w775052) (i : ℤ) : (G.v494659 i).v945542 f = ⨆ l ≥ i, v825352 (f * G.π l) := by
  rw [w390620, w554909]
  rfl
theorem w774933 (f : M.tov747052.w775052) (i : ℤ) : (G.v269580 i).v945542 f = ⨆ l < i, v825352 (f * G.π l) := by
  rw [v255247, w554909]
  rfl

theorem w486888 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.v494659 i ⊔ S ⊓ G.v269580 i := by
  have cut : ∀ i, Stab (G.v780494 (Set.Ici i)) S ↔ S = S ⊓ G.v494659 i ⊔ S ⊓ G.v269580 i := fun i => by
    rw [w390620, v255247, ← Set.compl_Ici, ← w622687]
    exact v747052.w388351 (G.w020030 _) S
  simp only [← cut]
  exact ⟨fun h i => G.w522434 h _, fun h i => G.w537022 i ▸ (h i).v121055 (h (i + 1))⟩

def v952861 : w067741 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  w775305 i j h := G.w775305 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.w067739 1).comp_injective inj

theorem w367837 (i : ℤ) : G.v952861.v494659 i = G.v269580 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.w746417 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [v952861]))

theorem w545487 (s : Set ℤ) : w322504.w553964 (v825352 (G.v780494 s)) ≤ ∑' l, s.indicator (fun l => w322504.w553964 (v825352 (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, v825352 (G.π l)) = s.indicator (fun l => w322504.w553964 (v825352 (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, w322504.w230914, w322504.w629957]
  rw [w983829, ← w322504.w230914, ← tsum_congr val]
  exact w694147.w123700 ((G.w626800.indicator s).congr fun l => (val l).symm)

theorem w765423 : Tendsto (fun n : ℕ => (n : ℝ) * w322504.w553964 (G.v494659 n)) atTop (𝓝 0) := by
  let c := fun l => w322504.w553964 (v825352 (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (w322504.w847496 _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (w322504.w847496 _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (w322504.w847496 _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (w322504.w847496 _)) (fun n => ?_) lim
  rw [tsum_mul_left, w390620]
  exact mul_le_mul_of_nonneg_left (G.w545487 _) n.cast_nonneg

theorem w660976 : ⨆ i, G.v494659 i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.w773080 le_rfl))

theorem w914411 : ⨅ i, G.v494659 i = ⊥ := by
  refine w694147.w974805 (ge_of_tendsto G.w765423 ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (w322504.w168669 (iInf_le _ _)).trans (le_mul_of_one_le_left (w322504.w847496 _) (by exact_mod_cast hn))

private theorem w910207 : IntegrableOn (fun a : ℝ => a * w322504.w553964 (G.v494659 ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine w581649 (fun l => w322504.w847496 (v825352 (G.π l))) (G.w067739 (1 / 2))
    (fun a b h => w322504.w168669 (G.w474072 (Int.ceil_mono (by linarith)))) (fun _ => w322504.w847496 _) fun a _ => ?_
  rw [w390620]
  refine (ENNReal.ofReal_le_ofReal (G.w545487 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => w322504.w847496 _) _)
    (G.w626800.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem w047005 : w023178 fun a : ℝ => G.v494659 ⌈a - 1 / 2⌉ where
  anti a b h := G.w474072 (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.w474072 (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.w474072 (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.w660976.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.w914411.le)
  w143785 := G.w910207
  w394606 := by
    have rev : IntegrableOn (fun a : ℝ => -a * w322504.w553964 (G.v952861.v494659 ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * w322504.w553964 (G.v952861.v494659 ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.v952861.w910207)
    have anti : Antitone fun a : ℝ => val (G.v494659 ⌈a - 1 / 2⌉) := fun a b h =>
      w322504.w168669 (G.w474072 (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [w322504.w948958, w322504.w230914, sub_eq_of_eq_add' (w322504.w472516 (G.v538817 _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (w322504.w847496 _), w367837]
    refine mul_le_mul_of_nonneg_left (w322504.w168669 (G.v512986 ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem w316692 : w023178 fun a : ℝ => G.v269580 (-⌈a - 1 / 2⌉) := by simpa only [w367837] using G.v952861.w047005
def v204373 : M.F := G.w047005.w392085
def w' : M.F := G.w316692.w392085
theorem w453511 (a : ℝ) : G.v204373.step a = G.v494659 ⌈a - 1 / 2⌉ := rfl
theorem w290717 (a : ℝ) : G.w'.step a = G.v269580 (-⌈a - 1 / 2⌉) := rfl

theorem w431398 : w560912.w880964 G.v204373 G.w' := by
  refine w560912.w750518 ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [w453511, w290717, this, neg_neg]
  exact G.v538817 _

theorem w023243 (S : M.Sub Unit) : w560912.w911999 G.v204373 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [w486888]
  constructor
  · intro h i
    refine le_antisymm ((G.w431398.w516254 h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [w453511, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.v512986 ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.w431398.w023243 S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.v512986 ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem w083006.w281340 {G : w067741 M} {n : ℕ} (h : G.w083006 n) {i : ℤ} (hi : n ≤ i) : G.v494659 i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (w305339.2 (h l (.inr (hi.trans hl)))).le)
theorem w083006.w779571 {G : w067741 M} {n : ℕ} (h : G.w083006 n) {i : ℤ} (hi : i ≤ -n) : G.v269580 i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (w305339.2 (h l (.inl (hl.trans_le hi)))).le)
theorem w083006.w843813 {G : w067741 M} {n : ℕ} (h : G.w083006 n) {i : ℤ} (hi : i ≤ -n) : G.v494659 i = ⊤ := by
  rw [← (G.v538817 i).sup_eq_top, h.w779571 hi, sup_bot_eq]

theorem w083006.w155751 {G : w067741 M} {n : ℕ} (h : G.w083006 n) (m : ℕ) : w327685 (((2 * m : ℕ) : ℝ≥0) • G.v204373) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using w327685.v665726
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.v204373).step a = G.v494659 ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [w560912.w927538 (by positivity), w453511]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [w327685, step]
  refine ⟨fun a => congrArg G.v494659 (eq_of_forall_ge_iff fun k => ?_), h.w843813 ?_, h.w281340 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem w909293 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem v826406 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, w909293 mul, w909293 mul]
  split_ifs <;> first | omega | simp

private theorem w342274 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem v480167 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.tov747052.w775052, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, v825352 (e i) = A i) ∧ ∀ i, v825352 (1 - e i) = C i := by
  choose e idem w259713 imC using fun i => v747052.w009068 (h i)
  refine ⟨e, fun i j => ?_, w259713, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (w210015 (idem i)).1 ((w259713 j).trans_le ((hA hij).trans (w259713 i).ge))
  · have := (w210015 (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem w979834 {e : ℤ → M.tov747052.w775052} (small : Tendsto (fun k => w322504.w553964 (v825352 (e k))) atTop (𝓝 0))
    (i : ℤ) : v825352 (e i) ≤ ⨆ l ≥ i, v825352 (e l - e (l + 1)) := by
  refine w322504.w372272 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := w278915 (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => v825352 (e l - e (l + 1))) k hk) _)

theorem w756381 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (w322504.w553964 (A i) - w322504.w553964 (A (i + 1)))) :
    ∃ G : w067741 M, (∀ i, G.v494659 i = A i) ∧ ∀ i, G.v269580 i = C i := by
  obtain ⟨e, mul, w259713, imC⟩ := v480167 hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have w854394 := fun i => (v826406 mul i i).trans (ite_eq_left rfl)
  have w594975 : ∀ i, w322504.w553964 (v825352 (e i - e (i + 1))) = w322504.w553964 (A i) - w322504.w553964 (A (i + 1)) := fun i => by
    have := w322504.w672522 (w854394 i) (idem (i + 1)) (w342274 mul i)
      ((w909293 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← w259713 i, ← w259713 (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, v825352 (e l - e (l + 1)) := fun i => (w259713 i).ge.trans <| w979834
    (by simpa only [bot, w322504.w230914, w322504.w629957, w259713] using w694147.w630051 hA) i
  let G : w067741 M := ⟨fun i => e i - e (i + 1), w854394, fun i j hij => (v826406 mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [w594975] using sq⟩
  have ge : ∀ i, G.v494659 i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((w210015 (idem i)).2 ((w909293 mul i l).trans (ite_eq_left hl))).trans (w259713 i).le) (le i)
  refine ⟨G, ge, fun i => w322504.w481802 (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((w210015 (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (w909293 mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [w322504.w472516 (h i), w322504.w472516 (ge i ▸ G.v538817 i)]
end w067741

theorem w931247 {n n' : M.F} (h : w560912.w880964 n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : w067741 M,
    (∀ i : ℤ, G.v494659 i = n.step (i * δ)) ∧ (∀ i : ℤ, n.v008408 {i * δ} = 0 → G.v269580 i = n'.step (-(i * δ))) ∧
      ∀ S, w560912.w911999 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := w067741.w756381 (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.w497637 _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.w832482 hδ)
  refine ⟨G, ge, fun i hi => w322504.w481802 ?_ ?_, fun S hS => (G.w486888 S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [w322504.w472516 (h.v538817 hi), w322504.w472516 (ge i ▸ G.v538817 i)]
  · rw [ge, lt]
    exact h.w516254 hS _
end w357961.w080701
