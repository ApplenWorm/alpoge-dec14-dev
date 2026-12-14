import P.M36082
import P.M12290
import P.M59626

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module

namespace w439130.w733592.w206183

open w439130.w733592.w726078 (v939105 v855644 v511997 v122144 v422543 v142292
  w517797)

inductive v692232 (k K : Type) (p M c s : ℕ) where
  | unit (u : Fin p → K)
  | small (u : Fin p → K) (x : K)
  | eqn (u : Fin p → K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | const (a : k)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K} (Δ : w546665 Y) {p : ℕ}
  (D : Fin p → Derivation k K K) (E : Set K) (m : ℕ) (f : Fin (p + 1) → K)

abbrev w838412 : Type := v692232 k K p Y.M Δ.count Δ.size

def w927846 (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def w558984 (j : Fin Δ.count) (b : Fin (Y.M + 1)) (l : Fin Δ.size) : K := w927846 Δ j l / Y.x b ^ Δ.deg j

def v687809 (u : Fin p → K) (y : K) (i : Fin (p + 1)) : K := (f i / v882934 D u ^ m) ^ Δ.level / y ^ m

def v761929 : w838412 Δ (p := p) → Option (Fin p → K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ => some u
  | .const _ => none

def v225906 : w838412 Δ (p := p) → Prop
  | .unit u => v882934 D u ≠ 0 ∧ ∀ i, u i ∈ E
  | .small u x => v882934 D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ x ≠ 0
  | .eqn u j _ l => v882934 D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ w927846 Δ j l ≠ 0
  | .const a => a ≠ 0

open Classical in
def w442108 : w838412 Δ (p := p) → Finset K
  | .unit u => Finset.univ.image (v687809 Δ D m f u 1) ∪ Finset.univ.image u ∪ Finset.univ.image (fun i => (u i)⁻¹)
  | .small u x => Finset.univ.image (v687809 Δ D m f u (x ^ Δ.level))
  | .eqn u j b l => Finset.univ.image (v687809 Δ D m f u (w558984 Δ j b l ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪ Finset.univ.image (fun l' => w927846 Δ j l' / w927846 Δ j l)
  | .const _ => ∅

open Classical in
def w106818 : w838412 Δ (p := p) → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ j b l => {w558984 Δ j b l}
  | .const a => {algebraMap k K a}

open Classical in
def w489452 (c : w838412 Δ (p := p)) : Finset K := if v225906 Δ D E c then w442108 Δ D m f c else ∅

open Classical in
def w637107 (c : w838412 Δ (p := p)) : Finset K := if v225906 Δ D E c then w106818 Δ c else {1}

theorem w270586 {c : w838412 Δ (p := p)} {u : Fin p → K} (hc : v225906 Δ D E c) (hu : v761929 Δ c = some u) :
    v882934 D u ≠ 0 ∧ ∀ i, u i ∈ E := by
  cases c <;> simp only [v761929, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [v225906] at hc <;> first | exact hc | exact ⟨hc.1, hc.2.1⟩

theorem w809619 {c : w838412 Δ (p := p)} (hc : v761929 Δ c = none) : ∃ a, c = .const a := by
  cases c <;> simp only [v761929, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem v776837 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem w271188 {O : ValuationSubring K} {a y : K} {e n : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ n ∈ O) : a ∈ O := by
  refine v776837 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero n hy0)]
  exact mul_mem h (pow_mem hy n)

theorem w819307 {O : ValuationSubring K} {c : w838412 Δ (p := p)} {u : Fin p → K} (hc : v225906 Δ D E c)
    (hu : v761929 Δ c = some u) (hA : ∀ a ∈ w489452 Δ D E m f c, a ∈ O) (hB : ∀ b ∈ w637107 Δ D E c, O.valuation b < 1)
    (i : Fin (p + 1)) : f i / v882934 D u ^ m ∈ O := by
  have hA' : ∀ a ∈ w442108 Δ D m f c, a ∈ O := by simpa only [w489452, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ w106818 Δ c, O.valuation b < 1 := by simpa only [w637107, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have hq := hA' (v687809 Δ D m f u' 1 i) (by simp [w442108])
    exact w271188 Δ.w124439 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [w106818])).le
    have hq := hA' (v687809 Δ D m f u' (x ^ Δ.level) i) (by simp [w442108])
    exact w271188 Δ.w124439 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' j b l =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have he0 : w558984 Δ j b l ≠ 0 := div_ne_zero hc.2.2 (pow_ne_zero _ (Y.x_ne b))
    have he : w558984 Δ j b l ∈ O := (O.valuation_le_one_iff _).mp (hB' _ (by simp [w106818])).le
    have hq := hA' (v687809 Δ D m f u' (w558984 Δ j b l ^ Δ.weight j) i) (by simp [w442108])
    exact w271188 Δ.w124439 (pow_mem he _) (pow_ne_zero _ he0) hq
  | const a => simp [v761929] at hu

theorem w015801 {O : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ O) {c : w838412 Δ (p := p)}
    (hc : v225906 Δ D E c) (hB : ∀ b ∈ w637107 Δ D E c, O.valuation b < 1) : (v761929 Δ c).isSome := by
  cases c with
  | const a =>
    exfalso
    have ha : a ≠ 0 := hc
    have hlt : O.valuation (algebraMap k K a) < 1 := hB _ (by simp [w637107, hc, w106818])
    have hinv : O.valuation (algebraMap k K a)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (O.valuation_le_one_iff _).mpr (hk a⁻¹)
    have h1 := (O.valuation.one_lt_val_iff (inv_ne_zero ((map_ne_zero (algebraMap k K)).mpr ha))).mpr
      (by rwa [inv_inv])
    exact (not_lt.mpr hinv) h1
  | _ => rfl

theorem w626513 (w544230 : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ E) ∧ v882934 D u ≠ 0 ∧ y ≠ 0 ∧ (∀ i, (f i / v882934 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.w148481 O j x ∧ y = x ^ Δ.weight j)))
    (O : ValuationSubring K) : ∃ c : w838412 Δ (p := p), v225906 Δ D E c ∧ (∀ a ∈ w489452 Δ D E m f c, a ∈ O) ∧
      ∀ b ∈ w637107 Δ D E c, O.valuation b < 1 := by
  classical
  by_cases hk : ∀ a : k, algebraMap k K a ∈ O
  swap
  · obtain ⟨a, ha⟩ := not_forall.mp hk
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (by rw [map_zero]; exact zero_mem O)
    have hgt : 1 < O.valuation (algebraMap k K a) := not_le.mp fun h => ha ((O.valuation_le_one_iff _).mp h)
    have hlt : O.valuation (algebraMap k K a⁻¹) < 1 := by
      rw [map_inv₀]
      exact (O.valuation.one_lt_val_iff ((map_ne_zero (algebraMap k K)).mpr ha0)).mp hgt
    have hV : v225906 Δ D E (.const a⁻¹ : w838412 Δ (p := p)) := inv_ne_zero ha0
    refine ⟨.const a⁻¹, hV, ?_, ?_⟩
    · simp [w489452, hV, w442108]
    · simpa [w637107, hV, w106818] using hlt
  obtain ⟨u, y, hE, w513829, hy0, hq, w869464⟩ := w544230 O hk
  rcases w869464 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, w573381, hmax⟩, rfl⟩⟩
  · have hV : v225906 Δ D E (.unit u : w838412 Δ (p := p)) := ⟨w513829, hE⟩
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [w489452, hV, ↓reduceIte, w442108, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [w637107, hV, w106818]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.w124439.ne')
    have hV : v225906 Δ D E (.small u x : w838412 Δ (p := p)) := ⟨w513829, hE, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [w489452, hV, ↓reduceIte, w442108, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [w637107, hV, w106818] using hx
  · have hv' : O.valuation x = O.valuation (w558984 Δ j b l) := w573381
    have w076856 : w927846 Δ j l ≠ 0 := by
      intro w076856
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from w076856, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hV : v225906 Δ D E (.eqn u j b l : w838412 Δ (p := p)) := ⟨w513829, hE, w076856⟩
    refine ⟨.eqn u j b l, hV, ?_, ?_⟩
    · simp only [w489452, hV, ↓reduceIte, w442108, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨l', rfl⟩)
      · refine (O.valuation_le_one_iff _).mp ?_
        have h := (O.valuation_le_one_iff _).mpr (hq i)
        simpa only [v687809, map_div₀, map_pow, hv'] using h
      · exact hb i
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simp only [w637107, hV, ↓reduceIte, w106818, Finset.mem_singleton, forall_eq]
      rw [← hv']
      exact hx

private theorem w569699 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

private theorem w533058 {F : Type} [Field F] [NumberField F] (z : v294081 K F) (w : FinitePlace F)
    (u : Fin p → K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : v687809 Δ D m f u y i ∈ z.A) (w094685 : w (z.val (v687809 Δ D m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (w513829 : v882934 D u ∈ z.A) (w632629 : v882934 D u ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (v882934 D u)) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = v687809 Δ D m f u y i * y ^ m * v882934 D u ^ (m * Δ.level) := by
    simp only [v687809, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← v855644 z hfi, key, v939105 z (mul_mem hq (pow_mem hy m)) (pow_mem w513829 _),
    v939105 z hq (pow_mem hy m), v855644 z hy, v855644 z w513829, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (v882934 D u)) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (v687809 Δ D m f u y i)) * (w (z.val y) ^ m * w (z.val (v882934 D u)) ^ (m * Δ.level)) := by
        ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (v882934 D u)) ^ (m * Δ.level)) := mul_le_mul_of_nonneg_right w094685 h0
    _ = _ := by ring

open Classical in
theorem w157998 {F : Type} [Field F] [NumberField F] (z : v294081 K F) (w : FinitePlace F)
    (c : w838412 Δ (p := p)) (u : Fin p → K) (hc : v225906 Δ D E c) (hu : v761929 Δ c = some u)
    (hA : ∀ a ∈ w489452 Δ D E m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ w637107 Δ D E c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (w029106 : z.val (f 0) ≠ 0)
    (w513829 : v882934 D u ∈ z.A) (hJ' : (v882934 D u)⁻¹ ∈ z.A) (hu' : ∀ i, u i ∈ z.A ∧ (u i)⁻¹ ∈ z.A)
    (w926297 : Δ.v407544 z w) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (v882934 D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := v142292 w
  have w587115 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have w128625 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have w632629 : v882934 D u ≠ 0 := (w270586 Δ D E hc hu).1
  have w976717 : 0 < w (z.val (v882934 D u)) := FinitePlace.pos_iff.2 (v422543 z w513829 hJ' w632629)
  have hL : Δ.level ≠ 0 := Δ.w124439.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w136883 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (v882934 D u)) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤ m * (Real.log (w (z.val (v882934 D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := w569699 w (fun i => z.val (f i)) hL w029106 (mul_pos (pow_pos w976717 m) (pow_pos w128625 m)).le h
    rw [Real.log_mul (pow_pos w976717 m).ne' (pow_pos w128625 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hA' : ∀ a ∈ w442108 Δ D m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [w489452, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ w106818 Δ c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [w637107, hc, ↓reduceIte] using hb)
  cases c with
  | const a => simp [v761929] at hu
  | unit u' =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply w632629
      unfold v882934
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hw1 : ∀ i, w (z.val (u' i)) = 1 := by
      intro i
      obtain ⟨ha, w350689⟩ := hA' (u' i) (by simp [w442108])
      obtain ⟨hb, hb1⟩ := hA' (u' i)⁻¹ (by simp [w442108])
      have w713276 : z.val (u' i) ≠ 0 := v422543 z ha hb (hu0 i)
      rw [v122144 z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 w713276)] at hb1
      exact le_antisymm w350689 hb1
    have hno : ¬ ∃ i, w (z.val (u' i)) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
    have hS := w569699 w (fun i => z.val (f i)) hL w029106 (pow_pos w976717 m).le fun i => by
      have hq := hA' (v687809 Δ D m f u' 1 i) (by simp [w442108])
      refine (w533058 Δ D m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) w513829 w632629).trans ?_
      rw [v511997, map_one, one_pow, mul_one, pow_mul]
    rw [Real.log_pow] at hS
    simp only [hno, ↓reduceIte, sub_zero]
    exact hS
  | small u' x =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [w106818])
    have w984379 := w517797 w hx1
    refine w136883 fun i => ?_
    have hq := hA' (v687809 Δ D m f u' (x ^ Δ.level) i) (by simp [w442108])
    refine (w533058 Δ D m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2.2) hq.1 hq.2 (hf i)
      w513829 w632629).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) w984379 _
    rw [v855644 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg w976717.le _) _)
  | eqn u' j b l =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, -, w675820⟩ := hc
    have he0 : w558984 Δ j b l ≠ 0 := div_ne_zero w675820 (pow_ne_zero _ (Y.x_ne b))
    obtain ⟨w703266, he1⟩ := hB' (w558984 Δ j b l) (by simp [w106818])
    have hg := w926297 j b l w675820 (fun i => hA' (Y.x i / Y.x b) (by simp [w442108]))
      (fun l' => hA' (w927846 Δ j l' / w927846 Δ j l) (by simp [w442108])) w703266 he1
    have hg' : w (z.val (w558984 Δ j b l)) ^ Δ.weight j ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      exact hg
    refine w136883 fun i => ?_
    have hq := hA' (v687809 Δ D m f u' (w558984 Δ j b l ^ Δ.weight j) i) (by simp [w442108])
    have h := w533058 Δ D m f z w u' (w558984 Δ j b l ^ Δ.weight j) i (pow_mem w703266 _)
      (pow_ne_zero _ he0) hq.1 hq.2 (hf i) w513829 w632629
    rw [v855644 z w703266, map_pow] at h
    calc _ ≤ w (z.val (v882934 D u')) ^ (m * Δ.level) * (w (z.val (w558984 Δ j b l)) ^ Δ.weight j) ^ m := h
      _ ≤ w (z.val (v882934 D u')) ^ (m * Δ.level) *
            (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hg' m)
            (pow_nonneg w976717.le _)
      _ = _ := by ring

end w439130.w733592.w206183
