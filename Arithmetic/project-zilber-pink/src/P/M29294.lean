import Mathlib
import P.M61624
import P.M82089
import P.M78181

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.w608183
open Matrix

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] (v : Val K)

theorem w903757 (a : ℕ) : v.ν (a : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) v.w173738

theorem w161451 (a : ℤ) : v.ν (a : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [Int.cast_natCast]; exact w903757 v m
  · simp only [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg]; exact w903757 v m

theorem w451851 (L : w148367 n) : (w825663 L K).det = (((w825663 L ℤ).det : ℤ) : K) := (Int.cast_det (w825663 L ℤ)).symm

theorem w812994 {c : ℕ} {b : ℝ} (h : v364617 L v c b) : 1 ≤ b := by
  have h1 := h.2
  have h2 : v.ν ((2 * c).factorial * (w825663 L K).det) ≤ 1 := by
    rw [w451851]; exact_mod_cast w161451 v (((2 * c).factorial : ℤ) * (w825663 L ℤ).det)
  have h3 := v.ν.nonneg ((2 * c).factorial * (w825663 L K).det)
  rcases le_or_gt b 0 with hb | hb
  · nlinarith
  · nlinarith

theorem w603444 {c : ℕ} {b : ℝ} (h : v364617 L v c b) {a : ℕ} (ha : a ∣ (2 * c).factorial) : v.ν ((a : K)⁻¹) ≤ b := by
  obtain ⟨q, hq⟩ := ha
  have h1 := h.2
  rw [hq, w451851, Nat.cast_mul, map_mul, map_mul] at h1
  have e1 := w903757 v (K := K) q
  have e2 := w161451 v (K := K) (w825663 L ℤ).det
  have p0 := v.ν.nonneg (a : K)
  have p1 := v.ν.nonneg (q : K)
  have p2 := v.ν.nonneg (((w825663 L ℤ).det : ℤ) : K)
  have hb := w812994 L v h
  have w350689 : 1 ≤ b * v.ν (a : K) := by
    calc 1 ≤ b * (v.ν (a : K) * v.ν (q : K) * v.ν (((w825663 L ℤ).det : ℤ) : K)) := h1
      _ ≤ b * (v.ν (a : K) * 1 * 1) := by gcongr
      _ = b * v.ν (a : K) := by ring
  have hpos : 0 < v.ν (a : K) := by
    rcases p0.lt_or_eq with p | p
    · exact p
    · rw [← p] at w350689; simp at w350689; linarith
  rw [map_inv₀, inv_le_iff_one_le_mul₀ hpos]
  linarith [mul_comm b (v.ν (a : K))]

theorem w915376 {c : ℕ} {b : ℝ} (h : v364617 L v c b) {i : ℕ} (hi : i ≤ 2 * c) : v.ν ((i.factorial : K)⁻¹) ≤ b :=
  w603444 L v h (Nat.factorial_dvd_factorial hi)

theorem w460779 {c : ℕ} {b : ℝ} (h : v364617 L v c b) {j : ℤ} (h0 : j ≠ 0) (hj : |j| ≤ c) : v.ν ((j : K)⁻¹) ≤ b := by
  have e0 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hd : j.natAbs ∣ (2 * c).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 h0) (by omega)
  have := w603444 L v h hd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using this
  · simpa [inv_neg, AbsoluteValue.map_neg] using this
end

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K]

theorem w440364 (a : K) (M : w427199 n K) (x : w295602 n K) : (a • M) *ᵥ x = a • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem w521561 {H y : w295602 n K} {i : ℤ} : y ∈ wt L H i ↔ ad L K H *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem w313338 {H x y : w295602 n K} {i j : ℤ} (hx : x ∈ wt L H i) (hy : y ∈ wt L H j) :
    ad L K x *ᵥ y ∈ wt L H (i + j) := by
  rw [w521561] at *
  rw [w581521.L.v511422 (L := L), hx, hy, w581521.L.w758509, w440364, mulVec_smul, ← add_smul]
  push_cast; rfl

theorem w759414 (H : w295602 n K) {i j : ℤ} (h : i ≤ j) : lo L H i ≤ lo L H j :=
  iSup₂_mono' fun k hk => ⟨k, hk.trans h, le_rfl⟩

theorem w350491 (H : w295602 n K) (i : ℤ) : wt L H i ≤ lo L H i := le_iSup₂_of_le i le_rfl le_rfl

def w632728 (y : w295602 n K) : w295602 n K →ₗ[K] w295602 n K where
  toFun x := ad L K x *ᵥ y
  map_add' a b := by simp [w581521.L.w512220, add_mulVec]
  map_smul' a b := by simp [w581521.L.w758509, w440364]

theorem w016236 {H x y : w295602 n K} {i j : ℤ} (hx : x ∈ lo L H i) (hy : y ∈ lo L H j) :
    ad L K x *ᵥ y ∈ lo L H (i + j) := by
  have key : ∀ k ≤ i, ∀ x ∈ wt L H k, ad L K x *ᵥ y ∈ lo L H (i + j) := by
    intro k hk x hx
    have : lo L H j ≤ (lo L H (i + j)).comap ((ad L K x).mulVecLin) := by
      refine iSup₂_le fun l hl => ?_
      intro z hz
      exact w759414 L H (by omega : k + l ≤ i + j) (w350491 L H _ (w313338 L hx hz))
    exact this hy
  have : lo L H i ≤ (lo L H (i + j)).comap (w632728 L y) := iSup₂_le fun k hk z hz => key k hk z hz
  exact this hx

theorem w326111 (H : w295602 n K) (i : ℤ) : wt L (-H) i = wt L H (-i) := by
  ext y
  rw [w521561, w521561, w581521.L.w846479, Matrix.neg_mulVec, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

theorem w528068 {c : ℕ} {H : w295602 n K} (h : w873665 L c H) : w873665 L c (-H) := by
  refine eq_top_iff.2 (h.symm.le.trans (iSup₂_le fun i hi => ?_))
  have : wt L H i = wt L (-H) (-i) := by rw [w326111, neg_neg]
  rw [this]
  exact le_iSup₂_of_le (-i) (by simp only [Set.mem_Icc] at hi ⊢; omega) le_rfl

theorem w755882 {A B : w427199 n K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

variable [CharZero K]

theorem w348778 (H : w295602 n K) : iSupIndep (wt L H) :=
  (Module.End.eigenspaces_iSupIndep (ad L K H).mulVecLin).comp Int.cast_injective

theorem w425631 {H x : w295602 n K} {i : ℤ} (h1 : x ∈ wt L H i) (h2 : x ∈ lo L H (i - 1)) : x = 0 := by
  have d := (w348778 L H).disjoint_biSup (x := i) (y := {j | j ≤ i - 1}) (by simp)
  exact (Submodule.disjoint_def.1 d) x h1 h2

theorem w696598 {c : ℕ} {H : w295602 n K} (hz : w873665 L c H) {k : ℤ} (hk : k ∉ Set.Icc (-c : ℤ) c) : wt L H k = ⊥ := by
  have d := (w348778 L H).disjoint_biSup hk
  rw [show (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L H i) = ⊤ from hz, disjoint_top] at d
  exact d

theorem w938362 {c : ℕ} {H : w295602 n K} (hz : w873665 L c H) {j : ℤ} (hj : j < -c) : lo L H j = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun k hk => ?_)
  rw [w696598 L hz (by simp only [Set.mem_Icc]; omega)]

theorem w120985 {c : ℕ} {H : w295602 n K} (hz : w873665 L c H) : lo L H c = ⊤ :=
  eq_top_iff.2 (hz.symm.le.trans (iSup₂_le fun i hi => le_iSup₂_of_le i hi.2 le_rfl))

theorem w793575 {H y : w295602 n K} (hy : y ∈ lo L H (-1)) (k : ℕ) {x : w295602 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := w016236 L hy ih
    convert this using 2; push_cast; ring

theorem w650925 {c : ℕ} {H y : w295602 n K} (hz : w873665 L c H) (hy : y ∈ lo L H (-1)) : ad L K y ^ (2 * c + 1) = 0 := by
  refine w755882 fun x => ?_
  have hx : x ∈ lo L H c := by rw [w120985 L hz]; trivial
  have := w793575 L hy (2 * c + 1) hx
  rw [w938362 L hz (by push_cast; omega)] at this
  simpa using this
end

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem w469068 (q : ℚ) (M : w427199 n K) (x : w295602 n K) : (q • M) *ᵥ x = (q : K) • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, mul_assoc]

theorem w424258 {ι : Type} (s : Finset ι) (M : ι → w427199 n K) (x : w295602 n K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem w164001 {A : w427199 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) :
    IsNilpotent.exp A - 1 = ∑ i ∈ Finset.range (N - 1), ((i + 1).factorial : ℚ)⁻¹ • A ^ (i + 1) := by
  rw [IsNilpotent.exp_eq_sum hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]

theorem w186642 {A : w427199 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {W W' : Submodule K (w295602 n K)}
    (hW : ∀ i : ℕ, ∀ x ∈ W, A ^ (i + 1) *ᵥ x ∈ W') {x : w295602 n K} (hx : x ∈ W) : (IsNilpotent.exp A - 1) *ᵥ x ∈ W' := by
  rw [w164001 hN h1, w424258]
  exact Submodule.sum_mem _ fun i _ => by rw [w469068]; exact W'.smul_mem _ (hW i x hx)

omit [CharZero K] in
theorem w791647 {ι κ : Type} {A : Matrix ι κ K} {r s : ℝ} (h : w779333 v r A) (hs : r ≤ s) : w779333 v s A :=
  fun i j => (h i j).trans hs

omit [CharZero K] in
theorem w587134 {ι : Type} {x : ι → K} {r s : ℝ} (h : v080436 v r x) (hs : r ≤ s) : v080436 v s x :=
  fun i => (h i).trans hs

omit [CharZero K] in
theorem w115389 {A : w427199 n K} {R : ℝ} (h : w779333 v R A) (h0 : 0 ≤ R) (i : ℕ) : w779333 v (R ^ i) (A ^ i) := by
  induction i with
  | zero => simpa using (w770000 : w779333 v 1 (1 : w427199 n K))
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (pow_nonneg h0 i) h0

theorem w169851 {A : w427199 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {R B b : ℝ} (hA : w779333 v R A) (h0 : 0 ≤ R)
    (w544230 : R ≤ B) (hB : 1 ≤ B) (hb : 0 ≤ b) (hf : ∀ i, i < N → v.ν ((i.factorial : K)⁻¹) ≤ b) :
    w779333 v (b * B ^ N * R) (IsNilpotent.exp A - 1) := by
  rw [w164001 hN h1]
  intro j k
  rw [Matrix.sum_apply]
  refine v660036 _ (mul_nonneg (mul_nonneg hb (pow_nonneg (by linarith) _)) h0) fun i hi => ?_
  have hi' : i + 1 < N := by simp at hi; omega
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  have e1 : v.ν (((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K)) ≤ b := by push_cast; exact hf _ hi'
  have e2 := w115389 v hA h0 (i + 1) j k
  have w694113 : R ^ (i + 1) ≤ B ^ N * R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0 w544230 i).trans (pow_le_pow_right₀ hB (by omega))) h0
  calc _ ≤ b * R ^ (i + 1) := mul_le_mul e1 e2 (v.ν.nonneg _) hb
    _ ≤ b * (B ^ N * R) := by gcongr
    _ = _ := by ring

omit [CharZero K] in
theorem w144767 {y : w295602 n K} {R : ℝ} (h : v080436 v R y) (h0 : 0 ≤ R) : w779333 v R (ad L K y) := by
  intro j k
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine v660036 _ h0 fun i _ => ?_
  rw [map_mul]
  calc _ ≤ R * 1 := mul_le_mul (h i) (w161451 v _) (v.ν.nonneg _) h0
    _ = R := mul_one R
end

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem w920038 {V : Submodule K (w295602 n K)} (hV : Lie.Sub L V) {y : w295602 n K} (hy : y ∈ V) (k : ℕ) {x : w295602 n K}
    (hx : x ∈ V) : (ad L K y ^ k) *ᵥ x ∈ V := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV y hy _ ih

theorem w260097 (g : GL (Fin n) K) (x : w295602 n K) : g.1 *ᵥ x = x + (g.1 - 1) *ᵥ x := by
  rw [sub_mulVec, one_mulVec, add_sub_cancel]

theorem w993292 {c : ℕ} {V : Submodule K (w295602 n K)} (hV : Lie.Sub L V) {H y : w295602 n K} (hz : w873665 L c H)
    (hy : y ∈ V ⊓ lo L H (-1)) {g : GL (Fin n) K} (hg : w213904 L y g) {x : w295602 n K} (hx : x ∈ V) : g.1 *ᵥ x ∈ V := by
  rw [w260097, hg.2]
  exact V.add_mem hx (w186642 (w650925 L hz hy.2) (by omega) (fun i x hx => w920038 L hV hy.1 _ hx) hx)

theorem w032965 {c : ℕ} {H y : w295602 n K} (hz : w873665 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : w213904 L y g)
    {i : ℤ} {x : w295602 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  rw [w260097, add_sub_cancel_left, hg.2]
  refine w186642 (w650925 L hz hy) (by omega) (W := lo L H i) (fun k x hx => ?_) hx
  exact w759414 L H (by push_cast; omega) (w793575 L hy (k + 1) hx)

theorem w554036 {c : ℕ} {H y : w295602 n K} (hz : w873665 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : w213904 L y g)
    {i : ℤ} {x : w295602 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x ∈ lo L H i := by
  have := w759414 L H (by omega : i - 1 ≤ i) (w032965 L hz hy hg hx)
  simpa using (lo L H i).add_mem hx this

theorem w081398 {y : w295602 n K} {g : GL (Fin n) K} (hg : w213904 L y g) : w213904 L (-y) g⁻¹ := by
  have hn : IsNilpotent (ad L K (-y)) := by rw [w581521.L.w846479]; exact hg.1.neg
  refine ⟨hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hg.2, w581521.L.w846479, ← IsNilpotent.exp_add_of_commute (Commute.neg_right (Commute.refl _)) hg.1 hg.1.neg,
    add_neg_cancel, IsNilpotent.exp_zero]

variable (c : ℕ) (V : Submodule K (w295602 n K)) (H : w295602 n K)
def w443422 (r : ℝ) (s : List (GL (Fin n) K)) : Prop := ∀ g ∈ s, ∃ y ∈ V ⊓ lo L H (-1), v080436 v r y ∧ w213904 L y g
variable {c V H}

theorem w115965 (hV : Lie.Sub L V) (hz : w873665 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : w443422 L v V H r s)
    {x : w295602 n K} (hx : x ∈ V) : s.prod.1 *ᵥ x ∈ V := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    exact w993292 L hV hz hy hg (ih (fun g' h' => hs g' (by simp [h'])) hx)

theorem w903924 (hz : w873665 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : w443422 L v V H r s) {i : ℤ}
    {x : w295602 n K} (hx : x ∈ lo L H i) : s.prod.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    have e : g.1 *ᵥ (s.prod.1 *ᵥ x) - x = g.1 *ᵥ (s.prod.1 *ᵥ x - x) + (g.1 *ᵥ x - x) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact (lo L H (i - 1)).add_mem (w554036 L hz hy.2 hg ih') (w032965 L hz hy.2 hg hx)

theorem w565587 {r : ℝ} {s : List (GL (Fin n) K)} (hs : w443422 L v V H r s) : s.prod ∈ w896646 L K :=
  (w896646 L K).list_prod_mem fun g hg => Subgroup.subset_closure (by
    obtain ⟨y, -, -, e⟩ := hs g hg; exact ⟨y, e⟩)

theorem w190346 {r : ℝ} {s : List (GL (Fin n) K)} (hs : w443422 L v V H r s) :
    w443422 L v V H r (s.map (·⁻¹)).reverse := by
  intro g hg
  simp only [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨y, hy, hl, he⟩ := hs g' hg'
  refine ⟨-y, ⟨V.neg_mem hy.1, (lo L H (-1)).neg_mem hy.2⟩, fun i => ?_, w081398 L he⟩
  simpa [AbsoluteValue.map_neg] using hl i

theorem w307012 (hz : w873665 L c H) {b r : ℝ} (w112801 : v364617 L v c b) (h0 : 0 ≤ r) (hr : r ≤ b) {s : List (GL (Fin n) K)}
    (hs : w443422 L v V H r s) : w779333 v (b ^ ((2 * c + 3) * s.length) * r) (s.prod.1 - 1) := by
  have hb := w812994 L v w112801
  induction s with
  | nil => intro i j; simpa using h0
  | cons g s ih =>
    obtain ⟨y, hy, hl, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    have e1 : w779333 v (b * b ^ (2 * c + 1) * r) (g.1 - 1) := by
      rw [hg.2]
      exact w169851 v (w650925 L hz hy.2) (by omega) (w144767 L v hl h0) h0 hr hb (by linarith)
        (fun i hi => w915376 L v w112801 (by omega))
    have e2 : w779333 v (b ^ (2 * c + 3)) g.1 := by
      have : g.1 = (g.1 - 1) + 1 := by abel
      rw [this]
      refine w779333.add (w791647 v e1 ?_) (w791647 v w770000 ?_)
      · calc b * b ^ (2 * c + 1) * r ≤ b * b ^ (2 * c + 1) * b := by gcongr
          _ = b ^ (2 * c + 3) := by ring
      · exact one_le_pow₀ hb
    rw [List.prod_cons, Units.val_mul, List.length_cons]
    have e : g.1 * s.prod.1 - 1 = g.1 * (s.prod.1 - 1) + (g.1 - 1) := by noncomm_ring
    rw [e]
    have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
    refine w779333.add (w791647 v (e2.mul ih' (by linarith [hp (2 * c + 3)]) (mul_nonneg (pow_nonneg (by linarith) _) h0)) ?_)
      (w791647 v e1 ?_)
    · apply le_of_eq; rw [show (2 * c + 3) * (s.length + 1) = (2 * c + 3) + (2 * c + 3) * s.length by ring, pow_add]; ring
    · rw [show b * b ^ (2 * c + 1) = b ^ (2 * c + 2) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by have := Nat.zero_le s.length; nlinarith)) h0

theorem w113938 {c : ℕ} {H : w295602 n K} (hz : w873665 L c H) {w : GL (Fin n) K} (hm : w581521.L.w954675 L w.1) (hH : w.1 *ᵥ H = H)
    (hl : ∀ i x, x ∈ lo L H i → w.1 *ᵥ x - x ∈ lo L H (i - 1)) : w = 1 := by
  have key : ∀ i, wt L H i ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) := by
    intro i x hx
    have h1 : w.1 *ᵥ x ∈ wt L H i := by
      rw [w521561] at hx ⊢
      have := congrArg (· *ᵥ x) (hm H)
      simp only [← mulVec_mulVec, hH] at this
      rw [← this, hx, mulVec_smul]
    have h2 := w425631 L ((wt L H i).sub_mem h1 hx) (hl i x (w350491 L H i hx))
    simpa [sub_eq_zero] using h2
  have : (⊤ : Submodule K (w295602 n K)) ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) :=
    hz.symm.le.trans (iSup₂_le fun i _ => key i)
  refine Units.ext (w755882 fun x => ?_)
  have := this (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using this
end

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem w267739 {H y : w295602 n K} {j : ℤ} (hy : y ∈ lo L H j) (k : ℕ) {x : w295602 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l + k * j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := w016236 L hy ih
    convert this using 2; push_cast; ring

theorem w640861 {A : w427199 n K} {N : ℕ} (hN : A ^ N = 0) (h2 : 2 ≤ N) {x z : w295602 n K} (h1 : A *ᵥ x = z)
    (hz : A *ᵥ z = 0) : (IsNilpotent.exp A - 1) *ᵥ x = z := by
  rw [w164001 hN (by omega), w424258]
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  rw [hM, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range M, (((i + 1 + 1).factorial : ℚ)⁻¹ • A ^ (i + 1 + 1)) *ᵥ x = 0 := by
    intro i _
    rw [w469068, pow_succ, ← mulVec_mulVec, h1, pow_succ, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  rw [Finset.sum_eq_zero this, zero_add, w469068]
  simp [h1]

theorem w908514 {H : w295602 n K} {π : w427199 n K} {j : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L H i, (i ∈ ({j} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({j} : Set ℤ) → π *ᵥ y = 0))
    {e : w295602 n K} (he : e ∈ lo L H j) : π *ᵥ e ∈ wt L H j ∧ e - π *ᵥ e ∈ lo L H (j - 1) := by
  let W : Submodule K (w295602 n K) := (wt L H j).comap π.mulVecLin ⊓ (lo L H (j - 1)).comap (1 - π).mulVecLin
  have key : lo L H j ≤ W := by
    refine iSup₂_le fun l hl x hx => ?_
    simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec]
    rcases hl.lt_or_eq with hl | hl
    · rw [(hπ l x hx).2 (by simp; omega)]
      exact ⟨Submodule.zero_mem _, by simpa using w759414 L H (by omega) (w350491 L H l hx)⟩
    · subst hl
      rw [(hπ l x hx).1 (Set.mem_singleton _)]; exact ⟨hx, by simp⟩
  have := key he
  simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec] at this
  exact this

theorem w725803 {V : Submodule K (w295602 n K)} {A π : w427199 n K} (hA : ∀ x ∈ V, A *ᵥ x ∈ V)
    (hπ : π ∈ Algebra.adjoin ℚ {A}) {x : w295602 n K} (hx : x ∈ V) : π *ᵥ x ∈ V := by
  induction hπ using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hA x hx
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, w469068, one_mulVec]; exact V.smul_mem _ hx
  | add a b _ _ iha ihb => rw [add_mulVec]; exact V.add_mem (iha hx) (ihb hx)
  | mul a b _ _ iha ihb => rw [← mulVec_mulVec]; exact iha (ihb hx)

omit [CharZero K] in
theorem w484813 {x : w295602 n K} {r : ℝ} (h : v080436 v r x) : v080436 v r (-x) := fun i => by
  simpa [AbsoluteValue.map_neg] using h i

omit [CharZero K] in
theorem w499531 {x y : w295602 n K} {r : ℝ} (hx : v080436 v r x) (hy : v080436 v r y) : v080436 v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (w484813 v hy)

omit [CharZero K] in
theorem w282129 {a : K} {x : w295602 n K} {s r : ℝ} (ha : v.ν a ≤ s) (h : v080436 v r x) (hs : 0 ≤ s) :
    v080436 v (s * r) (a • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul ha (h i) (v.ν.nonneg _) hs

theorem w545986 {V : Submodule K (w295602 n K)} {H : w295602 n K} {r r' : ℝ} {s : List (GL (Fin n) K)}
    (hs : w443422 L v V H r s) (h : r ≤ r') : w443422 L v V H r' s := fun g hg => by
  obtain ⟨y, hy, hl, he⟩ := hs g hg; exact ⟨y, hy, w587134 v hl h, he⟩

def w586755 (c w661683 d : ℕ) : ℕ := 3 + (2 + w661683 + d) * (2 * c + 1) + w661683 + 2 * d
def w029810 (c w661683 k : ℕ) : ℕ := (w586755 c w661683)^[k] 0
end

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem w984325 {c w661683 : ℕ} {b r : ℝ} (w112801 : v364617 L v c b) {V : Submodule K (w295602 n K)} (hV : Lie.Sub L V)
    {h : w295602 n K} (hz : w873665 L c (-h)) (w760078 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V)
    (w471626 : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K (-h)}, w779333 v (b ^ w661683) π ∧
      ∀ i, ∀ y ∈ wt L (-h) i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (h0 : 0 ≤ r) (hr : r ≤ b) {m : w295602 n K} (hm : m ∈ V ⊓ lo L (-h) (-1)) (w670618 : v080436 v r m) :
    ∃ s : List (GL (Fin n) K), s.length = c ∧ w443422 L v V (-h) (b ^ (1 + w661683 + w029810 c w661683 c) * r) s ∧
      s.prod.1 *ᵥ h = h + m := by
  have hb := w812994 L v w112801
  have hc : 2 ≤ c := by have := w112801.1; omega
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hF : ∀ d, d ≤ w586755 c w661683 d := fun d => by unfold w586755; omega
  have hDs : ∀ k, w029810 c w661683 (k + 1) = w586755 c w661683 (w029810 c w661683 k) := fun k => by
    simp only [w029810, Function.iterate_succ_apply']
  have w866059 : ∀ k ≤ c, w029810 c w661683 k ≤ w029810 c w661683 c := fun k hk =>
    (monotone_nat_of_le_succ fun k => by rw [hDs]; exact hF _) hk
  have inv : ∀ k, k ≤ c → ∃ s : List (GL (Fin n) K), ∃ e, s.length = k ∧
      w443422 L v V (-h) (b ^ (1 + w661683 + w029810 c w661683 c) * r) s ∧ e ∈ V ∧ e ∈ lo L (-h) (-(k : ℤ) - 1) ∧
      v080436 v (b ^ w029810 c w661683 k * r) e ∧ s.prod.1 *ᵥ h = h + m - e := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], m, rfl, fun g hg => by simp at hg, hm.1, by simpa using hm.2, by simpa [w029810] using w670618, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, e, hs1, w344415, he1, w441559, w166399, w908112⟩ := ih (by omega)
      set j : ℤ := -(k : ℤ) - 1 with hj
      obtain ⟨π, w237831, w790510, w305970⟩ := w471626 {j}
      have w710571 : π *ᵥ e ∈ V := w725803 w760078 w237831 he1
      obtain ⟨w683248, w618899⟩ := w908514 L w305970 w441559
      have w159769 : v080436 v (b ^ w661683 * (b ^ w029810 c w661683 k * r)) (π *ᵥ e) :=
        w790510.v821038 w166399 (hp0 _) (mul_nonneg (hp0 _) h0)
      have hj0 : j ≠ 0 := by omega
      have w781174 : v.ν ((j : K)⁻¹) ≤ b := w460779 L v w112801 hj0 (abs_le.2 ⟨by omega, by omega⟩)
      set p := π *ᵥ e with w218842
      set y : w295602 n K := (j : K)⁻¹ • p with w198322
      have w706711 : (j : K) ≠ 0 := Int.cast_ne_zero.2 hj0
      have w403120 : (j : K) • y = p := by rw [w198322, smul_smul, mul_inv_cancel₀ w706711, one_smul]
      have hyw : y ∈ wt L (-h) j := (wt L (-h) j).smul_mem _ w683248
      have hyv : y ∈ V := V.smul_mem _ w710571
      have w352298 : y ∈ lo L (-h) (-1) := w759414 L (-h) (by omega) (w350491 L (-h) j hyw)
      set w861256 := w029810 c w661683 k
      set w542467 : ℝ := b ^ (1 + w661683 + w861256) * r with w163894
      have w331628 : v080436 v w542467 y := by
        have := w282129 v w781174 w159769 (by linarith)
        refine w587134 v this (le_of_eq ?_)
        rw [w163894, pow_add, pow_add, pow_one]; ring
      have hN := w650925 L hz w352298
      let g : GL (Fin n) K := (IsNilpotent.isUnit_exp ⟨2 * c + 1, hN⟩).unit
      have hg : w213904 L y g := ⟨⟨2 * c + 1, hN⟩, IsUnit.unit_spec _⟩
      have hyh : ad L K y *ᵥ h = p := by
        rw [w581521.L.w605519, ← Matrix.neg_mulVec, ← w581521.L.w846479, (w521561 L).1 hyw, w403120]
      have hyp : ad L K y *ᵥ p = 0 := by rw [← w403120, mulVec_smul, w581521.L.w567354, smul_zero]
      have hgh : (g.1 - 1) *ᵥ h = p := by rw [hg.2]; exact w640861 hN (by omega) hyh hyp
      have w049095 : m - e ∈ lo L (-h) (-1) :=
        (lo L (-h) (-1)).sub_mem hm.2 (w759414 L (-h) (by omega) w441559)
      have hX : (g.1 - 1) *ᵥ (m - e) ∈ lo L (-h) (j - 1) := by
        rw [hg.2]
        refine w186642 hN (by omega) (W := lo L (-h) (-1)) (fun i x hx => ?_) w049095
        refine w759414 L (-h) ?_ (w267739 L (w350491 L (-h) j hyw) (i + 1) hx)
        push_cast
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      have w221785 : (g.1 - 1) *ᵥ (m - e) ∈ V := by
        rw [sub_mulVec, one_mulVec]
        have w915726 : m - e ∈ V := V.sub_mem hm.1 he1
        exact V.sub_mem (w993292 L hV hz ⟨hyv, w352298⟩ hg w915726) w915726
      set B : ℝ := b ^ (2 + w661683 + w861256) with hB
      have w544230 : w542467 ≤ B := by
        rw [w163894, hB, show 2 + w661683 + w861256 = (1 + w661683 + w861256) + 1 by ring, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp0 _)
      have hgb : w779333 v (b * B ^ (2 * c + 1) * w542467) (g.1 - 1) := by
        rw [hg.2]
        exact w169851 v hN (by omega) (w144767 L v w331628 (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
          w544230 (hp _) (by linarith) (fun i hi => w915376 L v w112801 (by omega))
      have w370496 : v080436 v (b ^ w861256 * r) (m - e) :=
        w499531 v (w587134 v w670618 (by nlinarith [hp w861256])) w166399
      have w755456 := hgb.v821038 w370496 (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _))
        (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
      set F := w586755 c w661683 w861256 with w517647
      have w747348 : b ^ w861256 * r ≤ b ^ F * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hF _)) h0
      have w583709 : b ^ w661683 * (b ^ w861256 * r) ≤ b ^ F * r := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by rw [w517647]; unfold w586755; omega)) h0
      have w462446 : b * B ^ (2 * c + 1) * w542467 * (b ^ w861256 * r) ≤ b ^ F * r := by
        have : b * B ^ (2 * c + 1) * w542467 * (b ^ w861256 * r) ≤ b * B ^ (2 * c + 1) * w542467 * (b ^ w861256 * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp0 _))
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _)) (mul_nonneg (hp0 _) h0))
        refine this.trans (le_of_eq ?_)
        rw [hB, w163894, w517647]; unfold w586755
        rw [← pow_mul]
        ring
      refine ⟨g :: s, e - p - (g.1 - 1) *ᵥ (m - e), by simp [hs1], ?_, ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨y, ⟨hyv, w352298⟩, w587134 v w331628 (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb (by have := w866059 k (by omega); omega)) h0), hg⟩
        · exact w344415 g' hg'
      · exact V.sub_mem (V.sub_mem he1 w710571) w221785
      · have e0 : (-((k + 1 : ℕ) : ℤ) - 1) = j - 1 := by rw [hj]; push_cast; ring
        rw [e0]
        exact (lo L (-h) (j - 1)).sub_mem w618899 hX
      · rw [hDs]
        exact w499531 v (w499531 v (w587134 v w166399 w747348) (w587134 v w159769 w583709)) (w587134 v w755456 w462446)
      · rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec, w908112, w260097,
          show h + m - e = h + (m - e) by abel, mulVec_add, hgh]
        abel
  obtain ⟨s, e, hs1, w344415, -, w441559, -, w908112⟩ := inv c le_rfl
  rw [w938362 L hz (by omega : -(c : ℤ) - 1 < -c), Submodule.mem_bot] at w441559
  exact ⟨s, hs1, w344415, by rw [w908112, w441559, sub_zero]⟩
end

theorem w109265 (hG : w681509) (hE : w643235) : w981869 := by
  intro c
  obtain ⟨w661683, w868705⟩ := hG c
  obtain ⟨w110973, hCE⟩ := hE c
  refine ⟨max (1 + w661683 + w029810 c w661683 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b w112801 V h r hz hh hV w223575 h0 hr
  have hb := w812994 L v w112801
  have hz' := w528068 L hz
  have w760078 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [w581521.L.w846479, Matrix.neg_mulVec]; exact V.neg_mem (hV h w223575 x hx)
  have w471626 := w868705 n L K v b w112801 (-h) hz' (w484813 v hh)
  obtain ⟨w690464, -, -⟩ := hCE n L K v b w112801
  refine ⟨fun m hm w670618 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, w344415, w874173⟩ := w984325 L v w112801 hV hz' w760078 w471626 h0 hr hm w670618
    exact ⟨s.prod, ⟨s, hs1.le, rfl, w545986 L v w344415
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, w874173⟩
  obtain ⟨s, hs1, rfl, w344415⟩ := hu
  have w088121 : w443422 L v V (-h) r s := w344415
  have hinv : w443422 L v V (-h) r (s.map (·⁻¹)).reverse := w190346 L v w088121
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨w565587 L v w088121, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => w903924 L v hz' w088121 hy, ?_⟩
  · refine w791647 v (w307012 L v hz' w112801 h0 hr w088121) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => w115965 L v hV hz' w088121 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact w115965 L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : w443422 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ w896646 L K :=
        (w896646 L K).mul_mem ((w896646 L K).inv_mem (w565587 L v w088121)) (w565587 L v hs'')
      have hm : w581521.L.w954675 L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (w690464 hmem).1).1
      refine w113938 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := w903924 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact w903924 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact w903924 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (w759414 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)

theorem w897762 : w981869 := w109265 w214379 w014201

end w581521.w608183
