module

public import P.M74047

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : w213904 → Prop} {a b w : w654877} {ι : Type}

private lemma w952440 (e e' : w213904) : v764731 (e + e') = v764731 e + v764731 e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma w222031 (i : ℕ) (k : ℤ) : v764731 (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma w848806 : v764731 0 = 0 := rfl
private lemma w242869 {e : w213904} (h : ∀ j ∈ e.support, j < i) : v764731 e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma w508752 {e : w213904} {s : Finset ℕ} (h : e.support ⊆ s) : v725453 e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma w937136 (e e' : w213904) : v725453 (e + e') ≤ v725453 e + v725453 e' := by
  rw [w508752 (Finsupp.support_add (g₁ := e) (g₂ := e')), w508752 (e := e) subset_union_left,
    w508752 (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma w737005 (i : ℕ) (k : ℤ) : v725453 (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma w273054 (e : w213904) (k : ℕ) : (e k).natAbs ≤ v725453 e := by
  rw [w508752 (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma w783388 (z : ℤ) : (z : w654877) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma w900711 (w : w654877) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : w213904) : ℝ := 2 ^ ((v725453 e : ℝ) / D)
private lemma w294602 (D : ℕ) (e : w213904) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma w716387 (D : ℕ) (e : w213904) : 0 ≤ wt D e := zero_le_one.trans (w294602 D e)
private lemma w275701 (D : ℕ) (e e' : w213904) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast w937136 e e'
private lemma w761407 {s : Finset w213904} (h : w.coeff.support ⊆ s) :
    w225675 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma w910674 (e : w213904) (z : ℤ) : w225675 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [w225675, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma w825213 (e : w213904) : |(w.coeff e : ℝ)| * wt D e ≤ w225675 D w := by
  rw [w761407 (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (w716387 D e)) (mem_insert_self _ _)
private lemma w643182 : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ w225675 D w := by
  rw [w761407 Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (w294602 D e)

lemma w603083 (D w) : 0 ≤ w225675 D w :=
  (mul_nonneg (abs_nonneg _) (w716387 D 0)).trans (w825213 (w := w) 0)
@[simp] lemma w986523 : w225675 D 0 = 0 := by simp [w225675]
@[simp] lemma w956956 : w225675 D 1 = 1 := by simp [AddMonoidAlgebra.one_def, w910674, wt, v725453]
@[simp] lemma w696082 : w225675 D (-w) = w225675 D w := by
  rw [w761407 (w := -w) (s := w.coeff.support) (by simp), w761407 (w := w) Subset.rfl]
  simp
lemma w981103 : w225675 D (a + b) ≤ w225675 D a + w225675 D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [w761407 h, w761407 (w := a) subset_union_left, w761407 (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (w716387 D e)
private lemma w440523 (s : Finset ι) (f : ι → w654877) : w225675 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w225675 D (f i) :=
  Finset.le_sum_of_subadditive (w225675 D) w986523.le (fun _ _ => w981103) s f
lemma w162205 : w225675 D (a * b) ≤ w225675 D a * w225675 D b := by
  conv_lhs => rw [w900711 a, w900711 b, sum_mul_sum]
  rw [w761407 (w := a) Subset.rfl, w761407 (w := b) Subset.rfl, sum_mul_sum]
  refine (w440523 _ _).trans (sum_le_sum fun e _ => (w440523 _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, w910674, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (w275701 D e e') (by positivity)
lemma w645316 (s : Finset ι) (f : ι → w654877) : w225675 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w225675 D (f i) := w440523 s f
lemma w493967 (s : Finset ι) (f : ι → w654877) : w225675 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w225675 D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact w162205.trans (mul_le_mul_of_nonneg_left ih (w603083 _ _))
lemma w849728.w847700 (h : w849728 w) : w225675 D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma w345654 (p : Prop) : w225675 D (v777704 p) ≤ 1 := (w849728.v777704 p).w847700
lemma w496053 {p : SignType × ℤ} (h : |p.2| ≤ D) : w225675 D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [w737005, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, w910674]
  exact (mul_le_of_le_one_left (w716387 _ _) h1).trans h2
lemma w439159 (e : w213904) : w225675 D (w555256 e) = 2 ^ ((v725453 e : ℝ) / D) := by simp [w555256, w910674, wt]
lemma w940624 {c : ℕ} (h : w225675 D w ≤ 2 ^ c) (e : w213904) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (w294602 D e)).trans (w825213 (w := w) e)).trans h
  exact_mod_cast this
lemma w417895 {c : ℕ} (hD : 0 < D) (h : w225675 D w ≤ 2 ^ c) {e : w213904} (he : e ∈ w.coeff.support) : v725453 e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (w716387 D e) h1).trans (w825213 e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma w566383 {e : w213904} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    w988864 lo hi (AddMonoidAlgebra.single e z) := fun e' w681963 => by
  rw [AddMonoidAlgebra.coeff_single] at w681963
  rwa [mem_singleton.1 (Finsupp.support_single_subset w681963)]
lemma w988864.mono (h : w988864 lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : w988864 lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma w988864.v665726 : w988864 lo hi 0 := fun e he => by simp at he
lemma w988864.v456241 (z : ℤ) : w988864 lo hi (z : w654877) := w783388 z ▸ w566383 z (by simp)
lemma w849728.f670928 (h : w849728 w) : w988864 lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact w988864.v456241 _
lemma w988864.add (h : w988864 lo hi a) (h' : w988864 lo hi b) : w988864 lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma w988864.mul (h : w988864 lo hi a) (h' : w988864 lo hi b) : w988864 lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma w988864.v078602 {s : Finset ι} {f : ι → w654877} (h : ∀ i ∈ s, w988864 lo hi (f i)) : w988864 lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => w988864.add) w988864.v665726 h
lemma w988864.v227210 {s : Finset ι} {f : ι → w654877} (h : ∀ i ∈ s, w988864 lo hi (f i)) : w988864 lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => w988864.mul) w849728.v122109.f670928 h
lemma w468855 (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : w988864 lo hi (mono i p) :=
  w566383 _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma w480177 {e : w213904} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : w988864 lo hi (w555256 e) := w566383 1 h

private lemma w207207 : w310899 P 0 = 0 := by simp [w310899]
private lemma w430705 :
    w310899 P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-v764731 e) else 0 := rfl
lemma w202668 : w310899 P (a + b) = w310899 P a + w310899 P b := by
  unfold w310899
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma w009241 (s : Finset ι) (f : ι → w654877) : w310899 P (∑ i ∈ s, f i) = ∑ i ∈ s, w310899 P (f i) :=
  map_sum (⟨⟨w310899 P, w207207⟩, fun _ _ => w202668⟩ : w654877 →+ ℚ) f s
lemma w646401 (z : ℤ) : w310899 P ((z : w654877) * w) = z * w310899 P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨w310899 P, w207207⟩, fun _ _ => w202668⟩ : w654877 →+ ℚ) z w
lemma w395004 (e : w213904) (z : ℤ) :
    w310899 P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-v764731 e) else 0 := by
  rw [w310899, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma w222410 (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    w310899 P (a * b) = w310899 P a * ev b := by
  conv_lhs => rw [w900711 a, w900711 b, sum_mul_sum]
  rw [w430705 (w := a), ev, w430705 (w := b), sum_mul_sum, w009241]
  refine sum_congr rfl fun e _ => ?_
  rw [w009241]
  refine sum_congr rfl fun e' w681963 => ?_
  rw [AddMonoidAlgebra.single_mul_single, w395004, ite_eq_left trivial, if_congr (hP e e' w681963) rfl rfl]
  split_ifs
  · rw [w952440, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma w254328 : ev (a * b) = ev a * ev b := w222410 fun _ _ _ => Iff.rfl
lemma w259485 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, w395004, ite_eq_left trivial, w222031]
lemma w908509 (z : ℤ) : ev (z : w654877) = z := by
  simp [ev, w783388, w395004, w848806]
lemma w395125 (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : w988864 i (i + 1) b) :
    w310899 P (a * b) = w310899 P a * ev b := by
  refine w222410 fun e e' w681963 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' w681963 j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma w641916 (h : j ≤ i) (e : w213904) (k : ℤ) : w492065 H j (e + Finsupp.single i k) ↔ w492065 H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma w068496 {e : w213904} :
    w492065 H (i + 1) e ↔ w492065 H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [w492065, Nat.forall_lt_succ_right]
private lemma w687924 (h : w988864 0 (i + 1) w) {e : w213904} (he : e ∈ w.coeff.support) :
    w492065 H (i + 1) e ↔ w492065 H i e ∧ 0 < v764731 e ∧ v764731 e ≤ H i := by
  rw [w068496, w242869 fun j hj => (h e he j hj).2]
private lemma w236561 (hi : 1 ≤ i) (h : w988864 0 i w) {e : w213904} (he : e ∈ w.coeff.support)
    (hw : w492065 H i e) : 0 < v764731 e ∧ v764731 e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((w687924 h he).1 hw).2

private lemma w906377 {Q : w213904 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : w310899 P w = w310899 Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma w524140 (Q : w213904 → Prop) :
    w310899 P w = w310899 (fun e => P e ∧ Q e) w + w310899 (fun e => P e ∧ ¬ Q e) w := by
  simp only [w430705, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma w139136 {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → v764731 e ≤ k) : w160857 (-k) (w310899 P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - v764731 e).toNat else 0, ?_⟩
  rw [w430705, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma w896776 {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ v764731 e) :
    (|w310899 P w| : ℝ) ≤ w225675 D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right w643182 (by positivity))
  rw [w430705, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma w891565 (hi : 1 ≤ i) (h : w988864 0 i w) : (|w403448 H i w| : ℝ) ≤ w225675 D w := by
  simpa [w403448] using w896776 (D := D) (k := 0) fun e he hw => (w236561 (H := H) hi h he hw).1.le
lemma w154747 (hi : 1 ≤ i) (h : w988864 0 i w) : w160857 (-(H (i - 1) : ℤ)) (w403448 H i w) :=
  w139136 fun _ he hw => (w236561 hi h he hw).2
lemma w580725 (hi : 1 ≤ i) (h : w988864 0 i w) (hH : H (i - 1) ≤ H i) : w403448 H (i + 1) w = w403448 H i w := by
  refine w906377 fun e he => ?_
  rw [w687924 (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := w236561 hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma w235106 (h : 0 < H 0) (z : ℤ) :
    w403448 H 1 (w555256 (Finsupp.single 0 (H 0)) * (z : w654877)) = z / 2 ^ H 0 := by
  have hw : w492065 H 1 (Finsupp.single 0 (H 0)) := by simpa [w492065] using h
  rw [w403448, mul_comm, w646401, w555256, w395004, ite_eq_left hw, w222031]
  simp [div_eq_mul_inv]

lemma w217070.v419109 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : w217070 ε a a := ⟨0, by simpa using h⟩
lemma w217070.trans {ε ε' a b c : ℚ} (h : w217070 ε a b) (h' : w217070 ε' b c) : w217070 (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma w217070.mono {ε ε' a b : ℚ} (h : w217070 ε a b) (h' : ε ≤ ε') : w217070 ε' a b := h.imp fun _ k => k.trans h'
lemma w217070.v815015 {ε a b : ℚ} (h : w217070 ε a b) (c : ℚ) : w217070 ε (a + c) (b + c) := by
  simpa only [w217070, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : w988864 0 (i + 1) w) (hn : w225675 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    w217070 (1 / 2 ^ s) (w403448 H i w) (w403448 H (i + 1) w) := by
  obtain ⟨z, hz⟩ : w160857 (-0) (w310899 (fun e => w492065 H i e ∧ v764731 e ≤ 0) w) := w139136 fun _ _ h => h.2
  have w740289 := w896776 (D := D) (w := w) (k := c + s)
    (P := fun e => (w492065 H i e ∧ ¬ v764731 e ≤ 0) ∧ ¬ v764731 e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : w403448 H (i + 1) w = w310899 (fun e => (w492065 H i e ∧ ¬ v764731 e ≤ 0) ∧ v764731 e ≤ H i) w :=
    w906377 fun e he => by rw [w687924 h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, w403448, w524140 fun e => v764731 e ≤ 0, hz,
    w524140 (P := fun e => w492065 H i e ∧ ¬ v764731 e ≤ 0) fun e => v764731 e ≤ H i]
  have hle : w225675 D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |w310899 (fun e => (w492065 H i e ∧ ¬ v764731 e ≤ 0) ∧ ¬ v764731 e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact w740289.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma w908819.v419109 (w : w654877) : w908819 i w w := fun _ _ _ => rfl
lemma w908819.mul {a' b' : w654877} (h : w908819 i a' a) (h' : w908819 i b' b) : w908819 i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma w908819.v078602 {s : Finset ι} {f f' : ι → w654877} (h : ∀ k ∈ s, w908819 i (f' k) (f k)) :
    w908819 i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, w009241, w009241]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma w908819.v227210 {s : Finset ι} {f f' : ι → w654877} (h : ∀ k ∈ s, w908819 i (f' k) (f k)) :
    w908819 i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact w908819.v419109 _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma w908819.w403448 {a' : w654877} (h : w908819 i a' a) (L : w654877) : w403448 H i (L * a') = w403448 H i (L * a) :=
  h _ (fun e k => w641916 le_rfl e k) L
private lemma w824440 : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := w824440 hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := w824440 (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma w480219 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := w824440 hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def w515007 {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : w213904 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section w515007
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma w630565 (w573381 : v.Injective) (n : R → ℕ) (r : R) : w515007 v d n (v r) = (n r : ℤ) - d := by
  rw [w515007, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (w573381.ne hr).symm,
    Finsupp.single_eq_same]
private lemma w177182 (n : R → ℕ) (hj : j ∉ Set.range v) : w515007 v d n j = 0 := by
  rw [w515007, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma w996012 (w573381 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => w515007 v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : w213904 => e (v r)) h
  simp only [w630565 w573381] at this
  omega
private lemma w886099 (w573381 : v.Injective) {e : w213904} (hl : v725453 e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (w515007 v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (w273054 e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [w630565 w573381]
    omega
  · rw [w177182 _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end w515007

private lemma w949517 (s : SignType) (k : ℕ) : w908819 i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : w654877) :=
  fun P hP L => by
    rw [w395125 hP (w468855 _ le_rfl (Nat.lt_succ_self i)), w259485, mul_comm L, w646401, mul_comm]
    simp

theorem v436608 {R : Type} [Fintype R] {v : R → ℕ} (w573381 : v.Injective) {c : ℕ} (hD : 0 < D) (h : w225675 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      w908819 i (∑ n, ∑ k, w555256 (w515007 v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → w213904 := fun n => w515007 v (D * c) fun r => n r with hex
  choose b hb using fun n => w480219 (w940624 h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := w886099 w573381 (w417895 hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, w555256 (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : w654877) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (w996012 w573381).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, w783388, w555256, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact w908819.v078602 fun n _ => w908819.v078602 fun k _ => (w908819.v419109 _).mul (w949517 _ _)

end
end w357961.v810778
