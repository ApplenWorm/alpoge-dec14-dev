module
public import P.M74047

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : w213904 → Prop} {a b w : w654877} {ι : Type}

private lemma w952440 (e e' : w213904) : v764731 (e + e') = v764731 e + v764731 e' := by
  unfold v764731; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma w222031 (i : ℕ) (k : ℤ) : v764731 (Finsupp.single i k) = k := by
  unfold v764731; exact Finsupp.sum_single_index rfl
private lemma w242869 {e : w213904} (h : ∀ j ∈ e.support, j < i) : v764731 e = ∑ k ∈ range i, e k := by
  unfold v764731; exact Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ (fun _ _ => rfl)
private lemma w508752 {e : w213904} {s : Finset ℕ} (h : e.support ⊆ s) : v725453 e = ∑ k ∈ s, (e k).natAbs := by
  unfold v725453; exact Finsupp.sum_of_support_subset e h _ (fun _ _ => rfl)
private lemma w937136 (e e' : w213904) : v725453 (e + e') ≤ v725453 e + v725453 e' := by
  rw [w508752 Finsupp.support_add, w508752 (subset_union_left : e.support ⊆ e.support ∪ e'.support),
    w508752 (subset_union_right : e'.support ⊆ e.support ∪ e'.support), ← sum_add_distrib]
  exact sum_le_sum fun k _ => by simp only [Finsupp.add_apply]; exact Int.natAbs_add_le _ _
private lemma w737005 (i : ℕ) (k : ℤ) : v725453 (Finsupp.single i k) = k.natAbs := by
  unfold v725453; exact Finsupp.sum_single_index rfl
private lemma w273054 (e : w213904) (k : ℕ) : (e k).natAbs ≤ v725453 e := by
  rw [w508752 (subset_insert k e.support)]
  exact single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self k _)

private lemma w783388 (z : ℤ) : (z : w654877) = AddMonoidAlgebra.single 0 z := by rfl

private def wt (D : ℕ) (e : w213904) : ℝ := 2 ^ ((v725453 e : ℝ) / D)
private lemma w294602 (D : ℕ) (e : w213904) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma w275701 (D : ℕ) (e e' : w213904) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast w937136 e e'
private lemma w761407 {s : Finset w213904} (h : w.coeff.support ⊆ s) :
    w225675 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e := by
  unfold w225675; exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => by simp)
private lemma w910674 (e : w213904) (z : ℤ) : w225675 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  unfold w225675; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; rfl
private lemma w825213 (e : w213904) : |(w.coeff e : ℝ)| * wt D e ≤ w225675 D w := by
  rw [w761407 (subset_insert e _)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (w294602 D e))) (mem_insert_self e _)
private lemma w643182 : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ w225675 D w := by
  rw [w761407 subset_rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (w294602 D e)

lemma w603083 (D w) : 0 ≤ w225675 D w := by
  rw [w761407 subset_rfl]; exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (w294602 D e))
@[simp] lemma w986523 : w225675 D 0 = 0 := by simp [w225675]
@[simp] lemma w956956 : w225675 D 1 = 1 := by rw [AddMonoidAlgebra.one_def, w910674]; simp [wt, v725453]
@[simp] lemma w696082 : w225675 D (-w) = w225675 D w := by
  unfold w225675; rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp)]; simp
lemma w981103 : w225675 D (a + b) ≤ w225675 D a + w225675 D b := by
  rw [w761407 (w := a + b) (s := a.coeff.support ∪ b.coeff.support) Finsupp.support_add,
    w761407 (w := a) (s := a.coeff.support ∪ b.coeff.support) subset_union_left,
    w761407 (w := b) (s := a.coeff.support ∪ b.coeff.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans (w294602 D e))
lemma w645316 (s : Finset ι) (f : ι → w654877) : w225675 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w225675 D (f i) := by
  exact Finset.le_sum_of_subadditive (w225675 D) w986523.le (fun _ _ => w981103) s f
lemma w162205 : w225675 D (a * b) ≤ w225675 D a * w225675 D b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, Finsupp.sum, sum_mul_sum]
  refine (w645316 _ _).trans ?_
  rw [w761407 (w := a) subset_rfl, w761407 (w := b) subset_rfl, sum_mul_sum]
  refine sum_le_sum fun e _ => (w645316 _ _).trans (sum_le_sum fun e' _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, w910674, Int.cast_mul, abs_mul]
  calc |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * wt D (e + e')
      ≤ |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * (wt D e * wt D e') :=
        mul_le_mul_of_nonneg_left (w275701 D e e') (by positivity)
    _ = _ := by ring
lemma w493967 (s : Finset ι) (f : ι → w654877) : w225675 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w225675 D (f i) := by
  refine Finset.prod_hom_rel (r := fun x y => w225675 D x ≤ y) w956956.le (fun k x y h => ?_)
  exact w162205.trans (mul_le_mul_of_nonneg_left h (w603083 _ _))
lemma w849728.w847700 (h : w849728 w) : w225675 D w ≤ 1 := by obtain ⟨s, rfl⟩ := h; cases s <;> simp
lemma w345654 (p : Prop) : w225675 D (v777704 p) ≤ 1 := (w849728.v777704 p).w847700
lemma w496053 {p : SignType × ℤ} (h : |p.2| ≤ D) : w225675 D (mono i p) ≤ 2 := by
  unfold mono
  rw [w910674]
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h3 : (p.2.natAbs : ℝ) ≤ D := by
    have : (p.2.natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    unfold wt; rw [w737005]
    calc (2 : ℝ) ^ ((p.2.natAbs : ℝ) / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ h3 (Nat.cast_nonneg _))
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (zero_le_one.trans (w294602 _ _)) zero_le_one
    _ = 2 := one_mul 2
lemma w439159 (e : w213904) : w225675 D (w555256 e) = 2 ^ ((v725453 e : ℝ) / D) := by unfold w555256; rw [w910674]; simp [wt]
lemma w940624 {c : ℕ} (h : w225675 D w ≤ 2 ^ c) (e : w213904) : |w.coeff e| ≤ 2 ^ c := by
  have h2 : |(w.coeff e : ℝ)| ≤ 2 ^ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (w294602 D e)).trans ((w825213 e).trans h)
  exact_mod_cast h2
lemma w417895 {c : ℕ} (hD : 0 < D) (h : w225675 D w ≤ 2 ^ c) {e : w213904} (he : e ∈ w.coeff.support) : v725453 e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ c :=
    (le_mul_of_one_le_left (zero_le_one.trans (w294602 D e)) h1).trans ((w825213 e).trans h)
  unfold wt at h2
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀ (by exact_mod_cast hD)] at h2
  exact_mod_cast (show (v725453 e : ℝ) ≤ (D : ℝ) * c by linarith)

private lemma w566383 {e : w213904} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    w988864 lo hi (AddMonoidAlgebra.single e z) := by
  intro e' w681963
  rw [AddMonoidAlgebra.coeff_single] at w681963
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset w681963)]
  exact h
lemma w988864.mono (h : w988864 lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : w988864 lo' hi' w := by
  exact fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma w988864.v665726 : w988864 lo hi 0 := by intro e he; simp at he
lemma w988864.v456241 (z : ℤ) : w988864 lo hi (z : w654877) := by rw [w783388]; exact w566383 z (by simp)
lemma w849728.f670928 (h : w849728 w) : w988864 lo hi w := by obtain ⟨s, rfl⟩ := h; rw [← SignType.intCast_cast]; exact w988864.v456241 _
lemma w988864.add (h : w988864 lo hi a) (h' : w988864 lo hi b) : w988864 lo hi (a + b) := by
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h1 | h1
  exacts [h e h1, h' e h1]
lemma w988864.mul (h : w988864 lo hi a) (h' : w988864 lo hi b) : w988864 lo hi (a * b) := by
  intro e he j hj
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with h1 | h1
  exacts [h x hx j h1, h' y hy j h1]
lemma w988864.v078602 {s : Finset ι} {f : ι → w654877} (h : ∀ i ∈ s, w988864 lo hi (f i)) : w988864 lo hi (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (w988864 lo hi) (fun _ _ => w988864.add) w988864.v665726 h
lemma w988864.v227210 {s : Finset ι} {f : ι → w654877} (h : ∀ i ∈ s, w988864 lo hi (f i)) : w988864 lo hi (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f (w988864 lo hi) (fun _ _ => w988864.mul) (by simpa using w988864.v456241 (lo := lo) (hi := hi) 1) h
lemma w468855 (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : w988864 lo hi (mono i p) := by
  unfold mono; exact w566383 _ fun j hj => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]; exact ⟨h1, h2⟩
lemma w480177 {e : w213904} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : w988864 lo hi (w555256 e) := w566383 1 h

private lemma w430705 :
    w310899 P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-v764731 e) else 0 := rfl
lemma w202668 : w310899 P (a + b) = w310899 P a + w310899 P b := by
  unfold w310899; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun e x y => by split_ifs <;> push_cast <;> ring)
lemma w009241 (s : Finset ι) (f : ι → w654877) : w310899 P (∑ i ∈ s, f i) = ∑ i ∈ s, w310899 P (f i) := by
  exact map_sum (AddMonoidHom.mk' (w310899 P) fun _ _ => w202668) f s
lemma w646401 (z : ℤ) : w310899 P ((z : w654877) * w) = z * w310899 P w := by
  have := map_zsmul (AddMonoidHom.mk' (w310899 P) fun _ _ => w202668) z w
  simpa [zsmul_eq_mul] using this
lemma w395004 (e : w213904) (z : ℤ) :
    w310899 P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-v764731 e) else 0 := by
  unfold w310899; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma w222410 (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    w310899 P (a * b) = w310899 P a * ev b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, sum_mul_sum, AddMonoidAlgebra.single_mul_single, w009241, w395004, ev, ↓reduceIte]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' w681963 => ?_
  rw [hP e e' w681963, w952440, neg_add, zpow_add₀ two_ne_zero]
  split_ifs <;> push_cast <;> ring
lemma w254328 : ev (a * b) = ev a * ev b := w222410 (P := fun _ => True) fun _ _ _ => Iff.rfl
lemma w259485 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  unfold ev mono; rw [w395004, w222031, ite_eq_left trivial]
lemma w908509 (z : ℤ) : ev (z : w654877) = z := by rw [w783388]; unfold ev; rw [w395004]; simp [v764731]
lemma w395125 (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : w988864 i (i + 1) b) :
    w310899 P (a * b) = w310899 P a * ev b := by
  refine w222410 fun e e' w681963 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' w681963 j hj; rw [Finset.mem_singleton]; omega
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma w641916 (h : j ≤ i) (e : w213904) (k : ℤ) : w492065 H j (e + Finsupp.single i k) ↔ w492065 H j e := by
  have key : ∀ j' < j, ∑ m ∈ range (j' + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (j' + 1), e m := by
    intro j' hj'
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
  unfold w492065
  exact forall₂_congr fun j' hj' => by rw [key j' hj']
private lemma w687924 (h : w988864 0 (i + 1) w) {e : w213904} (he : e ∈ w.coeff.support) :
    w492065 H (i + 1) e ↔ w492065 H i e ∧ 0 < v764731 e ∧ v764731 e ≤ H i := by
  have ht := w242869 (i := i + 1) fun j hj => (h e he j hj).2
  unfold w492065
  rw [Nat.forall_lt_succ_right, ht]
private lemma w236561 (hi : 1 ≤ i) (h : w988864 0 i w) {e : w213904} (he : e ∈ w.coeff.support)
    (hw : w492065 H i e) : 0 < v764731 e ∧ v764731 e ≤ H (i - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simpa using ((w687924 (H := H) h he).1 hw).2

private lemma w906377 {Q : w213904 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : w310899 P w = w310899 Q w := by
  rw [w430705, w430705]
  exact sum_congr rfl fun e he => by simp only [h e he]
private lemma w524140 (Q : w213904 → Prop) :
    w310899 P w = w310899 (fun e => P e ∧ Q e) w + w310899 (fun e => P e ∧ ¬ Q e) w := by
  simp only [w430705, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
private lemma w139136 {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → v764731 e ≤ k) : w160857 (-k) (w310899 P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - v764731 e).toNat else 0, ?_⟩
  rw [w430705, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · have h1 := h e he hp
    push_cast
    rw [show ((2 : ℚ) ^ (k - v764731 e).toNat) = (2 : ℚ) ^ (k - v764731 e) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero, show -k + (k - v764731 e) = -v764731 e by ring]
  · simp
private lemma w896776 {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ v764731 e) :
    (|w310899 P w| : ℝ) ≤ w225675 D w / 2 ^ k := by
  have h1 : |w310899 P w| ≤ (∑ e ∈ w.coeff.support, |(w.coeff e : ℚ)|) / 2 ^ k := by
    rw [w430705, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    split_ifs with hp
    · rw [abs_mul, abs_of_pos (zpow_pos two_pos (-v764731 e) : (0 : ℚ) < 2 ^ (-v764731 e)), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ?_) (abs_nonneg _)
      have := h e he hp; omega
    · rw [abs_zero]; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h2 ⊢
  exact h2.trans (div_le_div_of_nonneg_right w643182 (by positivity))

lemma w891565 (hi : 1 ≤ i) (h : w988864 0 i w) : (|w403448 H i w| : ℝ) ≤ w225675 D w := by
  have := w896776 (D := D) (P := w492065 H i) (w := w) (k := 0) fun e he hw => (w236561 hi h he hw).1.le
  unfold w403448
  simpa using this
lemma w154747 (hi : 1 ≤ i) (h : w988864 0 i w) : w160857 (-(H (i - 1) : ℤ)) (w403448 H i w) := by
  exact w139136 fun e he hw => (w236561 hi h he hw).2
lemma w580725 (hi : 1 ≤ i) (h : w988864 0 i w) (hH : H (i - 1) ≤ H i) : w403448 H (i + 1) w = w403448 H i w := by
  unfold w403448
  refine w906377 fun e he => ?_
  rw [w687924 (h.mono le_rfl (Nat.le_succ i)) he]
  constructor
  · exact fun h' => h'.1
  · intro hw
    have := w236561 hi h he hw
    exact ⟨hw, this.1, this.2.trans (by exact_mod_cast hH)⟩
lemma w235106 (h : 0 < H 0) (z : ℤ) :
    w403448 H 1 (w555256 (Finsupp.single 0 (H 0)) * (z : w654877)) = z / 2 ^ H 0 := by
  unfold w403448 w555256
  rw [mul_comm, w646401, w395004, w222031, ite_eq_left ?_]
  · simp [zpow_neg, div_eq_mul_inv]
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [h]

lemma w217070.v419109 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : w217070 ε a a := ⟨0, by simpa using h⟩
lemma w217070.trans {ε ε' a b c : ℚ} (h : w217070 ε a b) (h' : w217070 ε' b c) : w217070 (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', ?_⟩
  have := abs_add_le (a - b - z) (b - c - z')
  push_cast
  rw [show a - c - ((z : ℚ) + z') = (a - b - z) + (b - c - z') by ring]
  linarith
lemma w217070.mono {ε ε' a b : ℚ} (h : w217070 ε a b) (h' : ε ≤ ε') : w217070 ε' a b := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, hz.trans h'⟩
lemma w217070.v815015 {ε a b : ℚ} (h : w217070 ε a b) (c : ℚ) : w217070 ε (a + c) (b + c) := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rwa [show a + c - (b + c) - (z : ℚ) = a - b - z by ring]⟩

theorem trunc {c s : ℕ} (h : w988864 0 (i + 1) w) (hn : w225675 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    w217070 (1 / 2 ^ s) (w403448 H i w) (w403448 H (i + 1) w) := by
  have e1 := w524140 (P := w492065 H i) (w := w) (fun e => v764731 e ≤ 0)
  have e2 := w524140 (P := fun e => w492065 H i e ∧ ¬ v764731 e ≤ 0) (w := w) (fun e => v764731 e ≤ H i)
  have w694113 : w310899 (fun e => (w492065 H i e ∧ ¬ v764731 e ≤ 0) ∧ v764731 e ≤ H i) w = w403448 H (i + 1) w := by
    unfold w403448
    refine w906377 fun e he => ?_
    rw [w687924 h he, not_le]
    tauto
  obtain ⟨z, hz⟩ := w139136 (P := fun e => w492065 H i e ∧ v764731 e ≤ 0) (w := w) (k := 0) fun e _ he => he.2
  rw [neg_zero, zpow_zero, one_mul] at hz
  have hr := w896776 (D := D) (P := fun e => (w492065 H i e ∧ ¬ v764731 e ≤ 0) ∧ ¬ v764731 e ≤ H i) (w := w)
    (k := c + s) fun e _ he => by have := he.2; push_cast; omega
  refine ⟨z, ?_⟩
  have key : w403448 H i w - w403448 H (i + 1) w - z =
      w310899 (fun e => (w492065 H i e ∧ ¬ v764731 e ≤ 0) ∧ ¬ v764731 e ≤ H i) w := by
    rw [show w403448 H i w = w310899 (w492065 H i) w from rfl, e1, e2, w694113, hz]; ring
  rw [key]
  have h3 : (|w310899 (fun e => (w492065 H i e ∧ ¬ v764731 e ≤ 0) ∧ ¬ v764731 e ≤ H i) w| : ℝ) ≤ ((1 / 2 ^ s : ℚ) : ℝ) := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc w225675 D w ≤ 2 ^ c := hn
      _ = 1 / 2 ^ s * 2 ^ (c + s) := by rw [pow_add]; field_simp
  exact_mod_cast h3

lemma w908819.v419109 (w : w654877) : w908819 i w w := fun _ _ _ => rfl
lemma w908819.mul {a' b' : w654877} (h : w908819 i a' a) (h' : w908819 i b' b) : w908819 i (a' * b') (a * b) := by
  intro P hP L
  calc w310899 P (L * (a' * b')) = w310899 P ((L * b') * a') := by congr 1; ring
    _ = w310899 P ((L * b') * a) := h P hP _
    _ = w310899 P ((L * a) * b') := by congr 1; ring
    _ = w310899 P ((L * a) * b) := h' P hP _
    _ = w310899 P (L * (a * b)) := by congr 1; ring
lemma w908819.v078602 {s : Finset ι} {f f' : ι → w654877} (h : ∀ k ∈ s, w908819 i (f' k) (f k)) :
    w908819 i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := by
  intro P hP L
  rw [mul_sum, mul_sum, w009241, w009241]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma w908819.v227210 {s : Finset ι} {f f' : ι → w654877} (h : ∀ k ∈ s, w908819 i (f' k) (f k)) :
    w908819 i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact w908819.v419109 1
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self k s)).mul (ih fun k' hk' => h k' (mem_insert_of_mem hk'))
lemma w908819.w403448 {a' : w654877} (h : w908819 i a' a) (L : w654877) : w403448 H i (L * a') = w403448 H i (L * a) := by
  exact h (w492065 H i) (fun e k => w641916 le_rfl e k) L
private lemma w824440 : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  intro c
  induction c with
  | zero => intro n hn; exact ⟨Fin.elim0, by simp at hn; simp [hn]⟩
  | succ c ih =>
    intro n hn
    obtain ⟨b, hb⟩ := ih (n := n / 2) (by rw [pow_succ] at hn; omega)
    refine ⟨Fin.cons (α := fun _ => SignType) (if n % 2 = 1 then 1 else 0) b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
    have : ∑ k : Fin c, (b k : ℤ) * (2 ^ k.1 * 2) = 2 * ∑ k : Fin c, (b k : ℤ) * 2 ^ k.1 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, ← hb]
    split_ifs with h2 <;> simp only [SignType.coe_one, SignType.coe_zero] <;> omega
lemma w480219 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  obtain ⟨b, hb⟩ := w824440 (c := c + 1) (n := z.natAbs) (by
    have h1 : (z.natAbs : ℤ) ≤ 2 ^ c := by rw [Int.natCast_natAbs]; exact h
    have h2 : z.natAbs ≤ 2 ^ c := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c)))
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨b, by rw [← hb, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · refine ⟨fun k => -b k, ?_⟩
    simp only [SignType.coe_neg, neg_mul, sum_neg_distrib, ← hb]
    rw [Int.natCast_natAbs, abs_of_neg hz, neg_neg]
def w515007 {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : w213904 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section w515007
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma w630565 (w573381 : v.Injective) (n : R → ℕ) (r : R) : w515007 v d n (v r) = (n r : ℤ) - d := by
  simp [w515007, Finsupp.single_apply, w573381.eq_iff]
private lemma w177182 (n : R → ℕ) (hj : j ∉ Set.range v) : w515007 v d n j = 0 := by
  simp only [Set.mem_range, not_exists] at hj
  simp [w515007, hj]
private lemma w996012 (w573381 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => w515007 v d fun r => n r := by
  intro n n' hnn
  funext r
  have := congrArg (fun e : w213904 => e (v r)) hnn
  simp only [w630565 w573381] at this
  exact Fin.ext (by omega)
private lemma w886099 (w573381 : v.Injective) {e : w213904} (hl : v725453 e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (w515007 v d fun r => n r) = e := by
  refine ⟨fun r => ⟨(e (v r) + d).toNat, ?_⟩, ?_⟩
  · have := w273054 e (v r); omega
  · ext j
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      rw [w630565 w573381]
      have := w273054 e (v r)
      dsimp only
      omega
    · rw [w177182 _ hj]
      by_contra w713276
      exact hj (he j (Finsupp.mem_support_iff.2 (Ne.symm w713276)))
end w515007

private lemma w949517 (s : SignType) (k : ℕ) : w908819 i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : w654877) := by
  intro P hP L
  rw [w395125 hP (w468855 _ le_rfl (Nat.lt_succ_self i)), w395125 hP (w988864.v456241 _), w259485,
    w908509]
  push_cast [neg_neg, zpow_natCast]
  ring

theorem v436608 {R : Type} [Fintype R] {v : R → ℕ} (w573381 : v.Injective) {c : ℕ} (hD : 0 < D) (h : w225675 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      w908819 i (∑ n, ∑ k, w555256 (w515007 v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  have hb : ∀ n : R → Fin (2 * (D * c) + 1), ∃ b : Fin (c + 1) → SignType,
      w.coeff (w515007 v (D * c) fun r => n r) = ∑ k, (b k : ℤ) * 2 ^ k.1 := fun n => w480219 (w940624 h _)
  choose b hb using hb
  refine ⟨b, ?_⟩
  have hsub : w.coeff.support ⊆
      Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (w515007 v (D * c) fun r => n r)) := by
    intro e he
    obtain ⟨n, hn⟩ := w886099 w573381 (d := D * c) (w417895 hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have h1 : ∀ n : R → Fin (2 * (D * c) + 1), ∑ k, w555256 (w515007 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : w654877)
      = AddMonoidAlgebra.single (w515007 v (D * c) fun r => n r) (w.coeff (w515007 v (D * c) fun r => n r)) := by
    intro n
    rw [← mul_sum, ← Int.cast_sum, ← hb n, w783388, w555256, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hw' : w = ∑ n : R → Fin (2 * (D * c) + 1), ∑ k, w555256 (w515007 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : w654877) := by
    simp only [h1]
    calc w = w.coeff.sum AddMonoidAlgebra.single := (AddMonoidAlgebra.sum_coeff_single w).symm
      _ = ∑ e ∈ Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (w515007 v (D * c) fun r => n r)),
            AddMonoidAlgebra.single e (w.coeff e) :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)
      _ = _ := sum_image fun n _ n' _ hnn => w996012 w573381 hnn
  conv_rhs => rw [hw']
  exact w908819.v078602 fun n _ => w908819.v078602 fun k _ => (w908819.v419109 _).mul (w949517 _ _)

end
end w357961.v810778
