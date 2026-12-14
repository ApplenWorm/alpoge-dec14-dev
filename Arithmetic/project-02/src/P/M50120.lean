import P.M57357

namespace w439130.w902588

open scoped Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F)

namespace w877358

theorem w919951 (n : ℤ) : P.v494659 n 0 := Or.inl rfl

theorem w826404 {n m : ℤ} {a : F} (h : n ≤ m) (ha : P.v494659 m a) : P.v494659 n a :=
  ha.imp_right fun h' => le_trans h h'

theorem w428718 {n : ℤ} {a : F} (ha : a ≠ 0) : P.v494659 n a ↔ n ≤ P.v121985 a :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

theorem v976526 (hM : w458836) : P.v121985 (1 : F) = 0 := by
  have h := hM k F P 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem w926864 (hM : w458836) {a : F} (ha : a ≠ 0) : P.v121985 a⁻¹ = -P.v121985 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.v976526 hM] at h
  omega

theorem w620740 (hM : w458836) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.v121985 (a / b) = P.v121985 a - P.v121985 b := by
  rw [div_eq_mul_inv, hM k F P a b⁻¹ ha (inv_ne_zero hb), P.w926864 hM hb]
  ring

theorem v182947 (hM : w458836) {a : F} (ha : a ≠ 0) (n : ℕ) : P.v121985 (a ^ n) = n * P.v121985 a := by
  induction n with
  | zero => simp [P.v976526 hM]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem w674486 (hM : w458836) {a : F} (ha : a ≠ 0) (n : ℤ) : P.v121985 (a ^ n) = n * P.v121985 a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, P.v182947 hM ha]
  · rw [zpow_neg, zpow_natCast, P.w926864 hM (pow_ne_zero m ha), P.v182947 hM ha]
    ring

theorem w007814 (hM : w458836) : P.v121985 (-1 : F) = 0 := by
  have h := hM k F P (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, P.v976526 hM] at h
  omega

theorem v755959 (hM : w458836) (a : F) : P.v121985 (-a) = P.v121985 a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← neg_one_mul, hM k F P _ _ (neg_ne_zero.mpr one_ne_zero) ha, P.w007814 hM, zero_add]

theorem w621548 (hM : w458836) {n : ℤ} {a : F} (ha : P.v494659 n a) : P.v494659 n (-a) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [P.v755959 hM])

theorem w305260 (hM : w458836) (hA : w290944) {n : ℤ} {a b : F} (ha : P.v494659 n a) (hb : P.v494659 n b) :
    P.v494659 n (a - b) := by
  rw [sub_eq_add_neg]
  exact hA k F P n a _ ha (P.w621548 hM hb)

theorem w058150 (hM : w458836) {n m : ℤ} {a b : F} (ha : P.v494659 n a) (hb : P.v494659 m b) :
    P.v494659 (n + m) (a * b) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  rcases hb with h' | h'
  · exact Or.inl (by simp [h'])
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases w055743 : b = 0
  · exact Or.inl (by simp [w055743])
  exact Or.inr (by rw [hM k F P a b ha0 w055743]; omega)

theorem w107207 (hM : w458836) (hC : w620385) {c : k} (hc : c ≠ 0) (a : F) :
    P.v121985 (algebraMap k F c * a) = P.v121985 a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hM k F P _ _ ((map_ne_zero _).mpr hc) ha, hC k F P c hc, zero_add]

theorem w133803 (hC : w620385) (c : k) : P.v494659 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (by rw [hC k F P c hc])

theorem w479887 (hA : w290944) {ι : Type} (s : Finset ι) (n : ℤ) (f : ι → F)
    (h : ∀ i ∈ s, P.v494659 n (f i)) : P.v494659 n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hA k F P n _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w493646 (hC : w620385) {c : k} (h : P.v494659 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((map_eq_zero_iff _ (algebraMap k F).injective).mp h)
  · rw [hC k F P c hc] at h
    omega

theorem w768506 (hP : w478370) : P.v121985 P.v901826 = 1 := by
  have h : ∃ z : F, P.v121985 z = 1 := hP k F P
  unfold v901826
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem w211839 (hP : w478370) : P.v901826 ≠ 0 := by
  intro h
  have := P.w768506 hP
  rw [h] at this
  unfold v121985 at this
  simp only [ZeroMemClass.zero_mem, if_true] at this
  unfold w600707 at this
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs] at this
  simp at this

theorem w086193 (hV : w424825) {a : F} (ha : P.v494659 0 a) :
    P.v494659 1 (a - algebraMap k F (P.val a)) := hV k F P a ha

theorem v994837 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825) {a : F} {c : k}
    (h : P.v494659 1 (a - algebraMap k F c)) : P.val a = c := by
  have ha : P.v494659 0 a := by
    have h2 : a = (a - algebraMap k F c) + algebraMap k F c := by ring
    rw [h2]
    exact hA k F P 0 _ _ (P.w826404 (by norm_num) h) (P.w133803 hC c)
  have h1 := P.w086193 hV ha
  have h3 := P.w305260 hM hA h h1
  have h4 : a - algebraMap k F c - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by rw [map_sub]; ring
  rw [h4] at h3
  exact sub_eq_zero.mp (P.w493646 hC h3)

theorem w154774 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825) (c : k) :
    P.val (algebraMap k F c) = c :=
  P.v994837 hM hA hC hV (Or.inl (sub_self _))

theorem v854966 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825) {a b : F}
    (ha : P.v494659 0 a) (hb : P.v494659 0 b) : P.val (a + b) = P.val a + P.val b := by
  apply P.v994837 hM hA hC hV
  have h : a + b - algebraMap k F (P.val a + P.val b) =
      (a - algebraMap k F (P.val a)) + (b - algebraMap k F (P.val b)) := by rw [map_add]; ring
  rw [h]
  exact hA k F P 1 _ _ (P.w086193 hV ha) (P.w086193 hV hb)

theorem v939105 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825) {a b : F}
    (ha : P.v494659 0 a) (hb : P.v494659 0 b) : P.val (a * b) = P.val a * P.val b := by
  apply P.v994837 hM hA hC hV
  have h : a * b - algebraMap k F (P.val a * P.val b) =
      (a - algebraMap k F (P.val a)) * b + algebraMap k F (P.val a) * (b - algebraMap k F (P.val b)) := by
    rw [map_mul]; ring
  rw [h]
  refine hA k F P 1 _ _ ?_ ?_
  · simpa using P.w058150 hM (P.w086193 hV ha) hb
  · simpa using P.w058150 hM (P.w133803 hC (P.val a)) (P.w086193 hV hb)

end w877358

theorem v211053.w763942 (D E : v211053 k F) : (D + E).v957260 = D.v957260 + E.v957260 := by
  unfold v211053.v957260
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem v211053.w354840 (D : v211053 k F) : (-D).v957260 = -D.v957260 := by
  unfold v211053.v957260
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem v211053.w670036 (D E : v211053 k F) : (D - E).v957260 = D.v957260 - E.v957260 := by
  rw [sub_eq_add_neg, v211053.w763942, v211053.w354840, sub_eq_add_neg]

theorem v211053.w276862 (n : ℤ) (D : v211053 k F) : (n • D).v957260 = n * D.v957260 := by
  unfold v211053.v957260
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum]

theorem w916034 (hI : w312677) {D E : v211053 k F} (h : D ≤ E) : w169090 k D ≤ w169090 k E := by
  intro f hf
  rw [hI k F] at hf ⊢
  intro P
  exact P.w826404 (by have := h P; omega) (hf P)

theorem w990532 (hI : w312677) (hC : w620385) (c : k) : algebraMap k F c ∈ w169090 k 0 := by
  rw [hI k F]
  intro P
  simpa using P.w133803 hC c


theorem w877358.w906786 {P Q : w877358 k F} (h : P.R = Q.R) : P = Q := by
  obtain ⟨R, h1, h2⟩ := P
  obtain ⟨R', w860464, h2'⟩ := Q
  simp only at h
  subst h
  rfl

theorem v211053.w436091 (φ : w877358 k F → ℤ) (h : (Function.support φ).Finite) (P : w877358 k F) :
    v211053.v588356 φ P = φ P := by
  unfold v211053.v588356
  rw [dif_pos h]
  rfl

theorem v432712 (w512847 : w660009) {f : F} (hf : f ≠ 0) (P : w877358 k F) : v964276 k f P = P.v121985 f :=
  v211053.w436091 _ (w512847 k F f hf) P

end w439130.w902588
