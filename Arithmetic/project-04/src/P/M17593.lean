import P.M28273
import P.M39456

namespace E291425
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

section
variable {Φ : Type} [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι]
def w877358.norm (v : w877358 k Φ) (y : ι → Φ) : ι → Φ := v.w405995 ^ (-v.w723818 y) • y
def w877358.w929671 (v : w877358 k Φ) (y : ι → Φ) (A : MvPolynomial ι k) (n : ℤ) : Prop := v.w961495 (aeval (v.norm y) A) n
def w877358.w615998 (v : w877358 k Φ) (y : ι → Φ) (x : ι → k) : Prop :=
  x ≠ 0 ∧ ∃ c : Φ, ∀ i, v.w961495 (c * y i - algebraMap k Φ (x i)) 1

variable {v : w877358 k Φ} {y : ι → Φ} {A B : MvPolynomial ι k} {m n : ℤ}
theorem w877358.w219072 {c u : Φ} (hc : c ≠ 0) : v.w961495 (c * u) n ↔ v.w961495 u (n - v.v121985 c) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.v364476 (mul_ne_zero hc hu), v.v364476 hu, v.v232594 hc hu]; omega
theorem w877358.w410975 {i : ι} (h : ∀ j, v.w961495 (y j) n) (hi : ¬ v.w961495 (y i) (n + 1)) : v.w723818 y = n := by
  obtain ⟨j, h1, h2⟩ := v.w792584 (y := y) fun e => hi (by simp [e])
  have := (v.v364476 h1).1 (h j)
  have : ¬ n + 1 ≤ v.w723818 y := fun e => hi ((v.w403476 y i).mono e)
  omega
theorem w877358.w189633 (v : w877358 k Φ) (y : ι → Φ) (i : ι) : v.w961495 (v.norm y i) 0 :=
  (w877358.w219072 (zpow_ne_zero _ v.w366030)).2 (by simpa using v.w403476 y i)
omit [Fintype ι] in
theorem w877358.w871595 {x : ι → k} (h : ∀ i, v.w961495 (y i - algebraMap k Φ (x i)) 1) (A : MvPolynomial ι k) :
    v.w961495 (aeval y A - algebraMap k Φ (eval x A)) 1 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using hp.add hq
  | mul_X p i hp =>
    have h0 : v.w961495 (y i) 0 := by simpa using ((h i).mono zero_le_one).add (v.w133803 (x i))
    have h1 := ((hp.mul h0).mono (m := 1) (by norm_num)).add ((h i).smul (eval x p))
    convert h1 using 1
    simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]
    ring
omit [Fintype ι] in
theorem w316995 {x x' : ι → k} (hx : x ≠ 0)
    (h : ∀ A : MvPolynomial ι k, A.IsHomogeneous 1 → eval x A = 0 → eval x' A = 0) : ∃ c : k, x' = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨x' i / x i, funext fun j => ?_⟩
  have h1 := h (C (x i) * X j - C (x j) * X i) ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
    (by simp [mul_comm])
  simp only [map_sub, map_mul, eval_C, eval_X] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h1
omit [Fintype ι] in
theorem w440942 {L : Type} [CommRing L] [Algebra k L] (φ : Φ →ₐ[k] L) (y : ι → Φ) (A : MvPolynomial ι k) :
    φ (aeval y A) = aeval (fun i => φ (y i)) A := comp_aeval_apply y φ A
omit [Fintype ι] in
theorem w926953 (G : MvPolynomial ι k) (b : ι) {D : ℕ} (hD : G.totalDegree ≤ D) : ∃ A : MvPolynomial ι k,
    A.IsHomogeneous D ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : ι → L), y b = 1 → aeval y A = aeval y G :=
  ⟨∑ n ∈ Finset.range (G.totalDegree + 1), X b ^ (D - n) * homogeneousComponent n G,
    IsHomogeneous.sum _ _ _ fun n hn => by
      have := (isHomogeneous_X_pow (R := k) b (D - n)).mul (homogeneousComponent_isHomogeneous n G)
      rwa [Nat.sub_add_cancel (by have := Finset.mem_range.1 hn; omega)] at this, fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp [hy]⟩
omit [Fintype ι] in
theorem w258876 (y : ι → Φ) (A : MvPolynomial ι k) (h0 : A ≠ 0) (h : aeval y A = 0) :
    ∃ H, Prime H ∧ H ∣ A ∧ aeval y H = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ x hx => exact absurd h (hx.map _).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨p, hp, dvd_mul_right _ _, h⟩) fun h =>
      (ih ha h).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
theorem w877358.w921236 (v : w877358 k Φ) (y : ι → Φ) (A : MvPolynomial ι k) : v.w929671 y A 0 := w877358.w961495.aeval (v.w189633 y) A
theorem w877358.w929671.mono (h : v.w929671 y A n) (hm : m ≤ n) : v.w929671 y A m := w877358.w961495.mono h hm
theorem w877358.w929671.mul (hA : v.w929671 y A m) (hB : v.w929671 y B n) : v.w929671 y (A * B) (m + n) := by
  simpa only [w877358.w929671, map_mul] using w877358.w961495.mul hA hB
theorem w877358.w929671.v873494 (hA : v.w929671 y A n) (h : A ∣ B) : v.w929671 y B n := by
  obtain ⟨D, rfl⟩ := h
  simpa using hA.mul (v.w921236 y D)
theorem w877358.w929671.v058612 (h : v.w929671 y (A * B) (m + n)) (hA : ¬ v.w929671 y A (m + 1)) : v.w929671 y B n := by
  rw [w877358.w929671, map_mul] at h
  exact h.v058612 hA
theorem w877358.w929671.v587328 {r : ℕ} (h : v.w929671 y (A ^ r) 1) : v.w929671 y A 1 := by
  by_contra h0
  induction r with
  | zero => simp [w877358.w929671, w877358.w520643] at h
  | succ r ih => exact ih (w877358.w929671.v058612 (m := 0) (by rwa [← pow_succ', zero_add]) (by rwa [zero_add]))
theorem w877358.w454966 {r : ℕ} (hA : A.IsHomogeneous r) : v.w929671 y A n ↔ v.w961495 (aeval y A) (r * v.w723818 y + n) := by
  rw [w877358.w929671, w877358.norm, w399216 hA, w877358.w219072 (pow_ne_zero _ (zpow_ne_zero _ v.w366030)),
    show n - _ = r * v.w723818 y + n by simp; ring]
theorem w877358.w615998.w454966 {x : ι → k} (h : v.w615998 y x) {r : ℕ} (hA : A.IsHomogeneous r) :
    v.w929671 y A 1 ↔ eval x A = 0 := by
  obtain ⟨hx, c, hc⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ j, v.w961495 ((c • y) j) 0 := fun j => by simpa using ((hc j).mono zero_le_one).add (v.w133803 (x j))
  have h2 : ¬ v.w961495 ((c • y) i) (0 + 1) := fun h =>
    hi (v.w209885.1 (by simpa using w877358.w961495.v121055 (n := 1) h (hc i)))
  have h3 : c ≠ 0 := by rintro rfl; simp at h2
  have h4 : y ≠ 0 := by rintro rfl; simp at h2
  have h5 := (v.w951896 h4 h3).symm.trans (w877358.w410975 h1 h2)
  have w911673 := w877358.w871595 (y := c • y) hc A
  rw [w877358.w454966 hA, show r * v.w723818 y + 1 = 1 - v.v121985 (c ^ r) by rw [w877358.v182947]; linear_combination r * h5,
    ← w877358.w219072 (pow_ne_zero _ h3), ← w399216 hA, ← v.w209885]
  exact ⟨fun h => by simpa using h.v121055 w911673, fun h => by simpa using w911673.add h⟩
theorem w877358.w615998.v633342 {x x' : ι → k} (h : v.w615998 y x) (h' : v.w615998 y x') : ∃ c : k, x' = c • x := w316995 h.1 fun _ hA h0 => (h'.w454966 hA).1 ((h.w454966 hA).2 h0)
variable [IsAlgClosed k] [CharZero k] [w030724 k Φ]
theorem w877358.w898610 (v : w877358 k Φ) (hy : y ≠ 0) : ∃ x, v.w615998 y x := by
  choose x hx using fun i => v.w280025 (v.w189633 y i)
  refine ⟨x, ?_, _, hx⟩
  rintro rfl
  obtain ⟨i, h1, h2⟩ := v.w792584 hy
  have h3 := hx i
  rw [Pi.zero_apply, map_zero, sub_zero, w877358.norm, Pi.smul_apply, smul_eq_mul,
    w877358.w219072 (zpow_ne_zero _ v.w366030), v.v364476 h1, h2] at h3
  simp at h3
theorem w317366 (y : ι → Φ) : (Function.support fun v : w877358 k Φ => -v.w723818 y).Finite :=
  (w054421 y).subset fun _ w573381 => neg_ne_zero.1 w573381
theorem w988618 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (w877358 k Φ)) (n : w877358 k Φ → ℤ)
    (hS : ∀ v ∈ S, v.w929671 y A (n v)) : ∑ v ∈ S, n v ≤ r * ht k y := by
  classical
  have h1 : ∀ (v : w877358 k Φ) (m : ℤ), v.w929671 y A m → m ≤ v.v121985 (aeval y A) + r * -v.w723818 y := fun v m h => by
    linarith [(v.v364476 h0).1 ((w877358.w454966 hA).1 h)]
  have e1 := w833213 (k := k) (aeval y A)
  set T := S ∪ ((w113498 (k := k) (aeval y A)).toFinset ∪ (w317366 (k := k) y).toFinset) with hT
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v w573381 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 w573381)))] at e1
  rw [ht, finsum_eq_sum_of_support_subset (s := T) _ fun v w573381 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 w573381))), Finset.mul_sum]
  refine ((Finset.sum_le_sum fun v w573381 => h1 v _ (hS v w573381)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T) Finset.subset_union_left fun v _ _ => h1 v 0 (v.w921236 y A))).trans_eq ?_
  rw [Finset.sum_add_distrib, e1, zero_add]
theorem w411722 {N : ℕ} (f : v838904 k N) {y : Fin (N + 1) → Φ} (hy : y ≠ 0) (v : w877358 k Φ) :
    v.w723818 (f.v987712 y) = f.d * v.w723818 y := by
  obtain ⟨x, hx⟩ := v.w898610 hy
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (f.w721993 x h)
  exact w877358.w410975 (i := i) (fun j => ((w877358.w454966 (f.hom j)).1 (v.w921236 y _)).mono (add_zero _).ge)
    fun h => hi ((hx.w454966 (f.hom i)).1 ((w877358.w454966 (f.hom i)).2 h))
theorem w270762 {L : Type} [Field L] [Algebra k L] [w030724 k L] (φ : Φ →ₐ[k] L) (w : w877358 k L) (hy : y ≠ 0) :
    w.w723818 (fun i => φ (y i)) = v498322 φ w * (v163401 φ w).w723818 y := by
  obtain ⟨i, h1, h2⟩ := (v163401 φ w).w792584 hy
  refine w877358.w410975 (i := i) (fun j => (w369757 φ w _ _).2 (w877358.w403476 _ y j)) fun h => ?_
  rw [w.v364476 ((map_ne_zero φ).2 h1), w732177, h2] at h
  omega
theorem w644037 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (w877358 k Φ))
    (hS : ∀ v ∈ S, v.w929671 y A 1) : (S.card : ℤ) ≤ r * ht k y := by
  simpa using w988618 hA h0 S (fun _ => 1) hS
theorem w816066 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) : {v : w877358 k Φ | v.w929671 y A 1}.Finite := by
  by_contra h
  obtain ⟨S, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h ((r * ht k y).toNat + 1)
  have := w644037 hA h0 S fun v w573381 => h1 w573381
  omega
end

structure w300491 (k : Type) [Field k] (N : ℕ) : Type 1 where
  Φ : Type
  [field : Field Φ]
  [algebra : Algebra k Φ]
  [w482450 : w030724 k Φ]
  y : Fin (N + 1) → Φ
  b : Fin (N + 1)
  one : y b = 1
  gen : adjoin k (Set.range y) = ⊤

attribute [instance] w300491.field w300491.algebra w300491.w482450

theorem w300491.w312418 {N : ℕ} (P : w300491 k N) : P.y ≠ 0 := fun h => one_ne_zero (P.one.symm.trans (congrFun h _))
structure Over {N : ℕ} (f : v838904 k N) (P' P : w300491 k N) where
  φ : P.Φ →ₐ[k] P'.Φ
  c : P'.Φ
  eq : ∀ i, φ (P.y i) = c * f.v987712 P'.y i

variable [IsAlgClosed k] [CharZero k]

namespace Over
variable {N : ℕ} {f g : v838904 k N} {P'' P' P : w300491 k N}
def comp (o' : Over f P'' P') (o : Over g P' P) : Over (f.v115946 g) P'' P where
  φ := o'.φ.comp o.φ
  c := o'.φ o.c * o'.c ^ g.d
  eq := fun i => by
    have h : (fun j => o'.φ (P'.y j)) = o'.c • f.v987712 P''.y := funext o'.eq
    rw [AlgHom.comp_apply, o.eq, map_mul, v838904.v987712, w440942, h, w399216 (g.hom i), v838904.w755973, mul_assoc]
    rfl
variable (o : Over f P' P)
omit [IsAlgClosed k] [CharZero k] in
theorem w903961 : (fun i => o.φ (P.y i)) = o.c • f.v987712 P'.y := funext o.eq
omit [IsAlgClosed k] [CharZero k] in
theorem v164029 : o.c ≠ 0 := fun h => by simpa [P.one, h] using o.eq P.b
theorem w021444 {A : w704041 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : w877358 k P'.Φ) (n : ℤ) :
    w.w929671 P'.y (f.pull A) n ↔ w.w961495 (o.φ (aeval ((v163401 o.φ w).norm P.y) A)) n := by
  have h1 := w270762 o.φ w P.w312418
  rw [o.w903961, w.w951896 (f.w585018 P'.w312418) o.v164029, w411722 f P'.w312418] at h1
  rw [w877358.w454966 (f.w295335 hA), f.w506261, w877358.norm, w399216 hA, map_mul,
    w877358.w219072 ((map_ne_zero _).2 (pow_ne_zero _ (zpow_ne_zero _ (w877358.w366030 _)))), w440942, o.w903961,
    w399216 hA, w877358.w219072 (pow_ne_zero _ o.v164029), w732177]
  refine iff_of_eq (congrArg _ ?_)
  simp only [w877358.v182947, w877358.w674486, w877358.w732602, Nat.cast_mul]
  linear_combination r * h1
theorem w711638 : v857391 o.φ * ht k P.y = f.d * ht k P'.y := by
  rw [← w388556, o.w903961, w884450 _ o.v164029, ht, ht]
  simp only [w411722 f P'.w312418, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (f.d : ℤ)).map_finsum (w317366 P'.y)).symm
include o in
theorem w316870 {A : w704041 k N} {r : ℕ} (hA : A.IsHomogeneous r) :
    aeval P'.y (f.pull A) = 0 ↔ aeval P.y A = 0 := by
  rw [← map_eq_zero o.φ, w440942, o.w903961, w399216 hA, f.w506261,
    mul_eq_zero_iff_left (pow_ne_zero _ o.v164029)]
theorem w454966 {A : w704041 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : w877358 k P'.Φ) (n : ℤ) :
    w.w929671 P'.y (f.pull A) (v498322 o.φ w * n) ↔ (v163401 o.φ w).w929671 P.y A n := (o.w021444 hA w _).trans (w369757 _ _ _ _)
theorem w975983 {A : w704041 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : w877358 k P'.Φ) :
    w.w929671 P'.y (f.pull A) 1 ↔ (v163401 o.φ w).w929671 P.y A 1 := (o.w021444 hA w _).trans (w774954 _ _ _)
theorem v903378 {w : w877358 k P'.Φ} {x : Fin (N + 1) → k} (h : w.w615998 P'.y x) :
    (v163401 o.φ w).w615998 P.y (f.v987712 x) := by
  obtain ⟨z, hz⟩ := (v163401 o.φ w).w898610 P.w312418
  obtain ⟨c, hc⟩ := w316995 (x' := f.v987712 x) hz.1 fun A hA h0 => (f.w506261 x A).symm.trans
    ((h.w454966 (f.w295335 hA)).1 ((o.w975983 hA w).2 ((hz.w454966 hA).2 h0)))
  obtain ⟨-, a, ha⟩ := hz
  refine ⟨f.w585018 h.1, c • a, fun i => ?_⟩
  simpa [hc, Algebra.smul_def, mul_sub, mul_assoc] using (ha i).smul c
end Over

namespace w300491
theorem w499199 {N : ℕ} (P : w300491 k N) : ∃ i, Transcendental k (P.y i) := by
  by_contra h
  obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := P.Φ)
  have h1 : adjoin k (Set.range P.y) ≤ ⊥ := adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => by
    by_contra h2
    exact h ⟨i, E291425.v941678.2 fun c hc => h2 (IntermediateField.mem_bot.2 ⟨c, hc.symm⟩)⟩)
  rw [P.gen] at h1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (IntermediateField.mem_top (x := t)))
  exact E291425.v941678.1 ht c hc.symm
variable (P : w300491 k 2)
theorem w025819 {β : w704041 k 2} {e : ℕ} (he : ht k P.y = e) (hβ : w042895 β) (h : e < β.totalDegree) :
    ∃ (A : w704041 k 2) (r : ℕ), A.IsHomogeneous r ∧ aeval P.y A = 0 ∧ ¬ β ∣ A := by
  obtain ⟨v⟩ : Nonempty (w877358 k P.Φ) := by
    obtain ⟨i, hi⟩ := P.w499199
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := w084647 (k := k) (P.y i)
    rw [finsum_of_isEmpty] at h1
    exact (v625252 hi).ne (by exact_mod_cast h1)
  obtain ⟨A, a1, a2⟩ := w706308 hβ (β.totalDegree * e + 2)
  obtain ⟨c, c0, hc⟩ := w473078 (fun i => aeval (v.norm P.y) (A i)) {v}
    ((β.totalDegree * e + 2 + β.totalDegree) * e + 1) (fun w hw i => by
      rw [Finset.mem_singleton.1 hw]; exact v.w921236 _ _) (by
      rw [Finset.card_singleton, Fintype.card_fin]
      have := Nat.mul_le_mul_right (β.totalDegree * e + 2) (show e + 1 ≤ _ from h)
      linarith)
  have hA := IsHomogeneous.sum Finset.univ (fun i => c i • A i) _ fun i _ =>
    (homogeneousSubmodule _ k _).smul_mem (c i) (a1 i)
  refine ⟨_, _, hA, by_contra fun h0 => ?_, fun h => c0 (a2 c h)⟩
  have h1 := w988618 hA h0 {v} (fun _ => ((β.totalDegree * e + 2 + β.totalDegree) * e + 1 : ℕ)) fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    simpa only [w877358.w929671, map_sum, map_smul] using hc v (Finset.mem_singleton_self v)
  rw [Finset.sum_singleton, he] at h1
  push_cast at h1
  linarith
theorem w246620 {H : w704041 k 2} (hH : w042895 H) (h0 : aeval P.y H = 0) : ht k P.y ≤ H.totalDegree := by
  classical
  obtain ⟨c, -, hc⟩ := w355744 (k := k) P.y P.one
  have hT : (∑ i, C (c i) * X i : w704041 k 2).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have eT : aeval P.y (∑ i, C (c i) * X i : w704041 k 2) = ∑ i, c i • P.y i := by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : w704041 k 2) = T at hT eT
  generalize ∑ i, c i • P.y i = t at hc eT
  rw [← hc, Nat.cast_le]
  by_contra hlt
  have ht : Transcendental k t := E291425.v941678.2 fun a ha => by
    have h1 := w084647 (k := k) t
    conv_lhs at h1 => simp [ha]
    omega
  obtain ⟨ω, -, hω⟩ := w861533 ht
  have h1 : ∀ j, ∃ a b : w704041 k 2, aeval P.y b ≠ 0 ∧ aeval P.y a = ω j * aeval P.y b := fun j => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff k P.y (ω j)).1 (P.gen ▸ IntermediateField.mem_top)
    by_cases hb : aeval P.y b = 0
    · exact ⟨0, 1, by simp, by simp [h, hb]⟩
    · exact ⟨a, b, hb, by rw [h, div_mul_cancel₀ _ hb]⟩
  choose a b w277002 hab using h1
  choose A a1 a2 using fun j => w926953 (a j * ∏ l ∈ Finset.univ.erase j, b l) P.b
    (Finset.le_sup (f := fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) (Finset.mem_univ j))
  generalize Finset.univ.sup (fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) = D at a1
  have eA : ∀ j, aeval P.y (A j) = ω j * ∏ l, aeval P.y (b l) := fun j => by
    rw [a2 j _ _ P.one, map_mul, hab, map_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun l => aeval P.y (b l)) (Finset.mem_univ j)]
  obtain ⟨n, hn⟩ : ∃ n, n = H.totalDegree * (D + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨z, z0, U, hU⟩ := w686482 hH (n + D)
    (fun p : Fin n × Fin (v957260 k t) => T ^ (p.1 : ℕ) * X P.b ^ (n - p.1) * A p.2) (fun p => by
      have := ((hT.pow p.1).mul (isHomogeneous_X_pow P.b (n - p.1))).mul (a1 p.2)
      rwa [one_mul, Nat.add_sub_cancel' p.1.2.le] at this) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := Nat.mul_le_mul_left n (show H.totalDegree + 1 ≤ v957260 k t by omega)
      linarith)
  have h2 := congrArg (aeval P.y) hU
  simp only [map_sum, map_smul, map_mul, map_pow, aeval_X, P.one, one_pow, mul_one, eT, eA, h0, zero_mul] at h2
  refine z0 (funext (Fintype.linearIndependent_iff.1 (hω.comp (Prod.map (Fin.val : Fin n → ℕ) id)
    (Fin.val_injective.prodMap Function.injective_id)) z (mul_right_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => w277002 l) ?_)))
  rw [Finset.sum_mul, zero_mul, ← h2]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_assoc]
theorem w293207 : ∃ H : w704041 k 2, w042895 H ∧ Prime H ∧ (H.totalDegree : ℤ) = ht k P.y ∧
    ∀ (A : w704041 k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (w552000 (k := k) P.y)
  obtain ⟨w747348, w583709⟩ := w042895.w647353 (isHomogeneous_X_pow (R := k) (0 : Fin 3) (e + 1))
    (pow_ne_zero _ (X_ne_zero _))
  obtain ⟨A, r, a1, a2, a3⟩ := P.w025819 he w747348 (by omega)
  have a0 : A ≠ 0 := fun h => a3 (h ▸ dvd_zero _)
  obtain ⟨H, h1, h2, h3⟩ := w258876 P.y A a0 a2
  have hH := (w042895.w647353 a1 a0).1.v873494 h2
  have key : ∀ (A : w704041 k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := fun A r hA =>
    ⟨fun h => by_contra fun hn => by
      obtain ⟨j, hj⟩ := P.w499199
      obtain ⟨ρ, U, V, g1, g2⟩ := elim hH (w042895.w647353 hA fun h => hn (h ▸ dvd_zero _)).1
        (h1.irreducible.isRelPrime_iff_not_dvd.2 hn) P.b j fun e => hj (by rw [← e, P.one]; exact isAlgebraic_one)
      exact hj ⟨ρ, g1, by rw [g2 _ P.y P.one, h3, h]; simp⟩, by rintro ⟨D, rfl⟩; simp [h3]⟩
  refine ⟨H, hH, h1, le_antisymm ?_ (P.w246620 hH h3), key⟩
  by_contra hlt
  obtain ⟨A, r, a1, a2, a3⟩ := P.w025819 he hH (by omega)
  exact a3 ((key A r a1).1 a2)
def H : w704041 k 2 := P.w293207.choose
def e : ℕ := P.H.totalDegree
theorem w425752 : w042895 P.H := P.w293207.choose_spec.1
theorem w891689 : Prime P.H := P.w293207.choose_spec.2.1
theorem w314360 : (P.e : ℤ) = ht k P.y := P.w293207.choose_spec.2.2.1
theorem w316870 {A : w704041 k 2} {r : ℕ} (hA : A.IsHomogeneous r) : aeval P.y A = 0 ↔ P.H ∣ A :=
  P.w293207.choose_spec.2.2.2 A r hA
theorem w126749 : 0 < P.e := Nat.pos_of_ne_zero fun h => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 h
  have h2 := P.w891689
  rw [h1] at h2
  exact h2.not_unit ((isUnit_iff_ne_zero.2 fun h0 => h2.ne_zero (by rw [h0, map_zero])).map C)
theorem w765690 {A : w704041 k 2} (hA : w042895 A) (h : A.totalDegree < P.e) : aeval P.y A ≠ 0 := fun h0 =>
  h.not_ge (totalDegree_le_of_dvd_of_isDomain ((P.w316870 hA.2).1 h0) hA.1)
theorem w718779 {x : Fin 3 → k} (hx : x ≠ 0) (h : eval x P.H = 0) : ∃ v : w877358 k P.Φ, v.w615998 P.y x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  have hz : ∀ (A : w704041 k 2) (r : ℕ), A.IsHomogeneous r → aeval P.y A = 0 → aeval x A = 0 := fun A r hA h0 => by
    obtain ⟨D, rfl⟩ := (P.w316870 hA).1 h0
    rw [map_mul, show aeval x P.H = 0 from h, zero_mul]
  have hy : P.y i ≠ 0 := fun h0 => hi (by simpa using hz (X i) 1 (isHomogeneous_X k i) (by simpa using h0))
  obtain ⟨v, w573381⟩ := w403828 ((P.y i)⁻¹ • P.y) ((x i)⁻¹ • x) (by
    by_contra hc
    have h1 : ∀ j, IsAlgebraic k ((P.y i)⁻¹ * P.y j) := fun j => by_contra fun h => hc ⟨j, h⟩
    obtain ⟨j, hj⟩ := P.w499199
    have h2 := (h1 P.b).inv.mul (h1 j)
    rw [P.one, mul_one, inv_inv, mul_inv_cancel_left₀ hy] at h2
    exact hj h2) fun G hG => by
      obtain ⟨A, a1, a2⟩ := w926953 G i le_rfl
      rw [← a2 _ _ (inv_mul_cancel₀ hy), w399216 a1, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hy))] at hG
      exact (a2 k ((x i)⁻¹ • x) (inv_mul_cancel₀ hi)).symm.trans (by rw [w399216 a1, hz A _ a1 hG, mul_zero])
  refine ⟨v, hx, x i • (P.y i)⁻¹, fun j => ?_⟩
  have h1 := (w573381 j).smul (x i)
  rwa [smul_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← smul_mul_assoc,
    Algebra.smul_def (x i) (algebraMap _ _ _), ← map_mul, mul_inv_cancel_left₀ hi] at h1
end w300491

namespace Over
variable {f : v838904 k 2} {P' P : w300491 k 2} (o : Over f P' P)
include o
theorem w373664 : P'.H ∣ f.pull P.H := (P'.w316870 (f.w295335 P.w425752.2)).1
  ((o.w316870 P.w425752.2).2 ((P.w316870 P.w425752.2).2 dvd_rfl))
theorem w174030 : P'.e ≤ f.d * P.e := (totalDegree_le_of_dvd_of_isDomain o.w373664 (f.w047498 P.w425752).1.1).trans_eq (f.w047498 P.w425752).2
theorem w965123 : v857391 o.φ * P.e = f.d * P'.e := by
  have h := o.w711638
  rw [← P.w314360, ← P'.w314360] at h
  exact_mod_cast h
theorem w768924 : v857391 o.φ ≤ f.d ^ 2 := Nat.le_of_mul_le_mul_right
  (o.w965123.trans_le ((Nat.mul_le_mul_left _ o.w174030).trans_eq (by ring))) P.w126749
end Over

end
end E291425
