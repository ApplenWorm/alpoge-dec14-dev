import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial
open scoped NNReal Classical

section w877233

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

def w011385 (n : ℕ) (y : K) : v211053 L K :=
  v211053.v588356 fun P : w877358 L K => -((n : ℤ) * min 0 (P.v121985 y))

theorem w252580 (hC : w325526) {y : K} (hy : y ≠ 0) (n : ℕ) (P : w877358 L K) :
    w011385 n y P = -((n : ℤ) * min 0 (P.v121985 y)) := by
  unfold w011385
  refine v211053.w436091 _ ((hC.w907986 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem w786487 (hC : w325526) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ w169090 L (w011385 n y) ↔ ∀ P : w877358 L K, P.v494659 ((n : ℤ) * min 0 (P.v121985 y)) q := by
  rw [hC.w335429 L K]
  simp only [w252580 hC hy, neg_neg]

theorem w323632 (hC : w325526) {y : K} (hy : y ≠ 0) :
    (v964276 L y).support ⊆ (hC.w907986 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, v432712 hC.w907986 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem w387590 (hC : w325526) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (w011385 n y : v211053 L K).v957260 = n * (v964276 L y).w438562 := by
  have hE : (w011385 n y : v211053 L K).support ⊆ (hC.w907986 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, w252580 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold v211053.v957260 v211053.w438562
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (w323632 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [w252580 hC hy, v432712 hC.w907986 hy]
  rcases le_total (P.v121985 y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem w146386 (hC : w325526) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : w877358 L K, Q.v121985 y < 0 ∧ 1 ≤ (v964276 L y).w438562 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := w735181 hC hy
  have hQ' : Q.v121985 y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold v211053.w438562
  rw [Finsupp.sum_of_support_subset _ (w323632 hC hy0) _ (fun _ _ => by simp)]
  have w692474 : Q ∈ (hC.w907986 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(v964276 L y Q)) := by
        rw [v432712 hC.w907986 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(v964276 L y P))) (fun P _ => le_max_left _ _) w692474

theorem w866567 (hC : w325526) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (w877358 L K)) (hT : ∀ P ∈ T, P.v494659 0 y) (h : w877358 L K → K) (hh : ∀ P : w877358 L K, P.v494659 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.v494659 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : w877358 L K, P.v494659 ((n : ℤ) * min 0 (P.v121985 y)) f := by
  obtain ⟨Q, hQ, -⟩ := w146386 hC hy
  have w869645 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.w803016 L K T Q h (fun _ => 1) w869645
  refine ⟨f, (-(Q.v121985 f)).toNat, hf1, fun n hn P => ?_⟩
  have w159613 : (n : ℤ) * min 0 (P.v121985 y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.v121985 y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.v121985 y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.v121985 f)).toNat ≤ n := hn
      omega
  · by_cases w790002 : P ∈ T
    · have h1 : P.v494659 1 (f - h P) := hf1 P w790002
      have h2 : P.v494659 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.w252861 L K P 0 _ _ (P.w826404 (by norm_num) h1) (hh P)
      exact P.w826404 w159613 h2
    · exact P.w826404 w159613 (hf2 P w790002 hPQ)

theorem w092002 (hC : w325526) (P : w877358 L K) {a a' : K} (ha : P.v494659 0 a) (ha' : P.v494659 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ha ha'

theorem w176821 (hC : w325526) (P : w877358 L K) {a : K} (ha : P.v494659 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.w133803 hC.w041664 c) ha,
    P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]

end w877233

theorem w245742 : w928272 := by
  intro hC L _ S y B π hy hB
  have hy0 : ∀ i, y i ≠ 0 := fun i => by simpa using hy i 0
  have hreg : ∀ γ ∈ B ∪ B.image π, γ.2.v494659 0 (y γ.1) := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hB γ h).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
      exact (hB β hβ).2.1
  have w670156 : ∀ (β : S.w931005) (i : S.ι), ∃ f : S.K i, ∃ m : ℕ,
      (∀ P ∈ (B ∪ B.image π).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.v494659 1 (f - algebraMap L (S.K i) (if (⟨i, P⟩ : S.w931005) = β then 1 else 0))) ∧
      ∀ n ≥ m, ∀ P : w877358 L (S.K i), P.v494659 ((n : ℤ) * min 0 (P.v121985 (y i))) f := by
    intro β i
    exact w866567 hC (hy i) _ (fun P hP => hreg ⟨i, P⟩ (Finset.mem_preimage.1 hP)) _
      (fun P => P.w133803 hC.w041664 _)
  choose f m hf1 hf2 using w670156
  refine ⟨∑ β ∈ B, ∑ i, m β i + ∑ i, 2 * w236986 L (S.K i), fun n hn => ?_⟩
  have hmn : ∀ β ∈ B, ∀ i, m β i ≤ n := fun β hβ i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun j => m β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun β => ∑ j, m β j) (fun _ _ => Nat.zero_le _) hβ))
      (le_trans (Nat.le_add_right _ _) hn)
  haveI hfin : ∀ i, FiniteDimensional L (w169090 L (w011385 n (y i))) := fun i => hC.w581873 L (S.K i) _
  set W : Submodule L (∀ i, S.K i) := Submodule.pi Set.univ fun i => w169090 L (w011385 n (y i)) with hW
  have w939007 : ∀ q, q ∈ W ↔ ∀ β : S.w931005, β.2.v494659 ((n : ℤ) * min 0 (β.2.v121985 (y β.1))) (q β.1) := by
    intro q
    rw [hW, Submodule.mem_pi]
    constructor
    · intro h β
      exact (w786487 hC (hy0 β.1) n (q β.1)).1 (h β.1 (Set.mem_univ _)) β.2
    · intro h i _
      exact (w786487 hC (hy0 i) n (q i)).2 fun P => h ⟨i, P⟩
  have w407918 : ∀ q ∈ W, ∀ γ ∈ B ∪ B.image π, γ.2.v494659 0 (q γ.1) := by
    intro q hq γ hγ
    have h1 := (w939007 q).1 hq γ
    rcases hreg γ hγ with h0 | h0
    · exact absurd h0 (hy0 _)
    · rwa [min_eq_left h0, mul_zero] at h1
  have hB1 : ∀ β ∈ B, β ∈ B ∪ B.image π := fun β h => Finset.mem_union_left _ h
  have w347809 : ∀ β ∈ B, π β ∈ B ∪ B.image π := fun β h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem π h)
  let e : W ≃ₗ[L] (∀ i, w169090 L (w011385 n (y i))) :=
    { toFun := fun w i => ⟨w.1 i, (Submodule.mem_pi.1 w.2) i (Set.mem_univ _)⟩
      invFun := fun u => ⟨fun i => (u i).1, Submodule.mem_pi.2 fun i _ => (u i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional L W := LinearEquiv.finiteDimensional e.symm
  let φ : W →ₗ[L] (B → L) :=
    { toFun := fun w β => β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1)
      map_add' := by
        intro w w'
        funext β
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [w092002 hC _ (w407918 _ w.2 _ (hB1 _ β.2)) (w407918 _ w'.2 _ (hB1 _ β.2)),
          w092002 hC _ (w407918 _ w.2 _ (w347809 _ β.2)) (w407918 _ w'.2 _ (w347809 _ β.2))]
        ring
      map_smul' := by
        intro c w
        funext β
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [w176821 hC _ (w407918 _ w.2 _ (hB1 _ β.2)),
          w176821 hC _ (w407918 _ w.2 _ (w347809 _ β.2))]
        ring }
  have hφ : ∀ w β, φ w β = β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1) := fun _ _ => rfl
  have hwB : ∀ β : B, (fun i => f β.1 i) ∈ W := fun β =>
    (w939007 _).2 fun γ => hf2 β.1 γ.1 n (hmn β.1 β.2 γ.1) γ.2
  have w107972 : ∀ (β : S.w931005) (γ : S.w931005), γ ∈ B ∪ B.image π →
      γ.2.val (f β γ.1) = if γ = β then 1 else 0 := by
    intro β γ hγ
    refine γ.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ?_
    exact hf1 β γ.1 γ.2 (Finset.mem_preimage.2 hγ)
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨∑ β : B, t β • ⟨fun i => f β.1 i, hwB β⟩, ?_⟩
    rw [map_sum]
    funext β'
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single β']
    · rw [w107972 β'.1 β'.1 (hB1 _ β'.2), w107972 β'.1 (π β'.1) (w347809 _ β'.2), if_pos rfl,
        if_neg (fun (h : π β'.1 = β'.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β'.2))]
      ring
    · intro β _ w713276
      rw [w107972 β.1 β'.1 (hB1 _ β'.2), w107972 β.1 (π β'.1) (w347809 _ β'.2),
        if_neg (fun h => w713276 (Subtype.ext h).symm),
        if_neg (fun (h : π β'.1 = β.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β.2))]
      ring
    · intro h
      exact absurd (Finset.mem_univ β') h
  have w257914 : ∀ i, (finrank L (w169090 L (w011385 n (y i))) : ℤ) =
      n * (v964276 L (y i)).w438562 + 1 - w236986 L (S.K i) := by
    intro i
    obtain ⟨_, _, hd⟩ := w146386 hC (hy i)
    have hg : 2 * w236986 L (S.K i) ≤ n :=
      le_trans (Finset.single_le_sum (f := fun j => 2 * w236986 L (S.K j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) hn)
    have hg' : (2 * w236986 L (S.K i) : ℤ) ≤ n := by exact_mod_cast hg
    have w143865 : (0 : ℤ) ≤ n := by positivity
    rw [hC.w556807 L (S.K i) _ (by rw [w387590 hC (hy0 i)]; nlinarith), w387590 hC (hy0 i)]
  have hsum : (finrank L W : ℤ) =
      n * ∑ i, (v964276 L (y i)).w438562 + S.n - ∑ i, (w236986 L (S.K i) : ℤ) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [w257914]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [w753444.n]
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  · intro q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(w939007 _).1 w.2, fun β hβ => ?_⟩
      have h := congrFun (LinearMap.mem_ker.1 hw) ⟨β, hβ⟩
      rw [hφ] at h
      exact sub_eq_zero.1 h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q, (w939007 q).2 h1⟩, LinearMap.mem_ker.2 (funext fun β => ?_), rfl⟩
      rw [hφ]
      exact sub_eq_zero.2 (h2 β.1 β.2)
  · have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    rw [Submodule.finrank_map_subtype_eq]
    have h := congrArg (Nat.cast : ℕ → ℤ) hrn
    push_cast at h ⊢
    linarith

end w439130.w902588.w984841
