import P.M02216

set_option autoImplicit false
noncomputable section
namespace w299695.U.w476069
open Submodule Module Finset

variable {K : Type} [Field K] [Algebra K ℂ]

def w486039 (K : Type) [Field K] [Algebra K ℂ] (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(span K (insert 1 S) ^ n) ∧ finrank K ↥(span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

theorem w708284 (A : Submodule K ℂ) {B C : Submodule K ℂ} (h : B ≤ C) : A * B ≤ A * C :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_mul ha (h hb)

theorem v480059 {U B Y : Submodule K ℂ} (h : U * Y ≤ B * Y) (n : ℕ) : U ^ n * Y ≤ B ^ n * Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
    refine (w708284 _ h).trans ?_
    rw [mul_left_comm]
    exact w708284 _ ih

theorem v459462 {ι : Type} (A : Submodule K ℂ) (s : Finset ι) {f : ι → ℂ} {d : ι → ℕ} (h : ∀ i ∈ s, f i ∈ A ^ d i) :
    ∏ i ∈ s, f i ∈ A ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, pow_zero]; exact Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, pow_add]
    exact mul_mem_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem w375114 {U W : Submodule K ℂ} {b : ℂ} (w277002 : b ≠ 0) (h : ∀ x ∈ U, b * x ∈ W) (hW : Module.Finite K W) {n : ℕ}
    (hn : finrank K W ≤ n) : Module.Finite K U ∧ finrank K U ≤ n := by
  have inj : Function.Injective ((LinearMap.mulLeft K b).restrict (p := U) (q := W) h) := fun x y e =>
    Subtype.ext (mul_left_cancel₀ w277002 (congrArg Subtype.val e))
  exact ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans hn⟩

theorem one_mem' (S : Set ℂ) : (1 : ℂ) ∈ span K (insert 1 S) := subset_span (Set.mem_insert _ _)

theorem w671133 (S : Set ℂ) {a b : ℕ} (h : a ≤ b) : span K (insert 1 S) ^ a ≤ span K (insert 1 S) ^ b :=
  pow_le_pow_right' (Submodule.one_le.2 (one_mem' S)) h

theorem v324096 {S S' : Set ℂ} (h : S' ⊆ S) (n : ℕ) : span K (insert 1 S') ^ n ≤ span K (insert 1 S) ^ n :=
  pow_le_pow_left' (span_mono (Set.insert_subset_insert h)) n

theorem w954770 {S : Set ℂ} {c r : ℕ} (h : w486039 K S c r) {ι : Type} [Fintype ι] (y : ι → ℂ) (e n : ℕ) :
    Module.Finite K ↥(span K (insert 1 S) ^ ((e + 1) * n) * span K (Set.range y)) ∧
      finrank K ↥(span K (insert 1 S) ^ ((e + 1) * n) * span K (Set.range y)) ≤
        c * Fintype.card ι * (e + 1) ^ r * (n + 1) ^ r := by
  obtain ⟨h1, h2⟩ := h ((e + 1) * n)
  generalize span K (insert 1 S) ^ ((e + 1) * n) = A at h1 h2 ⊢
  let φ : (ι → A) →ₗ[K] ℂ := ∑ i, LinearMap.mulRight K (y i) ∘ₗ A.subtype ∘ₗ LinearMap.proj i
  have le : A * span K (Set.range y) ≤ LinearMap.range φ := Submodule.mul_le.2 fun a ha b hb => by
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hb
    exact ⟨fun i => t i • ⟨a, ha⟩, by simp [φ, LinearMap.sum_apply, Finset.mul_sum]⟩
  refine w375114 one_ne_zero (fun x hx => by rw [one_mul]; exact le hx) inferInstance
    ((LinearMap.finrank_range_le φ).trans ?_)
  rw [Module.finrank_pi_fintype, sum_const, smul_eq_mul, card_univ, mul_assoc (c * _), ← mul_pow, mul_comm c, mul_assoc]
  exact Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)))

def v454453 (T : Finset ℂ) (a : T → ℕ) : ℂ := ∏ y : T, (y : ℂ) ^ a y

open Classical in
theorem w157984 (T : Finset ℂ) (a : T → ℕ) (y : T) (k : ℕ) : v454453 T (Pi.single y k + a) = (y : ℂ) ^ k * v454453 T a := by
  simp only [v454453, Pi.add_apply, pow_add, prod_mul_distrib]
  rw [prod_eq_single y (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]

open Classical in
theorem v263154 (T : Finset ℂ) (a : T → ℕ) (y : T) (k : ℕ) : ∑ z, (Pi.single y k + a : T → ℕ) z = k + ∑ z, a z := by
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true]

theorem w002571 (T : Finset ℂ) (n : ℕ) :
    span K (insert 1 (T : Set ℂ)) ^ n ≤ span K {x | ∃ a, ∑ y, a y ≤ n ∧ x = v454453 T a} := by
  classical
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.2 (subset_span ⟨0, by simp, by simp [v454453]⟩)
  | succ n ih =>
    rw [pow_succ']
    refine (w708284 _ ih).trans ?_
    rw [span_mul_span]
    refine span_mono ?_
    rintro _ ⟨y, rfl | hy, _, ⟨a, ha, rfl⟩, rfl⟩
    · exact ⟨a, by omega, one_mul _⟩
    · exact ⟨Pi.single ⟨y, hy⟩ 1 + a, by rw [v263154]; omega, by rw [w157984, pow_one]⟩

theorem w583846 (T : Finset ℂ) {k : ℕ} {a : T → ℕ} (h : ∀ y, a y < k) :
    v454453 T a ∈ span K (Set.range fun a : T → Fin k => v454453 T fun y => a y) := subset_span ⟨fun y => ⟨a y, h y⟩, rfl⟩

theorem v456095 (T : Finset ℂ) {r : ℕ} (h : T.card ≤ r) : w486039 K T 1 r := fun n => by
  classical
  refine w375114 one_ne_zero (W := span K (Set.range fun a : T → Fin (n + 1) => v454453 T fun y => a y)) (fun x hx => ?_)
    (Module.Finite.iff_fg.2 (fg_span (Set.finite_range _))) ((finrank_range_le_card _).trans ?_)
  · rw [one_mul]
    refine span_le.2 ?_ (w002571 T n hx)
    rintro _ ⟨a, ha, rfl⟩
    exact w583846 T fun y => Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans ha)
  · simpa using Nat.pow_le_pow_right (Nat.succ_pos n) h

theorem v121055 {S S' : Set ℂ} {c r : ℕ} (h : w486039 K S c r) (hS : S' ⊆ S) : w486039 K S' c r := fun n =>
  w375114 one_ne_zero (fun x hx => by rw [one_mul]; exact v324096 hS n hx) (h n).1 (h n).2

theorem w824927 {S : Set ℂ} {c r e : ℕ} (h : w486039 K S c r) {y : ℂ} {P : Polynomial ℂ} (P0 : P ≠ 0) (w047994 : P.natDegree ≤ e)
    (w260135 : P.eval y = 0) (w645496 : ∀ k, P.coeff k ∈ span K (insert 1 S) ^ e) : w486039 K (insert y S) (c * (e + 1) ^ (r + 1)) r := by
  intro n
  set A := span K (insert 1 S) with hA
  set Y := span K (Set.range fun i : Fin P.natDegree => y ^ (i : ℕ)) with hY
  have hy : ∀ i < P.natDegree, y ^ i ∈ Y := fun i hi => subset_span ⟨⟨i, hi⟩, rfl⟩
  have d0 : 0 < P.natDegree := Polynomial.natDegree_pos_of_eval₂_root P0 (RingHom.id ℂ) w260135 fun _ h => h
  have w239012 : ∀ k, P.coeff k ∈ A ^ (e + 1) := fun k => w671133 S (Nat.le_succ e) (w645496 k)
  have l1 : span K {P.leadingCoeff} * span K (insert 1 (insert y S)) * Y ≤ A ^ (e + 1) * Y := by
    rw [span_mul_span, hY, span_mul_span, span_le, ← hY]
    rintro _ ⟨_, ⟨_, rfl, z, hz, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    rw [Set.insert_comm] at hz
    rcases hz with rfl | hz
    · show _ * z * z ^ (i : ℕ) ∈ _
      rw [mul_assoc, ← pow_succ']
      rcases (Nat.succ_le_of_lt i.2).lt_or_eq with hi | hi
      · exact mul_mem_mul (w239012 _) (hy _ hi)
      · rw [Polynomial.eval_eq_sum_range, sum_range_succ, add_eq_zero_iff_neg_eq] at w260135
        rw [show (i : ℕ) + 1 = P.natDegree from hi, Polynomial.leadingCoeff, ← w260135]
        exact neg_mem (sum_mem fun k hk => mul_mem_mul (w239012 _) (hy _ (Finset.mem_range.1 hk)))
    · exact mul_mem_mul (by rw [pow_succ]; exact mul_mem_mul (w645496 _) (subset_span hz)) (hy _ i.2)
  have w079641 := v480059 l1 n
  rw [← pow_mul] at w079641
  obtain ⟨f1, f2⟩ := w954770 h (fun i : Fin P.natDegree => y ^ (i : ℕ)) e n
  refine w375114 (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.2 P0)) (fun x hx => w079641 ?_) f1 (f2.trans ?_)
  · rw [← mul_one (_ * x), mul_pow]
    exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) n) hx) (pow_zero y ▸ hy 0 d0)
  · rw [Fintype.card_fin, pow_succ', ← mul_assoc]
    gcongr
    omega

theorem v784864 {S : Set ℂ} {c r e : ℕ} (h : w486039 K S c r) (T : Finset ℂ) (hT : ∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧
    P.natDegree ≤ e ∧ P.eval y = 0 ∧ ∀ k, P.coeff k ∈ span K (insert 1 S) ^ e) :
    w486039 K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert y T hy ih =>
    obtain ⟨P, P0, w047994, w260135, w645496⟩ := hT y (mem_insert_self _ _)
    rw [coe_insert, Set.union_insert, card_insert_of_notMem hy, pow_succ _ T.card, ← mul_assoc]
    exact w824927 (ih fun z hz => hT z (mem_insert_of_mem hz)) P0 w047994 w260135 fun k => v324096 Set.subset_union_left e (w645496 k)

theorem w489787 {S : Set ℂ} {c r e : ℕ} (h : w486039 K S c r) (T : Finset ℂ)
    (hT : ∀ y ∈ T, y ^ 4 ∈ span K (insert 1 S) ^ e * span K (T : Set ℂ)) :
    w486039 K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r := fun n => by
  classical
  set A := span K (insert 1 S) with hA
  set Y := span K (Set.range fun a : T → Fin 4 => v454453 T fun y => a y) with hY
  have low : ∀ k (a : T → ℕ), (∀ y, a y < 4) → v454453 T a ∈ A ^ k * Y := fun k a ha =>
    one_mul (v454453 T a) ▸ mul_mem_mul (one_pow (M := ℂ) k ▸ pow_mem_pow _ (one_mem' S) k) (w583846 T ha)
  have l1 : ∀ k (a : T → ℕ), ∑ y, a y ≤ k → v454453 T a ∈ A ^ (e * k) * Y := fun k => by
    induction k with
    | zero => exact fun a ha => low _ a fun y =>
        ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans ha).trans_lt (by norm_num)
    | succ k ih =>
      intro a ha
      by_cases h4 : ∀ y, a y < 4
      · exact low _ a h4
      push Not at h4
      obtain ⟨y, hy⟩ := h4
      obtain ⟨a', rfl⟩ : ∃ a' : T → ℕ, a = Pi.single y 4 + a' := ⟨a - Pi.single y 4, funext fun z => by
        by_cases hz : z = y
        · subst hz; simp; omega
        · simp [hz]⟩
      have l : span K (T : Set ℂ) * span K {v454453 T a'} ≤ A ^ (e * k) * Y := by
        rw [span_mul_span, span_le]
        rintro _ ⟨z, hz, _, rfl, rfl⟩
        have := ih (Pi.single ⟨z, hz⟩ 1 + a') (by rw [v263154] at ha ⊢; omega)
        rwa [w157984, pow_one] at this
      rw [w157984, mul_add, mul_one, add_comm, pow_add, mul_assoc]
      refine w708284 _ l ?_
      rw [← mul_assoc]
      exact mul_mem_mul (hT y y.2) (mem_span_singleton_self _)
  have w079641 : span K (insert 1 (S ∪ T)) ≤ A * span K (insert 1 (T : Set ℂ)) := span_le.2 (by
    rintro z (rfl | hz | hz)
    · simpa only [one_mul, SetLike.mem_coe, hA] using mul_mem_mul (one_mem' (K := K) S) (one_mem' (K := K) T)
    · simpa only [mul_one, SetLike.mem_coe, hA] using mul_mem_mul (subset_span (R := K) (Set.mem_insert_of_mem 1 hz)) (one_mem' (K := K) T)
    · simpa only [one_mul, SetLike.mem_coe, hA] using mul_mem_mul (one_mem' (K := K) S) (subset_span (R := K) (Set.mem_insert_of_mem 1 hz)))
  obtain ⟨f1, f2⟩ := w954770 h (fun a : T → Fin 4 => v454453 T fun y => a y) e n
  refine w375114 one_ne_zero (fun x hx => ?_) f1 (by simpa using f2)
  have w166225 : span K (insert 1 (T : Set ℂ)) ^ n ≤ A ^ (e * n) * Y := (w002571 T n).trans (span_le.2 (by
    rintro _ ⟨a, ha, rfl⟩; exact l1 n a ha))
  rw [one_mul, add_mul, one_mul, add_comm, pow_add, mul_assoc]
  refine w708284 _ w166225 ?_
  rw [← mul_pow]
  exact pow_le_pow_left' w079641 n hx

theorem w152799 {S : Set ℂ} {c r e L : ℕ} (h : w486039 K S c r) (hL : L = c * ((r + 1) * e + 1) ^ r) {σ : Type} [Fintype σ]
    (y : σ → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) (ν : (Fin (r + 1) → Fin (L + 1)) → σ → ℕ)
    (inj : Function.Injective ν) (w942729 : ∀ a, ∑ i, ν a i ≤ (r + 1) * L) : ∃ g : _ → K,
      ∑ b, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ν b)) (g b) ≠ 0 ∧
      MvPolynomial.aeval y (∑ b, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ν b)) (g b)) = 0 := by
  classical
  obtain ⟨f1, f2⟩ := h ((r + 1) * e * L)
  have mem : ∀ a, ∏ i, y i ^ ν a i ∈ span K (insert 1 S) ^ ((r + 1) * e * L) := fun a => by
    have := v459462 _ univ fun i _ => pow_mem_pow _ (hy i) (ν a i)
    rw [← pow_mul] at this
    exact w671133 S ((Nat.mul_le_mul_left e (w942729 a)).trans (le_of_eq (by ring))) this
  have dep : ¬LinearIndependent K fun a => (⟨_, mem a⟩ : ↥(span K (insert 1 S) ^ ((r + 1) * e * L))) := fun li => by
    have h1 := li.fintype_card_le_finrank.trans f2
    have h2 : c * ((r + 1) * e * L + 1) ^ r ≤ c * ((r + 1) * e + 1) ^ r * (L + 1) ^ r := by
      rw [mul_assoc c, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((r + 1) * e)]) _)
    rw [← hL] at h2
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ] at h1
    rw [pow_succ'] at h1
    exact absurd (Nat.le_of_mul_le_mul_right (h1.trans h2) (by positivity)) (by omega)
  obtain ⟨g, g1, a, g2⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨g, fun h0 => g2 ?_, ?_⟩
  · have := congrArg (fun P : MvPolynomial σ K => P.coeff (Finsupp.equivFunOnFinite.symm (ν a))) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
    rw [sum_eq_single a (fun b _ hb => if_neg fun e => hb (inj (Finsupp.equivFunOnFinite.symm.injective e))) (by simp),
      if_pos rfl] at this
    simpa using this
  · have := congrArg Subtype.val g1
    rw [Submodule.coe_sum] at this
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun b _ => ?_) this
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Algebra.smul_def]
    rfl

theorem w205863 {r L : ℕ} (a : Fin (r + 1) → Fin (L + 1)) : ∑ i, (a i : ℕ) ≤ (r + 1) * L :=
  (sum_le_card_nsmul _ _ L fun i _ => Nat.lt_succ_iff.1 (a i).2).trans (by simp)

theorem rel {S : Set ℂ} {c r e : ℕ} (h : w486039 K S c r) (y : Fin (r + 1) → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) :
    ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧ P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧
      MvPolynomial.aeval y P = 0 := by
  obtain ⟨g, g1, g2⟩ := w152799 h rfl y hy (fun a i => a i) (fun a b e => funext fun i => Fin.ext (congrFun e i)) w205863
  refine ⟨_, g1, MvPolynomial.totalDegree_finsetSum_le fun b _ =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans (le_of_eq ?_) (w205863 b)), g2⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]; rfl

theorem w948433 {S : Set ℂ} {c r e : ℕ} (h : w486039 K S c r) (y : Fin (r + 2) → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) :
    ∃ P : MvPolynomial (Fin (r + 2)) K, P ≠ 0 ∧ P.IsHomogeneous ((r + 1) * (c * ((r + 1) * e + 1) ^ r)) ∧
      MvPolynomial.aeval y P = 0 := by
  obtain ⟨L, hL⟩ : ∃ L, L = c * ((r + 1) * e + 1) ^ r := ⟨_, rfl⟩
  let ν : (Fin (r + 1) → Fin (L + 1)) → Fin (r + 2) → ℕ := fun a => Fin.cons ((r + 1) * L - ∑ i, (a i : ℕ)) fun i => a i
  have w942729 : ∀ a, ∑ i, ν a i = (r + 1) * L := fun a => by
    rw [Fin.sum_univ_succ]; exact Nat.sub_add_cancel (w205863 a)
  obtain ⟨g, g1, g2⟩ := w152799 h hL y hy ν (fun a b e => funext fun i => Fin.ext (congrFun e i.succ)) fun a => (w942729 a).le
  refine ⟨_, g1, hL ▸ MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => MvPolynomial.isHomogeneous_monomial _ ?_, g2⟩
  rw [Finsupp.degree_eq_sum]; exact w942729 b

theorem w779923 : U.w476069 := fun K _ _ _ _ => ⟨fun T h => v456095 (K := K) T h, fun h => ⟨fun _ hS => v121055 (K := K) h hS,
  fun T hT => v784864 (K := K) h T hT, fun T hT => w489787 (K := K) h T hT, fun y hy => rel (K := K) h y hy⟩⟩

end w299695.U.w476069
