import P.M87876

set_option autoImplicit false
noncomputable section
namespace w259781
open E291425 Set Height NumberField Module
open Real (posLog)
section
variable {Λ R E F ι : Type} [CommRing Λ] [Field R] [Field E] [Field F] [Algebra Λ R] [Algebra Λ E] {G G' : Finset R} {p : R → E} {a b : R}
theorem w471619 (h : a ∈ G) : a ∈ Algebra.adjoin Λ (G : Set R) := Algebra.subset_adjoin h
theorem w300491.v526961 (h : w300491 Λ G p) (s : (G' : Set R) ⊆ Algebra.adjoin Λ (G : Set R)) : w300491 Λ G' p := by
  obtain ⟨φ, e⟩ := h
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_le s)), fun a => ?_⟩
  rw [AlgHom.comp_apply, e, Subalgebra.coe_inclusion]
theorem w300491.mono (h : w300491 Λ G p) (s : G' ⊆ G) : w300491 Λ G' p := h.v526961 fun _ m => w471619 (s m)
theorem w300491.v665726 (h : w300491 Λ G p) : p 0 = 0 := let ⟨φ, e⟩ := h; (e 0).symm.trans (map_zero φ)
theorem w300491.v122109 (h : w300491 Λ G p) : p 1 = 1 := let ⟨φ, e⟩ := h; (e 1).symm.trans (map_one φ)
theorem w300491.const (h : w300491 Λ G p) (c : Λ) : p (algebraMap Λ R c) = algebraMap Λ E c := let ⟨φ, e⟩ := h; (e (algebraMap Λ _ c)).symm.trans (φ.commutes c)
section
variable (h : w300491 Λ G p) (ha : a ∈ Algebra.adjoin Λ (G : Set R)) (hb : b ∈ Algebra.adjoin Λ (G : Set R))
include h ha
theorem w300491.v480196 : p (-a) = -p a := by
  obtain ⟨φ, e⟩ := h; rw [← e ⟨a, ha⟩, ← map_neg]; exact (e (-⟨a, ha⟩)).symm
theorem w300491.pow (n : ℕ) : p (a ^ n) = p a ^ n := by
  obtain ⟨φ, e⟩ := h; rw [← e ⟨a, ha⟩, ← map_pow]; exact (e (⟨a, ha⟩ ^ n)).symm
include hb
theorem w300491.add : p (a + b) = p a + p b := by
  obtain ⟨φ, e⟩ := h; rw [← e ⟨a, ha⟩, ← e ⟨b, hb⟩, ← map_add]; exact (e (⟨a, ha⟩ + ⟨b, hb⟩)).symm
theorem w300491.v121055 : p (a - b) = p a - p b := by
  obtain ⟨φ, e⟩ := h; rw [← e ⟨a, ha⟩, ← e ⟨b, hb⟩, ← map_sub]; exact (e (⟨a, ha⟩ - ⟨b, hb⟩)).symm
theorem w300491.mul : p (a * b) = p a * p b := by
  obtain ⟨φ, e⟩ := h; rw [← e ⟨a, ha⟩, ← e ⟨b, hb⟩, ← map_mul]; exact (e (⟨a, ha⟩ * ⟨b, hb⟩)).symm
end
theorem w300491.v164908 (h : w300491 Λ G p) (ha : a ∈ Algebra.adjoin Λ (G : Set R)) (hi : a⁻¹ ∈ Algebra.adjoin Λ (G : Set R)) (n : a ≠ 0) : p a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := p a⁻¹) (by rw [← h.mul ha hi, mul_inv_cancel₀ n, h.v122109])
theorem w300491.v308409 (h : w300491 Λ G p) (ha : a ∈ Algebra.adjoin Λ (G : Set R)) (hi : a⁻¹ ∈ Algebra.adjoin Λ (G : Set R)) : p a⁻¹ = (p a)⁻¹ := by
  by_cases n : a = 0
  · simp [n, h.v665726]
  · exact eq_inv_of_mul_eq_one_right (by rw [← h.mul ha hi, mul_inv_cancel₀ n, h.v122109])
theorem w300491.v964276 (h : w300491 Λ G p) (ha : a ∈ Algebra.adjoin Λ (G : Set R)) (hb : b ∈ Algebra.adjoin Λ (G : Set R)) (hi : b⁻¹ ∈ Algebra.adjoin Λ (G : Set R)) :
    p (a / b) = p a / p b := by rw [div_eq_mul_inv, h.mul ha hi, h.v308409 hb hi, div_eq_mul_inv]
theorem w300491.v802288 (h : w300491 Λ G p) (ha : a ∈ Algebra.adjoin Λ (G : Set R)) (hi : a⁻¹ ∈ Algebra.adjoin Λ (G : Set R)) (n : ℤ) :
    a ^ n ∈ Algebra.adjoin Λ (G : Set R) ∧ p (a ^ n) = p a ^ n := by
  cases n with
  | ofNat n => simpa using ⟨pow_mem ha n, h.pow ha n⟩
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, h.pow hi, h.v308409 ha hi]; exact ⟨pow_mem hi _, rfl⟩
theorem w300491.v078602 (h : w300491 Λ G p) (s : Finset ι) {f : ι → R} (hf : ∀ i ∈ s, f i ∈ Algebra.adjoin Λ (G : Set R)) : p (∑ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.v665726
  | cons i s n ih =>
    have m := fun j (m : j ∈ s) => hf j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, h.add (hf i (Finset.mem_cons_self i s)) (sum_mem m), ih m]
theorem w300491.v227210 (h : w300491 Λ G p) (s : Finset ι) {f : ι → R} (hf : ∀ i ∈ s, f i ∈ Algebra.adjoin Λ (G : Set R)) : p (∏ i ∈ s, f i) = ∏ i ∈ s, p (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.v122109
  | cons i s n ih =>
    have m := fun j (m : j ∈ s) => hf j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, h.mul (hf i (Finset.mem_cons_self i s)) (prod_mem m), ih m]
theorem w300491.aeval (h : w300491 Λ G p) {y : ι → R} (hy : ∀ i, y i ∈ Algebra.adjoin Λ (G : Set R)) (P : MvPolynomial ι Λ) :
    MvPolynomial.aeval y P ∈ Algebra.adjoin Λ (G : Set R) ∧ p (MvPolynomial.aeval y P) = MvPolynomial.aeval (p ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using h.const c
  | add P Q u v => rw [map_add, map_add, h.add u.1 v.1, u.2, v.2]; exact ⟨add_mem u.1 v.1, rfl⟩
  | mul_X P i u => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h.mul u.1 (hy i), u.2]; exact ⟨mul_mem u.1 (hy i), rfl⟩
theorem w809121 (A : Subring R) (φ : A →+* E) (s : (G : Set R) ⊆ A) (e : ∀ a, φ a = p a) : w300491 ℤ G p := by
  have le : ∀ a : Algebra.adjoin ℤ (G : Set R), (Algebra.adjoin ℤ (G : Set R)).val.toRingHom a ∈ A := fun a => Algebra.adjoin_le (S := subalgebraOfSubring A) s a.2
  exact ⟨(φ.comp (RingHom.codRestrict _ A le)).toIntAlgHom, fun a => e ⟨a.1, le a⟩⟩
theorem w300491.int (h : w300491 Λ G p) (s : (G' : Set R) ⊆ Algebra.adjoin Λ (G : Set R)) : w300491 ℤ G' p :=
  let ⟨φ, e⟩ := h; w809121 (Algebra.adjoin Λ (G : Set R)).toSubring φ.toRingHom s e
theorem w300491.map (h : w300491 ℤ G p) (ψ : E →+* F) : w300491 ℤ G (ψ ∘ p) := let ⟨φ, e⟩ := h; ⟨ψ.toIntAlgHom.comp φ, fun a => congrArg ψ (e a)⟩
theorem w300491.comp {H : Finset E} {p' : E → F} (h : w300491 ℤ G p) (h' : w300491 ℤ H p') (s : ∀ a ∈ G, p a ∈ Algebra.adjoin ℤ (H : Set E)) : w300491 ℤ G (p' ∘ p) := by
  have m : ∀ a ∈ Algebra.adjoin ℤ (G : Set R), p a ∈ Algebra.adjoin ℤ (H : Set E) := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem a m => exact s a m
    | algebraMap c => rw [h.const]; exact algebraMap_mem _ c
    | add a b ha hb u v => rw [h.add ha hb]; exact add_mem u v
    | mul a b ha hb u v => rw [h.mul ha hb]; exact mul_mem u v
  obtain ⟨φ, e⟩ := h; obtain ⟨φ', e'⟩ := h'
  refine ⟨φ'.comp (φ.codRestrict _ fun a => by rw [e]; exact m a a.2), fun a => ?_⟩
  rw [AlgHom.comp_apply, e', AlgHom.coe_codRestrict, e, Function.comp_apply]
end
section
variable {k E ι : Type} [Field k] [Field E] [Algebra k E]
open Classical in
theorem w623087.all [Fintype ι] {q : ι → ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop} (h : ∀ i, w623087 k E (q i)) (G₀ : Finset E) (N : ℕ) :
    w623087 k E fun F _ p w C e => w300491 ℤ G₀ p ∧ ∀ i, ∃ C' e', 0 ≤ C' ∧ 0 ≤ e' ∧ N * C' ≤ C ∧ N * e' ≤ e ∧ q i F p w C' e' := by
  choose G T C H using h
  refine ⟨G₀ ∪ Finset.univ.biUnion G, Finset.univ.biUnion T, N * ∑ i, C i, fun F _ p w hp hw => ⟨hp.mono Finset.subset_union_left, fun i => ?_⟩⟩
  have c : (C i : ℝ) ≤ (∑ i, C i : ℕ) := Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have n : ∀ T : Finset k, 0 ≤ posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c))) := fun T =>
    add_nonneg Real.posLog_nonneg (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
  refine ⟨_, _, by positivity, mul_nonneg (by positivity) (n _), ?_, ?_,
    H i F p w (hp.mono ((Finset.subset_biUnion_of_mem G (Finset.mem_univ i)).trans Finset.subset_union_right)) hw⟩
  · rw [Nat.cast_mul]; gcongr
  · rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul c (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_biUnion_of_mem T (Finset.mem_univ i)) fun _ _ _ => Real.posLog_nonneg)) (n _) (by positivity)) (by positivity)
open Classical in
theorem w518530.all [Fintype ι] {q : ι → ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop} (h : ∀ i, w518530 k E (q i)) (G₀ : Finset E) (N : ℕ) :
    w518530 k E fun F _ _ p e => w300491 ℤ G₀ p ∧ ∀ i, ∃ e', 0 ≤ e' ∧ N * e' ≤ e ∧ q i F p e' := by
  choose G T C H using h
  refine ⟨G₀ ∪ Finset.univ.biUnion G, Finset.univ.biUnion T, N * ∑ i, C i, fun F _ _ p hp => ⟨hp.mono Finset.subset_union_left, fun i => ?_⟩⟩
  have c : (C i : ℝ) ≤ (∑ i, C i : ℕ) := Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have n : ∀ T : Finset k, 0 ≤ (finrank ℚ F : ℝ) + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c)) := fun T =>
    add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
  refine ⟨_, mul_nonneg (by positivity) (n _), ?_,
    H i F p (hp.mono ((Finset.subset_biUnion_of_mem G (Finset.mem_univ i)).trans Finset.subset_union_right))⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul c (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_biUnion_of_mem T (Finset.mem_univ i)) fun _ _ _ => zero_le_logHeight₁ _)) (n _) (by positivity)) (by positivity)
open Classical in
theorem w656009.all {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] {q : ι → ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop}
    (h : ∀ i, w656009 Ω R (q i)) (G₀ : Finset R) (T₀ : Finset Ω) : w656009 Ω R fun C k E _ _ _ p e => w300491 ℤ G₀ p ∧ ∑ c ∈ T₀, v957260 k (p (algebraMap Ω R c)) ≤ e ∧
      ∀ i, ∃ C' ≤ C, ∃ e' ≤ e, q i C' k E p e' := by
  choose G T C H using h
  exact ⟨G₀ ∪ Finset.univ.biUnion G, T₀ ∪ Finset.univ.biUnion T, ∑ i, C i, fun k E _ _ _ _ _ _ p hp => ⟨hp.mono Finset.subset_union_left,
    Finset.sum_le_sum_of_subset Finset.subset_union_left, fun i => ⟨_, Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i), _,
      Finset.sum_le_sum_of_subset ((Finset.subset_biUnion_of_mem T (Finset.mem_univ i)).trans Finset.subset_union_right),
      H i k E p (hp.mono ((Finset.subset_biUnion_of_mem G (Finset.mem_univ i)).trans Finset.subset_union_right))⟩⟩⟩
end
theorem w067722.w357546 {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ} {z : Fin n → R} {D : Fin n → Derivation Ω R R} (h : w067722 z D) : w803620.w387038 z D :=
  ⟨h.1, h.2.1, fun a b => (congrFun (congrFun h.2.2 a) b).trans Matrix.one_apply⟩
end w259781
