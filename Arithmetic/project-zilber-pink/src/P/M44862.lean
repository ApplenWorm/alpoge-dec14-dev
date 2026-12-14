import P.M73633
import P.M03049
import P.M95035
import P.M78420
import P.M84421

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w542701
open Matrix w581521.L
open scoped ComplexOrder
open w581521.w234091.w475849 hiding v468098
open w230523 (w277309)
open w240050.w620167 (w120770)

section
variable {n X : ℕ} {U : w508236 n} {μ : ℂ}
def w820043 (B : w427199 n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem w889202 {B : w427199 n ℂ} : w820043 B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem w242902 {B : w427199 n ℤ} : w820043 (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [w889202, charpoly_map, Polynomial.eval_map_algebraMap]
theorem w783725 {B : w427199 n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : w820043 (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem w481299 {e B : w427199 n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ w820043 B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := w889202.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem w398549 {Q B : w427199 n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : w820043 (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((w444814 h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : w427199 n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : w295602 n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* w277309 G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have w022064 : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (w022064 σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, w022064 σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : w295602 n ℚ) l, (s ᵥ* w277309 (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (w022064 σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem w951490 (s : w295602 n ℚ) (A : w427199 n ℤ) : s ᵥ* w277309 A = ∑ j, s j • w684624 (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem w053053 (s : w295602 n ℚ) (A : w427199 n ℤ) : w729349 (s ᵥ* w277309 A) = ∑ j, (s j : ℝ) • w729349 (w684624 (A j)) := funext fun _ => by simp [w951490, w729349]
theorem w002935 (h : w234091.w591806 U X) : ∃ A : w427199 n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, w684624 (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* w277309 A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : w295602 n ℤ, (∀ i, |a i| ≤ X) ∧ w684624 a ∈ U ∧ ∀ x, ε x = j → w684624 a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = w684624 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ w951490 s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [w951490]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => w684624 (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem v121055 {c : ℕ} (h : w176945 n c) : ∀ (T : w508236 n) (A G : w427199 n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* w277309 A = x) →
    (∀ s, s ᵥ* w277309 A ∈ T ↔ s ᵥ* w277309 G = 0) → w234091.w591806 T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (w277309 A).vecMulLinear).1 (v777704 (h (T.comap (w277309 A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => w236842 q fun j => a j i⟩
end

variable {D : w063846} {U M : w508236 D.n} {y : w295602 D.n ℝ}
theorem w314679 (h : D.w496948 M y) : ∃ e : w427199 D.n ℚ, (∀ z, w343542 e *ᵥ z ∈ w398963 M ∧ ∀ x ∈ w398963 M, (z - w343542 e *ᵥ z) ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0) ∧ w343542 e * w343542 e = w343542 e ∧
    (∀ x ∈ w398963 M, w343542 e *ᵥ x = x) ∧ (w343542 e)ᵀ * w825663 D.L ℝ = w825663 D.L ℝ * w343542 e ∧
      ∀ x, (∀ z ∈ w398963 M, ad D.L ℝ x *ᵥ z ∈ w398963 M) → w343542 e * ad D.L ℝ x = ad D.L ℝ x * w343542 e := by
  choose b w747348 w583709 using fun i => w582146 M (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (w585499 h _ (w663332 a) (w630102 k)) j)) (Pi.single i 1)
  have k : ∀ z, w343542 (of b)ᵀ *ᵥ z ∈ w398963 M ∧ ∀ x ∈ w398963 M, (z - w343542 (of b)ᵀ *ᵥ z) ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 := fun z => by
    rw [show w343542 (of b)ᵀ *ᵥ z = ∑ i, z i • w729349 (b i) from funext fun j => by simp [w343542, w729349, mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => (w398963 M).smul_mem _ (w663332 (w747348 i)), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - w729349 (b i) = w729349 (Pi.single i 1 - b i) from funext fun j => by
      simp [w729349, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], w630102 (w583709 i) x a, smul_zero]
  refine ⟨_, k, ?_⟩
  generalize w343542 (of b)ᵀ = w at k
  have f : ∀ x ∈ w398963 M, w *ᵥ x = x := fun x m => (sub_eq_zero.1 (w585499 h _ (sub_mem m (k x).1) (k x).2)).symm
  have s : ∀ u v, u ⬝ᵥ w825663 D.L ℝ *ᵥ w *ᵥ v = (w *ᵥ u) ⬝ᵥ w825663 D.L ℝ *ᵥ w *ᵥ v := fun u v =>
    sub_eq_zero.1 ((sub_dotProduct ..).symm.trans ((k u).2 _ (k v).1))
  refine ⟨ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1), f, w307637 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, s u, w198395, s v, w198395], fun x c => ext_iff_mulVec.2 fun z => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (w585499 h _ (sub_mem (k _).1 (c _ (k z).1)) fun u m => ?_)
  rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, w519622, (k z).2 _ (c u m), neg_zero, sub_zero]
theorem v714870 (h : D.w668408 U y) (l : D.w457948 U y ≤ D.sd y) : ∀ x ∈ U, ∀ z ∈ D.v804134 y, ad D.L ℚ x *ᵥ z ∈ D.v804134 y := by
  have m := w958473 h.1
  have le : D.v804134 y ≤ U := sInf_le h.2
  have e : w398963 (D.v804134 y) ⊓ D.pp y = w398963 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 le)) (by
    rw [w396689 (w115923 h), w396689 (w115923 m)]; exact Nat.mul_le_mul_left 2 l)
  have : D.v804134 y ≤ D.v804134 y ⊓ w234091.w568142 D U (D.v804134 y) := sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, w215466.2 fun x u => by
      rw [v511422]; exact add_mem (m.2.1 _ (w215466.1 p.2 x u) b q.1) (m.2.1 a p.1 _ (w215466.1 q.2 x u))⟩,
    w990276.2 fun φ => ⟨w990276.1 m.2.2 φ, w215466.2 fun x u => by
      rw [w605519, ← w194913]; exact neg_mem (w990276.1 (e.ge ⟨(w115923 h).2.2 x u, _, rfl⟩).1 φ)⟩⟩
  exact fun x u z k => w215466.1 (this k).2 x u
theorem w433707 (a b : w295602 D.n ℚ) : w729349 a ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 b = (a ⬝ᵥ w825663 D.L ℚ *ᵥ b : ℚ) := by simp [w729349, w825663, mulVec, dotProduct]
theorem w998409 (a : w295602 D.n ℤ) : (ad D.L ℝ (w729349 (w684624 a))).map Complex.ofReal = (ad D.L ℤ a).map (algebraMap ℤ ℂ) := by
  rw [w691207, w773200]; ext; simp [w343542, w277309]

open w399838.K in
set_option synthInstance.maxSize 9999 in
theorem v952775 {n c κ : ℕ} (b : w399838.w524132 κ) (l : n ≤ κ) (lc : c ≤ w399838.A 1 κ) : ((2 + 2) ^ c + n * (n * (n * (κ * κ) * 1) *
    (n * (((1 + (n + n)) ^ (n * (n + n)) * ((n + n) * (n * (n * (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) * κ)))) ^ 2 + 2) ^ c *
      (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2))))) + 2) ^ c ≤ w399838.A 9 κ := by
  have k : w219439 (v940888 0 (w953814 b)) κ 0 := ⟨(lt_ack_right 6 κ).le⟩
  have : w219439 (v940888 0 (w953814 b)) n 0 := ⟨l.trans k.le⟩
  have : w219439 (v940888 0 (w953814 b)) c 0 := ⟨lc⟩
  have : w219439 (v940888 0 (w953814 b)) (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2)) 20 := ⟨o097893 _ _ 20⟩
  generalize n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) = p at *
  exact (o097893 _ _ 99).trans (w918306 b)
open Polynomial in
theorem w125672 : w399838.G.w167898 := fun D κ w774495 w942729 => by
  obtain ⟨c, lc, hc⟩ := w156264 w774495 w942729.1
  have ha := v121055 hc
  have hb := hc.v036057
  have hκ := w940928 w942729
  have hk := w757803 w942729
  generalize hκ' : D.n * (D.n * (κ * κ) * 1) = κ' at hk
  let p₁ : ℕ[X] := C D.n * ((C D.n * (C D.n * (C D.n * (C D.n * (X * C κ) * (C D.n * (X * C κ))))) + C 2) ^ c * X)
  let p₂ : ℕ[X] := C D.n * ((C ((1 + (D.n + D.n)) ^ (D.n * (D.n + D.n))) * (C (D.n + D.n) * (C D.n * (C D.n * (p₁ * C κ)))) ^ 2 + C 2) ^ c * p₁)
  refine fun U y x h l sp => mono ?_ ((Nat.le_of_succ_le (w202442 (((X + C 2) ^ c + C D.n * (C κ' * p₂) + C 2) ^ c) x)).trans
    (Nat.pow_le_pow_right (by omega) (by
      simp only [p₂, p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X, ← hκ']; exact v952775 w774495 w942729.1 lc)))
  have m := w958473 h.1
  have le : D.v804134 y ≤ U := sInf_le h.2
  have id := v714870 h l
  have w978985 := w915505 h.1
  obtain ⟨e, e1, e2, w694113, w033666, w574061⟩ := w314679 (w115923 m)
  have w727708 := fun x u => w574061 x (w359305 (fun x u z k => w663332 (id x u z k)) x u)
  obtain ⟨A, a1, a2, a3⟩ := w002935 sp
  choose G g1 g2 using fun j l => show ∃ g : ℤ, |g| ≤ (D.n * (D.n * (D.n * (D.n * (x * κ) * (D.n * (x * κ))))) : ℕ) ∧
      (g : ℝ) = (w343542 e * (ad D.L ℝ (w729349 (w684624 (A j))) * ad D.L ℝ (w729349 (w684624 (A l))))).trace by
    obtain ⟨τ, t1, t2⟩ := w481299 (e := Complex.ofRealHom.mapMatrix (w343542 e)) (B := Complex.ofRealHom.mapMatrix (ad D.L ℝ (w729349 (w684624 (A j))) *
      ad D.L ℝ (w729349 (w684624 (A l))))) (by rw [← map_mul, e2]) (Commute.map (Commute.mul_right (w727708 _ (w663332 (a2 j))) (w727708 _ (w663332 (a2 l)))) _)
    rw [map_mul, show Complex.ofRealHom.mapMatrix _ = _ from w998409 (A j), show Complex.ofRealHom.mapMatrix _ = _ from w998409 (A l), ← Matrix.map_mul] at t2
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at t1
    rw [w691207, w691207, ← w932100, ← w932100, show (w343542 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at t1 ⊢
    obtain ⟨g, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 (t1.symm ▸ IsIntegral.sum _ fun k _ =>
      (t2 k).elim (· ▸ isIntegral_zero) fun v => ⟨_, charpoly_monic _, w242902.1 v⟩ : IsIntegral ℤ (Complex.ofRealHom (Rat.castHom ℝ _))))
    rw [← r, eq_intCast, map_intCast] at t1 ⊢
    have := ((congrArg norm t1).trans_le (norm_sum_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (t2 k).elim
      (fun z => by rw [z, norm_zero]; exact Nat.cast_nonneg _) (w783725 fun i i' => w236842 (hκ _ _ (a1 j) i) fun k => hκ _ _ (a1 l) k i'))
    rw [map_intCast, Complex.norm_intCast, Finset.card_fin, nsmul_eq_mul] at this
    exact ⟨g, by exact_mod_cast this, rfl⟩
  have s1 : w234091.w591806 (U ⊓ D.w481399 (D.v804134 y)) (p₁.eval x) := by
    simp only [p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    refine ha _ A (of G) _ _ a1 g1 (fun z k => (a3 z).1 k.1) fun s => ?_
    have u := (a3 _).2 ⟨s, rfl⟩
    have v : ∀ l, (s ᵥ* w277309 (of G)) l = (w343542 e * ad D.L ℝ (w729349 (s ᵥ* w277309 A)) * ad D.L ℝ (w729349 (w684624 (A l)))).trace := fun l => by
      simp only [w053053, w963047, w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, mul_assoc, ← g2]
      simp [w951490, w684624]
    generalize s ᵥ* w277309 A = z at *
    refine ⟨fun k => funext fun l => Rat.cast_eq_zero.1 ((v l).trans ?_), fun k => ⟨u, w619814.1 (w796401.2 fun t w => ?_)⟩⟩
    · rw [w727708 _ (w663332 u), show ad D.L ℝ (w729349 z) * w343542 e = 0 from ext_iff_mulVec.2 fun t => by
        rw [← mulVec_mulVec, w605519, w796401.1 (w663332 k.2) _ (e1 t).1, neg_zero, zero_mulVec], zero_mul, trace_zero]
    have o : w178655 D.L y *ᵥ w729349 z ∈ w398963 U := by
      rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem (w663332 u) ((w398963 U).smul_mem _ (w383338 h.2.1 _ h.2.2 _ (w383338 h.2.1 _ h.2.2 _ (w663332 u))))
    have t0 : (w343542 e * ad D.L ℝ (w729349 z) * ad D.L ℝ (w178655 D.L y *ᵥ w729349 z)).trace = 0 := (w934931 (W := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ (w343542 e * ad D.L ℝ (w729349 z)) ∘ₗ w447472 D.L ℝ))).2 (fun t w => by
        obtain ⟨s, rfl⟩ := (a3 t).1 w
        exact w053053 s A ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ((v l).symm.trans (Rat.cast_eq_zero.2 (congrFun k l)))) o
    have c1 : Commute (w343542 e) (w178655 D.L y) := (Commute.one_right _).add_right ((Commute.pow_right (w727708 y h.2.2) 2).smul_right _)
    have c2 := w582246 w978985.1 (w178655 D.L y *ᵥ w729349 z)
    rw [v594492 w978985] at c2
    have := w120770 (m := w343542 e * ad D.L ℝ (w729349 z)) (m' := -(ad D.L ℝ (w178655 D.L y *ᵥ w729349 z) * w343542 e)) (w396750 w978985) (by
      rw [transpose_mul, w814766]
      linear_combination (norm := noncomm_ring) -((ad D.L ℝ (w729349 z))ᵀ * w033666 * w178655 D.L y) - w003932 (L := D.L) (w729349 z) * w343542 e * w178655 D.L y +
        w825663 D.L ℝ * ad D.L ℝ (w729349 z) * c1.eq - w825663 D.L ℝ * c2 * w343542 e) (by
      rw [mul_neg, trace_neg, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, e2, t0, neg_zero])
    rw [w605519, ← w694113 t w, mulVec_mulVec, ← w727708 _ (w663332 u), this, zero_mulVec, neg_zero]
  clear g1 g2 a1 a2 a3
  obtain ⟨A, a1, a2, a3⟩ := w002935 s1
  have cm : ∀ j, Commute (ad D.L ℝ y) (ad D.L ℝ (w729349 (w684624 (A j)))) := fun j => sub_eq_zero.1 (by
    rw [← w343292, w796401.1 (w663332 (a2 j).2) y m.2.2, w611040])
  have cc' : ∀ j, Commute (D.w046811 y) ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) := fun j => by
    rw [← w998409, w063846.w046811, w108612]; exact (cm j).map Complex.ofRealHom.mapMatrix
  have w571971 : ∀ B : w427199 D.n ℤ, (-B).map (algebraMap ℤ ℂ) = -B.map (algebraMap ℤ ℂ) := map_neg (algebraMap ℤ ℂ).mapMatrix
  choose τ t1 t2 using fun j => w481299 (w978733 h.1).1 ((((cc' j).smul_left Complex.I).sub_left ((cc' j).pow_left 2)).smul_left _)
  choose τ' u1 w780697 using fun j => w481299 (w978733 h.1).2 ((((cc' j).smul_left Complex.I).add_left ((cc' j).pow_left 2)).smul_left _).neg_left.neg_right
  have r : ∀ j μ, w820043 ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) μ → μ.re = 0 ∧ ‖μ‖ ≤ (D.n * (D.n * (p₁.eval x * κ)) : ℕ) := fun j μ v =>
    ⟨w398549 (w396750 w978985) (by
      have : Commute (w178655 D.L y) _ := (Commute.one_left _).add_left (((cm j).pow_left 2).smul_left _)
      rw [w814766]
      linear_combination (norm := noncomm_ring) -(w003932 (L := D.L) (w729349 (w684624 (A j))) * w178655 D.L y) - w825663 D.L ℝ * this.eq) (w998409 _ ▸ v),
      w783725 (hκ _ _ (a1 j)) v⟩
  obtain ⟨G, g1, g2⟩ := rel (N := 1 + (D.n + D.n)) (Y := D.n * (D.n * (p₁.eval x * κ))) (fun j => X * ((ad D.L ℤ (A j)).charpoly * (-ad D.L ℤ (A j)).charpoly))
    (fun j => ⟨monic_X.mul ((charpoly_monic _).mul (charpoly_monic _)), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_mul_le.trans (by simp)))⟩) (fun j μ z => by
      simp only [map_mul, aeval_X, mul_eq_zero, ← w242902, w571971] at z
      rcases z with rfl | z | ⟨v, v0, z⟩
      exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, r j μ z, by
        simpa only [Complex.neg_re, neg_eq_zero, norm_neg] using r j (-μ) ⟨v, v0, by rw [neg_smul, ← z, neg_mulVec, neg_neg]⟩])
    (fun p => Sum.elim (τ p.1) (τ' p.1) p.2) (by
      simp only [map_mul, aeval_X, mul_eq_zero, ← w242902, w571971]
      rintro ⟨j, k | k⟩
      exacts [(t2 j k).imp_right .inl, (w780697 j k).imp_right .inr])
  let I : w508236 D.n := U ⊓ ⨅ t ∈ D.v804134 y, (v580090 t).comap (w825663 D.L ℚ).mulVecLin
  have w674330 : ∀ z, z ∈ I ↔ z ∈ U ∧ ∀ t ∈ D.v804134 y, t ⬝ᵥ w825663 D.L ℚ *ᵥ z = 0 := fun z => by simp only [I, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have nd : ∀ {V}, D.w496948 V y → ∀ w ∈ V, (∀ t ∈ V, t ⬝ᵥ w825663 D.L ℚ *ᵥ w = 0) → w = 0 := fun n w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (w585499 n _ (w663332 a) (w630102 fun t b => (w198395 ..).trans (k t b))) j)
  have s2 : w234091.w591806 I (p₂.eval x) := by
    simp only [p₂, eval_mul, eval_add, eval_pow, eval_C]
    rw [Fintype.card_sum, Fintype.card_fin] at g1
    refine ha _ A G _ _ a1 g1 (fun z k => (a3 z).1 ⟨k.1, w860166.2 fun t w => nd (w115923 m) _ (w605519 t z ▸ neg_mem (id z k.1 t w)) fun t' w' =>
      neg_eq_zero.1 ((w519622 ..).symm.trans (((w674330 z).1 k).2 _ (m.2.1 t w t' w')))⟩) fun s => Iff.trans ?_ (g2 s)
    have u := (a3 _).2 ⟨s, rfl⟩
    rw [show ∑ j, s j • ∑ k, Sum.elim (τ j) (τ' j) k = Complex.I * (y ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 (s ᵥ* w277309 A) : ℝ) by
      simp only [w053053, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, Complex.ofReal_sum, Finset.mul_sum, w891079, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ← t1, ← u1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← trace_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, show D.pm y - D.v132842 y = Complex.I • D.w046811 y by rw [w063846.pm, w063846.v132842]; module,
        smul_mul_assoc, trace_smul, ← w998409, w063846.w046811, w108612]
      simp [Rat.smul_def, trace, mul_apply, mul_left_comm], mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero, w674330, and_iff_right (show _ ∈ U from u.1)]
    generalize s ᵥ* w277309 A = z at *
    refine ⟨fun k => (w198395 ..).trans (w630102 (fun t w => (w198395 ..).trans (k t w)) y m.2.2), fun k t w => (dotProduct_comm ..).trans ?_⟩
    refine (show D.v804134 y ≤ D.v804134 y ⊓ v580090 (w825663 D.L ℚ *ᵥ z) from sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, (dotProduct_comm (w825663 D.L ℚ *ᵥ z) _).trans ?_⟩,
      w990276.2 fun φ => ⟨w990276.1 m.2.2 φ, ?_⟩⟩) w |>.2
    · rw [w519622, w860166.1 u.2 a p.1, mulVec_zero, dotProduct_zero, neg_zero]
    · have := congrArg φ k
      rw [show w825663 D.L ℝ = w343542 (w825663 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, w506176, dotProduct, map_sum, map_zero] at this
      exact Eq.trans (a := ∑ i, (w825663 D.L ℚ *ᵥ z) i • φ (y i)) (Finset.sum_congr rfl fun i _ => ((φ.map_smul _ _).symm.trans (congrArg φ ((Rat.smul_def ..).trans (mul_comm ..))))) this
  obtain ⟨S, c1, c2⟩ := hb U x sp
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have w776711 : ∀ z, w684624 (w825663 D.L ℤ *ᵥ z) = w825663 D.L ℚ *ᵥ w684624 z := fun z => funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i
  refine hc _ _ ⟨S ∪ (w825663 D.L ℤ *ᵥ ·) '' {z | w684624 z ∈ I ∧ ∀ i, |z i| ≤ (p₂.eval x : ℕ)}, ?_, fun t => ⟨fun w => ?_, fun k => ?_⟩⟩
  · rintro _ (w | ⟨z, w, rfl⟩) i
    · exact (c1 _ w i).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
    · exact (w236842 (hk i) w.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
  · rintro _ (u | ⟨z, u, rfl⟩)
    exacts [(c2 t).1 (le w) _ u, w776711 z ▸ ((w674330 _).1 u.1).2 t w]
  have w685942 : ∀ t ∈ U, ∃ b ∈ D.v804134 y, t - b ∈ I := fun t u => (w582146 _ (fun w a k => nd (w115923 m) w a fun t b => (w198395 ..).trans (k t b)) t).imp
    fun b v => ⟨v.1, (w674330 _).2 ⟨sub_mem u (le v.1), fun t w => (w198395 ..).trans (v.2 t w)⟩⟩
  obtain ⟨b, w, v⟩ := w685942 t ((c2 t).2 fun s w => k s (.inl w))
  have o := v777704 (W := (v580090 t).comap (w825663 D.L ℚ).mulVecLin) s2 fun z p q => (congrArg _ (w776711 z)).symm.trans (k _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))
  refine sub_eq_zero.1 (nd (w115923 h) _ v.1 fun s u => ?_) ▸ w
  obtain ⟨b', w', v'⟩ := w685942 s u
  rw [← sub_add_cancel s b', add_dotProduct, ((w674330 _).1 v).2 b' w', add_zero, w198395, sub_dotProduct, ((w674330 _).1 v').2 b w, sub_zero]
  exact o v'

end w581521.v405338.w542701
