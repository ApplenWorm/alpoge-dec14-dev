import P.M07152
import P.M21438

open w403962.v724242 w403962.v050459
namespace w595962.w325710

open Finset Polynomial

variable {n : ℕ} {K : w158202} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem w837664 {L : w158202} [NumberField L] [IsGalois ℚ L] (pb : PowerBasis ℚ L)
    (int : IsIntegral ℤ pb.gen)
    (hK : K ≤ L) {H B : ℕ} (short : ∀ z, w943029 H z → z ∈ L) (dim : pb.dim ≤ B)
    (coeff : ∀ i, ((minpoly ℤ pb.gen).coeff i).natAbs ≤ B)
    (coord : ∀ x : L, (∃ σ : L ≃ₐ[ℚ] L, x = σ pb.gen) ∨ (∃ i, (x : w687479) = β i) ∨ w943029 H x →
      ∀ i, pb.basis.repr x i ∈ v193216.w718459 B) :
    ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
      ∃ κ ∈ Fintype.piFinset fun _ => v557460 f (v193216.w718459 B), v149832 T H B κ := by
  classical
  have deg := pb.natDegree_minpoly
  have top := pb.adjoin_gen_eq_top
  have rank := pb.finrank
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero pb.dim_pos.ne'
  obtain ⟨θ, _, c, hc⟩ := pb
  subst hs
  dsimp only at *
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have zero (r : L) : r ^ (s + 1) = ∑ i : Fin (s + 1), -(minpoly ℤ θ).coeff i • r ^ i.1 ↔
    aeval r (minpoly ℚ θ) = 0 := by
    rw [eq, (minpoly.monic int).natDegree_map] at deg
    rw [eq, aeval_map_algebraMap, aeval_eq_sum_range, sum_range_succ,
      (minpoly.monic int).coeff_natDegree, deg,
      one_smul, Finset.sum_range, add_comm (∑ _, _), add_eq_zero_iff_eq_neg, ← sum_neg_distrib]
    simp only [neg_smul]
  have size : (fun i : Fin (s + 1) => -(minpoly ℤ θ).coeff i) ∈ Fintype.piFinset fun _ =>
    Icc (-B : ℤ) B :=
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (by have := coeff i; omega)
  obtain ⟨f, hf⟩ : ∃ f : Fin (s + 1) → ℤ, ∀ i, -(minpoly ℤ θ).coeff i.1 = f i := ⟨_, fun _ => rfl⟩
  simp only [hf] at zero size
  obtain ⟨φ, hφ⟩ : ∃ φ : w507421 f ≃ₐ[ℚ] L, φ (v485831 f) = θ := by
    obtain ⟨ψ, hψ, -⟩ := w026673 ((zero θ).2 (minpoly.aeval ℚ θ))
    obtain ⟨b, -⟩ := v059528 (f := f)
    exact ⟨.ofBijective ψ (w569695 b ((AlgHom.range_eq_top ψ).1 (top_unique (top.ge.trans
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨_, hψ⟩))))) rank.symm), hψ⟩
  have small (x : L) (h) : φ.symm x ∈ v557460 f (v193216.w718459 B) :=
    mem_image.2 ⟨c.repr x, Fintype.mem_piFinset.2 (coord x h),
    φ.injective (by
      simpa only [map_sum, map_smul, map_pow, hφ, ← hc, φ.apply_symm_apply] using c.sum_repr x)⟩
  let ι := φ.symm.toAlgHom.comp (IntermediateField.inclusion hK)
  have := φ.toEquiv.nontrivial
  refine ⟨s, mem_range.2 dim, f, size, fun i => ι (β i), Fintype.mem_piFinset.2 fun i =>
    small _ (.inr (.inl ⟨i, rfl⟩)),
    fun x _ => or_iff_not_imp_left.2 fun x₀ => ?_, ?_,
    ⟨β.index_nonempty.elim fun i => ⟨i, (map_ne_zero ι).2 (β.ne_zero i)⟩, fun i j => by
      rw [← map_mul, table, map_sum]
      simp only [map_zsmul]⟩, fun d hd P hP P₀ => ?_⟩
  · have : x * φ.symm (φ x)⁻¹ = 1 := φ.injective (by simp [x₀])
    exact Matrix.det_ne_zero_of_right_inverse (congrArg Subtype.val this)
  · refine Eq.trans ?_ ((card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable ℚ θ)
      (Normal.splits inferInstance θ)).trans deg)
    rw [← Set.toFinset_card]
    refine card_equiv φ.toEquiv fun x => mem_filter.trans ?_
    rw [Set.mem_toFinset, (minpoly.monic int.tower_top).mem_rootSet, ← φ.injective.eq_iff]
    simp only [map_pow, map_sum, map_zsmul, zero]
    exact and_iff_right_of_imp fun k => by
      simpa using small (φ x)
        (.inl ((minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ) k).imp
        fun _ => Eq.symm))
  · obtain ⟨r, hr⟩ := w882316 (L := w687479) P₀ (IsAlgClosed.splits _)
    have w844916 (i) : w943029 H (r i) := by
      refine ⟨ofFn (d + 1) P, fun e =>
        P₀ (congrFun (injective_ofFn _ (e.trans (map_zero _).symm)) _),
        Nat.lt_succ_iff.1 ((ofFn_natDegree_lt le_add_self _).trans_le (mem_range.1 hd)), fun k =>
          ?_, ?_⟩
      · obtain lt | ge := lt_or_ge k (d + 1)
        · have := mem_Icc.1 (Fintype.mem_piFinset.1 hP ⟨k, lt⟩)
          rw [ofFn_coeff_eq_val_of_lt _ lt]
          omega
        · simp [ofFn_coeff_eq_zero_of_ge _ ge]
      · simpa [ofFn_eq_sum_monomial, aeval_monomial] using
          (hr (r i)).trans (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (sub_self _)))
    refine ⟨fun i => φ.symm ⟨r i, short _ (w844916 i)⟩, Fintype.mem_piFinset.2 fun i =>
      small _ (.inr (.inr (w844916 i))), fun j _ => φ.injective (Subtype.ext ?_)⟩
    simpa [map_intCast φ] using hr j

end w595962.w325710
