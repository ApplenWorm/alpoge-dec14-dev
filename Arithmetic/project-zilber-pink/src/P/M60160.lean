import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w030224
open scoped Classical
variable {k : Type} [Field k]

theorem v236714 {A B R : Type} [Ring A] [Ring B] [Ring R] (i : A →+* B) (h : Function.Injective i) (f : R →+* B) :
    ∃ g : i.range.comap f →+* A, ∀ x, i (g x) = f x :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ q => h (congrArg Subtype.val q), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp ((f.comp (Subring.subtype _)).codRestrict _ fun x => x.2), fun _ => congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem v851782 {E Ω : Type} [CommRing E] [Algebra k E] [CommRing Ω] [Algebra k Ω] (i : E →ₐ[k] Ω) (hi : Function.Injective i) (ε : Ω →ₐ[k] k)
    {J : Ideal E} (l : ∀ a ∈ J, ε (i a) = 0) (h : ∀ μ : Ω →ₗ[k] k, (∀ f g, μ (i f * i g) = ε (i f) * μ (i g) + ε (i g) * μ (i f)) →
      (∀ a ∈ J, μ (i a) = 0) → ∀ f, μ (i f) = 0) : RingHom.ker (ε.comp i) ≤ J ⊔ RingHom.ker (ε.comp i) • RingHom.ker (ε.comp i) := by
  refine fun x m => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (Submodule.restrictScalars k
    (J ⊔ RingHom.ker (ε.comp i) • RingHom.ker (ε.comp i))) x).1 fun ν q => ?_
  have q := (Submodule.mem_dualAnnihilator ν).1 q
  obtain ⟨j, e⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨μ, e⟩ : ∃ μ : Ω →ₗ[k] k, ∀ f, μ (i f) = ν (f - algebraMap k E (ε (i f))) :=
    ⟨ν ∘ₗ (j - Algebra.linearMap k E ∘ₗ ε.toLinearMap), fun f => congrArg (ν <| · - _) (DFunLike.congr_fun e f)⟩
  have s : ∀ f : E, f - algebraMap k E (ε (i f)) ∈ RingHom.ker (ε.comp i) := fun f => by simp [RingHom.mem_ker]
  have := h μ (fun f g => by
    rw [← map_mul, e, e, e, ← smul_eq_mul (ε (i f)), ← smul_eq_mul (ε (i g)), ← map_smul, ← map_smul, ← map_add, ← sub_eq_zero, ← map_sub]
    refine q _ (Submodule.mem_sup_right (Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem_smul (s f) (s g))))
    simp only [Algebra.smul_def, map_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring) (fun a m => by rw [e, l a m, map_zero, sub_zero]; exact q _ (Submodule.mem_sup_left m)) x
  rwa [e, show ε (i x) = 0 from m, map_zero, sub_zero] at this
theorem w920518 {Ω ι : Type} [CommRing Ω] [Algebra k Ω] [Finite ι] (p : ℕ) [ExpChar k p] (C : Subalgebra k Ω) [IsNoetherianRing C] (u : ι → Ω)
    (ε : Ω →ₐ[k] k) (int : ∀ i, IsIntegral C (u i)) (w570589 : ∀ i, ∃ e ∈ C, ε e ≠ 0 ∧ e * u i ^ p ∈ C)
    (w420516 : ∀ (E : Subalgebra k Ω) (μ : Ω →ₗ[k] k), C ≤ E → (∀ i, u i ∈ E) → (∀ f ∈ E, ∀ g ∈ E, μ (f * g) = ε f * μ g + ε g * μ f) →
      (∀ c ∈ C, μ c = 0) → ∀ i, μ (u i) = 0) (i : ι) : ∃ e ∈ C, ε e ≠ 0 ∧ e * u i ∈ C := by
  let E := Algebra.adjoin C (Set.range u)
  have : Module.Finite C E := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range u) (by rintro _ ⟨i, rfl⟩; exact int i)
  have := Algebra.FiniteType.isNoetherianRing C E
  have := expChar_of_injective_algebraMap (Function.LeftInverse.injective ε.commutes) p
  let J := (RingHom.ker (ε.comp C.val)).map (algebraMap C E)
  have s : ∀ c : C, algebraMap C E (c - algebraMap k C (ε c)) ∈ J := fun c => Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker])
  have w198004 : ∀ i, u i ∈ E := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨r, a, b⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (IsNoetherian.noetherian (R := E) _) le_rfl
    (v851782 (E.val.restrictScalars k) Subtype.val_injective ε (J := J)
      (Ideal.map_le_iff_le_comap (K := RingHom.ker (ε.comp (E.val.restrictScalars k))).2 le_rfl) fun μ h z ⟨f, m⟩ => by
        replace h : ∀ f ∈ E, ∀ g ∈ E, μ (f * g) = ε f * μ g + ε g * μ f := fun f a g b => h ⟨f, a⟩ ⟨g, b⟩
        change μ f = 0
        have o : μ 1 = 0 := by simpa using h 1 (one_mem _) 1 (one_mem _)
        have c : ∀ c ∈ C, μ c = 0 := fun c q => by simpa [Algebra.algebraMap_eq_smul_one (ε c), o] using z _ (s ⟨c, q⟩)
        induction m using Algebra.adjoin_induction with
        | mem _ q => exact q.elim fun i e => e ▸ w420516 (E.restrictScalars k) μ (fun c q => E.algebraMap_mem ⟨c, q⟩) w198004 h c i
        | algebraMap x => exact c _ x.2
        | add _ _ _ _ x y => rw [map_add, x, y, add_zero]
        | mul _ _ a b x y => rw [h _ a _ b, x, y, mul_zero, mul_zero, add_zero])
  have n : ∀ f (m : f ∈ E), (⟨f, m⟩ - algebraMap k E (ε f) : E) ∈ J.radical := fun f m => by
    induction m using Algebra.adjoin_induction with
    | mem _ q =>
      obtain ⟨i, rfl⟩ := q
      obtain ⟨e, x, y, z⟩ := w570589 i
      refine ⟨p, (J.unit_mul_mem_iff_mem (y.isUnit.map (algebraMap k E))).1 (Set.mem_of_eq_of_mem (Subtype.ext ?_)
        (sub_mem (s ⟨_, z⟩) (J.mul_mem_right (⟨_, w198004 i⟩ ^ p) (s ⟨e, x⟩))))⟩
      change algebraMap k Ω (ε e) * (u i - algebraMap k Ω (ε (u i))) ^ p =
        e * u i ^ p - algebraMap k Ω (ε (e * u i ^ p)) - (e - algebraMap k Ω (ε e)) * u i ^ p
      rw [sub_pow_expChar, map_mul, map_pow, map_mul, map_pow]
      ring
    | algebraMap x => exact Ideal.le_radical (s x)
    | add f g a b x y => rw [map_add, map_add]; exact add_sub_add_comm (⟨f, a⟩ : E) ⟨g, b⟩ _ _ ▸ add_mem x y
    | mul f g a b x y =>
      exact Set.mem_of_eq_of_mem (show (⟨f, a⟩ : E) * ⟨g, b⟩ - algebraMap k E (ε (f * g)) = (⟨f, a⟩ - algebraMap k E (ε f)) * ⟨g, b⟩ +
        algebraMap k E (ε f) * (⟨g, b⟩ - algebraMap k E (ε g)) by rw [map_mul, map_mul]; ring) (add_mem (Ideal.mul_mem_right ⟨g, b⟩ _ x) (Ideal.mul_mem_left _ (algebraMap k E (ε f)) y))
  obtain ⟨N, q⟩ := neg_mem (n r r.2)
  rw [show ε r.1 = 1 from sub_eq_zero.1 ((by simp : _ = ε (r.1 - 1)).trans a), map_one, neg_sub] at q
  obtain ⟨e, x, y⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker (ε.comp C.val)) (N := 1)
    (Module.Finite.fg_top (M := E)) le_rfl fun f _ => by
      rw [Ideal.smul_top_eq_map, ← add_sub_cancel (algebraMap k E (ε f)) f]
      refine Submodule.add_mem_sup (Submodule.algebraMap_mem (algebraMap k C (ε f))) (Set.mem_of_eq_of_mem ?_
        (J.add_mem (J.mul_mem_right (f - algebraMap k E (ε f)) q) (J.mul_mem_left (∑ i ∈ Finset.range N, (1 - r) ^ i)
          (b (Submodule.smul_mem_pointwise_smul (f - algebraMap k E (ε f)) r _ (by simp [RingHom.mem_ker]))))))
      rw [smul_eq_mul]
      linear_combination (f - algebraMap k E (ε f)) * geom_sum_mul (1 - r) N
  obtain ⟨c, z⟩ := Submodule.mem_one.1 (y (Submodule.smul_mem_pointwise_smul ⟨_, w198004 i⟩ e _ trivial))
  exact ⟨e, e.2, (sub_eq_zero.1 ((by simp : _ = ε (e.1 - 1)).trans x)).trans_ne one_ne_zero,
    Set.mem_of_eq_of_mem (congrArg Subtype.val z).symm c.2⟩

section
open MvPowerSeries
instance v202846 {σ : Type} : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
variable {σ : Type} [Fintype σ]
theorem w178617 {F G : MvPowerSeries σ k} {M N : ℕ} (a : ∀ d : σ →₀ ℕ, d.degree < M → coeff d F = 0) (b : ∀ d : σ →₀ ℕ, d.degree < N → coeff d G = 0)
    (d : σ →₀ ℕ)
    (h : d.degree < M + N) : coeff d (F * G) = 0 := (coeff_mul _ _ _).trans (Finset.sum_eq_zero fun x m => by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add] at h
  exact mul_eq_zero.2 ((em _).imp (a _) fun q => b _ (by omega)))
variable (σ k) in
def w613553 (N : ℕ) : Ideal (MvPowerSeries σ k) where
  carrier := {F | ∀ d : σ →₀ ℕ, d.degree < N → coeff d F = 0}
  zero_mem' _ _ := map_zero _
  add_mem' a b d h := by rw [map_add, a d h, b d h, add_zero]
  smul_mem' _ _ a d h := w178617 (M := 0) (fun _ q => absurd q (Nat.not_lt_zero _)) a d (by omega)
theorem w062418 (S : Subalgebra k (MvPowerSeries σ k)) [IsNoetherianRing S] (t : ∀ b, X b ∈ S) (h : ∀ μ : MvPowerSeries σ k →ₗ[k] k,
    (∀ f ∈ S, ∀ g ∈ S, μ (f * g) = constantCoeff f * μ g + constantCoeff g * μ f) → (∀ b, μ (X b) = 0) → ∀ f ∈ S, μ f = 0)
    {a F : MvPowerSeries σ k} (m : a ∈ S) (z : a ≠ 0) (m' : a * F ∈ S) : ∃ e ∈ S, constantCoeff e ≠ 0 ∧ e * F ∈ S := by
  let ε : MvPowerSeries σ k →ₐ[k] k := ⟨constantCoeff, constantCoeff_C⟩
  let x : σ → S := fun b => ⟨X b, t b⟩
  obtain ⟨𝔪, e⟩ : ∃ 𝔪, 𝔪 = RingHom.ker (ε.comp S.val) := ⟨_, rfl⟩
  have w790841 : ∀ b, x b ∈ 𝔪 := fun b => e.ge (constantCoeff_X b)
  have c := v851782 S.val Subtype.val_injective ε (J := Ideal.span (.range x)) (fun a q => e.le (Ideal.span_le.2 (Set.range_subset_iff.2 w790841) q))
    fun μ a b f => h μ (fun f p g q => a ⟨f, p⟩ ⟨g, q⟩) (fun i => b _ (Ideal.subset_span ⟨i, rfl⟩)) f f.2
  rw [← e] at c
  have c1 : ∀ N, 𝔪 ≤ Ideal.span (.range x) ⊔ 𝔪 ^ (N + 1) := fun N => by
    induction N with
    | zero => exact le_sup_of_le_right (pow_one _).ge
    | succ N ih => exact c.trans (sup_le le_sup_left ((Ideal.mul_mono_left ih).trans
        ((Ideal.sup_mul _ _ _).trans_le (sup_le_sup_right (Ideal.mul_le.2 fun _ a _ _ => Ideal.mul_mem_right _ _ a) _))))
  have c2 : ∀ N (f : S), ∃ P : MvPolynomial σ k, f - MvPolynomial.aeval x P ∈ 𝔪 ^ N := fun N => by
    induction N with
    | zero => exact fun f => ⟨0, by simp⟩
    | succ N ih =>
      intro f
      obtain ⟨_, q, r, s, u⟩ := Submodule.mem_sup.1 (c1 N (e.ge (show f - algebraMap k S (ε f) ∈ _ by simp [RingHom.mem_ker])))
      obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 q
      choose P v using fun b => ih (g b)
      refine ⟨.C (ε f) + ∑ b, P b * .X b, Set.mem_of_eq_of_mem ?_
        (add_mem (sum_mem fun b (_ : b ∈ Finset.univ) => Ideal.mul_mem_mul (v b) (w790841 b)) s)⟩
      simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_mul, Finset.sum_sub_distrib]
      linear_combination -u
  have w915672 : ∀ N, 𝔪 ^ N ≤ (w613553 k σ N).comap S.val := fun N => by
    induction N with
    | zero => exact fun _ _ _ q => absurd q (Nat.not_lt_zero _)
    | succ N ih => exact Ideal.mul_le.2 fun f a g b => w178617 (ih a) fun d q =>
        (Finsupp.degree_eq_zero_iff d).1 (Nat.lt_one_iff.1 q) ▸ e.le b
  have w905775 : ∀ P : MvPolynomial σ k, (MvPolynomial.aeval x P).1 = P := fun P => DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := S.val.comp (MvPolynomial.aeval x)) (g := MvPolynomial.coeToMvPowerSeries.algHom k) fun b => by simp [x]) P |>.trans (by simp)
  have w383179 : ∀ N (f : S), f.1 ∈ w613553 k σ N → f ∈ 𝔪 ^ N := fun N f q => by
    obtain ⟨P, r⟩ := c2 N f
    have := sub_mem q (w915672 N r)
    rw [map_sub, show S.val f = f.1 from rfl, sub_sub_cancel, show S.val _ = _ from w905775 P] at this
    rw [← sub_add_cancel f (MvPolynomial.aeval x P)]
    refine add_mem r ?_
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d u => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (not_lt.1 (mt (this d) (MvPolynomial.mem_support_iff.1 u)))
      ((Finset.prod_pow_eq_pow_sum d.support d 𝔪).le (Ideal.prod_mem_prod fun b _ => Ideal.pow_mem_pow (w790841 b) _)))
  obtain ⟨r, q⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff 𝔪 (Ideal.Quotient.mk (Ideal.span {(⟨a, m⟩ : S)}) ⟨_, m'⟩)).1
    ((Submodule.mem_iInf _).2 fun N => by
      rw [Ideal.smul_top_eq_map, ← sub_zero (Ideal.Quotient.mk _ _), ← Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right
        (MvPolynomial.aeval x (trunc' k (Finsupp.equivFunOnFinite.symm fun _ => N) F)) _ (Ideal.mem_span_singleton_self _)), ← map_sub]
      refine Ideal.mem_map_of_mem _ (w383179 N _ (Set.mem_of_eq_of_mem (mul_sub a F _).symm (Ideal.mul_mem_left _ a fun d u => ?_)))
      rw [w905775, map_sub, MvPolynomial.coeff_coe, coeff_trunc', if_pos (show d ≤ Finsupp.equivFunOnFinite.symm fun _ => N from
        fun b => (Finsupp.le_degree b d).trans u.le), sub_self])
  obtain ⟨g, u⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk _ (r.1 * _) = _ from q))
  refine ⟨r.1.1 - 1, sub_mem r.1.2 (one_mem S), by rw [map_sub, map_one, show constantCoeff r.1.1 = 0 from e.le r.2]; simp,
    Set.mem_of_eq_of_mem (mul_left_cancel₀ z ?_) g.2⟩
  exact (by ring : a * ((r.1.1 - 1) * F) = r.1.1 * (a * F) - a * F).trans (congrArg Subtype.val u)
end

open Matrix in
theorem v957874 {n : ℕ} (V : ValuationSubring ℂ) (O : Subring ℂ) (ρ : O →+* k) (r : ∀ a, ρ a = 0 → V.valuation a.1 < 1)
    (M : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) O) (P : Matrix _ _ ℂ) (u : IsUnit P.det) (d : Fin n → Fin (n + 1) → ℂ)
    (h : ∀ j, (M j).map O.subtype * P = P * diagonal (d j)) (d0 : ∀ j, d j 0 = 1) (d1 : ∀ j i, j ≠ i → V.valuation (d j i.succ) = 1)
    (d2 : ∀ j, V.valuation (d j j.succ) < 1) {y η : Fin (n + 1) → k} (w253539 : y ≠ 0) (w223984 : ∀ j, (M j).map ρ *ᵥ y = y) (z : η ≠ 0)
    (e : y ⬝ᵥ η = 0) : ∃ j, ∀ ξ, ξ ⬝ᵥ η = 0 → (M j).map ρ *ᵥ ξ = 0 → ξ = 0 := by
  by_contra! c
  choose ξ x1 w838305 w862646 using c
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin (n + 1) → ℂ) →+* Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ∀ D, Ψ D = P * diagonal D * P⁻¹ :=
    ⟨RingHom.mk' ⟨⟨fun D => P * diagonal D * P⁻¹, (congrArg (· * P⁻¹) (mul_one P)).trans (mul_nonsing_inv P u)⟩, fun a b => by
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u, mul_assoc P (diagonal a), diagonal_mul_diagonal]; rfl⟩
      fun a b => show P * diagonal (fun i => a i + b i) * P⁻¹ = _ by rw [← diagonal_add, mul_add, add_mul]; rfl, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := v236714 O.subtype.mapMatrix (map_injective O.subtype_injective) Ψ
  have m : ∀ j, O.subtype.mapMatrix (M j) = Ψ (d j) := fun j => by rw [hΨ, ← h, mul_nonsing_inv_cancel_right _ _ u]; rfl
  let D : Fin n → O.subtype.mapMatrix.range.comap Ψ := fun j => ⟨d j, M j, m j⟩
  let G := ρ.mapMatrix.comp g
  have w113447 : ∀ j, G (D j) = (M j).map ρ := fun j => congrArg ρ.mapMatrix (map_injective O.subtype_injective ((hg _).trans (m j).symm))
  obtain ⟨c, c0, c1⟩ := exists_vecMul_eq_zero_iff.2 (exists_mulVec_eq_zero_iff.1
    ⟨η, z, show of (Fin.cons y ξ : Fin (n + 1) → Fin (n + 1) → k) *ᵥ η = 0 from funext (Fin.cases e x1)⟩)
  rw [vecMul_eq_sum, Fin.sum_univ_succ] at c1
  change c 0 • y + ∑ j, c j.succ • ξ j = 0 at c1
  have s : ∀ i : Fin n, c i.succ = 0 := fun i => by
    have := congrArg (G ((∏ j ∈ Finset.univ.erase i, D j) * (1 - D i)) *ᵥ ·) c1
    simp only [mulVec_add, mulVec_sum, mulVec_smul, mulVec_zero] at this
    rw [Finset.sum_eq_single i (fun j _ q => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_erase.2 ⟨q, Finset.mem_univ j⟩), mul_right_comm, map_mul, w113447, ← mulVec_mulVec, w838305,
        mulVec_zero, smul_zero]) (absurd (Finset.mem_univ _)), show G _ *ᵥ y = 0 by
      rw [map_mul, ← mulVec_mulVec, map_sub, map_one, sub_mulVec, one_mulVec, w113447, w223984, sub_self, mulVec_zero], smul_zero, zero_add] at this
    refine (smul_eq_zero.1 this).resolve_right fun q => w862646 i (eq_zero_of_mulVec_eq_zero
      (M := G (D i + (∏ j ∈ Finset.univ.erase i, D j) * (1 - D i))) (fun w => (r _ ((ρ.map_det _).trans w)).ne ?_)
      (by rw [map_add, add_mulVec, q, w113447, w838305, add_zero]))
    rw [← O.subtype_apply, O.subtype.map_det, hg, hΨ, det_conj ((isUnit_iff_isUnit_det P).2 u), det_diagonal, map_prod]
    refine Finset.prod_eq_one fun a _ => ?_
    simp only [Subring.coe_add, Subring.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, SubmonoidClass.coe_finsetProd,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Finset.prod_apply, D]
    refine Fin.cases (by rw [d0, sub_self, mul_zero, add_zero, map_one]) (fun b => ?_) a
    by_cases w : i = b
    · subst w
      have : V.valuation ((∏ j ∈ Finset.univ.erase i, d j i.succ) * (1 - d i i.succ)) = 1 := by
        rw [map_mul, map_prod, Finset.prod_eq_one fun j o => d1 j i (Finset.mem_erase.1 o).1, V.valuation.map_one_sub_of_lt (d2 i), mul_one]
      exact (V.valuation.map_add_eq_of_lt_right ((d2 i).trans_eq this.symm)).trans this
    · refine (V.valuation.map_add_eq_of_lt_left ?_).trans (d1 i b w)
      rw [d1 i b w, map_mul, map_prod, Finset.prod_eq_single_of_mem b (Finset.mem_erase.2 ⟨Ne.symm w, Finset.mem_univ b⟩)
        fun j _ => d1 j b]
      exact (mul_le_of_le_one_right' (V.valuation.map_sub_le (map_one _).le (d1 i b w).le)).trans_lt (d2 b)
  simp only [s, zero_smul, Finset.sum_const_zero, add_zero] at c1
  exact c0 (funext (Fin.cases ((smul_eq_zero.1 c1).resolve_right w253539) s))

end w581521.w030224
