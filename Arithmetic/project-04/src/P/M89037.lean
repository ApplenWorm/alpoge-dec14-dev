import P.M32806

set_option autoImplicit false
noncomputable section
namespace w803620.w432257
open MvPowerSeries

theorem w441847 {A σ : Type} [CommRing A] [Fintype σ] (x : σ → A) (G : ℕ → Set A) (hG : ∀ j > 0, ∀ m > 0, ∀ s ∈ G j, s ^ m ∈ G (j * m))
    (h : ∀ P : Ideal A, P.IsPrime → (∀ j > 0, G j ⊆ P) → ∀ i, x i ∈ P) :
    ∃ j > 0, ∃ (S : Finset A) (N : ℕ), (∀ s ∈ S, s ∈ G j) ∧ ∀ i, x i ^ N ∈ Ideal.span (S : Set A) := by
  classical
  have h1 : ∀ i, ∃ T : Finset A, (∀ s ∈ T, ∃ j > 0, s ∈ G j) ∧ ∃ n, x i ^ n ∈ Ideal.span (T : Set A) := by
    intro i
    have : x i ∈ (Ideal.span {s | ∃ j > 0, s ∈ G j}).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hle, hP⟩
      exact h P hP (fun j hj s hs => hle (Ideal.subset_span ⟨j, hj, hs⟩)) i
    obtain ⟨n, hn⟩ := this
    obtain ⟨T, hT, hm⟩ := Submodule.mem_span_finite_of_mem_span hn
    exact ⟨T, fun s hs => hT hs, n, hm⟩
  choose T hT n hn using h1
  have h2 : ∀ s : A, ∃ j > 0, s ∈ Finset.univ.biUnion T → s ∈ G j := by
    intro s
    by_cases hs : s ∈ Finset.univ.biUnion T
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
      obtain ⟨j, hj, hm⟩ := hT i s hi
      exact ⟨j, hj, fun _ => hm⟩
    · exact ⟨1, one_pos, fun h => (hs h).elim⟩
  choose j hj hm using h2
  have w513829 : 0 < ∏ s ∈ Finset.univ.biUnion T, j s := Finset.prod_pos fun s _ => hj s
  have h3 : ∀ i, ∃ N, x i ^ N ∈ Ideal.span (((Finset.univ.biUnion T).image
      (fun s => s ^ ((∏ s ∈ Finset.univ.biUnion T, j s) / j s)) : Finset A) : Set A) := by
    intro i
    refine Ideal.mem_radical_of_pow_mem (m := n i) (Ideal.span_le.2 (fun s hs => ?_) (hn i))
    exact ⟨_, Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hs⟩, rfl⟩))⟩
  choose N hN using h3
  refine ⟨_, w513829, _, Finset.univ.sup N, fun s hs => ?_, fun i => Ideal.pow_mem_of_pow_mem _ (hN i) (Finset.le_sup (Finset.mem_univ i))⟩
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
  have hd := Finset.dvd_prod_of_mem j hr
  have := hG _ (hj r) _ (Nat.div_pos (Nat.le_of_dvd w513829 hd) (hj r)) r (hm r hr)
  rwa [Nat.mul_div_cancel' hd] at this

theorem w510364 {k A : Type} [Field k] [CommRing A] [Algebra k A] (P : Ideal A) [P.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : A →ₐ[k] L), ∀ a, φ a = 0 ↔ a ∈ P :=
  ⟨P.ResidueField, inferInstance, inferInstance, IsScalarTower.toAlgHom k A _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩

theorem w084031 {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : MvPowerSeries σ K →ₐ[k] L) (x : K →ₐ[k] L)
    (hx : ∀ a, x a = φ (C a)) (i : σ) (h : IsAlgebraic x.fieldRange (φ (X i))) : φ (X i) = 0 := by
  by_contra h0
  obtain ⟨p, hp, w573381⟩ := h.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero h0)
  have hc : ∀ n, ∃ c, x c = (p.coeff n : L) := fun n => (p.coeff n).2
  choose c hc using hc
  have hu : IsUnit (∑ n ∈ Finset.range (p.natDegree + 1), C (c n) * X i ^ n : MvPowerSeries σ K) := by
    rw [isUnit_iff_constantCoeff, Finset.sum_range_succ']
    have : c 0 ≠ 0 := fun e => hp (Subtype.ext (by rw [← hc, e, map_zero]; rfl))
    simpa using this
  refine (hu.map φ).ne_zero ?_
  rw [Polynomial.aeval_eq_sum_range] at w573381
  rw [map_sum, ← w573381]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, ← hx, hc]
  rfl

theorem v957874 {F σ : Type} [Field F] [CharZero F] [DecidableEq σ] (s : MvPowerSeries σ F) (i : σ)
    (h : ∀ l α, coeff α (if l = i then 1 else 0 : MvPowerSeries σ F) = (α l + 1) * coeff (α + Finsupp.single l 1) s) :
    s = C (constantCoeff s) + X i := by
  ext β
  by_cases h0 : β = 0
  · subst h0; simp
  · obtain ⟨l, hl⟩ : ∃ l, β l ≠ 0 := by
      by_contra hc
      exact h0 (Finsupp.ext fun l => by_contra fun e => hc ⟨l, e⟩)
    obtain ⟨α, rfl⟩ : ∃ α, β = α + Finsupp.single l 1 :=
      ⟨β - Finsupp.single l 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hl))).symm⟩
    have := h l α
    have w713276 : ((α l : F) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    rw [map_add, coeff_C, if_neg h0, zero_add, coeff_X]
    by_cases hli : l = i
    · subst hli
      rw [if_pos rfl, coeff_one] at this
      by_cases ha : α = 0
      · subst ha; simpa using this.symm
      · rw [if_neg ha] at this
        rw [if_neg (by simpa using ha)]
        exact (mul_eq_zero.1 this.symm).resolve_left w713276
    · rw [if_neg hli, map_zero] at this
      rw [if_neg]
      · exact (mul_eq_zero.1 this.symm).resolve_left w713276
      · intro e
        have := DFunLike.congr_fun e l
        simp [Finsupp.single_apply, Ne.symm hli] at this

section sec
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (τ : F →ₐ[k] MvPowerSeries σ F)

theorem w516983 {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : Set.range u ⊆ U) : v762676 τ u c ∈ w380327 τ U := by
  refine ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (Set.range_comp_subset_range _ _).trans h, ?_⟩
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem w370546 {U V : Submodule k K} {s r : MvPowerSeries σ K} (hs : s ∈ w380327 τ (U : Set K)) (hr : r ∈ w380327 τ (V : Set K)) :
    s * r ∈ w380327 τ ((U * V :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := hs
  obtain ⟨m, v, d, w573381, rfl⟩ := hr
  have : v762676 τ u c * v762676 τ v d = v762676 τ (fun p : Fin n × Fin m => u p.1 * v p.2) (fun p => c p.1 * d p.2) := by
    simp only [v762676, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact w516983 τ _ _ (by rintro _ ⟨p, rfl⟩; exact Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (w573381 ⟨_, rfl⟩))

theorem w637111 {U : Submodule k K} {s : MvPowerSeries σ K} (hs : s ∈ w380327 τ (U : Set K)) (m : ℕ) :
    s ^ (m + 1) ∈ w380327 τ ((U ^ (m + 1) :) : Set K) := by
  induction m with
  | zero => simpa using hs
  | succ m ih => rw [pow_succ s, pow_succ U]; exact w370546 τ ih hs
end sec

theorem v182947 {K σ : Type} [Field K] {s : MvPowerSeries σ K} {a : ℕ} (h : (a : ℕ∞) ≤ s.order) (m : ℕ) : ((a * m : ℕ) : ℕ∞) ≤ (s ^ m).order := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ, Nat.cast_add]
    exact (add_le_add ih h).trans le_order_mul

theorem w266859 : w803620.w823793 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U hT _ a hI
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  refine w441847 (fun i => (X i : MvPowerSeries (Fin q) K)) (fun j => {s | s ∈ w380327 τ ((U ^ j :) : Set K) ∧ ((a * j : ℕ) : ℕ∞) ≤ s.order}) ?_ ?_
  · rintro j - m hm s ⟨h1, h2⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    refine ⟨?_, ?_⟩
    · rw [pow_mul]; exact w637111 τ h1 m
    · rw [← mul_assoc]; exact v182947 h2 _
  · intro P hP hG i
    obtain ⟨L, _, _, φ, hφ⟩ := w510364 (k := k) P
    let x : K →ₐ[k] L := φ.comp (IsScalarTower.toAlgHom k K _)
    let f : F →ₐ[k] L := φ.comp ((mapAlgHom (IsScalarTower.toAlgHom k F K)).comp τ)
    have hx : ∀ b, x b = φ (C b) := fun _ => rfl
    have hf : ∀ b, f b = φ (map (algebraMap F K) (τ b)) := fun _ => rfl
    have h1 := hI L x f (fun j hj n u c hu ho => by
      have := (hφ _).2 (hG j hj ⟨⟨n, u, c, hu, rfl⟩, ho⟩)
      simpa only [v762676, map_sum, map_mul, hx, hf] using this) (t i)
    have h2 : τ (t i) = C (t i) + X i := by
      have := v957874 (τ (t i)) i fun l α => by
        rw [← hT.w107538, hT.dual]
        split_ifs <;> simp
      rwa [hT.const] at this
    rw [hf, h2, map_add, map_add, map_C, map_X, ← hx] at h1
    have h3 : IsAlgebraic x.fieldRange (x (algebraMap F K (t i))) :=
      isAlgebraic_algebraMap (R := x.fieldRange) (A := L) ⟨_, _, rfl⟩
    exact (hφ _).1 (w084031 φ x hx i (by simpa using h1.sub h3))
end w803620.w432257
