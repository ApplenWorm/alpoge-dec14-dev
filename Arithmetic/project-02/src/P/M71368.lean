import P.M69287
import P.M41344
import P.M84581
import P.M40726

noncomputable section
open Module Filter IntermediateField
open scoped LaurentSeries
namespace w439130.w705092.w113691
open w439130.w705092.Field

namespace w229954

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w726005 {φ y : K} (hy : Transcendental k y)
    (h : IsAlgebraic (Algebra.adjoin k {φ}) y) : IsAlgebraic (Algebra.adjoin k {y}) φ := by
  by_contra hφ
  have h1 : AlgebraicIndependent k (fun o : Option Unit => o.elim φ fun _ => y) := by
    refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hy, ?_⟩
    rwa [Set.range_const]
  have h2 := (algebraicIndependent_equiv (Equiv.swap none (some ()))).2 h1
  have h3 := (AlgebraicIndependent.option_iff (x := fun _ : Unit => φ) (a := y)).1 (by
    convert h2 using 1
    funext o
    rcases o with _ | _ <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
  exact h3.2 (by rwa [Set.range_const])

theorem w084198 {φ y : K} [FiniteDimensional k⟮φ⟯ K] (hy : Transcendental k y) :
    FiniteDimensional k⟮y⟯ K := by
  have h : IsAlgebraic (Algebra.adjoin k {φ}) y := isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic y)
  have h' : IsIntegral k⟮y⟯ φ := (isAlgebraic_adjoin_iff.2 (w726005 hy h)).isIntegral
  have hle : k⟮φ⟯ ≤ (IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self _ φ)
  have := adjoin.finiteDimensional h'
  let _ := (inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k⟮φ⟯ ((IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k) K :=
    .of_algebraMap_eq fun _ => rfl
  have : Module.Finite ((IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k) K :=
    .of_restrictScalars_finite k⟮φ⟯ _ K
  have : Module.Finite (IntermediateField.adjoin k⟮y⟯ {φ}) K := this
  exact Module.Finite.trans (IntermediateField.adjoin k⟮y⟯ {φ}) K

theorem w482734 (S : AddSubmonoid ℕ) {a : ℕ} (ha : a ∈ S) (ha' : a + 1 ∈ S) : {i | i ∉ S}.Finite := by
  refine (Set.finite_Iio (a * a)).subset fun i hi => ?_
  by_contra hlt
  simp only [Set.mem_Iio, not_lt] at hlt
  have key : (i / a - i % a) • a + (i % a) • (a + 1) = i := by
    rcases a.eq_zero_or_pos with rfl | h0
    · simp
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt i h0).le.trans ((Nat.le_div_iff_mul_le h0).2 hlt))
    have := Nat.div_add_mod i a
    rw [hc] at this ⊢
    simp only [smul_eq_mul, Nat.add_sub_cancel_left]
    linarith
  exact hi (key ▸ add_mem (nsmul_mem ha _) (nsmul_mem ha' _))

variable (j : K →ₐ[k] k⸨X⸩)

include j in
theorem w057201 {x : K} (hx : IsIntegral k x) : 0 ≤ (j x).order := by
  obtain ⟨Q, hQ⟩ := w548217 j
  have h0 : IsIntegral (Algebra.adjoin k {(0 : K)}) x := hx.tower_top
  exact (hQ x).1 ((w856997 (k := k) 0 x).1 h0 Q (fun a => (hQ _).2 (w233286 j a).ge)
    ((hQ 0).2 (by simp)))

include j in
theorem w419950 {x : K} (hx : IsIntegral k x) : x ∈ (algebraMap k K).range := by
  obtain ⟨a, rfl | h⟩ := w065115 j (w057201 j hx)
  · exact ⟨a, rfl⟩
  have hi : IsIntegral k (x - algebraMap k K a) := hx.sub isIntegral_algebraMap
  have := w057201 j hi.isAlgebraic.inv.isIntegral
  rw [w205033] at this
  omega

theorem w458831 {y : K} (hy : (j y).order ≠ 0) : Transcendental k y := fun ha =>
  hy (by obtain ⟨a, rfl⟩ := w419950 j ha.isIntegral; exact w233286 j a)

include j in
theorem w779640 {f : K} (hf : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → f ∈ P) :
    f ∈ (algebraMap k K).range := by
  have : Algebra.IsIntegral k (Algebra.adjoin k {(0 : K)}) :=
    Algebra.IsIntegral.adjoin fun x hx => hx ▸ isIntegral_zero
  exact w419950 j (isIntegral_trans f ((w856997 0 f).2 fun P hP _ => hf P hP))

theorem w671805 : (∀ y, y ∈ w801563 j ↔ ∃ f, w096939 j f ∧ j f = y) ∧
    ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ P := by
  refine ⟨fun y => ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => Algebra.subset_adjoin ⟨f, hf, e⟩⟩,
    fun P hk hP y hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap a => exact ⟨algebraMap k K a, fun P h _ => h a, j.commutes a⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f + h, fun P a b => P.add_mem _ _ (hf P a b) (hh P a b), map_add j f h⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f * h, fun P a b => P.mul_mem _ _ (hf P a b) (hh P a b), map_mul j f h⟩
  · obtain ⟨a, rfl | ha⟩ := w065115 j hy
    · exact hk a
    obtain h | h := P.mem_or_inv_mem (y - algebraMap k K a)
    · simpa using P.add_mem _ _ h (hk a)
    · have := hP _ h
      rw [w205033] at this
      omega

theorem w603454 {f : K} (hf : w096939 j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := w779640 j (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact (w671805 j).2 P hP (fun z w138866 => not_lt.1 fun h => hz ⟨z, w138866, h⟩) _ (not_le.1 h).le
  exact h (w233286 j a).le

theorem w313394 [PerfectField k] (cl : v251379) (sl : w084354.v494048) {φ t : K}
    [FiniteDimensional k⟮φ⟯ K] (ht : (j t).order = 1) : ∃ y, w096939 j y ∧ (j y).order < 0 := by
  by_contra! hno
  have h1 := w458831 j (y := t) (by omega)
  have h0 := w458831 j (y := t⁻¹) (by rw [w205033]; omega)
  have := w084198 (φ := φ) h1
  have : FiniteDimensional k⟮t⁻¹⟯ K := w084198 (φ := φ) h0
  obtain ⟨c, hc⟩ := sl k K t⁻¹ h0 ‹_›
  rw [show k⟮t⁻¹⟯ = k⟮t⟯ from le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))] at hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c + 1 < m := ⟨c.toNat + 2, by omega⟩
  have key : ((m * finrank k⟮t⟯ K : ℕ) : ℤ) ≤ finrank k (w146028 k t⁻¹ m) + c := by
    push_cast
    linarith [(abs_le.1 (hc m)).1]
  obtain ⟨z, hz, hzt, w138866⟩ := w606177 cl j h1 ht
  obtain ⟨W, _, hW, w638893⟩ := w692841 h1 m
  obtain ⟨Q, hQ⟩ := w548217 j
  have hL := (cl k K t⁻¹ h0 ‹_›).2.2.2.1 m
  rw [inv_inv] at hL
  simp only [inv_pow, div_inv_eq_mul] at hL
  have hn : m ≤ m * finrank k⟮t⟯ K := Nat.le_mul_of_pos_right _ finrank_pos
  have : FiniteDimensional k (w146028 k t⁻¹ m) := .of_finrank_pos (by omega)
  have it : IsIntegral (Algebra.adjoin k {t}) t :=
    isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))
  let R := (integralClosure (Algebra.adjoin k {t}) K).toSubmodule.restrictScalars k
  let T := R.mkQ ∘ₗ (w146028 k t⁻¹ m).subtype.coprod
    (Fintype.linearCombination k fun i : Fin m => z ^ (i.1 + 1))
  have hr : LinearMap.range T ≤ W.map R.mkQ := by
    rintro _ ⟨⟨f, c⟩, rfl⟩
    obtain ⟨w, hw, h⟩ := w638893 (f.1 + ∑ i, c i • z ^ (i.1 + 1)) (by
      rw [add_mul, Finset.sum_mul]
      refine ((hL _).1 f.2).2.add (IsIntegral.sum _ fun i _ => ?_)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt i.2
      rw [smul_mul_assoc, show z ^ (i.1 + 1) * t ^ m = (z * t) ^ (i.1 + 1) * t ^ d by
        rw [congrArg (t ^ ·) hd]; ring]
      exact R.smul_mem _ ((hzt.pow _).mul (it.pow _)))
    exact ⟨w, hw, ((Submodule.Quotient.eq _).2 h).symm⟩
  have hk : LinearMap.ker T ≤ k ∙ (⟨1, (hL 1).2 ⟨isIntegral_one, isIntegral_one.mul (it.pow m)⟩⟩, 0) := by
    rintro ⟨f, c⟩ h
    have h := (w856997 t (f.1 + ∑ i, c i • z ^ (i.1 + 1))).1 ((Submodule.Quotient.mk_eq_zero R).1 h)
    have hf : w096939 j f.1 := fun P hP hy => (P.mem_or_inv_mem t).elim (fun htP => (add_mem_cancel_right
      (sum_mem fun i _ => (Algebra.smul_def (c i) (z ^ (i.1 + 1))).symm ▸ mul_mem (hP _)
        (pow_mem (w138866 P hP htP hy) _))).1 (h P hP htP)) ((w856997 _ _).1 ((hL _).1 f.2).1 P hP)
    obtain ⟨a, ha⟩ := w779640 j (f := f.1) fun P hP => by
      by_cases! hy : ∃ y ∈ P, (j y).order < 0
      exacts [hf P hP hy, (w671805 j).2 P hP hy _ (hno _ hf)]
    have hk (a : k) : algebraMap k K a ∈ Q := (hQ _).2 (w233286 j a).ge
    obtain rfl := w609286 hk (z := z) (by rw [hQ]; omega) c
      (by simpa using sub_mem (h Q hk ((hQ _).2 (by omega))) ((hQ _).2 (hno _ hf)))
    exact Submodule.mem_span_singleton.2 ⟨a, Prod.ext (Subtype.ext (by simp [← ha, Algebra.smul_def])) (by simp)⟩
  have e := T.finrank_range_add_finrank_ker
  have h4 := (Submodule.finrank_mono hr).trans (Submodule.finrank_map_le _ _)
  have h5 := (Submodule.finrank_mono hk).trans (finrank_span_le_card _)
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin, Set.toFinset_singleton,
    Finset.card_singleton] at e h5
  omega

end w229954

open w229954 in
theorem w328122 : w584875 := by
  intro b k K _ _ _ _ φ j _ ⟨t, ht⟩
  obtain ⟨hr, -⟩ := w671805 j
  obtain ⟨y, hy, h⟩ := w313394 j b.closure b.slope (φ := φ) ht
  have w592256 := w458831 j (y := y) h.ne
  have hfd := w084198 (φ := φ) w592256
  obtain ⟨-, hD, hF, -, -⟩ := b.closure k K y w592256 hfd
  have off := w402279 hy h
  have w348245 : ∀ f, ∃ c ≠ 0, w096939 j c ∧ w096939 j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, w096939 j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := w603454 j hf; omega⟩
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, w096939 j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, w085608, e⟩ ⟨f', hf', w176980, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero w085608 w176980, by rw [w962864 j w085608 w176980, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := w348245 t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  have ha' := w962864 j c0 t0
  have hfin := w482734 S (a := a) ⟨_, hct, mul_ne_zero c0 t0, ha⟩ ⟨c, hc, c0, by omega⟩
  have w328243 : {i : ℕ | ∀ z ∈ w801563 j, z.order ≠ -(i : ℤ)} = {i | i ∉ S} := by
    refine Set.ext fun i => ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | w085608
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, w085608, e⟩
  refine ⟨{i | i ∉ S}.ncard, (b.w199792 k K _ j (w801563 j) ⟨fun z hz => ?_, ?_⟩
    (w468740 hr hy h inferInstance) ⟨fun z hz => ?_, fun f => ?_⟩).1⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact w603454 j hf
  · rw [w328243, hfin.cast_ncard_eq]
  · obtain ⟨f, -, rfl⟩ := (hr z).1 hz
    exact ⟨f, rfl⟩
  · obtain ⟨c, c0, hc, hcf⟩ := w348245 f
    refine ⟨j c, (hr _).2 ⟨c, hc, rfl⟩, (map_ne_zero j).2 c0, ?_⟩
    rw [← map_mul]
    exact (hr _).2 ⟨_, hcf, rfl⟩

end w439130.w705092.w113691
