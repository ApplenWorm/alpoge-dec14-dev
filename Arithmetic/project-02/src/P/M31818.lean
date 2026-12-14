import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

section w179909
open scoped LaurentSeries
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w998737 {x y : k⸨X⸩} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have h1 := HahnSeries.coeff_mul_order_add_order x y
    rwa [← h, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, show x.order = 0 by omega,
      show y.order = 0 by omega] at h1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [HahnSeries.coeff_eq_zero_of_lt_order (HahnSeries.order_mul hx0 hy0 ▸ h)]
  rcases show 0 < x.order ∨ 0 < y.order by omega with h | h <;>
    simp [HahnSeries.coeff_eq_zero_of_lt_order h]

theorem w093228 (j : K →ₐ[k] k⸨X⸩) {f h : K} (hf : f ≠ 0) (hh : h ≠ 0) :
    (j (f * h)).order = (j f).order + (j h).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 hf) ((map_ne_zero j).2 hh)]

theorem w401212 (j : K →ₐ[k] k⸨X⸩) (f : K) : (j f⁻¹).order = -(j f).order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · have := w093228 j hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega

theorem w761948 (x : k⸨X⸩) : 0 ≤ x.order ↔ ∀ i < 0, x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

theorem w113393 (j : K →ₐ[k] k⸨X⸩) :
    ∃ P : ValuationSubring K, ∀ y, y ∈ P ↔ 0 ≤ (j y).order := by
  refine ⟨⟨{ carrier := {y | 0 ≤ (j y).order}
             mul_mem' := fun {a b} ha hb => ?_
             one_mem' := by simp
             add_mem' := fun {a b} ha hb => ?_
             zero_mem' := by simp
             neg_mem' := fun {a} ha => by simpa using ha }, fun x => ?_⟩, fun _ => Iff.rfl⟩
  · obtain rfl | h := eq_or_ne a 0
    · simp
    obtain rfl | h' := eq_or_ne b 0
    · simp
    exact (add_nonneg ha hb).trans_eq (w093228 j h h').symm
  · simp only [Set.mem_ofPred_eq, w761948] at ha hb ⊢
    intro i hi
    simp [ha i hi, hb i hi]
  · change 0 ≤ (j x).order ∨ 0 ≤ (j x⁻¹).order
    rw [w401212]
    omega


theorem w861369 {R S E : Type} [CommRing R] [CommRing S] [Field E] [Algebra R E]
    [Algebra S E] {A : Subalgebra R E} {B : Subalgebra S E} (h : ∀ x, x ∈ A → x ∈ B) {f : E}
    (hf : IsIntegral A f) : IsIntegral B f :=
  IsIntegral.map_of_comp_eq (S := E) (T := B) (U := E)
    { toFun := fun x => ⟨x.1, h _ x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl } (RingHom.id E) (RingHom.ext fun _ => rfl) hf

theorem w023621 {F E : Type} [Field F] [Field E] [Algebra F E] (O : ValuationSubring F)
    (j : E →ₐ[F] F⸨X⸩) {ψ : E} (hψ : 0 < (j ψ).order) {b : E}
    (hb : IsIntegral (Algebra.adjoin O {ψ}) b) : 0 ≤ (j b).order ∧ (j b).coeff 0 ∈ O := by
  obtain ⟨P, hP⟩ := w113393 j
  let ev : P →+* F :=
    { toFun := fun y => (j y).coeff 0
      map_one' := by simp
      map_mul' := fun a b => by simpa using w998737 ((hP _).1 a.2) ((hP _).1 b.2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let S : Subring E := (O.toSubring.comap ev).map P.subtype
  have hS : ∀ x, x ∈ Algebra.adjoin O {ψ} → x ∈ S := by
    intro x hx
    rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure] at hx
    refine (Subring.closure_le.2 ?_) hx
    rintro x (⟨c, rfl⟩ | hx)
    · have hc : algebraMap O E c ∈ P := (hP _).2 (by
        rw [show algebraMap O E c = algebraMap F E c from rfl, j.commutes,
          w541206.w752861]
        exact HahnSeries.order_C.ge)
      refine Subring.mem_map.2 ⟨⟨_, hc⟩, ?_, rfl⟩
      show (j (algebraMap F E c)).coeff 0 ∈ O
      rw [j.commutes, w541206.w752861, HahnSeries.coeff_single_same]
      exact c.2
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine Subring.mem_map.2 ⟨⟨_, (hP _).2 hψ.le⟩, ?_, rfl⟩
      show (j x).coeff 0 ∈ O
      rw [HahnSeries.coeff_eq_zero_of_lt_order hψ]
      exact O.zero_mem
  have hSP : ∀ x, x ∈ S → x ∈ P := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  let e : Algebra.adjoin O {ψ} →+* P :=
    { toFun := fun x => ⟨x.1, hSP _ (hS _ x.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have w523364 : b ∈ P := by
    have h1 : IsIntegral P b :=
      IsIntegral.map_of_comp_eq e (RingHom.id E) (RingHom.ext fun _ => rfl) hb
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
    exact hy ▸ y.2
  have w441559 : ∀ x, ev (e x) ∈ O := by
    intro x
    obtain ⟨y, hy, hyx⟩ := hS _ x.2
    have : e x = y := Subtype.ext hyx.symm
    rw [this]
    exact hy
  let e2 : Algebra.adjoin O {ψ} →+* O := (ev.comp e).codRestrict O w441559
  obtain ⟨p, w527694, hp⟩ := hb
  have key : Polynomial.eval₂ (algebraMap O F) (ev ⟨b, w523364⟩) (p.map e2) = 0 := by
    rw [Polynomial.eval₂_map,
      show (algebraMap O F).comp e2 = ev.comp e from RingHom.ext fun _ => rfl,
      ← Polynomial.hom_eval₂]
    have h0 : Polynomial.eval₂ e ⟨b, w523364⟩ p = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ p e P.subtype ⟨b, w523364⟩
      rw [show P.subtype.comp e = algebraMap (Algebra.adjoin O {ψ}) E from RingHom.ext fun _ => rfl]
        at this
      exact this.trans hp
    rw [h0, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨_, w527694.map e2, key⟩
  refine ⟨(hP _).1 w523364, ?_⟩
  rw [show (j b).coeff 0 = ev ⟨b, w523364⟩ from rfl, ← hy]
  exact y.2

end w179909
theorem w146041 : w763884 := by
  intro hB hS F K _ _ _ _ g w O j hO hg ht V φ hφ
  obtain ⟨⟨κ, L, _, _, _, ρ, hV, hρ, hc, hL, w133902, w795580⟩, hoff, w472461⟩ := hφ
  let D : w705092.Field.v760493 F K g :=
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ,
      mem := fun a => ⟨hO a, hV a⟩, w069986 := hρ, constants := hc, w236986 := ⟨hg, hL⟩,
      regular := ⟨w133902, w795580⟩ }
  obtain ⟨-, -, w107972, hint⟩ := hB.regular F K g D
  have w096076 := (hint φ.1 (Set.mem_insert _ _)).2
  obtain ⟨-, -, w005232⟩ := hS F K g j hg ht φ.1 (-(j φ.1).order).toNat hoff (by omega) (by omega)
  have w789555 : (Algebra.adjoin O {φ.1}).toSubring =
      (Algebra.adjoin O.toSubring {φ.1}).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Algebra.adjoin_eq_ring_closure]
    rfl
  have h1 : ∀ f, f ∈ v911682 O φ.1 ↔ Field.w096939 j f ∧ f ∈ V := by
    intro f
    have e1 : IsIntegral (Algebra.adjoin O {φ.1}) f ↔
        IsIntegral (Algebra.adjoin O.toSubring {φ.1}) f :=
      ⟨w861369 fun x hx => by
          rw [← Subalgebra.mem_toSubring, ← w789555]; exact hx,
        w861369 fun x hx => by
          rw [← Subalgebra.mem_toSubring, w789555]; exact hx⟩
    rw [show f ∈ v911682 O φ.1 ↔ IsIntegral (Algebra.adjoin O {φ.1}) f from Iff.rfl, e1]
    exact (w096076 f).trans ⟨fun h => ⟨(w005232 f).1 h.2, h.1⟩, fun h => ⟨h.2, (w005232 f).2 h.1⟩⟩
  have h3 : ∀ f ∈ v911682 F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ v911682 O φ.1 := by
    intro f hf
    have hfo : Field.w096939 j f := (w005232 f).1 hf
    by_cases w118556 : f ∈ V
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact (h1 f).2 ⟨hfo, w118556⟩⟩
    obtain ⟨a, ha⟩ := w107972 f
    have hv1 : 1 < V.valuation f := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]
      exact w118556
    have w611282 : algebraMap F K a ∉ V := by
      rw [← ValuationSubring.valuation_le_one_iff, not_le]
      exact ha ▸ hv1
    have hwa : 1 < w a := by
      rw [← not_le]
      exact fun h => w611282 ((hV a).2 h)
    have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at hwa
    have w278159 : a⁻¹ ∈ O := by
      rw [hO, map_inv₀]
      exact inv_le_one_of_one_le₀ hwa.le
    refine ⟨⟨a⁻¹, w278159⟩, fun h => inv_ne_zero ha0 (congrArg Subtype.val h), (h1 _).2 ⟨?_, ?_⟩⟩
    · intro P hPc w595624
      rw [Algebra.smul_def]
      exact mul_mem (hPc _) (hfo P hPc w595624)
    · rw [Algebra.smul_def, ← ValuationSubring.valuation_le_one_iff, map_mul]
      show V.valuation (algebraMap F K a⁻¹) * V.valuation f ≤ 1
      rw [map_inv₀ (algebraMap F K), Valuation.map_inv, ← ha,
        inv_mul_cancel₀ (zero_lt_one.trans hv1).ne']
  refine ⟨h1, ?_, h3, ?_⟩
  · apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      exact (w005232 x).2 ((h1 x).1 hx).1
    · intro f hf
      obtain ⟨a, ha0, haf⟩ := h3 f hf
      have w485610 : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
      have hf' : f = (a : F)⁻¹ • (a • f) := by
        rw [show a • f = (a : F) • f from rfl, smul_smul, inv_mul_cancel₀ w485610, one_smul]
      rw [hf']
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin haf) _
  · have hψ : 0 < (j φ.1⁻¹).order := by
      rw [w401212]
      omega
    refine ⟨{ toFun := fun b => ⟨(j b.1).coeff 0, (w023621 O j hψ b.2).2⟩
              map_one' := Subtype.ext (by show (j 1).coeff 0 = 1; simp)
              map_mul' := fun a b => Subtype.ext (by
                show (j (a.1 * b.1)).coeff 0 = (j a.1).coeff 0 * (j b.1).coeff 0
                rw [map_mul]
                exact w998737 (w023621 O j hψ a.2).1
                  (w023621 O j hψ b.2).1)
              map_zero' := Subtype.ext (by show (j 0).coeff 0 = 0; simp)
              map_add' := fun a b => Subtype.ext (by
                show (j (a.1 + b.1)).coeff 0 = (j a.1).coeff 0 + (j b.1).coeff 0
                simp)
              commutes' := fun c => Subtype.ext (by
                show (j (algebraMap F K c)).coeff 0 = c
                rw [j.commutes, w541206.w752861, HahnSeries.coeff_single_same]) },
      fun b => ⟨(w023621 O j hψ b.2).1, rfl⟩⟩

end w439130.w285463
