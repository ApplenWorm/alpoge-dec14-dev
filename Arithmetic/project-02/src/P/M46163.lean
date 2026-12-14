import P.M42263

noncomputable section

namespace w439130.w285463



namespace w072640
open w705092 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem v944768 {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ w108540 F m (W : Set K)) : w • ω ∈ w108540 F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem v857113 (m : ℕ) (t s : K) :
    s • v440608 F m (D F K t) ∈ w108540 F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem w977984 (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem w230316 (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem w951931 (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  w230316 W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem w773700 (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (w801563 j) F⸨X⸩ :=
  Submodule.span (w801563 j) (Set.range fun a : Fin m → w801563 j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem w409946 (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (w801563 j)
      (Set.range fun a : w801563 j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (w409946 j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem w884655 (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : w801563 j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (w462571 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • v440608 F m (D F K t))
    (W : ValuationSubring K) (w511750 : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • v440608 F m (D F K t) ∈ w108540 F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf w410702 using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← w410702 i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← w462571 d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => w511750 (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, w410702⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← w410702, map_mul, mul_assoc]
    · rw [mul_smul]; exact v944768 W (w511750 hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w215929 (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ w801563 j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (w462571 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • v440608 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • v440608 F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • v440608 F m (D F K t) ∈ w108540 F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (v440608 F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • v440608 F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ w108540 F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, w573381, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, w573381, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, w919135, hscv, w758366⟩ := hloc c hc
    choose w592866 w125469 hsuv w789576 using fun i => hloc (u i) (hu i)
    have w934327 : (∏ i, w592866 i) ∈ R := Subalgebra.prod_mem R fun i _ => w125469 i
    set w277002 := sc * ∏ i, w592866 i with w055743
    have w404674 : w277002 ∈ R := R.mul_mem w919135 w934327
    have w367399 : W.valuation w277002 = 1 := by
      rw [w055743, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have w999694 : w277002 * c ∈ R := by
      rw [w055743, mul_right_comm]; exact R.mul_mem w758366 w934327
    have w760892 : ∀ i, w277002 * u i ∈ R := by
      intro i
      rw [w055743, ← Finset.mul_prod_erase Finset.univ w592866 (Finset.mem_univ i)]
      have : sc * (w592866 i * ∏ k ∈ Finset.univ.erase i, w592866 k) * u i =
          (w592866 i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, w592866 k) := by ring
      rw [this]
      exact R.mul_mem (w789576 i) (R.mul_mem w919135 (Subalgebra.prod_mem R fun k _ => w125469 k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep w277002
    choose w070244 w429416 using fun i => hsep (w277002 * u i)
    have hrel : ∀ i, w277002 ^ 2 * d i = w277002 * w070244 i - w277002 * u i * e0 := by
      intro i
      have h1 : D F K (w277002 * u i) = (w277002 * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((w429416 i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • v440608 F m (D F K t) := by
        simp_rw [hd]; rw [w462571, smul_smul]
      rw [this, he]
    refine ⟨w277002 * w277002 ^ (2 * m), R.mul_mem w404674 (R.pow_mem w404674 _), by
      rw [map_mul, map_pow, w367399, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (w277002 ^ 2 * d i) * dt ∈ Submodule.span (w801563 j)
        (Set.range fun a : w801563 j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (w277002 ^ 2 * d i) * dt =
          (⟨j w277002, hRA _ w404674⟩ : w801563 j) • LaurentSeries.derivative F (j (w277002 * u i)) -
          (⟨j (w277002 * u i), hRA _ (w760892 i)⟩ : w801563 j) • LaurentSeries.derivative F (j w277002) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (w429416 i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (w760892 i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ w404674⟩, rfl⟩))
    have w728137 := w409946 j m _ hfac
    have : j (w277002 * w277002 ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (w277002 * c), hRA _ w999694⟩ : w801563 j) • ∏ i : Fin m, j (w277002 ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ w728137
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w747348, hb1, hv1, h1⟩ := hx
    obtain ⟨w583709, hb2, w291978, h2⟩ := hy
    refine ⟨w747348 * w583709, R.mul_mem hb1 hb2, by rw [map_mul, hv1, w291978, one_mul], ?_⟩
    have : j (w747348 * w583709 * e.symm (x + y)) * dt ^ m =
        (⟨j w583709, hRA _ hb2⟩ : w801563 j) • (j (w747348 * e.symm x) * dt ^ m) +
        (⟨j w747348, hRA _ hb1⟩ : w801563 j) • (j (w583709 * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, w573381, h⟩ := hx
    refine ⟨b, hb, w573381, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (w801563 j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w888921 (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (w257393 : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (w477187 : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (w168167 : IsCoatom W) (w713276 : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply w713276
  have w586463 : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (w257393 (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, w457901, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, w457901⟩ ≠ 0 := fun h0 => hcon ⟨b, w457901⟩ h0 hbv
    have hav := w951931 P' w257393 ha
    have w523364 : P'.valuation b = 1 := by
      have h := hP' ⟨b, w457901⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have w055743 : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (w586463 ⟨_, hbg⟩) (w977984 P' w523364)
  exact ((w168167.le_iff.1 hle).resolve_left w477187).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem v969489 (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ w439130.w705092.Field.w096939 j f)
    (hA : ∀ y, y ∈ w801563 j ↔ ∃ f, w439130.w705092.Field.w096939 j f ∧ j f = y)
    (w257393 : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, w439130.w705092.Field.w096939 j y ∧ (j y).order < 0)
    (w547309 : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (w225198 : ∃ w492572 : ValuationSubring K, Over F w492572 ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ w492572)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (w462571 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • v440608 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • v440608 F m (D F K t))
    (hreg : ∀ s : K, s • v440608 F m (D F K t) ∈ w108540 F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → w801563 j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : w801563 j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    w939771 m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • v440608 F m (D F K t) ∈ w108540 F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ w801563 j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : w801563 j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] w801563 j := (j.comp R.val).codRestrict (w801563 j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : w801563 j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have w532583 : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have w586463 : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (w532583 i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, w096621, w281160⟩ := hy
  have hyR : y ∈ R := (hR y).2 w096621
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := w773700 (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd w281160 (not_lt.2 this)
  have w730649 : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := w532583 i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      w230316 _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have w253186 : Function.Injective j := j.toRingHom.injective
  have w066211 : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨w639332, N, hN⟩
    let w085608 : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have w029106 : ∀ i, χ i (ι w085608) = 0 := fun i => by
      show κ i w085608 = 0
      simp only [w085608, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have w806340 : (w085608 : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [w066211]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      w884655 j t m R hsurj hsep hch w462571 ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι w085608) w029106)
    rw [hι] at hg
    have w542003 : j (w085608 : K) ≠ 0 := (map_ne_zero_iff _ w253186).2 w806340
    have hη : η = j (g / (w085608 : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (w085608 : K) ^ N, hη, fun W w325611 w143720 => ?_⟩
    set s := g / (w085608 : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have w511750 : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W w143720 hneg
      by_cases w713667 : W = ⊤
      · subst w713667; exact v857113 m t s
      obtain ⟨hloc, w168167⟩ := w257393 W w511750
      have w217862 : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        w888921 R W (P i) (κ i) (hP i).1 (w532583 i) (w730649 i) hloc (w168167 w713667)
          (fun h => w325611 ⟨i, h.symm⟩)
      choose w379032 w001124 w419796 using w217862
      let f : R := ∏ i, w379032 i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, w379032 i : R) : K) = 1
        rw [w066211, map_prod]
        exact Finset.prod_eq_one fun i _ => w419796 i
      have w426660 : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (w001124 i)
      obtain ⟨g', hg', w110178⟩ := w884655 j t m R hsurj hsep hch w462571 W w511750 _ (hN (ι f) w426660)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have w988809 : g' = (f : K) ^ N * s :=
        w253186 (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have w260546 : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • v440608 F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • v440608 F m (D F K t)) := by
        rw [w988809, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ w260546)]
      rw [hs]
      refine v944768 W (w977984 W ?_) w110178
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have w093900 : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => w547309 W w143720 hneg f h⟩
      rw [w093900, hreg]
      rw [← hη]
      exact w639332
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨w492572, w643377, w547309⟩ := w225198
    have w529309 : w492572 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := w586463 i ⟨y, hyR⟩
      rw [hi, ← w547309] at this
      exact absurd w281160 (not_lt.2 this)
    have w777178 : (w492572 : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (w547309 f).symm
    have w639332 := hs w492572 w529309 w643377
    rw [w777178, hreg] at w639332
    refine ⟨w639332, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W w511750 w325611 =>
      w215929 j t m R hRA hsep hinj hch w462571 hbij W (w257393 W w511750).1 s
        (hs W w325611 fun c => w511750 (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, w457901, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => w730649 i hi)
      intro h
      have w577920 : (⟨b, w457901⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at w577920
      have : b = 0 := congrArg Subtype.val w577920
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, w513829⟩ => ?_
      by_cases w632629 : J = ⊥
      · exact absurd (eq_bot_iff.2 (w632629 ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, w513829, w632629⟩
      let w847231 := (v.valuation K).valuationSubring
      have w078722 : (R : Set K) ⊆ w847231 := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, w847231.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, w847231.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases w958698 : w847231 ∈ Set.range P
      · obtain ⟨i, hi⟩ := w958698
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := w532583 i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, w457901, hbv, hb⟩ := hlocal w847231 w078722 w958698
        exact absurd (hIJ (show (⟨b, w457901⟩ : R) ∈ I from hb)) (hJ2 ⟨b, w457901⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, w410702⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext w410702
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, w410702] at h
    exact h

end

end w072640

theorem w072640 : w463960 := by
  intro hG hPow w436837 _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have w498694 : v510282 F K := hK.1
  obtain ⟨hfin, -, w083929⟩ := hG.w572472 F K w498694
  have w608971 : w903725 F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have w881177 := w083929 t w608971
  obtain ⟨hbij, w462571⟩ := hPow F K w498694 t m w608971
  obtain ⟨hdt, hch⟩ := w436837 F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : w705092.w782387 F K (Module.finrank F (w097822 F K)) :=
    ((hG.w290286 F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, w547309⟩ := hG.w160900 F K _ j hgen hz
  obtain ⟨y, w096621, w281160⟩ := hG.w370232 F K _ j hgen hz
  have w722440 : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := w072640.w773700 (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd w281160 (not_lt.2 this)
  obtain ⟨hcov, w230577, -⟩ := hG.w238180 F K w498694 y w722440
  have w673464 := hcov.1.w535623
  have hfr := hcov.1.fraction
  have w699195 := hG.w380585 K (w439130.w285463.v911682 F y).toSubring w673464 hfr
  have hyR : y ∈ w439130.w285463.v911682 F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ w439130.w285463.v911682 F y ↔ w439130.w705092.Field.w096939 j f := by
    intro f
    constructor
    · intro hf Q hQF w074911
      exact (w230577 Q hQF).2 (w096621 Q hQF w074911) hf
    · intro hf
      refine w699195.1 _ le_rfl f fun W hW => ?_
      have w143720 : Over F W := fun c => hW ((w439130.w285463.v911682 F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W w143720 hneg
      · push Not at hneg
        exact absurd w281160 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨w492572, w940984, w602239⟩ := (hG.w142637 F K).2 j
  exact w072640.v969489 j t m (w439130.w285463.v911682 F y) hR hA
    (fun W w511750 => ⟨(w699195.2.2 W w511750).1, fun h => ((w699195.2.2 W w511750).2 h).2⟩)
    ⟨y, w096621, w281160⟩ w547309 ⟨w492572, w940984.1, w602239⟩
    (fun u => (w881177.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => w881177.1 h)
    (fun u d h => (hch u d).1 h) hdt w462571 hbij hreg n χ P hP η

end w439130.w285463
