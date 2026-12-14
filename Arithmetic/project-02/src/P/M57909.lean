import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.v651840

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

section Map

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w563119 {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S : Set W} {y : W}
    (hy : y ∈ Submodule.span (V.comap (algebraMap F K)) S) : M y ∈ Submodule.span V (M '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | smul c z _ hz =>
    have hc : algebraMap F K c ∈ V := c.2
    have h1 : c • z = (c : F) • z := (algebraMap_smul F c z).symm
    have h2 : algebraMap F K c • M z = (⟨algebraMap F K c, hc⟩ : V) • M z :=
      algebraMap_smul K (⟨algebraMap F K c, hc⟩ : V) (M z)
    rw [h1, hM, h2]
    exact Submodule.smul_mem _ _ hz

theorem w772925 {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S T : Set W}
    (h : Submodule.span (V.comap (algebraMap F K)) S = Submodule.span (V.comap (algebraMap F K)) T) :
    Submodule.span V (M '' S) = Submodule.span V (M '' T) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact w563119 V M hM (h ▸ Submodule.subset_span hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact w563119 V M hM (h.symm ▸ Submodule.subset_span hs)

variable (F K) in
def w329046 (ρ : ℕ) : w467740 F ρ →+ w467740 K ρ where
  toFun g := (fun j => algebraMap F K (g.1 j), algebraMap F K g.2)
  map_zero' := Prod.ext (funext fun j => by simp) (by simp)
  map_add' g g' := Prod.ext (funext fun j => by simp) (by simp)

theorem w068430 {ρ : ℕ} (c : F) (g : w467740 F ρ) : w329046 F K ρ (c • g) = algebraMap F K c • w329046 F K ρ g :=
  Prod.ext (funext fun j => by simp [w329046, Algebra.smul_def]) (by simp [w329046, Algebra.smul_def])

variable (F K) in
def w084486 : F × F →+ K × K :=
  AddMonoidHom.prodMap (algebraMap F K).toAddMonoidHom (algebraMap F K).toAddMonoidHom

theorem w499814 (c : F) (g : F × F) : w084486 F K (c • g) = algebraMap F K c • w084486 F K g :=
  Prod.ext (by simp [w084486, Algebra.smul_def]) (by simp [w084486, Algebra.smul_def])

end Map

section w260015

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem v098148 {ρ : ℕ} {P Q : Set (Fin ρ → Ω)} {G : Finset (w467740 F ρ)} {V : ValuationSubring F} {u x σ : F}
    (h : v088177 P Q G V u x σ) : V.valuation σ = G.sup fun g => V.valuation g.2 := by
  obtain ⟨p, -, -, w, hs⟩ := h
  let π := LinearMap.snd V (Fin ρ → F) F
  have h1 : ∀ g ∈ G, V.valuation g.2 ≤ V.valuation σ := by
    intro g hg
    have hg' : g ∈ Submodule.span V (G : Set (w467740 F ρ)) := Submodule.subset_span hg
    rw [hs] at hg'
    have h2 : π g ∈ (Submodule.span V ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})).map π :=
      Submodule.mem_map_of_mem hg'
    rw [Submodule.map_span] at h2
    have h3 : Submodule.span V (π '' ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})) ≤
        Submodule.span V ((({σ} : Finset F)) : Set F) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨e, -, rfl⟩ | hz
      · simp [π, up]
      · rcases hz with rfl | rfl
        · simp [π, up]
        · exact Submodule.subset_span (by simp [π])
    have h4 := (w672283 V {σ} g.2).1 (h3 h2)
    simpa using h4
  have h5 : (w, σ) ∈ Submodule.span V (G : Set (w467740 F ρ)) := by
    rw [hs]; exact Submodule.subset_span (Or.inr (by simp))
  have w911673 : π (w, σ) ∈ (Submodule.span V (G : Set (w467740 F ρ))).map π := Submodule.mem_map_of_mem h5
  rw [Submodule.map_span] at w911673
  have h7 : π '' (G : Set (w467740 F ρ)) = ((G.image Prod.snd : Finset F) : Set F) := by
    simp [π, Finset.coe_image]
  rw [h7] at w911673
  have w376869 := (w672283 V (G.image Prod.snd) σ).1 w911673
  rw [Finset.sup_image] at w376869
  exact le_antisymm w376869 (Finset.sup_le h1)

end w260015

end w439130.w893729.v024315.v651840

namespace w439130.w893729.v024315.v651840

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

section Gen

variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra F K]

theorem w745041 (hG : w737261) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : (fun i : s => g i.1) ≠ 0) {u : F}
    (hu : (V.comap (algebraMap F K)).valuation u = s.sup fun i => (V.comap (algebraMap F K)).valuation (g i)) :
    v893965 (v500975 (algebraMap F K ∘ fun i : s => g i.1)) V (algebraMap F K u) := by
  have w713276 : (algebraMap F K ∘ fun i : s => g i.1) ≠ 0 := by
    intro h; apply hg; funext i; simpa using congrFun h i
  rw [(hG K V).2.2.2 _ _ _ w713276]
  obtain ⟨a, -, h1, h2⟩ := w745978 V (algebraMap F K) s g
  rw [(w972342 V (algebraMap F K) u a).1 (hu.trans h1), ← h2, Finset.univ_eq_attach]
  exact (Finset.sup_attach s _).symm

theorem w848266 (hG : w737261) [IsAlgClosed K] [Algebra Ω K] (V : ValuationSubring K) (t : Ω) (c : K) :
    v893965 (v892529 K t) V c ↔ V.valuation c = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [v892529, (hG K V).2.2.2 _ _ _ (by intro h; simpa using congrFun h 0)]
  simp [Fin.univ_succ]

variable [Algebra Ω F] [Algebra Ω K] [IsScalarTower Ω F K]

theorem w048137 {ρ : ℕ} (c : F) (e : Fin ρ → Ω) :
    w329046 F K ρ (c • up F e) = algebraMap F K c • up K e := by
  rw [w068430]
  congr 1
  exact Prod.ext (funext fun j => by simp [w329046, up, IsScalarTower.algebraMap_apply Ω F K]) (by simp [w329046, up])

theorem w433610 {ρ : ℕ} (κ : Fin ρ → Ω) (g : w467740 F ρ) : w687699 κ (w329046 F K ρ g) = w084486 F K (w687699 κ g) :=
  Prod.ext (by simp [w687699, w329046, w084486, Algebra.smul_def, map_sum, IsScalarTower.algebraMap_apply Ω F K]) rfl

theorem w712570 {a a' : F → F} {A A' : K → K}
    (h : ∀ φ, A (algebraMap F K φ) = algebraMap F K (a φ) ∧ A' (algebraMap F K φ) = algebraMap F K (a' φ))
    (s φ : F) : w084486 F K (s • v231836 a a' φ) = algebraMap F K s • v231836 A A' (algebraMap F K φ) :=
  Prod.ext (by simp [w084486, v231836, (h φ).1, Algebra.smul_def]) (by simp [w084486, v231836, (h φ).2, Algebra.smul_def])

end Gen

end w439130.w893729.v024315.v651840

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879 v651840
open scoped NNReal Classical Matrix

theorem w812641 : w623913 := by
  intro k w265582 hG w252477 w982678 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n d ν hA hF w057948 hball
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := k.w551985 hB
  have w223311 : w668408 E n d := (hF b₀).adm
  obtain ⟨⟨w308160, -⟩, hH⟩ := w252477 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d w223311
  have hcomap : ∀ (b : w267866 L t) (V : ValuationSubring K), w165908 b.1 V → w165908 b.1 (V.comap (algebraMap F K)) :=
    fun b V hV a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV a ha
  have key : ∀ (b : w267866 L t) (V : ValuationSubring K), w165908 b.1 V → ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧
      v893965 (w930378 K d) V (algebraMap F K u) ∧
      v893965 (w809109 t K E) V (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ∧
      v893965 (-v516306 t K E d) V (algebraMap F K x) ∧ algebraMap F K x ∈ V ∧
      v088177 {v | ν b v ≤ 1} (w410163 d) (((w648733 d).image (w329046 F K ρ) : Finset (w467740 K ρ)) : Set (w467740 K ρ)) V
        (algebraMap F K u) (algebraMap F K x) (algebraMap F K σ) ∧
      (V.comap (algebraMap F K)).valuation σ = v458770 d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation u = w592866 d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation σ ^ 3 * w731930 t E (V.comap (algebraMap F K)) =
        (V.comap (algebraMap F K)).valuation (x * u) ^ 3 * E.l.sup (V.comap (algebraMap F K)).valuation := by
    intro b V hV
    obtain ⟨u, x, σ, hu, hx0, hσ, w905690, hxV, w800729, heq⟩ := (hF b).w253013 _ (hcomap b V hV)
    obtain ⟨-, hgen, w462571, -⟩ := hG K V
    have hlast := v098148 w800729
    rw [w648733, Finset.sup_image] at hlast
    have w988487 : v893965 (w930378 K d) V (algebraMap F K u) := w745041 hG V d (fun i => i.s) hs0 w905690
    have w332101 : v893965 (v500975 (algebraMap F K ∘ fun i : d => i.1.g.2)) V (algebraMap F K σ) :=
      w745041 hG V d (fun i => i.g.2) hg0 hlast
    obtain ⟨a, -, w350689, -⟩ := w745978 V (algebraMap F K) E.l fun q => q
    have w733344 : v893965 (v500975 (algebraMap F K ∘ fun q : E.l => q.1)) V (algebraMap F K a) :=
      w745041 hG V E.l (fun q => q) w308160 w350689.symm
    have w654578 : algebraMap Ω F t ∈ V.comap (algebraMap F K) ↔ algebraMap Ω K t ∈ V := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    let τ : F := if algebraMap Ω F t ∈ V.comap (algebraMap F K) then 1 else algebraMap Ω F t
    have w551961 : τ ≠ 0 := by
      simp only [τ]
      split_ifs with h
      · exact one_ne_zero
      · exact fun h0 => h (h0 ▸ (V.comap (algebraMap F K)).zero_mem)
    have hτ' : (V.comap (algebraMap F K)).valuation τ =
        max 1 ((V.comap (algebraMap F K)).valuation (algebraMap Ω F t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, max_eq_left (((V.comap (algebraMap F K)).valuation_le_one_iff _).2 h)]
      · exact (max_eq_right (le_of_lt (not_le.1 (mt ((V.comap (algebraMap F K)).valuation_le_one_iff _).1 h)))).symm
    have hτ : V.valuation (algebraMap F K τ) = max 1 (V.valuation (algebraMap Ω K t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 (w654578.1 h))]
      · rw [← IsScalarTower.algebraMap_apply]
        exact (max_eq_right (le_of_lt (not_le.1 (mt (V.valuation_le_one_iff _).1 (mt w654578.2 h))))).symm
    have w674759 : v893965 (v892529 K t) V (algebraMap F K τ) := (w848266 hG V t _).2 hτ
    have w895881 : w731930 t E (V.comap (algebraMap F K)) = (V.comap (algebraMap F K)).valuation τ ^ E.k := by
      rw [hτ']; rfl
    have heq' : (V.comap (algebraMap F K)).valuation (σ ^ 3 * τ ^ E.k) =
        (V.comap (algebraMap F K)).valuation ((x * u) ^ 3 * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← w895881, ← w350689]
      exact heq
    have w504942 := (w972342 V (algebraMap F K) _ _).1 heq'
    simp only [map_mul, map_pow] at w504942
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hfσ : algebraMap F K σ ≠ 0 := (map_ne_zero _).2 hσ
    have hfτ : algebraMap F K τ ≠ 0 := (map_ne_zero _).2 w551961
    have g1 : v893965 (v500975 (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • v892529 K t) V
        (algebraMap F K a / algebraMap F K τ ^ E.k) := ((hgen _ _ w733344).2.2.2 _ _ ((w462571 _ _ E.k).1 w674759)).2
    have g2 : v893965 (v500975 (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • v892529 K t) V
        ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      refine ((hgen _ _ g1).2.2.1 _).2 ?_
      rw [map_pow, map_div₀, map_div₀, map_mul, map_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hfu) ((map_ne_zero _).2 hfx)))
          (pow_ne_zero _ ((map_ne_zero _).2 hfτ)), w504942, mul_pow, mul_pow]
      ac_rfl
    have w731638 : v893965 (((3 : ℕ) : ℚ) • w809109 t K E) V ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      rw [w809109, smul_smul]
      norm_num
      exact g2
    have w778375 := (w462571 _ _ 3).2 (by norm_num) w731638
    have w969539 := ((hgen _ _ w988487).2.2.2 _ _ w778375).1
    have w120277 : v893965 (v516306 t K E d) V _ := ((hgen _ _ w969539).2.2.2 _ _ w332101).2
    have w393090 := (hgen _ _ w120277).2.1
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) / algebraMap F K σ =
        (algebraMap F K x)⁻¹ := by
      field_simp
    rw [hθ, inv_inv] at w393090
    refine ⟨u, x, σ, hu, hx0, hσ, w988487, w778375, w393090, hxV, ?_, hlast.trans rfl, w905690, heq⟩
    obtain ⟨p, hp, hp₀, w, hs⟩ := w800729
    have w630875 : v142819 b.1 d = {v | ν b v ≤ 1} := Set.ext fun v => (hball b v).symm
    refine ⟨p, w630875 ▸ hp, hp₀, fun j => algebraMap F K (w j), ?_⟩
    have h := w772925 V (w329046 F K ρ) w068430 hs
    rw [Finset.coe_image, h, Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton, w630875]
    simp only [w048137, map_div₀]
    rfl
  refine ⟨⟨1, one_ne_zero, fun V hV u' hu' => ?_⟩, (w648733 d).image (w329046 F K ρ), ⟨w057948, ?_, ?_, ?_⟩⟩
  ·
    obtain ⟨b, hb⟩ := (w265582.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, -, -, w983202, hxV, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have w002667 := (hgen _ _ w983202).2.1
    rw [neg_neg] at w002667
    have w573381 := ((hgen _ _ w002667).2.2.1 u').1 hu'
    rw [← V.valuation_le_one_iff, map_div₀, map_one, w573381, map_inv₀, one_div, inv_inv]
    exact (V.valuation_le_one_iff _).2 hxV
  · intro b V hV
    obtain ⟨u, x, σ, hu, hx0, -, w988487, w778375, w983202, hxV, w800729, -⟩ := key b V hV
    refine ⟨_, _, _, w988487, w778375, w983202, hxV, ?_⟩
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) * algebraMap F K x =
        algebraMap F K σ := by
      field_simp
    rw [hθ]
    exact w800729
  · refine w633383 (w982678 L Ω F t hB hg ρ r E η ξ hE n d w223311) fun b hb V hV => ?_
    obtain ⟨w371177, w278974, hpe⟩ := hb.2.2.2.2 _ (hcomap b V hV)
    obtain ⟨u, x, σ, -, -, -, -, -, w983202, -, -, hsg, w905690, heq⟩ := key b V hV
    have w888312 : w731930 t E (V.comap (algebraMap F K)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have w512847 : v458770 d (V.comap (algebraMap F K)) ^ 3 * w731930 t E (V.comap (algebraMap F K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ w278974) w888312
    rw [hsg, map_mul, mul_pow, w905690, mul_assoc, ← hpe] at heq
    have h3 : (V.comap (algebraMap F K)).valuation (x ^ 3) = (V.comap (algebraMap F K)).valuation 1 := by
      rw [map_pow, map_one]
      exact mul_right_cancel₀ w512847 (heq.symm.trans (one_mul _).symm)
    have w724898 := (w972342 V (algebraMap F K) _ _).1 h3
    rw [map_pow, map_one, map_pow] at w724898
    obtain ⟨-, hgen, w462571, -⟩ := hG K V
    have w002667 := (hgen _ _ w983202).2.1
    rw [neg_neg] at w002667
    have w817409 : v893965 (((3 : ℕ) : ℚ) • v516306 t K E d) V (1 ^ 3) := by
      refine ((hgen _ _ ((w462571 _ _ 3).1 w002667)).2.2.1 _).2 ?_
      rw [one_pow, map_one, map_pow, map_inv₀, inv_pow, w724898, map_one, inv_one]
    exact (w462571 _ _ 3).2 (by norm_num) w817409
  · refine ⟨(d.image w702225.φ).image (algebraMap F K), fun V hV u' hu' g hg => ?_⟩
    obtain ⟨b, hb⟩ := (w265582.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, w988487, -, -, -, -, -, w905690, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hu0 := (hgen _ _ hu').1
    have w573381 := ((hgen _ _ w988487).2.2.1 u').1 hu'
    obtain ⟨w586492, hg0, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg0
    have w463900 := (hF b).log _ (hcomap b V hb) i hi
    have hm := w563119 V (w084486 F K) w499814 w463900
    rw [w433610]
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
    rw [w712570 hA]
    have hle : V.valuation (algebraMap F K i'.s) ≤ V.valuation u' := by
      rw [w573381]
      refine (w848921 V (algebraMap F K) _ _).1 ?_
      rw [w905690]
      exact Finset.le_sup (f := fun i => (V.comap (algebraMap F K)).valuation i.s) hi'
    have hmem : algebraMap F K i'.s / u' ∈ V := (v759039 V hu0).1 hle
    have he : algebraMap F K i'.s • v231836 A A' (algebraMap F K i''.φ) =
        (algebraMap F K i'.s / u') • (u' • v231836 A A' (algebraMap F K i''.φ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hu0]
    rw [he]
    exact w738408 hmem (Submodule.subset_span ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi'')), rfl⟩)

end w439130.w893729.v024315
