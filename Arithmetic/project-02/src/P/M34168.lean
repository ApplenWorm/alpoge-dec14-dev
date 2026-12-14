import P.M26723
import P.M06219
import P.M13064
import P.M58140
import P.M19316

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580 MvPolynomial

namespace w439130.w772194.v795747

namespace w403019

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w973230 (Y : v827334 k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.w667821 b))
    (w : K) : w ∈ Y.w461946 b q ↔ ∃ t, w087923 (Y.w667821 b) q t = w := by
  constructor
  · rintro ⟨s, hs, w221939⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q.asIdeal) (⟨_, w221939⟩ : Y.w667821 b)
      (⟨s, hs⟩ : q.asIdeal.primeCompl), ?_⟩
    rw [w087923, IsLocalization.lift_mk'_spec]
    rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, s⟩, hst⟩ := IsLocalization.surj q.asIdeal.primeCompl t
    refine ⟨s, s.2, ?_⟩
    have h := congrArg (w087923 (Y.w667821 b) q) hst
    rw [map_mul, w870026, w870026] at h
    rw [mul_comm, h]
    exact a.2

theorem w796562 [CharZero k] (w208019 : v378907) {Y₀ : v827334 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} (hY : w200862 Y₀ f) :
    ∃ t : w947660.w129261 X, Nonempty t.top ∧ Smooth (t.v387898 ≫ f) := by
  obtain ⟨R, hR⟩ := w208019
  obtain ⟨h₁, h₂, h₃, h₄⟩ := w261947.w616224 hY
  obtain ⟨w387345, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  exact ⟨R k X f,
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).v387898 ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩, w387345⟩

theorem w728849 {Y : v827334 k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X}
    (hι : w634510 Y F η ι) (hs : Smooth F) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.w667821 b) := by
  have := (hι.1 b).1
  have hs' : Smooth (ι b ≫ F) := inferInstance
  rw [(hι.1 b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  exact RingHom.smooth_algebraMap.mp hs'

theorem w211706 {Y : v827334 k K} {X : Scheme.{0}}
    {F : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X} (hι : w634510 Y F η ι) : QuasiCompact F :=
  (w261947.w616224 ⟨ι, η, hι⟩).2.1

theorem w716101 {Y₀ : v827334 k K} {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {w009972 : Spec (CommRingCat.of K) ⟶ X₀} {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.w667821 b)) ⟶ X₀}
    (hc₀ : w634510 Y₀ f₀ w009972 ι₀) (hg₀ : w029298 w009972) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.w667821 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, w430987 w009972 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        w787969 J₀ x = Ideal.span (Set.range e))
    (w713276 : ∃ l, aeval Y₀.x (g l) ≠ 0) {X₁ : Scheme.{0}} (π : X₁ ⟶ X₀)
    {η₁ : Spec (CommRingCat.of K) ⟶ X₁} (hg₁ : w029298 η₁) (hπ : η₁ ≫ π = w009972) : J₀.comap π ≠ ⊥ := by
  intro hbot
  set x₁ := η₁.base (w797221 K)
  obtain ⟨-, hcov, -⟩ := hc₀
  obtain ⟨c, q, hq⟩ := hcov (π.base x₁)
  obtain ⟨e, he, hE⟩ := hJ₀ _ c q hq
  obtain ⟨l, hl⟩ := w713276
  have h0 : w787969 (J₀.comap π) x₁ = ⊥ := by rw [hbot, w785511]
  rw [w653483, hE] at h0
  have hmem : (π.stalkMap x₁).hom (e l) ∈ (Ideal.span (Set.range e)).map (π.stalkMap x₁).hom :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [h0, Ideal.mem_bot] at hmem
  have := w474146 π hg₀ hg₁ hπ x₁ (e l)
  rw [hmem, map_zero, he] at this
  exact div_ne_zero hl (pow_ne_zero _ (Y₀.x_ne c)) this.symm

theorem w985182 [CharZero k] {X : Scheme.{0}} [IsIntegral X] {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : w029298 η) {Y : v827334 k K} {n s d : ℕ} (hK : w502629 k K n) (b : Fin (Y.M + 1))
    [Algebra.Smooth k (Y.w667821 b)] (q : PrimeSpectrum (Y.w667821 b)) (hq : q.asIdeal.IsMaximal)
    (y : X)
    (e : X.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal)
    (he : ∀ r, w087923 (Y.w667821 b) q (e r) = w430987 η hη y r)
    (ε : Fin s → X.presheaf.stalk y) (h : X.presheaf.stalk y) (h0 : h ≠ 0)
    (w515585 : Ideal.span (Set.range ε) = Ideal.span {h})
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) {m : ℕ} (z : Fin m → X.presheaf.stalk y)
    (hz : w947660.w013894 _ m z) (S : Finset (Fin m))
    (w062432 : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i})
    (v : K) (w573381 : v ∈ Y.w461946 b q) (hv' : v⁻¹ ∈ Y.w461946 b q) (w961853 : v ≠ 0)
    (G : Fin s → K) (hG : ∀ l, G l = w430987 η hη y (ε l) * v ^ d) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.w461946 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.w461946 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.w461946 b q →
          w / z i ∈ Y.w461946 b q) ∧
      (∀ w ∈ Y.w461946 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.w461946 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      G l ≠ 0 ∧ (∏ i, z i ^ a i) / G l ∈ Y.w461946 b q ∧
        ∀ l', G l' / ∏ i, z i ^ a i ∈ Y.w461946 b q := by
  classical
  have hφ : Function.Injective (w430987 η hη y) := w204863 η hη y
  set φ := w430987 η hη y with w121837
  have hO : ∀ w, w ∈ Y.w461946 b q ↔ ∃ r, φ r = w := by
    intro w
    rw [w973230]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by rw [← he, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, he r⟩
  have hmn : m = n := by
    have hL : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularLocalRing.of_ringEquiv e
    have h3 := hL.spanFinrank_maximalIdeal
    rw [v551210 Y hK b q hq, ← ringKrullDim_eq_of_ringEquiv e, ← hz.2] at h3
    exact_mod_cast h3.symm
  subst hmn
  have hp : ∀ i, Prime (z i) := w932541 hz
  have hnd : ∀ i j, i ≠ j → ¬ z i ∣ z j := fun i j hij =>
    w466700 hz hij
  obtain ⟨u, a, w820797⟩ := w553153 z hp S h0 w062432
  have hh : h ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨l, u', hl⟩ := w067643 ε hh w515585
  have w333658 : ∀ i, φ (z i) ≠ 0 := fun i => by
    rw [ne_eq, ← map_zero φ, hφ.eq_iff]
    exact (hp i).ne_zero
  have hP0 : ∏ i, φ (z i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (w333658 i)
  have hU : ∀ w : (X.presheaf.stalk y)ˣ, φ w ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have w007199 : φ (ε l) = φ (u' * u : (X.presheaf.stalk y)ˣ) * ∏ i, φ (z i) ^ a i := by
    rw [hl, w820797, ← mul_assoc, map_mul, map_prod]
    simp only [map_pow, Units.val_mul]
  obtain ⟨β, hβ⟩ := (hO _).mp hv'
  obtain ⟨α, hα⟩ := (hO _).mp w573381
  refine ⟨fun i => φ (z i), a, l, fun i => ⟨(hO _).mpr ⟨z i, rfl⟩, w333658 i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw hq'
    obtain ⟨ω, rfl⟩ := (hO _).mp hw
    obtain ⟨ρ, hρ⟩ := (hO _).mp hq'
    have key : ω * ∏ j ∈ Finset.univ.erase i, z j = ρ * z i := by
      apply hφ
      rw [map_mul, map_mul, hρ, map_prod, div_mul_cancel₀ _ (w333658 i)]
    have hdvd : z i ∣ ω * ∏ j ∈ Finset.univ.erase i, z j := ⟨ρ, by rw [key, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hdvd with ⟨τ, hτ⟩ | hd
    · exact (hO _).mpr ⟨τ, by rw [hτ, map_mul, mul_div_cancel_left₀ _ (w333658 i)]⟩
    · obtain ⟨j, hj, hdj⟩ := ((hp i).dvd_finsetProd_iff _).mp hd
      exact absurd hdj (hnd i j (Finset.ne_of_mem_erase hj).symm)
  · intro w hw
    obtain ⟨r, rfl⟩ := (hO _).mp hw
    have w477261 : Ideal.span (Set.range (e ∘ z)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
      rw [Set.range_comp, ← Ideal.map_span, hz.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    obtain ⟨c, hc⟩ := w960344 Y b q hq (e ∘ z) w477261 (e r)
    refine ⟨fun i => w087923 _ q (c i), fun i => (w973230 Y b q _).mpr ⟨c i, rfl⟩, ?_⟩
    simpa only [Function.comp_apply, he] using hc
  · rw [hG, w007199]
    exact mul_ne_zero (mul_ne_zero (hU _) hP0) (pow_ne_zero _ w961853)
  · refine (hO _).mpr ⟨(↑(u' * u)⁻¹ : X.presheaf.stalk y) * β ^ d, ?_⟩
    rw [map_mul, map_pow, hβ, hG, w007199, map_units_inv]
    field_simp [hU (u' * u), hP0, w961853]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ w961853)]
  · intro l'
    have hm : ε l' ∈ Ideal.span {h} := w515585 ▸ Ideal.subset_span ⟨l', rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
    refine (hO _).mpr ⟨t * u * α ^ d, ?_⟩
    rw [hG, ← ht, w820797, map_mul, map_mul, map_mul, map_mul, map_pow, hα, map_prod]
    simp only [map_pow]
    field_simp [hP0]

theorem w476677 [CharZero k] {Y₀ : v827334 k K} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k)} {w009972 : Spec (CommRingCat.of K) ⟶ X₀}
    {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.w667821 b)) ⟶ X₀} (hc₀ : w634510 Y₀ f₀ w009972 ι₀)
    (hg₀ : w029298 w009972) {n s d : ℕ} (hK : w502629 k K n) {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
    {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.w667821 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, w430987 w009972 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        w787969 J₀ x = Ideal.span (Set.range e))
    {Y : v827334 k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X}
    (hc : w634510 Y F η ι) (hg : w029298 η) (π : X ⟶ X₀) (hπ : η ≫ π = w009972)
    (w846563 : w947660.w700544 (J₀.comap π)) (w937731 : w947660.w628910 (J₀.comap π).radical)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.w667821 b)] (b₀ : Fin (Y₀.M + 1))
    (hb : Y₀.w667821 b₀ ≤ Y.w667821 b) (q : PrimeSpectrum (Y.w667821 b)) (hq : q.asIdeal.IsMaximal) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.w461946 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.w461946 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.w461946 b q →
          w / z i ∈ Y.w461946 b q) ∧
      (∀ w ∈ Y.w461946 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.w461946 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.w461946 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.w461946 b q := by
  have : IsIntegral X := w907893 hc
  obtain ⟨e, he⟩ := w512186 hc hg b q _ rfl
  have w869306 : ∀ r, w430987 η hg ((ι b).base q) r ∈ Y.w461946 b q := fun r =>
    (w973230 Y b q _).mpr ⟨e r, he r⟩
  obtain ⟨-, hcov, -⟩ := id hc₀
  obtain ⟨c, q₀, hq₀⟩ := hcov (π.base ((ι b).base q))
  obtain ⟨e₀, he₀, w636585⟩ := hJ₀ _ c q₀ hq₀
  obtain ⟨w052785, w856139⟩ := w512186 hc₀ hg₀ c q₀ _ hq₀
  have hE : w787969 (J₀.comap π) ((ι b).base q) =
      Ideal.span (Set.range fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) := by
    rw [w653483, w636585, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨U, hh, hU, hm, w073787⟩ := w846563 ((ι b).base q)
  have w515585 : w787969 (J₀.comap π) ((ι b).base q) =
      Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh} := by
    rw [w762146 _ U hU, w073787, Ideal.map_span, Set.image_singleton]
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have w767044 : (X.presheaf.germ U.1 _ hU).hom hh ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hm
      (germ_injective_of_isIntegral X _ hU (h0.trans (map_zero _).symm))
  obtain ⟨hreg, U', hU', m, w001209, S, w902641, w641463⟩ := w937731 ((ι b).base q)
  have w062432 : (Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh}).radical =
      Ideal.span {∏ i ∈ S, (X.presheaf.germ U'.1 _ hU').hom (w001209 i)} := by
    rw [← w515585, ← w700884, w762146 _ U' hU', w641463, Ideal.map_span,
      Set.image_singleton, map_prod]
  have w003287 : ∀ w ∈ Y.w667821 b, w ∈ Y.w461946 b q := fun w hw =>
    ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hw⟩
  have w573381 : Y₀.x c / Y₀.x b₀ ∈ Y.w461946 b q :=
    w003287 _ (hb (Algebra.subset_adjoin ⟨c, rfl⟩))
  have hv' : (Y₀.x c / Y₀.x b₀)⁻¹ ∈ Y.w461946 b q := by
    rw [inv_div]
    set a : Y₀.w667821 c := ⟨Y₀.x b₀ / Y₀.x c, Algebra.subset_adjoin ⟨b₀, rfl⟩⟩
    have h1 := w856139 (w052785.symm (algebraMap _ _ a))
    rw [RingEquiv.apply_symm_apply] at h1
    have h3 : (a : K) = w430987 w009972 hg₀ _ (w052785.symm (algebraMap _ _ a)) :=
      (w870026 _ q₀ a).symm.trans h1
    have h2 := w474146 π hg₀ hg hπ ((ι b).base q) (w052785.symm (algebraMap _ _ a))
    change (a : K) ∈ Y.w461946 b q
    rw [h3, ← h2]
    exact w869306 _
  have w961853 : Y₀.x c / Y₀.x b₀ ≠ 0 := div_ne_zero (Y₀.x_ne c) (Y₀.x_ne b₀)
  obtain ⟨w959505, a, l, h1, h2, h3, h4, h5⟩ := w985182 hg hK b q hq _ e he
    (fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) _ w767044 (hE.symm.trans w515585) hreg _ w902641 S
    w062432 _ w573381 hv' w961853 (fun l => aeval Y₀.x (g l) / Y₀.x b₀ ^ d) (fun l => by
      dsimp only
      rw [w474146 π hg₀ hg hπ _ (e₀ l), he₀ l, div_pow]
      field_simp [Y₀.x_ne c, Y₀.x_ne b₀])
  refine ⟨w959505, a, l, h1, h2, fun h => h3 (by simp only [h, zero_div]), h4, h5⟩

end w403019

open w403019 in
theorem w716043 : w444322 := by
  intro w208019 w042658 w273206 w513558 k K _ _ _ _ Y₀ n s d g hK hg w713276
  obtain ⟨X₀, f₀, ι₀, w009972, hc₀⟩ := w273206 k K Y₀
  have w673175 : w634510 Y₀ f₀ w009972 ι₀ := hc₀
  have hg₀ := w720698 w673175
  obtain ⟨J₀, hJ₀⟩ := w909423 w673175 hg₀ g hg
  obtain ⟨t₀, ht₀, w770377⟩ := w796562 w208019 ⟨ι₀, w009972, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, hη₁, hch₁⟩ := w513558 k K Y₀ X₀ f₀ w009972 t₀ ⟨ι₀, hc₀⟩ ht₀
  have hg₁ := w720698 hc₁
  have := w907893 hc₁
  have := w770377
  have : QuasiCompact (t₀.v387898 ≫ f₀) := w211706 hc₁
  have hJ₁ : J₀.comap t₀.v387898 ≠ ⊥ := w716101 w673175 hg₀ hJ₀ w713276 t₀.v387898 hg₁ hη₁
  obtain ⟨t₁, ht₁, w559370, w846563, w937731⟩ := w042658 k t₀.top (t₀.v387898 ≫ f₀) (J₀.comap t₀.v387898) hJ₁
  obtain ⟨Y, η₂, ⟨ι₂, hc₂⟩, hη₂, hch₂⟩ := w513558 k K Y₁ t₀.top (t₀.v387898 ≫ f₀) η₁ t₁ ⟨ι₁, hc₁⟩ ht₁
  have hg₂ := w720698 hc₂
  rw [← Scheme.IdealSheafData.comap_comp] at w846563
  rw [w856242, ← Scheme.IdealSheafData.comap_comp] at w937731
  refine ⟨Y, fun b => ?_⟩
  have w718680 : Algebra.Smooth k (Y.w667821 b) := w728849 hc₂ w559370 b
  obtain ⟨b₁, hb₁⟩ := hch₂ b
  obtain ⟨b₀, hb₀⟩ := hch₁ b₁
  refine ⟨w718680, b₀, hb₀.trans hb₁, fun q hq => ?_⟩
  exact w476677 w673175 hg₀ hK hJ₀ hc₂ hg₂ (t₁.v387898 ≫ t₀.v387898)
    (by rw [← Category.assoc, hη₂, hη₁]) w846563 w937731 b b₀ (hb₀.trans hb₁) q hq

end w439130.w772194.v795747
