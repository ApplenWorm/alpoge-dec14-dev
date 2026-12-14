import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical

namespace w975222

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem w619053 (j : w205338 Ω F F) (a : Ω) : j.σ.symm (algebraMap Ω F a) = algebraMap Ω F (j.τ.symm a) :=
  j.symm.comm a

theorem v915491 (σ : F ≃+* F) (V : ValuationSubring F) :
    (V.comap σ.symm.toRingHom).comap σ.toRingHom = V := by
  ext a
  simp [ValuationSubring.mem_comap]

theorem w953489 (V : ValuationSubring F) (f : F →+* F) (x : F) :
    ∃ w, max 1 ((V.comap f).valuation x) = (V.comap f).valuation w ∧
      max 1 (V.valuation (f x)) = V.valuation (f w) := by
  by_cases h : V.valuation (f x) ≤ V.valuation (f 1)
  · have h' := (w848921 V f x 1).2 h
    simp only [map_one] at h h'
    exact ⟨1, by rw [max_eq_left h', map_one], by rw [max_eq_left h, map_one, map_one]⟩
  · have h' : ¬ (V.comap f).valuation x ≤ (V.comap f).valuation 1 := fun h' => h ((w848921 V f x 1).1 h')
    simp only [map_one] at h h'
    exact ⟨x, max_eq_right (not_le.1 h').le, max_eq_right (not_le.1 h).le⟩

theorem w865070 (W : ValuationSubring F) (f : F →+* F) {ι : Type} (s : Finset ι) (g : ι → F) (q : F)
    (h : W.valuation (f q) = s.sup fun i => W.valuation (f (g i))) :
    (W.comap f).valuation q = s.sup fun i => (W.comap f).valuation (g i) := by
  obtain ⟨a, -, h0, h1⟩ := w745978 W f s g
  rw [h0, w972342, ← h1, h]

variable [w030724 Ω F] (hC : w325526) (j : w205338 Ω F F)

include hC in
theorem w113062 (P : w877358 Ω F) (m : ℤ) (f : F) : (P.v412612 j).v494659 m (j.σ f) ↔ P.v494659 m f := by
  have h := (hC.w716734 Ω F F j P f).1
  rw [w877358.v494659, w877358.v494659, h, EmbeddingLike.map_eq_zero_iff]

include hC in
theorem w727103 (X : Frame Ω F) (hx : j.σ X.x = X.x) (f : F) : X.D (j.σ f) = j.σ (X.D f) := by
  let D' : Derivation Ω F F :=
    { toFun := fun g => j.σ (X.D (j.σ.symm g))
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by
        simp only [Algebra.smul_def, map_mul, w619053, Derivation.leibniz, X.D.map_algebraMap, RingHom.id_apply]
        simp [j.comm]
      map_one_eq_zero' := by simp
      leibniz' := fun g g' => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          RingEquiv.apply_symm_apply] }
  have hx' : j.σ.symm X.x = X.x := j.σ.symm_apply_eq.2 hx.symm
  have h1 : D' X.x = 1 := by
    change j.σ (X.D (j.σ.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  have h := hC.w302471 Ω F X.D D' X.x X.hD
  rw [h1, one_smul] at h
  have := congrArg (fun δ : Derivation Ω F F => δ (j.σ f)) h
  change j.σ (X.D (j.σ.symm (j.σ f))) = X.D (j.σ f) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

include hC in
theorem w993423 (X : Frame Ω F) (hx : j.σ X.x = X.x) (P : w877358 Ω F) : X.K (P.v412612 j) = X.K P := by
  have hz := P.w768506 hC.w477299
  have hz' : (P.v412612 j).v121985 (j.σ P.v901826) = 1 := by rw [(hC.w716734 Ω F F j P _).1, hz]
  rw [hC.w381394 Ω F X P _ hz, hC.w381394 Ω F X _ _ hz', w727103 hC j X hx, (hC.w716734 Ω F F j P _).1]

include hC in
theorem w183966 (X : Frame Ω F) (hx : j.σ X.x = X.x) (m : ℤ) (q : F) : j.σ q ∈ X.R m 0 ↔ q ∈ X.R m 0 := by
  simp only [Frame.R, add_zero]
  rw [hC.w335429 Ω F, hC.w335429 Ω F]
  constructor
  · intro h P
    have := h (P.v412612 j)
    rwa [Finsupp.smul_apply, w993423 hC j X hx, ← Finsupp.smul_apply, w113062 hC j] at this
  · intro h P'
    obtain ⟨P, rfl⟩ := (w877358.w455234 j).2 P'
    rw [Finsupp.smul_apply, w993423 hC j X hx, ← Finsupp.smul_apply, w113062 hC j]
    exact h P

include hC in
theorem w153945 (X : Frame Ω F) (hx : j.σ X.x = X.x) (μ : w877358 Ω F → ℝ) (m : ℤ) {q : F} (hq : q ≠ 0) :
    w218967 X (fun y => μ (y.v412612 j.symm)) m (j.σ q) = w218967 X μ m q := by
  have hinj := (w877358.w455234 j).1
  have hq' : j.σ q ≠ 0 := by simpa using hq
  have key : v964276 Ω (j.σ q) + m • X.K = Finsupp.mapDomain (w877358.v412612 j) (v964276 Ω q + m • X.K) := by
    ext P'
    obtain ⟨P, rfl⟩ := (w877358.w455234 j).2 P'
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, w993423 hC j X hx, v432712 hC.w907986 hq', v432712 hC.w907986 hq,
      (hC.w716734 Ω F F j P q).1]
  unfold w218967
  rw [key, Finsupp.sum_mapDomain_index_inj hinj]
  simp only [w877358.w510869]

end w975222

open w975222 in
theorem w770758 : w610016 := by
  intro kt L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d μ 𝒱 z w495259 hc
  have hC := kt.w482450
  have hx : j.σ E.X.x = E.X.x := hj.x
  have hl : ∀ W : ValuationSubring F, E.l.sup W.valuation = E.l.sup fun q => W.valuation (j.σ q) :=
    fun W => Finset.sup_congr rfl fun q hq => by rw [hj.l q hq]
  have back : ∀ {ι : Type} (s : Finset ι) (g : ι → F) (q : F) (V : ValuationSubring F),
      (V.comap j.σ.symm.toRingHom).valuation (j.σ q) =
        (s.sup fun i => (V.comap j.σ.symm.toRingHom).valuation (j.σ (g i))) →
      V.valuation q = s.sup fun i => V.valuation (g i) := by
    intro ι s g q V h
    have := w865070 (V.comap j.σ.symm.toRingHom) j.σ.toRingHom s g q h
    rwa [v915491] at this
  refine ⟨fun y => μ (y.v412612 j.symm), 𝒱.image fun V => V.comap j.σ.symm.toRingHom,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun m q hq => w153945 hC j E.X hx μ m hq⟩
  ·
    intro V hV a ha
    obtain ⟨V₀, w846249, rfl⟩ := Finset.mem_image.1 hV
    rw [ValuationSubring.mem_comap]
    change j.σ.symm (algebraMap Ω F a) ∈ V₀
    rw [w619053]
    apply hc.w765667 V₀ w846249
    rw [w495259, RingEquiv.apply_symm_apply]
    exact ha
  ·
    intro y V hV
    have hy : (y.v412612 j.symm).v412612 j = y := w877358.w430563 j y
    have w846249 : ∀ f, f ∈ V.comap j.σ.toRingHom ↔ (y.v412612 j.symm).v494659 0 f ∧
        b'.1 ((y.v412612 j.symm).val f) ≤ 1 := by
      intro f
      have h1 := w113062 hC j (y.v412612 j.symm) 0 f
      have h2 := (hC.w716734 Ω F F j (y.v412612 j.symm) f).2
      rw [hy] at h1 h2
      rw [ValuationSubring.mem_comap]
      change j.σ f ∈ V ↔ _
      rw [hV, h1, h2, w495259]
    obtain ⟨c, hc0, hlg, hle⟩ := hc.depth _ _ w846249
    refine ⟨j.τ c, (map_ne_zero j.τ).2 hc0, ?_, ?_⟩
    · rw [← w495259]
      exact hlg
    · obtain ⟨as, -, hs0, hs1⟩ := w745978 V j.σ.toRingHom d fun i => i.s
      obtain ⟨w412269, -, hg0, hg1⟩ := w745978 V j.σ.toRingHom d fun i => i.g.2
      obtain ⟨al, -, w308160, w239942⟩ := w745978 V j.σ.toRingHom E.l id
      obtain ⟨w, hw0, hw1⟩ := w953489 V j.σ.toRingHom (algebraMap Ω F t)
      have ht : algebraMap Ω F t = j.σ (algebraMap Ω F t) := by rw [j.comm, hj.base]
      have key : (V.comap j.σ.toRingHom).valuation ((algebraMap Ω F c * as) ^ 3 * al) ≤
          (V.comap j.σ.toRingHom).valuation (w412269 ^ 3 * w ^ E.k) := by
        simp only [map_mul, map_pow]
        rw [← hs0, ← hg0, ← hw0, ← w308160]
        exact hle
      have w415429 := (w848921 V j.σ.toRingHom _ _).1 key
      simp only [map_mul, map_pow] at w415429
      change (V.valuation (algebraMap Ω F (j.τ c)) * w592866 (d.image (w702225.v481252 j)) V) ^ 3 * E.l.sup V.valuation ≤
        v458770 (d.image (w702225.v481252 j)) V ^ 3 * (max 1 (V.valuation (algebraMap Ω F t))) ^ E.k
      rw [w592866, v458770, Finset.sup_image, Finset.sup_image, hl V, ← j.comm]
      conv_rhs => rw [ht]
      exact (le_of_eq_of_le (by rw [← hs1, ← w239942]; rfl) w415429).trans (le_of_eq (by rw [← hg1, ← hw1]; rfl))
  ·
    intro q hq w190203 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have w713276 : j.σ.symm q ≠ 0 := by simpa using w190203
    rw [← hq', w153945 hC j E.X hx μ _ w713276]
    refine hc.top _ ((w183966 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) w713276 fun V w846249 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ w846249), v458770, Finset.sup_image]
    rfl
  ·
    intro q hq w190203 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have w713276 : j.σ.symm q ≠ 0 := by simpa using w190203
    rw [← hq', w153945 hC j E.X hx μ _ w713276]
    refine hc.twist _ ((w183966 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) w713276 fun V w846249 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ w846249), w592866, Finset.sup_image]
    rfl
  ·
    intro q hq w190203 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have w713276 : j.σ.symm q ≠ 0 := by simpa using w190203
    rw [← hq', w153945 hC j E.X hx μ _ w713276]
    refine hc.can _ ((w183966 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) w713276 fun V w846249 => ?_
    have := back E.l id (j.σ.symm q) V (by rw [hq', hV _ (Finset.mem_image_of_mem _ w846249), hl]; rfl)
    exact this

end w439130.w893729.v024315
