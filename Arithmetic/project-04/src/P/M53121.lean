import P.M48769
import P.M78510
import P.M11888
import P.M51295

namespace w439130.w772194.w554757

open MvPolynomial TensorProduct w439130.V.w052580

variable {k : Type} [Field k] {N : ℕ}

theorem w063820 {F : Type} [CommRing F] [Algebra k F]
    (φ : MvPolynomial (Fin N) k →ₐ[k] F) (b : Fin N) :
    w815964 φ (X b - 1) = Pi.single b 1 := by
  funext i
  by_cases h : i = b
  · subst h; simp [w815964, pderiv_X]
  · simp [w815964, pderiv_X, h, Ne.symm h]

theorem w549676 {F : Type} [CommRing F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {z : Fin N → F} (hz : aeval z G = 0) :
    ∑ i, z i * w815964 (aeval z) G i = 0 := by
  have := congrArg (aeval z) hG.sum_X_mul_pderiv
  simpa [w815964, map_sum, hz] using this

theorem w578223 {F : Type} [Field F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0) :
    (fun i => aeval y (pderiv i G)) = (y b) ^ (e - 1) • w815964 (aeval ((y b)⁻¹ • y)) G := by
  funext i
  simp only [w815964, Pi.smul_apply, smul_eq_mul]
  rw [w465852 (hG.pderiv (i := i)), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb,
    one_pow, one_mul]

theorem w468573 {F : Type} [Field F] {ι : Type} (z v : Fin N → F)
    (w : ι → Fin N → F) (w573381 : ∑ i, z i * v i ≠ 0) (hw : ∀ j, ∑ i, z i * w j i = 0) :
    Module.finrank F (Submodule.span F (insert v (Set.range w))) =
      Module.finrank F (Submodule.span F (Set.range w)) + 1 := by
  classical
  let f : (Fin N → F) →ₗ[F] F := ∑ i, z i • LinearMap.proj i
  have hf : ∀ u, f u = ∑ i, z i * u i := fun u => by simp [f]
  have w961853 : v ≠ 0 := by rintro rfl; simp at w573381
  have w002246 : v ∉ Submodule.span F (Set.range w) := by
    intro hmem
    have hle : Submodule.span F (Set.range w) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hf, hw j]
    exact w573381 (by simpa [hf] using hle hmem)
  have hdis : Submodule.span F {v} ⊓ Submodule.span F (Set.range w) = ⊥ := by
    rw [← disjoint_iff]
    exact ((Submodule.disjoint_span_singleton' w961853).mpr w002246).symm
  rw [Submodule.span_insert]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v})
    (Submodule.span F (Set.range w))
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton w961853] at this
  omega

theorem w922759 {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (v : ι → V) {c : ℕ}
    (hc : Module.finrank F (Submodule.span F (Set.range v)) = c) :
    ∃ μ : Fin c → ι, LinearIndependent F (v ∘ μ) ∧
      Submodule.span F (Set.range (v ∘ μ)) = Submodule.span F (Set.range v) := by
  classical
  obtain ⟨s, hs, w477261, hli⟩ := exists_linearIndependent F (Set.range v)
  have : Fintype s := hli.setFinite.fintype
  have hcard : Fintype.card s = c := by
    rw [← hc, ← w477261, finrank_span_set_eq_card hli, Set.toFinset_card]
  let e : Fin c ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ a : Fin c, ∃ j, v j = (e a : V) := fun a => hs (e a).2
  choose μ hμ using hpre
  have w995993 : v ∘ μ = Subtype.val ∘ e := funext hμ
  refine ⟨μ, ?_, ?_⟩
  · rw [w995993]
    exact hli.comp e e.injective
  · have hr : Set.range (v ∘ μ) = s := by
      rw [w995993, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, w477261]

end w439130.w772194.w554757

namespace w439130.w772194

open MvPolynomial TensorProduct w439130.V.w052580 w554757

theorem w714974 : w095043 := by
  intro k K _ _ _ _ n Y hK hsmooth
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, w961278, w469353⟩ := w744945 (k := k) Y.x
  choose e he using fun j => (w961278 j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.w667821 b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have w285844 : ∀ b p, ((π b p : Y.w667821 b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.w667821 b).val (π b p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : ∀ b, Function.Surjective (π b) := by
    rintro b ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((w285844 b p).trans hp)⟩
  let g : ∀ b, Option (Fin r) → MvPolynomial (Fin (Y.M + 1)) k := fun b o => o.elim (X b - 1) G
  have w441061 : ∀ b, Ideal.span (Set.range (g b)) = RingHom.ker (π b) := by
    intro b
    have h1 : RingHom.ker (π b) = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← w285844]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, w665100 _ _ (Y.x_ne b), Option.range_eq, Ideal.span_insert, Ideal.span_insert,
      ← w469353]
    rfl
  have hN : n + 1 ≤ Y.M + 1 := by
    have w477261 := w122688 (F := K) (π 0) (hπ 0) (g 0) (w441061 0)
    rw [w290574 Y hK 0] at w477261
    have w713276 : Submodule.span K (Set.range fun j =>
        w815964 ((IsScalarTower.toAlgHom k (Y.w667821 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
      intro h0
      have := (Submodule.span_eq_bot.mp h0) _ ⟨none, rfl⟩
      simp [g, w063820] at this
    have hpos := Nat.pos_of_ne_zero fun h0 => w713276 (Submodule.finrank_eq_zero.mp h0)
    omega
  refine ⟨{ count := r
            w492881 := Y.M + 1 - (n + 1)
            eqn := fun j => map (algebraMap k ℂ) (G j)
            dim := by omega
            homogeneous := fun j => ⟨e j, (he j).map _⟩
            smooth := ?_ }, ?_⟩
  · intro y hy0 hy
    have w986095 : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have w382856 : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, w465852 (he j), w986095 j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← w441061 b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact w382856 j
    let χ : Y.w667821 b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm.toAlgHom
    have hχ : ∀ p, χ (π b p) = aeval z p := by
      intro p
      have : (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p) =
          Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      change Ideal.Quotient.liftₐ _ (aeval z) hle
        ((Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p)) = _
      rw [this]
      rfl
    let : Algebra (Y.w667821 b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.w667821 b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.w667821 b) ℂ).comp (π b) = aeval z := by
      ext i
      exact hχ (X i)
    have w477261 := w122688 (F := ℂ) (π b) (hπ b) (g b) (w441061 b)
    rw [w258100 (L := K) (w290574 Y hK b), hφ] at w477261
    set w : Fin r → Fin (Y.M + 1) → ℂ := fun j => w815964 (aeval z) (G j) with hw
    have w840286 : (Set.range fun o => w815964 (aeval z) (g b o)) =
        insert (Pi.single b 1) (Set.range w) := by
      rw [Option.range_eq]
      simp only [g, Option.elim, w063820]
      rfl
    have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Y.M + 1 - (n + 1) := by
      have := w468573 z (Pi.single b 1) w
        (by simp [Pi.single_apply, hzb])
        (fun j => w549676 (he j) (w382856 j))
      rw [← w840286] at this
      omega
    obtain ⟨μ, w436712, w543330⟩ := w922759 w hW
    obtain ⟨h, w767044, hh⟩ := w437360 (F := ℂ) (π b) (hπ b) (g b) (w441061 b)
      (Option.map μ) (by
        rw [hφ]
        intro o
        cases o with
        | none => exact Submodule.subset_span ⟨none, rfl⟩
        | some j =>
          have hj : w j ∈ Submodule.span ℂ (Set.range (w ∘ μ)) :=
            w543330 ▸ Submodule.subset_span ⟨j, rfl⟩
          refine Submodule.span_mono ?_ hj
          rintro _ ⟨a, rfl⟩
          exact ⟨some a, rfl⟩)
    have w064842 : aeval z h ≠ 0 := by
      rw [← hφ, AlgHom.comp_apply]
      exact w767044
    have hmem : ∀ j, h * G j ∈ Ideal.span (insert (X b - 1) (Set.range (G ∘ μ))) := by
      intro j
      have hj := hh (some j)
      rw [Option.range_eq] at hj
      exact hj
    have hH : ∀ j, ∃ H, aeval y H ≠ 0 ∧ H * G j ∈ Ideal.span (Set.range (G ∘ μ)) := fun j =>
      w902701 (f := G ∘ μ) (fun a => ⟨e (μ a), he (μ a)⟩) ⟨e j, he j⟩ hb w064842
        (hmem j)
    choose H w471291 w568824 using hH
    refine ⟨μ, ?_, map (algebraMap k ℂ) (∏ j, H j), ?_, ?_⟩
    · have hgr : ∀ j, w466165 (map (algebraMap k ℂ) (G j)) y = (y b) ^ (e j - 1) • w j := by
        intro j
        rw [hw, ← w578223 (he j) hb]
        funext i
        simp [w466165, pderiv_map, MvPolynomial.eval_map, aeval_def]
      convert w436712.units_smul fun a => Units.mk0 ((y b) ^ (e (μ a) - 1)) (pow_ne_zero _ hb) using 1
      funext a
      simp [hgr, Units.smul_def]
    · rw [MvPolynomial.eval_map, ← aeval_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => w471291 j
    · intro j
      have h1 : (∏ i, H i) * G j ∈ Ideal.span (Set.range (G ∘ μ)) := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem H (Finset.mem_univ j)
        rw [hc, mul_comm (H j) c, mul_assoc]
        exact Ideal.mul_mem_left _ _ (w568824 j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have w986095 : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := w469353 ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact w986095 j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (w961278 j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end w439130.w772194
