module
public import P.M68265

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w824930

open MvPolynomial Module Fintype

theorem w421426 {κ σ K : Type} [Field K] [CharZero K] (z : κ → K) (t : σ → κ)
    (hind : AlgebraicIndependent ℚ (z ∘ t)) (k : κ) (hk : IsIntegral (w364882.w978860 (z ∘ t)) (z k)) :
    ∃ G : Polynomial (MvPolynomial σ ℚ), G.Monic ∧
      aeval z ((G.map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom).eval (X k)) = 0 := by
  obtain ⟨p, w527694, hp⟩ := hk
  have hmem : ∀ g, aeval (z ∘ t) g ∈ w364882.w978860 (z ∘ t) := fun g => by
    rw [w364882.w978860, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  let w873201 : MvPolynomial σ ℚ →ₐ[ℚ] w364882.w978860 (z ∘ t) := (aeval (z ∘ t)).codRestrict _ hmem
  have hsurj : Function.Surjective w873201 := by
    rintro ⟨c, hc⟩
    rw [w364882.w978860, Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨g, rfl⟩ := hc
    exact ⟨g, rfl⟩
  have hinj : Function.Injective w873201 := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.mp hind) (congrArg Subtype.val h)
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective w873201.toRingHom hsurj p
  refine ⟨G, Polynomial.monic_of_injective hinj w527694, ?_⟩
  have key : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom.comp
      (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom =
      (algebraMap (w364882.w978860 (z ∘ t)) K).comp w873201.toRingHom := by
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    rfl
  have h1 := w881120 (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom
    (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom G (X k)
  have h2 : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom (X k) = z k := by simp
  have h3 : ((G.map w873201.toRingHom).map (algebraMap (w364882.w978860 (z ∘ t)) K)).eval (z k) = 0 := by
    rw [Polynomial.eval_map]; exact hp
  rw [key, ← Polynomial.map_map, h2, h3] at h1
  exact h1

theorem w203000 {κ : Type} (p : MvPolynomial κ ℤ) :
    aeval (R := ℤ) (X : κ → MvPolynomial κ ℚ) p = map (Int.castRingHom ℚ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

theorem w004053 (hA : w734535) (hB : w088171) (hC : w286982) :
    w824930 := by
  intro K κ μ σ _ _ _ _ _ z t rel q f hind hint hclosed w441061 hq hle hf hcomap
  classical
  haveI := hq
  set φ : MvPolynomial κ ℚ →+* q.ResidueField := algebraMap _ _ with w121837
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := fun x => Ideal.algebraMap_residueField_eq_zero
  haveI : CharZero q.ResidueField := charZero_of_injective_ringHom (φ.comp C).injective
  have w147043 : Function.Injective t := hind.injective.of_comp
  obtain ⟨π, w250957, hπ⟩ := hA K κ σ z t q f hind hint hclosed hq hle hf hcomap
  obtain ⟨w271445, hj0⟩ := hC σ f hf
  set r : μ → κ → q.ResidueField := fun i j => φ (pderiv j (map (Int.castRingHom ℚ) (rel i))) with hr
  let S : Submodule q.ResidueField (κ → q.ResidueField) :=
    { carrier := {v | ∀ i, ∑ j, r i j * v j = 0}
      add_mem' := fun {a b} ha hb i => by
        simp only [Set.mem_setOf_eq] at ha hb
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c a ha i => by
        simp only [Set.mem_setOf_eq] at ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha i, mul_zero] }
  have w477261 : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ≤ q := by
    rw [← w441061]; exact hle
  have w225853 : ∀ v ∈ S, ∀ a ∈ RingHom.ker (aeval (R := ℚ) z), w059383 φ v a = 0 := by
    intro v w573381 a ha
    rw [w441061] at ha
    refine w056372 φ v hφ _ ?_ w477261 ha
    rintro _ ⟨i, rfl⟩
    exact w573381 i
  have w697901 : ∀ a ∈ q, ∃ c, ∀ v ∈ S, w059383 φ v a = c * w059383 φ v π := by
    intro a ha
    obtain ⟨s, hs, b, w718680⟩ := hπ a ha
    have hs0 : φ s ≠ 0 := fun h => hs ((hφ s).1 h)
    refine ⟨φ b / φ s, fun v w573381 => ?_⟩
    have h0 := w225853 v w573381 _ w718680
    rw [w403396, w345168, w345168, (hφ a).2 ha, (hφ π).2 w250957] at h0
    field_simp
    linear_combination h0
  have hfq : rename t f ∈ q := by
    have : f ∈ q.comap (rename t) := hcomap ▸ Ideal.mem_span_singleton_self f
    exact this
  obtain ⟨c, hc⟩ := w697901 _ hfq
  let Ψ : (κ → q.ResidueField) →ₗ[q.ResidueField] (Option σ → q.ResidueField) :=
    { toFun := fun v o => o.elim (w059383 φ v π) (fun j => v (t j))
      map_add' := fun a b => by
        funext o; cases o <;> simp [w059383, mul_add, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext o; cases o <;> simp [w059383, Finset.mul_sum, mul_left_comm] }
  let ℓ : (Option σ → q.ResidueField) →ₗ[q.ResidueField] q.ResidueField :=
    { toFun := fun w => ∑ j, φ (rename t (pderiv j f)) * w (some j) - c * w none
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun x a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring }
  have w102701 : ∀ v ∈ S, ℓ (Ψ v) = 0 := by
    intro v w573381
    show ∑ j, φ (rename t (pderiv j f)) * v (t j) - c * w059383 φ v π = 0
    rw [← w460086, hc v w573381, sub_self]
  have hinj : ∀ v ∈ S, Ψ v = 0 → v = 0 := by
    intro v w573381 h0
    have w452736 : w059383 φ v π = 0 := congr_fun h0 none
    have w846707 : ∀ j, v (t j) = 0 := fun j => congr_fun h0 (some j)
    have w190203 : ∀ a ∈ q, w059383 φ v a = 0 := fun a ha => by
      obtain ⟨c', hc'⟩ := w697901 a ha
      rw [hc' v w573381, w452736, mul_zero]
    have w994600 : ∀ g, w059383 φ v (rename t g) = 0 := fun g => by
      rw [w460086]; simp [w846707]
    funext k
    obtain ⟨G, w723505, w137131⟩ := w421426 z t hind k (hint k)
    set ρ := (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom with hρ
    have w305340 : (G.map (φ.comp ρ)).eval (φ (X k)) = 0 := by
      rw [← w881120]; exact (hφ _).2 (hle (RingHom.mem_ker.2 w137131))
    obtain ⟨H, w152520, w119855⟩ := w409677 (φ.comp ρ) (φ (X k)) G (w723505.map _).ne_zero w305340
    have hd := w013582 φ v ρ (fun g => w994600 g) (X k) H
    have w456579 : (H.map ρ).eval (X k) ∈ q := (hφ _).1 (by rw [w881120]; exact w152520)
    have w713276 : φ ((H.map ρ).derivative.eval (X k)) ≠ 0 := by
      rw [Polynomial.derivative_map, w881120]; exact w119855
    rw [w190203 _ w456579, w098978] at hd
    exact (mul_eq_zero.1 hd.symm).resolve_left w713276
  have hdim : finrank q.ResidueField S ≤ card σ := by
    let w038177 := Ψ.domRestrict S
    have w253125 : Function.Injective w038177 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj w.1 w.2 hw)
    have hrange : LinearMap.range w038177 ≤ LinearMap.ker ℓ := by
      rintro _ ⟨w, rfl⟩
      exact w102701 w.1 w.2
    have hlt : LinearMap.ker ℓ ≠ ⊤ := by
      intro h
      have hmem : (Pi.single (some w271445) 1 : Option σ → q.ResidueField) ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have w107972 : ℓ (Pi.single (some w271445) 1) = φ (rename t (pderiv w271445 f)) := by
        show ∑ j, φ (rename t (pderiv j f)) * (Pi.single (some w271445) 1 : Option σ → q.ResidueField) (some j) -
          c * (Pi.single (some w271445) 1 : Option σ → q.ResidueField) none = _
        rw [Finset.sum_eq_single w271445 (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
      rw [w107972, hφ] at hmem
      apply hj0
      have : pderiv w271445 f ∈ q.comap (rename t) := hmem
      rw [hcomap, Ideal.mem_span_singleton] at this
      exact this
    have h1 := LinearMap.finrank_range_of_inj w253125
    have h2 := Submodule.finrank_mono hrange
    have h3 := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h3
    omega
  obtain ⟨B, e, hcard, w557112⟩ := hB q.ResidueField κ μ r (card σ) S
    (Fintype.card_le_of_injective t w147043) (fun v w573381 => w573381) hdim
  refine ⟨B, e, hcard, fun hmem => w557112 ?_⟩
  have h := (hφ _).2 hmem
  rw [RingHom.map_det] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp only [r, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, pderiv_map]
  congr 1
  exact (w203000 _).symm

end w439130.w611278.w960669.w824930
