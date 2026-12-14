import P.M50277
import P.M57367

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial w357961.w560388.w846893 w439130.V.w618655
open w820376.w057328.w694892

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def w771360 (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : w300491 p ι Ω)
    (v : v973332 fun _ : ι => m + 1) : MvPolynomial (v973332 fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (w573376 (m := m) x v)
  else w881610 T x (w433003 (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem w889677 (T : Finset ι) (x : w300491 p ι Ω) (q : w759676.w330045 K
    (m + 1) ι) :
    eval (w573376 x) (w881610 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [w881610, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [w881610, ev, aeval_X]
    split_ifs <;> simp [w573376]

omit [Fact p.Prime] in
private theorem w411685 (T : Finset ι) (x : w300491 p ι Ω) (u : v973332 fun _ : ι => m + 1) :
    w881610 (K := K) T x (X u) = if u.1.1 ∈ T then C (w573376 x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem w185273 (T : Finset ι) (x : w300491 p ι Ω)
    (q : w759676.w330045 K (m + 1) ι) {w : v973332 fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (w881610 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [w881610, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, w411685]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem w952355 (T : Finset ι) (x : w300491 p ι Ω)
    (q : w759676.w330045 K (m + 1) ι) {w : v973332 fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (w881610 T x q) = w881610 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [w881610, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, w411685]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem w348134 {S : Type} [CommRing S] [Algebra K S] {y y' : w300491 p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (w759676.w092630 p K y F).coeff j = (w759676.w092630 p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (w759676.w092630 p K y F) =
      WittVector.truncate (j + 1) (w759676.w092630 p K y' F) := by
    simp only [w759676.w092630, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem w693781 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : v973332 fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (w433003 (m := m) ρ i j) = 0 := by
  classical
  set ψ : w759676.w330045 K (m + 1) ι →ₐ[K] w759676.w330045 K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (w433003 (m := m) ρ i j) = w433003 (m := m) ρ i j := by
    have e1 : ψ (w433003 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (w759676.w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (w759676.w092630 p K (w317477 p
        (fun _ : ι => m + 1) K) (ρ i)) =
        w759676.w092630 p K
            (fun l => WittVector.map ψ.toRingHom (w317477 p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [w759676.w092630, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, w433003]
    refine w348134 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [w317477, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : v973332 (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem w823585 [CharP K p] [Fintype ι] [Fintype (v973332 fun _ : ι => m + 1)]
    [DecidableEq (v973332 fun _ : ι => m + 1)] (w065240 : w618064)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : w300491 p ι Ω)
    (w553300 : w991101 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : v973332 (fun _ : ι => m + 1) =>
      eval (w573376 x) (pderiv w (w771360 T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (v973332 fun _ : ι => m + 1) =>
    eval (w573376 x) (pderiv w (w771360 T ρ x v)) with hM
  have w436837 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (v973332 fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w w573381
    simp [hM, w771360, w573381, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (v973332 fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (w433003 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w w573381
    simp only [hM, Matrix.of_apply, w771360, ite_eq_right w573381]
    split_ifs with hw
    · rw [w185273 T x _ hw, map_zero]
    · rw [w952355 T x _ hw, w889677]
  let b : (v973332 fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have w378092 : ∀ v : (v973332 fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases w573381 : v.1.1 ∈ T
    · rw [hT v w w573381, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w w573381]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right w573381, ite_eq_right hw] at hvw
          have := w378092 v; have := w378092 w
          omega
        rw [w693781 ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let w141201 : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have w758730 : w141201.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := w553300.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, w141201, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v w573381
    have h1 := w378092 v
    have h2 := w378092 v₀
    simp only [b] at w573381
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at w573381 ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have w573381 : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (w573381 v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (w573381 v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (w141201.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (w573381 v).1, ite_eq_right (w573381 w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (w573381 ⟨_, hvb⟩).2
      obtain rfl : j' = L := (w573381 ⟨_, hwb⟩).2
      exact w065240 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show w141201.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix w141201 from rfl,
      ← RingHom.map_det]
    exact fun h => w758730 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem w309600 [CharP K p] [Fintype ι] (w065240 : w618064)
    (w147444 : w331910) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : w300491 p ι Ω)
    (w214820 : ∀ i ∉ T, w759676.w931022 (m + 1) (w759676.w092630 p K x (ρ i)) 0)
    (w553300 : w991101 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : w759676.w330045 K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : w759676.w330045 K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (w759676.w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := v973332 fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (w759676.w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := w369687 (w771360 (m := m) T ρ x) (w573376 x)
    (fun v => by
      unfold w771360
      split_ifs with h
      · simp
      · rw [w889677, w433003, w038720 x (ρ v.1.1) v.2]
        simpa using w214820 v.1.1 h v.1.2 v.2)
    (w823585 w065240 T ρ x w553300)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (w573376 (m := m) x v) else X v
  have w221642 : ∀ q : w759676.w330045 K (m + 1) ι, σ (w881610 T x q) =
      w881610 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [w881610, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [w881610, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have w420003 : ∀ q, eval (w573376 x) (σ q) = eval (w573376 x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine w147444 p m K Ω ι T x hInj G f (σ s₀) (by rwa [w420003]) ?_
  have h1 := hmul (w881610 T x f) (by rw [w889677, hf])
  have h2 : σ (s₀ * w881610 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (w771360 (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, w221642, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold w771360
  split_ifs with h
  · simp [σ, h]
  · rw [w221642]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem w498650 : w011524 := by
  intro w065240 w147444 w099240 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J w214820 w553300 hInj w674493 t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with w694965
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, w759676.w931022 (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', w759676.w092630, MvPolynomial.eval_map] using w214820 i hi
  have h2 : w991101 T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v w573381 w441061 => w553300.2 v w573381 fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact w553300.1 i hi
    · have := w441061 i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, w759676.w092630] using w674493 i hi k
  obtain ⟨x', w149453, w914168⟩ := w099240 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', w149453, fun f hf => ?_⟩
  obtain ⟨s, hs, w827350⟩ := w309600 w065240 w147444 T ρ x w214820 w553300 hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (w759676.w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (w873292 (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change w652623 p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [w038720 x' (ρ i) hj]
    have := w914168 i hi j (by omega)
    convert this using 2
    simp only [ρ', w759676.w092630, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : w652623 p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle w827350
  rw [map_mul] at hmem
  refine w652623.v058612 ?_ hmem
  rw [w686761 w149453]
  exact hs

end w403962.w820376.w057328
