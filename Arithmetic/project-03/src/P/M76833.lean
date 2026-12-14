module

public import P.M87805

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Module

private theorem w669701 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

private theorem w206798 {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [w669701 (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem w104209 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem w867151 {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

private theorem w547323 : Computable fun N : ℕ => (N + 1) ^ N :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.succ Primrec.id).to_comp

theorem w255203 : w582910 := by
  refine ⟨fun N => (N + 1) ^ N, w547323, ?_⟩
  intro 𝒞 g M N hT hS
  obtain ⟨-, w693887, w322887, value, c, hc, H⟩ := hT
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := hS
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have w403134 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  have w146431 : ∀ j, (q j).natDegree ≤ N := fun j => (hq j).2.2.1
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨w901684, w928099⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : w667951 M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have w336326 : w901684 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [w928099, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [w928099]
    ext
    simp
  obtain ⟨w846178, hzs⟩ : ∃ w846178 : 𝒞.θ ⊕ 𝒞.η → ℂ, w846178 = fun u =>
      w901684⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.w060533 w693887 (fun j => value j τ) τ u := ⟨_, rfl⟩
  have w308604 : w846178 ∘ Sum.inl = i ∘ (y ∘ w693887) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.w060533, w928099, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ w336326 _
  have w298649 : ∀ G ∈ 𝒞.I, aeval w846178 G = 0 := fun G hG => by
    rw [hzs]
    exact w206798 _ 𝒞.I 𝒞.w582376 _ hrel _ hG
  have w715262 : aeval w846178 (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.w720922 α
    rw [hzs, w669701 hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w336326)) hα
  have w328628 : ∀ f, aeval w846178 (𝒞.W f) = w901684⁻¹ ^ 𝒞.k₁ * (c * w593078 M τ (w322887 f)) := fun f => by
    rw [hzs, w669701 (𝒞.w945878 f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have w639332 : (aeval (R := ℤ) w846178).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ w693887)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval w846178 (rename Sum.inl P) = i (aeval (y ∘ w693887) P)
    rw [aeval_rename, w104209, w308604]
  have w432456 : ∀ j, Polynomial.aeval (w846178 (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ w693887)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) w846178).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := w298649 _ (w403134 j)
    rw [Polynomial.hom_eval₂, w639332] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => w846178 (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact w432456 j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨w846178 (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have w167635 : i' ∘ 𝒞.w071940 (y ∘ w693887) y' = w846178 := by
    funext u
    rcases u with a | j
    · exact (congrFun w308604 a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', w693887, w322887, y', c * w901684⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero w336326)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have hL := w867151 (K := L) (fun j => w846178 (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, w432456 j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (N + 1)
      fun j _ => (w146431 j).trans N.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right N.succ_pos hη
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [w104209, w167635]
    exact w298649 G hG
  · intro h
    apply w715262
    rw [← w167635, ← w104209, h, map_zero]
  · intro f
    rw [w104209, w167635, w328628 f]
    ring

end w439130.w611278
