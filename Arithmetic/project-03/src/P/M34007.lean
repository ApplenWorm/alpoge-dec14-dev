module
public import P.M71376

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

private theorem w584670 {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem w960183 {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : w796906 P coord) (s : Fin d → ℂ) :
    (w461471 P coord s).Finite := by
  classical
  choose E w132949 hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, w588340] at h0
  exact (Polynomial.mem_roots ((w132949 i).map _).ne_zero).2 h0

private theorem w740220 {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have w532567 : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v w573381
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 w573381
      intro htop
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ (LinearMap.ker L).restrictScalars ℝ := htop ▸ trivial
      have : L (Pi.single i 1) = 0 := hmem
      simp [L, Pi.single_apply] at this
      exact hi this
    rw [ae_iff]
    have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℂ)) _ hL
    convert h0 using 2
    ext b
    simp [L]
  have w264725 : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [w532567 (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := w264725.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun w713276 => hb (x, y) ⟨hx, hy⟩ w713276 ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem w743688 (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem w717202 : w016411 := by
  intro w637603 hA hB hC hD hE hF hG ι _ P hP h p hp w183322 E _ _ _ Φ V w₀ hV hw₀ hΦ hinj w877308 w087236
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [w877308]; exact hcov
  have w002306 : h ∉ P := fun hm => w183322 ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, w862875, w026968⟩ := w637603 ι P hP h w002306
  have hrank := hC ι P h d w862875 hP w026968 E Φ V w₀ hV hw₀ hΦ hinj w087236 hcov'
  have hdisc : aeval w862875.coord w862875.w739387 ∉ P := w026968.2.2.2.1 _ w026968.2.2.1
  have hg : h * aeval w862875.coord w862875.w739387 ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim w002306 hdisc
  have := w743688 ι d
  obtain ⟨a, w350689, w158765, w773225, ha4⟩ := ((hD ι P h d w862875 hP w026968).and
    ((hE ι P h d w862875 hP w026968 _ p hg).and ((hF ι P h d w862875 hP w026968 p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj w087236 hcov' hrank)))).exists
  rw [w877308] at ha4
  have w926297 : ∀ x ∈ w461471 P (w316795 a) (fun j => eval p (w316795 a j)),
      w172357 P (w316795 a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, w183322⟩
    · have hgx : eval x (h * aeval w862875.coord w862875.w739387) ≠ 0 := fun h0 => hxp (w158765 x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨w773225 x hx hxp ?_, hx1⟩
      rwa [w584670] at hx2
  obtain ⟨b, hb⟩ := w740220 (w960183 w350689
    (fun j => eval p (w316795 a j)))
  obtain ⟨𝒢, -, -, h𝒢, w205177⟩ := hA ι P hP h d (w316795 a) _ p w350689 hp
    (fun x hx => (w926297 x hx).2) hb (hB ι P d (w316795 a) p w350689 hp fun x hx => (w926297 x hx).1)
  exact ⟨d, 𝒢, h𝒢, w205177⟩

end w439130.w611278
