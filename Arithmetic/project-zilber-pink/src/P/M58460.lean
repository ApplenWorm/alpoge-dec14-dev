import P.M00775
import P.M28137

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w923489 {d n : ℕ} (l : Fin d) : Function.Injective (w520191 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have w610183 : j = j' := congrArg (fun v : v973332 (w158898 d n) => v.1.2) h
  subst w610183
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem w569072 {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : v174850 (w158898 1 n)) :
    w731930 p (mapDomain (w520191 l) J) l' = if l' = l then w731930 p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add J J' w513829 hJ' =>
    rw [mapDomain_add]
    simp only [w731930, map_add] at w513829 hJ' ⊢
    rw [w513829, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, w731930, w731930, Finsupp.weight_single, Finsupp.weight_single]
    have w573381 : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [w520191, h, w573381]
    · simp [w520191, h, Ne.symm h]

private theorem w456614 {d n : ℕ} (p : ℕ) (l : Fin d) (b : v174850 (w158898 d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : w731930 p b l = 0 := by
  rw [w731930, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v w573381 => by simp [hb v w573381]

private theorem w792439 {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : v174850 (w158898 d n)) :
    v957260 p 1 a = ∑ l, (w731930 p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [w723958]
  simp

theorem w614769 : w280465 := by
  intro w525304 g₁ d n M p _ hB K _ _ _ θ Q hθ hQ w494155
  by_contra w307765
  have w795580 : ∀ (z : Fin d → ℤ) a, a ∈ (v159054 _ K (w664217 p K z) Q).support → v957260 p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := w663388 ha
    refine le_trans ?_ (w606670.1 hQ q hq)
    rw [w792439, w792439]
    gcongr with l
    exact_mod_cast hle l
  have w842472 : ∀ (x y : v174850 (w158898 d n)) l, w731930 p (x + y) l = w731930 p x l + w731930 p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ w892680 d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (v159054 _ K (w664217 p K z) Q).support,
        ∀ l ∈ S, (w731930 p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : w664217 p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [w664217]
      rw [h0, w540329, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 w307765
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, w552476, w333658, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := v159054 _ K (w664217 p K z) Q with hP
      set b : v174850 (w158898 d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : v174850 (w158898 1 n) := a.comapDomain (w520191 l) (w923489 l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v w573381 => by
        rw [hb, Finsupp.support_filter] at w573381
        exact (Finset.mem_filter.1 w573381).2
      have hab : a = b + mapDomain (w520191 l) I := by
        ext v
        by_cases w573381 : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (w520191 l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext w573381.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : v973332 (w158898 d n) => v.1.1 ≠ l) a (not_not.2 w573381),
            zero_add, mapDomain_apply_of_injective (w923489 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : v973332 (w158898 d n) => v.1.1 ≠ l) a w573381,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact w573381 (congrArg (fun v : v973332 (w158898 d n) => v.1.1) hw).symm
      obtain ⟨c, hc, w592256⟩ := w525304 p K d n l b hbl
      have w055339 : ∀ J : v174850 (w158898 1 n), w731930 p (mapDomain (w520191 l) J) l = w731930 p J 0 := fun J => by
        rw [w569072]
        simp
      have w001524 : ∀ (J : v174850 (w158898 1 n)) (l' : Fin d), l' ≠ l → w731930 p (mapDomain (w520191 l) J) l' = 0 :=
        fun J l' h => by
          rw [w569072]
          simp [h]
      have w860387 : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ w271546 p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine w606670.2 fun J w513829 => ?_
        have hJ' : b + mapDomain (w520191 l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 w513829
        have h1 := w795580 z _ hJ'
        rw [w792439] at h1
        rw [w792439, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (w731930 p (b + mapDomain (w520191 l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [w842472, w456614 p l b hbl, w055339, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : w892680 1 n (d * M) = w892680 d n M := by
        simp only [w892680]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w892680 1 n (d * M)) ∧
          c P ∉ w084218 _ K (w664217 p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact w860387 (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have w038838 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [w038838, w084218, Submodule.mem_comap, AlgHom.toLinearMap_apply, w230301, ← w592256] at hnot
      push Not at hnot
      obtain ⟨J, w513829, w707024⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (w520191 l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases w425870 : i = l
        · rw [w425870, Pi.add_apply, Pi.single_eq_same, w333658 l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne w425870, add_zero]
          exact w552476 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, w333658 i hi.2]
      · have e : w664217 p K (z + Pi.single l (ω 0)) = w664217 p K (Pi.single l (ω 0)) + w664217 p K z := by
          funext i
          simp [w664217, add_comm]
        rw [e, w150186, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 w513829
      · rw [w842472]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, w456614 p l b hbl, zero_add, w055339]
          rw [w792439, Fin.sum_univ_one] at w707024
          exact w707024
        · have w713276 : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => w731930 p x l') hab
          simp only [w842472, w001524 _ l' w713276, add_zero] at e
          rw [w001524 _ l' w713276, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, w552476, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < v957260 p 1 a := w230301.1 (w494155 z w552476) a ha
  rw [w792439] at h2
  have h3 : ∑ l, (w731930 p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end w439130.w846084
