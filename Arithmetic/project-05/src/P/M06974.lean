module
public import P.M22119
public import P.M15460

@[expose] public section

noncomputable section
namespace w439130.w056610.w794688
open w351061 MvPolynomial w439130.V w439130.V.w618655

theorem w674203 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : w874488.v748001 P m k f)
    {t : ℕ} (u : Fin t → P.K) (hcov : ∀ p a l i, ∃ j, u j = 𝒞.u p a l i)
    (w003287 : ∀ i b, (∃ j, u j = P.x i / P.x b) ∧ ∃ j, u j = 1 + P.x i / P.x b) :
    w369756 P m k u f := by
  classical
  intro O b hQ hb
  obtain ⟨p, hpb, hps⟩ := w490045 𝒞 O b hQ hb
  subst hpb
  set b := 𝒞.w667821 p
  let w759489 : Prop := ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  let Q : (Fin P.n → Fin t) → Prop := fun I =>
    P.w965591 (u ∘ I) ≠ 0 ∧ (w759489 → ∀ l, O.valuation (u (I l)) = 1)
  obtain ⟨S, e, w901280, w970961⟩ := w147141 P O b hb
  choose j₁ hj₁ using fun i => (w003287 i b).1
  choose j₂ hj₂ using fun i => (w003287 i b).2
  set I₀ : Fin P.n → Fin t := fun l => if e l then j₂ (S l) else j₁ (S l)
  have hI₀ : u ∘ I₀ = fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b := by
    funext l
    simp only [Function.comp_apply, I₀]
    split_ifs
    · exact hj₂ _
    · exact hj₁ _
  have w686030 : Q I₀ := by
    refine ⟨hI₀ ▸ w901280, fun _ l => ?_⟩
    have := congrFun hI₀ l
    simp only [Function.comp_apply] at this
    rw [this]
    exact w970961 l
  obtain ⟨I, hIQ, w651298⟩ := Finset.exists_max_image (Finset.univ.filter Q)
    (fun I => O.valuation (P.w965591 (u ∘ I))) ⟨I₀, by simp [w686030]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIQ w651298
  set J := P.w965591 (u ∘ I)
  have w632629 : J ≠ 0 := hIQ.1
  have hs0 : w874488.w806722 P b (𝒞.s p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact zero_ne_one hps
  refine ⟨I, w632629, fun i => ?_, hIQ.2⟩
  have w502249 : ∀ a l, P.w965591 (𝒞.u p a l) / J ∈ O := by
    intro a l
    by_cases hL : P.w965591 (𝒞.u p a l) = 0
    · rw [hL, zero_div]
      exact O.zero_mem
    choose I' hI' using hcov p a l
    have hcomp : u ∘ I' = 𝒞.u p a l := funext hI'
    have hQ' : Q I' := by
      refine ⟨hcomp ▸ hL, fun ⟨j, hj⟩ l' => ?_⟩
      rw [hI']
      exact w584784 𝒞 O p hb hps j hj a l l'
    have hle := w651298 I' hQ'
    rw [hcomp] at hle
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have w354342 := 𝒞.expand p i
  have hf : f i / P.x b ^ k =
      (w874488.w806722 P b (𝒞.s p))⁻¹ *
        ∑ a, w874488.w806722 P b (𝒞.c p i a) * ∏ l, P.w965591 (𝒞.u p a l) := by
    rw [← w354342, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have w036682 : f i / (P.x b ^ k * J ^ m) = (w874488.w806722 P b (𝒞.s p))⁻¹ *
      ∑ a, w874488.w806722 P b (𝒞.c p i a) * ∏ l, (P.w965591 (𝒞.u p a l) / J) := by
    rw [← div_div, hf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [w036682]
  refine mul_mem ?_
    (sum_mem fun a _ => mul_mem (w492101 P O b hb _) (prod_mem fun l _ => w502249 a l))
  rw [← O.valuation_le_one_iff, map_inv₀, hps, inv_one]

end w439130.w056610.w794688
