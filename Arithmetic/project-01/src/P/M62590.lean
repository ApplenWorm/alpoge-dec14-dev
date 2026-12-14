import Mathlib
import P.M84265
set_option autoImplicit false

noncomputable section
namespace w810138.w468798
open Matrix Complex

variable {g M : ℕ}

private theorem w310208 {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

private theorem w034675 (w367541 : w153466) (w337210 : w255218) {c₀ : w529675 g M}
    {T : Finset (w529675 g M)} (hcard : T.card = 4 ^ g) {W : Set (w300491 g)}
    (hW : w989219 (w500648 M) W) (w713276 : ∃ v ∈ w131897 M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (w598970 M c₀ T '' {v ∈ w131897 M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, w328628⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, w026422⟩ := w713276
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, w026422⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (w337210 g M c₀ T hcard).1 f
    obtain ⟨F', hF', w844323⟩ := (w337210 g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ w500648 M, v556251 (w500648 M) {τ ∈ w499241 g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ w499241 g | F τ = 0} ∪ {τ ∈ w499241 g | F' τ = 0} := by
      intro τ hτ
      have w925897 : τ ∈ w499241 g := by rw [w328628] at hτ; exact hτ.1
      have hsym : sym (w074208 τ) = τ := ((w367541 g).1 τ w925897)
      have w158879 : w074208 τ ∈ w624951 g := by show sym (w074208 τ) ∈ w499241 g; rw [hsym]; exact w925897
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨w186381, hfne⟩ := (hFf _ w158879).1 (by rw [hsym]; exact hcon.1 w925897)
      obtain ⟨-, w332931⟩ := (w844323 _ w158879).1 (by rw [hsym]; exact hcon.2 w925897)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨w074208 τ, ⟨w186381, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne w332931
    have hmem : ∀ (G : w300491 g → ℂ) (p : MvPolynomial (Option (w529675 g M)) ℂ),
        (∀ v ∈ w624951 g, (G (sym v) ≠ 0 ↔ v ∈ w131897 M c₀ T ∧ MvPolynomial.eval (w598970 M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ w499241 g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (w598970 M c₀ T '' {v ∈ w131897 M c₀ T | sym v ∈ W}) := by
      intro G p w268925 w541321
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨w186381, w002246⟩, rfl⟩
      by_contra w183632
      exact (w268925 v w186381.1).2 ⟨w186381, w183632⟩ (w541321 w002246).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' w844323 h)

private theorem w362273 (w337210 : w255218) {c₀ : w529675 g M} {T : Finset (w529675 g M)}
    (hcard : T.card = 4 ^ g) {W : Set (w300491 g)} (hW : w989219 (w500648 M) W) {v : w541248 g}
    (w573381 : v ∈ w131897 M c₀ T) :
    w598970 M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
            (MvPolynomial.vanishingIdeal ℂ (w598970 M c₀ T '' {u ∈ w131897 M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun w002246 => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨w573381, w002246⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, w328628⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (w529675 g M)) ℂ,
      (∀ u ∈ w131897 M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (w598970 M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (w598970 M c₀ T '' {u ∈ w131897 M c₀ T | sym u ∈ W}) := by
    intro F w875129 f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, w738766⟩, rfl⟩
    rw [w328628] at w738766
    exact (hf u hu).1 (w738766.2 F w875129)
  rw [w328628]
  refine ⟨w573381.1, fun F w875129 => ?_⟩
  obtain ⟨f, hf⟩ := (w337210 g M c₀ T hcard).2 F (hS w875129)
  exact (hf v w573381).2 (hx f (hfP F w875129 f hf))

private theorem w170513 {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (w367541 : w153466)
    (hB : Base g M c 𝒯) {c₀ : w529675 g M} {T : Finset (w529675 g M)} (hT : T ∈ 𝒯)
    (x : Option (w529675 g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (w529675 g M)) ℂ,
      (∀ v ∈ w131897 M c₀ T, MvPolynomial.eval (w598970 M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ w598970 M c₀ T '' w131897 M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v w573381 => by
      simp [w598970, v455516, w573381.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v w573381 => by
      obtain ⟨-, hn, hχ⟩ := w573381
      unfold w344779 at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, w598970, Option.elim_none,
        Option.elim_some, v455516, w344779]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have w728137 : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have w307406 : ∀ (k : ℕ) (Q : MvPolynomial (w529675 g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ w499241 g, MvPolynomial.eval (w814753 M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ w579418
    have := hx (MvPolynomial.rename some Q) fun v w573381 => by
      rw [MvPolynomial.eval_rename]
      have w502249 : w598970 M c₀ T v ∘ some = (w814753 M (sym v) c₀)⁻¹ • w814753 M (sym v) := by
        funext i
        simp [w598970, v455516, div_eq_inv_mul]
      rw [w502249, w310208 hQ, w579418 _ w573381.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, w336925⟩ := hB.image (fun i => x (some i)) ⟨T, hT, w728137⟩ w307406
  have hsym : sym (w074208 τ) = τ := (w367541 g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * w814753 M τ i := fun i => congrFun w336925 i
  have hn : w814753 M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * w344779 M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, w344779]
  refine ⟨w074208 τ, ⟨by show sym (w074208 τ) ∈ w499241 g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply w728137
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [w598970, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [w598970, Option.elim_some, v455516, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem w506836 : w545117 := by
  intro w367541 w337210 g M 𝒯 hL c₀ T hT W hW w713276
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (w598970 M c₀ T '' {v ∈ w131897 M c₀ T | sym v ∈ W}),
    w034675 w367541 w337210 hcard hW w713276, fun x hx => ?_,
    fun v w573381 => w362273 w337210 hcard hW w573381⟩
  refine w170513 w367541 hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, w573381, rfl⟩
  exact hp v w573381.1

end w810138.w468798
