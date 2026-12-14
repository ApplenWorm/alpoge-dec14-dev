module
public import P.M09629
import P.M46627
import P.M53655

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111
open w466147

theorem w102848 : w466147 := by
  intro w107972 w477261 G G' hlift hrep w270241 hcover w150941 N Q err w423081 F K _ _ _ _ P t₀ y₀ g g' hK hgen w245098 w795580
    hgg' hQ
  classical
  have hG := hlift.1
  set H := v319926 P with w736681
  have w152520 : 0 ≤ H := w079567 P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, w240261, w138102, w956205⟩ := w270241 F K P t₀ y₀ g H hK w245098 w795580 le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, w943557, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ w240261
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set w889255 := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := w310574 hH₁ (w533586 hG g₁)
  have w374471 : H₂ ≤ H₃ := w310574 (hH₁.trans hH₂) (w533586 hG g₂)
  have w526372 : H₃ ≤ H₄ := w310574 ((hH₁.trans hH₂).trans w374471) (w533586 hG g₃)
  have w178258 : g₁ ≤ g₂ := v190449 hG g₁
  have w358239 : g₂ ≤ g₃ := v190449 hG g₂
  have w083585 : g₃ ≤ g₄ := v190449 hG g₃
  have w193317 := w240261.model
  have w378312 : 𝓑.D 𝓑.t = 1 := 𝓑.w308399
  obtain ⟨-, w782297⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ w193317 w378312 (w694040 w240261.degree w178258)
    (w240261.height_le.trans hH₂)
  obtain ⟨-, w542667⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ w193317 w378312
    (w694040 w240261.degree (w178258.trans w358239)) ((w240261.height_le.trans hH₂).trans w374471)
  obtain ⟨w581284, w424256⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ w193317 w378312
    (w694040 w240261.degree ((w178258.trans w358239).trans w083585)) (((w240261.height_le.trans hH₂).trans w374471).trans w526372)
  obtain ⟨hli, -, w053551, -, -⟩ := w477261 F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans w053551))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have w288570 : 𝓑.D r ≠ 0 := w457607 hK 𝓑.D w378312 (w881853 hK hli ha)
  have w889418 : 2 * g₁ ≤ g₂ := (w173588 hG g₁).trans' (Nat.le_succ _)
  have w430257 : ∀ a, v208099 F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := w240261.w119525 a.1
    have := w642139 (hH₁) (w240261.basis a.1).2 (a.2 : ℕ)
    exact w645148 this (by omega) hH₂
  have w080306 : v208099 F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (w782297 s₀ s₀ (w430257 a₀) (w430257 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have w778728 : v208099 F 𝓑.t y₁ g₄ H₄ r :=
    (w542667 s₁ s₀⁻¹ (w645148 (w430257 a₁) w358239 w374471) w080306).1 _ (Or.inr (Or.inl rfl))
  have w839844 : 1 ≤ g₄ := w533586 hG g₃
  have w443423 : 0 ≤ H₄ := ((hH₁.trans hH₂).trans w374471).trans w526372
  have w378092 : ∀ f, v208099 F 𝓑.t y₁ g₁ H₁ f → v208099 F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    w645148 hf ((w178258.trans w358239).trans w083585) ((hH₂.trans w374471).trans w526372)
  set w767388 : Set (v566686 F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, v080867 O (𝓑.ω l) ≠ 0 ∧ v080867 O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (v080867 O 𝓑.t) ≠ 0 ∧ v080867 O s₀ ≠ 0 ∧
    ht (v080867 O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (v080867 O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (v080867 O b) ≤ G g₄ * (1 + H₄ + ht (v080867 O 𝓑.t))} with w864562
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have w373821 : w767388ᶜ.encard ≤ β := by
    have w009678 : ∀ a, v208099 F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : v566686 F K | v080867 O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((w424256 a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, v208099 F 𝓑.t y₁ g₄ H₄ a → v208099 F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : v566686 F K | (G g₄ : ℝ) * (1 + H₄ + ht (v080867 O a)) < ht (v080867 O b)}.encard ≤ G g₄ :=
      fun a b ha hb w838079 => (w424256 a b ha hb).2.2 w838079
    have w355033 : ∀ a, v208099 F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      w645148 (w430257 a) (w358239.trans w083585) (w374471.trans w526372)
    have w098450 : v208099 F 𝓑.t y₁ g₄ H₄ 𝓑.t := w482836 w839844 w443423
    have w932241 : v208099 F 𝓑.t y₁ g₄ H₄ y₁ := w126315 w839844 w443423
    have w307709 : 𝓑.D 𝓑.t ≠ 0 := by rw [w378312]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← w193317.natDegree_eq]
      exact w240261.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := w764477 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (w439130.w843312.w531718.w250281 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact w439130.w843312.w531718.w388843 𝓑 w240261.w119525 l l' 0
    have hroots : {O : v566686 F K | p.eval (v080867 O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : v566686 F K | p.eval (v080867 O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : v566686 F K | v080867 O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : v566686 F K | v080867 O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (w107972 F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, v208099 F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ v208099 F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨w378092 _ (w240261.basis l).1, w378092 _ (w240261.basis l).2⟩
    have w038838 : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have w487183 : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.w075722 l l
      simp [h] at this
    have w721042 : (⋃ l, {O : v566686 F K | v080867 O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => w009678 _ (hbasis l).1 (w038838 l)).trans ?_
      simp
    have w315701 : (⋃ l, {O : v566686 F K | v080867 O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => w009678 _ (hbasis l).2 (w487183 l)).trans ?_
      simp
    set w971503 := {O : v566686 F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set w101995 := {O : v566686 F K | p.eval (v080867 O 𝓑.t) = 0}
    set w529457 := {O : v566686 F K | v080867 O s₀ = 0}
    set w553107 := {O : v566686 F K | (G g₄ : ℝ) * (1 + H₄ + ht (v080867 O r)) < ht (v080867 O 𝓑.t)}
    set C : K → Set (v566686 F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (v080867 O 𝓑.t)) < ht (v080867 O b)}
    have hsub : w767388ᶜ ⊆ w971503 ∪ (⋃ l, {O : v566686 F K | v080867 O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : v566686 F K | v080867 O (𝓑.dual l) = 0}) ∪ w101995 ∪ w529457 ∪ w553107 ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w911673⟩, h7⟩, w376869⟩, w004267⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 w911673, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 w376869
      · exact not_lt.1 w004267
    have key : ∀ (s t : Set (v566686 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have w033666 := w009678 s₀ (w355033 a₀) hs₀
    have w574061 := hc3 r 𝓑.t w778728 w098450 w288570
    have w586233 := hc3 𝓑.t y₁ w098450 w932241 w307709
    have w734877 := hc3 𝓑.t t₀ w098450 (w378092 _ w138102) w307709
    have w089285 := hc3 𝓑.t y₀ w098450 (w378092 _ w956205) w307709
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ w581284 w721042) w315701) hroots) w033666) w574061) w586233) w734877) w089285).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have w206190 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, w206190]
      omega
    exact_mod_cast hβ'
  set w885911 : Set (v566686 F K) := {O | G' g * (1 + H + e) < ht (v080867 O t₀) + ht (v080867 O y₀)} with w028192
  by_contra w619423
  rw [not_le] at w619423
  set T := w885911 ∩ w767388 with hT
  have w725415 : G (w889255 + N g') + β ≤ G' (g + N g') ∧ G w889255 ≤ g' ∧ 64 * (1 + G (g₄ + w889255)) ^ 8 ≤ G' g := by
    have hle := v190449 hG
    have h2 := w173588 hG
    have hmono := hG.1
    have w033666 : g₄ = G^[4] g := rfl
    have hgB : w889255 ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have w911673 : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have w004267 : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have w754179 := Nat.le_mul_self g₃
        rw [w004267]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have w022956 : G (g₄ + w889255) ≤ G^[6] g := by
      have : g₄ + w889255 ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + w889255) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have w776429 : 9 ≤ G (g₄ + w889255) := by
      have := w551517 hG (b := g₄ + w889255) (by omega)
      omega
    have w832365 : ∀ b, G^[7] b ≤ G' b := fun b => (w496146 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have w783857 : g ≤ c := Nat.le_add_right _ _
      have w503436 : w889255 ≤ G^[4] c := hgB.trans ((hmono.iterate 4) w783857)
      have w880662 : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (w496146 hG c (Nat.zero_le 4))
      have hs : w889255 + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have w816346 : G (w889255 + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have w120277 : 27 ≤ G g₄ := w551517 hG (by have := w551517 hG (b := g₃ + 1) (by omega); omega)
        have w906209 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have w570746 := w088246 (G g₄) (by omega)
        have w534712 := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left w906209 3
          have w376869 : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ w906209
          have w004267 : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have w754179 : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have w206190 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [w206190]
          linarith
        have w911673 : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) w783857
        exact hb.trans (w570746.trans (w534712.trans w911673))
      have h7 := h2 (G^[6] c)
      have w376869 : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := w832365 c
      omega
    · have : G w889255 ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := w496146 hG g (by norm_num)
      have := w832365 g
      omega
    · have h1 := w785402 _ w776429
      have h3 := hG.2 (G (g₄ + w889255))
      have h4 : G (G (g₄ + w889255)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono w022956
      have := w832365 g
      omega
  have hTcard : (G (w889255 + N g') : ℕ∞) < T.encard := by
    have h1 : w885911.encard ≤ T.encard + w767388ᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ w767388
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (w889255 + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast w725415.1
    exact absurd ((w619423.trans_le h1).trans_le ((add_le_add hle w373821).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with w167327
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ v208099 F 𝓑.t y₁ w889255 H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (w943557 u hu).1 (by rw [h0, map_zero]), w645148 (w943557 u hu).2 (by omega) w374471⟩
    · obtain ⟨v, w573381, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(w943557 v w573381).1, w645148 ((w782297 v v (w943557 v w573381).2 (w943557 v w573381).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have w768535 : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have w382820 : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ w889255 := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, w000881, hz, w387345⟩ := w150941 N Q err w423081 F K P₁ 𝓑.t y₁ 𝓑.D w889255 g' H₃ Empty Unit 𝒰
    (w175851 𝓑.D) Empty.elim Subtype.val 𝒰 S T w193317 w378312 (w694040 w240261.degree (by omega))
    ((w240261.height_le.trans hH₂).trans w374471) (fun j => j.elim) w382820
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, w090713 (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans w374471⟩) w725415.2.1 hQ hTcard
  obtain ⟨⟨w764786, w343137⟩, hΦ, -⟩ := hx ()
  set O := x () with w838685
  obtain ⟨⟨w686547, w598112, w174061⟩, w124650, w121673, w052493, hτ, hb⟩ := w343137
  obtain ⟨w573916, w720060, w659377, w548326⟩ := (w107972 F K).1 O
  have w715959 : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have w025065 : ∀ f ∈ O.1, z.val f = v080867 O f := fun f hf => (w000881.mem (Sum.inr ()) f hf).2
  have w319505 : ∀ u ∈ Ξ, v080867 O u ≠ 0 ∧ v080867 O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨w025065 u (w715959 u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      w025065 _ (w715959 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have w749736 : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨w372549 (w124650 l).1, w372549 (w124650 l).2⟩
  have w701764 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem w686547 _) (w749736 a.1).2
  have w846446 := w701764 a₀
  have w523315 : s₀⁻¹ ∈ O.1 := w548326 s₀ w052493
  have w801573 : v080867 O r = v080867 O s₁ / v080867 O s₀ := by
    rw [hr, w469884 w720060 (w701764 a₁) w523315, w259337 w720060 w846446 w523315 hs₀, div_eq_mul_inv]
  have w938553 : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ v080867 O (𝓑.D u / u) = v080867 O (𝓑.D u) / v080867 O u := by
    intro u hu
    have w204069 := w715959 u (Finset.mem_union_left _ hu)
    have w140141 := w715959 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have w457044 := w548326 u (w319505 u hu).1
    have hu0 : u ≠ 0 := fun h0 => (w943557 u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem w140141 w457044, ?_⟩
    rw [div_eq_mul_inv, w469884 w720060 w140141 w457044, w259337 w720060 w204069 w457044 hu0, div_eq_mul_inv]
  set H' := ht (v080867 O 𝓑.t) + ht (v080867 O y₁) + ∑ l, (ht (v080867 O (𝓑.ω l)) + ht (v080867 O (𝓑.dual l)))
  have w312300 : ∀ l, ht (v080867 O (𝓑.ω l)) + ht (v080867 O (𝓑.dual l)) ≤
      ∑ l, (ht (v080867 O (𝓑.ω l)) + ht (v080867 O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (v080867 O (𝓑.ω l)) + ht (v080867 O (𝓑.dual l)))
      (fun _ _ => add_nonneg (w025458 _) (w025458 _)) (Finset.mem_univ l)
  have w406717 : w712604 𝓑 y₁ H' O := by
    refine ⟨w174061, w121673, fun f hf => ?_⟩
    have h0 := w025458 (v080867 O 𝓑.t)
    have h1 := w025458 (v080867 O y₁)
    have h2 : 0 ≤ ∑ l, (ht (v080867 O (𝓑.ω l)) + ht (v080867 O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (w025458 _) (w025458 _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨w686547, by linarith⟩
    · exact ⟨w598112, by linarith⟩
    · have := w312300 l
      have := w025458 (v080867 O (𝓑.dual l))
      exact ⟨(w749736 l).1, by linarith⟩
    · have := w312300 l
      have := w025458 (v080867 O (𝓑.ω l))
      exact ⟨(w749736 l).2, by linarith⟩
  have hcov := hloc O H' w406717 fun u hu => (w319505 u hu).1
  set E := (G w889255 : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (v080867 (x i) 𝓑.t) + ht (v080867 (x i) y₁))) / (g' + 1) + e
    with hE
  have w480449 := w387345 (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(w943557 u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have w359813 := w908620 Ξ (v080867 O) (fun k => v080867 O (𝓑.D k)) S (G g₁) E (x₁ := v080867 O s₁)
    (x₂ := v080867 O s₀) w052493 w319505
    (fun w ν hν w789863 => by
      obtain ⟨u, hu, w700477⟩ := (hcov w).1 ν hν w789863
      exact ⟨u, hu, by rw [← (w938553 u hu).2]; exact w700477 a₁, by rw [← (w938553 u hu).2]; exact w700477 a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, w700477⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (w700477 a₁ a₁).1, (w700477 a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := w480449 (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (w000881.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [w025065 _ (w715959 _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = v080867 O (𝓑.D k) / v080867 O k := fun k hk => by
        rw [← (w938553 k hk).2]
        exact w025065 _ (w938553 k hk).1
      have ha' : (fun v => v080867 O (𝓑.D (a v)) / v080867 O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => v080867 O (𝓑.D (b w)) / v080867 O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← w801573] at w359813
  have hunit : ∑ i : Unit, (ht (v080867 (x i) 𝓑.t) + ht (v080867 (x i) y₁)) = ht (v080867 O 𝓑.t) + ht (v080867 O y₁) := by
    simp [w838685]
  rw [hE, hunit] at w359813
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + w889255) with w357003
  have w295639 := hG.1
  have w998494 : ∀ b, b ≤ g₄ + w889255 → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast w295639 hb
  have w189922 : g ≤ g₁ := v190449 hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := w725415.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast w725415.2.2
  exact w352519 (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (w241775 := G g₄) (w976467 := G w889255)
    (Nat.cast_nonneg _) w152520 he0
    ⟨Nat.cast_nonneg _, w998494 _ (by omega)⟩ ⟨Nat.cast_nonneg _, w998494 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, w998494 _ (by omega)⟩ ⟨Nat.cast_nonneg _, w998494 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, w998494 _ (by omega)⟩ ⟨Nat.cast_nonneg _, w998494 _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => w025458 _) (w025458 _) (w025458 _) (w025458 _) w359813 hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) w764786

end w387988.w897473
