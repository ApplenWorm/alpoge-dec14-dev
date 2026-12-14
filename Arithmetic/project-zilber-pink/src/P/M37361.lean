import P.M43725
import P.M70911
import P.M02356

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField
open w056784 (v080436 w863139 w323743 w656811 w574571 w294455 v996760 w962428)
open w056784.P (v674267 v593690 w448691 w273801 w786984 w764603 v485831 w731071 w095371 w849590)
open w299695 (E w524132 Le v791119 w938564 w633640 up w579519)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w955659 : Prop := w656811 6 fun g r M 𝔲 D R => ∀ p ∈ w982834 g r, ∃ T ∈ w228282.v460018 (v482476 g 𝔲) p, w536022 M 𝔲 T ∧
  ∀ (k : w870640) [NumberField k], w642562.w882505 M ∈ k → (∀ i, w022064 (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (w022064 (w228282.co M T) i)) ∧ (w773707 k (w022064 (w228282.co M T))).ncard ≤ E 9 R
def w335099 : Prop := ∀ g r (𝔲 : Sub r) R, w591806 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, w155687 A) → w117227 𝔩 N →
  w117227 (v482476 g 𝔲 ⊔ 𝔩) (N + R)

lemma w084988 {g r M R R' : ℕ} {𝔲 : Sub r} {D : v974137 g r M 𝔲} (h : w323743 D R) (l : R ≤ R') : w323743 D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
lemma w064106 {R c : ℕ} (w595790 : w524132 R) (h : c ≤ E 130 R) : 2 * (c + 1) ≤ E 131 R ∧ E 130 R ≤ E 30 (E 131 R) ∧
    E 170 (E 1 (E 30 (E 131 R))) + R ≤ E 350 R ∧ E 1 (E 1 (E 30 (E 131 R))) ≤ E 350 R := by
  simp only [w579519, Nat.reduceAdd]
  exact ⟨v791119 w595790 (Le.mul Le.v952775 (Le.add (Le.v570375 h) Le.v952775)), up le_rfl,
    up (v791119 w595790 (Le.add (Le.v570375 le_rfl) (Le.v570375 (w633640 _ _)))), up le_rfl⟩
lemma w140750 {U c M μ n B : ℕ} (w091210 : w524132 U) (h1 : c ≤ U) (h2 : M ≤ U) (h3 : μ ≤ U) (h4 : n ≤ U)
    (hB : B = 2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U)) : B ^ 2 ≤ E 1 U ∧ 8 * M ^ 2 ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧
      μ + n * n ≤ E 1 U ∧ U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ E 1 U := by
  subst hB
  have h5 := le_refl U
  refine ⟨w938564 w091210 ?_, w938564 w091210 ?_, w938564 w091210 ?_, w938564 w091210 ?_, w938564 w091210 ?_⟩ <;>
  repeat' first | exact Le.v570375 (by assumption) | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow

set_option maxHeartbeats 600000 in
attribute [local irreducible] w299695.E in
theorem w975682 (G : w486896) (l : w326116) (gc : w475022) (wt : w930260) (h0 : v019152) (go : w928204 8) (al : w824166 8) (w935624 : w302155 8)
    (li : w955659) (w645297 : w335099) : w962428 := by
  classical
  intro w695730 hb w570589 g M lv r 𝔲 D R w785716 μ hμ 𝒢 pr a d H t p hp A1 A2 w887069
  have M0 := lv.1
  have w180261 : v080436 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  have w202300 : M ≤ R := (w633640 95 M).trans w785716.1.1
  have w595790 : w524132 R := lv.w744622.mono w202300
  have A := w810138.w557246.w329596 G.f.w464591
  have hu : w886607 𝔲 := D.symm
  have cut := w731071 (w982834 g r) D.θ pr (w633640 131 R) (a := a) (K := ⊤) fun _ => trivial
  have hV' : F.v556251 (w982834 g r) D.w357546 (v996760 (w982834 g r) D.θ 𝒢 a) := cut.v417229 (Set.subset_univ _)
  let a' : Option (Fin μ) → ℂ := fun o => o.elim (w642562.w882505 M) a
  have w006847 : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => by
    rw [w020079 M0, map_zpow₀]; exact congrArg (· ^ (4 : ℤ)) (h none)
  have cf : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → ∀ q q', F.v089376 (w982834 g r) D.θ σ q q' → q ∈ v996760 (w982834 g r) D.θ 𝒢 a →
      ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 a) q → q' ∈ v996760 (w982834 g r) D.θ 𝒢 a ∧ D.w293545 (D.v657442 q') = D.w293545 (D.v657442 q) ∧
        ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 a) q' := fun σ s q q' c m n => by
    obtain ⟨w630743, w367541⟩ := ((G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al g M lv r 𝔲 D).1).2.2 σ (w006847 σ s)).2 q q' c
    obtain ⟨w030712, w437510⟩ := (w367541 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
      ((w731071 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun i => s (some i)).v417229 subset_rfl)
    exact ⟨w030712.1 m, w630743, fun k => n (w437510 k)⟩
  obtain ⟨c, w879939, w570589⟩ := w570589 g M lv r R w785716.1
  obtain ⟨w085608, f1, f2, w207706⟩ := w064106 w595790 w879939
  have w695730 := w695730 g M w180261 r 𝔲 D _ (w084988 w785716 (w633640 131 R)) g r (2 * (c + 1)) _ le_rfl le_rfl (by omega) w085608 cut
  have hb := hb g M w180261 r 𝔲 D _ (w084988 w785716 (w633640 131 R)) μ (hμ.trans (w633640 131 R)) 𝒢
    fun F h => ⟨w095371 (pr F h).1 (w633640 131 R) (w633640 131 R), (pr F h).2⟩
  have pm : p ∈ w982834 g r := hp.1
  obtain ⟨T, w534253, nm, hn⟩ := li g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R w785716 p pm
  have w535036 : E 9 R ≤ E 30 (E 131 R) := (up le_rfl).trans f1
  have w175992 := (w633640 130 R).trans f1
  have w441057 := w879939.trans f1
  clear w085608 f1 w879939 cut
  generalize E 30 (E 131 R) = U at *
  have w091210 := w595790.mono w175992
  obtain ⟨q0, w087246, w105579, w358612, w862949⟩ := w140750 w091210 w441057 (w202300.trans w175992) (hμ.trans w175992) (w785716.2.1.trans w175992) rfl
  have w275361 := w175992.trans (w633640 1 U)
  have bQ := w091210.E 1
  generalize E 1 U = Q at *
  obtain ⟨B, w643057, hB, q0, w862949⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |(U : ℝ)| * (U ^ 3 * (1 + 4 * |(U : ℝ)|) + U) ≤ B ∧ (B * 2 ^ 0) ^ 2 ≤ Q ∧
      U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ Q :=
    ⟨2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U), le_add_of_nonneg_right (by positivity), by rw [Nat.abs_cast]; linarith,
      by rw [pow_zero, mul_one]; exact_mod_cast q0, by exact_mod_cast w862949⟩
  have w372261 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  have w609173 := w570589 _ (w372261 0).2 Q w275361 q0
  refine or_iff_not_imp_right.2 fun w266061 => ?_
  have hT := w534253.1
  have w485854 : w478944 (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (w884074 _ w534253)
  obtain ⟨w591753, -, w289926⟩ := cf (RingEquiv.refl ℂ) (fun _ => rfl) p T ⟨pm, hT, w485854⟩ hp w887069
  obtain ⟨dg, -, -⟩ := w273801 h0 A2
  obtain ⟨-, Ha, H0⟩ := w273801 h0 A1
  rw [← w175206 w485854] at dg ⊢
  have w744206 := v485831 h0 (n := 8 * M ^ 2) (by positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = w642562.w882505 M by rw [w642562.w882505]; push_cast; rfl] at w744206
  have w452954 : ∀ o, v674267 (a' o) ≤ H := by
    rintro (_ | i)
    exacts [w744206.2.trans_le H0, Ha i]
  let ξ := Sum.elim a' (w022064 (D.θ T))
  let η := w022064 (w228282.co M T)
  have nb : NumberField (⊥ : w870640) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, w614456⟩ : ∃ (k : w870640) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
      Module.finrank ℚ k ≤ Q * d := by
    obtain ⟨k₀, _, d0, m0⟩ := w744206.1.elim dg
    have w988070 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, w842983 ⊥ fun i => w810138.w557246.w351632 k₀ (w988070 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 w988070)))).trans (d0.trans (Nat.mul_le_mul_right d w087246))⟩
  have w402393 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → w521768 O σ → ∀ a ∈ (⊥ : w870640), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ w471619 ⊥ ξ i
  have w973183 : w642562.w882505 M ∈ k := mk (.inl none)
  obtain ⟨w916867, w501970⟩ := hn k w973183 fun i => mk (.inr i)
  replace w501970 := w501970.trans w535036
  obtain ⟨k₁, _, w980861, w330046, w097384⟩ : ∃ (k₁ : w870640) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ U * Module.finrank ℚ k := ⟨_, w842983 k w916867, le_sup_left, w471619 k η, w518627 A k w916867 w501970⟩
  obtain ⟨y, w715738⟩ : ∃ y, w703009 M T k₁ y := ⟨fun i => ⟨η i, w330046 i⟩, hT, w980861 w973183, fun _ => rfl⟩
  have w260716 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ o, σ (a' o) = a' o) → F.v089376 (w982834 g r) (w228282.co M) σ T T' → ¬ w903345 𝔲 (E 170 Q) T' := by
    rintro σ T' hσ w391106 ⟨𝔫, n1, w570428, w074350, w809400⟩
    obtain ⟨s1, s2, w624511⟩ := w765613 l hu n1 w570428
    refine w266061 ⟨σ, T', _, fun i => hσ (some i), w006847 σ hσ, ⟨pm, w391106.2.1, w958780 (fun z => D.v164908 pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, w624511 w074350, w622667 (w645297 g r 𝔲 R w785716.2.2.2 𝔫 _ n1.2.1 w809400) f2⟩
    rw [w606481 (w481614 D w391106), w175206 w485854]; ext i; simp [w022064]
  obtain ⟨w859823, w430513⟩ := w295469 ⊥ k mk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Module.finrank ℚ k := ⟨_, rfl⟩
  have w930011 : 1 ≤ δ := hδ ▸ Module.finrank_pos
  let 𝒮 := (w859823.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (w859823.diff (t := {ξ})), hδ]; exact (Set.ncard_le_ncard Set.diff_subset w859823).trans w430513
  let I := Nat.log 2 δ + 1
  have w774279 : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have w932084 : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := w506348 𝒮 (fun i w005195 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧
      F.v089376 (w982834 g r) (w228282.co M) σ T T') ∧ Sum.elim a' (w022064 (D.θ T')) = w005195 ∧ w775760 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |(U : ℝ)| B I
    (by linarith) (abs_nonneg _) (fun i S _ hS => by
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun x hx x' hx' e => by
        obtain ⟨_, -, rfl, -⟩ := hS x hx
        obtain ⟨_, -, rfl, -⟩ := hS x' hx'
        exact congrArg _ e]
      refine w361913 D hT (w372261 i).1 (fun s hs k N S a b c d => w695730 s hs k N S a b c (by rwa [one_div])) _
        (Finset.forall_mem_image.2 fun x hx => ?_)
      obtain ⟨T', ⟨σ, hσ, w391106⟩, rfl, nb⟩ := hS x hx
      obtain ⟨v1, v2, v3⟩ := cf σ hσ T T' (w481614 D w391106) w591753 w289926
      exact ⟨T', v1, v2, v3, rfl, nb⟩)
    ((Nat.cast_le.2 cS).trans (w774279.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have w918091 := w552000 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have w279962 : 0 ≤ Y := by rw [hY]; positivity
  have w557246 : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(w372261 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  obtain ⟨w900349, hl⟩ : ∃ w900349, w900349 = 3 * H + 1 := ⟨_, rfl⟩
  have e1 := v930162.w214457 G.f.w464591 ⊥ 1 one_pos w402393 _ ξ k 𝒮 (fun t => w900349 + U ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk
    (Set.Finite.coe_toFinset _) fun w005195 h' k' _ w219224 w685637 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨w630743, w367541⟩ := hj fun a => σ₀ (ξ a)
      show w654877 k' _ (w900349 + U ^ 3 * (ht y * (1 / (B * 2 ^ j fun a => σ₀ (ξ a)) ^ 2) + Y))
      generalize j _ = i at w630743 w367541 ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (w733012 wt h0 k' (w219224 (mk (.inl o))) (w685637 (.inl o)) ho (w452954 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (w510723 A wt ⊥ k k' hk one_pos w402393 w916867 w501970 s0 w219224 w685637 (t := ht y * (1 / (B * 2 ^ i) ^ 2) + Y) (by positivity)
        fun σ _ s2 k₃ _ w166225 w066881 w894543 => ?_).mono (fun _ x => x) (add_le_add (by rw [Nat.cast_one, Real.log_one]; linarith) le_rfl)
      have s1 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      obtain ⟨T', -, -, w391106⟩ := gc g r M M0 hg.w670872 _ (w006847 _ s1) T hT
      have e' : Sum.elim a' (w022064 (D.θ T')) = fun a => σ₀ (ξ a) := funext (by
        rintro (o | i)
        exacts [(fx o).symm, (congrFun (w606481 (w481614 D w391106)) i).trans (s2 (.inr i))])
      have e'' : w022064 (w228282.co M T') = fun a => σ (η a) := w606481 w391106
      have p1 : w703009 M T k₃ fun a => ⟨η a, w066881 a⟩ := ⟨hT, w166225 w973183, fun _ => rfl⟩
      have p2 : w703009 M T' k₃ fun a => ⟨_, w894543 a⟩ := ⟨w391106.2.1, w166225 w973183, fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, w066881 a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (w711638 h0 fun i => (w715738.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, w066881 a⟩) = ht y)]
        exact add_le_add le_rfl (w557246 i w630743)
      rw [← e'']
      rcases w367541 with rfl | w770535
      · exact ((w609173 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (w260716 _ _ s1 w391106)).mono (fun O x => ⟨x,
          .inl fun o => ne (e'.symm.trans (congrArg _ (w175206 ((D.sep T hT T' w391106.2.1).2 o))))⟩) le
      · exact ((w570589 _ (w372261 i).2 (R + ⌈(B * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2
          (Nat.le_add_left _ _))) 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => w770535 ⟨T', ⟨_, s1, w391106⟩, e', x⟩).mono
          (fun O x => x) le
  have w858269 : 0 < B := by linarith
  have e2 : w654877 k (v261831 M 𝔲 T) (U * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ U w980861).2 w097384
    (((w609173 𝔲 T T k₁ y y hu w715738 w715738).2.resolve_right (w260716 (RingEquiv.refl ℂ) T (fun _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left w918091 w858269 (by rw [pow_zero, mul_one]; nlinarith)) (w557246 0 (Nat.zero_le _))))
  have w694113 := hb k k₁ (fun i => ⟨a i, mk (.inl (some i))⟩) T w591753 y _ w973183 (fun i => mk (.inr i)) w715738 nm (fun Φ a1 a2 a3 w560602 => by
    by_contra! x
    have := w935624 g M lv r 𝔲 D _ Φ hV' a1 a3 w560602 (by rwa [a2])
    exact w289926 (by rwa [a2] at this)) e2
  have ha : ht (k := k) (fun i => ⟨a i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (w711638 h0 fun i => (b i).symm).trans_le c
  have w797567 : 0 ≤ w909225 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY, ← hδ] at e1 w694113
  have w975876 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 w930011
  have w574061 := v952775 (L := w909225 k + H) (w930378 := Real.log 4 + Real.log (1 : ℕ) + H) (W := ((2 * B) ^ 2) ^ c) (c := c) (w900349 := w900349) w918091
    (add_nonneg w797567 H0) (Nat.cast_nonneg U) w858269 w975876 (by linarith) (by positivity) (Nat.cast_le.2 cS) sj hB
    (by rw [add_mul _ H, add_right_comm]; exact add_le_add e1 (le_mul_of_one_le_right H0 (one_le_pow₀ w975876)))
    (w694113.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg U)))
  rw [hl] at w574061
  have w727708 := w006725 H0 (by positivity) w862949 (hδ ▸ w614456) w105579 w574061
  have w468464 : (2 : ℝ) ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have w679305 : H ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  generalize d + H + 2 = X at w468464 w679305 w727708 ⊢
  have w413276 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have w742726 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith) w413276).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le w413276 (by linarith)) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨m1, w066881⟩ := w831879 h0 D.α (x := F.v343061 (w228282.co M) (none, cc none) T) ⟨k₁, inferInstance, le_rfl, fun i => w330046 (i, _)⟩
    (fun i => ((w273801 h0 ⟨k₁, inferInstance, y, le_rfl, w715738.2.2, w727708⟩).2.1 (i, _) :)) (by linarith)
    fun i => (w785716.2.2.1 i).trans w275361
  have w894543 := w764603 h0 m1 w066881
  rw [w782959 D (w849590 n0)] at w894543
  obtain ⟨k₂, n₂, z, w747348, w583709, w462446⟩ := w786984 h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    exacts [(Ha i).trans (by nlinarith), w894543 i]) (by positivity) (by simpa using w358612)
  exact ⟨k₂, n₂, z, w747348, w583709, w462446.trans ((w056784.P.v952775 bQ w468464 (by linarith)).trans (pow_le_pow_right₀ (by linarith) w207706))⟩
end w228282.w642562
