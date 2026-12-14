import P.M13139
import P.M19001

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273.w574571
open MvPolynomial w581521 w892357
open w810138 (w478944 w300491)
open w810138.F (v089376 w704162)
open w228282.w642562 (w870640 w022064 ht w909225 w337852 w521768 w703009 w902915 w175206 w606481)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}
def _root_.w740358.w978267 (w568087 : ℕ) : Prop := ∀ g, w056784.w054713 w568087 g fun M => ∀ r, ∃ c : ℕ, ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
  ∃ (𝔥 : w810138.Lie (g + r)) (N : ℕ), w228282.w668408 𝔥 T ∧ 𝔥 ≤ w902915 ⊥ T ∧ w228282.w117227 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
end w175273.w574571
end
noncomputable section
namespace w175273.w574571
open w581521 w892357
open w810138 (w478944 w300491)
open w810138.F (v089376 w704162 w357546)
open w228282.w642562 (w870640 w022064 ht w909225 w337852 w654877 w703009 w775760 w903345 v261831 w773707 w882505 w175206 w958780 w606481 w552000 w711638 w471619 w842983)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : w228282.Sub r} {B : w892357 g}
variable (𝒟 : w228282.v974137 g r M 𝔲) (C : B.D.v410370) (C' : B.E.v410370)
variable {𝒟 C C'} {K : w870640} (a : w481439) (F : w036667 𝒟 C C' K) {x x' : B.P r}
include F
include a
omit a
omit F
set_option maxHeartbeats 400000 in
theorem _root_.w740358.w088024 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (b : w037870) (w570589 : w740358.w217989 w568087) (lc : w740358.w978267 w568087) (hb : w740358.w683756 w568087) (w038708 : w235611) (w097175 : w740358.w282578 w568087) (w935624 : w740358.w955022 w568087) (w695730 : w740358.w663183 w568087) (S : w911996)
    (mk : w740358.w074711 w568087 S) (w573453 : w740358.w238545 w568087 S) (w436026 : w360744 S) (w922490 : w999093 S) (w251239 : w483112 S) (w040329 : w650551 S) : w740358.w653445 w568087 S := by
  classical
  intro g
  refine w056784.w054713.mono (w056784.w054713.v873474 (lb.good g) (w056784.w054713.v873474 (w097175 g) (w056784.w054713.v873474 (w935624 g) (w056784.w054713.v873474 (w695730 g) (w056784.w054713.v873474 (hb g)
    (w056784.w054713.v873474 (w570589 g) (w056784.w054713.v873474 (lc g) (w056784.w054713.v873474 (mk g) (w573453 g))))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, w097175, w935624, w695730, hb, w570589, lc, mk, w573453⟩ r 𝔲 𝒟 w654583 B E V w864189 hV
  have A := w810138.w557246.w329596 a.G.f.w464591
  have hu : w228282.w642562.w886607 𝔲 := 𝒟.symm
  have bs := ((S.C B.D).base M M0 w654583).1
  have hV' := w228282.w467120 (Set.subset_univ _) hV
  obtain ⟨⟨_, w457948⟩, -⟩ := w097175 r 𝔲 𝒟 w654583 B _ _ _ bs
  obtain ⟨ζ, w821149, w573453⟩ := w573453 r 𝔲 𝒟 w654583 B
  obtain ⟨ζ', w072422, mk⟩ := mk r 𝔲 𝒟 w654583 B
  have w645496 := (a.G.f.w913482 _ _ _ _ _ _ _ _ _ w457948 w573453).2.2
  replace w935624 := w935624 r 𝔲 𝒟 w654583 B _ _ _ bs V hV'
  obtain ⟨K, _, w347235, w959505, F⟩ : ∃ (K : w870640) (_ : NumberField K), (∀ ⦃t⦄, t ∈ E → t ∈ K) ∧ ζ ∈ K ∧ w036667 𝒟 (S.C B.D) (S.C B.E) K := by
    let E₀ : w870640 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
    have w652317 : NumberField E := ⟨⟩
    have : NumberField E₀ := w652317
    have m := w471619 E₀ ![w882505 M, ζ, ζ', (S.C B.D).ζ 3, (S.C B.D).ζ M, (S.C B.E).ζ 3]
    exact ⟨_, w842983 E₀ fun i => by
      fin_cases i
      exacts [w228282.w642562.w860070 M0, w821149, w072422, ((S.C B.D).base 3 three_pos dvd_rfl).2, ((S.C B.D).base M M0 w654583).2,
        ((S.C B.E).base 3 three_pos dvd_rfl).2], le_sup_left (a := E₀), m 1, M0, w654583, hg.w670872, m 0, m 3, m 4, m 5,
      fun σ s x x' c => (mk σ (s _ (m 2)) x c.1).2 x' c⟩
  obtain ⟨n, hn⟩ := w228282.w642562.w141235 a.G a.l a.b hg 𝒟
  obtain ⟨c1, w570589⟩ := w570589 r
  obtain ⟨c2, w436026⟩ := w436026 B.D
  obtain ⟨w915672, w251239⟩ := w251239 B.E
  obtain ⟨c, l1, w079641, w166225⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ w915672 ≤ c := ⟨c1 + c2 + w915672, by omega⟩
  obtain ⟨w591178, lc⟩ := lc r
  obtain ⟨w519884, w922490⟩ := w922490 B.D
  obtain ⟨w809109, w098477, w763331, w038708⟩ := w038708 _ (S.C B.D) M M0 w654583
  obtain ⟨C, w695730⟩ := w695730 r 𝔲 𝒟 w654583 B _ _ _ bs V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨μ, _, α, 𝒢, g1, g2⟩ := v892529 (K := K) (w228282.w467120 w347235 hV)
  obtain ⟨w722121, hb⟩ := hb r 𝔲 𝒟 _ 𝒢 g1
  obtain ⟨w930378, w566004⟩ := w228282.w642562.v930162.w739387 a.G.f.w464591 K
  obtain ⟨N, w314287, w402393⟩ := w228282.w642562.v930162.w402393 K
  obtain ⟨w766565, w417174, w040329⟩ := w593115 (B := B) (M := M) a b w040329 hu
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 + |w722121| + |w519884| + |w809109| + n ^ 3 * (1 + 4 * |C|) + n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 14 * P ^ 4 := ⟨_, rfl⟩
  have w643057 : 2 ≤ β := by
    linarith [one_le_pow₀ (show 1 ≤ P by rw [hP]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have w160042 : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith
  obtain ⟨w962288, w609173⟩ := w570589 _ w160042
  have w900349 := Real.log_natCast_nonneg N
  have lL := Real.log_natCast_nonneg w098477
  have α0 := w552000 α
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have w492572 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨⌈((n + 14 * P ^ 4 * (|w930378| + Real.log N + n ^ 3 * (Real.log w098477 + W) + (n + 1) * W + 1 + ht α + |w809109|) + 2) *
    finrank ℚ K ^ (2 * c + 2)) ^ w591178⌉₊ + w766565 * finrank ℚ K ^ w417174 + (w962288 + ⌈((β * 2 ^ 0) ^ 2) ^ c2⌉₊), (2 * c + 2) * w591178 + w417174,
    fun d p hp dl w887069 => or_iff_not_imp_right.2 fun w266061 => ?_⟩
  have pm : p ∈ B.X r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, w534253, nm, hn⟩ := hn p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have w790841 : x ∈ B.X r := ⟨w534253.1, ex ▸ pm.2⟩
  have w785338 : ∀ {κ : Type} (v : κ → ℂ), w478944 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have w485854 : w478944 (w228768 𝒟.θ ((S.C B.D).θ M) p) (w228768 𝒟.θ ((S.C B.D).θ M) x) :=
    w357994 ((𝒟.sep _ pm.1 _ w534253.1).2 (w228282.w884074 _ w534253)) (ex ▸ w785338 _)
  obtain ⟨w591753, w289926⟩ := (((w645496 (RingEquiv.refl ℂ) rfl).2 p x ⟨pm, w790841, w485854⟩).2 E fun _ _ => rfl).2 V hV
  obtain ⟨d1, k, _, hk, w614456⟩ := w228282.w642562.w242273 A E K w347235 dl (w175206 w485854)
  have w496529 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨m1, w066881⟩ := F.v509008 a w790841 w496529 fun i => hk ▸ w471619 K _ i
  obtain ⟨w916867, w501970⟩ := hn k (w496529 F.z) m1
  have w260716 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ t ∈ K, σ t = t) → v089376 (B.X r) (w228768 𝒟.θ ((S.C B.D).θ M)) σ x x' →
      ¬ w903345 𝔲 w962288 x'.1 ∧ ¬ H.v721114 B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c2) := fun σ x' s w391106 => not_or.1 fun u => by
    refine w266061 ⟨σ, x', fun t m => s t (w347235 m), ⟨pm, w391106.2.1, w958780 (fun z => w457948.ne p pm (funext fun i => by
      simpa using congrFun z i)) (by rw [w606481 w391106, w175206 w485854]; ext i; simp [w022064])⟩, u.imp
      (fun ⟨𝔫, n1, w570428, w074350, w809400⟩ => ⟨𝔫, n1, w570428, w074350, w228282.w622667 w809400 (le_add_left le_self_add)⟩) fun ⟨U, Y, n1, w570428, w074350, w809400, w888237⟩ =>
        ⟨U, Y, n1, w570428, w074350, w809400, w888237.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_add_left le_add_self)))⟩⟩
  obtain ⟨w706241, w131407⟩ := w260716 (RingEquiv.refl ℂ) x (fun _ _ => rfl) ⟨w790841, w790841, w785338 _⟩
  clear w266061
  replace w916867 : ∀ i, IsAlgebraic ℚ (w368920 𝒟 (S.C B.D) (S.C B.E) x i) := Sum.rec w916867 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, w066881 i⟩ : k))
  obtain ⟨k₁, _, w980861, w330046, w501970, w097384⟩ : ∃ (k₁ : w870640) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, w368920 𝒟 (S.C B.D) (S.C B.E) x i ∈ k₁) ∧
      (w773707 k (w368920 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n ∧ finrank ℚ k₁ ≤ n * finrank ℚ k := by
    have := w842983 k w916867
    have u : (w773707 k (w368920 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (w066881 i)).trans (s' _ (w066881 i)).symm))
      (w228282.w642562.w295469 k _ fun i => w471619 k (w368920 𝒟 (S.C B.D) (S.C B.E) x) (Sum.inl i)).1).trans w501970
    exact ⟨_, this, le_sup_left, w471619 k _, u, w228282.w642562.w518627 A k w916867 u⟩
  obtain ⟨y, w715738⟩ : ∃ y, w703009 M x.1 k₁ y := ⟨_, (F.w715738 w790841 (w496529.trans w980861) w330046).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = w022064 ((S.C B.D).θ M x.2) i := ⟨fun i => ⟨_, w066881 (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, w044465, w033666⟩, lv⟩ := w038708 _ w790841.2 k ω (w496529 F.w209388) (w496529 F.w966821) hω
  obtain ⟨w859823, w430513⟩ := w228282.w642562.w295469 K k fun i => w066881 (.inl i)
  obtain ⟨𝒮, w042600, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = w773707 K (w022064 (w228768 𝒟.θ ((S.C B.D).θ M) x)) \ {w022064 (w228768 𝒟.θ ((S.C B.D).θ M) x)} ∧
      𝒮.card ≤ finrank ℚ k := ⟨w859823.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ w859823.diff]; exact (Set.ncard_le_ncard Set.diff_subset w859823).trans w430513⟩
  have w930011 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, w774279, w932084⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := w228282.w642562.w506348 𝒮 (fun i w005195 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) ∧
      v089376 (B.X r) (w228768 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧ w022064 (w228768 𝒟.θ ((S.C B.D).θ M) x') = w005195 ∧
      w775760 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ w219439 B.E (((β * 2 ^ i) ^ 2) ^ c) (B.v687841 x') (B.v687841 x)) |C| β I (by linarith)
    (abs_nonneg C) (fun i s _ hS => by
      have w468464 : 2 ≤ β * 2 ^ i := w643057.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      refine w312980 w468464 (fun f => w695730 x w790841 (w810138.F.dim (B.X r) (w357546 (w228768 𝒟.θ ((S.C B.D).θ M))) (v657442 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans w468464)))) s fun t ht => ?_
      obtain ⟨x', ⟨σ, hσ, w391106⟩, e, nb⟩ := hS t ht
      obtain ⟨e', w908345⟩ := (w645496 σ (hσ _ w959505)).2 x _ w391106
      obtain ⟨v, j⟩ := (w908345 E fun t m => hσ t (w347235 m)).2 V hV
      exact ⟨x', ⟨v.1 (w591753.1 hp), e', nb⟩, fun u => w887069 (w289926 (j u)), e⟩)
    ((Nat.cast_le.2 cS).trans (w774279.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have w253539 := w552000 y
  have z0 := w552000 z
  have w797567 : 0 ≤ w909225 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have w279962 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + w909225 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + w909225 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s w247127 w187560 w850106 => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right w247127 (sq_nonneg _)) ((v081207 w643057 w932084 u v).2.2.2 s w187560 w850106)
  have w692547 := fun i u c' v w w247127 => le i u c' v w 0 w247127 le_rfl (sq_nonneg _)
  simp only [add_zero] at w692547
  have e1 := w566004 _ _ k 𝒮 (fun t => Real.log N + n ^ 3 * ((ht y + ht z + w909225 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log w098477 + Y)))
    hk w042600 fun w005195 h' k' _ w219224 w685637 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := w042600.le h'
      obtain ⟨w630743, w367541⟩ := hj fun i => σ₀ (w022064 (w228768 𝒟.θ ((S.C B.D).θ M) x) i)
      refine w228282.w642562.w510723 A a.wt K k k' hk w314287 w402393 w916867 w501970 s0 w219224 w685637 (by positivity) fun σ s1 s2 k₃ _ w156463 w894543 w258653 => ?_
      generalize j _ = i at w630743 w367541 ⊢
      obtain ⟨x', w391106, e⟩ := F.w391106 a s1 w790841
      have e' := (w606481 w391106).trans (funext s2)
      obtain ⟨p1, w087246⟩ := F.w715738 w790841 (w496529.trans w156463) w894543
      obtain ⟨p2, w105579⟩ := F.w715738 w391106.2.1 (w496529.trans w156463) (e ▸ w258653)
      have hy := (w711638 a.h0 fun i => (p1.2.2 i).trans (w715738.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + w909225 k by linarith)
      have hz := (w711638 a.h0 fun i => (w087246.2 i).trans (w044465.2 i).symm).trans_le (show ht z ≤ ht y + ht z + w909225 k by linarith)
      have A2 := (v081207 w643057 w932084 w630743 l1).2.1.trans' w643057
      rw [← e]
      rcases w367541 with rfl | w770535
      · by_cases o : x'.1 ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 (w228282.v482476 g 𝔲) x.1)
        · refine w228282.w642562.w654877.mono (w907449 a.wt w763331 ((w436026 _ w160042 _ _ k₃ _ w087246 w105579.1).resolve_left w131407) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨w492338 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.w278090 w790841 w391106.2.1 (e'.trans_ne ne) o ((lv _ w391106.2.1.2 O v (w492338 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith [w692547 0 w630743 _ w079641 _ hz]
        · exact ((w609173 𝔲 _ _ k₃ _ _ hu p1 p2).2.resolve_right (w260716 _ _ s1 w391106).1).mono (fun O m => ⟨w492338 m .inl, trivial, .inl o⟩)
            (by linarith [w692547 0 w630743 _ l1 _ hy])
      obtain ⟨_, w344810⟩ := w570589 _ A2
      rcases (w344810 𝔲 _ _ k₃ _ _ hu p1 p2).1 with w | ⟨𝔮, N₁, w247127, w⟩
      · exact w.mono (fun O m => ⟨w492338 m .inl, trivial⟩) (by linarith [w692547 i w630743 _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, w207706, w816711⟩ := w427369 σ hk (k₃ := k₃) (fun t u => (s1 t u).symm ▸ w156463 (w496529 u)) fun i => w258653 (.inr (.inl i))
      rcases w251239 _ A2 _ _ k₀ (k ⊔ k₀) ⟨w144755 w391106.2.1, inferInstance, s1 _ F.w111714 ▸ w207706 _ (w496529 F.w111714), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.w879939 s1 w391106) (s, t)) (w207706 _ (w066881 (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨w144755 w790841, inferInstance,
          le_sup_left (a := k) (w496529 F.w111714), fun s t => le_sup_left (a := k) (w066881 (.inr (.inr (.inr (s, t)))))⟩ with ⟨U, N₂, v⟩ | v
      · exact (w770535 ⟨x', ⟨σ, s1, w391106⟩, e', ⟨𝔮, N₁, w247127.trans (v081207 w643057 w932084 w630743 l1).2.2.1, w⟩, U, N₂, v.1, v.2.1, v.2.2.1,
          v.2.2.2.1.trans (v081207 w643057 w932084 w630743 w166225).2.2.1, v.2.2.2.2⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le w156463 w816711)).1 v).mono (fun O m => w032220 (w492338 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith [le i w630743 _ w166225 (w909225 k₀) _ (by linarith) (Nat.cast_nonneg _) f2])
  have w389279 : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + w909225 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + w909225 k) / β + Y :=
    fun c' v u w => (w692547 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (v081207 w643057 w932084 (Nat.zero_le _) v).2.1) le_rfl)
  have e2 := w922490 _ k z _ w044465 (((w436026 _ w160042 _ _ k z w044465 w044465.1).resolve_left w131407).mono (fun _ => .inl) (w389279 _ w079641 _ (by linarith)))
  have w694113 := hb k k₁ (Sum.elim (fun i => ⟨_, w496529 (α i).2⟩) ω) {T | (T, x.2) ∈ V} ((g2 _ w790841.2 (bs.model.ne _ w790841.2)).trans (by
      rw [show Sum.elim (fun i => (α i : ℂ)) (w022064 ((S.C B.D).θ M x.2)) = fun i => ((Sum.elim (fun i => ⟨_, w496529 (α i).2⟩) ω : _ → k) i : ℂ)
        from funext (Sum.rec (fun _ => rfl) fun i => (hω i).symm)])) x.1 (w591753.1 hp) y _ (w496529 F.z) m1 w715738 nm
    (w935624 x (w591753.1 hp) fun u => w887069 (w289926 u)) (((a.wt k).2.2.2 k₁ _ _ n w980861).2 w097384 (((w609173 𝔲 _ _ k₁ y y hu w715738 w715738).2.resolve_right w706241).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, trivial, .inr u⟩) (w389279 _ l1 _ (by linarith))))
  rw [show ht (Sum.elim (fun i => ⟨_, w496529 (α i).2⟩) ω : _ → k) = ht α + ht ω by
    rw [← w711638 a.h0 (y := α) (y' := fun i => (⟨_, w496529 (α i).2⟩ : k)) fun _ => rfl]
    simp only [ht, Fintype.sum_sum_type, add_div, Sum.elim_inl, Sum.elim_inr]] at w694113
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  have w196474 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 w930011
  have w574061 := v952775 (Z := (finrank ℚ k : ℝ) ^ (2 * c + 2)) (W := W) w253539 z0 (w552000 ω) w797567 (Nat.cast_nonneg n) w196474 w900349 lL α0 w279962
    (Nat.cast_le.2 cS) (pow_le_pow_right₀ w196474 le_add_self) (by
      rw [hY, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w196474 (by omega)) w492572) hP (sj.trans_eq (by rw [hβ])) e1 (hβ ▸ e2) w033666 (hβ ▸ w694113)
  obtain ⟨𝔥, N', s1, s2, w624511, w886459⟩ := lc _ k₁ y w715738
  refine w040329 p x.1 𝔥 N' k pm w534253 s1 s2 w624511 (fun i => ex ▸ w066881 (.inr (.inr (.inr i)))) _ (w950578 d1 (by positivity) w614456 (w886459.trans
    (pow_le_pow_left₀ (by positivity) (le_trans ?_ w574061) _)))
  have : (finrank ℚ k₁ : ℝ) ≤ n * finrank ℚ k := by exact_mod_cast w097384
  linarith
end w175273.w574571
end
