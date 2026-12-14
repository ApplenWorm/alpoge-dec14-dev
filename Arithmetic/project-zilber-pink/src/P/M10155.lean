import P.M20963

set_option autoImplicit false
open w399838.w020585 (w856897 w314287 w255117 w654380 w122821 w388578 w443216)
variable {R₀ : ℕ} (B₀ : w399838.w524132 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.Ab
open Matrix w581521.L w581521.w418758 w581521.w245920.M
open w810138 (v460876 v886128 w613553)
open E (w870640)
variable {g : ℕ} {D : w063846} {C : D.v410370} {y : w295602 D.n ℝ} {U V : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w810138.w300491 g} {k k' : w870640}
  {O : ValuationSubring ℂ}
theorem w324849 (l1 : w810138.v804937) (w079641 : w810138.v972529) (base : w810138.w006228) (a1 : w810138.w496287) (w271599 : w810138.w645496.w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) (w924829 : F.w311857)
    (w485162 : F.w814132) (t1 : w700457) {S : w911996} (pl : w435401) (w753228 : w234091.w706953) (ge : w802107 S) {D : w063846} {U₀ : w508236 D.n} {c₀ w229224 w879939 w908345 cF R₁ : ℕ}
    (w592866 : w399838.w020585.w666061 D c₀) (re : w399838.w020585.w829492 D w229224) (w410163 : w399838.w020585.w453021 S D w879939) (tor : w399838.w020585.w569078 S D U₀ w908345) (fl : w399838.w020585.w345723 S D U₀ cF)
    (w691979 : ∀ g ≤ w229224, w314287 R₁ (w399838.w020585.w283107 S D g)) (sp : ∀ g ≤ R₁, w314287 R₀ (w399838.w020585.w902060 g)) (lc : ∀ g ≤ R₁, w314287 R₀ (w399838.w020585.w179382 D g c₀))
    (r₀ : R₁ ≤ R₀) (_ : w879939 ≤ R₀) (_ : w908345 ≤ R₀) (_ : cF ≤ R₀) (_ : (w825663 D.L ℤ).det.natAbs ≤ R₀) : w856897 30 R₀ (w399838.w020585.w186867 S D U₀) := by
  classical
  choose! w929975 A₀ w691979 using w691979
  choose! cS S₀ sp using sp
  choose! w809109 L₀ lc using lc
  obtain ⟨E, E₀, hE⟩ : ∃ E ≤ w399838.A 20 R₀, ∀ p ≤ w229224, ∀ q ≤ w929975 p, ((w809109 q).factorial + (w908345 + w908345 + (1 + w929975 p +
      (cF + 2) * w929975 p + (q + q + 1) + 2) * cS q + (w929975 p).factorial + ((w825663 D.L ℤ).det.natAbs + w879939))) * w809109 q ≤ E :=
    ⟨_, le_rfl, fun p p₀ q q₀ => by
      have := (A₀ p p₀).trans r₀
      have := q₀.trans this
      have := S₀ q (q₀.trans (A₀ p p₀))
      have := L₀ q (q₀.trans (A₀ p p₀))
      exact (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))⟩
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y hy k η i h U V d => ?_⟩
  have ex := (w924829 D U y d.2.1.1).1
  have w807418 := Nat.find_spec ex
  have w544947 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at w807418 w544947
  have w468464 : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, w807418, w488775.fin w468464 w807418.1 ?_⟩
  obtain ⟨g₀, w586492, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, w691979⟩ := w691979 g₀ w586492 y k U N ρ₀ τ₀ i₀ r i u₀ r1 w807418
  obtain ⟨N', n1, w570428⟩ := w410163 y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, w823203⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, w579078, w740169, -, w673979⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace w691979 : ∀ σ ∈ w239167 k', ∃ u v, (S.C D).w180751 σ y y u ∧ w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 ∧ v942538 U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := w892288 (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (w691979 σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have w628036 : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (w691979 σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, w624511⟩ := w592866 y i.1
  have lm : V ⊔ U ≤ D.v804134 y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (w239167 k')) (k₁ : w870640), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ v468098 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : v921748 l), ∀ k₂ b, k' ≤ k₂ → v468098 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        w467740 U ρ τ k₂ b → w055914 D.L P.O (((w809109 g).factorial * (t * t' * b * (w929975 g₀).factorial * ((w825663 D.L ℤ).det.natAbs * N') : ℕ)) ^ w809109 g)
          (v015092 U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨w747348, -, w583709, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ v261831 D.L P.O t₁ (v015092 (w476996 y)) (w833695 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(w673979 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (w823203 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := v807956 l1 w079641 w753228 t1 P i le d u.re (Nat.factorial_ne_zero _) hm w691979
      (fun N => w241230 l1 w079641 base a1 w271599 c2 f1 (w628036 _ le_rfl f)) (lc g (g1.trans (A₀ _ w586492)) P.O) ⟨⟨(w624511 V U d).1, (w624511 V U d).2.1, w747348,
        inf_le_left.trans (by rw [← d.2.2.1, w908449])⟩, ⟨fun a m b q => w717016 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, w908449, w908449, ← sup_assoc]), w717016 d.2.2.2.1⟩, s2, w583709⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b w087246 w105579 w358612 w862949 => h4 k₂ b _ w087246 w105579 w358612 w862949 (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', w130284, w102650⟩ := w989811 f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace w102650 := w102650.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at w102650
  obtain ⟨b, w747348, w583709⟩ := sp g (g1.trans (A₀ _ w586492)) k₂ τ _ (w628036 _ le' w130284.1) (w824467 l1 u.re) (w614586 w924829 u ((w485162 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace w747348 := w747348.trans (Nat.pow_le_pow_left (Nat.add_le_add_right w102650 2) _)
  have w277002 := w583709.1.1
  have d0 := (Int.natAbs_pos (a := (w825663 D.L ℤ).det)).2 fun z => w084195 (R := ℚ) D.mem (by rw [w776711 ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have w037897 := le_mul_of_one_le_right (zero_le_two.trans w468464) o
  have w916073 := w468464.trans w037897
  have w202979 : w488775 _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans w468464)).trans_eq (pow_one _).symm)
  have bp : ∀ a, w488775 _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ w202979.pow a :).v376620 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → w488775 _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans w468464) w037897 _)
  refine le_trans (w488775.v376620 (((w488775.w220534 w916073 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).v376620 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le w740169)).v376620 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).v224196 w916073).pow _)).v376620 dg).mul (bp _)).v224196 w916073).pow _ |>.v376620 w747348)).mul
        (w488775.w220534 w916073 _) |>.mul ((w488775.w220534 w916073 _).mul (up w570428)))).pow _) (w544947 _ (w672876 w807418 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans w916073) (hE g₀ w586492 g g1))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨w130284.1, fun σ s => Subgroup.mem_iInf.1 (w130284.2 σ s) _⟩ w747348 w583709⟩
end w581521.w260135.Ab
end
end
