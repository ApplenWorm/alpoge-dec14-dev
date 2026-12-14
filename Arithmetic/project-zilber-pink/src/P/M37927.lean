import P.M90645
import P.M18517
import P.M03261
import P.M82615

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)
attribute [local irreducible] w399838.A w299695.E
theorem w724609 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {D : w063846} (z : w399838.w693945.w117227 D w608293) {t : w295602 D.n ℤ} (l : ∀ i, |t i| ≤ w608293) : ∃ B ≤ w399838.A 9 w608293, ∀ (v : w427199 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |v027078 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (w825663 D.L ℤ i j))
  have u : ∀ {f : Fin D.n → ℤ} {a : ℕ}, (∀ i, f i ≤ a) → ∑ i, f i ≤ (D.n * a : ℕ) := fun h =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp)
  have := z.1
  have : w608293 ≤ w608293 := le_rfl
  have : T ≤ w399838.A 1 w608293 := (Int.ofNat_le.1 (hT.ge.trans (u l))).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have : K ≤ w399838.A 6 w608293 := (Int.ofNat_le.1 (hK.ge.trans (u fun i => u (w399838.w651187.w050323 z i)))).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨T ^ 2 * K, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ w547074 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(w825663 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (w547074 w _ a)
  refine (w547074 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
theorem w499881 (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) (m0 : v132643) (t1 : v999912) (t2 : w074002) (w748634 : w276988)
    (w874698 : v206540) : w399838.w651187.w246066 := by
  classical
  intro D w915899 A w774495 s w293067 ⟨t, tb, pt⟩
  have w673434 := w006108.w989397 w774495 lv w497427 w599009 w874698 s w293067
  obtain ⟨c, PP, ⟨c0, re⟩, _, w222901⟩ := w293067
  have w823203 := fun P a P' b => w006108.w181384 w774495 lv w924829 w497427 w485162 w599009 w883369 s (w222901 P a).1 (w222901 P' b).1 ((w222901 P a).2 P' b) ((w222901 P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := w724609 w774495 s tb
  have : A ≤ A := le_rfl
  have : w399838.A 50 A ≤ w399838.A 50 A := le_rfl
  have : PP.card + (B * A ^ 2 + 4 + 1) * w399838.A 50 A + w399838.A 50 A ≤ w399838.A 99 A := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  generalize w399838.A 50 A = K at *
  intro y₀ k U₀ X hk₀ w634972 w797214 w113656 w590193
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have w109143 := (((lv D 3).1 γ).1 hγ).1
  have hk := (w748634 D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, w109547⟩ := w599009 D D _ U₀ y₀ ((lv D 3).2 γ w109143) w634972.1
  rw [v286093.w555126] at cm w109547
  replace w109547 := w109547 w634972
  have de := v286093.w497516 w109143 w590193
  have le : U₀.map (w430843 γ).mulVecLin ≤ D.v804134 (v089970 γ y₀) := (Submodule.map_mono w797214).trans cm.ge
  have w357546 : finrank ℚ (D.v804134 (v089970 γ y₀)) ≤ finrank ℚ (D.v804134 y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (w430843 γ).mulVecLin ≠ ⊥ := fun e => w113656 (le_bot_iff.1 fun a ha => by
    have z : w656176 ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (w619373 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.w632472 (v089970 γ y₀) N → D.w632472 y₀ N := fun N h => by
    have := (((w874698 D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← v286093.w963817, inv_mul_cancel, v286093.v834731] at this
  generalize U₀.map (w430843 γ).mulVecLin = U at w109547 de le ne
  clear cm
  generalize v089970 γ y₀ = y at hr hk w109547 le w357546 back
  obtain ⟨v, w573381, w165243⟩ := (w222901 P hP).1 U y X hr w109547.1 de
  obtain ⟨y₁, w, w524655⟩ := t1 D t U y X v pt w109547.1 ⟨de.1, w165243⟩
  choose! Q w430135 hQ using fun P' b => w823203 P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr w109547 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast w573381 p q
  obtain ⟨k₁, i₁, d₁⟩ := (w748634 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (w748634 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, w560602⟩ := t2 D _ σ y u U _ y₁ mk w109547 w w524655
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (w560602 ▸ tr) r'⟩, _,
      ((m0 D (w964141 w915899) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    w430135
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((v728609 le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((w874698 D).1 U _ y y₁ w109547 le ne w w524655)).trans_le w357546, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := w673434 U y y₁ X N₁ w109547.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
open IntermediateField in
theorem w992348 {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∀ d (x : κ → ℂ), w810138.F.w047238 ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ finrank ℚ ℚ⟮ζ⟯ * d := by
  refine fun d x ⟨L, fL, w444354, hL⟩ => ⟨Module.finrank_pos.trans_le w444354, ?_⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ w444354))⟩
theorem w365403 (t0 : F.w321718) (w874698 : v206540) : w399838.w651187.w052837 := by
  intro D C c₁ w774495 nb az w596958 ht lt
  replace w874698 := (w874698 D).2
  have key : ∀ r : ℕ, ∃ b ≤ w299695.w731930 (99 * r) c₁, ∀ y k, C.w231743 k y → finrank ℚ (D.v804134 y) < r →
      ∃ N, D.w632472 y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, w986238⟩ : ∃ a, a = (1 + c₁ + 1 + 1 + 1) * c₁ + (c₁ + (1 + (c₁ + 1 + 1) * c₁ + 1 + 1) * b + 1 + 1 + 1) * c₁ := ⟨_, rfl⟩
      have hb := w810138.w645496.w449691 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, w299695.w546623 w774495 (by
        rw [w986238]; have := w299695.w765902 (99 * r) c₁
        repeat' first | exact .v570375 (by with_reducible assumption) | exact .v458496 (by decide) | with_reducible first | apply w299695.Le.add | apply w299695.Le.mul),
        fun y k hk hr => ?_⟩
      clear β
      have e := (w874698 y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, w109547, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := w596958 y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk w109547 nm n0 nd
        obtain ⟨N₁, c1, w747348⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₁ + 1 + 1) * c₁) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₁ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (w145824 (by positivity) (w379915 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast w747348).trans
          (w145824 (by positivity) (w379915 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₁ by exact_mod_cast hN').trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (finrank ℚ (w295602 D.n ℚ) + 1)
  replace β := w399838.w651187.v663444 w774495 (β.trans (w299695.w313451 (w299695.w938564 w774495 (by
    rw [finrank_fin_fun]; exact .mul .v952775 (.add (.v570375 nb) .v952775)))))
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  have fl := w992348 (κ := Fin (C.r 3)) hζ
  have := w399838.w651187.w022519 az
  generalize finrank ℚ (IntermediateField.adjoin ℚ {C.ζ 3}) = e at *
  have u : (e + 2) ^ b ≤ w399838.A 9 c₁ := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  intro d y hy hd
  obtain ⟨d0, k, w456038, w475049, w303567, w614456⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, w456038, w475049, w303567⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.v804134 y)))
  refine ⟨N, hN.trans (le_trans ?_ (Nat.mul_le_mul u (Nat.pow_le_pow_right d0 (w399838.w693945.up β)))), (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((w874698 y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b
theorem w574905 (f1 : w230523.w459039) (t0 : w399838.F.w460991) (w040329 : w399838.w651187.w052837) : w399838.w077103 := fun F g ar D C M R s n l => by
  obtain ⟨S, nm, rfl, -⟩ := n.v956908 n
  have w774495 : w399838.w524132 (F R) := s.1.trans (w399838.w651187.w963061 g.tow265480 R)
  have z := fun M l => w399838.w693945.w658188 (nm.nm D M R s l).ζ (g.w085608 R)
  have w209388 := z 3 ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  obtain ⟨a, b, c⟩ := ar D _ M R s n l
  have : F R ≤ F R := le_rfl
  have : w399838.A 9 (F R) ≤ w399838.A 9 (F R) := le_rfl
  exact w399838.F.w226393.w494956 f1 t0 _ l.1 l.2.1 (w040329 D _ _ w774495 (s.2.1.1.trans (w399838.w651187.w963061 g.tow265480 R)) w209388 a b c)
    (Nat.mul_le_mul (w399838.w651187.w022519 (z M l)) (w399838.w651187.w022519 w209388)) (w399838.w651187.v651521 g.tow265480 (i := 1) (j := 15) (by rw [Function.iterate_one]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))
theorem w721698 : w399838.w651187.w270490 := fun lt F S g re pt D R s => by
  have s' := w399838.w651187.w899648 s (w399838.w651187.w963061 g R)
  intro y k U X a b c d e
  obtain ⟨y₁, k₁, a, b, c, d⟩ := lt D _ _ s'.1 (w399838.w651187.w385090 s') (re D R _ s le_rfl) (pt D R _ s le_rfl) y k U X a b c d e
  have l := w399838.w651187.v651521 g (i := 1) (j := 99) (R := R) le_rfl
  exact ⟨y₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (w399838.w651187.w705934 le_rfl l)), c, fun N h => (d N h).imp fun _ h => ⟨h.1, w399838.w651187.w705934 h.2 l⟩⟩
end w581521.w234091.w566471
