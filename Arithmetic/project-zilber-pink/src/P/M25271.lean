import P.M29369
import P.M12598
import P.M07028
import P.M42450

set_option autoImplicit false
noncomputable section
namespace w837530.w946992
open w581521 w175273 w175273.w892357 w175273.w574571
open w810138 (w478944 w300491)
open w810138.F (v089376 w357546 v383889)
open w228282.w642562 (w870640 w022064 ht w909225 w337852 w654877 w703009 w775760 w903345 v261831 w773707 w521768 w882505 w175206 w958780 w606481 w552000 w711638 w471619 w842983)
open w056784 (w574571 w294455 v996760)
open w056784.P (v674267 w273801 w786984 w764603 w992191)
open w299695 (E Le w938564)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MvPolynomial hiding funext
open w399838 (w123946 w265480 w733626)

theorem w540577 {μ κ κ' : Type} [Fintype μ] [Fintype κ] [Fintype κ'] {m R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ × κ') ℤ)} (h : w294455 R 𝒢)
    (c : κ') (e : μ ⊕ κ' × κ' ≃ Fin m) : ∃ 𝒢' : Set (MvPolynomial (Fin m ⊕ κ) ℤ), w294455 (2 * R) 𝒢' ∧
      ∀ (a : μ → ℂ) (x : κ → ℂ) (y : κ' → ℂ), y c ≠ 0 → ((∀ G ∈ 𝒢', aeval (Sum.elim (Sum.elim a (w022064 y) ∘ e.symm) x) G = 0) ↔
        ∀ G ∈ 𝒢, aeval (Sum.elim a fun i => x i.1 * y i.2) G = 0) := by
  let s : μ ⊕ κ × κ' → MvPolynomial (Fin m ⊕ κ) ℤ :=
    Sum.elim (fun i => .X (.inl (e (.inl i)))) fun i => .X (.inr i.1) * .X (.inl (e (.inr (i.2, c))))
  refine ⟨bind₁ s '' 𝒢, ?_, fun a x y n => Set.forall_mem_image.trans (forall₂_congr fun G m => ?_)⟩
  · rintro _ ⟨G, m, rfl⟩
    obtain ⟨p, k, q⟩ := h G m
    refine ⟨fun t ρ u v => ?_, k, ?_⟩
    · rw [aeval_bind₁, pow_mul ρ]
      refine (p _ (ρ ^ 2) (one_le_pow₀ u) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
      rintro (i | i)
      · exact (congrArg _ (aeval_X _ _)).trans_le ((v _).trans (le_self_pow₀ u two_ne_zero))
      · rw [show s (.inr i) = .X _ * .X _ from rfl, map_mul, aeval_X, aeval_X, norm_mul, sq]
        exact mul_le_mul (v _) (v _) (norm_nonneg _) (zero_le_one.trans u)
    · rw [← aeval_eq_bind₁, aeval_def, eval₂_eq']
      refine IsWeightedHomogeneous.sum _ _ _ fun d w => ?_
      rw [← q (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
      refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ (d i))
      rcases i with i | i
      exacts [isWeightedHomogeneous_X ℤ _ _, (isWeightedHomogeneous_X ℤ _ (Sum.inr i.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl _))]
  · obtain ⟨-, k, q⟩ := h G m
    rw [aeval_bind₁, ← w056784.P.w269512 a q ⟨(y c)⁻¹, inv_ne_zero n, rfl⟩]
    refine iff_of_eq (congrArg (fun z => aeval z G = 0) (funext ?_))
    rintro (i | i) <;> simp [s, w022064, div_eq_inv_mul, mul_left_comm]

theorem w517247 {μ κ : Type} [Fintype μ] [Fintype κ] {m : ℕ} (e : μ ⊕ κ ≃ Fin m) {k : w870640} [NumberField k] (a : μ → k) (b : κ → k) :
    ht (Sum.elim a b ∘ e.symm) = ht a + ht b := by
  rw [ht, ht, ht, ← add_div, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem w079425 {c R r : ℕ} (b : w299695.w524132 c) (h1 : R ≤ c) (h2 : r ≤ c) : 8 * R ^ 2 ≤ E 1 c ∧ 2 * (c + 1) ≤ E 1 c ∧ 2 * R ≤ E 1 c ∧
    R + r * r ≤ E 1 c ∧ R + R * r * (R * r) ≤ E 1 c ∧ c.factorial ≤ E 1 c := by
  have h5 := le_refl c
  refine ⟨w938564 b ?_, w938564 b ?_, w938564 b ?_, w938564 b ?_, w938564 b ?_, (Nat.factorial_le_pow c).trans (w938564 b ?_)⟩ <;>
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (apply Le.v458496; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

attribute [local irreducible] w299695.E in
theorem w232386 (a : w481439) (y : w281848) (w391106 : w573373) (l1 : w436873) (fl : w399838.K.w663842) (w869194 : w132427) (go : w228282.w928204 8) (al : w740358.w809032 8)
    (w935624 : w740358.w955022 8) (li : w228282.w642562.w955659) (hb : w056784.w134636) (w570589 : w056784.w269973) {F : ℕ → ℕ} {S : w911996} (w779923 : w265480 F) (nm : w399838.w451509 F S)
    (mk : w536742 F S) (w038708 : w241899 F S) (w695730 : w033789 F S) (w436026 : w269973 F S) (w922490 : w493620 F S) (w251239 : w882008 F S) : w721227 (w733626 F) S := by
  intro g M lv i f R w785716 μ hμ 𝒢 pr α d H t p hp A1 A2 w887069
  have w654583 := w915989.w043570 lv
  have w180261 : w056784.v080436 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  obtain ⟨f', z'⟩ := w915989.w933047 w779923 nm a y w391106 l1 fl go al lv f
  replace z' := z' R w785716
  have w595790 := w785716.2.1.1
  have w202300 : M ≤ R := (w299695.w633640 95 M).trans w785716.1.1.1
  have w325772 : w399838.v080436 M R := ⟨lv.1, w654583, w202300⟩
  have w556393 : w399838.v080436 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) w595790⟩
  have up := fun (m n : ℕ) (h : m ≤ n) => w805401 w779923 h R
  have w774495 : ∀ n, w399838.w524132 (F^[n] R) := fun n => w595790.trans (up 0 n n.zero_le)
  have rc := (nm.nm _ M R w785716.2.1 w325772).r
  obtain ⟨w456038, w475049, w303567, w824431, w353047, w629055⟩ := w079425 (w774495 1) (up 0 1 zero_le_one) rc
  have E2 : E 1 (F^[1] R) ≤ F^[2] R := w029068 w779923 (w774495 1) le_rfl
  replace w456038 := w456038.trans E2
  replace w475049 := w475049.trans E2
  replace w303567 := w303567.trans E2
  replace w824431 := w824431.trans E2
  replace w353047 := (w353047.trans E2).trans (up 2 5 (by norm_num))
  replace w629055 := (w629055.trans E2).trans (up 2 5 (by norm_num))
  obtain ⟨ρ, w957340, w992903, -⟩ := w869194 _ (w774495 2)
  have w030818 : w399838.A 20 (F^[2] R) ≤ F^[5] R := (w599283 (show 20 ≤ 9 * 3 by norm_num) _).trans (w283641 w779923 3 _)
  obtain ⟨c1, w879939, w570589⟩ := w570589 g M lv i.r R w785716.1.1
  have w503069 := w262448 w785716 (up 0 2 zero_le_two)
  have cut := w056784.P.w731071 f.v657442.X f.v657442.θ pr (up 0 2 zero_le_two) (a := α) (K := ⊤) fun _ => trivial
  have bs := ((S.C i.B.D).base M lv.1 w654583).1
  have nb : NumberField (⊥ : w870640) := NumberField.of_module_finite ℚ _
  have J : w328335 i.𝒟 (S.C i.B.D) (S.C i.B.E) (F^[5] R) (F R) c1 (F R).factorial α ρ (v996760 f.v657442.X f.v657442.θ 𝒢 α) := by
    refine ⟨w774495 5, ⟨w879939.trans (w029068 (m := 0) w779923 w595790 le_rfl), up 1 5 (by norm_num), (Real.log_le_self (Nat.cast_nonneg _)).trans
      (Nat.cast_le.2 w629055), Nat.factorial_pos _, fun j => (w785716.1.2.2.1 j).trans (up 0 5 (by norm_num)), le_trans ?_ w353047⟩, ?_, ?_,
      fun q u => ⟨u.1, f.model.ne q u.1⟩, fun σ s s' q q' c m n => ?_, fun q u => ?_,
      fun A u R' v w T T' k _ z z' => w570589 A u R' ((up 0 5 (by norm_num)).trans v) w _ T T' k z z' i.𝒟.symm,
      w436026 _ R w785716.2.1, w251239 _ R w785716.2.2.2.1, w922490 _ R w785716.2.1, w038708 _ M R w785716.2.1 w325772, fun s u k N T w966260 v w o => ?_,
      fun x u n k k₁ _ _ α' ω e1 e2 z t t0 v1 v2 v3 w490815 w269817 => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right ((S.C i.B.D).r M) w785716.1.2.1
      exact add_le_add hμ (Nat.mul_le_mul this this)
    · obtain ⟨k₀, _, _, m0⟩ := (w273801 a.h0 w957340).1
      have := w842983 ⊥ fun j => w810138.w557246.w351632 k₀ (m0 j)
      have m := w471619 ⊥ (fun _ : Unit => ρ) ()
      have le : ∀ k : w870640, ρ ∈ k → ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range fun _ : Unit => ρ) ≤ k := fun k u =>
        sup_le bot_le (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ => u))
      have w := fun x (u : w123946 (F^[2] R) x) => w483594 a.G _ fun σ s => w992903 σ (s _ m) x u
      have w247127 := fun x (u : w123946 (F R) x) => w802943 u (up 1 2 one_le_two)
      refine ⟨_, le, fun σ s => le (((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField
        fun q => SubfieldClass.ratCast_mem _ q) s, lv.1, w654583, hg.w670872, w _ ?_, w _ (w247127 _ (nm.nm _ 3 R w785716.2.1 w556393).ζ),
        w _ (w247127 _ (nm.nm _ M R w785716.2.1 w325772).ζ), w _ (w247127 _ (nm.nm _ 3 R w785716.2.2.2.1 w556393).ζ),
        fun σ s => mk g M lv i f R w785716 σ fun x u => w992903 σ (s _ m) x (w247127 x u)⟩
      have := w211349 (n := 8 * M ^ 2) (by have := lv.1; positivity)
      rw [show w810138.ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = w882505 M by rw [w882505]; push_cast; rfl] at this
      exact w802943 this ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left w202300 2)).trans w456038)
    · obtain ⟨k, n, x, w747348, w583709, w462446⟩ := w957340
      exact ⟨k, n, x, w747348.trans w030818, w583709, w462446.trans (Nat.cast_le.2 w030818)⟩
    · obtain ⟨w630743, w367541⟩ := ((a.G.f.w913482 _ _ _ _ _ _ _ _ _ f'.model f'.spec).2.2 σ (w992903 σ s _ z')).2 q q' c
      obtain ⟨w030712, w437510⟩ := (w367541 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
        ((w056784.P.w731071 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s').v417229 subset_rfl)
      exact ⟨w030712.1 m, w630743, fun k => n (w437510 k)⟩
    · obtain ⟨T, t1, t2, w823203⟩ := li g M (lv.mono (by norm_num) le_rfl) _ _ _ R w785716.1 q u
      exact ⟨T, t1, t2, fun k _ v w => (w823203 k v w).imp_right fun o => o.trans ((w029068 (m := 0) w779923 w595790 le_rfl).trans (up 1 5 (by norm_num)))⟩
    · refine (w695730 g M w180261 i f _ w503069).2 _ _ (by omega) w475049 cut s u k N T w966260 v w (lt_of_le_of_lt ?_ o)
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (up 3 5 (by norm_num))) (by positivity)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 (bs.model.ne _ u.1.2)
      let e := Fintype.equivFin (Fin μ ⊕ Fin ((S.C i.B.D).r M) × Fin ((S.C i.B.D).r M))
      obtain ⟨𝒢', g1, g2⟩ := w540577 pr c e
      have w694113 : (v996760 (w228282.w982834 g i.r) i.𝒟.θ 𝒢' fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = {T | (T, x.2) ∈ v996760 f.v657442.X f.v657442.θ 𝒢 α} := by
        rw [show (fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = Sum.elim α (w022064 ((S.C i.B.D).θ M x.2)) ∘ e.symm from funext fun j => by
          rw [Function.comp_apply, Function.comp_apply]
          rcases e.symm j with o | o
          exacts [e1 o, e2 o]]
        exact Set.ext fun T => and_congr (and_iff_left u.1.2).symm (g2 _ _ _ hc)
      have := hb g M w180261 _ _ _ _ w503069.1 _ (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (add_le_add hμ le_rfl).trans w824431) 𝒢'
        (fun G o => ⟨w056784.P.w095371 (g1 G o).1 w303567 w303567, (g1 G o).2⟩) k k₁ _ x.1 (w694113.ge u) z t v1 v2 v3 w490815
        (w694113 ▸ w935624 g M lv _ _ _ w654583 _ _ _ _ bs _ (cut.v417229 (Set.subset_univ _)) x u n) w269817
      rw [w517247] at this
      have := w273571 k
      have := w552000 α'
      have := w552000 ω
      exact le_trans ‹ht z ≤ _› (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((w029068 w779923 (w774495 2) le_rfl).trans (up 3 5 (by norm_num))))
        (by positivity))
  have w413276 : E 1 (F^[5] R) ≤ F^[6] R := w029068 w779923 (w774495 5) le_rfl
  have w565278 : ∀ k ≤ 999, E k (E 1 (F^[5] R)) ≤ w733626 F R := fun k o => (w029068 w779923 (w299695.w524132.E (w774495 5) 1) w413276 o).trans (up 7 99 (by norm_num))
  refine (v537254 a J hp A1 A2 w887069).imp (fun ⟨k, n, x, w747348, w583709, w462446⟩ => ⟨k, n, x, w747348, w583709, w462446.trans (pow_le_pow_right₀ ?_ (w565278 1 (by norm_num)))⟩)
    fun ⟨σ, p', s, c, u⟩ => ⟨σ, p', s, c, u.imp (fun ⟨𝔫, n1, w570428, w074350, w809400⟩ => ⟨𝔫, n1, w570428, w074350, w228282.w622667 w809400 (w565278 170 (by norm_num))⟩)
      fun ⟨U, Y, n1, w570428, w074350, w809400, w888237⟩ => ⟨U, Y, n1, w570428, w074350, w809400, w888237.trans (Nat.cast_le.2 (w413276.trans (up 6 99 (by norm_num))))⟩⟩
  linarith [(w273801 a.h0 A1).2.2, Nat.cast_nonneg (α := ℝ) d]
end w837530.w946992
