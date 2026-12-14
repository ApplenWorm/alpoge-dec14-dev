import P.M36061
import P.M53159
import P.M28939
import P.M79576
import P.M98627
set_option autoImplicit false
noncomputable section
section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
set_option maxHeartbeats 400000 in
theorem w625118 (E : Ext) (h0 : v019152) (wt : w930260) (w927159 : w642562.w861704) (w021248 : w363719) {M j R₀ : ℕ} (l : w642562.Lw g M) (hR : w299695.w524132 R₀)
    (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) (rc : w642562.w634713 j R₀ g r M fun _ T' O => w704813 M T' O ∧ ¬ v261831 M ⊥ T' O) :
    w642562.w634713 (j + 2) (w299695.E 1 R₀) g r M fun _ T' O => w704813 M T' O := by
  obtain ⟨cc, w261767, rc⟩ := rc
  obtain ⟨_, _, w113447, -⟩ := l.2.1 g (.inl rfl)
  have w841755 := E.b.2.2.2.2.1 g r M _ _ w113447
  have M0 := w113447.w441847.1
  obtain ⟨q, eq⟩ : ∃ q, Fintype.card (w247873 g r M) ^ 2 = q := ⟨_, rfl⟩
  have hq := eq.le
  have w567507 := (((w868128.const 3).mul ((w868128.const q).pow 2)).mul w868128.v011996).add w868128.v224196
  have w851574 := (((w868128.const (Fintype.card (w570889 r → w529675 g M))).mul (((w868128.v224196.mul w567507).add w868128.v122109).pow (Fintype.card (w892880 r)))).mul
    (w567507.mul ((w567507.mul w567507).mul (w868128.v122109.add ((w868128.const q).mul (w868128.v224196.mul w567507)))))).add w868128.v122109
  obtain ⟨w519884, w527074, w389227⟩ := w851574.v651521 (c' := w299695.w731930 40 R₀) ((by rw [← eq]; repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092) : w299695.Le 40 (w299695.E 0 R₀) _) hR)
  replace w851574 : w868128 w519884 _ := w389227
  replace w527074 : ∀ i, w299695.Le (i + 40) (w299695.E 0 R₀) w519884 := fun i _ => w527074.trans (w299695.w249048 (Nat.le_add_left _ _) _)
  have w518100 := (((w868128.const 3).mul w868128.v011996).mul w851574).pow cc
  obtain ⟨c, w910061, hc⟩ := ((((w518100.add (w851574.mul w518100)).add (w868128.const M)).add ((w868128.const 3).mul w567507)).add
    (((w868128.const 3).mul w868128.v011996).mul w851574)).v651521 (w299695.v791119 (k := 0) hR (by rw [← eq]; repeat' first | exact w527074 _ | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  clear w527074 w389227 eq
  refine ⟨c, w910061, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, w570428⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc w570428
  have w042989 : 0 ≤ F := (Nat.cast_nonneg n).trans w570428
  obtain ⟨Z, w512847⟩ : ∃ Z : ℝ, Fintype.card (w570889 r → w529675 g M) * (2 * F + 1) ^ Fintype.card (w892880 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [w512847] at hc
  have w970999 : 1 ≤ Z := w512847 ▸ le_add_of_nonneg_left (by positivity)
  have w800264 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, w490702, rc⟩ := rc _ w800264
  have w492572 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc w492572
  have w048403 : 0 ≤ Z * W := by positivity
  have w487082 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, (add_comm _ _).trans_le (w299695.w490702 (hR.E 1) (w299695.w633640 1 R₀) w910061 (by linarith) (by linarith)
    (by push_cast; linarith) w490702), fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have w253539 := w552000 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, w654877 k (fun O => w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧
      (w704813 M T' O ∧ ¬ v261831 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : w892880 r → ℤ) O, (∀ m, |a m| ≤ n) → w851932 M T' k c a O → Q O → v482476 g (Submodule.span ℚ {w219224 a}) ≤ w240665 𝔲 T' →
        ∀ T₁ ∈ w228282.v460018 (v482476 g (Submodule.span ℚ {w219224 a})) T, ∀ T₁' ∈ w228282.v460018 (v482476 g (Submodule.span ℚ {w219224 a})) T',
        ∀ (K : w870640) [NumberField K] z z', w703009 M T₁ K z → w703009 M T₁' K z' → w654877 K (fun O => w337852 (w022064 (co M T₁))
          (w022064 (co M T₁')) O ∧ w704813 M T₁' O ∧ ¬ v261831 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      w654877 k (fun O => w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧ w704813 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q w247127 H
    refine w842738 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := w506856 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have w187560 := w430143 (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => w322135 ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (w554253 h0 k (y' i) ▸ w929707 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have w850106 := w430143 (Q := fun O => ∃ c, ∃ a : w892880 r → ℤ, (∀ m, |a m| ≤ n) ∧ w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧ w851932 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : w892880 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧ w851932 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => w842738 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine w322135 (w059922 E h0 wt (by linarith) w492572 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨w747348, w583709, w462446, -, π, w810668, w623347, w355749⟩ := b
        obtain ⟨_, s, rfl⟩ := (w933283 E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (w228282.v804134 T').smul_mem (t * 2) (w927159 g M l r T' k y' O π p.1 _ p.2 hT' w747348 w583709 w810668 w623347
          (((w454217 p.2).map _).smul _) w462446 fun o => ⟨w640257 p.2 o, w355749 o⟩)
        rw [w651891 _ _ _ _ _ E.w222759.1, smul_smul] at this
        exact le_sup_left (b := v482476 g 𝔲) (by simpa [w219224] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine w322135 (w122535 wt M0 (w359202 wt w247127 (w359202 wt (w322135 w187560 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (w552000 y') (Nat.cast_nonneg n)))) w850106 fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (w688784 w253539 (by linarith) w970999 q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, w902116, hQ⟩, w910977⟩
      refine or_iff_not_imp_left.2 fun w408590 => or_iff_not_imp_left.2 fun w902915 => ?_
      obtain ⟨π, w553975, w837908, w875373⟩ := w732435 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => w837908 (Subtype.ext x)
      have w910061 : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (w841755.off T' hT'.1).2 o
          have : Nonempty (w529675 g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using w910061
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => w875373 (y' (w912599 s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => w902915 ⟨_, ne none (some m), π, w553975, ?_⟩,
        le_of_not_gt fun x => w902915 ⟨_, ne (some m) none, π, w553975, ?_⟩⟩, mv, ⟨w910977, w902116, hs, fun z => w408590 ⟨mv, ⟨w902116,
          w698425 hs v0 ha' (zero_mem _) fun m => by simp [w693447, z]⟩, hQ⟩, π, w553975, w837908, ha'⟩, hQ⟩
      · rw [hT'.2.2, w022064, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) w553975.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) w553975.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← w512847]
      push_cast
      calc _ ≤ Fintype.card (w570889 r → w529675 g M) * (2 * F + 1) ^ Fintype.card (w892880 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => w322135 (key (fun _ => True) (w322135 (r1.resolve_right fun x => nb
      (w623061 x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun w706241 => key _ (r2.resolve_right fun x => w706241
      (w996828 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (w463892 hu (w472477 a)) p p').1.resolve_right fun x => nb (w623061
      (w828759 E w021248 hu (w472477 a) (w467039 ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : w219224 a ∈ 𝔲 := by_contra fun w183657 => w706241 ⟨_, (((E.w222759.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (w472477 a)).2.1,
    fun X x => ⟨x.1, w819045 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := w809121 E hT'.1 (S := w292559 ℂ (w219224 a)) (((w454217 a).map _).map _)
      obtain ⟨S, s, e'⟩ := (w980790 E).1 (sub ⟨x, (w980790 E).2 ⟨_, w756336 (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, w108492 _ _ _ _ _ _ _ _ E.w222759.1] at e'
      exact w183657 (w230034 (e'.2.2.2 ▸ s)),
    w826661 ((w202625 E (w472477 a)).2 _ (w799569 (w467039 ha) (Nat.le_add_right _ _)))⟩
  have w079641 := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, w462446, -, π, -, w623347, w355749⟩ := b
  have no := hQ.resolve_right (w698425 w462446 ((map_ne_zero _).2 fun x => w623347 (Subtype.ext x)) w355749 (𝔲.smul_mem _ hk) (w640257 a))
  exact w322135 ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => w706241 (w208559 E hu w079641 (w467039 ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (w674301 E (fun γ h => ((w841755.mem γ).1 h).1) hT'.1
      ⟨w.1, w819045 (w061898 E w079641) w.2⟩ ⟨w'.1, w819045 (w061898 E w079641) w'.2⟩ o)⟩) le_rfl
end w228282.w580425
end
section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem w708850 {j j' b b' M : ℕ} {P} (h : w642562.w634713 j b g r M P) (hj : j ≤ j') (hb : b ≤ b') : w642562.w634713 j' b' g r M P :=
  h.imp fun _ x => ⟨x.1.trans hb, fun A a => (x.2 A a).imp fun _ y =>
    ⟨y.1.trans ((w299695.w689939 j (Nat.add_le_add_right hb _)).trans (w299695.w848451 hj _)), y.2⟩⟩
theorem w014871 (h0 : v019152) (wt : w930260) (gc : w475022) {M c2 j R₀ : ℕ} (M0 : 0 < M) (w376869 : 8 ∣ M) (hR : w299695.w524132 R₀) (hM : M ≤ R₀)
    (w583709 : c2 ≤ R₀) (hq : ∀ a ≤ g, Fintype.card (w247873 a r M) ^ 2 ≤ R₀)
    (ih : ∀ a < g, w642562.w634713 j R₀ a r M (fun _ _ _ => True) ∧ w818897 a M)
    (d2 : ∀ (X : ℝ) (T : w300491 (g + r)) (k : w870640) [NumberField k] y, 2 ≤ X →
      w703009 M T k y → w908730 X T → ∃ g₀ < g, ∃ (T₀ : w300491 (g₀ + r)) (w200115 : Sub r) (k₀ : w870640) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ w703009 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      w886607 w200115 ∧ ∀ (σ : ℂ ≃+* ℂ) T' w284486 𝔲 (Y : ℝ), w886607 𝔲 → σ (w642562.w882505 M) = w642562.w882505 M → F.v089376 (w982834 g r) (w228282.co M) σ T T' →
      F.v089376 (w982834 g₀ r) (w228282.co M) σ T₀ w284486 → w775760 (𝔲 ⊔ w200115) Y w284486 T₀ → w775760 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c ≤ w299695.w731930 99 R₀, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : w300491 (g + r)) (k : w870640) [NumberField k] y y', w886607 𝔲 → w703009 M T k y →
      w703009 M T' k y' → w908730 A T' →
      w654877 k (w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T'))) (ht y / A + A ^ c) ∨ w775760 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc1 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, w747348, hc1⟩ : ∃ c1 ≤ R₀, ∀ a < g, c0 a ≤ c1 := ⟨_, le_rfl, hc1⟩
  obtain ⟨q, w810407, hq⟩ : ∃ q ≤ R₀, ∀ a ≤ g, Fintype.card (w247873 a r M) ^ 2 ≤ q := ⟨_, le_rfl, hq⟩
  have pE := w868128.v011996.pow c2
  have w518100 := (((((w868128.const q).add w868128.v122109).pow 2).mul (pE.pow 4)).mul w868128.v011996).pow c1
  obtain ⟨c, w910061, hc⟩ := (((w868128.v122109.add ((pE.pow 3).mul w518100)).add (w868128.const M)).add ((w868128.v011996.add w518100).pow c2)).v651521 (w299695.w261255 hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨c, w910061, fun A A2 𝔲 T T' k _ y y' hu hT hT' w726233 => or_iff_not_imp_right.2 fun nb => ?_⟩
  clear w910061 hR
  have hc := (hc A A2).2
  beta_reduce at hc
  have w926895 : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have w800264 : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ w926895)))
  have hn := fun h₁ n => w591917 (h₁ := h₁) (n := n) w926895 q0 (w552000 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans w800264) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc w800264 hn
  have w492572 : 0 ≤ A' ^ c1 := by positivity
  have w352017 : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have w926680 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have w253539 := div_nonneg (w552000 y) (zero_le_two.trans A2)
  refine w322135 (w122535 wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (w842738 (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({w642562.w882505 M} ∪ Set.range (w022064 (w228282.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := w733121 le
  have := w086941 (IntermediateField.adjoin ℚ ({w642562.w882505 M} ∪ Set.range (w022064 (w228282.co M T'))))
  obtain ⟨a, w412269, T₀, w200115, k₀, _, y₀, w797214, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({w642562.w882505 M} ∪ Set.range (w022064 (w228282.co M T'))))
    (fun i => ⟨w022064 (w228282.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ w726233
  obtain ⟨S, hS, w542968⟩ := w361913 w797214 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (w506856 h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans w926895))
  have w002935 : ∀ {O σ}, w521768 O σ → O.valuation (M : ℂ) = 1 → (w022064 (w228282.co M T') = fun i => σ (w022064 (w228282.co M T) i)) →
      σ.symm (w642562.w882505 M) = w642562.w882505 M ∧ ∀ i, σ.symm (w022064 (w228282.co M T') i) = w022064 (w228282.co M T) i := fun i v e =>
    ⟨w003918 (w029812 i) M0 w376869 v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine w322135 (w430143 wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, w521768 O σ ∧
      (w022064 (w228282.co M T') = fun i => σ (w022064 (w228282.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => w842738 ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := w552000 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := w002935 i₂ v₂ e₂
    obtain ⟨w284486, -, -, w391106⟩ := gc a r M M0 (ih a w412269).2 σ₂.symm (w292822 M0 z₂) T₀ h₀.1
    have w382967 : ∀ i, w022064 (w228282.co M w284486) i = σ₂.symm (y₀ i) := fun i => by rw [w175206 w391106.2.2, w974397, h₀.2.2]
    obtain ⟨K, w413455, w988597, w635076, w217705⟩ := v414535 k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨w542968 σ fun a ha => hσ a (le ha), w542968 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := w437417 σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := w086941 K
    obtain ⟨B, -, hB⟩ := hc0 a w412269 A' w800264
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a w412269)
    rcases (hB (𝔲 ⊔ w200115) w284486 T₀ K (fun i => ⟨_, w217705 (.inr i)⟩) (fun i => ⟨_, w217705 (.inl i)⟩) (w463892 hu hu₁)
      ⟨w391106.2.1, w988597 hT.2.1, fun i => (w382967 i).symm⟩ ⟨h₀.1, w988597 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine w322135 (((wt k).2.2.2 K _ _ (S.card * S.card) w988597).2 (w635076.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [w382967, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact w506856 h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a w412269.le)
    · refine absurd (w623061 (tr σ₂.symm T w284486 𝔲 _ hu z₂ ⟨hT'.1, hT.1, w958780 ?_⟩ w391106 (w623061 n up)) ?_) nb
      · rw [w974397]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, w542968 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := w326600 σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(w002935 i v e).1.trans (w002935 i₁ v₁ e₁).1.symm, ((w002935 i v e).2 j).trans ((w002935 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]
theorem w706915 (E : Ext) (h0 : v019152) (wt : w930260) (w927159 : w642562.w861704) (w021248 : w363719) (rc : w642562.w339482) (w293067 : w642562.w376138) (d1 : w642562.w096828)
    (d2 : w642562.w335363) {M R : ℕ} (hR : w299695.w524132 R) (hr : r ≤ R) (hM : M ≤ R) (g : ℕ) : g ≤ R →
    (∀ a ≤ g, w642562.Lw a M ∧ w642562.w293906 a r M R) → w642562.w634713 31 (w299695.w731930 (198 * (g + 1)) (w299695.E 71 R)) g r M fun _ _ _ => True := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg lv
  have l := (lv g le_rfl).1
  have w113447 : ∀ a ≤ g, w161820 a M := fun a ha => ((lv a ha).1.2.1 a (.inl rfl)).imp fun _ x => x.imp fun _ y => y.1
  have M0 : 0 < M := (w113447 g le_rfl).elim fun _ x => x.elim fun _ y => y.w441847.1
  have w292559 : ∀ a ≤ g, Fintype.card (w247873 a r M) ^ 2 ≤ w299695.E 71 R := fun a ha => by
    have := ha.trans hg
    exact (w299695.v791119 (k := 70) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  have u0 := w299695.w765902 (198 * g) (w299695.E 71 R)
  have u1 := u0.trans (w299695.w765902 99 _)
  have w744003 := w625118 E h0 wt w927159 w021248 l (hR.E 70) (w299695.w718892 _ hg) (w299695.w718892 _ hr) (w299695.w718892 _ hM)
    (rc g M l r R hR hg hr hM (lv g le_rfl).2)
  rw [w299695.w579519] at w744003
  obtain ⟨c2, w583709, d2⟩ := d2 g M w113447 r R hR hg hr hM
  obtain ⟨cp, bp, dp⟩ := w014871 h0 wt E.b.2.2.2.2.2 M0 (Dvd.dvd.trans (by norm_num) l.1) ((hR.E 71).w731930 _)
    ((w299695.w718892 _ hM).trans u0) ((w299695.up w583709).trans u0) (fun a ha => (w292559 a ha).trans u0)
    (fun a ha => ⟨w708850 (ih a ha (ha.le.trans hg) fun x y => lv x (y.trans ha.le)) le_rfl
      (w299695.w249048 (by omega) _), (w113447 a ha.le).elim fun _ x => x.elim fun _ y => y.w670872⟩) d2
  obtain ⟨w246440, w128421, w744003⟩ := w744003
  obtain ⟨cd, w236842, w293067⟩ := w293067 g M l r R hR hg hr hM (lv g le_rfl).2
  obtain ⟨c1, w747348, d1⟩ := d1 g r R hR hg hr
  obtain ⟨q, w810407, hq⟩ : ∃ q ≤ w299695.E 71 R, Fintype.card (w247873 g r M) ^ 2 ≤ q := ⟨_, le_rfl, w292559 g le_rfl⟩
  replace w128421 := w128421.trans u1
  replace w236842 := (w299695.up w236842).trans u1
  replace w747348 := (w299695.up w747348).trans u1
  replace w810407 := w810407.trans u1
  have p1 := ((w868128.const q).add w868128.v122109).mul w868128.v011996
  obtain ⟨c, w910061, hc⟩ := ((((p1.pow w246440).add (p1.pow cd)).add (((p1.pow cd).add w868128.v011996).pow cp)).add
    (p1.add (((p1.pow cd).add w868128.v224196).pow c1))).v651521 (w299695.w261255 (((hR.E 71).w731930 (198 * g)).w731930 99) (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  rw [w299695.w506559, w299695.w506559, show 99 + 99 + 198 * g = 198 * (g + 1) by ring] at w910061
  clear w128421 w236842 w747348 w810407 bp w583709 u1 u0 w292559
  refine ⟨c, w910061, fun A A2 => ?_⟩
  replace w910061 := fun x y B => w299695.w490702 (j := 27 + 2) (x := x) (A := A) (y := y) (B := B) ((hR.E 71).w731930 _) (w299695.w765902 _ _) w910061
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have w800264 : 2 ≤ ((q : ℝ) + 1) * A := A2.trans (le_mul_of_one_le_left (zero_le_two.trans A2) (le_add_of_nonneg_left q0))
  have w352017 : 0 ≤ (((q : ℝ) + 1) * A) ^ w246440 := by positivity
  have w926680 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have w569026 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have w632733 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1 := by positivity
  replace w910061 := fun B => w910061 (((q : ℝ) + 1) * A) _ B (by linarith) (by linarith) ((Nat.floor_le w632733).trans (by linarith))
  obtain ⟨B, w490702, w744003⟩ := w744003 _ w800264
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, w910061 B w490702, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  clear w910061 w490702
  have w253539 := w552000 y
  rcases w293067 _ w800264 T' k y' hT' with w | w726233
  · have key : ∀ Q : ValuationSubring ℂ → Prop, w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧
        w704813 M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ w246440) →
        w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      w842738 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => w322135 (w359202 wt h w fun O _ x =>
        (em (w704813 M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (w506856 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans w800264)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := w744003 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => w322135 (key (fun _ => True) (w322135 h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => w623061 h (by linarith),
      r2.imp (key _) fun h => w996828 h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (w017899 w726233 (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => w322135 h (fun _ x => x.1) ?_) fun h => w623061 h (by linarith),
      .inr (w996828 (d1 _ 𝔲 hu T' hT'.1 w726233) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left w253539 (by linarith : 0 < A) (le_add_of_nonneg_left w926680)
    linarith
end w228282.w580425
end
