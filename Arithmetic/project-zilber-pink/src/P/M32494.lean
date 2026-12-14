import P.M36061
import P.M64573
import P.M65898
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
theorem w118647 : Ext → w525094 → w477125 → w628892 → w655085 → w999038 := by
  intro E hO hR hS hK g r R₀ w595790 hg hr
  obtain ⟨w752463, w635820, hO⟩ := hO r R₀ w595790 hr
  obtain ⟨w229224, w858668, hR⟩ := hR g r R₀ w595790 hg hr
  obtain ⟨cS, w826752, hS⟩ := hS g r R₀ w595790 hg hr
  have w747348 := w004981.v011996.pow w229224
  have w583709 := ((w004981.const 2).mul (w004981.v011996.pow w752463)).mul (w747348.mul w747348)
  obtain ⟨c, w910061, hc⟩ := (((((w004981.const 2).mul w583709).mul w583709).add ((w747348.add (w004981.const 2)).pow cS)).add w004981.v011996).v651521 (w299695.v791119 (k := 11) w595790 (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  clear w747348 w583709
  refine ⟨c, w910061, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, w743280, w399601, w605206⟩ := E.w222759
  obtain ⟨D₀, χ, w657787, w041790, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, w957154, pj, hB⟩ := hR (v918804 T) mm.src.2 B Y t.2.2.1 fun w h => w983115 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (w343542 w)) _ (fun a x => by
      have := w756336 (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [w642562.G.w838420] at this) _ (((w605206 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, w395336, B', w653472, st, s1, s2, hB'⟩ := hS (v918804 T') mm.tgt.2 D P' pj'
  obtain ⟨w617143, k⟩ := w976292 E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w657787.ne'
  have hq : ∀ X : w599178 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => w230034 (K := ℚ) (ho ℚ X x)
  have w824653 : ∀ X : w599178 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have w419095 : ∀ a b : w228282.w772616 g r ℚ, (w176804 ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, w409063 D P' a → w409063 D P' b → w176804 ℚ a b ∈ L := fun a b x y =>
    w824653 _ (w419095 a b) fun i j => w617143 _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, w080042⟩ : ∃ pr : w228282.w772616 g r ℚ →ₗ[ℚ] w228282.w772616 g r ℚ, (∀ w, w409063 D P' (pr w)) ∧
      (∀ w, v644959 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, w962158 1 w → w962158 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • v644959 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact w455135 pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, v644959 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact w629108 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (w605206 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, w089991⟩ := w828416 E (one_mem _) p hs mm.tgt
  have w391106 := (w399601 g r _ (w679962 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : v460876 g ℚ) = 1 from w642562.G.w911321, Matrix.one_mul] at v1 w089991
  generalize w913766 (v453658 1 p s) T' = T₁ at hw n₁ v1 w089991 w391106
  have a₁ := ((w743280 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (w605206 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, w573381, hss⟩ := ((w605206 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, v602622 (c : ℚ) 0 (v + (c : ℚ) • p) (X + w176804 ℚ p v + (2 * c : ℚ) • s) ∈ w228282.v804134 T₁ →
      v602622 (c : ℚ) 0 v X ∈ w240665 ⊥ T' := fun c v X h => (w391106 _).2 (by
    rw [w580742 E (one_mem _) p hs c w642562.G.w770359]
    simpa [w968964, w240665] using le_sup_left (b := v482476 g ⊥) h)
  have w918499 : v527400 (w228282.v804134 T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (v886128 γ.1)) := fun v h => (hB' v).2 (w423749.2
    (sub_eq_zero.1 (Matrix.ext fun i j => w356271 fun N w314287 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-w176804 ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((w048193 E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N w314287
      obtain ⟨x, hx⟩ := (w039603.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : v638756 (w228282.v804134 T₁) ≤ L := fun S h => w824653 S (t₁.2.1 S h) fun i j => w356271 fun N w314287 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((w048193 E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N w314287
    simpa using e _ (hχ i j).2.2.2
  have w586492 := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [w419177, v599993] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at w586492
  obtain ⟨w, w784294⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have w821038 : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← w784294, map_sub]; abel
  have w080424 : w962158 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := w586492 1 one_pos
    have := ((hb.v375454 pj.1 (one_dvd _)).v121055 (w080042 b hb)).add ((hz.v964276 pj.1).v375454 pj.1 (by simp))
    nth_rewrite 1 [w821038 b z 1 e] at this
    simpa using this
  have w026565 := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, w417174⟩ : ∃ X, -((2 : ℚ) • s) + w176804 ℚ (-p) w = X := ⟨_, rfl⟩
  have w686601 : X.IsSymm := w417174 ▸ (hs.smul _).neg.add (w419095 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have w347587 : w962158 (D * D) Ω := eΩ ▸ w039603.2 ⟨w026565, fun i j => by
    obtain ⟨q, q0, V, w951878⟩ := w352326 (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := w586492 q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.v375454 w026565 (one_dvd _)).add ((((w962158.int V).w601501 hz).v964276 pj.1).v375454 w026565 (by simp))).v121055
      (w080424.w601501 (w080042 b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + w176804 ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • w176804 ℚ (V.map Int.cast) z - w176804 ℚ w (pr b)) -
        w176804 ℚ (pr (-p)) (pr b) := by
      rw [← w417174, w951878]
      exact w350296 (w821038 b z q e) w784294 _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, w617143 _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, w685942, w382967⟩ : ∃ c₀ : w599178 r ℚ, c₀.IsSymm ∧ w962158 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      w347587.v964276 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X w686601)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have w482921 := ((E.fr.hL2 g).2.1 γ).1
  have w482001 := SymplecticGroup.mem_iff'.1 w482921
  have w881442 : w279396 w395336 B' L := ⟨w653472.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det w482921)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det w482921)] at y ⊢
    change w894888 _ _ ∈ L
    rw [w850252 (w482001.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, w033705⟩ := w828416 E w482921 (v886128 γ.1 * -w) sc.neg mm.tgt
  have w253539 : w340883 T' + w292559 ℝ (-w) ∈ w821985 ℝ (B'.comap (mulLeftLinearMap _ ℚ (v886128 γ.1))) := by
    have := add_mem (w414560 w918499 w573381) (w756336 (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show w343542 p = w292559 ℝ p from rfl, ← w642562.G.w683034, show p + pr (-p) = -w by rw [← w784294]; abel] at this
  have w087246 : w343542 (v886128 γ.1 * -w) = toR (v886128 γ.1) * w292559 ℝ (-w) := w642562.G.w838420 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, w395336, B', w679962 E w482921 _ sc.neg, w407195 ((w962158.int γ.1).v375454 w685942.1 (one_dvd _))
    (((w962158.int γ.1).mul w080424.v480196).v375454 w685942.1 ⟨2 * D₀ * D, by ring⟩) w685942.v480196,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨w881442, w799569 s1 up, w799569 s2 up, w799569 t.2.2.2 (by omega)⟩, ((w605206 g r _ n₂).2.1 _ _ _ w881442).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact w653472, ?_, ?_⟩⟩
  · rw [v2, w087246, ← Matrix.mul_add]
    exact w983115 (mulLeftLinearMap _ ℝ (toR (v886128 γ.1))) _ (fun a x => by
      have := w756336 (K := ℝ) (U := B') (A := v886128 γ.1 * a) x
      rwa [w642562.G.w838420] at this) _ w253539
  · have w747348 : w176804 ℝ (w292559 ℝ (pr (-p))) (w340883 T' + w292559 ℝ (-w)) ∈ w821985 ℝ L := w983115 (w176804 ℝ _) _
      (fun a x => w880168 (K := ℝ) _ a ▸ w756336 (bL _ a (r1 _) ((hB' a).1 x))) _ w253539
    have w583709 := add_mem (w414560 lL hss) (w642562.G.w085446.2 (add_mem (w756336 (K := ℝ) w382967) (Submodule.smul_mem _ (2 : ℝ)⁻¹ w747348)))
    have w462446 : w601501 (toR (v886128 γ.1) * w292559 ℝ (-w)) (toR (v886128 γ.1) * w340883 T') = w176804 ℝ (w292559 ℝ (-w)) (w340883 T') :=
      (w850252 (k := 1) (by
        have := congrArg (w292559 ℝ) w482001
        rw [w642562.G.w838420, w642562.G.w838420, w642562.G.w796599] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [w033705, w087246, w462446, w746773 w784294 w417174, ← add_assoc, ← w089991]
end w228282.w580425
end
section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w838420 w416185 w230349 w796599 w249103 w922871 w887573 w378386 w748053 w196953 w250711 w566685 w863697)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem w692339 (w475316 : w149117) (w021248 : w363719) : Ext → w893247 → w557457 → w092158 := by
  intro E hS hD g r R₀ hR hg hr
  have F : w196953 := ⟨E.fr.w831488, E.fr.hL2, E.w222759.1, E.w222759.2.1, E.w222759.2.2.1, E.w222759.2.2.2.1, E.w222759.2.2.2.2.1, E.w222759.2.2.2.2.2.1, w475316, w021248⟩
  obtain ⟨cS, w826752, hS⟩ := hS g R₀ hR hg
  have w462872 := (((w868128.const (Fintype.card (w613553 g))).add w868128.v224196).add (((w868128.v011996.pow 2).add w868128.v224196).pow cS)).add w868128.v011996
  obtain ⟨c, w910061, hc⟩ := ((w462872.pow 9).add (((w868128.v224196.mul w462872).mul w462872).mul ((w868128.v224196.mul w868128.v011996).mul w868128.v011996))).v651521 (w299695.v791119 (k := 1) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨c, w910061, fun X T m ⟨γ, N, hγ, hN, w130284⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, w488982, w942729, w221971, e0, C⟩ := w361111 E F (F.w280848 m hγ).1 w130284
  obtain ⟨k, w835748, α, s, ⟨D, A, w109557, w957154, w427540, eA⟩, e⟩ := hS _ ε w942729 w221971 C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le w835748
  have dg : (diagonal fun i : w613553 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← w335025 k g₁, mul_add, w884026 (w902367 _ _), w884026 (w902367 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans w972818) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (w613553 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, w132848, B₁, eT, t, r1⟩ := w661920 E F hD (P := P) C s e w109557
    (w378386.up (show w378386 ((N ^ 2 + 2) ^ cS) _ from ⟨A, w427540, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := w679962 E s (0 : w228282.w772616 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, v453658 α 0 0 * β * v886128 γ.1,
    _, T₀, m₀, T₁, m₁, w132848, B₁, _, w504112 (w504112 p pβ) (F.w837989 hγ),
    ((w407195 ⟨w109557, A, eA⟩ (w822609 w109557) (w822609 w109557)).mul w488982).mul (w962158.int γ.1), ?_, ?_, w064372 t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : v460876 0 ℚ) 0, w972818, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have w314287 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have w492572 := w314287.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change w913766 _ T = _
    rw [((F.w258653 _ r T m).2.2.2 _ (F.w837989 hγ)).2.2 _ (w504112 p pβ), ← F.w411693,
      ((F.w258653 _ r _ (F.w280848 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end w228282.w580425
end
section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem w506983 : Ext → w493547 → v019152 → w257351 → w999038 → w557457 → w092158 → w386141 → w477947 → w114901 → w642562.w335363 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g M lv r R₀ hR hg hr hM
  obtain ⟨-, -, -, -, w841755, gc⟩ := E.b
  have M0 : 0 < M := (lv g le_rfl).elim fun _ x => x.elim fun _ y => y.w441847.1
  obtain ⟨cN, bN, hN⟩ := hN g r R₀ hR hg hr
  obtain ⟨cH, w258098, hH⟩ := hH g M (lv g le_rfl) r R₀ hR hg hr hM
  choose! w593578 w858668 hP using fun a (ha : a ≤ g) => hP a M (lv a ha) (g - a) r R₀ hR ((Nat.sub_le g a).trans hg) (ha.trans hg) hr hM
  choose! w809109 bL hL using fun a (ha : a ≤ g) => hL a r R₀ hR (ha.trans hg) hr
  choose! w430135 bQ hQ using fun a (ha : a ≤ g) => hQ a r R₀ hR (ha.trans hg) hr
  obtain ⟨c1, w747348, h1⟩ : ∃ c1 ≤ w299695.E 13 R₀, ∀ a ≤ g, w593578 a + w809109 a + w430135 a + cH + Fintype.card (w247873 a r M) ^ 2 ≤ c1 :=
    ⟨_, le_rfl, fun a ha => by
      have x1 := w858668 a ha
      have w838305 := bL a ha
      have w862646 := bQ a ha
      have w023185 := ha.trans hg
      exact (w299695.v791119 (k := 12) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))⟩
  have w864074 := (w868128.v011996.add w868128.v224196).pow cN
  have w119351 := (w864074.add w868128.v224196).pow c1
  obtain ⟨c, w910061, hc⟩ := ((((w868128.const c1).mul (w119351.mul (w119351.add w868128.v122109))).add (w119351.mul w119351)).add
    ((((w864074.mul w119351).add ((w119351.add w864074).add (((w868128.v122109.add w868128.v011996).add w868128.v224196).pow c1))).add w868128.v224196).pow c1)).v651521 (w299695.v791119 (k := 13) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  clear w858668 bL bQ bN w258098 w747348
  refine ⟨c, w910061, fun X T k _ y w468464 hT w726233 => ?_⟩
  clear w910061 hR hg hr hM
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, w957154, eα, t, ad, w573381, ins⟩ := hN X T hT.1 w726233
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, w113447⟩ := (lv (g₀ + g₁) (by omega))
  obtain ⟨_, _, w263607⟩ := (lv g₀ (by omega))
  obtain ⟨_, _, w878306⟩ := (lv g₁ (by omega))
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change w913766 α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, w763186, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad w573381
  have := p₂.2.1
  have := w086941 k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl w957154 (by omega)
  have w780697 := up X Y (w593578 g₁) le_rfl le_rfl (by omega)
  have hX := (hc X w468464).2
  beta_reduce at hX
  have w105420 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 w780697 w105420 hX1
  refine ⟨g₀, by omega, T₀ + v394629 g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' w284486 𝔲 Z hu z w391106 w718523 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ w593578 g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have w253539 := w552000 y
    have a := ((h0.1 _ _).2.2.2 k y (w875545 (w841755 _ r M _ _ w113447) hT.1) hT.2.2).1
    have a₁ : w958879 (co M (w398810 T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : w958879 (co M (T₀ + v394629 g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (w247873 g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (w875545 (w841755 _ r M _ _ w263607) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (w247873 g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have w752523 := w966549 nb
  obtain ⟨n₁, s1, s2, w624511, -⟩ := shift E m₁ w763186.neg
  have w365774 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S w763186
  have w899181 : w228282.w668408 (mk true 𝔨 B L) (T₁ + v394629 g₁ (-S)) := ((E.w222759.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ w573381, by rwa [w624511, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, w441057⟩ := gc _ r M M0 w113447.w670872 σ (w292822 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, w503865⟩ := gc _ r M M0 w263607.w670872 σ (w292822 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 w878306.w670872 σ (w292822 M0 z) _ n₁
  obtain ⟨γ, w096850, w812428, rfl⟩ := w755406 E (w841755 _ r M _ _ w113447) w441057 w391106
  obtain ⟨γ₀, w300266, w307537, e₀⟩ := w755406 E (w841755 _ r M _ _ w263607) w718523 w503865
  have w314755 := hQ g₀ (by omega) γ₀ 1 1 _ Z _ _ w300266 w236078 w307537 (w047994.w545080 ▸ w962158.int 1) (w463892 hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at w314755
  obtain ⟨w188269, mk₂, -⟩ := ((E.w670872.2.1 _ _).1 σ _ _ _ (((E.w670872.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (v201174 r)
  change w219914 σ (w398810 _ _) (w398810 _ _) _ at mk₂
  rw [w365774, ← eα] at mk₂
  obtain ⟨β, pβ, w265582, eβ⟩ := g2 _ r σ T U _ u w188269 α pα mk mk₂
  obtain ⟨u', -, w542239⟩ := ((E.w670872.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, w395336, B', w191536, w460098, w828879, t', w653472⟩ := hL g₁ (by omega) σ _ _ _ Y 𝔨 B L mk₁ t w899181
  obtain ⟨β₂, w855865, w596518, w596989⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ w191536 w460098
  have w941444 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ w809109 g₁ + Y) _ 𝔨 B w395336 B' L 𝔲 (w064372 t (Nat.le_add_left _ _))
    (w064372 t' (Nat.le_add_right _ _)) w899181 w653472 hu (w365774.symm ▸ ins) w314755
  rw [w365774, ← eα, ← w596989, eβ, ← ((E.w222759.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ w855865] at w941444
  have w016052 := w504112 w855865 pβ
  have w512468 := (E.w222759.2.2.2.2.2.1 _ r _ w016052).1
  have w178199 := hQ _ le_rfl (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (w504112 w096850 w512468) (E.w222759.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using w812428.mul ((w596518.mul (dα.v796793 w265582 w542239)).v308409 w016052.1)) ((dα.v308409 pα.1).up w460098.1) hu w941444
  rw [w303234 E pα hT.1, ((E.w222759.2.2.2.1 _ r _ ((E.w222759.2.2.2.1 _ r U mk.tgt).2.2.2 _ w016052).1).2.2.2 _ w512468).2.2 _ w096850,
    w303234 E w016052 mk.tgt] at w178199
  refine w623061 w178199 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (w809109 g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 w957154).trans v2
    have w490815 : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast w828879) v1
    have w269817 : (1 + Z + 2) ^ w430135 g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end w228282.w580425
end
