import P.M90817
import P.M99906

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.Z
open w581521 w581521.Z w581521.H w581521.Z.v080436 MvPolynomial
open w810138.F (w340002 w071643 v343061)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
theorem w519802 {F : ℕ → ℕ} (g : w265480 F) (R : ℕ) : v023688 (w733626 F) (F R) ≤ v023688 (w733626 (w733626 F)) R := by
  have g1 := N.w308532 g
  have a : F R ≤ w733626 F R := w429721 g (j := 1) (by omega) R
  have b : w733626 F (F R) < w733626 (w733626 F) R := ((lt_ack_right 6 _).trans_le ((Function.iterate_one (ack 6) ▸ w014652 g1 (j := 1) (by omega) _ :
    ack 6 (w733626 F (F R)) ≤ _).trans (g1.mono (g1.mono a)))).trans_le (w429721 g1 (j := 3) (by omega) R)
  exact ((g1.mono.iterate _ a).trans (w429721 g1 (j := w733626 F (F R) + 1) (b.trans_le (Nat.le_mul_of_pos_left _ (by omega))) R)).trans_eq
    (congrFun (Function.iterate_mul (w733626 F) 99 _) R)
attribute [local irreducible] A
theorem w064912 (w499190 : w681056) (h0 : w228282.w642562.v019152) (wt : w228282.w642562.w930260) (f1 : w230523.w459039) (r2 : w757445) (ga : w994896) (w807418 : w837530.w272498) (w763651 : w937554) (w708151 : w135584)
    (w395834 : w422527) (w698839 : w512857) (w375114 : w675701) (w467199 : w993617) (plus : w449556) (w186730 : w788443) (w497288 : w670279) {D : w063846} {C : D.v410370} {c F R} (g : w265480 F)
    (w413949 : w328335 C c F R) {y} {k : w870640} [NumberField k] {ξ} {r : ℝ} (w322294 : w175273.w830832 C y k ξ) (hr : w228282.w642562.w654877 k (w839332 C y) r) :
    w228282.w642562.ht ξ ≤ v023688 (w733626 F) R * (w909225 k + r + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  obtain ⟨hi, hξ⟩ := w322294
  obtain ⟨w595790, sz, -⟩ := w413949.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((w462446 C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, w790841, ind⟩ := w763651 _ (v343061 (C.θ 3) c₁ y) F^[60] (F^[9] R) (w367014 w595790 (w429721 g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (w014652 g (by omega) n).trans (w429721 (j := 1) g (by omega) n)
  have w229224 : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := w058253 g (hi'.trans (Nat.pow_le_pow_right two_pos w229224))
  have w227456 : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (w429721 g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin w227456
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact w429721 g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact w476376 g t j Y h) (up h')
  have w279962 : Y = G 0 := hG 0
  have w092168 : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [w279962] at pre w227456
  have w780759 : ∀ j, R ≤ G j := fun j => (w429721 g (Nat.zero_le 9) R).trans (w227456.trans (up j.zero_le))
  have bG := fun j => w367014 w595790 (w780759 j)
  have cr := fun j => w229224.trans (w780759 j)
  obtain ⟨_, _, _, l1, -⟩ := w413949.fin 1 one_pos
  have w685942 := w474077 (w186730 D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((v881710 le_rfl (Nat.zero_le R) le_rfl).1.trans (w014652 g (by omega) R))).trans
    ((w429721 (j := 2) g (by omega) R).trans w227456))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := w685942 _ _ _ _ (w698839 s _ η I _ (bG 1) (cr 1) pre _ w790841 (w821296 ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (w462446 C).model.w344779 p₀ hp₀
  have w908345 := T.card_le_univ.trans w229224
  obtain ⟨τ, w565506, w381718⟩ := w375114 s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((v881710 (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.v308409 w708151 (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨w456392 (w777109 (bG 0) (cr 0) id (w908345.trans (w780759 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using w288993 t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.v783589.w620623 _ _ _ (bG 1) (cr 1) w685942).2.2 τ (fun z a => w565506 z (w476998 a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have w698214 : ∏ j ∈ T, v343061 (C.θ 3) c₁ p' j = τ (∏ j ∈ T, v343061 (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := w582385 hT n' (w698214.trans_ne ((map_ne_zero τ).2 (w288993 t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact w381718 (.inl j)) (by
    rw [w698214, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using w381718 (.inr ()))
  obtain ⟨γ, hγ, w942729⟩ := (w413949.con p' hp').2
  have pr := w031811 (w462446 C) hγ hp'
  have e1 : w071643 w340002 (v343061 (C.θ 3) c₁ (v089970 γ p')) = w071643 w340002 (v343061 (C.θ 3) c₁ p₀) := by
    rw [show v343061 (C.θ 3) c₁ (v089970 γ p') = v343061 (C.θ 3) c₁ p' from funext (w772619 pr c₁), e', w937718 τ w565506]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((v881710 (w857491 (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((w908345.trans (w780759 2)).trans (w214441 1 _))
    (by omega))) ((w780759 2).trans ((w214441 1 _).trans (w214441 1 _))) le_rfl).2.1.trans_eq (by rw [w541192, w541192])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, w433119, p0, w843217⟩ := plus D C c F R g w413949 _ (w308752 hγ hp') c₁ s (G 3) I ((w854379 pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left w942729 (by positivity))))
    (pre.v376620 e1).v072991
  replace w433119 := w433119.mono w227456
  replace pre := pre.v376620 (e2.trans e1)
  obtain ⟨L, w160042⟩ := w433119.lv
  have w059865 := fun x => w581521.Z.v921748.w313224 (c₀ := c₀) w160042 c₁ x
  have w790517 : (v066965 C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = v343061 (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (w059865 p)
  have pm : v930451 (G 2) (v066965 C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [v930451, w790517]
    exact ⟨pre.1, fun j => (w708151 s _ _ I _ (bG 1) (cr 1) pre _ (w318323 ((w186730 D C _ _ _ _ (bG 0) w433119 c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := w433119.sz.1
  have w335936 : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (v881710 (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (w581521.Z.v921748.v576272 L C).model.w344779 p hp
  obtain ⟨y', w223984, y2, w501625⟩ := pm.ext w708151 (bG 2) (w335936.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨w456392 (w777109 (bG 1) w335936 _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact w288993 t1 p0⟩) w395834 (K.P.v224196 (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := v343061 (C.θ 3) c₁ y) (by rw [w059865, w249891, e2.trans e1]; exact w790841) (w821296 ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (w499190 D C M _ 𝒜 c₀ L p hp p0).1 y' w223984 ⟨T', hT', by simpa only [map_prod, eval_X] using w501625 ()⟩
  have w822701 := (w059865 x).symm.trans y2
  obtain ⟨k', _, w456038, w475049, w303567⟩ := w175273.R.w715144.w977672 wt f1 r2 ga K.v783589.w397363 w497288 w807418 (bG 20) (w433119.mono (up (by omega))) hi hr hx (w416847 n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun w822701 c₁).symm.trans (by rw [v343061, u, div_zero])))) (congrFun w822701))
  obtain ⟨h, Ξ, m, l, e, B, b, w843217⟩ := w843217
  have key := w467199 s _ _ _ _ (bG 13) (w335936.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, w456038 c₀ j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (w059865 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (v881710 (w780759 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq w092168), w843217⟩ w223984 (w919055.2 (by
        rw [← y2] at ind; exact w821296 ind (st 8 13 (by omega) (by omega)))) fun z a => w475049 z (w203318 a (st 7 13 (by omega) le_rfl))
  have n1 : Fintype.card (Fin (C.r 3)) ^ 2 * (A 70 (G 13) * A 32 (G 20)) ≤ v023688 (w733626 F) R := ((w693945.v665522 (j := 1) (bG 24)
    (w693945.w857491 (j := 0) (bG 24) (w693945.v381367 (cr 24)) (w693945.w220534 (bG 24) (by decide))) (w693945.v665522 (j := 0) (bG 24)
      (w693945.v381367 (st 8 13 (by omega) (by omega))) (w693945.v381367 (st 4 20 (by omega) le_rfl)))).trans (st 1 24 (by omega) le_rfl)).trans fin
  refine (((h0.1 _ (v343061 (C.θ 3) c₁ y)).2.2.2 k ξ (fun z => div_ne_zero n₁ n₁ (congrFun z c₁))
    fun i => (hξ i).trans (div_div_div_cancel_right₀ n₁ _ _).symm).2.trans (mul_le_mul_of_nonneg_left (((congrArg w958879 y2).ge.trans key).trans
      (mul_le_mul_of_nonneg_left w303567 (Nat.cast_nonneg _))) (sq_nonneg _))).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 n1) (add_nonneg (add_nonneg (w581521.Z.w117227.w539130 k) (w175273.R.w715144.w839249 hr)) (sq_nonneg _))))
  push_cast
  ring
theorem w826661 (wt : w228282.w642562.w930260) (o : v783589.v119115) : w837530.w395385 := fun w807418 F S g _ w413949 D R sd y k _ ξ t p w => by
  obtain ⟨c, h⟩ := w413949 D R sd
  have w001567 := K.w415322.w001567 K.v783589.w735293 K.v783589.w397363 K.v783589.w761550 K.v783589.w303121 K.v783589.w180934
  have w499190 := v080436.w499190 o.cn o.w130284 o.a2 w581521.Z.A.w428507 (v080436.w670872 o.hk o.pc)
  have sp := w891315.w395834 o.p1 o.p2
  have eq := w599789.w708151 o.p1 o.p2 o.w042049
  have w491099 := w308390.w133967 w001567 o.f1 o.a2 o.p1 o.w042049
  exact (w064912 w499190 o.h0 wt o.g1 w581521.Z.A.w050040 (v080436.w670872 o.hk o.pc) w807418 (w891315.w677081 o.w109143) eq sp (w599789.w698839 o.p1 o.p2 o.w042049 sp) (w308390.w375114 o.a2 o.p1 o.p2)
    (w260728.w674878 o.h0 o.f1 o.p1 o.w042049 o.w814766 w337339.w147913 eq sp (w342249.w214596 o.w109143 o.a2 o.f1 o.p1)
      (w321247.w518208 o.f1 (w105176.w418513 w491099 w001567 K.v783589.w735293 K.v783589.w303121) w491099) w308390.v146156 (w308390.w566256 o.p1 o.w042049))
    (v921748.v678372 o.w457948 o.cn (w856118.w010973 (w581521.Z.v783589.w269421 o.cn o.w130284 o.w541791) o.cn) (v080436.w620623 o.w457948 o.ci) (w424017.w511271 o.t1 L.w172982 L.w337615 o.w333150 o.w043879 o.w273546)
      w499190 w389654.pow w389654.w788027 w389654.w072691 (w729266.w439663 o.cn) w241185.w701389) w404568.w186730 (w404568.w497288 (v080436.w187008 o.cn o.w130284 w581521.Z.A.den w581521.Z.A.w770535))
    g.tow265480 h p w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w519802 g.tow265480 R))
      (add_nonneg (add_nonneg (w581521.Z.w117227.w539130 k) (w175273.R.w715144.w839249 w)) (sq_nonneg _)))
end w399838.Z
