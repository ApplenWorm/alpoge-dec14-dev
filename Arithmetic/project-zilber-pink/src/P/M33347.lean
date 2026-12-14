import P.M65531
import P.M42888
import P.M56542

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.Z
open w581521 w581521.Z w581521.H w581521.Z.v080436 MvPolynomial
open w810138.F (w340002 w071643 v343061)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
theorem w777109 {κ ι : Type} [Fintype κ] {R : ℕ} (b : w524132 R) (n : Fintype.card κ ≤ R) (e : ι → κ) {T : Finset ι} (c : T.card ≤ R) :
    v071449 (A 1 R) (∏ j ∈ T, X (e j) : MvPolynomial κ ℂ) := w456392 (w060607.w791833 n c fun _ _ => w060607.w913296 (K.P.v224196 b) _) (w060607.w461592 b)
theorem w288993 {κ α : Type} {θ : α → κ → ℂ} {p c} {T : Finset κ} (t : ∏ j ∈ T, θ p j ≠ 0) (n : θ p c ≠ 0) : ∏ j ∈ T, v343061 θ c p j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j m => div_ne_zero (Finset.prod_ne_zero_iff.1 t j m) n
theorem w582385 {D : w063846} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 T p c} {B : ℝ} (m : T ∈ 𝒯) (n : θ p c ≠ 0)
    (t : ∏ j ∈ T, v343061 θ c p j ≠ 0) (h : ∀ j, ‖v343061 θ c p j‖ ≤ B) (h' : ‖(∏ j ∈ T, v343061 θ c p j)⁻¹‖ ≤ B) :
    1 ≤ B ^ (T.card + 1) * w987572 D θ 𝒯 p := by
  have n0 := norm_pos_iff.2 n
  have n1 := n0.trans_le (norm_le_pi_norm _ c)
  have w858269 := (norm_nonneg _).trans h'
  have a : ‖θ p‖ ≤ B * ‖θ p c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (div_le_iff₀ n0).1 ((norm_div _ _).ge.trans (h j))
  have b : ‖∏ j ∈ T, v343061 θ c p j‖ ≤ B ^ T.card * ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖ := by
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [v343061, norm_div, ← mul_div_assoc, div_le_div_iff₀ n0 n1]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg (θ p j))]
  rw [← norm_one (α := ℂ), ← inv_mul_cancel₀ t, norm_mul, pow_succ', mul_assoc]
  exact mul_le_mul h' (b.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun T => ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖)
    (fun _ _ => by positivity) m) (by positivity))) (norm_nonneg _) w858269
theorem v761359 {h l r : ℝ} {a b c d : ℕ} (w575353 : 0 ≤ r) (h1 : h ≤ a * l) (h2 : l ≤ (d + 2) ^ b * (r + 1)) (e : a + b + 1 ≤ c) :
    h * d ≤ (d + 2) ^ c * (r + 1) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have a1 : (a : ℝ) ≤ (d + 2) ^ a := by exact_mod_cast (Nat.lt_pow_self (by omega)).le
  have := mul_le_mul ((h1.trans (mul_le_mul_of_nonneg_left h2 a.cast_nonneg)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
    (show (d : ℝ) ≤ d + 2 by linarith) d0 (by positivity)
  exact (this.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by positivity))
theorem v881710 {x y z G : ℕ} (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + 1 ≤ A 1 G ∧ x * y ≤ A 1 G ∧ x + (y + 1) * (z * z) ≤ A 1 G :=
  ⟨w069397 (by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]), w069397 (by nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]),
    w069397 (by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul b (Nat.mul_le_mul c c)])⟩
theorem w058253 {F : ℕ → ℕ} (g : w265480 F) {R i : ℕ} (h : i ≤ 2 ^ R) : F^[25] ((F^[60])^[i] (F^[9] R)) ≤ v023688 (w733626 F) R := by
  have : 2 ^ R ≤ w733626 F R := (w857491 (by omega) (by omega)).trans ((w014652 g (by omega) R).trans (w429721 (j := 1) g (by omega) R))
  have := @Nat.one_le_two_pow R
  rw [v023688, ← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact (w429721 g (by omega) R).trans_eq (congrFun (Function.iterate_mul F 99 _) R)
attribute [local irreducible] A
theorem v115716 (w499190 : w681056) (h0 : w228282.w642562.v019152) (w207706 : w230523.w931733) : w395385 := by
  intro w763651 w708151 w395834 w698839 w375114 w467199 plus w186730 w242472 D C c F R g w413949
  classical
  refine ⟨_, le_rfl, fun y k _ r hi hr => ?_⟩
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
  obtain ⟨k', _, w456038, w475049, w303567⟩ := w242472 D C _ M a 𝒜 (bG 20) (w433119.mono (up (by omega))) y k r hi hr x hx (w416847 n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun w822701 c₁).symm.trans (by rw [v343061, u, div_zero])))) (congrFun w822701)) c₀
  have w575353 : 0 ≤ r := by simpa using hr ∅ (by simp)
  obtain ⟨h, Ξ, m, l, e, B, b, w843217⟩ := w843217
  have key := w467199 s _ _ _ _ (bG 13) (w335936.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, w456038 j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (w059865 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (v881710 (w780759 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq w092168), w843217⟩ w223984 (w919055.2 (by
        rw [← y2] at ind; exact w821296 ind (st 8 13 (by omega) (by omega)))) fun z a => w475049 z (w203318 a (st 7 13 (by omega) le_rfl))
  exact w581521.Z.w117227.v790030 h0 w207706 hi n₁ (by positivity) (v761359 w575353 ((congrArg w958879 y2).ge.trans key) w303567
    (((v881710 (st 8 13 (l := 24) (by omega) (by omega)) (st 4 20 (by omega) le_rfl) le_rfl).1.trans (st 1 24 (by omega) le_rfl)).trans fin))
end w399838.Z
