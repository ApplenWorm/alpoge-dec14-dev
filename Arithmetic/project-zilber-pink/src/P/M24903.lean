import P.M65139
import P.M86607
import P.M89441
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix w063846 K
open w692049 (v080436 w277309)
open w933418 (w940399 v159054 v083616)
open w810138 (w478944)
variable {D : w063846} {p N : ℕ} {a b t t' κ γ : w427199 D.n (w119390 p)} [Fact p.Prime] {C : D.v410370}
variable {e : w579524 D C p} {P Q P' Q' : w300491 e}
namespace w613442
variable (k : w613442 e)
include k
end w613442
variable (w874362 : w476069.w334230) (w255345 : w205585) (w292208 : w824948) (w763651 : w937554) (red : w450873) (w165869 : w507043)
include w874362 w255345 w292208 w763651 red w165869
abbrev w567507 (r n N₀ n₀ : ℕ) : ℕ := r + ((3 * n₀ ^ 2) ^ (n * n)).factorial * r + ((2 + n₀ ^ 2) * n * n + (3 * n₀ ^ 2 * n * n + (2 * n * n + N₀)))
theorem w410431 (D : w063846) (C : D.v410370) (g : w837581 D C) (s : Top.w976102 D) : w399838.Y.w213904 ((w399838.Y.w943200 D).v873474 ((w399838.Y.w943200 C).v873474 (w399838.Y.w943200 g))) (w399838.Y.v836415 12) w399838.Y.w943200 fun (c : ℕ) => ∃ F ≤ c, ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D C p),
    e.tow837581 = g → c < p → ∀ n₀ M N, w743646 e n₀ M N ((M * N * p) ^ w567507 (C.r 3) D.n F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, w165869⟩ := w165869 D C g s
  obtain ⟨N₀, -, w899098⟩ := w508405 w255345 w292208 g
  refine ⟨c₁ + c₂ + 3 + N₀, N₀, by omega, fun p _ e eg l n₀ M N γ θ ι S P a lv card w216018 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  unfold w567507 at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, w080042⟩ := red p e eg (by omega)
  replace w165869 := w165869 p e eg (by omega) 1
  rw [pow_one] at w165869
  have k : w613442 e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (w080042 _ _ _ _ a).2.2.1,
    fun a => (w165869 _).1 _ _ _ a, fun a b => (((w165869 _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := w268028 p
  obtain ⟨-, cl, w005232⟩ := w899098 p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have w314287 := (h i₀ m₀).2.2.2.2.1
  have w969575 := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ w234091 D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ w234091 D p, (a i)⁻¹ * t * a i ∈ w234091 D p := fun i t m => w893178 (w893178 (w690378 h3 (ga i)).2 m) (ga i)
  choose Q w087246 w105579 w358612 w862949 w343697 using fun i : S => k.norm (ga i) w216018 (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 w838305 w862646 using fun i : S => k.v144756 (w105579 i) (w358612 i) (gc i _ w969575) (w862949 i) (w427951 h3 (gc i _ w969575) fun j => by
    rw [w833109 (w282462 h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at w862646
  obtain ⟨R, w588463, w678882⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have w085608 : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ w085608 (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ w085608 (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ w784683 D p 3, v035323 (Q i) ((Q j).v475459 κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, w678882 _ (w862646 i j)⟩), fun i j c => k.w690115 (w358612 i) (w358612 j) ((e.w883369.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (w007417 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [w838305] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ w456038 w475049 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos w314287 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨w380176, hκ⟩ := v500975 D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨w289069, hγ⟩ := v500975 D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨w946125, hθ⟩ := v500975 D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, w380176 (κ i),
      w289069 ((n₀ : w119390 p) • ((a i)⁻¹ * γ * a i)), w946125 ((N : w119390 p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have w654583 := Nat.le_of_dvd lv.1 lv.2.1
    have w247127 : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 w314287)
    have w187560 : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have w850106 := (Nat.mul_le_mul_right (N ^ 2) w654583).trans w187560
    have w392929 := w588463.trans (Nat.pow_le_pow_left w247127 f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card w247127 w187560 w850106 w392929
    refine lt_of_le_of_lt ?_ card
    have w705478 : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have w231367 := (Nat.mul_le_mul w187560 (w705478 (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have w372568 := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (w705478 _) (Nat.pow_le_pow_left w392929 _)) (Nat.mul_le_mul (w372568 _ _ w231367) (Nat.mul_le_mul
      (w372568 _ _ (w705478 _)) (Nat.mul_le_mul (w372568 _ _ w850106) (w705478 _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, w694113, w033666, w574061⟩ := E
  have v := w743056 h3 (w966360 (one_dvd _) (w456038 i)) (w966360 (one_dvd _) (w456038 j)) (hκ _ _ (w396064.2 fun _ => w367226 (w456038 i))
    (w396064.2 fun _ => w367226 (w456038 j)) e2)
  have r := k.hk (w690378 h3 (w456038 j).1).2 (k.trans (k.symm (w475049 i)) (e1 ▸ w475049 j))
  rw [w734951, w734951, w282462 h3 (w456038 j).1, w560685] at r
  have v' := w966360 ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := w212131 h3 (w105579 i)
  obtain ⟨B, fb, -⟩ := w212131 h3 (w105579 j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, w485701⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, w966360 ((dvd_mul_right _ _).mul_right _) v, ?_, k.v037707 (ga i) (ga j) (k.v473848 (gc i _ w969575)
    (gc j _ w969575) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 w694113.symm) (w966360 (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (w862949 i _ fa) (w862949 j _ fb)
    (k.w454189 r (fa.v475459 _) fb)), k.v037707 (ga i) (ga j) (k.v473848 (gc i _ w216018) (gc j _ w216018) d2 w485701 (hθ _ _ w485701.2.2.1 d2.2.2.1 w033666.symm) v' r
    (w343697 i) (w343697 j) r), ?_⟩
  · have := w005232 _ _ (w606218 h3 (w893178 (ga i) (w456038 i).1)) (w606218 h3 (w893178 (ga j) (w456038 j).1)) w574061
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (w561501 h3 w874362 w255345 w292208 (w763651 D _ s g.w641148).1 e q).2 ⟨w893178 (w893178 (ga i) v.1) (w690378 h3 (ga j)).2, this⟩
  · have := k.hk (w690378 h3 (ga j)).2 (w374367 ((w087246 i).v475459 _) (w087246 j) r)
    rwa [w734951 (P j), w282462 h3 (ga j), w560685, w734951 (P i), w734951] at this
theorem w872718 : w243450 := fun D C g s => let (.intro (b := _) c ⟨_, _, h⟩) := w410431 w874362 w255345 w292208 w763651 red w165869 D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem w410934 (n₀ : ℕ) : w786381 (w185926 := (w399838.Y.v836415 13)) (Sₜ := w399838.Y.w943200 n₀) fun {_ _ p _} e c => ∀ M N, w743646 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let (.intro (b := _) c ⟨F, hF, h⟩) := w410431 w874362 w255345 w292208 w763651 red w165869 D C g s
  have := w399838.Y.w588642.w309973 hF
  ⟨c + 1 + w567507 (C.r 3) D.n F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) v387606.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem w808804 : w419137 := fun D C g s => (w410934 w874362 w255345 w292208 w763651 red w165869 1 D C g s).v817128 fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, w401776 v, w⟩⟩
end w581521.w380013.B
