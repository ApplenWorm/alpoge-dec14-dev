import P.M16527

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F}
  {u θ η : Fin 4 → F} {B : Set F} {T : (F → F) → (F → F) → Set F} {C : w280684 D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
omit [IsAlgClosed K] [CharZero F] in
theorem w166840.v269580 {w236842 : C.V → Prop} {A : w927134 C → Prop} (R : w166840 C w236842 A) (f : (F → F) → F) {Y : Γ} (w279962 : Y ≠ 0)
    (hY : w875373 Y = 0) (hT : ∀ e, f (v231836 C e) ∈ w193074 C e) (hC : ∀ x, ¬ w236842 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).w579066 (f ((C.S x).δ d)) →
      (C.S x).w579066 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).w579066 (f ((C.S x).δ d)))
    (hB : ∀ e : w927134 C, w236842 e.1 → A e → W C e (f (v231836 C e)) < Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e (f (v231836 C e)))) (e : w927134 C) (h : A e) :
    W C e (f (v231836 C e)) < Y := by
  have k := R.le f w279962 hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => w692547 _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).w756910 ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace w752523
variable (h : w752523 E u θ η C t) (hz : ∀ x m, v364617 u m (C.S x).w579066 → (C.S x).w579066 (w174216 (v324100 m u) * w065886 E (v324100 m u) (v324100 m θ) ^ 4) ≤ t ^ 12)
include h
omit [IsAlgClosed K] in
theorem w748634 (x : C.V) : (C.S x).w579066 4 < t := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.v356603 h.v379739
include hz
omit [IsAlgClosed K] in
theorem w701200 {x : C.V} (a : v364617 u m (C.S x).w579066) {y : F} (p : w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).w579066 y) :
    (C.S x).w579066 (y ^ 7 * w065886 E (v324100 m u) (v324100 m θ)) ≤ (C.S x).w579066 8 := by
  have k := hz x m a
  rw [map_mul, w174216, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.w507285, ← map_mul, ← h.w504903 x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).w579066 (by ring)).trans_le k).trans_eq (congrArg (C.S x).w579066 (by norm_num))
omit [IsAlgClosed K] in
theorem v156606 {x : C.V} (a : v364617 u m (C.S x).w579066) {y : F} (p : w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).w579066 y) (d d' : (C.S x).Dir) :
    (C.S x).w579066 (w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d') 1 - w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).w579066 (v387176 (v324100 m u) 0 * (w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d') - w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)) ^ 4) < t ^ 4 ∧
    (y = 1 → (C.S x).w579066 (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d') - w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)) < t) ∧
    (C.S x).w579066 (w153466 E (v324100 m u) ((C.S x).δ d') - w153466 E (v324100 m u) ((C.S x).δ d)) ≤ t * max 1 ((C.S x).w579066 (w215611 E (v324100 m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := w046581 (C.S x) d d'
  obtain ⟨a1, a2, a3, w560602⟩ := p.shift (h.w701200 hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / ι c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 w560602
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.w748634 x), w560602⟩
  rw [map_mul, p.w507285, ← map_mul, show (28 : ℕ) = 7 * 4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.w748634 x)) zero_le' four_ne_zero
theorem w488140 {e : w927134 C} (a : v364617 u m (W C e)) : W C e (w902096 E (v324100 m u)) = 1 ∧ W C e (w215611 E (v324100 m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.v749107 a.up
  have a1 := h.v546566 e (by decide) p.p1
  have a3 := h.v546566 (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).w579066 (by simp only [w603763, w215611]; ring)).trans_le
    ((C.S e.1).w579066.map_sub_le p.p2 p.p1))
  have k : W C e (-(w215611 E (v324100 m u) 1 3 * w215611 E (v324100 m u) 2 3 * (w215611 E (v324100 m u) 2 3 - w215611 E (v324100 m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.v546566 e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [w215611, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((w871275 _ _ w291038 ((p.w229605 (h.w701200 hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem v863990 {e : w927134 C} {v : Valuation F Γ} {z f : F} {n : ℕ} (c : w895075 E u θ η C m e v z n) (hf : f ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e))
    {Y : Γ} (w279962 : Y ≠ 0) (hY : w875373 Y = 0) (a : W C e f = Y) : v f = 1 :=
  w827733 c.pl (fun z => w279962 (by rw [← a, z, map_zero])) ((c.tm _ (h.w165933 e m hf)).1.symm.trans ((congrArg w875373 a).trans hY))
theorem w543504 {e : w927134 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : w895075 E u θ η C m e v z n) (a : v364617 u m (W C e)) :
    v231836 C e (v387176 (v324100 m u) 0) / v387176 (v324100 m u) 0 ∈ v.valuationSubring ∧ v (v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) ^ 4) ≤ 1 ∧
      (n ≠ 0 → v (v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) ^ 4) = 1 → n = 8) := by
  have x0 : v231836 C e (v387176 (v324100 m u) 0) / v387176 (v324100 m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (w893465 v (c.reg.tow063846.w586492 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := w377413 (c.hd (v413562 E (v324100 m u)))
  obtain ⟨b, w747348, b', w583709, e1⟩ := c.reg.w281531 (fun z => by simpa [z] using (h.w488140 hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)) c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (neg_mem c.reg.v153280.2.1) w747348 w583709
    (by rwa [c.reg.tow063846.w330596]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem w944199 {x : C.V} (a : w492574 u (C.S x)) (m : Fin 4) : w613122 E (C.S x) (v324100 m u) (v324100 m θ) (v324100 m η) (C.q x) := by
  have b := h.tow102596.v482476 a
  have g : ∀ i, v387176 (v324100 m u) i = -u (v324100 m id i) / u (v324100 m id 3) := fun i => by rw [v387176, w875444 u m i, w875444 u m 3]
  refine ⟨h.w023841 b m, h.w701200 hz (b.v014755 m) (h.w023841 b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (v324100 m id i) (v324100 m id 3), fun i => k (v324100 m id i) (v324100 m id 3), fun d i => by
      rw [w875444 θ m i, w875444 θ m 3, w875444 η m i, w875444 η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide)),
      h.hH x b d _ _ _ (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.w130284 (v324100 m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.w130284 (v324100 m id 3)
    exact ⟨c1 - c2, by rw [w875444 θ m i, w875444 θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k : ∀ m i : Fin 4, v324100 m id (v324100 m id i) = i := by decide
    exact ⟨v324100 m id i, v324100 m id j, by rw [w875444 u m (v324100 m id i), w875444 u m (v324100 m id j), k, k]; exact c⟩
theorem w077243 (hw : ∀ e m, w943200 u m (W C e) → W C e (w174216 (v324100 m u) * w065886 E (v324100 m u) (v324100 m θ) ^ 4) ≤ t ^ 12) : False := by
  have N := h.tow102596
  haveI := C.finite
  have d0 := fun x => (N.v680926 x).some
  obtain ⟨x0, w252789, top⟩ := Set.exists_max_image {x | w492574 u (C.S x)}
    (fun x => max t ((C.S x).w579066 (w829584 E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).w579066 (w829584 E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have w393421 : t ≤ Y := hY ▸ le_max_left _ _
  have w279962 := h.v356603.trans_le w393421
  obtain ⟨y, hy⟩ : ∃ y : K, (C.S x0).w579066 (ι y) = Y := by
    rcases max_choice t ((C.S x0).w579066 (w829584 E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have w448801 : w875373 Y = 0 := by rw [← hy, (C.S x0).w342915]
  have w312091 : w875373 (Y ^ 4) = 0 := by rw [← hy, ← map_pow, (C.S x0).w342915]
  have la : ∀ x, w492574 u (C.S x) → ∀ d m,
      (C.S x).w579066 (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).w579066 (w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).w579066 (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).w579066 (w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.w944199 hz a 0
    have w747348 : (C.S x).w579066 (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ d)) < t :=
      (v.pt.w665164 v.hz (w963354 _ d) m).trans_lt (h.w748634 x)
    have w583709 : (C.S x).w579066 (w829584 E u θ η ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.v156606 hz ((N.v482476 a).v014755 0) v.pt (d0 x) d).2.2.1 rfl
    have w462446 := ((C.S x).w579066.map_add_lt w747348 w583709).trans_le w393421
    rw [sub_add_sub_cancel] at w462446
    have w810668 := (C.S x).w579066.map_add_le w462446.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at w810668
    obtain ⟨w623347, w355749⟩ := (h.w944199 hz a m).w141433 d ((h.two x).trans_le w393421) w810668
    have w331617 := (C.S x).w579066.map_add_lt w355749 w462446
    rw [sub_add_sub_cancel] at w331617
    exact ⟨w462446, w331617, w810668, w623347⟩
  have w365380 : ∀ {A : w927134 C → Prop} (m : Fin 4), w166840 C (fun x => w492574 u (C.S x)) A → (∀ e, A e → v364617 u m (W C e)) →
      ∀ e, A e → W C e (w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) 1) ≤ Y := fun m R o => R.le (fun δ => w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) δ 1) w279962.ne' w448801
    (fun e => h.w165933 e m (by simp [w344057])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.v749107 (o _ a).up
      exact ((h.v156606 hz (o _ a).up p d d').1.trans w393421).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.w165933 e m (by simp [w344057])) (fun R r _ g => r.v153280.2.2 g) fun v z n c =>
      c.reg.v153280.2.2 (w786551 (h.v863990 c (by simp [w344057]) one_ne_zero w291038 (h.w488140 hz (o e a)).1))
  have w258383 := N.w015892.le (fun δ => w829584 E (v324100 0 u) (v324100 0 θ) (v324100 0 η) δ) w279962.ne' w448801 (fun e => h.w165933 e 0 (by simp [w344057]))
    (fun x _ d d' a b => (((h.v156606 hz (a.v014755 0).up (h.w023841 (fun i => w836759 _ d (a i)) 0) d d').2.2.1 rfl).trans_le w393421).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.v014755 0) (h.w165933 e 0 (by simp [w344057]))
      (fun R r g _ => (r.v456095 g).2.2.2.1) fun v z n c => (c.reg.v456095 (h.w868735 c a)).2.2.2.1
  have w234395 : ∀ m x, ¬ w492574 u (C.S x) → ∀ d d', w943200 u m (W C ⟨x, d⟩) →
      Y ^ 4 ≤ (C.S x).w579066 (v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) ^ 4) → (C.S x).w579066 (v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d') ^ 4 -
        v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) ^ 4) < (C.S x).w579066 (v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) ^ 4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.v749107 (N.w597550 _ m a).up
    exact w748425 _ (((h.v156606 hz (N.w597550 _ m a).up p d d').2.1.trans_le (pow_le_pow_left' w393421 4)).trans_le b)
  have w962793 := fun m => (N.w258930 m).le (fun δ => v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) δ ^ 4) (pow_pos w279962 4).ne' w312091
    (fun e => h.w165933 e m (by simp [w344057])) (fun x a d d' b c => w234395 m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).w579066.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.v482476 a).w586492 h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.w597550 e m a) (h.w165933 e m (by simp [w344057]))
      (fun R r g _ => (r.v456095 g).2.2.2.2.1 fun z => by simpa [z] using (h.w488140 hz (N.w597550 e m a)).1)
      fun v z n c => (h.w543504 hz c (N.w597550 e m a)).2.1
  obtain ⟨e0, m, s0, w450000⟩ : ∃ (e : w927134 C) (m : Fin 4), w943200 u m (W C e) ∧ W C e (v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) ^ 4) = Y ^ 4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = w829584 E u θ η ((C.S x0).δ (d0 x0)) * ι y⁻¹ := ⟨_, rfl⟩
    have sc : ∀ (w : Valuation F Γ) x, w (ι y) = Y → w (x * ι y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have w961203 := fun d => (w044847 (C.S x0) d y).trans hy
    have L1 : (C.S x0).w579066 L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ w279962, hY]; exact le_max_right _ _
    have w962180 : ∀ {X}, (C.S x0).w579066 (X - w829584 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w579066 (X * ι y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ w279962]
    have w647341 := N.v482476 w252789
    have w395157 : ∀ j, (C.S x0).w579066 (v387176 u j) = 1 := (v241572 (h.w023841 w647341 0)).1
    have val : ∀ d m {X}, v364617 u m ((C.S x0).w d) → (C.S x0).w579066 L = 1 →
        (C.S x0).w579066 (X - w829584 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (v387176 u 0 * v387176 u 1 * v387176 u 2 * L ^ 4) =
          (C.S x0).w d (v387176 (v324100 m u) 0 * X ^ 4) / Y ^ 4 * (C.S x0).w d (v387176 u (v324100 m id 3)) ^ 4 := fun d m X a b c => by
      rw [w486191 h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.v321794 h.ne (i := 1) (by decide),
        a.v321794 h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← w305471 _ d ((w962180 c).trans_eq b.symm), sc _ _ (w961203 d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have w942729 : (C.S x0).w579066 L < 1 → (C.S x0).w579066 (v387176 u 0 * v387176 u 1 * v387176 u 2 * L ^ 4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, w395157, w395157, w395157, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v : w613122 E (C.S x0) u θ η (C.q x0) := h.w944199 hz w252789 0
    obtain ⟨d, i, w747348, w583709, w462446⟩ := v.exit ((C.w928708 x0).imp fun _ a => ⟨a.1, a.2.1, fun g w586492 b d =>
        ⟨(a.2.2 g w586492 b d).1, (a.2.2 g w586492 b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).w579066 _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ w279962, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq w279962.ne', div_eq_one_iff_eq w279962.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => w962180 (la x0 w252789 d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [v387176, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (w893465 _ (h.ne 3)).ne'] at this
        have un : w265173 u (W C ⟨x0, d⟩) := fun i => w312799.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (w871275 _ d w291038 c).le) fun c => ?_, ?_⟩
        · rw [← w305471 _ d ((w962180 (la x0 w252789 d 0).1).trans_eq c.symm), sc _ _ (w961203 d), div_le_one₀ w279962]; exact w258383 _ un
        · rw [sc _ _ (w961203 d), div_le_one₀ w279962]; exact w365380 0 N.w015892 (fun _ z => z.v014755 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (v895175.w101069 _ d ((w942729 c).trans_eq (by rw [map_pow, w395157, one_pow]))).le⟩
        rcases w806379 ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.v014755 0) c (la x0 w252789 d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos w279962 4), map_mul, a.w586492 h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (w258383 ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.w597550 ⟨x0, d⟩ m a) c (la x0 w252789 d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos w279962 4)).2 (w962793 m ⟨x0, d⟩ a)))⟩
    rw [v387176, map_div₀, Valuation.map_neg, div_lt_one₀ (w893465 _ (h.ne 3))] at w747348
    have a : w943200 u i (W C ⟨x0, d⟩) := w747348.trans_le (w046069 _ _ _)
    rw [val d i (N.w597550 _ i a) (L1.lt_or_eq.resolve_left fun c => w462446.not_gt (w871275 _ d w291038 (w942729 c)))
      (la x0 w252789 d i).2.1] at w462446
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (w962793 i _ a) ((one_le_div₀ (pow_pos w279962 4)).1
      (w462446.trans (mul_le_of_le_one_right' (pow_le_one' (w583709 _) 4))))⟩
  have R := (N.w258930 m).top (fun δ => v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) δ ^ 4) w312091 (fun e => h.w165933 e m (by simp [w344057])) (w234395 m) (w962793 m)
  have w533896 : ∀ {e v z n}, w895075 E u θ η C m e v z n → w943200 u m (W C e) ∧ W C e (v387176 (v324100 m u) 0 * w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) ^ 4) = Y ^ 4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.w543504 hz c (N.w597550 _ m a.1)).2.2 n0
    (h.v863990 c (by simp [w344057]) (pow_pos w279962 4).ne' w312091 a.2)
  have w586492 : ∀ e, w943200 u m (W C e) → W C e (v387176 (v324100 m u) 0) < 1 := fun e a => ((N.w597550 e m a).w586492 h.ne).2.2 a
  have w190416 := R.v269580 (fun _ => v387176 (v324100 m u) 0 * w215611 E (v324100 m u) 0 3 ^ 8) one_ne_zero w291038 (fun e => h.w165933 e m (by simp [w344057]))
    (fun _ _ _ _ _ a => w118672 (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.v546566 e (by decide) ((v241572 (h.w023841 (N.v482476 a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact w586492 e b.1)
    fun e a => h.fin (N.w597550 e m a.1) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.tow063846.w330596] using w055674 c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (one_mem _) (zero_mem _)
        ((w533896 c a).imp_right Eq.ge)
  have w144364 := R.v269580 (fun δ => v387176 (v324100 m u) 0 * w153466 E (v324100 m u) δ ^ 8) (pow_pos h.v356603 8).ne' (h.tod 8) (fun e => h.w165933 e m (by simp [w344057]))
    (fun x nb d d' a b => by
      have o := (N.w597550 _ m a.1).up
      obtain ⟨z, p⟩ := h.v749107 o
      refine w748425 _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.v156606 hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.v356603 8) ?_
      rcases max_choice 1 ((C.S x).w579066 (w215611 E (v324100 m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.w586492 h.ne).2.2 (N.w310522 nb a.1)
      · rw [← map_pow, ← map_mul]; exact w978236 _ d w291038 fun d' => w190416 ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.w944199 hz a m).w403562 e.2).trans_eq (h.w731930 e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.v356603 8) (w586492 e b.1)))
    fun e a => h.fin (N.w597550 e m a.1) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.2.2.2.2.2) fun v z n c => by
      have := w055674 c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.w543504 hz c (N.w597550 e m a.1)).1 (c.reg.all 1 (by decide)).1) ((w533896 c a).imp_right Eq.ge)
      rw [c.reg.tow063846.w330596] at this
      exact (congrArg v (by rw [w153466]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [w344057]) (v387176 (v324100 m u) 0) (by simp [w344057])
  have fin := R.le (fun _ => 1 / v387176 (v324100 m u) 0) one_ne_zero w291038 t1 (fun _ _ _ _ _ => w118672)
    (fun e a _ => by rw [map_div₀, (N.v482476 a).w586492 h.ne, map_one, div_one])
    (fun e a => h.fin (N.w597550 e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.w597550 e m a.1
      rcases w533896 c a with rfl | rfl
      · rw [map_div₀, w827733 c.pl (c.reg.tow063846.w586492 0) c.hm, map_one, div_one]
      refine ((v761359 c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.v863990 c (by simp [w344057]) one_ne_zero w291038 (h.w488140 hz o).1) (h.v863990 c (by simp [w344057]) one_ne_zero w291038 (h.w488140 hz o).2)
        (h.v863990 c (by simp [w344057]) (pow_pos w279962 4).ne' w312091 a.2) ((h.w731930 e).trans_lt h.v379739) (h.w488140 hz o).1 (h.w488140 hz o).2
        ((h.w731930 e).trans_le w393421) ?_ (w365380 m (N.w258930 m) (fun e => N.w597550 e m) e a.1) (by rw [h.w731930]; exact w144364 e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | w253539
        · rw [map_zero] at b ⊢; exact w893465 _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (w893465 _ w253539)])
          rwa [map_div₀, div_le_one₀ (w893465 _ w253539)] at this
      · have := hw e m a.1
        rw [map_mul, w174216, map_div₀, map_mul, map_pow, o.v321794 h.ne (i := 1) (by decide), o.v321794 h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.w731930]) e0 ⟨s0, w450000⟩
  rw [map_div₀, map_one, div_le_one₀ (w893465 _ ((h.dt.v324100 m).w586492 0))] at fin
  exact fin.not_gt (w586492 e0 s0)
omit hz in
theorem w222408 {e : w927134 C} {v : Valuation F Γ} (b : w222322 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v) (i : Fin 4) :
    v121985 v u i = 0 ∨ v121985 v u i = 8 := by
  by_cases a : w943200 u i (W C e)
  · obtain ⟨z, n, c⟩ := h.w644468 (h.w597550 e i a) b
    have := h.w789401.resolve_left (fun k => h.w077243 k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [v121985, w008118 h.ne (fun i j => (b.2.2.2.2 _ (h.w022064 e i j)).2) (le_antisymm (w046069 _ _ _) (not_lt.1 a)), sub_self]
end w752523

end w439130.w165290
