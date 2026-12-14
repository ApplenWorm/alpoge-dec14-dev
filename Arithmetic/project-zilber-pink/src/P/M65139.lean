import P.M87528

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix w063846 K
open w692049 (v080436 w277309)
open w933418 (w940399 v159054 v083616)
open w810138 (w478944)
variable {D : w063846} {p N : ℕ} {a b t t' κ γ : w427199 D.n (w119390 p)} [Fact p.Prime] {C : D.v410370}

structure w613442 (e : w579524 D C p) : Prop where
  h3 : 3 < p
  refl : ∀ {P : w300491 e}, P.v364617 → v035323 P P
  pt : ∀ {P : w300491 e}, P.v364617 → ∃ E c x, w588642 (⟨P.y, P.a, E⟩ : w300491 e) c x 1
  free : ∀ {P : w300491 e}, P.v364617 → ∀ k ∈ w784683 D p 3, v035323 P (P.v475459 k) → k = 1
  symm : ∀ {P Q : w300491 e}, v035323 P Q → v035323 Q P
  trans : ∀ {P Q T : w300491 e}, v035323 P Q → v035323 Q T → v035323 P T
  hk : ∀ {P Q : w300491 e} {η}, η ∈ w234091 D p → v035323 P Q → v035323 (P.v475459 η) (Q.v475459 η)
  w305471 : ∀ {P : w300491 e} {c x h}, w588642 P c x h → ∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h', ∃ Q, v035323 P Q ∧ w588642 Q c x' h'
  w391106 : ∀ {P : w300491 e} {c x h}, w588642 P c x h → ∃ P', w773707 e.v.σ P P'
  w608582 : ∀ {P P' Q Q' : w300491 e}, w773707 e.v.σ P P' → w773707 e.v.σ Q Q' → v035323 P Q → v035323 P' Q'
variable {e : w579524 D C p} {P Q P' Q' : w300491 e}
def w851296 (P : w300491 e) (γ : w427199 D.n (w119390 p)) : Prop := ∀ P', w196953 P P' → v035323 P' (P.v475459 γ)
theorem w785338 : w376013 P P := w331859 rfl rfl
namespace w613442
variable (k : w613442 e)
include k

theorem w454189 (r : v035323 P Q) (h : w196953 P P') (h' : w196953 Q Q') : v035323 P' Q' := by
  have l : ∀ P P' : w300491 e, P.v364617 → w196953 P P' → ∃ P₀ P₁, w376013 P₀ P ∧ w773707 e.v.σ P₀ P₁ ∧ w376013 P' P₁ := fun P P' o h => by
    obtain ⟨E, c, x, a⟩ := k.pt o
    obtain ⟨P₁, c⟩ := k.w391106 a
    obtain ⟨_, _, _, _, -, -, -, y, u, u', E', m, l, q⟩ := id c
    exact ⟨⟨P.y, P.a, E⟩, _, w331859 rfl rfl, c, (w382825 k.h3 h (Q' := ⟨y, u' * P.a, E'⟩) ⟨u, u', m, l, rfl⟩).trans (eq' q)⟩
  obtain ⟨_, _, a1, a2, a3⟩ := l _ _ (w506316 r) h
  obtain ⟨_, _, w747348, w583709, w462446⟩ := l _ _ (w506316 (k.symm r)) h'
  exact w374367 a3 w462446 (k.w608582 a2 w583709 (w374367 a1 w747348 r))

theorem w690115 (u : P.a ∈ w784683 D p 3) (v : Q.a ∈ w784683 D p 3) (s : w933418.w467740 e.w C 3 0 P.y Q.y) : ∃ κ ∈ w784683 D p 3, v035323 P (Q.v475459 κ) := by
  have o : w933418.w605271 e.w C P.y := s.imp fun _ h => h.1
  obtain ⟨c, m, x, E, on⟩ : ∃ c ∈ e.𝒜 3, ∃ x E, c.w662836 x P.y E := e.w369873.cover 1 _ (Nat.coprime_one_left p) o
  obtain ⟨x', ⟨E', w937026⟩, d⟩ := ((c.w739387 x _ E on _).1 s).exists
  obtain ⟨Q₁, r, -, -, Q₂, w087246, w105579, E₀, w358612, -⟩ := k.w305471 (P := ⟨P.y, P.a, E⟩) (h := 1) ⟨m, ⟨o, u.1⟩, ⟨P.y, P.a, E⟩,
    ⟨1, Nat.coprime_one_left p, 1, w150567, (w221738 _).symm, by rw [w410623, one_mul], by rw [w501138, Matrix.mul_one]⟩, u, E, on,
    (Matrix.one_mul E).symm⟩ x' (fun f => (w043705 e.toLoc _).2 ((Valuation.map_sub_swap _ _ _).trans_lt (d f))) 1
  obtain ⟨δ, g, e1, -⟩ := ((c.fr x' _ E' w937026).2.2 _ _).1 w358612
  have w := w459576 (w558873 k.h3 (w859955 g)) v
  refine ⟨_, w459576 (w520097 k.h3 w) w105579, w374367 (P' := ⟨P.y, P.a, E⟩) (w331859 rfl rfl) ((w096155 (P := Q.v475459 _) g e1 ?_).trans (eq' w087246).symm) r⟩
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← mul_assoc, w282462 k.h3 w.1, one_mul]

theorem v480059 (o : P.v364617) (u : P.a ∈ w784683 D p 3) (g : γ ∈ w234091 D p) (z : w851296 P γ) (j : ℕ) : ∃ Q : w300491 e, Q.a ∈ w784683 D p 3 ∧
    v035323 Q (P.v475459 (γ ^ j)) ∧ w478944 (fun i => (e.v.σ ^ j) (C.θ 3 P.y i)) (C.θ 3 Q.y) := by
  induction j with
  | zero => exact ⟨P, u, by rw [pow_zero, w560685]; exact k.refl o, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ j ih =>
    obtain ⟨Q, a, b, s, s0, c⟩ := ih
    obtain ⟨P', f, -⟩ := w212131 k.h3 o
    obtain ⟨Q', f', a', s', s1, c'⟩ := w212131 k.h3 (w506316 b)
    refine ⟨Q', a' a, ?_, s' * e.v.σ s, mul_ne_zero s1 ((map_ne_zero _).2 s0), funext fun i => ?_⟩
    · rw [pow_succ', ← w734951]
      exact k.trans (k.w454189 b f' (f.v475459 _)) (k.hk (w905408 g j) (z _ f))
    · rw [c', c, pow_succ']
      exact (congrArg (s' * ·) (map_mul e.v.σ _ _)).trans (mul_assoc _ _ _).symm

theorem v144756 (o : P.v364617) (u : P.a ∈ w784683 D p 3) (g : γ ∈ w234091 D p) (z : w851296 P γ) {f : ℕ} (g' : γ ^ f ∈ w784683 D p 3) :
    ∃ (i : _) (x : _ → e.w.V), w933418.w151962 e.w C i P.y ∧ ∀ j, (x j : ℂ) = C.θ 3 P.y j / C.θ 3 P.y i ∧
      IsLocalRing.residue _ (x j) ^ p ^ f = IsLocalRing.residue _ (x j) := by
  obtain ⟨Q, a, b, c⟩ := k.v480059 o u g z f
  obtain ⟨i, -, ch, h⟩ := (e.w883369.red _ _).1 (w843294 k.h3 b a (w459576 u g') (w295621 o :))
  refine ⟨i, fun j => ⟨_, ch.2.2.1 j⟩, ch, fun j => ⟨rfl, ?_⟩⟩
  obtain ⟨m, r⟩ := w630673 e.toLoc ⟨_, ch.2.2.1 j⟩ f
  have := h j
  rw [v455516 c, ← map_div₀] at this
  exact r.symm.trans ((w007417 _ _).2 this)

theorem v473848 (u : t ∈ w234091 D p) (u' : t' ∈ w234091 D p) (h : w541669 N t) (h' : w541669 N t')
    (c : w929197 (3 * N ^ 2) ((N : w119390 p) • t') ((N : w119390 p) • t)) (v : κ ∈ w784683 D p (3 * N ^ 2)) (r : v035323 (P.v475459 κ) Q)
    (a : v035323 P' (P.v475459 t)) (b : v035323 Q' (Q.v475459 t')) (r' : v035323 (P'.v475459 κ) Q') : t * κ = κ * t' := by
  have g := w893178 u v.1
  have := k.hk (w690378 k.h3 g).2 (k.trans (k.trans (k.trans (k.symm (k.hk v.1 a)) r') b) (k.symm (k.hk u' r)))
  rw [w734951, w734951, w734951, w734951, ← mul_assoc, w282462 k.h3 g, w560685] at this
  have := k.free (w506316 this) _ (by
    rw [Matrix.mul_inv_rev, ← mul_assoc t']
    exact w459576 (w966360 (dvd_mul_right _ _) v) (w425841 k.h3 u' u h' h c (w520097 k.h3 v))) this
  rw [← one_mul (t * κ), ← this, mul_assoc, mul_assoc, w994853 k.h3 g, mul_one]

theorem v037707 (u : a ∈ w234091 D p) (v : b ∈ w234091 D p) (h : a⁻¹ * t * a * κ = κ * (b⁻¹ * t * b)) : a * κ * b⁻¹ * t = t * (a * κ * b⁻¹) := by
  linear_combination (norm := noncomm_ring) w282462 k.h3 u * t * a * κ * b⁻¹ - a * h * b⁻¹ - a * κ * b⁻¹ * t * w282462 k.h3 v

theorem norm (g : a ∈ w234091 D p) (g' : t ∈ w234091 D p) (z : w146112 P γ) (r : v035323 P (P.v475459 t)) : ∃ Q : w300491 e, w376013 (P.v475459 a) Q ∧ Q.v364617 ∧
    Q.a ∈ w784683 D p 3 ∧ w851296 Q (a⁻¹ * γ * a) ∧ v035323 Q (Q.v475459 (a⁻¹ * t * a)) := by
  have o : (P.v475459 a).v364617 := ⟨(w506316 r).1, w893178 (w506316 r).2 g⟩
  obtain ⟨E, _, _, -, -, Q, q, u, -⟩ := k.pt o
  replace q : w376013 (P.v475459 a) Q := (eq' q :)
  have s : ∀ x, (P.v475459 x).v475459 a = (P.v475459 a).v475459 (a⁻¹ * x * a) := fun x => by
    rw [w734951, w734951, ← mul_assoc, ← mul_assoc, w282462 k.h3 g, one_mul]
  obtain ⟨-, y, v, v', E', m, l, z⟩ := z
  replace z := k.hk g z
  replace r := k.hk g r
  rw [s] at z r
  exact ⟨Q, q, q.v014755 o, u, fun _ f => k.trans (k.w454189 (w374367 q.symm w785338 (k.refl o)) f (w196953.v475459 (P' := ⟨y, v' * P.a, E'⟩)
    ⟨v, v', m, l, rfl⟩ a)) (w374367 w785338 (q.symm.v475459 _) z), w374367 q.symm (q.symm.v475459 _) r⟩
end w613442

variable (e) in
def w743646 (n₀ M N B : ℕ) : Prop := ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → w300491 e) (a : ι → w427199 D.n (w119390 p)),
  v080436 p M → B < s.card → θ ∈ w234091 D p → (∀ i ∈ s, w146112 (P i) γ ∧ v035323 (P i) ((P i).v475459 θ) ∧ a i ∈ w234091 D p ∧
    (∀ k, w541669 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ w541669 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ w784683 D p M,
    let η := a i * κ * (a j)⁻¹
    η ∈ e.w611110 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ v035323 ((P i).v475459 η) (P j)
variable (w874362 : w476069.w334230) (w255345 : w753542) (w292208 : w983227) (w763651 : w937554) (red : w883958) (w165869 : w874511)
include w874362 w255345 w292208 w763651 red w165869
theorem w058918 (D : w063846) (C : D.v410370) (g : w837581 D C) (s : Top.w976102 D) : ∃ (c : ℕ) (F : ℕ → ℕ), ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D C p),
    e.tow837581 = g → c < p → ∀ n₀ M N, w743646 e n₀ M N ((M * N * p) ^ F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, w165869⟩ := w165869 D C g s
  obtain ⟨N₀, -, w899098⟩ := v498322 w255345 w292208 g
  refine ⟨c₁ + c₂ + 3, fun n₀ => C.r 3 + ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial * C.r 3 + ((2 + n₀ ^ 2) * D.n * D.n +
    (3 * n₀ ^ 2 * D.n * D.n + (2 * D.n * D.n + N₀))), fun p _ e eg l n₀ M N γ θ ι S P a lv card w216018 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  beta_reduce at card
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
    exact (w430926 h3 w874362 w255345 w292208 (w763651 D _ s g.w641148).1 e q).2 ⟨w893178 (w893178 (ga i) v.1) (w690378 h3 (ga j)).2, this⟩
  · have := k.hk (w690378 h3 (ga j)).2 (w374367 ((w087246 i).v475459 _) (w087246 j) r)
    rwa [w734951 (P j), w282462 h3 (ga j), w560685, w734951 (P i), w734951] at this

theorem w821662 : w068951 := fun D C g s => let ⟨c, _, h⟩ := w058918 w874362 w255345 w292208 w763651 red w165869 D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem w710001 (n₀ : ℕ) : w632955 fun {_ _ p _} e c => ∀ M N, w743646 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let ⟨c, F, h⟩ := w058918 w874362 w255345 w292208 w763651 red w165869 D C g s
  ⟨c + 1 + F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) v387606.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem w546767 : w102268 := fun D C g s => (w710001 w874362 w255345 w292208 w763651 red w165869 1 D C g s).imp fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, w401776 v, w⟩⟩

end w581521.w380013.B
