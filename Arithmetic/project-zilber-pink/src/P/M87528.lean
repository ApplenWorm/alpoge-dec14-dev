import P.M17148
import P.M95820

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix w063846 K
open w692049 (v080436 w277309)
open w933418 (w940399 v159054 v083616)
open w810138 (w478944)
variable {D : w063846} {p d M N m : ℕ} {a b k t t' κ γ η : w427199 D.n (w119390 p)} {q : w661628 p}

theorem v506644 (h : m ≠ 0) : ∀ x : w119390 p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : w661628 p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : w119390 p) (q : w661628 p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : w661628 p => w252948 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, w223984⟩ : ∃ y : w119390 p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : w661628 p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : w661628 p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, w223984 q⟩ : ℤ_[q.1.1]) (w252948 q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (w223984 q)).trans_eq (w951349 hl ⟨q.1, c⟩).symm]
theorem w966360 (h : M ∣ N) (u : k ∈ w784683 D p N) : k ∈ w784683 D p M := ⟨u.1, w206640.2 fun q => (w206640.1 u.2.1 q).mono (w631263 q h), u.2.2⟩
theorem w833109 (h : a * a⁻¹ = 1) (j : ℕ) : (a⁻¹ * γ * a) ^ j = a⁻¹ * γ ^ j * a := (map_pow (w391106 (mul_eq_one_comm.1 h) h) γ j).symm
theorem w401776 (h : w541669 1 (a⁻¹ * γ * a)) (j : ℕ) : w541669 1 (a⁻¹ * γ ^ j * a) := by
  obtain ⟨o, u, h1, h2⟩ := h
  rw [← w833109 (mul_nonsing_inv _ (isUnit_of_mul_isUnit_right (det_mul (a⁻¹ * γ) a ▸ (isUnit_iff_isUnit_det _).1 u))), w541669,
    ← Matrix.inv_pow']
  simp only [Nat.cast_one, one_smul, w396064] at h1 h2 ⊢
  exact ⟨o, u.pow j, fun q => (h1 q).pow j, fun q => (h2 q).pow j⟩

variable [Fact p.Prime]
variable (D p) in
theorem v500975 (h : m ≠ 0) : ∃ cl : w427199 D.n (w119390 p) → w427199 D.n (ZMod m), ∀ a b, w929197 1 a 0 → w929197 1 b 0 → cl a = cl b → w929197 m a b := by
  choose! z hz using v506644 (p := p) h
  have k : ∀ a : w427199 D.n (w119390 p), w929197 1 a 0 → w929197 m (w342685 p (w277309 (a.map z))) a := fun a u i j q =>
    (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz _ (fun q => w396064.1 u q i j) q)
  exact ⟨fun a => (a.map z).map Int.cast, fun a b u v e => w206640.2 fun q => ((w206640.1 (k a u) q).symm.trans (w206640.1 (w818611 v387606
    fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j).symm) q)).trans (w206640.1 (k b v) q)⟩
theorem w700203 (h : k ∈ w784683 D p M) (j : ℕ) : k ^ j ∈ w784683 D p M := by
  induction j with
  | zero => rw [pow_zero]; exact w932978
  | succ j ih => rw [pow_succ]; exact w459576 ih h

variable {C : D.v410370} {e : w579524 D C p} {P Q T P' Q' : w300491 e}
def w376013 (P Q : w300491 e) : Prop := ∃ d α, Nat.Coprime d p ∧ w940399 D D d α ∧ Q.y = v159054 α P.y ∧ Q.a = w342685 p α * P.a
theorem eq' (h : Eq P Q) : w376013 P Q := let ⟨d, c, α, a, b, f, _⟩ := h; ⟨d, α, c, a, b, f⟩
theorem w331859 (h : Q.y = P.y) (h' : Q.a = P.a) : w376013 P Q :=
  ⟨1, 1, Nat.coprime_one_left p, w150567, h.trans (w221738 _).symm, by rw [w410623, one_mul, h']⟩
theorem w376013.symm (h : w376013 P Q) : w376013 Q P := let ⟨d, _, c, a, b, f⟩ := h
  ⟨d, _, c, w991288 a, by rw [b, ← w354353, w840396 a, w221738], by rw [f, ← mul_assoc, w753809 a, one_mul]⟩
theorem w376013.trans (h : w376013 P Q) (h' : w376013 Q T) : w376013 P T := let ⟨_, _, c, a, b, f⟩ := h; let ⟨_, _, c', a', b', f'⟩ := h'
  ⟨_, _, c'.mul_left c, w138600 a' a, by rw [b', b, w354353], by rw [f', f, w439922, mul_assoc]⟩
theorem w376013.v475459 (h : w376013 P Q) (η) : w376013 (P.v475459 η) (Q.v475459 η) := let ⟨d, α, c, a, b, f⟩ := h
  ⟨d, α, c, a, b, (congrArg (· * η) f).trans (mul_assoc _ _ _)⟩
theorem w376013.eq (h : w376013 P Q) : ∃ E, Eq P ⟨Q.y, Q.a, E⟩ := let ⟨d, α, c, a, b, f⟩ := h
  ⟨P.E * v083616 α⁻¹, d, c, α, a, b, f, by rw [Matrix.mul_assoc, ← w728465, w840396 a, w501138, Matrix.mul_one]⟩
theorem w376013.v014755 (h : w376013 P Q) (o : P.v364617) : Q.v364617 := let ⟨_, _, _, a, b, f⟩ := h
  ⟨by rw [b]; exact e.w236842 _ _ _ a o.1, by rw [f]; exact w893178 (w803180 a) o.2⟩
theorem w096155 {δ : w473129 D.n} (g : δ ∈ D.w499190 3) (h : Q.y = v089970 δ P.y) (h' : Q.a = w342685 p (w430843 δ) * P.a) : w376013 P Q :=
  ⟨1, _, Nat.coprime_one_left p, w316940 g, h.trans (w149260 _ _).symm, h'⟩
theorem w374367 (h : w376013 P P') (h' : w376013 Q Q') (r : v035323 P' Q') : v035323 P Q :=
  let ⟨_, _, a, b, c⟩ := r; let ⟨_, a'⟩ := (h.trans (eq' a)).eq; let ⟨_, b'⟩ := (h'.trans (eq' b)).eq
  ⟨_, _, a', b', c⟩
theorem w506316 (r : v035323 P Q) : P.v364617 := by
  obtain ⟨P', Q', a, -, c, h⟩ := r
  obtain ⟨δ, g, ⟨i, s, -⟩, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  exact ((eq' a).trans (w096155 (Q := ⟨_, _, P.E⟩) g rfl rfl)).symm.v014755 ⟨⟨i, s⟩, w893178 (w803180 (w316940 g)) c.1⟩
theorem w295621 (o : P.v364617) : P.y ∈ D.X := let ⟨_, c⟩ := o.1; c.1
theorem w734951 (P : w300491 e) (a b) : (P.v475459 a).v475459 b = P.v475459 (a * b) := congrArg (w300491.mk P.y · P.E) (mul_assoc _ _ _)
theorem w560685 (P : w300491 e) : P.v475459 1 = P := congrArg (w300491.mk P.y · P.E) (mul_one _)
theorem v455516 {κ : Type} {x x' : κ → ℂ} (h : w478944 x x') (j i) : x' j / x' i = x j / x i :=
  let ⟨_, z, e⟩ := h; e ▸ mul_div_mul_left _ _ z
theorem w594717 {δ δ' : w473129 D.n} (g : δ ∈ D.w499190 3) (g' : δ' ∈ D.w499190 3) {y y'} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (h : w933418.w467740 e.w C 3 0 (v089970 δ y) (v089970 δ' y')) : w933418.w467740 e.w C 3 0 y y' := by
  have k : ∀ δ ∈ D.w499190 3, ∀ y ∈ D.X, ∀ i, w933418.w151962 e.w C i (v089970 δ y) → w933418.w151962 e.w C i y ∧
      ∀ j, C.θ 3 (v089970 δ y) j / C.θ 3 (v089970 δ y) i = C.θ 3 y j / C.θ 3 y i := fun δ g y m i ⟨a, b, c, f⟩ => by
    have r := fun j => v455516 (((C.base 3 three_pos dvd_rfl).1.sep y m _ a).2 ⟨δ, g, rfl⟩) j i
    simp only [r] at c f
    exact ⟨⟨m, fun z => one_ne_zero ((div_self b).symm.trans ((r i).trans (by rw [z, zero_div]))), c, f⟩, r⟩
  obtain ⟨i, a, b, c⟩ := (e.w883369.red _ _).1 h
  simp only [(k δ g y m i a).2, (k δ' g' y' m' i b).2] at c
  exact (e.w883369.red _ _).2 ⟨i, (k δ g y m i a).1, (k δ' g' y' m' i b).1, c⟩
def w196953 (P P' : w300491 e) : Prop := ∃ u u', C.w180751 e.v.σ P.y P'.y u ∧ w977758 u u' ∧ P'.a = u' * P.a
theorem w196953.v475459 (h : w196953 P P') (η) : w196953 (P.v475459 η) (P'.v475459 η) := let ⟨u, u', a, b, c⟩ := h
  ⟨u, u', a, b, (congrArg (· * η) c).trans (mul_assoc _ _ _)⟩
theorem w007417 {V : ValuationSubring ℂ} (x y : V) : IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
omit [Fact p.Prime] in
theorem w630673 (e : Loc p) (x : e.w.V) (j : ℕ) : ∃ m : (e.v.σ ^ j) x ∈ e.w.V,
    IsLocalRing.residue _ (⟨_, m⟩ : e.w.V) = IsLocalRing.residue _ x ^ p ^ j := by
  induction j with
  | zero => exact ⟨x.2, (pow_one _).symm⟩
  | succ j ih =>
    obtain ⟨m, h⟩ := ih
    rw [pow_succ', pow_succ p, pow_mul, ← h, ← map_pow]
    exact ⟨(e.w285451 _).2 ((e.v.fr _).1.trans_le ((e.w285451 _).1 m)), (w007417 _ _).2 (w007366 e _ m)⟩

variable (h3 : 3 < p)
include h3
theorem w743056 (u : a ∈ w784683 D p 1) (v : b ∈ w784683 D p 1) (h : w929197 m a b) : a * b⁻¹ ∈ w784683 D p m :=
  have w := w459576 u (w520097 h3 v)
  ⟨w.1, w206640.2 fun q => by
    rw [← w282462 h3 v.1, ← sub_mul, ← mul_one ‖_‖]; exact (w206640.1 h q).mul (w396064.1 v.2.2 q) (norm_nonneg _) one_pos.le, w.2.2⟩
theorem w425841 (u : t ∈ w234091 D p) (u' : t' ∈ w234091 D p) (h : w541669 N t) (h' : w541669 N t') (c : w929197 (3 * N ^ 2) ((N : w119390 p) • t) ((N : w119390 p) • t'))
    (v : κ ∈ w784683 D p (3 * N ^ 2)) : t * κ * t'⁻¹ ∈ w784683 D p 3 := by
  have k : ∀ t t' κ : w427199 D.n (w119390 p), t' ∈ w234091 D p → w541669 N t → w541669 N t' → κ ∈ w784683 D p (3 * N ^ 2) → ∀ q : w661628 p,
      w153377 q ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖ ((N : w119390 p) • t - (N : w119390 p) • t') → w153377 q ‖((3 : ℕ) : ℚ_[q.1.1])‖ (t * κ * t'⁻¹ - 1) := by
    intro t t' κ u' h h' v q c
    have o := w252948 q h.1
    have c' : w153377 q (‖(N : ℚ_[q.1.1])‖⁻¹ * ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖) (t - t') := fun i j => by
      rw [le_inv_mul_iff₀ o, ← norm_mul]
      rw [← smul_sub] at c
      exact c i j
    have := ((((w039603 h.1).1 h.2.2.1 q).mul (w206640.1 v.2.1 q) (by positivity) (norm_nonneg _)).add c').mul
      ((w039603 h.1).1 h'.2.2.2 q) (by positivity) (by positivity)
    rw [mul_sub, mul_one, sub_add_sub_cancel, sub_mul, w282462 h3 u'] at this
    exact this.mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp))
  refine ⟨w893178 (w893178 u v.1) (w690378 h3 u').2, w206640.2 fun q => k _ _ _ u' h h' v q (w206640.1 c q), w396064.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (w282462 h3 u'), ← mul_assoc]
  exact (k _ _ _ u h' h (w520097 h3 v) q (w206640.1 c q).symm).w471698 (w968726 q 3) w701782
theorem w427951 (g : γ ∈ w234091 D p) (h : ∀ j, w541669 N (γ ^ j)) : γ ^ ((3 * N ^ 2) ^ (D.n * D.n)).factorial ∈ w784683 D p 3 := by
  haveI : NeZero (3 * N ^ 2) := ⟨(mul_pos three_pos (pow_pos (h 0).1 2)).ne'⟩
  obtain ⟨cl, hc⟩ := v500975 D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, n, c⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin ((3 * N ^ 2) ^ (D.n * D.n) + 1) =>
    cl ((N : w119390 p) • γ ^ i.1)) (by simp [Matrix, pow_mul])
  generalize (3 * N ^ 2) ^ (D.n * D.n) = K at i j n c
  wlog l : j < i generalizing i j
  · exact this j i n.symm c.symm (n.lt_or_gt.resolve_right l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.2))
  have := w425841 h3 (w905408 g _) (w905408 g _) (h _) (h _) (hc _ _ (h _).2.2.1 (h _).2.2.1 c) w932978
  rw [mul_one, ← pow_sub_mul_pow γ (le_of_lt l : j.1 ≤ i.1), mul_assoc, w282462 h3 (w905408 g _), mul_one] at this
  rw [hs, pow_mul]
  exact w700203 this s
theorem w436711 (h : w376013 P Q) (u : P.a ∈ w784683 D p 3) (v : Q.a ∈ w784683 D p 3) : ∃ δ ∈ D.w499190 3, Q.y = v089970 δ P.y := by
  obtain ⟨d, α, c, a, b, f⟩ := h
  have := w459576 v (w520097 h3 u)
  rw [f, mul_assoc, w282462 h3 u.1, mul_one] at this
  obtain ⟨δ, g, rfl⟩ := w728312 a c three_pos (w915672 h3) this
  exact ⟨δ, g, b.trans (w149260 _ _)⟩
theorem w843294 (r : v035323 P Q) (u : P.a ∈ w784683 D p 3) (v : Q.a ∈ w784683 D p 3) (m : Q.y ∈ D.X) : w933418.w467740 e.w C 3 0 P.y Q.y := by
  have o := w295621 (w506316 r)
  obtain ⟨P', Q', a, b, c, h⟩ := r
  have := w459576 (w558873 h3 (k := Q'.a * P'.a⁻¹) fun M m l => (h M m l).imp fun δ g => ⟨g.1, w206640.2 fun q => by
    have := ((w206640.1 g.2.2 q).mono (w631263 q (dvd_mul_left M 3))).mul (w396064.1 c.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, mul_assoc, w282462 h3 c.1, mul_one] at this⟩) c
  rw [mul_assoc, w994853 h3 c.1, mul_one] at this
  obtain ⟨δ, g, s, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨δ₁, g₁, e₁⟩ := w436711 h3 (eq' a) u c
  obtain ⟨δ₂, g₂, e₂⟩ := w436711 h3 (eq' b) v this
  rw [e₁, e₂, ← w149260, ← w149260 δ₁, ← w354353, ← w697218, w149260] at s
  exact w594717 (mul_mem g g₁) g₂ o m s
theorem w212131 (o : P.v364617) : ∃ P', w196953 P P' ∧ (P.a ∈ w784683 D p 3 → P'.a ∈ w784683 D p 3) ∧ w478944 (fun i => e.v.σ (C.θ 3 P.y i)) (C.θ 3 P'.y) :=
  let ⟨y, u, m, c⟩ := w403020 e (w295621 o); let ⟨u', a, b⟩ := w231073 h3 e m
  ⟨⟨y, u' * P.a, P.E⟩, ⟨u, u', m, b, rfl⟩, w459576 a, c⟩
theorem w382825 (h : w196953 P P') (h' : w196953 P Q') : w376013 P' Q' := by
  obtain ⟨u, u', a, b, c⟩ := h
  obtain ⟨v, v', a', b', c'⟩ := h'
  obtain ⟨δ, g, e1, e2⟩ := (w234091.v674970 D (w234091.w964141 C) _ _ _ _ a).2.1 1 (one_mem _) _ v (by
    rw [← w149260, show w430843 (1 : w473129 D.n) = 1 from L.w533388, w221738]; exact a')
  refine w096155 g e1 (c'.trans (by
    rw [c, ← mul_assoc]
    refine congrArg (· * _) (w773678 v387606 h3 fun M l => w206640.2 fun q => ?_)
    have := w206640.1 (w818611 v387606 (e2 M l.1)) q
    rw [Units.val_one, mul_one, w418333, w439922] at this
    exact ((w206640.1 (b' M l.1 l.2.2) q).symm.trans this).trans ((w238908 (norm_nonneg _)).w040872 (w206640.1 (b M l.1 l.2.2) q)
      (norm_nonneg _) (w688415 _) b.int)))

end w581521.w380013.B
