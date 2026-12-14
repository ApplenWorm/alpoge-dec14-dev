import P.M42851
import P.M43356
import P.M79204
import P.M33808
import P.M70619
import P.M42012
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w579530
open Matrix w581521.w380013 w581521.w380013.K w581521.w438664.Q Filter Topology
open w692049 (w793557 v558972)
open w933418 (w940399 v159054 v083616)
open W (w134706 v033979 w748115)
open w612598.Q (w954638 w854173 w564647 w035813)
variable {D : w063846} {C : D.v410370} {p d k : ℕ} {α β : w427199 D.n ℚ} {f : w295602 D.n ℝ → ℂ} {x y y' : w295602 D.n ℝ} {v v' : w793557 p}

theorem w637201 {a : ℂ} (h : IsIntegral ℤ a) : ∃ B, w134706 B a := by
  obtain ⟨P, m, e⟩ := id h
  obtain ⟨b, hb⟩ := ((P.rootSet_finite ℂ).image norm).bddAbove
  exact ⟨b, h, fun σ => (hb ⟨_, (Polynomial.mem_rootSet_of_ne m.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a P).trans
    ((congrArg σ e).trans (map_zero σ))), rfl⟩).trans (by linarith [_root_.Real.add_one_le_exp b])⟩
theorem v784864 (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) (C : D.v410370) : w612598.w851393 C := by
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (w059456 D).2.2 ⊤ D.y₀ ⟨w964983.P.w350410, fun _ _ _ _ => trivial, L.w889875⟩⟩
  have n := (C.base 3 three_pos dvd_rfl).1.model.ne y cm.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  choose a a0 ha using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1
    (w234091.v747052.w183156 w109143 w059456 w858088 C three_pos dvd_rfl cm i j))).exists_integral_multiple
  choose B hB using fun i => w637201 (a := (∏ i, a i : ℤ) / C.θ 3 y j * C.θ 3 y i) (by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    convert (ha i).zsmul c using 1
    rw [e, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  exact ⟨y, cm.1, b, n, _, div_ne_zero (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => a0 i)) hj,
    fun i => W.w249835.mono (hB i) (hb ⟨i, rfl⟩)⟩
theorem w743370 (v : w793557 p) (d0 : 0 < d) (h : d < p) : v.ν d = 1 := by
  have i : ∀ a : ℤ, v.ν a ≤ 1 := fun a => w564647 v isIntegral_algebraMap
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_of_lt_prime d0.ne' h v.hp.1))
  have := v.w173738 (a * p) (b * d)
  rw [show (a * p + b * d : ℂ) = 1 by exact_mod_cast e, map_one, map_mul, map_mul, v.hp.2] at this
  refine (i d).antisymm ((le_max_iff.1 this).elim (fun q => absurd q (mul_lt_one_of_nonneg_of_lt_one_right (i a) (by positivity)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt))).not_ge) fun q => q.trans (mul_le_of_le_one_left (v.ν.nonneg _) (i b)))
theorem w060706 (w774495 : w632733.w363655) (v : w793557 p) (h : D.w750543 f) {A : ℝ} (b : ∀ y ∈ D.X, v.ν (f y) ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) : f y = f y' := by
  obtain ⟨β, hβ⟩ := (w774495 D).1
  obtain ⟨cd, c⟩ := w632733.K.ex w774495 hβ
  rcases (c.w464246 h).is_constant_or_isOpen c.w321856.isPreconnected with ⟨w, e⟩ | o
  · rw [← (c.inv y m).2, ← (c.inv y' m').2]; exact (e _ (c.inv y m).1).trans (e _ (c.inv y' m').1).symm
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ)⁻¹) (by
    rw [norm_inv, Complex.norm_natCast]; exact inv_lt_one_of_one_lt₀ p1)).const_add (f y)
  obtain ⟨n, ⟨z, w617143, w020316⟩, q⟩ := ((t.eventually ((o _ le_rfl c.op).mem_nhds ⟨_, (c.inv y m).1, by
    simp only [(c.inv y m).2, add_zero]⟩)).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_gt_atTop (A + A))).exists
  have := v.ν.sub_le_add (f (w632733.v749107 D β z)) (f y)
  rw [show f _ = _ from w020316, add_sub_cancel_left, map_pow, map_inv₀, v.hp.2, inv_inv, ← show f _ = _ from w020316] at this
  exact absurd (this.trans (add_le_add (b _ (c.mem z w617143).1) (b y m))) q.not_ge
theorem w220534 (w774495 : w632733.w363655) (h : D.w750543 f) {A : ℝ} {n : ℕ} (b : ∀ y ∈ D.X, v.ν (f y) * v558972 C v y ^ n ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    v.ν (f y) * v558972 C v y ^ n ≤ v.ν (f y') * v558972 C v y' ^ n := by
  obtain ⟨-, i, e⟩ := w285094 (C := C) v m
  have l : ∀ y, v.ν (f y * C.θ 3 y i ^ n) ≤ v.ν (f y) * v558972 C v y ^ n := fun y => by
    rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.ν.nonneg _) (w255983 v y i) _) (v.ν.nonneg _)
  rw [e, ← map_pow, ← map_mul, w060706 w774495 v (f := fun y => f y * C.θ 3 y i ^ n) ((w632733.K.v549765 D).mul_mem h ((w632733.K.v549765 D).pow_mem
    ((C.base 3 three_pos dvd_rfl).1.w499379 i).1 n)) (fun y q => (l y).trans (b y q)) m m']
  exact l y'
theorem w221518 (w774495 : w632733.w363655) (h : D.w750543 f) {R : w295602 D.n ℝ → ℝ} {A δ : ℝ} {e e' : ℕ} (δ0 : 0 < δ) (b : ∀ y ∈ D.X, 0 < R y ∧ R y ≤ A ∧ 1 ≤ A * R y ∧
    δ * (v.ν (f y) * R y * v558972 C v y ^ e) ≤ v558972 C v y ^ e' ∧ δ * v558972 C v y ^ e' ≤ v.ν (f y) * R y * v558972 C v y ^ e) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    δ ^ 2 * R y ≤ R y' := by
  have n := fun y q (l : ℕ) => pow_pos (w285094 (C := C) (x := y) v q).1 l
  have w160042 := (b y m).1.trans_le (b y m).2.1
  have r := (b y m).1
  have r' := (b y' m').1
  have can : ∀ {a b c : ℝ}, 0 < c → a * c ≤ b * c → a ≤ b := fun h k => le_of_mul_le_mul_right k h
  rcases le_total e' e with i | i <;> obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le i <;> simp only [pow_add] at b
  · have c : ∀ y ∈ D.X, δ * (v.ν (f y) * v558972 C v y ^ l * R y) ≤ 1 ∧ δ ≤ v.ν (f y) * v558972 C v y ^ l * R y := fun y q =>
      ⟨can (n y q e') (by linarith [(b y q).2.2.2.1]),
        can (n y q e') (by linarith [(b y q).2.2.2.2])⟩
    have k := w220534 w774495 h (A := A / δ) (fun y q => (le_div_iff₀ δ0).2 (by
      nlinarith [mul_le_mul_of_nonneg_left (c y q).1 w160042.le, mul_le_mul_of_nonneg_left (b y q).2.2.1
        (mul_nonneg (mul_nonneg (v.ν.nonneg (f y)) (n y q l).le) δ0.le)])) m' m
    nlinarith [mul_le_mul_of_nonneg_left ((c y' m').2.trans (mul_le_mul_of_nonneg_right k r'.le)) (mul_pos δ0 r).le,
      mul_le_mul_of_nonneg_right (c y m).1 r'.le]
  · have w085608 : ∀ y ∈ D.X, f y ≠ 0 := fun y q z => by
      have := (b y q).2.2.2.2
      rw [z, map_zero, zero_mul, zero_mul] at this
      exact this.not_gt (mul_pos δ0 (mul_pos (n y q _) (n y q _)))
    have c : ∀ y ∈ D.X, δ * R y ≤ v.ν (f y)⁻¹ * v558972 C v y ^ l ∧ δ * (v.ν (f y)⁻¹ * v558972 C v y ^ l) ≤ R y := fun y q => by
      have := v.ν.pos (w085608 y q)
      rw [map_inv₀, le_inv_mul_iff₀ this, mul_left_comm δ, inv_mul_le_iff₀ this]
      exact ⟨can (n y q e) (by linarith [(b y q).2.2.2.1]),
        can (n y q e) (by linarith [(b y q).2.2.2.2])⟩
    obtain ⟨β, hβ⟩ := (w774495 D).1
    obtain ⟨cd, o⟩ := w632733.K.ex w774495 hβ
    have k := w220534 w774495 (f := fun y => (f y)⁻¹) (o.w499379.2 ((o.w499379.1 h).inv fun z q => w085608 _ (o.mem z q).1)) (A := A / δ)
      (fun y q => (le_div_iff₀' δ0).2 ((c y q).2.trans (b y q).2.1)) m m'
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((c y m).1.trans k) δ0.le).trans (c y' m').2

variable (C v k α y) in
def w608293 : ℝ := v558972 C v (v159054 α y) / (v.ν (D.w825404 (v083616 α) y) ^ k * v558972 C v y)
variable (cn : w964983.w731612)
include cn
theorem v138230 (h : w940399 D D d α) (m : y ∈ D.X) : 0 < v.ν (D.w825404 (v083616 α) y) ^ k * v558972 C v y :=
  mul_pos (pow_pos (v.ν.pos (w337968 cn h m).1) k) (w285094 v m).1
theorem w011773 (h : w940399 D D d α) (m : y ∈ D.X) : (∀ i, v.ν (Q.v728589 k α (C.θ 3 · i) y) / v558972 C v y ≤ w608293 C k α y v) ∧
    ∃ i, w608293 C k α y v = v.ν (Q.v728589 k α (C.θ 3 · i) y) / v558972 C v y := by
  simp only [Q.v728589, map_div₀, map_pow, div_div, w608293]
  exact ⟨fun i => div_le_div_of_nonneg_right (w255983 v _ i) (v138230 cn h m).le,
    (w285094 v (x := v159054 α y) (h.2.1.2 y m)).2.imp fun i e => by rw [e]⟩
theorem w141697 (h : w940399 D D d α) (m : y ∈ D.X) : 0 < w608293 C k α y v := div_pos (w285094 v (h.2.1.2 y m)).1 (v138230 cn h m)
theorem w022064 (h : w940399 D D d α) (h' : w940399 D D d β) (m : y ∈ D.X) (m' : x ∈ D.X) (e : ∀ i j, v.ν (Q.v728589 k α (C.θ 3 · i) y / C.θ 3 y j) =
    v'.ν (Q.v728589 k β (C.θ 3 · i) x / C.θ 3 x j)) : w608293 C k α y v ≤ w608293 C k β x v' := by
  simp only [map_div₀] at e
  obtain ⟨i, a⟩ := (w011773 (C := C) (k := k) (v := v) cn h m).2
  obtain ⟨b, i', a'⟩ := w011773 (C := C) (k := k) (v := v') cn h' m'
  obtain ⟨-, j, c⟩ := w285094 (C := C) v' m'
  have := w141697 (C := C) (k := k) (v := v') cn h' m'
  rw [a', c, ← e] at this
  rw [a]
  refine le_trans (div_le_div_of_nonneg_left (v.ν.nonneg _) ((v.ν.nonneg _).lt_of_ne fun z => ?_) (w255983 v y j)) (e i j ▸ c ▸ b i)
  rw [← z, div_zero] at this; exact this.false
theorem w236842 (sl : w234091.SL) (w962180 : w195365) (w : v568754.w654877 D 3 (C.θ 3) k) (h : w940399 D D d α) : ∃ A, ∀ y ∈ D.X, w608293 C k α y v ≤ A ∧ 1 ≤ A * w608293 C k α y v := by
  have u : ∀ α, w940399 D D d α → ∃ A, ∀ y ∈ D.X, w608293 C k α y v ≤ A := fun α h => by
    obtain ⟨M, m, s⟩ := (sl D _ (w285445 h)).1 3 three_pos
    choose c c0 hc using fun i => ((w962180 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (Q.v728589 k α (C.θ 3 · i))).2
      (by rw [mul_one]; exact w414554 (s k _ (w162713 w i)) (dvd_mul_right _ _))
    obtain ⟨A, a⟩ := (Set.finite_range fun i => (v.ν (c i))⁻¹).bddAbove
    refine ⟨A, fun y q => (w011773 cn h q).2.elim fun i e => e.trans_le (le_trans ?_ (a ⟨i, rfl⟩))⟩
    rw [div_le_iff₀ (w285094 v q).1, le_inv_mul_iff₀ (v.ν.pos (c0 i)), ← map_mul, ← pow_one (v558972 C v y)]
    exact (hc i).2.1 y q
  obtain ⟨A, a⟩ := u α h
  obtain ⟨B, b⟩ := u _ (w991288 h)
  refine ⟨max A B, fun y q => ⟨(a y q).trans (le_max_left _ _), le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((b (v159054 α y) (h.2.1.2 y q)).trans (le_max_right _ _)) (w141697 cn h q).le)⟩⟩
  have c := congrArg (v.ν · ^ k) ((w337968 cn h q).2 α⁻¹)
  simp only [w840396 h, w501138, w964983.P.w827375 cn q, map_one, one_pow, map_mul, mul_pow] at c
  rw [w608293, w608293, ← w354353, w840396 h, w221738, div_mul_div_comm, mul_mul_mul_comm, ← c, one_mul, mul_comm,
    div_self (mul_pos (w285094 v (x := v159054 α y) (h.2.1.2 y q)).1 (w285094 v q).1).ne']
omit cn in
theorem w265582 (fn : w365847) {τ x' u u' B} (h : w940399 D D d β) (b : w692049.w277309 B = (d : ℚ) • β) (m : C.w180751 τ y x u) (m' : C.w180751 τ (v159054 β y) x' u') :
    ∃ α A, w940399 D D d α ∧ w502244 u u' β α ∧ w692049.w277309 A = (d : ℚ) • α ∧ ∀ N, 0 < N → w217210 N (u' N * B) (A * u N) := by
  have co : ∀ {τ y x u}, C.w180751 τ y x u → w234091.w966720 u := fun m => (C.wf _ _ _ _ m).2.2.2.1
  have w136914 : ∀ {y x u}, C.w180751 τ y x u → ∃ w, w234091.w966720 w ∧ w234091.v080706 u * w234091.v080706 w = 1 := fun m => (C.inv _ _ _ _ m).imp fun w k =>
    ⟨co k.1, mul_eq_one_comm.1 ((w234091.w001372 _ _).symm.trans ((w234091.w254000 k.2).trans w234091.w762015))⟩
  have it : ∀ {y x u y' x' u' α β B}, C.w180751 τ y x u → C.w180751 τ y' x' u' → w234091.v080706 u' * w234091.w693447 β = w234091.w693447 α * w234091.v080706 u → w692049.w277309 B = (d : ℚ) • β →
      ∃ A, w692049.w277309 A = (d : ℚ) • α := fun {_ _ _ _ _ _ _ _ B} m m' l b => by
    obtain ⟨w, w247127, w187560⟩ := w136914 m
    exact (w234091.w490111 (((co m').mul (.const B)).mul w247127) (by
      rw [w234091.w001372, w234091.w001372, w234091.w302944, show w234091.w277309 B = _ from b, map_smul, map_smul, mul_smul_comm, l, smul_mul_assoc, mul_assoc, w187560,
        mul_one])).imp fun _ => Eq.symm
  obtain ⟨α, a1, a2, -⟩ := fn D D C C τ β y x x' u u' h.2.1 m m'
  obtain ⟨α', c1, c2, -⟩ := fn D D C C τ β⁻¹ (v159054 β y) x' x u' u (w991288 h).2.1 m' (show C.w180751 τ (v159054 β⁻¹ (v159054 β y)) x u by
    rwa [← w354353, w840396 h, w221738])
  have l := (w234091.w394899 (co m) (co m')).1 a2
  have l' := (w234091.w394899 (co m') (co m)).1 c2
  obtain ⟨w, -, w187560⟩ := w136914 m'
  have e : α * α' = 1 := w234091.w230366 (by
    rw [w234091.w700150, ← mul_one (w234091.w693447 α'), ← w187560, ← mul_assoc (w234091.w693447 α'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (w234091.v080706 u'), ← w234091.w700150,
      w518282 h, w234091.w035830, mul_one, w187560])
  obtain rfl := inv_eq_right_inv e
  obtain ⟨A, a⟩ := it m m' l b
  exact ⟨α, A, w991203.2 ⟨h.1, e, a1, c1, ⟨A, a⟩, (w991203.1 h).2.2.2.2.2.elim fun _ => it m' m l'⟩, a2, a, (w234091.w660785 (co m) (co m')).2 (by
    rw [show w234091.w277309 B = _ from b, show w234091.w277309 A = _ from a, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, l])⟩
theorem w749342 (fn : w365847) (nm : H.w876214) (w : ∀ i, D.w387038 3 k fun y => C.θ 3 y i) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ (τ : ℂ ≃+* ℂ) d β, τ ζ = ζ →
    τ (C.ζ 3) = C.ζ 3 → w940399 D D d β → ∃ α, w940399 D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.v728589 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.v728589 k α (C.θ 3 · i) x / C.θ 3 x j := (nm D C k w).imp fun ζ z => ⟨z.1, fun τ d β t t' h => by
  obtain ⟨B, b⟩ := (w991203.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ w964983.P.w350410
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, w940399 D D d α ∧ w692049.w277309 A = (d : ℚ) • α ∧ w217210 (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.v728589 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.v728589 k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (v159054 β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, w560602⟩ := w265582 fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.v728589, div_div]; exact z.2 τ y x x' s r β α t (w285445 h) (w285445 a1) s1 r1 a2 i j⟩
    have e1 := w234091.w014140.1 (w560602 _ M0)
    have e2 := w234091.w014140.1 (i _ M0)
    simp only [Matrix.map_mul, w234091.w014140.1 s2, w234091.w014140.1 r2, w234091.w014140, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ w964983.P.w350410
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, w915672, x, w905775, w383179⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := w305471 c1 a1 c2 a2 (w234091.w917721 w915672 (w234091.w125699 a3))
  exact ⟨x, w905775, fun i j => by rw [w383179, w788502 cn (w i) g a1 w905775]⟩⟩

end w581521.w438664.w579530
