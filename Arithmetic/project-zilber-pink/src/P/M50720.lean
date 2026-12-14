import P.M22481
import P.M65830
import P.M18263

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w399838.w293061
open MvPolynomial w810138.w250134.w036596 w581521.H w581521.H.w933133
open w299695 hiding w172116
open w810138.w250134 hiding w497977 w482091 w311250 w013606

theorem w022526 {j X a : ℕ} (h : Le j X a) : Le (j + 5) X (w022064 a) :=
  (Le.pow (j := j + 3) ((h.add (Le.v458496 (a := 2) (by decide))).mono (by omega)) (Le.v458496 (a := 3) (by decide))).v558824 (by
    unfold w022064; nlinarith [Nat.zero_le a, Nat.zero_le (a * a)])
theorem v357555 {X a : ℕ} (hX : w299695.w524132 X) (h : Le 99 X a := by
    repeat' first
      | exact w299695.Le.v570375 le_rfl | exact w299695.Le.v570375 (by assumption) | exact w299695.Le.v458496 (by decide)
      | with_reducible apply w399838.w293061.w022526 | with_reducible apply w299695.Le.pow | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.add | with_reducible apply w299695.Le.v576702 | exact w299695.Le.v570375 (by omega)) : a ≤ E 1 X :=
  w938564 hX h
theorem w986238 : w849025 := fun j R _ h => (w716650 (lt_ack_right 5 R).le j).trans (ack_le_ack (Nat.le_succ 5) (h.trans
  ((w716650 (lt_ack_right 5 R).le 1).trans ((ack_succ_right_le_ack_succ_left 5 (R + 1)).trans (ack_mono_right 6 (lt_ack_right 6 R))))))
theorem w214441 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) k R
theorem w400815 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem w069654 {X : ℕ} (h : w299695.w524132 X) : 9 ≤ X := le_trans (by norm_num) h

def v921748 (j X : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j X c ∧ w086616 c f
namespace v921748
variable {j j' X a : ℕ} {f f' : ℕ → ℕ}
theorem const (a : ℕ) (h : a ≤ X := by omega) : v921748 0 X fun _ => a := ⟨a, .v570375 h, .const a⟩
theorem v011996 : v921748 0 X fun P => P := ⟨1, .v952775, .v011996⟩
theorem mul (h : v921748 j X f) (h' : v921748 j' X f') : v921748 (max j j' + 1) X fun P => f P * f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, (a.mono (le_max_left _ _)).add (c.mono (le_max_right _ _)), b.mul d⟩
theorem add (h : v921748 j X f) (h' : v921748 j' X f') : v921748 (max j j' + 1) X fun P => f P + f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, ((a.mono (le_max_left _ _)).max (c.mono (le_max_right _ _))).add .v952775, b.add d⟩
theorem pow (h : v921748 j X f) (n : ℕ) (l : n ≤ X := by omega) : v921748 (j + 1) X fun P => f P ^ n :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul (.v570375 l), b.pow n⟩
theorem w022064 (h : v921748 j X f) : v921748 (j + 2) X fun P => w036596.w022064 (f P) :=
  let ⟨_, a, b⟩ := h
  ⟨_, ((a.max (.v458496 (a := 2) (by decide))).add .v952775).mul (.v458496 (a := 3) (by decide)), fun P l => le_trans
    (by unfold w036596.w022064; nlinarith [Nat.zero_le (f P), Nat.zero_le (f P * f P)]) (((b.add (.const 2)).pow 3) P l)⟩
theorem ex (h : v921748 j X f) (hX : w299695.w524132 X) (l : j ≤ 99 := by decide) : ∀ P, 2 ≤ P → f P ≤ P ^ E 1 X := fun P p =>
  let ⟨_, a, b⟩ := h; (b P p).trans (Nat.pow_le_pow_right (by omega) (w938564 hX (a.mono l)))
end v921748

variable {σ τ K L : Type} [Field K] [Field L] {T : σ → L} {a b : L} {X Y : ℕ} {f : MvPolynomial σ ℤ}
theorem w595830 : w036596.v071449 (0 : MvPolynomial σ ℤ) Y := by simpa using w587355 (τ := σ) (Nat.zero_le _)
theorem w782455 : w036596.v071449 (1 : MvPolynomial σ ℤ) Y := by simpa using w587355 (τ := σ) (n := 1) Nat.one_le_two_pow
theorem w177536 {c : ℤ} (h : c.natAbs ≤ Y) : w036596.v071449 (C c : MvPolynomial σ ℤ) Y := (w418758.C c).mono (Nat.zero_le _) (by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h.trans Nat.lt_two_pow_self.le)
theorem w530893 {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, w036596.v071449 (f i) Y) (c : s.card ≤ 2 ^ X) :
    w036596.v071449 (∑ i ∈ s, f i) (X + Y) := fun t ρ u v => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i m => h i m t ρ u v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add 2, mul_assoc]
  exact mul_le_mul (w431789 c) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left _ _)) (by positivity))
    (by positivity) (by positivity)
theorem w791833 {ι : Type} {f : ι → MvPolynomial σ ℤ} (s : Finset ι) (h : ∀ i ∈ s, w036596.v071449 (f i) Y) :
    w036596.v071449 (∏ i ∈ s, f i) (s.card * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w782455 (σ := σ) (Y := 0)
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.card_insert_of_notMem m, Nat.succ_mul, add_comm]
    exact w234773 (h i (Finset.mem_insert_self _ _)) (ih fun j n => h j (Finset.mem_insert_of_mem n))
theorem w807417 (e : σ → τ) (h : w036596.v071449 f Y) : w036596.v071449 (rename e f) Y := fun t ρ u v => aeval_rename e t f ▸ h _ ρ u fun _ => v _
theorem w047662 {p q : Polynomial (MvPolynomial σ ℤ)} (h : w153745 p X) (h' : w153745 q Y) : w153745 (p * q) (2 * (X + Y)) := by
  have d := Polynomial.natDegree_mul_le.trans (add_le_add h.2.1 h'.2.1)
  refine ⟨h.1.mul h'.1, by omega, fun k => ?_⟩
  obtain l | l := lt_or_ge (X + Y) k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact w595830
  · rw [Polynomial.coeff_mul, two_mul]
    exact w530893 (fun i _ => w234773 (h.2.2 _) (h'.2.2 _)) (by
      rw [Finset.Nat.card_antidiagonal]; exact (Nat.succ_le_succ l).trans Nat.lt_two_pow_self)
theorem w943200.mono (h : w943200 T a X) (l : X ≤ Y) : w943200 T a Y := h.imp fun _ h => ⟨w259692 h.1 l, h.2⟩
theorem w943200.up (h : w943200 T a X) (k : ℕ) : w943200 T a (E k X) := h.mono (w633640 k X)
theorem w943200.v703851 (h : w943200 T a X) : a ∈ w455416 T := let ⟨p, u, e⟩ := h; w925199.2 ⟨p, u.1, e⟩
theorem w919289 (hX : w299695.w524132 X) (h : w036596.v071449 f X) : w943200 T (aeval T f) X := ⟨Polynomial.X - Polynomial.C f, ⟨Polynomial.monic_X_sub_C f,
  (Polynomial.natDegree_X_sub_C f).le.trans (by have := w069654 hX; omega), fun k => by
    rcases k with _ | _ | k
    · intro t ρ u v; simpa using h t ρ u v
    · simpa using w782455 (σ := σ) (Y := X)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using w595830 (σ := σ) (Y := X)⟩, by simp [w059768]⟩
theorem w275473 (hX : w299695.w524132 X) (i : σ) : w943200 T (T i) X := by
  simpa using w919289 (T := T) hX (w172116 (w913296 i) (by have := w069654 hX; omega))
theorem w574175 (hX : w299695.w524132 X) : w943200 T 0 X := by simpa using w919289 (T := T) hX w595830
theorem w994616 (hX : w299695.w524132 X) {n : ℕ} (h : n ≤ X) : w943200 T n X := by simpa using w919289 (T := T) hX (w177536 (c := n) h)
theorem w943200.w876644 {T' : τ → L} (h : w943200 T a X) (e : σ → τ) (r : ∀ i, T' (e i) = T i) : w943200 T' a X := by
  obtain ⟨p, u, z⟩ := h
  refine ⟨p.map (rename e).toRingHom, ⟨u.1.map _, Polynomial.natDegree_map_le.trans u.2.1, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]; exact w807417 e (u.2.2 k)
  · rw [Polynomial.eval₂_map, ← z]; congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w059768, r]
theorem lead (hX : w299695.w524132 X) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ X) (h : ∀ k, w036596.v071449 (q.coeff k) X)
    (e : q.eval₂ (w059768 T) a = 0) : w943200 T (w059768 T q.leadingCoeff * a) (E 1 X) := by
  obtain z | z := Nat.eq_zero_or_pos q.natDegree
  · rw [Polynomial.eq_C_of_natDegree_eq_zero z, Polynomial.eval₂_C] at e
    rw [Polynomial.leadingCoeff, z, e, zero_mul]; exact w574175 (hX.E 1)
  refine ⟨q.integralNormalization, ⟨Polynomial.monic_integralNormalization (Polynomial.ne_zero_of_natDegree_gt z),
    (Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_integralNormalization).le.trans (d.trans (w633640 1 X)), fun k => ?_⟩,
    by rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul z, e, mul_zero]⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  exacts [w782455, w172116 (w234773 (h k) (w585800 (h _) _)) (v357555 hX)]
theorem w025910 {p : Polynomial (MvPolynomial σ ℤ)} (h : w153745 p X) (T : σ → L) :
    ∃ R : Finset L, R.card ≤ X ∧ ∀ b, b ∈ R ↔ p.eval₂ (w059768 T) b = 0 := by
  classical
  exact ⟨(p.map (w059768 T)).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans h.2.1)), fun b => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.1.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]⟩
theorem w369871 (s : Finset L) (h : ∀ a ∈ s, w943200 T a X) : ∃ p, w153745 p (4 ^ s.card * X) ∧ ∀ a ∈ s, p.eval₂ (w059768 T) a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨Polynomial.monic_one, by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs; exacts [w782455, w595830]⟩, by simp⟩
  | insert a s m ih =>
    obtain ⟨p, u, e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, v, z⟩ := ih fun b n => h b (Finset.mem_insert_of_mem n)
    refine ⟨p * q, w259692 (w047662 u v) ?_, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [Polynomial.eval₂_mul, e, zero_mul],
      fun b n => by rw [Polynomial.eval₂_mul, z b n, mul_zero]⟩⟩
    rw [Finset.card_insert_of_notMem m, pow_succ]
    nlinarith [Nat.le_mul_of_pos_left X (pow_pos four_pos s.card)]

variable [Fintype σ] [CharZero K] [IsAlgClosed K] [CharZero L] [IsAlgClosed L]
theorem w188346 {x : σ → K} (hx : IsTranscendenceBasis ℚ x) (φ : w377109 x →+* L) {w : τ → K} (hw : ∀ i, w i ∈ w377109 x)
    {p : Polynomial (MvPolynomial τ ℤ)} (w097175 : p.Monic) (e : p.eval₂ (w059768 fun i => val φ (w i)) a = 0) :
    ∃ b ∈ w377109 x, p.eval₂ (w059768 w) b = 0 ∧ val φ b = a := by
  obtain ⟨b, h1, h2, h3⟩ := (w632775.v750528 σ K x hx L).2 φ (p.map (w059768 w)) a (w097175.map _) (w864645 _ hw p) (Eq.trans (by
    rw [w097175.natDegree_map, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; exact congrArg (· * _) (w921950 φ hw _)) e)
  exact ⟨b, h1, (Polynomial.eval_map _ _).symm.trans h2, h3⟩
theorem w145191 (hT : IsTranscendenceBasis ℚ T) (h : w134706 T a Y) (d : v957260 T a ≤ Y) : w943200 T a ((Y + 1) * Y) := by
  obtain ⟨p, w097175, n, e, c⟩ := v783589.v371353 σ L T hT a h.1
  exact ⟨p, ⟨w097175, n.le.trans (d.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), fun k => (c Y _ (w755410 _) h k).mono
    (Nat.mul_le_mul_right _ (by omega)) (by rw [← pow_succ', ← pow_mul]; exact v847862 (Nat.mul_le_mul_left _ d))⟩,
    by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
theorem w066701 : w033972 := by
  intro σ τ L _ _ _ _ _ T w a X ν hX c w095620 hν hw ⟨q, hq, e⟩
  replace hX : w299695.w524132 X := hX
  classical
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : σ → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := w444260 ℚ (Fintype.card σ)
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, _, by
      convert (isTranscendenceBasis_equiv (Fintype.equivFin σ)).2 hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (w632775.v750528 σ K x hx L).1 T
  choose p hp f670928 using hw
  choose u u1 w780697 w991243 using fun i => w188346 hx φ (w113124 x) (hp i).1 (a := ν * w i) (by rw [_root_.funext hφ]; exact f670928 i)
  have nu : ∀ i, (ν : K) * (u i / ν) = u i := fun i => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 w095620.ne')
  have w619114 : ∀ i, u i / ν ∈ w377109 x := fun i => w090558 w095620 (by rw [nu]; exact u1 i)
  obtain ⟨b, w747348, w583709, w462446⟩ := w188346 hx φ w619114 hq.1 (a := a) (by
    rwa [show (fun i => val φ (u i / ν)) = w from _root_.funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 w095620.ne') (by
      rw [← w991243 i, ← v009364 φ, ← v939105 φ (natCast_mem _ _) (w619114 i), nu])])
  have z := w061137 hx (w259692 hq (w196817 X)) w095620 ((hν.trans (w196817 X)).trans Nat.lt_two_pow_self.le) (fun i => by
    rw [nu]
    simpa using w061137 hx (hp i) one_pos Nat.one_le_two_pow (fun i => by
      simpa using (w810138.w250134.w357067.v910903 i).mono (show 1 ≤ X by omega) (w755410 X)) (w780697 i)) w583709
  choose S s1 s2 using fun i => w025910 (hp i) x
  obtain ⟨R, r1, r2⟩ := w059429 (T := x) (w := fun i => u i / ν) (W := (Finset.univ.biUnion S).image (· / ν)) (fun g i =>
    Finset.mem_image.2 ⟨g (u i), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (s2 i _).2 (by
      have := U.v768625 (g : K →+* K) (p := p i) (u := x) (a := u i)
      rwa [w780697, map_zero, show (fun i => (g : K →+* K) (x i)) = x from _root_.funext fun i => g.commutes ⟨_, w176578 x i⟩] at this)⟩,
      by simp⟩) hq
  have d := (w723964 hx (a := ν ^ w022064 X * b) (R := R.image (ν ^ w022064 X * ·)) fun g => Finset.mem_image.2 ⟨_, r2 g b w583709, by simp⟩).trans
    (Finset.card_image_le.trans (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans
      (Finset.card_biUnion_le_card_mul _ _ X fun i _ => s1 i)) _))))
  rw [Finset.card_univ] at d
  obtain ⟨P, p1, p2⟩ := (w145191 hx (w663026 z (Nat.le_add_right _ _)) (d.trans (Nat.le_add_left _ _))).mono (v357555 hX)
  have := w068517.w536944 φ (w113124 x) (w727165 z.1) p2
  rw [_root_.funext hφ, v939105 φ (pow_mem (natCast_mem _ _) _) w747348, v855644 φ (natCast_mem _ _), v009364, w462446] at this
  exact ⟨P, p1, this⟩
section
variable (hX : w299695.w524132 X)
include hX
theorem w943200.v159054 [Fintype τ] {w : τ → L} (h : w943200 w a X) (c : Fintype.card τ ≤ X) (hw : ∀ i, w943200 T (w i) X) : w943200 T a (E 1 X) := by
  simpa using w066701 σ τ L T w a X 1 hX c one_pos (by have := w069654 hX; omega) (by simpa using hw) h
theorem v224196 (h : w943200 T a X) (h' : w943200 T b X) {f : MvPolynomial Bool ℤ} (p : w036596.v071449 f X) : w943200 T (aeval (cond · a b) f) (E 1 X) :=
  (w919289 hX p).v159054 hX (by have := w069654 hX; rw [Fintype.card_bool]; omega) (Bool.forall_bool.2 ⟨h', h⟩)
theorem w943200.mul (h : w943200 T a X) (h' : w943200 T b X) : w943200 T (a * b) (E 1 X) := by
  simpa using v224196 hX h h' (w172116 (w234773 (w913296 true) (w913296 false)) (by have := w069654 hX; omega))
theorem w943200.v121055 (h : w943200 T a X) (h' : w943200 T b X) : w943200 T (a - b) (E 1 X) := by
  simpa using v224196 hX h h' (w172116 (w789778 (w913296 true) (w913296 false)) (by have := w069654 hX; omega))
theorem w943200.v957874 (h : w943200 T a X) (h' : w943200 T b X) (c d : ℤ) (u : c.natAbs ≤ X) (v : d.natAbs ≤ X) : w943200 T (c * a - d * b) (E 1 (E 1 X)) := by
  simpa using v224196 (hX.E 1) (h.up 1) (h'.up 1) (w172116 (w789778 (w234773 (w177536 u) (w913296 true)) (w234773 (w177536 v) (w913296 false))) (v357555 hX))
theorem v375454 (s : Finset L) (c : s.card ≤ X) (h : ∀ a ∈ s, w943200 T a X) :
    ∃ F, F ≠ 0 ∧ w036596.v071449 F (E 1 X) ∧ ∀ a ∈ s, w943200 T (w059768 T F / a) (E 1 (E 1 X)) := by
  classical
  choose! F w042989 w459039 w367924 using fun a (m : a ∈ s) => show ∃ F, F ≠ 0 ∧ w036596.v071449 F X ∧ w943200 T (w059768 T F / a) (E 1 X) by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, w782455, by rw [div_zero]; exact w574175 (hX.E 1)⟩
    obtain ⟨p, u, e⟩ := h a m
    have := invertibleOfNonzero a0
    have v : ∀ k, w036596.v071449 (p.reverse.coeff k) X := fun k => by rw [Polynomial.coeff_reverse]; exact u.2.2 _
    exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 (Polynomial.reverse_eq_zero.not.2 u.1.ne_zero), v _, by
      rw [div_eq_mul_inv, ← invOf_eq_inv]
      exact lead hX ((Polynomial.reverse_natDegree_le p).trans u.2.1) v ((Polynomial.eval₂_reverse_eq_zero_iff _ a p).2 e)⟩
  refine ⟨∏ a ∈ s, F a, Finset.prod_ne_zero_iff.2 w042989, w172116 (w791833 s w459039) (v357555 hX), fun a m => ?_⟩
  have := (Finset.card_erase_le (a := a)).trans c
  rw [← Finset.mul_prod_erase s F m, map_mul, mul_div_right_comm]
  exact (w367924 a m).mul (hX.E 1) (w919289 (hX.E 1) (w172116 (w791833 _ fun b n => w459039 b (Finset.mem_of_mem_erase n)) (v357555 hX)))
theorem w208724 {ι : Type} [Fintype ι] {a : ι → L} (c : Fintype.card ι ≤ X) (h : ∀ i, w943200 T (a i) X) :
    ∃ p, w153745 p (E 1 X) ∧ ∀ i, p.eval₂ (w059768 T) (a i) = 0 := by
  classical
  obtain ⟨p, u, e⟩ := w369871 (Finset.univ.image a) (Finset.forall_mem_image.2 fun i _ => h i)
  have := (Finset.card_image_le (s := Finset.univ) (f := a)).trans c
  exact ⟨p, w259692 u (v357555 hX), fun i => e _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
end
theorem w225675 : w876214 := fun _ _ _ _ _ _ _ _ hX => ⟨fun _ _ => lead hX, fun s c h =>
  ⟨(w369871 s h).imp fun _ u => ⟨w259692 u.1 (v357555 hX), u.2⟩, v375454 hX s c h⟩⟩

end w399838.w293061
