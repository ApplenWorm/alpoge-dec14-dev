import P.M32404
import P.M83077
import P.M87279
import P.M88903

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w056784.C.w722121
open w810138 w299695 w299695.w061498 Matrix Complex Finset
open w810138.w468798 (w541248 w612121 sym w074208)
open w228282 (w982834 v918804 w476996 w340883 w833695)
open w496632 (w809892)
variable {g r : ℕ}

def w601501 (τ : w300491 g) (z : Matrix (Fin g) (Fin r) ℂ) (w : w300491 r) : w300491 (g + r) :=
  (fromBlocks τ z zᵀ w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem w276049 (τ : w300491 g) (z : Matrix (Fin g) (Fin r) ℂ) (w : w300491 r) :
    v918804 (w601501 τ z w) = τ ∧ w476996 (w601501 τ z w) = z ∧ w821038 (w601501 τ z w) = w :=
  ⟨by ext i j; simp [v918804, w601501], by ext i j; simp [w476996, w601501], by ext i j; simp [w821038, w601501]⟩

theorem w968964 {T : w300491 (g + r)} (h : T.IsSymm) : w601501 (v918804 T) (w476996 T) (w821038 T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [w601501, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exacts [rfl, rfl, h.apply _ _, rfl]

theorem w786712 {X : Type} {P : (X → ℂ) → Prop} {τ : X → w300491 g} {z : X → Matrix (Fin g) (Fin r) ℂ} {w : X → w300491 r}
    (h1 : ∀ i j, P fun x => τ x i j) (h2 : ∀ i j, P fun x => z x i j) (h3 : ∀ i j, P fun x => w x i j) (i j : Fin (g + r)) :
    P fun x => w601501 (τ x) (z x) (w x) i j := by
  simp only [w601501, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h1 _ _, h2 _ _, h2 _ _, h3 _ _]

theorem w401125 {u v : w541248 g} (e : sym u = sym v) : u = v :=
  funext fun p => (w576719 _ p.2).symm.trans ((congrFun₂ e _ _).trans (w576719 _ p.2))
theorem w143684 (v : w541248 g) : (sym v).IsSymm := IsSymm.ext fun _ _ => w437025 _ _ _
theorem w916909 (t : w061498.w632472 g → ℝ) : v458770 t ∈ w583508 g := (w058890 (Metric.mem_closedBall_self (by positivity))).1

theorem w954770 {A : Matrix (Fin g) (Fin g) ℝ} {B : Matrix (Fin g) (Fin r) ℝ} {a : ℝ} (hA : ∀ i j, |A i j| ≤ a)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin g) (j : Fin r) : |(A * B) i j| ≤ g * a :=
  w471840 univ ((abs_nonneg _).trans (hA i i)) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hB k j)).trans (hA i k))

theorem w333840 {v : w541248 g} (w573381 : v ∈ w583508 g) {A : Matrix (Fin g) (Fin r) ℝ} {ε : ℝ} (h : ∀ i j, |((sym v).map im * A) i j| ≤ ε)
    (i : Fin g) (j : Fin r) : |A i j| ≤ (o153732 g : ℝ) ^ 2 * (g * ε) :=
  w252732 (Y := (sym v).map im) (m := fun i => A i j) (by linarith [(w031431 g).2.2.2]) w573381.1 w573381.2.2.1 (fun i => h i j) i

abbrev w364850 (g r : ℕ) := w061498.w632472 g ⊕ ((Fin g × Fin r) ⊕ Fin g × Fin r) ⊕ w061498.w632472 r
def w514042 (x : w364850 g r → ℝ) : w541248 g := v458770 (w488808 (x ∘ .inl))
def v599770 (x : w364850 g r → ℝ) : Matrix (Fin g) (Fin r) ℝ := of fun i j => 3 / 2 * v873229 (x (.inr (.inl (.inr (i, j)))))
def v930430 (x : w364850 g r → ℝ) : Matrix (Fin g) (Fin r) ℂ :=
  of fun i j => ⟨(g + 2) ^ 2 * v873229 (x (.inr (.inl (.inl (i, j))))), ((sym (w514042 x)).map im * v599770 x) i j⟩
def w454046 (x : w364850 g r → ℝ) : w541248 r := fun p => ⟨(g + 2) ^ 2 * v873229 (x (.inr (.inr (.inl p)))), x (.inr (.inr (.inr p)))⟩
def w570507 (x : w364850 g r → ℝ) : w300491 (g + r) := w601501 (sym (w514042 x)) (v930430 x) (sym (w454046 x))

theorem w759244 (i j : Fin g) (x : w364850 g r → ℝ) : |(sym (w514042 x) i j).re| ≤ 3 / 4 :=
  w744520 (P := fun f => ∀ x, |(f x).re| ≤ 3 / 4) (w := w514042) (fun p x => by
    simp only [w514042, w107502, w017422]; exact w402670 (by norm_num) _) i j x

theorem w279451 (x : w364850 g r → ℝ) : w720778 (w570507 x) := by
  obtain ⟨e1, e2, -⟩ := w276049 (sym (w514042 x)) (v930430 x) (sym (w454046 x))
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have a1 : ∀ i j (x : w364850 g r → ℝ), |(v930430 x i j).re| ≤ (g + 2 : ℝ) ^ 2 := fun i j x =>
    w402670 (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inl (.inl (i, j)))))
  have a2 := w744520 (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (w := w454046 (g := g) (r := r)) fun p x =>
    w402670 (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inr (.inl p))))
  have a3 := w786712 (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (τ := fun x => sym (w514042 x)) (z := v930430)
    (w := fun x => sym (w454046 x)) (fun i j x => (w759244 i j x).trans (by nlinarith)) a1 a2
  have w560602 : (v930430 x).map im = (sym (w514042 x)).map im * v599770 x := Matrix.ext fun _ _ => rfl
  have w531508 : (fromBlocks (sym (w514042 x)) (v930430 x) (v930430 x)ᵀ (sym (w454046 x))).IsSymm := .fromBlocks (w143684 _) rfl (w143684 _)
  refine ⟨w531508.submatrix _, ?_, fun i j => a3 i j x, v599770 x,
    fun i j => w402670 (by norm_num) (x (.inr (.inl (.inr (i, j))))), by rw [w570507, e1, e2, w560602]⟩
  rw [w570507, e1]
  refine ⟨w143684 _, fun i j => w759244 i j x, of fun a b => v885041 a b (w488808 (x ∘ .inl)), fun k => w396367 k (w488808 (x ∘ .inl)),
    (w317477 _).one, (w317477 _).zero, fun i j l => ?_, (w972652 _).pos, (w306295 _).1, (w306295 _).2, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, w241032 l]; exact w402670 (by norm_num) _
  · rw [w587114]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (w283988 (Metric.mem_closedBall_self le_rfl) i j))

theorem inj {x y : w364850 g r → ℝ} (e : w570507 x = w570507 y) : x = y := by
  obtain ⟨a1, a2, a3⟩ := w276049 (sym (w514042 x)) (v930430 x) (sym (w454046 x))
  obtain ⟨w747348, w583709, w462446⟩ := w276049 (sym (w514042 y)) (v930430 y) (sym (w454046 y))
  have e1 : w514042 x = w514042 y := w401125 (a1.symm.trans ((congrArg v918804 e).trans w747348))
  have e2 : v930430 x = v930430 y := a2.symm.trans ((congrArg w476996 e).trans w583709)
  have w694113 : w454046 x = w454046 y := w401125 (a3.symm.trans ((congrArg w821038 e).trans w462446))
  have c : (g + 2 : ℝ) ^ 2 ≠ 0 := by positivity
  funext l
  rcases l with l | (p | p) | p | p
  · exact congrFun (w709536 (w786516 (fun p => (w107502 _ p).symm.trans ((congrArg re (congrFun e1 p)).trans (w107502 _ p)))
      fun i j h => (w096733 _ ⟨(i, j), h⟩).symm.trans ((congrArg im (congrFun e1 _)).trans (w096733 _ ⟨(i, j), h⟩)))) l
  · exact w059722 (mul_left_cancel₀ c (congrArg re (congrFun₂ e2 p.1 p.2)))
  · have k := w333840 (w916909 (w488808 (y ∘ .inl))) (A := v599770 x - v599770 y) (ε := 0) (fun i j => by
      have : ((sym (w514042 x)).map im * v599770 x) i j = ((sym (w514042 y)).map im * v599770 y) i j := congrArg im (congrFun₂ e2 i j)
      rw [e1, w514042] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, abs_zero]) p.1 p.2
    rw [mul_zero, mul_zero, abs_nonpos_iff, Matrix.sub_apply, sub_eq_zero] at k
    exact w059722 (mul_left_cancel₀ (show (3 / 2 : ℝ) ≠ 0 by norm_num) k)
  · exact w059722 (mul_left_cancel₀ c (congrArg re (congrFun w694113 p)))
  · exact congrArg im (congrFun w694113 p)

theorem w127315 {L : List (w920401.w523590 (w364850 g r))} (hL : ∀ l, (fun x : w364850 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ L) (i j : Fin (g + r)) :
    w476770 L (3 * g + 9) fun x => w570507 x i j := by
  have a := w744520 (P := w476770 L (3 * g + 2 + 2)) (w := w514042) fun p =>
    ⟨by simp only [w514042, w107502, w017422]; exact w920401.A.up (by omega) (w540509 hL _ (.inl (.inl p))),
      by simp only [w514042, w096733]; exact w239454 hL _ _ _⟩
  refine w786712 (fun i j => w927711 (a i j) (by omega)) (fun i j => ⟨w920401.A.up (by omega) (w540509 hL _ _), ?_⟩)
    (w744520 (w := w454046) fun p => ⟨w920401.A.up (by omega) (w540509 hL _ _),
      w920401.A.up (by omega) ((pow_one (w920401.W L)).ge (w920401.A.w169297 _))⟩) i j
  have e : (fun x => (v930430 x i j).im) =
      ∑ k, (fun x => (sym (w514042 x) i k).im) * fun x : w364850 g r → ℝ => 3 / 2 * v873229 (x (.inr (.inl (.inr (k, j))))) :=
    funext fun x => by rw [Finset.sum_apply]; exact Matrix.mul_apply
  rw [e]
  exact sum_mem fun k _ => w920401.A.up (by omega) (w920401.A.v681293 (a i k).2 (w540509 hL _ _))

theorem w451104 {T : w300491 (g + r)} (h : w334230 T) : (∀ i j, |(w476996 T i j).re| ≤ g + 1) ∧ ∀ i j, |(w821038 T i j).re| ≤ 1 + g * (g + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have a : ∀ i j, |(w476996 T i j).re| ≤ g + 1 := fun i j => by
    have w456038 : |(w476996 T i j).re - ((v918804 T).map re * (((v918804 T).map im)⁻¹ * (w476996 T).map im)) i j| ≤ 1 := h2 (.inl i) j
    have w475049 := w954770 (A := (v918804 T).map re) (B := ((v918804 T).map im)⁻¹ * (w476996 T).map im) (a := 1)
      (fun i j => (h1.2.1 i j).trans (by norm_num)) (fun i j => (abs_neg _).ge.trans (h2 (.inr i) j)) i j
    linarith [abs_sub_abs_le_abs_sub (w476996 T i j).re (((v918804 T).map re * (((v918804 T).map im)⁻¹ * (w476996 T).map im)) i j)]
  refine ⟨a, fun i j => ?_⟩
  have b : ∀ i j, |∑ k, w340883 T (.inr k) i * (w476996 T k j).re| ≤ g * (g + 1) := fun i j => w471840 univ (by positivity) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h2 _ _)).trans (a _ _))
  have e : w833695 T i j = w821038 T i j + ((2⁻¹ : ℝ) : ℂ) *
      (∑ k, (w340883 T (.inr k) i : ℂ) * w476996 T k j + ∑ k, (w340883 T (.inr k) j : ℂ) * w476996 T k i) := by
    rw [ofReal_inv, ofReal_ofNat]
    simp only [w833695, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, mul_comm (w476996 T _ i)]
    rfl
  have k := h3 i j
  simp only [e, add_re, re_ofReal_mul, re_sum, abs_le] at k
  rw [abs_le]
  constructor <;> linarith [k.1, k.2, (abs_le.1 (b i j)).1, (abs_le.1 (b i j)).2, (abs_le.1 (b j i)).1, (abs_le.1 (b j i)).2]

theorem v403300 {b : ℕ} (hb : w731930 3 (g + 8) ≤ b) {T : w300491 (g + r)} (h : w623087 b T) : ∃ x, w570507 x = T := by
  obtain ⟨⟨t1, t2⟩, S, hS, h⟩ := h
  obtain ⟨r1, r2⟩ := w451104 hS
  obtain ⟨-, ⟨s1', s2, ν, d, a1, a2, a3, w560602, w531508, w142267, a7⟩, w624511, -⟩ := hS
  obtain ⟨-, w570428, w074350, w809400⟩ := w031431 g
  have w314287 : (0 : ℝ) < o153732 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ o153732 g := by nlinarith
  have w684781 : 4 * (g + 1 : ℝ) ≤ o153732 g := by nlinarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e2 : (o153732 g : ℝ) ^ 2 * ((o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4)) = 1 := by field_simp
  have w694113 : 1 / (o153732 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
  have w033666 : o153732 g ^ 4 ≤ b := (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans
    ((E.w337252 g).2.2.2.trans ((w249048 (by norm_num) _).trans hb))
  replace h := fun i j => (h i j).trans (one_div_le_one_div_of_le (pow_pos w314287 4) (by exact_mod_cast w033666))
  generalize 1 / (o153732 g : ℝ) ^ 4 = ε at h e0 e2 w694113
  have w450000 : 0 < (o153732 g : ℝ) ^ 2 * ε := by positivity
  have hr : ∀ i j, |(T i j).re| ≤ |(S i j).re| + ε := fun i j => by
    linarith [abs_sub_abs_le_abs_sub (T i j).re (S i j).re, show |(T i j).re - (S i j).re| ≤ ε from (abs_re_le_norm _).trans (h i j)]
  have hi : ∀ i j, |(T i j).im - (S i j).im| ≤ ε := fun i j => (abs_im_le_norm (T i j - S i j)).trans (h i j)
  have u : w055914 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have w702372 := w792595 u w560602 fun i j _ => rfl
  obtain ⟨t0, -, w583709, -⟩ := w959180 (Y := w639108 ν d) (η := 0) 0 (fun _ => by simp) a1 a3 w560602 w531508 w142267 (fun i => by linarith [w560602 i])
    fun i j h => by simp [w702372 i j h]
  have dl : ∀ i, 8 * (o153732 g * ε) ≤ d i := fun i => by
    have := (w972652 t0).one i
    simp only [w583709, w702372 i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ w314287
    nlinarith [mul_le_mul_of_nonneg_right cN (w560602 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (o153732 g : ℝ) ^ 2 by nlinarith) w450000.le]
  have η := mul_le_mul_of_nonneg_right w570428 e0.le
  have sp : sym (w074208 (v918804 T)) = v918804 T := w809892 t2.1
  obtain ⟨x1, c1, w915672⟩ := w237756 (Y := w580876 (w074208 (v918804 T))) (fun q => (w074208 (v918804 T) q).re)
    (fun q => (hr _ _).trans_lt (by linarith [show |(S (Fin.castAdd r q.1.1) (Fin.castAdd r q.1.2)).re| ≤ 1 / 2 from s2 _ _]))
    a1 a3 w560602 w531508 w142267 dl fun i j h => (w070292 u dl (by positivity) e0.le (fun i j _ => by
      rw [w580876, sp, ← w587114, ← a7]; exact hi _ _) (η.trans (by linarith [mul_pos w314287 e0])) i j h).trans η
  have e := w782370 c1 w915672
  have m1 := mul_nonsing_inv_cancel_left ((v918804 T).map im) ((w476996 T).map im) t2.2.det_pos.ne'.isUnit
  have m0 := mul_nonsing_inv_cancel_left ((v918804 S).map im) ((w476996 S).map im) s1'.2.det_pos.ne'.isUnit
  have w066881 : ∀ i j, |(((v918804 S).map im)⁻¹ * (w476996 S).map im) i j| ≤ 1 := fun i j => (abs_neg _).ge.trans (w624511 (.inr i) j)
  generalize ((v918804 T).map im)⁻¹ * (w476996 T).map im = α at m1
  generalize ((v918804 S).map im)⁻¹ * (w476996 S).map im = β at m0 w066881
  have w894543 := w333840 (e ▸ w916909 (w488808 x1)) (A := α - β) (ε := ε + g * ε) fun i j => by
    rw [sp, show (v918804 T).map im * (α - β) = (w476996 T).map im - (w476996 S).map im - ((v918804 T).map im - (v918804 S).map im) * β by
      rw [Matrix.mul_sub, Matrix.sub_mul, m1, m0]; abel]
    exact (abs_sub _ _).trans (add_le_add (hi _ _) (w954770 (fun _ _ => hi _ _) w066881 i j))
  choose w838305 h2 using fun p : Fin g × Fin r => w138395 (c := (g + 2) ^ 2) (u := (w476996 T p.1 p.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r1 p.1 p.2) w694113.le) (by nlinarith)))
  choose w862646 h3 using fun p : Fin g × Fin r => w138395 (c := 3 / 2) (u := α p.1 p.2) (by
    have q := mul_le_mul_of_nonneg_right (show 16 * (g * (g + 1)) ≤ (o153732 g : ℝ) ^ 2 by nlinarith) w450000.le
    linarith [abs_sub_abs_le_abs_sub (α p.1 p.2) (β p.1 p.2), w066881 p.1 p.2, show |α p.1 p.2 - β p.1 p.2| ≤ _ from w894543 p.1 p.2])
  choose w023185 h4 using fun p : w279396 r => w138395 (c := (g + 2) ^ 2) (u := (w821038 T p.1.1 p.1.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r2 p.1.1 p.1.2) w694113.le) (by nlinarith)))
  let x : w364850 g r → ℝ := Sum.elim x1 (Sum.elim (Sum.elim w838305 w862646) (Sum.elim w023185 fun p => (w821038 T p.1.1 p.1.2).im))
  have f1 : sym (w514042 x) = v918804 T := (congrArg sym e).trans sp
  have f2 : v599770 x = α := Matrix.ext fun i j => h3 (i, j)
  have w207706 : v930430 x = w476996 T := Matrix.ext fun i j => Complex.ext (h2 (i, j)) (by
    change ((sym (w514042 x)).map im * v599770 x) i j = _
    rw [f1, f2, m1]; rfl)
  have w816711 : w454046 x = w074208 (w821038 T) := funext fun p => Complex.ext (h4 p) rfl
  exact ⟨x, by rw [w570507, f1, w207706, w816711, w809892 (p := w821038 T) (t1.submatrix _), w968964 t1]⟩

theorem v157470 : w722121 := fun g r => by
  have hL : ∀ l, (fun x : w364850 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ w176816 (w364850 g r) := fun l =>
    List.mem_map_of_mem (f := fun l (x : w364850 g r → ℝ) => (√(1 + x l * x l))⁻¹) (mem_toList.2 (mem_univ l))
  letI := Classical.decEq (w364850 g r)
  refine ⟨w364850 g r, inferInstance, this, w570507, ?_, w531058 hL fun f hf => (List.mem_map.1 hf).imp fun _ h => h.2,
    fun _ _ => inj, w127315 hL, w279451, fun b hb T => v403300 hb⟩
  have := w318033 g
  have := w318033 r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end w056784.C.w722121
