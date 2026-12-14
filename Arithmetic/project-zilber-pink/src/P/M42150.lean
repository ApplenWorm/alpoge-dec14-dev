import P.M84990
import P.M74086

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.v071449
open Matrix Complex w581521 w581521.L w175273.S Set Filter Topology
open w228282 (w221971 v708981)
variable {n : ℕ} {D : w194980 n} {J χ : w295602 n ℝ} {x y z s : w295602 n ℂ} {a b : w427199 n ℝ} {k : ℕ}

def w412334 (D : w194980 n) (J : w295602 n ℝ) : w295602 n ℂ := -I • v337716 J - (2 : ℂ)⁻¹ • v508012 ℂ D.w
def w915289 (D : w194980 n) (J : w295602 n ℝ) (x : w295602 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (w412334 D J) *ᵥ x = -x
def w571252 (D : w194980 n) (J : w295602 n ℝ) (x : w295602 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (w412334 D J) *ᵥ x = 0
def w810378 (D : w194980 n) (χ : w295602 n ℝ) (x : w295602 n ℂ) : ℝ := (v337716 χ ⬝ᵥ ad D.L ℂ x *ᵥ star x).im
structure w509195 (D : w194980 n) (a : w427199 n ℝ) : Prop where
  hm : w954675 D.L a
  fix : ∀ s ∈ G D ℂ 2, v708981 a *ᵥ s = s
  w : v132881 D ℂ *ᵥ v708981 a *ᵥ v508012 ℂ D.w = v508012 ℂ D.w
theorem w976621 {R : Type} [Field R] [CharZero R] {x y : w295602 n R} (h : x ∈ G D R 0) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R k := by
  simpa using w361513 h h'
theorem w580471 (h : x ∈ G D ℂ 1) (h' : y ∈ G D ℂ 1) : ad D.L ℂ x *ᵥ y ∈ G D ℂ 2 := w361513 (j := 1) (k := 1) h h'
theorem w273037 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : w295602 n ℂ) : star (v708981 A *ᵥ x) = v708981 A *ᵥ star x :=
  funext fun i => by simp [v708981, mulVec, dotProduct]
theorem w579423 (x y : w295602 n ℂ) : star (ad D.L ℂ x *ᵥ y) = ad D.L ℂ (star x) *ᵥ star y :=
  funext fun i => by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w158416 (v : w295602 n ℝ) : star (v337716 v) = v337716 v := funext fun _ => conj_ofReal _
theorem w026502 (h : x ∈ G D ℂ k) : star x ∈ G D ℂ k := w498036 (starRingEnd ℂ) h
theorem w979309 : v708981 (v132881 D ℝ) = v132881 D ℂ ∧ v708981 (w047994 D ℝ) = w047994 D ℂ ∧ v708981 (w260135 D ℝ) = w260135 D ℂ := ⟨w352864 ofRealHom, w467348 ofRealHom, w550759 ofRealHom⟩
theorem w118588 : v337716 (v508012 ℝ D.w) = v508012 ℂ D.w := w532245 ofRealHom _
theorem w030104 (u v : w295602 n ℝ) : ad D.L ℂ (v337716 u) *ᵥ v337716 v = v337716 (ad D.L ℝ u *ᵥ v) := by rw [w108612, w801708]
theorem w889286 (h : x ∈ G D ℂ k) : ∃ p ∈ G D ℝ k, ∃ q ∈ G D ℝ k, x = v337716 p + I • v337716 q := by
  have := w306240.1 h
  rw [← w157042 ofRealHom] at this
  exact ⟨_, funext fun i => by simpa [W, mulVec, dotProduct, -w600122] using congrArg re (congrFun this i), _,
    funext fun i => by simpa [W, mulVec, dotProduct, -w600122] using congrArg im (congrFun this i), w923417 x⟩
theorem w610806 (u : x ∈ G D ℂ k) : ad D.L ℂ (w412334 D J) *ᵥ x = -I • ad D.L ℂ (v337716 J) *ᵥ x - ((2 : ℂ)⁻¹ * k) • x := by
  rw [w412334, w550753, w758509, w758509, sub_mulVec, smul_mulVec, smul_mulVec, ← W, w306240.1 u, smul_smul]
theorem w167445 : star (w412334 D J) = -v508012 ℂ D.w - w412334 D J := funext fun i => by simp [w412334, v337716, v508012]; ring
theorem w915289.v512875 (u : w915289 D J x) : w571252 D J (star x) := ⟨w026502 u.1, by
  have := congrArg star u.2
  rw [w579423, w167445, w550753, w846479, sub_mulVec, neg_mulVec, ← W, w306240.1 (w026502 u.1), star_neg] at this
  simpa using this⟩
theorem w571252.v512875 (u : w571252 D J x) : w915289 D J (star x) := ⟨w026502 u.1, by
  have := congrArg star u.2
  rw [w579423, w167445, w550753, w846479, sub_mulVec, neg_mulVec, ← W, w306240.1 (w026502 u.1), star_zero, sub_eq_zero] at this
  simpa using this.symm⟩
theorem v939934 {c : ℂ} (h : ∀ s ∈ G D ℂ 2, ad D.L ℂ y *ᵥ s = -s) (u : x ∈ G D ℂ 1) (v : z ∈ G D ℂ 1) (e : ad D.L ℂ y *ᵥ x = c • x)
    (e' : ad D.L ℂ y *ᵥ z = c • z) (c0 : 2 * c + 1 ≠ 0) : ad D.L ℂ x *ᵥ z = 0 := by
  have := v511422 (L := D.L) y x z
  rw [h _ (w580471 u v), e, e', w758509, smul_mulVec, mulVec_smul] at this
  exact (smul_eq_zero_iff_right c0).1 (by linear_combination (norm := module) -this)
theorem w955220 (p q : w295602 n ℝ) : w810378 D χ (v337716 p + I • v337716 q) = -2 * χ ⬝ᵥ ad D.L ℝ p *ᵥ q := by
  have : ad D.L ℂ (v337716 p + I • v337716 q) *ᵥ star (v337716 p + I • v337716 q) = (-2 * I) • v337716 (ad D.L ℝ p *ᵥ q) := by
    rw [star_add, star_smul, w158416, w158416, star_def, conj_I, w512220, w758509, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul, w567354, w567354, w605519 (v337716 q), w030104]
    module
  rw [w810378, this]; simp [v337716, dotProduct, Finset.mul_sum, mul_left_comm]
theorem w622886 (x : w295602 n ℂ) : w810378 D χ (star x) = -w810378 D χ x := by rw [w810378, star_star, w605519, dotProduct_neg, neg_im, w810378]
theorem w230939 (c : ℂ) (x : w295602 n ℂ) : w810378 D χ (c • x) = ‖c‖ ^ 2 * w810378 D χ x := by
  rw [w810378, star_smul, w758509, smul_mulVec, mulVec_smul, smul_smul, dotProduct_smul, star_def, mul_conj, normSq_eq_norm_sq, smul_eq_mul,
    im_ofReal_mul, w810378]
theorem w915289.v480196 (P : w704041 D J χ) (u : w915289 D J x) (v : 0 ≤ w810378 D χ x) : x = 0 := by
  obtain ⟨p, p1, q, -, rfl⟩ := w889286 u.1
  have e := u.2
  rw [w610806 u.1, mulVec_add, mulVec_smul, w030104, w030104] at e
  obtain rfl : q = (2 : ℝ) • ad D.L ℝ J *ᵥ p := funext fun i => by
    have := congrArg im (congrFun e i)
    simp [v337716] at this ⊢
    linarith
  rw [w955220, mulVec_smul, dotProduct_smul, smul_eq_mul] at v
  rw [show p = 0 from by_contra fun c => by linarith [P p p1 c]]
  exact funext fun i => by simp [v337716]
theorem w915289.le (P : w704041 D J χ) (u : w915289 D J x) : w810378 D χ x ≤ 0 := (le_total _ _).elim id fun v => by simp [u.v480196 P v, w810378]
theorem w571252.v494659 (P : w704041 D J χ) (u : w571252 D J x) : 0 ≤ w810378 D χ x := by simpa [w622886] using u.v512875.le P
theorem w509195.w059037 (A : w509195 D a) (x y : w295602 n ℂ) : v708981 a *ᵥ ad D.L ℂ x *ᵥ y = ad D.L ℂ (v708981 a *ᵥ x) *ᵥ v708981 a *ᵥ y := (w302944 A.hm).w059037 x y
theorem w509195.v918797 (A : w509195 D a) (u : x ∈ G D ℂ 1) : v132881 D ℂ *ᵥ v708981 a *ᵥ x = 0 := by
  have := congrArg (v132881 D ℂ *ᵥ ·) (A.w059037 (v508012 ℂ D.w) x)
  simpa only [(w162415 _ _).1, A.w, ← W.eq_1, w306240.1 u, w306240.1 (v674970 _), Nat.cast_one, Nat.cast_zero, one_smul, zero_smul] using this
theorem w509195.v527400 (A : w509195 D a) (y) (u : x ∈ G D ℂ 1) :
    w047994 D ℂ *ᵥ v708981 a *ᵥ ad D.L ℂ y *ᵥ x = ad D.L ℂ (v132881 D ℂ *ᵥ v708981 a *ᵥ y) *ᵥ w047994 D ℂ *ᵥ v708981 a *ᵥ x := by
  rw [A.w059037, (w162415 _ _).2.1, A.v918797 u, mulVec_zero, add_zero]
theorem w509195.v229546 (A : w509195 D a) (u : x ∈ G D ℂ 1) : w810378 D χ (w047994 D ℂ *ᵥ v708981 a *ᵥ x) = w810378 D χ x := by
  have := congrArg (w260135 D ℂ *ᵥ ·) (A.w059037 x (star x))
  simp only [A.fix _ (w580471 u (w026502 u)), (w730162 (w580471 u (w026502 u))).2.2, (w162415 (v708981 a *ᵥ x) _).2.2, A.v918797 u, A.v918797 (w026502 u), w611040, zero_mulVec,
    mulVec_zero, add_zero, zero_add] at this
  rw [w810378, w810378, this, ← w979309.2.1, w273037, w273037]
theorem w509195.w224517 (A : w509195 D a) (P : w704041 D J χ) (u : w571252 D J x) (v : w915289 D J (w047994 D ℂ *ᵥ v708981 a *ᵥ x)) : x = 0 :=
  star_eq_zero.1 (u.v512875.v480196 P (by rw [w622886, ← A.v229546 u.1]; exact neg_nonneg.2 (v.le P)))
theorem w509195.w607316 (A : w509195 D a) (x) : v132881 D ℂ *ᵥ v708981 a *ᵥ v132881 D ℂ *ᵥ x = v132881 D ℂ *ᵥ v708981 a *ᵥ x := by
  conv_rhs => rw [← v989340 (D := D) x, mulVec_add, mulVec_add, mulVec_add, mulVec_add, A.v918797 (v881710 x), A.fix _ (w066881 x), (w730162 (w066881 x)).1, add_zero,
    add_zero]
variable (h : v229830 D J)
include h
theorem w745922 : w412334 D J ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (w147126 h.1)) (Submodule.smul_mem _ _ w579066)
theorem w991370 (u : s ∈ G D ℂ 2) : ad D.L ℂ (w412334 D J) *ᵥ s = -s := by
  rw [w610806 u, w454538 (w851052 h) _ u, w991797 h]; simp
theorem w093938 (u : x ∈ G D ℂ 1) : w915289 D J (ad D.L ℂ (w412334 D J) *ᵥ x) ∧ w571252 D J (x + ad D.L ℂ (w412334 D J) *ᵥ x) := by
  have e : ∀ v ∈ G D ℝ 1, ad D.L ℂ (v337716 J) *ᵥ ad D.L ℂ (v337716 J) *ᵥ v337716 v = -(4 : ℂ)⁻¹ • v337716 v := fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two, ← mulVec_mulVec] at this
    rw [w030104, w030104, show ad D.L ℝ J *ᵥ _ = -(4 : ℝ)⁻¹ • v by linear_combination (norm := module) (4 : ℝ)⁻¹ • this]
    exact funext fun i => by simp [v337716]
  have e' : ad D.L ℂ (v337716 J) *ᵥ ad D.L ℂ (v337716 J) *ᵥ x = -(4 : ℂ)⁻¹ • x := by
    obtain ⟨p, p1, q, w087246, rfl⟩ := w889286 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q w087246]; module
  have : ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x = -(ad D.L ℂ (w412334 D J) *ᵥ x) := by
    rw [w610806 (w976621 (w745922 h) u), w610806 u, mulVec_sub, mulVec_smul, mulVec_smul, e']
    linear_combination (norm := module) I_mul_I • (-(4 : ℂ)⁻¹ • x)
  exact ⟨⟨w976621 (w745922 h) u, this⟩, add_mem u (w976621 (w745922 h) u), by rw [mulVec_add, this, add_neg_cancel]⟩
theorem w564255 (u : x ∈ G D ℂ 0) : ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x = ad D.L ℂ (w412334 D J) *ᵥ x := by
  have e : ∀ v ∈ G D ℝ 0, ad D.L ℂ (v337716 J) *ᵥ ad D.L ℂ (v337716 J) *ᵥ ad D.L ℂ (v337716 J) *ᵥ v337716 v = -(ad D.L ℂ (v337716 J) *ᵥ v337716 v) := fun v m => by
    have := (h.2.1 v m).1
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this
    rw [w030104, w030104, w030104, this]
    exact funext fun i => ofReal_neg _
  have e' : ad D.L ℂ (v337716 J) *ᵥ ad D.L ℂ (v337716 J) *ᵥ ad D.L ℂ (v337716 J) *ᵥ x = -(ad D.L ℂ (v337716 J) *ᵥ x) := by
    obtain ⟨p, p1, q, w087246, rfl⟩ := w889286 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q w087246]; module
  rw [w610806 (w976621 (w745922 h) (w976621 (w745922 h) u)), w610806 (w976621 (w745922 h) u), w610806 u]
  simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, mulVec_smul, e']
  linear_combination (norm := module) I_mul_I • (I • ad D.L ℂ (v337716 J) *ᵥ x)
theorem w717005 (x : w295602 n ℂ) : v132881 D ℂ *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x = ad D.L ℂ (w412334 D J) *ᵥ v132881 D ℂ *ᵥ x ∧
    w047994 D ℂ *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x = ad D.L ℂ (w412334 D J) *ᵥ w047994 D ℂ *ᵥ x ∧
    w260135 D ℂ *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x = ad D.L ℂ (w412334 D J) *ᵥ w260135 D ℂ *ᵥ x := by
  simpa only [w899749 (w745922 h), w611040, zero_mulVec, add_zero] using w162415 (D := D) (w412334 D J) x
theorem w372472 (u : ad D.L ℂ (w412334 D J) *ᵥ x = -x) (v : s ∈ G D ℂ 2) : ad D.L ℂ x *ᵥ s = 0 := by
  rw [← neg_neg x, ← u, w846479, neg_mulVec, w454538 (w851052 h) _ v, w148651, mul_zero, zero_smul, neg_zero]
theorem w290733 (A : w509195 D a) (B : w509195 D b) (e : a * b = 1) {η : w295602 n ℂ} (t : ad D.L ℂ (w412334 D J) *ᵥ η = -η)
    (f : ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ v708981 b *ᵥ (w412334 D J + η) = ad D.L ℂ (w412334 D J) *ᵥ v708981 b *ᵥ (w412334 D J + η)) :
    w915289 D J (w047994 D ℂ *ᵥ η) ∧ (∀ χ, w704041 D J χ → -w810378 D χ (w047994 D ℂ *ᵥ η) ≤ 4 * (v337716 χ ⬝ᵥ w260135 D ℂ *ᵥ η).im) ∧
      ad D.L ℂ (v132881 D ℂ *ᵥ v708981 a *ᵥ w412334 D J) *ᵥ (w047994 D ℂ *ᵥ v708981 a *ᵥ v508012 ℂ D.w + w047994 D ℂ *ᵥ η) = 0 := by
  have P : w704041 D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  have w085426 : ∀ x, v708981 a *ᵥ v708981 b *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← w024719, e, w178345, one_mulVec]
  have t0 : ad D.L ℂ (w412334 D J) *ᵥ v132881 D ℂ *ᵥ η = -(v132881 D ℂ *ᵥ η) := by rw [← (w717005 h η).1, t, mulVec_neg]
  have t1 : w915289 D J (w047994 D ℂ *ᵥ η) := ⟨v881710 η, by rw [← (w717005 h η).2.1, t, mulVec_neg]⟩
  obtain ⟨c0, c1, c2⟩ : v132881 D ℂ *ᵥ (w412334 D J + η) = w412334 D J + v132881 D ℂ *ᵥ η ∧ w047994 D ℂ *ᵥ (w412334 D J + η) = w047994 D ℂ *ᵥ η ∧
    w260135 D ℂ *ᵥ (w412334 D J + η) = w260135 D ℂ *ᵥ η := by simp only [mulVec_add, w899749 (w745922 h), zero_add, and_self]
  have y2 : ∀ s ∈ G D ℂ 2, ad D.L ℂ (w412334 D J + η) *ᵥ s = -s ∧ ad D.L ℂ (v132881 D ℂ *ᵥ (w412334 D J + η)) *ᵥ s = -s := fun s u => by
    rw [c0, w512220, w512220, add_mulVec, add_mulVec, w991370 h u, w372472 h t u, w372472 h t0 u, add_zero, and_self]
  have w223984 : ∀ x ∈ G D ℂ 1, w915289 D J (ad D.L ℂ (v132881 D ℂ *ᵥ (w412334 D J + η)) *ᵥ x) := fun x u => ⟨w976621 (v674970 _) u, by
    have j : ∀ x, ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (v132881 D ℂ *ᵥ η) *ᵥ x = -(ad D.L ℂ (v132881 D ℂ *ᵥ η) *ᵥ x) +
      ad D.L ℂ (v132881 D ℂ *ᵥ η) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x := fun x => by rw [v511422, t0, w846479, neg_mulVec]
    have r := (w093938 h (w976621 (v674970 η) u)).1.2
    rw [j, mulVec_add, mulVec_neg, j, j, (w093938 h u).1.2, mulVec_neg] at r
    rw [c0, w512220, add_mulVec, mulVec_add, j, (w093938 h u).1.2]
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • r⟩
  generalize w412334 D J + η = y at f c0 c1 c2 y2 w223984
  have w020316 : w260135 D ℂ *ᵥ v708981 b *ᵥ y = 0 := by
    have := congrArg (w260135 D ℂ *ᵥ ·) f
    simp only [(w717005 h _).2.2, w991370 h (w066881 _), mulVec_neg, neg_neg] at this
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  have w617143 : w571252 D J (w047994 D ℂ *ᵥ v708981 b *ᵥ y) := ⟨v881710 _, by
    have := congrArg (w047994 D ℂ *ᵥ ·) f
    simp only [(w717005 h _).2.1, (w093938 h (v881710 _)).1.2] at this
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • this⟩
  have k := A.w059037 (v508012 ℂ D.w) (v708981 b *ᵥ y)
  rw [w085426, ← v989340 (D := D) (v708981 b *ᵥ y), w020316, add_zero, ← W, mulVec_add, w306240.1 (v674970 _), w306240.1 (v881710 _), Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul] at k
  have w456038 := congrArg (w047994 D ℂ *ᵥ ·) k
  have w475049 := congrArg (w260135 D ℂ *ᵥ ·) k
  simp only [(w162415 (v708981 a *ᵥ _) y).2, A.w, ← W.eq_1, c1, c2, w306240.1 (v881710 _), w306240.1 (w066881 _), Nat.cast_one, one_smul,
    w605519 _ (v132881 D ℂ *ᵥ y), (y2 _ (w066881 _)).2, neg_neg] at w456038 w475049
  have w906651 := A.w224517 P w617143 (w456038 ▸ ⟨add_mem (v881710 _) (neg_mem (w223984 _ (v881710 _)).1), by
    rw [mulVec_add, mulVec_neg, t1.2, (w223984 _ (v881710 _)).2, neg_add]⟩)
  have z0 : v132881 D ℂ *ᵥ v708981 b *ᵥ y = v708981 b *ᵥ y := by simpa only [w020316, w906651, add_zero] using v989340 (D := D) (v708981 b *ᵥ y)
  rw [w906651, mulVec_zero, mulVec_zero] at w456038 w475049
  have tt : ad D.L ℂ (v132881 D ℂ *ᵥ η) *ᵥ w047994 D ℂ *ᵥ η = 0 := by
    have r := (w223984 _ t1.1).2
    rw [c0, w512220, add_mulVec, t1.2, mulVec_add, mulVec_neg, t1.2, v511422, t0, t1.2, w846479, neg_mulVec, mulVec_neg] at r
    linear_combination (norm := module) -r
  have U := add_mem (v881710 (D := D) (v708981 a *ᵥ v508012 ℂ D.w)) (v881710 η)
  have u0 : ad D.L ℂ (v132881 D ℂ *ᵥ y) *ᵥ (w047994 D ℂ *ᵥ v708981 a *ᵥ v508012 ℂ D.w + w047994 D ℂ *ᵥ η) = 0 := by
    rw [mulVec_add, ← add_neg_eq_zero.1 w456038.symm, c0, w512220, add_mulVec, t1.2, tt, add_zero, add_neg_cancel]
  have w573381 : ∀ χ, w810378 D χ (w047994 D ℂ *ᵥ v708981 a *ᵥ v508012 ℂ D.w + w047994 D ℂ *ᵥ η) - w810378 D χ (w047994 D ℂ *ᵥ η) = 4 * (v337716 χ ⬝ᵥ w260135 D ℂ *ᵥ η).im := fun χ => by
    have r : ∀ M : w427199 n ℝ, v708981 M *ᵥ v708981 a *ᵥ v508012 ℂ D.w = v337716 (M *ᵥ a *ᵥ v508012 ℝ D.w) := fun M => by rw [w801708, w801708, w118588]; rfl
    obtain ⟨p, -, q, -, o⟩ := w889286 (v881710 (D := D) η)
    have w303567 := congrArg (fun v => (v337716 χ ⬝ᵥ v).im) w475049
    generalize w260135 D ℂ *ᵥ η = ζ at w303567 ⊢
    rw [o, ← w979309.2.1, r] at w303567 ⊢
    rw [← add_assoc, show v337716 _ + v337716 _ = v337716 (_ + _) from funext fun _ => (ofReal_add _ _).symm, w955220, w955220, w512220, add_mulVec, dotProduct_add]
    simp only [← w979309.2.2, r, mulVec_add, mulVec_smul, w030104, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show ∀ v, v337716 χ ⬝ᵥ v337716 v = ((χ ⬝ᵥ v : ℝ) : ℂ) from fun v => by simp [v337716, dotProduct]] at w303567
    simp [-mulVec_mulVec] at w303567
    linarith
  generalize w047994 D ℂ *ᵥ v708981 a *ᵥ v508012 ℂ D.w + w047994 D ℂ *ᵥ η = u at U u0 w573381
  have w586492 : v708981 b *ᵥ y ∈ G D ℂ 0 := z0 ▸ v674970 _
  have w374330 : ∀ x, w571252 D J x → ad D.L ℂ (v708981 b *ᵥ y) *ᵥ x = 0 := fun x v => A.w224517 P ⟨w976621 w586492 v.1, by
    have r := (w093938 h (w976621 w586492 v.1)).1.2
    rw [v511422 _ _ x, v.2, mulVec_zero, add_zero] at r ⊢
    rw [v511422, f, v.2, mulVec_zero, add_zero] at r
    linear_combination (norm := module) (2 : ℂ)⁻¹ • r⟩ (by rw [A.v527400 _ v.1, w085426]; exact w223984 _ (v881710 _))
  have w450018 : ad D.L ℂ (v708981 b *ᵥ y) *ᵥ w047994 D ℂ *ᵥ v708981 b *ᵥ u = 0 := by rw [← z0, ← B.w607316, ← B.v527400 _ U, u0, mulVec_zero, mulVec_zero]
  obtain ⟨w087246, w105579⟩ := w093938 h (v881710 (D := D) (v708981 b *ᵥ u))
  have up : w571252 D J (w047994 D ℂ *ᵥ v708981 b *ᵥ u) := ⟨v881710 _, w087246.v480196 P (by
    have := w374330 _ w105579
    rw [mulVec_add, w450018, zero_add] at this
    rw [w810378, v939934 (y := v708981 b *ᵥ y) (c := 0) (fun s v => by rw [← B.fix s v, ← B.w059037, (y2 s v).1, mulVec_neg]) w087246.1 w087246.v512875.1
      (by rw [this, zero_smul]) (by rw [w374330 _ w087246.v512875, zero_smul]) (by simp)]
    simp)⟩
  refine ⟨t1, fun χ v => by linarith [w573381 χ, up.v494659 v, B.v229546 (χ := χ) U], ?_⟩
  have := A.v527400 (w412334 D J) up.1
  rw [up.2, mulVec_zero, mulVec_zero, eq_sub_of_add_eq (show w047994 D ℂ *ᵥ v708981 b *ᵥ u + _ = _ by
    simpa only [B.v918797 U, zero_add] using v989340 (D := D) (v708981 b *ᵥ u)), mulVec_sub, w085426, A.fix _ (w066881 _), mulVec_sub, (w452417 U).2.1,
    (w730162 (w066881 _)).2.1, sub_zero] at this
  exact this.symm
omit h in
theorem w462018 {X : w427199 n ℂ} (h : ∀ (c : ℂ) x, x ≠ 0 → X *ᵥ x = c • x → 1 ≤ ‖c‖) : 1 ≤ ‖X.det‖ := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun z : ℂ => 1 ≤ ‖z‖) _ (fun a b u v => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le u v) norm_one.ge
    fun c u => ?_
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly X c).symm.trans (Polynomial.isRoot_of_mem_roots u))
  exact h c x x0 ((sub_eq_zero.1 (sub_mulVec _ _ x ▸ e)).symm.trans (funext fun i => by simp [scalar_apply, mulVec_diagonal]))
def v556037 (D : w194980 n) (J : w295602 n ℝ) : w427199 n ℂ := (2 : ℂ)⁻¹ • (ad D.L ℂ (w412334 D J) - 1) * ad D.L ℂ (w412334 D J) * v132881 D ℂ
def w087246 (D : w194980 n) (J : w295602 n ℝ) : w427199 n ℂ := -(ad D.L ℂ (w412334 D J) * w047994 D ℂ)
theorem w756253 (B : w509195 D b) : 1 ≤ ‖(1 + w087246 D J * (v708981 b - 1)).det‖ := w462018 fun c x x0 e => by
  have P : w704041 D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  by_cases c1 : c = 1
  · rw [c1, norm_one]
  have w942729 : ∀ (c : ℂ) x, w915289 D J x → w915289 D J (c • x) := fun c x u => ⟨Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rw [add_mulVec, one_mulVec, w087246, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at e
  have u : w915289 D J x := by
    have := w942729 (1 - c)⁻¹ _ (w093938 h (v881710 ((v708981 b - 1) *ᵥ x))).1
    rwa [show _ *ᵥ _ *ᵥ _ = (1 - c) • x by linear_combination (norm := module) -e, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm c1))] at this
  rw [sub_mulVec, one_mulVec, mulVec_sub, (w452417 u.1).2.1, mulVec_sub, u.2] at e
  have v := (w093938 h (v881710 (v708981 b *ᵥ x))).2
  have k := B.v229546 (χ := h.2.2.1.choose) u.1
  rw [show w047994 D ℂ *ᵥ v708981 b *ᵥ x = (w047994 D ℂ *ᵥ v708981 b *ᵥ x + ad D.L ℂ (w412334 D J) *ᵥ w047994 D ℂ *ᵥ v708981 b *ᵥ x) + c • x by
    linear_combination (norm := module) e] at k
  have u' := w942729 c x u
  generalize _ + ad D.L ℂ (w412334 D J) *ᵥ _ = z at v k
  rw [w810378, star_add, w512220, add_mulVec, mulVec_add, mulVec_add, v939934 (c := 0) (fun _ => w991370 h) v.1 u'.v512875.1 (by rw [v.2, zero_smul])
    (by rw [u'.v512875.2, zero_smul]) (by simp), v939934 (c := -1) (fun _ => w991370 h) u'.1 v.v512875.1 (by rw [u'.2, neg_one_smul])
    (by rw [v.v512875.2, neg_one_smul]) (by norm_num), add_zero, zero_add, dotProduct_add, add_im, ← w810378, ← w810378, w230939] at k
  have := v.v494659 P
  have := lt_of_not_ge (mt (u.v480196 P) x0)
  exact (one_le_sq_iff_one_le_abs _).1 (by nlinarith) |>.trans (abs_norm c).le
theorem w576756 (B : w509195 D b) : (1 + (v556037 D J + w087246 D J + w260135 D ℂ) * (v708981 b - 1)).det = (1 + v556037 D J * (v708981 b - 1)).det * (1 + w087246 D J * (v708981 b - 1)).det := by
  have w617143 : v556037 D J * (v708981 b - 1) * w087246 D J = 0 := w231635 fun v => by
    have u := neg_mem (w976621 (w745922 h) (v881710 v))
    simp only [v556037, w087246, ← mulVec_mulVec, neg_mulVec, sub_mulVec (v708981 b), one_mulVec, mulVec_sub (v132881 D ℂ), B.v918797 u, (w452417 u).1, sub_zero,
      mulVec_zero, zero_mulVec]
  have w020316 : (v708981 b - 1) * w260135 D ℂ = 0 := w231635 fun v => by rw [← mulVec_mulVec, sub_mulVec, B.fix _ (w066881 v), one_mulVec, sub_self, zero_mulVec]
  generalize v708981 b - 1 = c at w617143 w020316
  rw [show 1 + (v556037 D J + w087246 D J + w260135 D ℂ) * c = (1 + v556037 D J * c) * (1 + w087246 D J * c) * (1 + w260135 D ℂ * c) by
    linear_combination (norm := noncomm_ring) -(w617143 * c * (1 + w260135 D ℂ * c)) - (v556037 D J + w087246 D J) * w020316 * c, det_mul, det_mul,
    det_one_add_mul_comm (w260135 D ℂ), w020316, add_zero, det_one, mul_one]
theorem w375192 (cone : w964983.w731612) : ∃ C : ℝ, ∀ a b J', w509195 D a → w509195 D b → a * b = 1 → J' ∈ w686899 D J → v132881 D ℂ *ᵥ v708981 a *ᵥ w412334 D J = w412334 D J' →
    1 ≤ ‖(1 + v556037 D J * (v708981 b - 1)).det‖ ∧ ‖J'‖ ≤ C * ‖(1 + v556037 D J * (v708981 b - 1)).det‖ ^ 2 := by
  obtain ⟨m, L', α, β, A⟩ := v179057 D
  obtain ⟨c1, -, -, -, C, _, c2, -⟩ := cone ⟨m, L', _, A.w715738 h⟩
  obtain ⟨K, -, k⟩ := ((w246276 ℝ α).mulVecLin.domRestrict (G D ℝ 0 ⊓ ⨅ z ∈ {z ∈ G D ℝ 0 | w246276 ℝ α *ᵥ z = 0},
    LinearMap.ker (dotProductBilin ℝ ℝ z ∘ₗ (w825663 D.L ℝ).mulVecLin))).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun ⟨d, d0, d1⟩ q => by
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at d1
      exact Subtype.ext (A.w684624 h d0 q (d1 _ ⟨w579066, A.w661122⟩) (d1 _ ⟨d0, q⟩)))
  refine ⟨‖J‖ + K * (C + ‖w246276 ℝ α *ᵥ J‖), fun a b J' w274932 Ab e p f => ?_⟩
  have w085426 : w246276 ℂ α * w246276 ℂ β = 1 := by rw [← w675402, A.inv, w568596]
  have w450000 : ∀ v, v132881 D ℂ * ad D.L ℂ (w246276 ℂ β *ᵥ w246276 ℂ α *ᵥ v - v) = 0 := fun v => A.w331445.1 (by rw [mulVec_sub, A.w676887, sub_self])
  have t : ∀ a b, w509195 D a → a * b = 1 → w246276 ℂ α * v708981 a * w246276 ℂ β * w246276 ℂ α = w246276 ℂ α * v708981 a := fun a b u e => w231635 fun v => by
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, A.w331445, (w302944 u.hm).w819044 (g' := v708981 b) (by rw [← w024719, e, w178345])]
    refine w231635 fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← u.w607316, mulVec_mulVec _ (v132881 D ℂ) (ad D.L ℂ _), w450000, zero_mulVec, mulVec_zero,
      mulVec_zero, zero_mulVec]
  have t1 := t a b w274932 e
  have st : (w246276 ℂ α * v708981 a * w246276 ℂ β).map star = w246276 ℂ α * v708981 a * w246276 ℂ β := by ext; simp [mul_apply, w246276, v708981]
  have w136914 : w246276 ℂ α * v708981 a * w246276 ℂ β * (w246276 ℂ α * v708981 b * w246276 ℂ β) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, Matrix.mul_assoc _ (v708981 a), ← w024719, e, w178345, Matrix.mul_one, w085426]
  have am : ∀ J, w246276 ℂ α *ᵥ w412334 D J = -I • v337716 (w246276 ℝ α *ᵥ J) := fun J => by
    rw [w412334, mulVec_sub, mulVec_smul, mulVec_smul, A.w661122, smul_zero, sub_zero, w801708, ← w310194 ofRealHom]; rfl
  have d1 : (1 + v556037 D J * (v708981 b - 1)).det = (1 + (w246276 ℂ α * v708981 b * w246276 ℂ β - 1) * w063846.pm ⟨m, L', _, A.w715738 h⟩ (w246276 ℝ α *ᵥ J)).det := by
    have e1 : v556037 D J = v556037 D J * w246276 ℂ β * w246276 ℂ α := w231635 fun v => by
      have := congrArg (· *ᵥ w412334 D J) (w450000 v)
      simp only [← mulVec_mulVec, w605519 _ (w412334 D J), mulVec_neg, (w717005 h _).1, zero_mulVec, neg_eq_zero, mulVec_sub, sub_eq_zero] at this
      simp only [v556037, ← mulVec_mulVec, this]
    have e2 : w246276 ℂ α * v556037 D J = w063846.pm ⟨m, L', _, A.w715738 h⟩ (w246276 ℝ α *ᵥ J) * w246276 ℂ α := w231635 fun v => by
      simp only [v556037, w063846.pm, w063846.w046811, pow_two, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, A.w198630, am, w758509]
      rw [mulVec_mulVec v, A.w551844]
      linear_combination (norm := module) I_mul_I • ((2 : ℂ)⁻¹ • ad L' ℂ (v337716 (w246276 ℝ α *ᵥ J)) *ᵥ ad L' ℂ (v337716 (w246276 ℝ α *ᵥ J)) *ᵥ w246276 ℂ α *ᵥ v)
    have t2 := t b a Ab (mul_eq_one_comm.1 e)
    generalize w246276 ℂ α * v708981 b * w246276 ℂ β = b' at t2
    rw [e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_sub, ← t2, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc b',
      ← Matrix.mul_assoc (w246276 ℂ α), e2, Matrix.mul_assoc _ (w246276 ℂ α), w085426, Matrix.mul_one, sub_mul, one_mul]
  have ay : (w246276 ℂ α * v708981 a * w246276 ℂ β) *ᵥ v337716 (w246276 ℝ α *ᵥ J) = v337716 (w246276 ℝ α *ᵥ J') := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    show -I • _ = -I • _
    rw [← mulVec_smul, ← am, ← am, mulVec_mulVec, t1, ← f, mulVec_mulVec _ _ (v132881 D ℂ), A.w551844, mulVec_mulVec])
  have hm : w954675 L' (w246276 ℂ α * v708981 a * w246276 ℂ β) := fun u => w231635 fun v => by
    rw [← mulVec_mulVec, ← A.w676887 u, ← A.w676887 v, ← A.w198630, ← mulVec_mulVec _ (ad L' ℂ _)]
    simp only [mulVec_mulVec _ (w246276 ℂ α * v708981 a * w246276 ℂ β) (w246276 ℂ α), t1]
    simp only [← mulVec_mulVec, w274932.w059037, A.w198630]
  generalize w246276 ℂ α * v708981 a * w246276 ℂ β = a' at st w136914 ay hm
  generalize w246276 ℂ α * v708981 b * w246276 ℂ β = b' at w136914 d1
  have w253539 := A.v357690 h (mem_connectedComponentIn h)
  have w223984 := A.v357690 h p
  have u := isUnit_det_of_right_inverse w136914
  have g := (c1 a' ⟨u, hm⟩ _ w253539 _ ⟨w223984, by rw [ay, sub_self, mulVec_zero]⟩).2.2
  obtain ⟨g1, g2, w731638, -⟩ := c2 _ w223984
  have nm := ZeroHomClass.bound_of_antilipschitz _ k ⟨J' - J, sub_mem (S := Submodule ℝ _) (w686899.v451400 p).1 h.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact fun z v => (A.w265582 h p).2 z v.1 v.2⟩
  replace nm : ‖J' - J‖ ≤ K * ‖w246276 ℝ α *ᵥ J' - w246276 ℝ α *ᵥ J‖ := nm.trans_eq (congrArg (K * ‖·‖) (mulVec_sub (w246276 ℝ α) J' J))
  have w144888 : ad L' ℂ (v337716 (w246276 ℝ α *ᵥ J)) * (ad L' ℂ (v337716 (w246276 ℝ α *ᵥ J)) * ad L' ℂ (v337716 (w246276 ℝ α *ᵥ J))) = -ad L' ℂ (v337716 (w246276 ℝ α *ᵥ J)) := by
    have := congrArg ofRealHom.mapMatrix (A.w715738 h).1
    rw [map_pow, map_neg, pow_three] at this
    rw [w108612]; exact this
  clear c1 c2 k
  have w451517 := w084195 (R := ℂ) (A.w715738 h)
  have w488808 := w003932 (L := L') (v337716 (w246276 ℝ α *ᵥ J))
  have w091031 : w825663 L' ℂ * b' = a'ᵀ * w825663 L' ℂ := by rw [← mul_one (a'ᵀ * _), ← w136914, ← mul_assoc, hm.w825663 w136914]
  rw [st, nonsing_inv_mul_cancel_right _ _ u] at g
  simp only [w964983.w595371, w063846.w825404, w063846.co, w063846.e2, w063846.pm, w063846.v132842, w063846.w046811, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w567354, mulVec_zero, smul_zero,
    sub_zero, star_zero, neg_zero, w611040, mul_zero, add_zero, mul_one] at g d1
  generalize ad L' ℂ (v337716 (w246276 ℝ α *ᵥ J)) = Y at g d1 w144888 w488808
  have pp : -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) * -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) := by
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, w144888, mul_neg]
    linear_combination (norm := module) I_mul_I • ((4 : ℂ)⁻¹ • (Y * Y))
  have w374330 : w825663 L' ℂ * (2 : ℂ)⁻¹ • (I • Y - Y * Y) = (-((2 : ℂ)⁻¹ • (I • Y + Y * Y)))ᵀ * w825663 L' ℂ := by
    simp only [transpose_neg, transpose_smul, transpose_add, transpose_mul, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
      mul_assoc, w488808, mul_neg, ← mul_assoc Yᵀ (w825663 L' ℂ), neg_neg]
    module
  generalize -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = pl at g pp w374330
  generalize (2 : ℂ)⁻¹ • (I • Y - Y * Y) = pm at d1 w374330
  have d2 : (1 + (b' - 1) * pm).det = (pl * a' * pl + (1 - pl)).det := mul_left_cancel₀ w451517 (by
    rw [show pl * a' * pl + (1 - pl) = 1 + pl * (a' - 1) * pl by linear_combination (norm := noncomm_ring) pp, det_one_add_mul_comm _ pl,
      ← mul_assoc pl, pp, ← det_mul, ← det_transpose (1 + pl * _), mul_comm (det _), ← det_mul]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
    exact congrArg det (by linear_combination (norm := noncomm_ring) w091031 * pm + (a'ᵀ - 1) * w374330))
  rw [pp, add_sub_cancel, det_one, norm_one, ← d2, ← d1, ← pow_two] at g
  have δ0 := norm_nonneg (1 + v556037 D J * (v708981 b - 1)).det
  generalize ‖(1 + v556037 D J * (v708981 b - 1)).det‖ = δ at g δ0
  have w930011 : 1 ≤ δ ^ 2 := by nlinarith
  have a1 : ‖w246276 ℝ α *ᵥ J'‖ ≤ C * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right w731638 (sq_nonneg δ)
    rwa [mul_assoc, g, mul_one] at this
  have a2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 (le_mul_of_one_le_right (norm_nonneg (w246276 ℝ α *ᵥ J)) w930011))) K.2
  exact ⟨by nlinarith, by
    linarith [norm_le_insert' J' J, le_mul_of_one_le_right (norm_nonneg J) w930011, show (K : ℝ) * _ ≤ K * _ from a2]⟩
end w175273.v071449
