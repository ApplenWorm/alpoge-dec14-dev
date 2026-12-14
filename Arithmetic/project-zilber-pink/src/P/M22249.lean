import P.M23094
import P.M08509
import P.M34315
import P.M79974
import P.M06449

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.W.w038967
open Matrix Finset w581521 w581521.L w060607 w581521.w569026 w581521.w569026.w002806 w581521.w569026.v747052 Filter
open w399838.w930260 (Sc w873665 w718058 w448817 w428210)
open w581521.W (w039537 w093127 Pair)
open w581521.w926680 (w704127)
section
variable {K a b c : Type} [Field K] {R i k : ℕ} {x y : K} {M M' : Matrix a b K}
def Z (R k : ℕ) (x : K) : Prop := w123946 (w857491^[4 * k] R) x
def w935529 (R k : ℕ) (M : Matrix a b K) : Prop := ∀ i j, Z R k (M i j)
theorem v512875 (h : w123946 (w857491^[4] (w857491^[4 * k] R)) x) : Z R (k + 1) x := by rwa [← Function.iterate_add_apply, add_comm] at h
theorem Z.up (h : Z R i x) (e : i ≤ k := by omega) : Z R k x := w758391 h (w761155 (by omega) R)
theorem w935529.up (h : w935529 R i M) (e : i ≤ k := by omega) : w935529 R k M := fun u v => (h u v).up e
theorem Z.v078602 {s : Finset a} {f : a → K} (n : #s ≤ R) (h : ∀ j, Z R k (f j)) : Z R (k + 1) (∑ j ∈ s, f j) :=
  v512875 (w430289 (n.trans (w180749 _ R)) fun j _ => h j)
theorem w935529.v078602 {s : Finset c} {f : c → Matrix a b K} (n : #s ≤ R) (h : ∀ j, w935529 R k (f j)) : w935529 R (k + 1) (∑ j ∈ s, f j) := fun u v =>
  Matrix.sum_apply u v s f ▸ Z.v078602 n fun j => h j u v
theorem w385420 {m : ℕ} {M : w427199 m ℚ} (h : (w930260.w943200 M).p R) : w935529 R k (w093127 M) := fun u v => Z.up (i := 0) (_root_.w399838.K.w891315.w174985 (Rat.castHom ℝ) (w718058 (h u v)))
variable (g : w524132 R)
include g
theorem v224196 (k : ℕ) : 2 ≤ w857491^[k] R := le_trans (le_trans (by norm_num) g) (w180749 k R)
theorem v458770 {z : ℤ} (h : |z| ≤ 2) : Z R k (z : K) := have := v224196 g (4 * k); w511838 (by omega) (by omega)
theorem Z.add (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x + y) := v512875 (w467931 h h' (v224196 g _))
theorem Z.mul (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x * y) := v512875 (w722621 h h' (v224196 g _))
theorem w935529.add (h : w935529 R k M) (h' : w935529 R k M') : w935529 R (k + 1) (M + M') := fun u v => (h u v).add g (h' u v)
theorem w935529.smul (h : Z R k x) (h' : w935529 R k M) : w935529 R (k + 1) (x • M) := fun u v => h.mul g (h' u v)
theorem w935529.v122109 [DecidableEq a] : w935529 R k (1 : Matrix a a K) := fun u v => by
  rw [one_apply]
  split_ifs
  exacts [by simpa using v458770 (K := K) g (z := 1) (by simp), by simpa using v458770 (K := K) g (z := 0) (by simp)]
variable {n : ℕ} (l : n ≤ R)
include l
theorem v580090 {u v : Fin n → K} (p : ∀ j, Z R k (u j)) (r : ∀ j, Z R k (v j)) : Z R (k + 2) (∑ j, u j * v j) :=
  Z.v078602 ((card_fin n).trans_le l) fun j => (p j).mul g (r j)
theorem w935529.mul {A : Matrix a (Fin n) K} {C : Matrix (Fin n) c K} (h : w935529 R k A) (h' : w935529 R k C) : w935529 R (k + 2) (A * C) :=
  fun u v => v580090 g l (h u) (h' · v)
theorem w935529.det {A : w427199 n K} (h : w935529 R k A) : Z R (k + 3) A.det := by
  rw [det_apply']
  refine v512875 (w430289 ?_ fun σ _ => Z.mul g (v458770 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; simp))
    (v512875 (w924825 (((card_fin n).trans_le l).trans (w180749 _ R)) fun j _ => h _ j)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ((Nat.factorial_le l).trans (w414567 R)).trans (w761155 (k := 1) (by omega) R)
theorem w935529.v308409 {A : w427199 n K} (h : w935529 R k A) : w935529 R (k + 4) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine w935529.smul g (w128281 (h.det g l)) fun x y => adjugate_apply A x y ▸ w935529.det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using v458770 (K := K) g (z := 1) (by simp), by simpa using v458770 (K := K) g (z := 0) (by simp), h u v]
omit l
variable {L : w148367 n} (s : v721114 L R)
include s
theorem w687494 (u v w) : Z R k (L.c u v w : K) := w511838 ((s.2 u v w).trans (Nat.cast_le.2 (w180749 _ R))) (one_le_two.trans (v224196 g _))
theorem w591608 {v : w295602 n K} (h : ∀ j, Z R k (v j)) : w935529 R (k + 2) (ad L K v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using v580090 g s.1 h fun j => w687494 g s j x y
theorem w248882 : w935529 R 3 (w825663 L K) := fun u v => by
  simpa [w825663, trace, mul_apply] using Z.v078602 (s := univ) ((card_fin n).trans_le s.1) fun x => v580090 (K := K) (k := 0) g s.1 (w687494 g s u x) (w687494 g s v · x)
end

theorem w722376 {n : ℕ} {M : w427199 n ℝ} (h : M.PosDef) (x : w295602 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
theorem w771377 {m R : ℕ} (g : w524132 R) (l : m ≤ R) {Q b : w427199 m ℝ} (h : Q.PosDef) (p : w935529 R 20 Q) (r : w935529 R 20 b) :
    ∃ C : ℕ, C ≤ A 1 R ∧ ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  have w085426 : ∀ x : ℝ, Z R 24 x → |x| ≤ (w857491^[96] R + 1 : ℕ) := fun x e => by
    rw [Nat.cast_succ, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact (_root_.w399838.K.w891315.w085240 _ _ (_root_.w399838.K.w891315.w174985 Complex.ofRealHom e)).1
  have t := v224196 g 96
  have l' := l.trans (w180749 96 R)
  refine ⟨(w857491^[96] R + 1) ^ 4, (v049081 (x := w857491^[96] R) (by omega) (by omega)).trans
    ((Function.iterate_succ_apply' _ _ _).ge.trans (w461592 g (k := 97))), fun u => ?_⟩
  have q0 : 0 ≤ u ⬝ᵥ Q *ᵥ u := h.posSemidef.dotProduct_mulVec_nonneg u
  have k := fun i => (w722376 h u i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (w085426 _ (p.v308409 g l i i))) q0)
  replace r := fun i j => w085426 _ ((r i j).up (k := 24))
  replace l' : (m : ℝ) ≤ (w857491^[96] R + 1 : ℕ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_pow]
  have w744651 : (0 : ℝ) ≤ (w857491^[96] R + 1 : ℕ) := Nat.cast_nonneg _
  clear w085426 t p
  generalize ((w857491^[96] R + 1 : ℕ) : ℝ) = T, u ⬝ᵥ Q *ᵥ u = S at *
  have s : ∀ (f : Fin m → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ T * c := fun f c c0 e =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => e i).trans (by
      rw [card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l' c0))
  refine (s _ (T * (T * (T * S))) (by positivity) fun i => ?_).trans_eq (by ring)
  rw [mulVec, dotProduct, mul_sum]
  refine s _ _ (by positivity) fun j => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (r i j) (abs_le.2 ⟨by linarith [k i, k j, sq_nonneg (u i + u j), add_sq (u i) (u j)],
    by linarith [k i, k j, sq_nonneg (u i - u j), sub_sq (u i) (u j)]⟩) (abs_nonneg _) w744651
theorem w485833 {b : ℕ} (A : w427199 b ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem v376252 {n m : ℕ} {ρ B : Fin n → w427199 m ℚ} (h : ∑ k, ρ k * B k = 1) : ∑ k, ρ k * ((ρ k)ᵀ * (∑ k, ρ k * (ρ k)ᵀ)⁻¹) = 1 := by
  simp only [← Matrix.mul_assoc]
  rw [← sum_mul]
  refine mul_nonsing_inv _ (Ne.isUnit fun z => ?_)
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have := congrArg (v ⬝ᵥ ·) e
  simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_zero, mulVec_transpose, dotProduct_mulVec] at this
  have k := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => mul_self_nonneg ((v ᵥ* ρ k) j)).1 this
  refine v0 ((vecMul_one v).symm.trans ?_)
  rw [← h, vecMul_sum]
  exact sum_eq_zero fun j m => by rw [← vecMul_vecMul, dotProduct_self_eq_zero.1 (k j m), zero_vecMul]

variable [Sc] {D : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ} {y : w295602 D.n ℝ}
theorem v952775 (M : ℕ) : w930260.w588642 (w930260.w943200 M) (w930260.w943200 ((M.factorial + 1 + (M + 1) * M) * 20 + (M + M + M + M * M * M.factorial ^ 2 * M * M))) 99 :=
  inferInstance
theorem den (ψ a y z t e) {B : Fin D.n → w427199 m ℚ} (h : ∑ k, ρ k * B k = 1) : w930260.w213904 (w873665 ρ ψ a y z t e) 3 w930260.w943200 fun N : ℕ => ∃ B : Fin D.n → w427199 m ℚ, ∑ k, ρ k * B k = 1 ∧
    (((∀ k u v, (ρ k u v).den ∣ N.factorial) ∧ ∀ k u v, (B k u v).den ∣ N.factorial) ∧ (∀ k u v, (e k u v).den ∣ N.factorial) ∧
      ∀ u v, (ψ u v).den ∣ N.factorial) ∧ (∀ u v, (ψ⁻¹ u v).den ∣ N.factorial) ∧ (∀ u v, (a u v).den ∣ N.factorial) ∧
        ∀ u v, ((w825663 D.L ℚ)⁻¹ u v).den ∣ N.factorial :=
  .w095575 (j := 1) (((((eventually_all.2 fun k => w485833 (ρ k)).and (eventually_all.2 fun k => w485833 (B k))).and
    ((eventually_all.2 fun k => w485833 (e k)).and (w485833 ψ))).and ((w485833 ψ⁻¹).and ((w485833 a).and (w485833 (w825663 D.L ℚ)⁻¹)))).exists.imp
      fun _ k => ⟨B, h, k⟩) fun R g s => by
    have d := (w428210.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have o : ∀ {n} {M : w427199 n ℚ}, w935529 R 9 M → ∀ u v, (M u v).den ∣ (A 1 R).factorial := fun h u v =>
      Nat.dvd_factorial (Rat.den_pos _) (w448817 (w758391 (h u v) (w461592 g))).2
    have q : ∀ {M : w427199 m ℚ}, (w930260.w943200 M).p R → w935529 R 0 M := fun h u v => w718058 (h u v)
    have r := fun k => q (s.2.2.1 k)
    have r' : ∀ k, w935529 R 0 (ρ k)ᵀ := fun k u v => r k v u
    exact ⟨_, le_rfl, _, v376252 h, ⟨⟨fun k => o (r k).up, fun k => o (w935529.mul g l (r' k).up ((w935529.v078602 ((card_fin _).trans_le d.1) fun k =>
      (r k).mul g l (r' k)).v308409 g l))⟩, fun k => o (q (s.2.2.2.2.2.2 k)).up, o (q s.2.2.2.1).up⟩, o ((q s.2.2.2.1).v308409 g l).up,
      o (q s.2.2.2.2.1).up, o ((w248882 g d).v308409 g d.1).up⟩
theorem w675814 (ρ : Fin D.n → w427199 m ℚ) (ψ a z t e) (h : y ∈ D.X) : w930260.w213904 (w873665 ρ ψ a y z t e) 3 w930260.w943200 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (of fun k l => (w093127 (ρ k) * w093127 (ρ l)).trace) *ᵥ u| ≤ C * (u ⬝ᵥ D.w569409 y *ᵥ u) :=
  .w095575 (j := 1) (w747341 (w810138.w994896.w982392 (v286093.w716345 h)) _) fun R g s => by
    have d := (w428210.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have u := w591608 (k := 0) g d s.1.2.1
    refine w771377 g d.1 (v286093.w716345 h) ?_ fun k j => Z.up (Z.v078602 ((card_fin _).trans_le l) fun i =>
      w935529.mul (k := 0) g l (w385420 (s.2.2.1 k)) (w385420 (s.2.2.1 j)) i i)
    have := w935529.smul g (v458770 g (z := -1) (by simp)) (w935529.mul g d.1 ((w248882 g d).up (k := 6)) ((w935529.v122109 g).add g
      (w935529.smul g (v458770 g (z := 2) (by simp)) (u.mul g d.1 u))))
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, Int.cast_ofNat, ← sq] at this
    exact this.up
theorem w993282 (ρ : Fin D.n → w427199 m ℚ) (ψ a y z t e) : w930260.w213904 (w873665 ρ ψ a y z t e) 3 w930260.w943200 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (w093127 a * w093127 a) *ᵥ u| ≤ C * (u ⬝ᵥ (1 : w427199 m ℝ) *ᵥ u) :=
  .w095575 (j := 1) (w747341 (w810138.w994896.w982392 .one) _) fun _ g s =>
    w771377 g s.2.1 .one (w935529.v122109 g) (w935529.mul (k := 18) g s.2.1 (w385420 s.2.2.2.2.1) (w385420 s.2.2.2.2.1))
theorem w343542 (p : Pair D m ρ ψ a z t e) (hy : y ∈ D.X) (f : ∀ i, w039537 (t i) y = y) : w930260.w213904 (w873665 ρ ψ a y z t e) 3 w930260.w943200 fun q : ℚ => 0 < q ∧
    ∀ i, ∀ v ∈ D.pp y, w039537 (t i) v = v → (v647467 ρ v ^ 2 * w093127 (e i)).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) :=
  .w095575 (j := 1) (w277343 p hy f) fun R g s => by
    by_cases o : ∀ i, ∀ v ∈ D.pp y, w039537 (t i) v = v → v = 0
    · have := one_le_two.trans ((v224196 g 0).trans (w461592 g))
      exact ⟨1, ⟨this, this⟩, one_pos, fun i v a b => by simp [o i v a b, v647467]⟩
    push Not at o
    obtain ⟨i, _, ⟨w, rfl⟩, w277002, c0⟩ := o
    refine (w277343 p hy f).imp fun q h => ⟨w448817 ?_, h⟩
    have d := (w428210.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have c : w093127 (t i) * ad D.L ℝ y = ad D.L ℝ y * w093127 (t i) :=
      (w381899 (p.inv i).1.2.2 y).trans (congrArg (ad D.L ℝ · * _) (f i))
    have tt : w093127 (t i) * w093127 (t i) = 1 := ((Rat.castHom ℝ).mapMatrix.map_mul _ _).symm.trans (by rw [(p.inv i).2.1, map_one])
    have w966821 := w935529.mul g d.1 (w591608 (k := 0) g d s.1.2.1) ((w935529.v122109 g).add g (w385420 (s.1.2.2 i)))
    have fx : w093127 (t i) * (ad D.L ℝ y * (1 + w093127 (t i))) = ad D.L ℝ y * (1 + w093127 (t i)) := by
      rw [← mul_assoc, c, mul_assoc, mul_add, mul_one, tt, add_comm]
    obtain ⟨k, n⟩ : ∃ k, (ad D.L ℝ y * (1 + w093127 (t i))) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra! z
      have := congrArg (· *ᵥ w) (show ad D.L ℝ y * (1 + w093127 (t i)) = 0 from Matrix.ext fun u v =>
        congrFun ((mulVec_single_one _ v).symm.trans (z v)) u)
      simp only [mul_add, mul_one, ← c, add_mulVec, ← mulVec_mulVec, zero_mulVec] at this
      exact c0 (funext fun j => add_self_eq_zero.1 (congrFun ((congrArg (ad D.L ℝ y *ᵥ w + ·) w277002.symm).trans this) j))
    have mv : (ad D.L ℝ y * (1 + w093127 (t i))) *ᵥ Pi.single k 1 ∈ D.pp y := ⟨_, (mulVecLin_apply _ _).trans (mulVec_mulVec _ _ _)⟩
    have w011396 : ∀ j, Z R 4 (((ad D.L ℝ y * (1 + w093127 (t i))) *ᵥ Pi.single k 1) j) := fun j => by rw [mulVec_single_one]; exact w966821 j k
    have e1 := h.2 i _ mv ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) fx))
    generalize (ad D.L ℝ y * (1 + w093127 (t i))) *ᵥ Pi.single k 1 = v at n mv w011396 e1
    have w450000 : v ⬝ᵥ w825663 D.L ℝ *ᵥ v ≠ 0 := (w568010 ((w576490 hy).1 mv) v).symm.trans_ne ((v286093.w716345 hy).dotProduct_mulVec_pos n).ne'
    have w283547 : w935529 R 6 (v647467 ρ v) := w935529.v078602 ((card_fin _).trans_le d.1) fun j => w935529.smul g (w011396 j) (w385420 (s.2.2.1 j))
    have w617143 : Z R 11 (v647467 ρ v ^ 2 * w093127 (e i)).trace := sq (v647467 ρ v) ▸ Z.v078602 ((card_fin _).trans_le l) fun j =>
      w935529.mul g l (w283547.mul g l w283547) (w385420 (s.2.2.2.2.2.2 i)) j j
    have w020316 : Z R 11 (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := Z.up (v580090 (k := 6) g d.1 (fun j => (w011396 j).up) fun j =>
      v580090 g d.1 (fun u => (w248882 g d j u).up) w011396)
    obtain ⟨P, p0, p1, p2, w042049⟩ := w758391 (w617143.mul g (w128281 w020316)) (w461592 g)
    rw [e1, mul_inv_cancel_right₀ w450000] at w042049
    exact ⟨P, p0, p1, p2, (Rat.castHom ℝ).injective (((Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).symm.trans w042049).trans
      (map_zero _).symm)⟩
open w930260 (w588642 w779882) in
theorem fin {n N w684624 w032096 C₁ C₂ i j j' k : ℕ} {w130284 : Fin 2 → ℕ} (bN : w588642 (w873665 ρ ψ a y z t e) (w930260.w943200 N) 3) (w747348 : w588642 (w873665 ρ ψ a y z t e) (w930260.w943200 C₁) 3)
    (w583709 : w588642 (w873665 ρ ψ a y z t e) (w930260.w943200 C₂) 3) (w007793 : w588642 ((w930260.w943200 n).v873474 .top) (w930260.w943200 w684624) i) (w925231 : w588642 (w930260.w943200 (n * n)) (w930260.w943200 w032096) j)
    (w320200 : ∀ u, w588642 ((w930260.w943200 D).v873474 (w930260.w943200 (t u))) (w930260.w943200 (w130284 u)) j') (l : 99 + (i + j + j' + 3) ≤ k) :
    w588642 ((w873665 ρ ψ a y z t e).v873474 (w930260.w943200 n))
      (w930260.w943200 ((N.factorial + 1 + (w684624 + 1) * w032096) * 20 + (w130284 0 + w130284 1 + C₁ + n * n * N.factorial ^ 2 * C₂ * m))) k := ⟨fun R s => by
  have u : ∀ {x h : ℕ}, x ≤ w779882 h R → h ≤ i + j + j' + 3 → x ≤ w779882 (i + j + j' + 3) R := fun p q => p.trans (w930260.w894628 q le_rfl)
  have h1 := u (bN.le R s.1) (by omega)
  have h2 := u (w747348.le R s.1) (by omega)
  have h3 := u (w583709.le R s.1) (by omega)
  have h4 := u (w007793.le R ⟨s.2, trivial⟩) (by omega)
  have h5 := u (le_trans (w925231.le _ (((Nat.mul_le_mul s.2 s.2).trans (w930260.w857491 R).2.1).trans (w930260.w641148 R).1)) (w930260.w317782 j 1 R).ge) (by omega)
  have w911673 := fun v => u ((w320200 v).le R ⟨s.1.1.1.1, s.1.1.2.2 v⟩) (by omega)
  have h7 := u (h := 0) s.2 (by omega)
  have w376869 := u (h := 0) s.1.2.1 (by omega)
  refine le_trans ?_ ((w930260.w317782 _ _ R).ge.trans (w930260.w894628 l le_rfl))
  generalize w779882 (i + j + j' + 3) R = M at h1 h2 h3 h4 h5 w911673 h7 w376869
  refine le_trans ?_ ((v952775 M).le M le_rfl)
  have := Nat.factorial_le h1
  have := w911673 0
  have := w911673 1
  show _ ≤ _
  gcongr⟩

end w399838.W.w038967
