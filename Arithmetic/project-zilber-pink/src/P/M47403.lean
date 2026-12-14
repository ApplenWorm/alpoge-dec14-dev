import P.M06423
import P.M64456
import P.M42457
import P.M43568
import P.M13423
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
scoped notation:max "𝐐[" D ", " y "]" => N.A.w553413 (N.w931005.w374330 D) (N.w931005.v401834 D y)
variable {n : ℕ} {D : w063846} {x y u v h : w295602 D.n ℝ} {g : w427199 D.n ℝ} {P : w473129 D.n} {T : ℝ}

theorem w564210 (y v : w295602 D.n ℝ) : w770535 D y v = 𝐐[D, y] v v := (w128473 y v v).symm
theorem w530703 (D : w063846) : w271337 D := N.w931005.w293545 w221325 w526682 w712743 N.w303720.w638194
  (N.w490972.w840543 w172982 w337615 (N.w593959.w059429 w172982 w337615) N.w303720.w638194)
theorem w130284 (h : y ∈ D.X) : w111766 (w374330 D) (v401834 D y) := w094945 (w915505 h)

theorem w968726 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) + 1 ≤ T ^ n := by
  have : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast l.trans_lt Nat.lt_two_pow_self
  exact this.trans (pow_le_pow_left₀ zero_le_two t n)
theorem w548571 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) ≤ T ^ n := by linarith [w968726 l t]
theorem w487574 (t : 2 ≤ T) {i j : ℕ} (l : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ (by linarith) l
theorem w533347 (t : 2 ≤ T) {i : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ i) : a + b ≤ T ^ (i + 1) := by
  have : 0 ≤ T ^ i := by positivity
  rw [pow_succ]
  nlinarith
theorem w052607 (t : 2 ≤ T) {i j : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul k l z (by positivity)
theorem w657858 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) {A : w427199 m ℝ} (k : ∀ i j, |A i j| ≤ T) : |A.det| ≤ T ^ (n * n + n) := by
  have := det_le (abv := AbsoluteValue.abs) k
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans this (w052607 t ?_ (w487574 t l) (by positivity))
  have e : (m.factorial : ℝ) ≤ m ^ m := by exact_mod_cast m.factorial_le_pow
  exact e.trans ((pow_le_pow_left₀ m.cast_nonneg (w548571 l t) m).trans ((pow_mul T n m).ge.trans (w487574 t (by gcongr))))
theorem w955569 {r : ℝ} (k : ∃ m : ℤ, r = m) (z : r ≠ 0) : 1 ≤ r ^ 2 := by
  obtain ⟨m, rfl⟩ := k
  exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 z)

@[simp] theorem w660928 (v : w295602 n ℤ) (i : Fin n) : w283547 v i = v i := Rat.cast_intCast _
theorem w454314 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : w295602 n ℤ) : w283547 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ w283547 v :=
  funext fun i => by simp [mulVec, dotProduct]
theorem w189024 : Function.Injective (w283547 (n := n)) := fun a b e => funext fun i => by simpa using congrFun e i
theorem w820682 : w825663 D.L ℝ = (w825663 D.L ℤ).map (Int.cast : ℤ → ℝ) := rfl
theorem w114744 (a b : w295602 D.n ℤ) : ⁅w283547 a, w283547 b⁆ = w283547 (ad D.L ℤ a *ᵥ b) := (congrArg (· *ᵥ w283547 b) (N.w931005.w737859 a)).trans (w454314 _ b).symm
theorem w668994 (a b : w295602 D.n ℤ) : w374330 D (w283547 a) (w283547 b) = (a ⬝ᵥ w825663 D.L ℤ *ᵥ b : ℤ) := by
  show w283547 a ⬝ᵥ w825663 D.L ℝ *ᵥ w283547 b = _
  rw [w820682, ← w454314]
  simp [dotProduct]
def w059000 (n : ℕ) : w295602 n ℤ →+ w295602 n ℝ := .mk' w283547 fun _ _ => funext fun _ => by simp
def w061356 (n : ℕ) : AddSubgroup (w295602 n ℝ) := (w059000 n).range
theorem w172850 (a : w295602 n ℤ) : w283547 a ∈ w061356 n := ⟨a, rfl⟩
theorem w274503 : u ∈ w061356 D.n → v ∈ w061356 D.n → ⁅u, v⁆ ∈ w061356 D.n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (w114744 a b).symm⟩
theorem w851700 : u ∈ w061356 D.n → v ∈ w061356 D.n → ∃ m : ℤ, w374330 D u v = m := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, w668994 a b⟩
theorem w243855 (A : w427199 n ℤ) {u : w295602 n ℝ} : u ∈ w061356 n → A.map (Int.cast : ℤ → ℝ) *ᵥ u ∈ w061356 n := by
  rintro ⟨a, rfl⟩
  exact ⟨_, w454314 A a⟩
theorem w675554 {c : ℝ} (k : ∃ m : ℤ, c = m) {u : w295602 n ℝ} (a : u ∈ w061356 n) : c • u ∈ w061356 n := by
  obtain ⟨m, rfl⟩ := k
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem a m
theorem w459611 {t : w427199 n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) : ∃ A : w427199 n ℤ, A.map (Int.cast : ℤ → ℝ) = (q : ℝ) • w093127 t := by
  choose c hc using k
  refine ⟨of fun i j => (t i j).num * c i j, Matrix.ext fun i j => ?_⟩
  have : (((t i j).num * c i j : ℤ) : ℚ) = q * t i j := by
    rw [hc i j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  show (((t i j).num * c i j : ℤ) : ℝ) = q * (t i j : ℝ)
  exact_mod_cast this
theorem w627196 {t : w427199 n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) {u : w295602 n ℝ} (a : u ∈ w061356 n) : (q : ℝ) • w093127 t *ᵥ u ∈ w061356 n := by
  obtain ⟨A, e⟩ := w459611 k
  rw [← smul_mulVec, ← e]
  exact w243855 A a

def w007793 (P : w473129 D.n) : Module.Basis (Fin D.n) ℝ (w295602 D.n ℝ) := .ofEquivFun (toLin'OfInv (w619373 P).1 (w619373 P).2)
theorem w012618 (x : w295602 D.n ℝ) (i : Fin D.n) : (w007793 P).repr x i = (w656176 ℝ P⁻¹ *ᵥ x) i := rfl
theorem w160612 (i : Fin D.n) : w007793 P i = w656176 ℝ P *ᵥ Pi.single i 1 := congrFun (Module.Basis.coe_ofEquivFun _) i
theorem w011331 (i : Fin D.n) : w007793 P i = w283547 (P.1ᵀ i) := (w160612 i).trans (funext fun j => by simp)
theorem w386199 (i : Fin D.n) : w007793 P i ∈ w061356 D.n := ⟨_, (w011331 i).symm⟩
theorem w188514 (a : u ∈ w061356 D.n) (i : Fin D.n) : ∃ m : ℤ, (w007793 P).repr u i = m :=
  let ⟨b, e⟩ := w243855 P⁻¹.1 a
  ⟨b i, (congrFun e i).symm.trans (w660928 b i)⟩
theorem w394273 (γ : w473129 D.n) (i : Fin D.n) : w007793 (γ * P) i = w656176 ℝ γ *ᵥ w007793 P i := by rw [w160612, w160612, mulVec_mulVec, w283727]
theorem w137100 (c : w295602 D.n ℝ) : w656176 ℝ P *ᵥ c = ∑ i, c i • w007793 P i := by
  rw [← (w007793 P).sum_repr (w656176 ℝ P *ᵥ c)]
  simp only [w012618, mulVec_mulVec, (w619373 P).2, one_mulVec]
def w833574 (P : w473129 D.n) (i : Fin D.n) : w295602 D.n ℝ := w283547 ((w825663 D.L ℤ).adjugate *ᵥ P⁻¹.1 i)
def v231836 (D : w063846) : ℝ := ((w825663 D.L ℤ).det : ℤ)
theorem w389470 : v231836 D = (w825663 D.L ℝ).det := (Int.castRingHom ℝ).map_det _
theorem w751175 : v231836 D ≠ 0 := w389470.trans_ne (w084195 D.mem)
theorem w442283 (x : w295602 D.n ℝ) (i : Fin D.n) : w374330 D x (w833574 P i) = v231836 D * (w007793 P).repr x i := by
  rw [w012618]
  show x ⬝ᵥ w825663 D.L ℝ *ᵥ w283547 _ = _
  rw [w820682, ← w454314, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [dotProduct, mulVec, v231836, Finset.mul_sum, w660928, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem w638486 (a : N.v298013 D g) (u v : w295602 D.n ℝ) : g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆ := w954675.w059037 a.2 u v
theorem w699579 (a : N.v298013 D g) (u v : w295602 D.n ℝ) : w374330 D (g *ᵥ u) (g *ᵥ v) = w374330 D u v := by
  show (g *ᵥ u) ⬝ᵥ w825663 D.L ℝ *ᵥ g *ᵥ v = u ⬝ᵥ w825663 D.L ℝ *ᵥ v
  rw [← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w954675.w825663 a.2 (mul_nonsing_inv _ a.1)]
theorem w794291 (a : N.v298013 D g) (y v : w295602 D.n ℝ) : v401834 D (g *ᵥ y) (g *ᵥ v) = g *ᵥ v401834 D y v := by
  rw [(w530703 D).w456816, (w530703 D).w456816, mulVec_add, mulVec_smul, w638486 a, w638486 a]
theorem w187285 (a : N.v298013 D g) (y u v : w295602 D.n ℝ) : 𝐐[D, g *ᵥ y] (g *ᵥ u) (g *ᵥ v) = 𝐐[D, y] u v := by
  rw [w111766.w128473, w111766.w128473, w794291 a, w699579 a]
theorem w655173 (a : N.v298013 D g) (v : w295602 D.n ℝ) : ∃ u, g *ᵥ u = v := ⟨g⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]⟩
theorem w873925 {l : w427199 D.n ℚ} (a : D.v463352 D l) : w964983.w379299 D (w093127 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (w984431 a).1.1), w381899 a.2.2⟩, a.2.2.2⟩
theorem w314604 {M : ℕ} {γ : w473129 D.n} (a : γ ∈ D.w499190 M) : w964983.w379299 D (w656176 ℝ γ) :=
  have b := ((w229411 D M).1 γ).1 a
  ⟨⟨isUnit_det_of_right_inverse (w619373 γ).1, w787498 b.1⟩, fun _ => v286093.w688049 b.1⟩

theorem w544884 (h : y ∈ w715738 D.L) : 𝐐[D, y] y y ≤ D.n := by
  obtain ⟨k, a, b⟩ := R.w075301 (e := -(ad D.L ℝ y * ad D.L ℝ y)) (by
    rw [neg_mul_neg, mul_assoc, ← pow_three, h.1, mul_neg])
  rw [w111766.w128473, show v401834 D y y = y from w805931, show w374330 D y y = _ from w891079 y y, ← trace_neg, b]
  exact_mod_cast a.trans_eq (Fintype.card_fin _)
theorem v387518 {θ : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ} (C : w111766 (w374330 D) θ) (x v : w295602 D.n ℝ) :
    𝐐[D, x] v v ≤ (1 + 2 * w553413 (w374330 D) θ x x) * w553413 (w374330 D) θ v v := by
  have k : ∀ u, |w374330 D u u| ≤ w553413 (w374330 D) θ u u := fun u => abs_le_of_sq_le_sq' ((C.w433707 u u).trans_eq (pow_two _).symm) (C.w374192 u) |> abs_le.2
  have e := C.v308409 x v ⁅x, v⁆
  rw [w111766.w128473, (w530703 D).w456816, map_add, map_smul, smul_eq_mul]
  linarith [abs_le.1 (k v), abs_le.1 (k ⁅x, v⁆), C.v840495 x v]

variable (D) in
def w676976 (x : w295602 D.n ℝ) (P : w473129 D.n) (T : ℝ) : Prop := x ∈ D.X ∧ 2 ≤ T ∧ ∀ i, 𝐐[D, x] (w007793 P i) (w007793 P i) ≤ T
theorem w676976.w717044 (s : w676976 D x P T) {Z : ℕ} (l : T ≤ Z) : w739545 D Z x := ⟨s.1, fun a a0 => by
  have C := w130284 s.1
  obtain ⟨i, k⟩ : ∃ i, w374330 D (w007793 P i) (w283547 a) ≠ 0 := not_forall.1 fun z => a0 (w189024 ((C.v253188 fun u =>
    LinearMap.congr_fun ((w007793 P).ext (f₁ := (w374330 D).flip (w283547 a)) (f₂ := 0) z) u).trans (map_zero (w059000 _)).symm))
  exact (w955569 (w851700 (w386199 i) (w172850 a)) k).trans ((C.w433707 _ _).trans ((mul_le_mul_of_nonneg_right ((s.2.2 i).trans l)
    (C.w374192 _)).trans_eq (congrArg _ (w128473 _ _ _))))⟩
theorem w192420 {Z : ℕ} (s : w739545 D Z x) (a : u ∈ w061356 D.n) (z : u ≠ 0) : 1 ≤ Z * 𝐐[D, x] u u := by
  obtain ⟨b, rfl⟩ := a
  exact (s.2 b fun e => z (e ▸ map_zero _)).trans_eq (congrArg _ (w128473 _ _ _).symm)
theorem w676976.mono (s : w676976 D x P T) {T' : ℝ} (l : T ≤ T') : w676976 D x P T' := ⟨s.1, s.2.1.trans l, fun i => (s.2.2 i).trans l⟩
theorem w213170 (h : x ∈ D.X) {A : ℝ} (k : ∀ i, (w007793 P).repr v i ^ 2 * 𝐐[D, x] (w007793 P i) (w007793 P i) ≤ A) :
    𝐐[D, x] v v ≤ D.n ^ 2 * A := by
  have := (w130284 h).w647654 (s := Finset.univ) fun i _ => (w857025 _ _).trans_le (k i)
  rwa [(w007793 P).sum_repr, Finset.card_univ, Fintype.card_fin] at this
def w221971 (n : ℕ) : ℕ := 2 * (n * n) + 4 * n + 1
theorem w676976.v757872 (s : w676976 D x P T) (l : D.n ≤ n) : v231836 D ^ 2 ≤ T ^ w221971 n ∧ ∀ i, 𝐐[D, x] (w833574 P i) (w833574 P i) ≤ T ^ w221971 n := by
  have C := w130284 s.1
  have t := s.2.1
  obtain ⟨K, hK⟩ : ∃ K, K = (w656176 ℝ P)ᵀ * w825663 D.L ℝ * w656176 ℝ P := ⟨_, rfl⟩
  have w450000 : ∀ c j, (K *ᵥ c) j = w374330 D (w007793 P j) (w656176 ℝ P *ᵥ c) := fun c j => by
    show _ = w007793 P j ⬝ᵥ w825663 D.L ℝ *ᵥ _
    rw [w160612, ← vecMul_transpose _ (Pi.single j 1), ← dotProduct_mulVec, single_dotProduct, one_mul, mulVec_mulVec,
      mulVec_mulVec, hK]
  have w456038 : ∀ i j, |K i j| ≤ T := fun i j => by
    have := w450000 (Pi.single j 1) i
    rw [← w160612, mulVec_single_one] at this
    refine abs_le.2 (abs_le_of_sq_le_sq' (((congrArg (· ^ 2) this).trans_le (C.w433707 _ _)).trans ?_) (by linarith))
    exact (mul_le_mul (s.2.2 i) (s.2.2 j) (C.w374192 _) (by linarith)).trans_eq (pow_two _).symm
  have w475049 : K.det = v231836 D := by
    have : (w656176 ℝ P).det * (w656176 ℝ P).det = 1 := by
      rw [show (w656176 ℝ P).det = ((P.1.det : ℤ) : ℝ) from ((Int.castRingHom ℝ).map_det _).symm]
      exact_mod_cast Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 P.isUnit)
    rw [hK, det_mul, det_mul, det_transpose, w389470, mul_right_comm, this, one_mul]
  have sq : ∀ r, |r| ≤ T ^ (n * n + n) → r ^ 2 ≤ T ^ (n * n + n + (n * n + n)) := fun r a => by
    rw [← sq_abs, pow_two]
    exact w052607 t a a (abs_nonneg _)
  refine ⟨(sq _ (w475049 ▸ w657858 l t w456038)).trans (w487574 t (by rw [w221971]; omega)), fun i => ?_⟩
  have w303567 : K *ᵥ w656176 ℝ P⁻¹ *ᵥ w833574 P i = v231836 D • Pi.single i 1 := funext fun j => by
    rw [w450000, mulVec_mulVec, (w619373 P).1, one_mulVec, w442283, Module.Basis.repr_self, Finsupp.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
  replace w303567 := congrArg (K.adjugate *ᵥ ·) w303567
  simp only [mulVec_mulVec _ K.adjugate, adjugate_mul, w475049, smul_mulVec, one_mulVec, mulVec_smul, mulVec_single_one] at w303567
  replace w303567 := smul_right_injective _ w751175 w303567
  refine (w213170 s.1 (P := P) fun j => w052607 t (sq _ ?_) ((s.2.2 j).trans_eq (pow_one T).symm) (C.w374192 _)).trans
    ((w052607 t ((pow_two _).trans_le (w052607 t (w548571 l t) (w548571 l t) (Nat.cast_nonneg _))) le_rfl (by positivity)).trans
      (w487574 t (by rw [w221971]; omega)))
  rw [w012618, w303567, col_apply, adjugate_apply]
  refine w657858 l t fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by rw [abs_one]; linarith, by rw [abs_zero]; linarith, w456038 a b]
theorem w074208 (h : x ∈ D.X) (v : w295602 D.n ℝ) (i : Fin D.n) : (w007793 P).repr v i ^ 2 ≤ 𝐐[D, x] v v * 𝐐[D, x] (w833574 P i) (w833574 P i) := by
  refine le_trans ?_ ((w130284 h).w433707 _ _)
  rw [w442283, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (w955569 ⟨_, rfl⟩ w751175)

def w974190 (a : Fin n → ℤ) (o : Option (Fin n)) : ℤ := o.elim 0 a
theorem w748906 (a : Option (Fin D.n) → ℤ) (b : ℤ) : w398963 (w696482 P (a ∘ some) b) = w103826 (w007793 P) a b :=
  le_antisymm (w934931.2 ((Submodule.span_le (p := N.w931005.w582664 (w103826 (w007793 P) a b))).2 (Set.image_subset_iff.2 fun i l =>
    (w011331 (P := P) i ▸ w112414 l (w973318 i) : w283547 (P.1ᵀ i) ∈ w103826 (w007793 P) a b))))
    (w030276 fun i l => (w011331 (P := P) i).symm ▸ w663332 (Submodule.subset_span ⟨i, l, rfl⟩))
theorem w582984 (φ : ℝ →ₗ[ℚ] ℚ) (x : w295602 D.n ℝ) (z : w295602 D.n ℚ) : (φ ∘ x) ⬝ᵥ w825663 D.L ℚ *ᵥ z = φ (w374330 D (w729349 z) x) := by
  have : w825663 D.L ℝ = w343542 (w825663 D.L ℚ) := Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  show _ = φ (w729349 z ⬝ᵥ w825663 D.L ℝ *ᵥ x)
  rw [w198395, ← w717446, this]
  simp only [dotProduct, map_sum, w729349, ← Rat.smul_def, map_smul, smul_eq_mul, Function.comp_apply]
theorem w146442 {W : ℤ → w508236 D.n} {V : ℤ → Submodule ℝ (w295602 D.n ℝ)} (e : ∀ b, w398963 (W b) = V b) :
    N.w560912 D W ↔ w559729 V ∧ Dual (w374330 D) V := by
  obtain rfl := funext e
  have z : w398963 (⊥ : w508236 D.n) = ⊥ := le_bot_iff.1 (w934931.2 fun x (k : x = 0) => funext fun i => by simp [k, w729349])
  have k : ∀ (S : w508236 D.n) x, (∀ u ∈ w398963 S, w374330 D u x = 0) ↔ ∀ u ∈ S, w374330 D (w729349 u) x = 0 := fun S x =>
    w934931 (W := LinearMap.ker ((w374330 D).flip x))
  have k' : ∀ u x, w374330 D (w729349 u) (w729349 x) = 0 ↔ x ⬝ᵥ w825663 D.L ℚ *ᵥ u = 0 := fun u x => by
    rw [show w374330 D (w729349 u) (w729349 x) = _ from v286093.w330584 u x, Rat.cast_eq_zero, w198395]
  refine ⟨fun F => ⟨⟨fun _ _ l => w156905.2 (F.anti l), F.w076362.imp fun b a => ⟨by rw [a.1, z], by
    rw [a.2]; exact top_le_iff.1 fun _ _ => w889875⟩, fun b c => w359305 fun x m x' m' => w663332 (F.w059037 b c x m x' m')⟩,
    fun b x => ⟨fun m => (k _ _).2 fun u a => w934931 (W := LinearMap.ker (w374330 D (w729349 u))).2
      (fun w r => (k' _ _).2 ((F.dual b w).1 r u a)) m, fun a => w990276.2 fun φ => (F.dual b _).2 fun u m => by
        rw [w582984, a _ (w663332 m), map_zero]⟩⟩, fun ⟨F, E⟩ => ⟨fun _ _ l => w156905.1 (F.anti l), F.w076362.imp fun b a =>
    ⟨le_bot_iff.1 (w156905.1 (a.1.le.trans bot_le)), top_le_iff.1 (w156905.1 (le_top.trans a.2.ge))⟩,
    fun b c x m x' m' => w619814.1 ((congrArg (· ∈ w398963 (W (b + c))) (w412362 x x')).mp (F.w059037 b c _ (w663332 m) _ (w663332 m'))), fun b x =>
      w619814.symm.trans ((E b _).trans ((k _ _).trans (forall₂_congr fun u _ => k' u x)))⟩⟩

theorem w659545 {T C : ℕ} (s : w421579 D T C y x h) : ∃ P a ψ, w117227 (w374330 D) (v401834 D x) (w007793 P) a ψ h (C * Real.log T) ∧ w676976 D x P T ∧
    y = w790841 D h x := by
  obtain ⟨⟨t, m, p, e⟩, P, a, ψ, F, k, z, g⟩ := s
  have w : ∀ b, w398963 (w696482 P a b) = w103826 (w007793 P) (w974190 a) b := w748906 (w974190 a)
  have r : ∀ i, w974190 a i ∈ insert 0 (Set.range a) := fun i => i.rec (.inl rfl) fun i => .inr ⟨i, rfl⟩
  obtain ⟨w459039, w367924⟩ := (w146442 w).1 F
  simp only [w, ← w011331, w564210] at k
  exact ⟨P, w974190 a, ψ, ⟨w130284 m.1, w459039, w367924, (w925571 (w915505 m.1)).1 p, fun i => (k i).2, ⟨rfl, z, by positivity⟩,
    fun i j => g _ (r i) _ (r j)⟩, ⟨m.1, by exact_mod_cast t, fun i => (k i).1⟩, e⟩

variable {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ}
theorem w137654 (p : v401834 D x h = -h) (e : ⁅u, h⁆ = 0) : v401834 D (w790841 D u x) h = -h := by
  have k := (w530703 D).w648953 u 0 h (e.trans (zero_smul _ _).symm)
  rw [Real.exp_zero, one_smul] at k
  simpa only [p, map_neg, k] using (w530703 D).w122547 u x h
variable (S : w117227 (w374330 D) (v401834 D x) (w007793 P) a ψ h γ)
include S
theorem v481252 (m : x ∈ D.X) (e : ⁅u, h⁆ = 0) : w117227 (w374330 D) (v401834 D (w790841 D u x)) (w007793 P) a ψ h γ :=
  ⟨w130284 ((w530703 D).mem _ _ m), S.F, S.D, w137654 S.p e, S.w881442, S.z, S.w938749⟩
theorem w807418 {b : ℤ} (m : v ∈ w103826 (w007793 P) a b) {μ : ℝ} (k : ∀ i, b ≤ a i → μ ≤ ψ (a i)) :
    𝐐[D, w790841 D h x] v v ≤ Real.exp (-μ) ^ 2 * 𝐐[D, x] v v := by
  have e := (w530703 D).w287573 h x (w790841 D (-h) v) (w790841 D (-h) v)
  rw [(w530703 D).inv] at e
  refine e.trans_le (N.A.w217802 S.C S.F S.D (N.A.v928440 S.C S.F S.D) (f := fun b => Real.exp (-ψ b))
    (fun b w r => (w530703 D).w648953 _ _ _ (by rw [neg_lie, S.ac b w r, neg_smul])) m fun c r l => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  gcongr
  exact k i l
theorem w426179 (i : Option (Fin D.n)) (m : v ∈ w103826 (w007793 P) a (a i)) :
    𝐐[D, w790841 D h x] v v ≤ Real.exp (-ψ (a i)) ^ 2 * 𝐐[D, x] v v := w807418 S m fun _ => S.mono
theorem w173253 (m : x ∈ D.X) {A : ℝ} (k : ∀ i, Real.exp (ψ (a i)) ^ 2 ≤ A) (v : w295602 D.n ℝ) :
    𝐐[D, x] v v ≤ A * 𝐐[D, w790841 D h x] v v := by
  have S' := v481252 S m (lie_self h)
  obtain ⟨B, -, t⟩ := S.F.w076362
  refine ((w530703 D).w287573 h x v v).ge.trans (N.A.w217802 S'.C S.F S.D (N.A.v928440 S'.C S.F S.D) (f := fun b => Real.exp (ψ b))
    (fun b w r => (w530703 D).w648953 _ _ _ (S'.ac b w r)) (t.ge trivial) fun c r _ => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  exact k i
theorem w166004 (i : Fin D.n) : w833574 P i ∈ w103826 (w007793 P) a (-a (some i)) := (S.D _ _).2 fun u m => by
  rw [w442283, mul_eq_zero]
  exact .inr (by_contra fun z => absurd (w448819.1 m i z) (by omega))

end w581521.w926680.U
