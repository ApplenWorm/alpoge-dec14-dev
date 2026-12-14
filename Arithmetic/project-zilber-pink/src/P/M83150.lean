import P.M62028
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.X
open Matrix NormedSpace w581521.L
local notation:10000 n "!" => Nat.factorial n
variable {n k d d' : ℕ} {L : w148367 n} {A B g g' : w427199 n ℂ} {W W' : Submodule ℂ (w295602 n ℂ)} {O : Subring ℂ}

theorem v623453 (R : Type) [Field R] [CharZero R] [Algebra R (w427199 n ℂ)] (e : A ^ k = 0) :
    exp A = ∑ i ∈ .range k, (i ! : R)⁻¹ • A ^ i := by
  rw [exp_eq_tsum R]
  exact tsum_eq_sum fun i m => by rw [pow_eq_zero_of_le (not_lt.1 (mt Finset.mem_range.2 m)) e, smul_zero]
theorem w891384 (h : IsNilpotent A) : exp A = IsNilpotent.exp A := h.elim fun _ e => (v623453 ℚ e).trans (IsNilpotent.exp_eq_sum e).symm
theorem v509967 (h : A * B - B * A = B) : B ^ n = 0 := by
  have : IsNilpotent B := by_contra fun z => Set.Infinite.mono (by
    rintro _ ⟨k, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := B ^ k) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun e => z ⟨k, e⟩⟩
    change A * B ^ k - B ^ k * A = (k : ℂ) • B ^ k
    induction k with
    | zero => simp
    | succ k i =>
      rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← smul_mul_assoc, ← i]
      linear_combination (norm := noncomm_ring) B ^ k * h) (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))
  simpa [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent this).eq_zero] using B.aeval_self_charpoly
open scoped Matrix.Norms.Operator in
theorem w144029 {s : ℂ} (h : A * B - B * A = s • B) : SemiconjBy (exp A) (exp B) (exp (Complex.exp s • B)) := by
  have := w064944 (𝕂 := ℂ) A (φ := fun t => Complex.exp (t * s) • B) fun t => (((hasDerivAt_mul_const s).cexp).smul_const B).congr_deriv
    (by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_smul])
  refine SemiconjBy.exp_right ?_
  rw [zero_mul, one_mul, Complex.exp_zero, one_smul] at this
  rw [SemiconjBy, ← congrArg (exp A * ·) this, ← mul_assoc, ← mul_assoc]
  erw [w755093, one_mul]; rfl

variable (L W) in
def w997872 : Submonoid (w427199 n ℂ) := .closure {g | ∃ x ∈ W, IsNilpotent (ad L ℂ x) ∧ g = exp (ad L ℂ x)}
theorem w315486 (l : W ≤ W') : w997872 L W ≤ w997872 L W' := Submonoid.closure_mono fun _ ⟨x, m, h⟩ => ⟨x, l m, h⟩
section
variable (h : g ∈ w997872 L W)
include h
theorem w001082 : w954675 L g ∧ IsUnit g.det ∧ g⁻¹ ∈ w997872 L W ∧ g ∈ Algebra.adjoin ℂ (ad L ℂ '' W) := by
  induction h using Submonoid.closure_induction with
  | mem g m =>
    obtain ⟨x, m, z, rfl⟩ := m
    exact ⟨w206903 x, isUnit_det_of_right_inverse (w755093 _), Submonoid.subset_closure ⟨-x, neg_mem m, w846479 x ▸ z.neg, by
      rw [w846479, Matrix.exp_neg]⟩, z.elim fun k e => v623453 ℂ e ▸ sum_mem fun i _ => Subalgebra.smul_mem _
        (pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ m)) _) _⟩
  | one => exact ⟨fun x => by simp, by simp, by simp, one_mem _⟩
  | mul a b _ _ i j => exact ⟨i.1.mul j.1, det_mul a b ▸ i.2.1.mul j.2.1, Matrix.mul_inv_rev a b ▸ mul_mem j.2.2.1 i.2.2.1, mul_mem i.2.2.2 j.2.2.2⟩
theorem w393795 (τ : ℂ →+* ℂ) (w : ∀ x ∈ W, τ ∘ x ∈ W) : g.map τ ∈ w997872 L W := by
  change τ.mapMatrix g ∈ _
  induction h using Submonoid.closure_induction with
  | mem g m =>
    obtain ⟨x, m, z, rfl⟩ := m
    have e : ad L ℂ (τ ∘ x) = τ.mapMatrix (ad L ℂ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
    exact Submonoid.subset_closure ⟨_, w x m, e ▸ z.map _, by rw [e, w891384 z, w891384 (z.map _), z.map_exp]⟩
  | one => rw [map_one]; exact one_mem _
  | mul a b _ _ i j => exact map_mul τ.mapMatrix a b ▸ mul_mem i j
variable (s : ∀ v ∈ W', ∀ x ∈ W, ad L ℂ x *ᵥ v ∈ W')
include s
theorem w033576 : ∀ v, (∀ x ∈ W, ad L ℂ x *ᵥ v ∈ W') → g *ᵥ v - v ∈ W' := by
  induction h using Submonoid.closure_induction with
  | mem g m =>
    obtain ⟨x, m, ⟨k, z⟩, rfl⟩ := m
    intro v q
    rw [v623453 ℂ (pow_eq_zero_of_le k.le_succ z), Finset.sum_range_succ', add_mulVec, sum_mulVec]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, one_mulVec, add_sub_cancel_right, smul_mulVec]
    refine sum_mem fun i _ => W'.smul_mem _ (Nat.rec (by simpa using q x m) (fun j u => ?_) i)
    rw [pow_succ', ← mulVec_mulVec]; exact s _ u x m
  | one => simp
  | mul a b _ _ i j =>
    intro v q
    convert add_mem (add_mem (i _ (s _ (j v q))) (j v q)) (i v q) using 1
    rw [mulVec_sub, mulVec_mulVec]; abel
theorem w431951 : ∀ v ∈ W', g *ᵥ v ∈ W' := fun v m => (W'.sub_mem_iff_left m).1 (w033576 h s v (s v m))
theorem w106610 : ∀ f : Module.End ℂ W', (∀ v, (f v).1 = g *ᵥ v.1) → LinearMap.det f = 1 := by
  induction h using Submonoid.closure_induction with
  | mem g m =>
    obtain ⟨x, -, z, rfl⟩ := m
    intro f q
    obtain ⟨k, e⟩ := (w891384 z ▸ z.isNilpotent_exp_sub_one).neg
    have u : ∀ k v, (((1 - f) ^ k) v).1 = (-(exp (ad L ℂ x) - 1)) ^ k *ᵥ v.1 := fun k => Nat.rec (by simp) (fun k i v => by
      rw [pow_succ, pow_succ, Module.End.mul_apply, i, ← mulVec_mulVec]; simp [q, sub_mulVec]) k
    have := LinearMap.eval_charpoly (1 - f) 1
    rw [(LinearMap.isNilpotent_iff_charpoly _).1 ⟨k, LinearMap.ext fun v => Subtype.ext ((u k v).trans (by rw [e]; simp))⟩, map_one] at this
    exact (congrArg _ (sub_sub_cancel 1 f)).symm.trans (this.symm.trans (by simp))
  | one => exact fun f q => by rw [show f = 1 from LinearMap.ext fun v => Subtype.ext ((q v).trans (one_mulVec _)), map_one]
  | mul a b c d i j =>
    intro f q
    rw [show f = a.mulVecLin.restrict (w431951 c s) * b.mulVecLin.restrict (w431951 d s) from LinearMap.ext fun v => Subtype.ext
      ((q v).trans (mulVec_mulVec _ a b).symm), map_mul, i _ fun _ => rfl, j _ fun _ => rfl, mul_one]
end
theorem w617935 (e : Module.Basis (Fin n) ℂ (w295602 n ℂ)) :
    {z | z ∈ w997872 L W ∧ (∀ x ∈ W, z *ᵥ x = x) ∧ ∀ i, ∃ l : ℂ, z *ᵥ e i = l • e i}.Finite := by
  refine ((Set.Finite.pi' fun i => (Polynomial.nthRoots n ! (1 : ℂ)).finite_toSet.image (· • e i)).preimage
    (f := fun (z : w427199 n ℂ) i => z *ᵥ e i) fun _ _ _ _ q => toLin'.injective (e.ext (congrFun q))).subset fun z ⟨a, b, c⟩ i => ?_
  obtain ⟨l, c⟩ := c i
  have m : ∀ v, v ∈ Module.End.eigenspace (toLin' z) l ↔ z *ᵥ v = l • v := fun v => Module.End.mem_eigenspace_iff
  generalize Module.End.eigenspace (toLin' z) l = S at m
  have := w106610 a (W' := S) (fun v q x r => (m _).2 (by rw [(w001082 a).1.w059037, b x r, (m v).1 q, mulVec_smul])) (l • 1) fun v => ((m _).1 v.2).symm
  rw [LinearMap.det_smul, map_one, mul_one] at this
  obtain ⟨j, q⟩ := Nat.dvd_factorial (Module.finrank_pos_iff_exists_ne_zero.2 ⟨(⟨_, (m _).2 c⟩ : S), fun z => e.ne_zero i
    (congrArg Subtype.val z)⟩) (S.finrank_le.trans_eq (Module.finrank_fin_fun ℂ))
  exact ⟨l, (Polynomial.mem_nthRoots n.factorial_pos).2 (by rw [q, pow_mul, this, one_pow]), c.symm⟩

def w488775 (O : Subring ℂ) (d : ℕ) (g : w427199 n ℂ) : Prop := (d : ℂ) • g ∈ O.matrix ∧ (d : ℂ) • g⁻¹ ∈ O.matrix
theorem w488775.mul (h : w488775 O d g) (h' : w488775 O d' g') : w488775 O (d * d') (g * g') :=
  ⟨by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact mul_mem h.1 h'.1,
    by rw [Matrix.mul_inv_rev, mul_comm d, Nat.cast_mul, ← smul_mul_smul_comm]; exact mul_mem h'.2 h.2⟩
theorem w942729 {a : ℂ} (h : a ∈ O) (m : A ∈ O.matrix) : a • A ∈ O.matrix := fun i j => O.mul_mem h (m i j)
theorem w167716 (e : A ^ k = 0) (h : (d : ℂ) • A ∈ O.matrix) : w488775 O (k ! * d ^ k) (exp A) := by
  have : ∀ A : w427199 n ℂ, A ^ k = 0 → (d : ℂ) • A ∈ O.matrix → ((k ! * d ^ k : ℕ) : ℂ) • exp A ∈ O.matrix := fun A e h => by
    rw [v623453 ℂ e, Finset.smul_sum]
    refine sum_mem fun i m => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 m).le
    obtain ⟨c, q⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right i j)
    convert w942729 (natCast_mem O (c * d ^ j)) (pow_mem h i) using 1
    rw [smul_pow, smul_smul, smul_smul, q]
    have : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    congr 1; push_cast; field_simp; ring
  exact ⟨this A e h, Matrix.exp_neg A ▸ this _ (by rw [neg_pow, e, mul_zero]) (smul_neg (d : ℂ) A ▸ neg_mem h)⟩

def v865427 {R : Type} [CommRing R] (x : w295602 3 R) : w427199 3 R := !![x 1, -x 0, 0; -2 * x 2, 0, 2 * x 0; 0, x 2, -x 1]
def w056814 (a b c d : ℂ) : w427199 3 ℂ := !![a ^ 2, -(a * b), -b ^ 2; -2 * a * c, a * d + b * c, 2 * b * d; -c ^ 2, c * d, d ^ 2]
theorem w967842 (a b c d a' b' c' d' : ℂ) :
    w056814 a b c d * w056814 a' b' c' d' = w056814 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w056814, mul_apply, Fin.sum_univ_three] <;> ring
theorem w708214 (x y : w295602 3 ℂ) : v865427 x *ᵥ y = ![x 1 * y 0 - x 0 * y 1, 2 * (x 0 * y 2 - x 2 * y 0), x 2 * y 1 - x 1 * y 2] := by
  ext i; fin_cases i <;> simp [v865427, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
theorem w321692 {M : w427199 3 ℂ} (h : ∀ x, M * v865427 x = v865427 (M *ᵥ x) * M) (z : M.col 0 ≠ 0) : ∃ a b c d, a * d - b * c = 1 ∧ M = w056814 a b c d := by
  have q := fun i j k => congrFun₂ (h (Pi.single i 1)) j k
  have e0 := q 1 0 0; have e1 := q 1 1 0; have e2 := q 1 2 0; have w085608 := q 1 0 2; have f1 := q 1 1 2; have f2 := q 1 2 2
  have h0 := q 0 0 2; have h1 := q 0 1 2; have h2 := q 0 2 2
  simp [v865427, mul_apply, Fin.sum_univ_three, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at e0 e1 e2 w085608 f1 f2 h0 h1 h2
  have w : M 0 0 * M 2 2 + M 1 0 * M 1 2 / 2 + M 2 0 * M 0 2 = 1 := by_contra fun w => z (funext fun i => by
    fin_cases i <;> simp <;> grind)
  obtain ⟨a, c, p, r, q⟩ : ∃ a c : ℂ, M 0 0 = a ^ 2 ∧ M 2 0 = -c ^ 2 ∧ M 1 0 = -2 * a * c := by
    obtain ⟨a, p⟩ := IsAlgClosed.exists_pow_nat_eq (M 0 0) two_pos
    obtain ⟨c, r⟩ := IsAlgClosed.exists_pow_nat_eq (-M 2 0) two_pos
    obtain q | q := sq_eq_sq_iff_eq_or_eq_neg.1 (show M 1 0 ^ 2 = (2 * a * c) ^ 2 by grind)
    exacts [⟨a, -c, by grind⟩, ⟨a, c, by grind⟩]
  have f : M 1 2 ^ 2 + 4 * M 0 2 * M 2 2 = 0 := by grind
  rw [p, q, r] at w
  rw [p, q] at h0; rw [p, r] at h1; rw [q, r] at h2
  clear e0 e1 e2 w085608 f1 f2
  refine ⟨a, M 1 2 * a / 2 + M 0 2 * c, c, M 2 2 * a - M 1 2 * c / 2, by grind, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [w056814] <;> grind

variable {P : Matrix (Fin n) (Fin 3) ℂ}
variable (L P) in
def ex (v : w295602 3 ℂ) : w427199 n ℂ := exp (ad L ℂ (P *ᵥ v))
variable (L P) in
def w392929 (r s t u : ℂ) : w427199 n ℂ := ex L P ![0, 0, r] * ex L P ![s, 0, 0] * ex L P ![0, 0, t] * ex L P ![u, 0, 0]
variable (L P O) in
def w943200 (N : ℕ) (a b c d : ℂ) : Prop := (∀ i, (N : ℂ) • ad L ℂ (P.col i) ∈ O.matrix) ∧ N * a ∈ O ∧ N * b ∈ O ∧ N * c ∈ O ∧ N * d ∈ O ∧
  (a ≠ 0 ∧ N / a ∈ O ∨ c ≠ 0 ∧ N / c ∈ O)
section
variable (T : ∀ x, ad L ℂ (P *ᵥ x) * P = P * v865427 x)
include T
theorem w293559 (x y : w295602 3 ℂ) (s : ℂ) (h : v865427 x *ᵥ y = s • y) :
    ad L ℂ (P *ᵥ x) * ad L ℂ (P *ᵥ y) - ad L ℂ (P *ᵥ y) * ad L ℂ (P *ᵥ x) = s • ad L ℂ (P *ᵥ y) := by
  rw [← w343292, mulVec_mulVec, T, ← mulVec_mulVec, h, mulVec_smul, w758509]
theorem w958366 {x y z : w295602 3 ℂ} (h : v865427 x *ᵥ y = 0) (e : x + y = z) : ex L P x * ex L P y = ex L P z := by
  rw [← e, ex, ex, ex, mulVec_add, w512220, Matrix.exp_add_of_commute _ _ (sub_eq_zero.1 ((w293559 T x y 0 (by simpa)).trans (zero_smul _ _)))]
theorem w371533 (t : ℂ) : ad L ℂ (P *ᵥ ![t, 0, 0]) ^ n = 0 ∧ ad L ℂ (P *ᵥ ![0, 0, t]) ^ n = 0 :=
  ⟨v509967 ((w293559 T ![0, 1, 0] _ 1 (by simp [w708214])).trans (one_smul _ _)), v509967 ((w293559 T ![0, -1, 0] _ 1 (by simp [w708214])).trans (one_smul _ _))⟩
theorem w467211 {x : w295602 3 ℂ} (z : ad L ℂ (P *ᵥ x) ^ n = 0) (e : v865427 x ^ 3 = 0) : ex L P x * P = P * (1 + v865427 x + (2 : ℂ)⁻¹ • v865427 x ^ 2) := by
  have : ∀ i, ad L ℂ (P *ᵥ x) ^ i * P = P * v865427 x ^ i := fun i => Nat.rec (by simp) (fun j u => by
    rw [pow_succ, Matrix.mul_assoc, T, ← Matrix.mul_assoc, u, Matrix.mul_assoc, pow_succ]) i
  rw [ex, v623453 ℂ (pow_eq_zero_of_le (n.le_add_left 3) z), Matrix.sum_mul, Finset.sum_range_add]
  simp [this, pow_add (v865427 x), e, Finset.sum_range_succ, T, Matrix.mul_add]
theorem w681429 (r s t u : ℂ) : w392929 L P r s t u ∈ w997872 L (LinearMap.range P.mulVecLin) ∧
    w392929 L P r s t u * P = P * w056814 (1 + s * t) (s + u + s * t * u) (r + t + r * s * t) (1 + r * s + (r + t + r * s * t) * u) := by
  have a : ∀ x, ad L ℂ (P *ᵥ x) ^ n = 0 → ex L P x ∈ w997872 L (LinearMap.range P.mulVecLin) := fun x z =>
    Submonoid.subset_closure ⟨_, ⟨x, rfl⟩, ⟨_, z⟩, rfl⟩
  have x : ∀ t, ex L P ![t, 0, 0] * P = P * w056814 1 t 0 1 := fun t => (w467211 T (w371533 T t).1 (by ext i j; fin_cases i <;> fin_cases j <;> simp [v865427, pow_succ])).trans (congrArg _ (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [v865427, w056814, pow_succ] <;> ring))
  have y : ∀ t, ex L P ![0, 0, t] * P = P * w056814 1 0 t 1 := fun t => (w467211 T (w371533 T t).2 (by ext i j; fin_cases i <;> fin_cases j <;> simp [v865427, pow_succ])).trans (congrArg _ (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [v865427, w056814, pow_succ] <;> ring))
  refine ⟨mul_mem (mul_mem (mul_mem (a _ (w371533 T r).2) (a _ (w371533 T s).1)) (a _ (w371533 T t).2)) (a _ (w371533 T u).1), ?_⟩
  rw [w392929, Matrix.mul_assoc, x, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ P, y, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ P, x,
    ← Matrix.mul_assoc, y]
  simp only [Matrix.mul_assoc, w967842]
  congr 2 <;> ring
theorem w312620 {N : ℕ} {r s t u : ℂ} (h : ∀ i, (N : ℂ) • ad L ℂ (P.col i) ∈ O.matrix) (a : N ^ 2 * r ∈ O) (b : N ^ 2 * s ∈ O)
    (c : N ^ 2 * t ∈ O) (d : N ^ 2 * u ∈ O) : w488775 O ((n ! * (N ^ 3) ^ n) ^ 4) (w392929 L P r s t u) := by
  have : ∀ i (t : ℂ) x, N ^ 2 * t ∈ O → x = t • Pi.single i 1 → ((N ^ 3 : ℕ) : ℂ) • ad L ℂ (P *ᵥ x) ∈ O.matrix := fun i t x m e => by
    convert w942729 m (h i) using 1
    rw [e, mulVec_smul, mulVec_single_one, w758509, smul_smul, smul_smul]; congr 1; push_cast; ring
  have x := fun t m => w167716 (w371533 T t).1 (this 0 t _ m (by ext i; fin_cases i <;> simp))
  have y := fun t m => w167716 (w371533 T t).2 (this 2 t _ m (by ext i; fin_cases i <;> simp))
  rw [show ∀ a : ℕ, a ^ 4 = a * a * a * a from fun _ => by ring]
  exact (((y r a).mul (x s b)).mul (y t c)).mul (x u d)
theorem w529513 {a b c d : ℂ} (e : a * d - b * c = 1) (a0 : a ≠ 0) (c0 : c ≠ 0) :
    w392929 L P 0 ((a - 1) / c) c ((d - 1) / c) = w392929 L P ((c - 1) / a) (a - 1) 1 ((b - a + 1) / a) := by
  have x : ∀ t u, c * t = u → SemiconjBy (ex L P ![0, c.log, 0]) (ex L P ![t, 0, 0]) (ex L P ![u, 0, 0]) := fun t u q => by
    have := w144029 (w293559 T ![0, c.log, 0] ![t, 0, 0] c.log (by simp [w708214]))
    rwa [Complex.exp_log c0, ← w758509, ← mulVec_smul, show c • ![t, 0, 0] = ![u, 0, 0] by simp [q]] at this
  have y : ∀ t u, c⁻¹ * t = u → SemiconjBy (ex L P ![0, c.log, 0]) (ex L P ![0, 0, t]) (ex L P ![0, 0, u]) := fun t u q => by
    have := w144029 (w293559 T ![0, c.log, 0] ![0, 0, t] (-c.log) (by simp [w708214]))
    rwa [Complex.exp_neg, Complex.exp_log c0, ← w758509, ← mulVec_smul, show c⁻¹ • ![0, 0, t] = ![0, 0, u] by simp [q]] at this
  have s : SemiconjBy _ (w392929 L P _ _ _ _) (w392929 L P _ _ _ _) := (((y (-c / a) (-1 / a) (by field_simp)).mul_right
    (x ((a - 1) / c) (a - 1) (by field_simp))).mul_right (y c 1 (by field_simp))).mul_right (x ((1 - a) / c / a) ((1 - a) / a) (by field_simp))
  obtain ⟨g1, g2⟩ := w681429 T (-c / a) ((a - 1) / c) c ((1 - a) / c / a)
  have := (w001082 g1).1 (P *ᵥ ![0, c.log, 0])
  rw [mulVec_mulVec, g2, ← mulVec_mulVec, show w056814 _ _ _ _ *ᵥ _ = ![0, c.log, 0] by
    ext i; fin_cases i <;> simp [w056814, mulVec, dotProduct, Fin.sum_univ_three, -mul_eq_zero] <;> field_simp <;> ring] at this
  have := congrArg (fun M => ex L P ![0, 0, c / a] * M * ex L P ![b / a, 0, 0])
    ((Matrix.isUnit_exp _).mul_right_cancel ((Commute.exp_right this).eq.trans s))
  simp only [w392929, ← mul_assoc] at this ⊢
  rwa [w958366 T (z := ![0, 0, 0]) (by simp [w708214]) (by simp; ring), w958366 T (x := ![0, 0, c / a]) (z := ![0, 0, (c - 1) / a]) (by simp [w708214]) (by simp; ring),
    mul_assoc _ _ (ex L P ![b / a, 0, 0]), mul_assoc _ _ (ex L P ![b / a, 0, 0]), w958366 T (x := ![_ / c / a, 0, 0])
      (z := ![(d - 1) / c, 0, 0]) (by simp [w708214]) (by simp; field_simp; linear_combination -e), w958366 T (x := ![(1 - a) / a, 0, 0])
      (z := ![(b - a + 1) / a, 0, 0]) (by simp [w708214]) (by simp; ring)] at this
theorem w687699 {a b c d : ℂ} (e : a * d - b * c = 1) : ∃ g ∈ w997872 L (LinearMap.range P.mulVecLin), g * P = P * w056814 a b c d ∧
    ∀ O N, w943200 L O P N a b c d → w488775 O ((n ! * (N ^ 3) ^ n) ^ 4) g := by
  have x : ∀ O N, w943200 L O P N a b c d → N / a ∈ O → w488775 O _ (w392929 L P ((c - 1) / a) (a - 1) 1 ((b - a + 1) / a)) := fun O N ⟨h, p, q, r, _, _⟩ i =>
    have m := natCast_mem O N
    w312620 T h (by convert mul_mem (sub_mem r m) i using 1; ring) (by convert mul_mem (sub_mem p m) m using 1; ring)
      (by convert mul_mem m m using 1; ring) (by convert mul_mem (add_mem (sub_mem q p) m) i using 1; ring)
  by_cases c0 : c = 0
  · have a0 : a ≠ 0 := fun z => by simp [z, c0] at e
    refine ⟨_, (w681429 T ((c - 1) / a) (a - 1) 1 ((b - a + 1) / a)).1, (w681429 T _ _ _ _).2.trans ?_, fun O N s => x O N s (s.2.2.2.2.2.resolve_right (·.1 c0)).2⟩
    congr 2 <;> field_simp <;> grind
  refine ⟨_, (w681429 T 0 ((a - 1) / c) c ((d - 1) / c)).1, (w681429 T _ _ _ _).2.trans ?_, fun O N s => s.2.2.2.2.2.elim
    (fun i => by rw [w529513 T e i.1 c0]; exact x O N s i.2) fun i => ?_⟩
  · congr 2 <;> field_simp <;> grind
  obtain ⟨h, p, -, r, t, -⟩ := s
  have m := natCast_mem O N
  exact w312620 T h (by simp) (by convert mul_mem (sub_mem p m) i.2 using 1; ring) (by convert mul_mem r m using 1; ring)
    (by convert mul_mem (sub_mem t m) i.2 using 1; ring)
end
theorem w280984 {r : ℕ} {P : Fin r → Matrix (Fin n) (Fin 3) ℂ} (T : ∀ σ τ x, ad L ℂ (P σ *ᵥ x) * P τ = if σ = τ then P τ * v865427 x else 0)
    (w : ∀ σ x, P σ *ᵥ x ∈ W) {a b c d : Fin r → ℂ} (e : ∀ σ, a σ * d σ - b σ * c σ = 1) (s : Finset (Fin r)) : ∃ g ∈ w997872 L W,
    (∀ σ, g * P σ = P σ * if σ ∈ s then w056814 (a σ) (b σ) (c σ) (d σ) else 1) ∧
      ∀ O N, (∀ σ, w943200 L O (P σ) N (a σ) (b σ) (c σ) (d σ)) → w488775 O (((n ! * (N ^ 3) ^ n) ^ 4) ^ s.card) g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, fun O N _ => by simp [w488775]⟩
  | insert σ s m i =>
    obtain ⟨g, g1, g2, w731638⟩ := i
    obtain ⟨f, f1, f2, w207706⟩ := w687699 (fun x => (T σ σ x).trans (if_pos rfl)) (e σ)
    refine ⟨f * g, mul_mem (w315486 (by rintro _ ⟨x, rfl⟩; exact w σ x) f1) g1, fun τ => ?_, fun O N h => by
      rw [Finset.card_insert_of_notMem m, pow_succ']; exact (w207706 O N (h σ)).mul (w731638 O N h)⟩
    rw [Matrix.mul_assoc, g2, ← Matrix.mul_assoc]
    obtain rfl | z := eq_or_ne σ τ
    · simp [f2, m]
    rw [show f * P τ = P τ from mulVec_injective (funext fun y => (mulVec_mulVec _ _ _).symm.trans (sub_eq_zero.1 (w033576 (W' := ⊥) f1
      (by simp) _ (by rintro _ ⟨x, rfl⟩; rw [mulVec_mulVec, mulVecLin_apply, T, if_neg z, zero_mulVec]; rfl))))]
    simp [z.symm]

end w581521.w243304.X
