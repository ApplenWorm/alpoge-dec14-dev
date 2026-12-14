import P.M28286
import P.M93877
set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w559729
open Matrix Set w581521.w476069.w473444
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : w103826 n K} {g g' : w427199 n K} {x y : w295602 n K} {d : Fin n → ℤ} {S S' S'' : Set ℤ}
variable (A) in
structure w829584 : Prop where
  alt : ∀ x y, A x *ᵥ y = -(A y *ᵥ x)
  w059037 : ∀ x y, A (A x *ᵥ y) = A x * A y - A y * A x
  nd : ∀ y, (∀ x, (A x * A y).trace = 0) → y = 0
variable (A) in
def w954675 (g : w427199 n K) : Prop := ∀ x, g * A x = A (g *ᵥ x) * g
variable (A) in
def w141995 : w427199 n K := of fun a b => (A (Pi.single a 1) * A (Pi.single b 1)).trace
theorem w656361 (y : w295602 n K) : A y = ∑ i, y i • A (Pi.single i 1) := (congrArg A (pi_eq_sum_univ' y)).trans (by simp only [map_sum, map_smul])
theorem w796332 (y : w295602 n K) (a) : (w141995 A *ᵥ y) a = (A (Pi.single a 1) * A y).trace := by
  rw [w656361 y, Finset.mul_sum, trace_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_comm (y _)]; rfl
theorem w785253 (x y : w295602 n K) : x ⬝ᵥ w141995 A *ᵥ y = (A x * A y).trace := by
  rw [w656361 x, Finset.sum_mul, trace_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, ← w796332]; rfl
theorem w954675.w059037 (h : w954675 A g) (x y) : g *ᵥ A x *ᵥ y = A (g *ᵥ x) *ᵥ g *ᵥ y := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem w954675.mul (h : w954675 A g) (h' : w954675 A g') : w954675 A (g * g') := fun x => by rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem w954675.v308409 (h : w954675 A g) (e : g * g' = 1) : w954675 A g' := fun x => by
  have := h (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc (A x), ← this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem w954675.v159054 (h : w954675 A g) (e : g * g' = 1) (x y) : (A x * A (g *ᵥ y)).trace = (A y * A (g' *ᵥ x)).trace := by
  rw [← mul_one (A (g *ᵥ y)), ← e, ← mul_assoc _ g, ← h, ← mul_assoc, trace_mul_comm, ← mul_assoc, h.v308409 e, mul_assoc, ← mul_assoc g',
    mul_eq_one_comm.1 e, one_mul, trace_mul_comm]
theorem w954675.v509967 (h : w954675 A g) (e : g * g' = 1) {k : ℕ} (z : A x ^ k = 0) : A (g *ᵥ x) ^ k = 0 := by
  rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (h x) k).eq, z, mul_zero, zero_mul]
theorem w954675.cexp (h : w954675 A g) (e : g * g' = 1) (z : IsNilpotent (A x)) : g * exp (A x) = exp (A (g *ᵥ x)) * g := by
  obtain ⟨k, z⟩ := z
  rw [IsNilpotent.exp_eq_sum z, IsNilpotent.exp_eq_sum (h.v509967 e z), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right (h x) i).eq]
theorem w033987 (h : ∀ i b, g *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (g *ᵥ Pi.single i 1) *ᵥ g *ᵥ Pi.single b 1) : w954675 A g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, map_sum, Finset.sum_mul]
  rw [w656361, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul, map_smul, mul_smul_comm, smul_mul_assoc, Matrix.ext_of_mulVec_single (M := g * A (Pi.single i 1))
      (N := A (g *ᵥ Pi.single i 1) * g) fun b => by rw [← mulVec_mulVec, h, mulVec_mulVec]]
section
variable (l : w829584 A)
include l
theorem w829584.v791575 : IsUnit (w141995 A).det := isUnit_iff_ne_zero.2 fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  exact a (l.nd v fun x => by rw [← w785253, b, dotProduct_zero])
theorem w829584.rep (φ : w295602 n K →ₗ[K] K) : ∃ y, ∀ x, (A x * A y).trace = φ x := ⟨(w141995 A)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [← w785253, mulVec_mulVec, mul_nonsing_inv _ l.v791575, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem w829584.inj (h : A y = 0) : y = 0 := l.nd y fun x => by rw [h, mul_zero, trace_zero]
theorem w829584.v308409 (x y z) : (A (A x *ᵥ y) * A z).trace = -(A y * A (A x *ᵥ z)).trace := by
  rw [l.w059037, l.w059037, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (A y) (A z)]
theorem w829584.v668078 {δ : w427199 n K} (h : ∀ x, A (δ *ᵥ x) = δ * A x - A x * δ) : ∃ y, δ = A y := by
  obtain ⟨y, e⟩ := l.rep (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ A)
  refine ⟨y, Matrix.ext_of_mulVec_single fun b => sub_eq_zero.1 (l.nd _ fun a => ?_)⟩
  have : _ = (A (A (Pi.single b 1) *ᵥ a) * δ).trace := e (A (Pi.single b 1) *ᵥ a)
  rw [l.w059037] at this
  rw [map_sub, h, l.w059037]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (A a) _ (A (Pi.single b 1))] at this ⊢
  exact sub_eq_zero.2 this.symm
theorem w829584.v728589 (h : IsNilpotent (A x)) : ∃ z, A x *ᵥ A x *ᵥ z = x := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (A x * A x).mulVecLin) (x := x)
    (fun ⟨z, e⟩ => f ⟨z, (mulVec_mulVec _ _ _).trans e⟩) inferInstance
  obtain ⟨y, hy⟩ := l.rep φ
  have z : A x *ᵥ A x *ᵥ y = 0 := l.nd _ fun v => by
    have : φ ((A x * A x) *ᵥ v) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, l.v308409, l.v308409, neg_neg] at this
  refine p ?_
  rw [← hy, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (w972923 K (Y := A (A x *ᵥ y)) h (by rw [l.w059037, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← l.w059037, z, map_zero])))).eq_zero
theorem w829584.w354342 (h : IsNilpotent (A x)) : w954675 A (exp (A x)) := fun y => by
  have n1 := (w562945 _ _).isNilpotent_add (w372653.v509967 h) (w915629.v509967 h)
  have c1 := (w817061 (A x) (A x)).add_right (w732677 (A x) (A x))
  have w570428 := c1.isNilpotent_sub (w289135.v509967 h) n1
  obtain ⟨c, e, f⟩ := w422105 w570428
  have z : (w250711 (A x) - (w717005 (A x) + w566685 (A x))) A = 0 := LinearMap.ext fun v => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, w807026, w064361, w312133, l.w059037, sub_add_cancel, sub_self, LinearMap.zero_apply]
  have := IsNilpotent.exp_add_of_commute (c1.sub_left rfl).symm n1 w570428
  rw [add_sub_cancel, e, mul_assoc, (f _ rfl).eq, IsNilpotent.exp_add_of_commute (w562945 _ _) (w372653.v509967 h) (w915629.v509967 h), ← w289135.exp h, ← w372653.exp h,
    ← w915629.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this A) y
  simpa only [Module.End.mul_apply, LinearMap.add_apply, z, map_zero, add_zero, Module.End.one_apply, w807026, w064361, w312133] using this
theorem w829584.v222264 (h : w954675 A g) (u : IsNilpotent (g - 1)) : ∃ z, IsNilpotent (A z) ∧ g = exp (A z) := by
  obtain ⟨k, u⟩ := u
  obtain ⟨N, n1, w570428, -⟩ := w410350 k (g - 1) (by rw [pow_succ, u, zero_mul])
  rw [add_sub_cancel] at w570428
  have := (v975481 (w289135 (n := n) (K := K)) w372653 w915629 w817061 w732677 w562945 (one_mul 1) (one_mul 1) (.one_left N) n1
    (Polynomial.irreducible_X_sub_C (1 : K)).squarefree (by simp) (β := A) (LinearMap.ext fun x => by
      rw [one_mul, w570428, Module.End.mul_apply, w807026, w064361, w312133]; exact h x)).2
  obtain ⟨z, rfl⟩ := l.v668078 (δ := N) fun x => eq_sub_of_add_eq (by
    have := (LinearMap.congr_fun this x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, w807026, w064361, w312133] at this)
  exact ⟨z, n1, w570428.symm⟩
end
variable (K) in
def w833574 (d : Fin n → ℤ) : w427199 n K := diagonal fun a => (d a : K)
theorem w321791 : w833574 K (-d) = -w833574 K d := by simp [w833574]
variable (A) in
def w927134 (d : Fin n → ℤ) : Prop := ∀ i a b, A (Pi.single i 1) a b ≠ 0 → d a = d i + d b
theorem w665387 (v : Fin n → K) (i) : diagonal v *ᵥ Pi.single i 1 = v i • (Pi.single i 1 : w295602 n K) := by
  ext a; by_cases e : a = i <;> simp [e]
theorem w536605 (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem w829584.w726233 (l : w829584 A) (h : A x = w833574 K d) : w927134 A d := fun i a b z => by
  have := l.w059037 x (Pi.single i 1)
  rw [h, w833574, w665387, map_smul] at this
  have := w536605 this a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
  exact Int.cast_injective (α := K) (mul_right_cancel₀ z (by push_cast; linear_combination -this))
variable (K d S) in
def w734571 : Submodule K (w295602 n K) where
  carrier := {y | ∀ a, d a ∉ S → y a = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (K d S) in
def w943200 : Submodule K (w427199 n K) where
  carrier := {g | ∀ a b, d a - d b ∉ S → g a b = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
theorem w769001 (h : g ∈ w943200 K d S) (h' : y ∈ w734571 K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g *ᵥ y ∈ w734571 K d S'' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => by
    by_cases c : d b ∈ S'
    · rw [h a b fun z => f (sub_add_cancel (d a) _ ▸ k _ z _ c), zero_mul]
    · rw [h' b c, mul_zero]
theorem w047662 (h : g ∈ w943200 K d S) (h' : g' ∈ w943200 K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g * g' ∈ w943200 K d S'' := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases c : d s - d b ∈ S'
    · rw [h a s fun z => f (sub_add_sub_cancel (d a) _ _ ▸ k _ z _ c), zero_mul]
    · rw [h' s b c, mul_zero])
theorem w865053 (r : w927134 A d) (h : y ∈ w734571 K d S) : A y ∈ w943200 K d S := w656361 (A := A) y ▸ sum_mem fun i _ => by
  by_cases c : d i ∈ S
  · exact Submodule.smul_mem _ _ fun a b f => by_contra fun z => f (by rwa [r i a b z, add_sub_cancel_right])
  · rw [h i c, zero_smul]; exact zero_mem _
theorem w472070 {b} (h : d b ∈ S) : (Pi.single b 1 : w295602 n K) ∈ w734571 K d S := fun _ f => Pi.single_eq_of_ne (fun z => f (by rwa [z])) _
theorem w957530 (h : g ∈ w943200 K d (Iio 0)) : IsNilpotent g := by
  have : ∀ k : ℕ, g ^ (k + 1) ∈ w943200 K d (Iio (-k)) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact w047662 ih h fun s a t b => by simp only [mem_Iio] at *; omega
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => (d p.2 - d p.1).toNat
  exact ⟨B + 1, Matrix.ext fun a b => this B a b (by have := hB (a, b); simp only [mem_Iio] at *; omega)⟩
theorem w149752 (r : w927134 A d) {j} (h : d j ≠ 0) : IsNilpotent (A (Pi.single j 1)) := h.lt_or_gt.elim (fun c => w957530 (w865053 r (w472070 c))) fun c =>
  w957530 (d := -d) (w865053 (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) (w472070 (neg_neg_of_pos c)))
theorem w105891 (h : g - 1 ∈ w943200 K d (Iio 0)) (a b) (e : d b < d a) : g a b = 0 := by
  have := h a b (by simp only [mem_Iio]; omega)
  rwa [Matrix.sub_apply, one_apply_ne fun z => by simp [z] at e, sub_zero] at this
theorem w800970 (h : ∀ a b, d a < d b → g a b = 0) (e : g * g' = 1) (a b) (f : d a < d b) : g' a b = 0 := by
  haveI := invertibleOfRightInverse _ _ e
  rw [← inv_eq_right_inv e]
  exact blockTriangular_inv_of_blockTriangular (b := -d) (fun a b c => h a b (neg_lt_neg_iff.1 c)) (neg_lt_neg f)
theorem w755921 (r : w927134 A d) (h : w954675 A g) (p : ∀ c, v592540 (v777704 K fun a => c ≤ d a) g ≠ 0) :
    ∃ Y u', w954675 A (g * Y) ∧ g * Y - 1 ∈ w943200 K d (Iio 0) ∧ g * Y * u' = 1 ∧ ∀ a b, d a < d b → Y a b = 0 := by
  have w136914 : ∀ c (y : w295602 n K) a, ((v777704 K fun a => c ≤ d a) *ᵥ y) a = if c ≤ d a then y a else 0 := fun c y a => by
    simp [v777704, mulVec_diagonal]
  have inj : ∀ c, ∀ y ∈ w734571 K d (Ici c), g *ᵥ y ∈ w734571 K d (Iio c) → y = 0 := fun c y a b => eq_zero_of_mulVec_eq_zero (p c) (by
    have : (v777704 K fun a => c ≤ d a) *ᵥ y = y := funext fun s => by rw [w136914]; split_ifs with f; exacts [rfl, (a s f).symm]
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, one_mulVec, sub_self, add_zero]
    funext s; rw [w136914]; split_ifs with f; exacts [b s f.not_gt, rfl])
  have w020667 : ∀ b, ∃ y ∈ w734571 K d (Ici (d b)), g *ᵥ y - Pi.single b 1 ∈ w734571 K d (Iio (d b)) := fun b => by
    obtain ⟨y, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (p (d b)).isUnit) (Pi.single b 1)
    refine ⟨(v777704 K fun a => d b ≤ d a) *ᵥ y, fun a f => (w136914 _ _ _).trans (if_neg f), fun a f => ?_⟩
    rw [← e, add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, w136914, w136914,
      if_pos (not_lt.1 f), if_pos (not_lt.1 f), sub_self, add_zero, sub_self]
  choose y w223984 y2 using w020667
  have c : ∀ b, (g * (of y)ᵀ) *ᵥ Pi.single b 1 = g *ᵥ y b := fun b => by rw [← mulVec_mulVec, mulVec_single_one]; rfl
  have s0 : (of y)ᵀ ∈ w943200 K d (Ici 0) := fun a b f => w223984 b a fun z => f (mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 z)))
  have s1 : g * (of y)ᵀ - 1 ∈ w943200 K d (Iio 0) := fun a b f => by
    have := y2 b a fun z => f (mem_Iio.2 (sub_neg.2 (mem_Iio.1 z)))
    rw [← c, ← one_mulVec (Pi.single b (1 : K)), mulVec_mulVec, mul_one, ← sub_mulVec] at this
    simpa using this
  obtain ⟨u', hu⟩ := (w957530 s1).isUnit_add_one.exists_right_inv
  refine ⟨_, u', w033987 fun i b => ?_, s1, by rwa [sub_add_cancel] at hu, fun a b f => s0 a b (sub_neg.2 f).not_ge⟩
  have w : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ w734571 K d {d i + d b} := w769001 (w865053 r (w472070 (S := {d i}) rfl)) (w472070 (S := {d b}) rfl)
    (by rintro _ rfl _ rfl; rfl)
  have := inj (d i + d b) _ (sub_mem (w769001 s0 w (by rintro s a _ rfl; simpa using a)) (w769001 (w865053 r (w223984 i)) (w223984 b) fun _ a _ b =>
      mem_Ici.2 (add_le_add (mem_Ici.1 a) (mem_Ici.1 b)))) (by
    convert sub_mem (w769001 s1 w (S'' := Iio (d i + d b)) (by rintro s a _ rfl; simpa using a)) (add_mem (add_mem
      (w769001 (w865053 r (y2 i)) (y2 b) fun _ a _ b => mem_Iio.2 (add_lt_add (mem_Iio.1 a) (mem_Iio.1 b))) (w769001 (w865053 r (y2 i)) (w472070 (S := {d b}) rfl)
        (by rintro s a _ rfl; simpa using a))) (w769001 (w865053 r (w472070 (S := {d i}) rfl)) (y2 b) (by rintro _ rfl s a; simpa using a))) using 1
    simp only [mulVec_sub, h.w059037, sub_mulVec, map_sub, one_mulVec, ← mulVec_mulVec]
    abel)
  rw [c, c, ← h.w059037, ← mulVec_mulVec, sub_eq_zero.1 this]
variable (A d) in
structure v476208 (g u u' m v v' : w427199 n K) : Prop where
  hu : w954675 A u ∧ u - 1 ∈ w943200 K d (Iio 0) ∧ u * u' = 1
  w573381 : w954675 A v ∧ v - 1 ∈ w943200 K (-d) (Iio 0) ∧ v * v' = 1
  hm : ∀ a b, d a ≠ d b → m a b = 0
  eq : g = u * m * v'
theorem v382616 (r : w927134 A d) (h : w954675 A g) (e : g * g' = 1) (p : ∀ c, v592540 (v777704 K fun a => c ≤ d a) g ≠ 0) : ∃ u u' m v v', v476208 A d g u u' m v v' := by
  obtain ⟨Y, u', a1, a2, a3, w560602⟩ := w755921 r h p
  have e1 : u' * g * Y = 1 := by rw [mul_assoc, mul_eq_one_comm.1 a3]
  have e2 := mul_eq_one_comm.1 e1
  obtain ⟨m, v', w747348, w583709, w462446, w810668⟩ := w755921 (d := -d) (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add])
    (((a1.v308409 a3).mul h).v308409 e1) fun c => left_ne_zero_of_mul (by
      rw [← w739174 w415353 (Or.inl (w950257 fun a b s t => w560602 a b (by simp only [Pi.neg_apply] at s t; omega))), e2, w198713 w415353]
      exact one_ne_zero)
  refine ⟨_, u', m, _, v', ⟨a1, a2, a3⟩, ⟨w747348, w583709, w462446⟩, fun a b f => f.lt_or_gt.elim (fun c => ?_) fun c => w810668 a b (neg_lt_neg c),
    by rw [mul_assoc g, mul_assoc g, w462446, mul_one]⟩
  rw [← one_mul m, ← e1, mul_assoc]
  exact w047662 (d := d) (S := Ici 0) (S' := Ici 0) (S'' := Ici 0) (fun a b f => w800970 w560602 e2 a b (sub_neg.1 (not_le.1 f)))
    (fun a b f => w105891 w583709 a b (neg_lt_neg (sub_neg.1 (not_le.1 f)))) (fun _ a _ b => mem_Ici.2 (add_nonneg (mem_Ici.1 a) (mem_Ici.1 b)))
      a b (sub_neg.2 c).not_ge
end

variable {K : Type} [NormedField K] [CharZero K] {A : w103826 n K} {d : Fin n → ℤ} {ι : Type} {u u' : ι → w427199 n K} {h : w295602 n K}
theorem w829584.w025222 (l : w829584 A) (a : ∀ i, w954675 A (u i)) (e : ∀ i, u i * u' i = 1) (b : w989057 u) : w989057 u' := by
  convert (w989057.const (w141995 A)⁻¹).mul ((w989057.const (w141995 A)).mul b).v159054 using 2 with i
  rw [← nonsing_inv_mul_cancel_left _ (u' i) l.v791575]
  congr 1
  ext s t
  have := (a i).v159054 (e i) (Pi.single t 1) (Pi.single s 1)
  rw [← w796332, ← w796332, mulVec_mulVec, mulVec_mulVec] at this
  simpa using this.symm
theorem w829584.w375114 (l : w829584 A) (hh : A h = w833574 K d) (a : ∀ i, w954675 A (u i) ∧ u i - 1 ∈ w943200 K d (Iio 0) ∧ u i * u' i = 1)
    (b : ∀ j, d j ≠ 0 → (fun i => (w833574 K d * A (u' i *ᵥ Pi.single j 1)).trace) ∈ w439279 K ι) : w989057 u := by
  have r := l.w726233 hh
  have h0 : h ∈ w734571 K d {0} := fun s f => by
    have := congrFun (l.alt h h) s
    rw [hh, Pi.neg_apply, w833574, mulVec_diagonal, self_eq_neg] at this
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 f)
  have w223984 : ∀ i, A ((u i - 1) *ᵥ h) ∈ w943200 K d (Iio 0) := fun i => w865053 r (w769001 (a i).2.1 h0 (by rintro s p _ rfl; simpa using p))
  have y2 : ∀ j, (fun i => (w141995 A *ᵥ (u i - 1) *ᵥ h) j) ∈ w439279 K ι := fun j => by
    by_cases c : d j = 0
    · convert zero_mem (w439279 K ι) using 1
      funext i
      exact (w796332 _ _).trans (Finset.sum_eq_zero fun s _ => w047662 (S'' := Iio 0) (w865053 r (w472070 (S := {0}) c)) (w223984 i)
        (by rintro _ rfl s p; simpa using p) s s (by simp))
    · convert sub_mem (b j c) (w108655 ((w141995 A *ᵥ h) j)) using 1
      funext i
      rw [sub_mulVec, one_mulVec, mulVec_sub, Pi.sub_apply, w796332, (a i).1.v159054 (a i).2.2, hh]; rfl
  have w501625 : w989057 fun i => A ((u i - 1) *ᵥ h) := fun s t => by
    convert w603073 Finset.univ fun k _ => w583675 (w603073 Finset.univ fun j _ => w583675 (w108655 ((w141995 A)⁻¹ k j)) (y2 j))
      (w108655 (A (Pi.single k 1) s t)) using 2 with i
    beta_reduce
    rw [w656361, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * A (Pi.single k 1) s t) ?_
    generalize (u i - 1) *ᵥ h = w
    conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ l.v791575, ← mulVec_mulVec]
    rfl
  intro s t
  by_contra f
  obtain ⟨s, p, q⟩ := exists_max_image {s | (fun i => u i s t) ∉ w439279 K ι} d (toFinite _) ⟨s, f⟩
  refine p ?_
  by_cases c : d s < d t
  · have z : (d t - d s : K) ≠ 0 := by exact_mod_cast sub_ne_zero.2 c.ne'
    convert w583675 (w603073 Finset.univ (f := fun k i => A ((u i - 1) *ᵥ h) s k * u i k t) fun k _ => ?_) (w108655 (d t - d s : K)⁻¹)
      using 2 with i
    · rw [← Matrix.mul_apply, sub_mulVec, one_mulVec, map_sub, sub_mul, ← (a i).1, hh, w833574, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      field_simp
    by_cases e : d s < d k
    · exact w583675 (w501625 s k) (by_contra fun z => e.not_ge (q k z))
    · convert zero_mem (w439279 K ι) using 1
      funext i
      exact mul_eq_zero_of_left (w223984 i s k fun z => e (sub_neg.1 (mem_Iio.1 z))) _
  · convert w108655 ((1 : w427199 n K) s t) using 2 with i
    exact sub_eq_zero.1 ((a i).2.1 s t fun z => c (sub_neg.1 (mem_Iio.1 z)))
theorem w829584.w641148 (l : w829584 A) (hh : A h = w833574 K d) (G : Subgroup (w427199 n K)ˣ) (g1 : ∀ g ∈ G, w954675 A g.1)
    (g2 : ∀ j, d j ≠ 0 → ∀ s : K, ∃ g ∈ G, g.1 = exp (A (s • Pi.single j 1))) : ∃ (p : G → G × G) (u u' m v v' : G → w427199 n K),
      (range p).Finite ∧ w989057 u ∧ w989057 v ∧ ∀ g, v476208 A d ((p g).1 * g * (p g).2).1.1 (u g) (u' g) (m g) (v g) (v' g) := by
  have r := l.w726233 hh
  obtain ⟨B, hB⟩ := Finite.exists_le fun a => |d a|
  obtain ⟨s, p, s1, p1, p2, w042049⟩ := v202846 (w425550 (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) (fun q : G × G => q.1.1.1) (fun q => q.2.1.1)
    fun g : G => g.1.1) fun y => ⟨(1, y⁻¹), by simp [w489330]⟩
  choose u u' m v v' c using fun g : G => v382616 r (g1 _ ((p g).1 * g * (p g).2).2) (Units.mul_inv _) fun c => by
    convert Finset.prod_ne_zero_iff.1 (p2 g) (max (-|B|) (min c (|B| + 1))) (Finset.mem_Icc.2 (by have := abs_nonneg B; omega)) using 4 with a
    have := abs_le.1 ((hB a).trans (le_abs_self B))
    omega
  have key : ∀ {w w' : G → w427199 n K} j, d j ≠ 0 → (∀ g, w954675 A (w g) ∧ w g * w' g = 1) → (∀ t : K, ∃ F : G × G → G × G, ∀ g,
      w449706 d (Finset.Icc (-|B|) (|B| + 1)) ((F (p g)).1.1.1 * g.1.1 * (F (p g)).2.1.1) = w449706 d (Finset.Icc (-|B|) (|B| + 1))
        (exp (A (w' g *ᵥ t • Pi.single j 1))) * w449706 d (Finset.Icc (-|B|) (|B| + 1)) ((p g).1 * g * (p g).2).1.1) →
      (fun g => (w833574 K d * A (w' g *ᵥ Pi.single j 1)).trace) ∈ w439279 K G := fun {w w'} j e a b => by
    obtain ⟨N, z⟩ := w149752 r e
    have z' := fun g => ((a g).1.v308409 (a g).2).v509967 (mul_eq_one_comm.1 (a g).2) z
    convert v739766 (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) z' fun t => ?_ using 2 with g
    · refine (add_eq_left.2 (mul_eq_zero_of_right ((|B| + 1 : ℤ) : K) (isNilpotent_trace_of_isNilpotent ⟨N, z' g⟩).eq_zero)).symm.trans ?_
      rw [Finset.sum_comm, trace, trace, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := abs_le.1 ((hB a).trans (le_abs_self B))
      rw [← Finset.sum_filter, Finset.sum_const, show (Finset.Icc (-|B|) (|B| + 1)).filter (· ≤ d a) = Finset.Icc (-|B|) (d a) from
        Finset.ext fun c => by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc, nsmul_eq_mul, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega), diag_apply, diag_apply, w833574, diagonal_mul]
      push_cast; ring
    obtain ⟨F, f⟩ := b t
    convert w052791 s1 p1 fun q _ => w042049 (F q) using 2 with g
    rw [← map_smul, ← mulVec_smul]
    exact eq_div_of_mul_eq (p2 g) (f g).symm
  have w110838 : ∀ {j}, d j ≠ 0 → ∀ t : K, IsNilpotent (A (t • Pi.single j 1)) := fun e t => by rw [map_smul]; exact (w149752 r e).smul t
  have w654060 : ∀ g a b, d a < d b → v' g a b = 0 := fun g => w800970 (fun a b f => w105891 (c g).w573381.2.1 a b (neg_lt_neg f)) (c g).w573381.2.2
  have ul := fun g => w105891 (c g).hu.2.1
  have w222759 : ∀ g a b, d b < d a → m g a b = 0 := fun g a b f => (c g).hm a b f.ne'
  have mu : ∀ g a b, d a < d b → m g a b = 0 := fun g a b f => (c g).hm a b f.ne
  refine ⟨p, u, u', m, v, v', s1.subset (range_subset_iff.2 p1), l.w375114 hh (fun g => (c g).hu) fun j e => key j e
    (fun g => ⟨(c g).hu.1, (c g).hu.2.2⟩) fun t => ?_, l.w375114 (h := -h) (by rw [map_neg, hh, w321791]) (fun g => (c g).w573381) fun j e => ?_, c⟩
  · obtain ⟨x, x1, w838305⟩ := g2 j e t
    refine ⟨fun q => (⟨x, x1⟩ * q.1, q.2), fun g => ?_⟩
    have := ((c g).hu.1.v308409 (c g).hu.2.2).cexp (mul_eq_one_comm.1 (c g).hu.2.2) (w110838 e t)
    rw [show ((⟨x, x1⟩ * (p g).1 : G).1.1 * g.1.1 * (p g).2.1.1) = x.1 * ((p g).1 * g * (p g).2).1.1 by simp [mul_assoc], (c g).eq, w838305,
      ← one_mul (exp _), ← (c g).hu.2.2, mul_assoc (u g) (u' g), this, ← mul_assoc, ← mul_assoc, mul_assoc (u g), mul_assoc _ (u' g),
      mul_eq_one_comm.1 (c g).hu.2.2, mul_one, w209075 (Or.inr (w654060 g)), w209075 (Or.inr (mu g)), w209075 (Or.inl (ul g)),
      w209075 (Or.inr (w654060 g)), w209075 (Or.inr (mu g))]
    ring
  have e : d j ≠ 0 := neg_ne_zero.1 e
  convert neg_mem (key j e (fun g => ⟨(c g).w573381.1, (c g).w573381.2.2⟩) fun t => ?_) using 2 with g
  · rw [w321791, neg_mul, trace_neg]; rfl
  obtain ⟨x, x1, w838305⟩ := g2 j e t
  refine ⟨fun q => (q.1, q.2 * ⟨x, x1⟩), fun g => ?_⟩
  have := ((c g).w573381.1.v308409 (c g).w573381.2.2).cexp (mul_eq_one_comm.1 (c g).w573381.2.2) (w110838 e t)
  rw [show ((p g).1.1.1 * g.1.1 * ((p g).2 * ⟨x, x1⟩ : G).1.1) = ((p g).1 * g * (p g).2).1.1 * x.1 by simp [mul_assoc], (c g).eq, w838305,
    mul_assoc _ (v' g), this, mul_assoc, mul_assoc, w209075 (Or.inl (ul g)), w209075 (Or.inl (w222759 g)), w209075 (Or.inr (w654060 g)),
    w209075 (Or.inl (ul g)), w209075 (Or.inl (w222759 g))]
  ring

end w581521.w209888.w559729
