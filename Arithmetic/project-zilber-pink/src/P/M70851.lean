import P.M58596
import P.M00794
import P.M49511
import P.M94213

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix w174642.B
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR w217070 v804937 v972529 w129794)
variable {g n : ℕ}
section
variable {R : Type} [CommRing R]
theorem w604243 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B :=
  w307637 fun _ v => congrArg _ (h v)
def v407895 : (w613553 g → R) →ₗ[R] (w613553 g → R) →ₗ[R] R := Matrix.toBilin' (J (Fin g) R)
theorem w846634 (u v : w613553 g → R) : v407895 u v = u ⬝ᵥ J (Fin g) R *ᵥ v := toBilin'_apply' _ u v
theorem w433376 (u v : w613553 g → R) : v407895 u v = -v407895 v u := by
  rw [w846634, w846634, dotProduct_mulVec u, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem w825177 (u v : w613553 g → R) : v407895 u (J (Fin g) R *ᵥ v) = -(u ⬝ᵥ v) := by
  rw [w846634, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg]
theorem w691462 {A : v460876 g R} : w238469 A ↔ ∀ u v, v407895 (A *ᵥ u) v = -v407895 u (A *ᵥ v) := by
  have e : ∀ u v, u ⬝ᵥ (Aᵀ * J (Fin g) R + J (Fin g) R * A) *ᵥ v = v407895 (A *ᵥ u) v + v407895 u (A *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose, w846634, w846634]
  exact ⟨fun h u v => eq_neg_of_add_eq_zero_left (by rw [← e, h, zero_mulVec, dotProduct_zero]),
    fun h => w307637 fun u v => by rw [e, h, neg_add_cancel, zero_mulVec, dotProduct_zero]⟩
variable (g R) in
def w660852 : Submodule R (v460876 g R) where
  carrier := {A | w238469 A}
  add_mem' := fun {A B} (a : w238469 A) (b : w238469 B) => show w238469 (A + B) by
    unfold w238469 at *; rw [transpose_add]; linear_combination (norm := noncomm_ring) a + b
  zero_mem' := show w238469 0 by simp [w238469]
  smul_mem' := fun c A (a : w238469 A) => show w238469 (c • A) by
    unfold w238469 at *; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
theorem w133299 {A B : v460876 g R} (a : w238469 A) (b : w238469 B) : w238469 (A * B - B * A) := by
  unfold w238469 at *
  rw [transpose_sub, transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) Bᵀ * a - Aᵀ * b + a * B - b * A
theorem w923781 : w238469 (J (Fin g) R) := by rw [w238469, J_transpose, neg_mul, neg_add_cancel]
theorem w666946 {S : Type} [CommRing S] (f : R →+* S) {A : v460876 g R} (a : w238469 A) : w238469 (A.map f) := by
  have := congrArg f.mapMatrix a
  rw [map_add, map_mul, map_mul, map_zero] at this
  have e : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  rwa [e] at this
theorem w428365 (u v w : w613553 g → R) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := funext fun i => by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
def v728589 (u v : w613553 g → R) : v460876 g R := (vecMulVec u v + vecMulVec v u) * J (Fin g) R
theorem w777447 (u v z : w613553 g → R) : v728589 u v *ᵥ z = v407895 v z • u + v407895 u z • v := by
  rw [v728589, ← mulVec_mulVec, add_mulVec, w428365, w428365, w846634, w846634]
theorem w547501 (u v : w613553 g → R) : v728589 u v = v728589 v u := by rw [v728589, v728589, add_comm]
theorem w952811 (u v : w613553 g → R) : w238469 (v728589 u v) := w691462.2 fun a b => by
  simp only [w777447, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [w433376 a u, w433376 a v]; ring
theorem w800672 {A : v460876 g R} (a : w238469 A) (u v : w613553 g → R) : A * v728589 u v - v728589 u v * A = v728589 (A *ᵥ u) v + v728589 u (A *ᵥ v) :=
  w604243 fun z => by
    simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, w777447, mulVec_add, mulVec_smul, w691462.1 a]
    module
theorem w277997 (u : w613553 g → R) (A : v460876 g R) : v728589 u u * A * v728589 u u = (2 * v407895 u (A *ᵥ u)) • v728589 u u := w604243 fun z => by
  simp only [smul_mulVec, ← mulVec_mulVec, w777447, mulVec_add, mulVec_smul, map_add, map_smul, smul_eq_mul]
  module
theorem w997326 (u u' v : w613553 g → R) : v728589 (u - u') v = v728589 u v - v728589 u' v := w604243 fun z => by
  simp only [sub_mulVec, w777447, map_sub, LinearMap.sub_apply]; module
theorem w986162 (c : R) (u v : w613553 g → R) : v728589 (c • u) v = c • v728589 u v := w604243 fun z => by
  simp only [smul_mulVec, w777447, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

variable (R) in
def v153280 (b : Fin n → v460876 g ℤ) : w295602 n R →ₗ[R] v460876 g R := Fintype.linearCombination R fun i => (b i).map (Int.cast : ℤ → R)
variable {b : Fin n → v460876 g ℤ}
theorem w845736 (x : w295602 n R) : v153280 R b x = ∑ i, x i • (b i).map (Int.cast : ℤ → R) := rfl
theorem w230028 {S : Type} [CommRing S] (f : R →+* S) (x : w295602 n R) : (v153280 R b x).map f = v153280 S b (f ∘ x) := by
  ext p q; simp [w845736, Matrix.sum_apply]
end
structure v574918 (L : w148367 n) (b : Fin n → v460876 g ℤ) : Prop where
  inj : Function.Injective (v153280 ℤ b)
  sp : ∀ i, w238469 (b i)
  w020667 : ∀ A, w238469 A → ∃ a, v153280 ℤ b a = A
  lie : ∀ i j, b i * b j - b j * b i = ∑ k, L.c i k j • b k

theorem w502884 (g : ℕ) : ∃ (n : ℕ) (L : w148367 n) (b : Fin n → v460876 g ℤ), v574918 L b := by
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (v460876 g ℤ)) (w660852 g ℤ)
  let b : Fin n → v460876 g ℤ := fun i => (B i).1
  have e : ∀ a, v153280 ℤ b a = (B.equivFun.symm a).1 := fun a => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl
  have inj : Function.Injective (v153280 ℤ b) := fun x y h => B.equivFun.symm.injective (Subtype.ext (by rw [← e, ← e, h]))
  have w020667 : ∀ A, w238469 A → ∃ a, v153280 ℤ b a = A := fun A a => ⟨B.equivFun ⟨A, a⟩, by rw [e, LinearEquiv.symm_apply_apply]⟩
  choose c hc using fun i j => w020667 (b i * b j - b j * b i) (w133299 (B i).2 (B j).2)
  have z : ∀ x, v153280 ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, v153280 ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * v153280 ℤ b x - v153280 ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨n, ⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => w604243 fun x => inj ?_⟩, b, inj, fun i => (B i).2, w020667, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring

section
variable {L : w148367 n} {b : Fin n → v460876 g ℤ} (h : v574918 L b)
include h
section
variable {R : Type} [CommRing R]
theorem v574918.w059037 (x y : w295602 n R) : v153280 R b (ad L R x *ᵥ y) = v153280 R b x * v153280 R b y - v153280 R b y * v153280 R b x :=
  w174642.B.w059037 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y
theorem v574918.w154094 (x : w295602 n R) : w238469 (v153280 R b x) :=
  w845736 (b := b) x ▸ (w660852 g R).sum_mem fun i _ => (w660852 g R).smul_mem (x i) (w666946 (Int.castRingHom R) (h.sp i))
end
theorem v574918.w271788 {N : ℕ} (p : 0 < N) : Function.Injective (v153280 (ZMod N) b) := (injective_iff_map_eq_zero _).2 fun x e => by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  have : ∀ i j, ∃ c, v153280 ℤ b a i j = N * c := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1
    (congrFun₂ ((w230028 (Int.castRingHom (ZMod N)) a).trans ((congrArg _ (funext ha)).trans e)) i j)
  choose B hB using this
  have e' : v153280 ℤ b a = (N : ℤ) • of B := Matrix.ext hB
  obtain ⟨a', q⟩ := h.w020667 (of B) (by
    have := h.w154094 a
    rw [e', w238469, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at this
    exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 p.ne'))
  rw [← q, ← map_smul] at e'
  ext i
  rw [← ha, h.inj e']
  simp
variable {R : Type} [Field R] [CharZero R]
theorem v574918.w843041 : Function.Injective (v153280 R b) := by
  have a : LinearIndependent ℤ fun i (p : w613553 g × w613553 g) => b i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x e =>
    congrFun (h.inj (a₁ := x) (a₂ := 0) (Matrix.ext fun p q => by
      simpa [w845736, Matrix.sum_apply, -zsmul_eq_mul] using congrFun e (p, q)))
  refine (injective_iff_map_eq_zero _).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [w845736, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem v574918.w246833 {A : v460876 g R} (a : w238469 A) : ∃ x, v153280 R b x = A := by
  have e : ∀ S : v460876 g R, S - J (Fin g) R * -Sᵀ * J (Fin g) R ∈ (v153280 R b).range := fun S => by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q u v => simpa only [transpose_add, neg_add, mul_add, add_mul, add_sub_add_comm] using add_mem u v
    | h_std_basis i j x =>
      obtain ⟨c, hc⟩ := h.w020667 (single i j 1 - J (Fin g) ℤ * -(single i j 1)ᵀ * J (Fin g) ℤ) (by
        have := J_squared (Fin g) ℤ
        rw [w238469, transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, J_transpose]
        generalize (single i j 1 : v460876 g ℤ)ᵀ = T
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * single i j 1 * this + this * T * J (Fin g) ℤ)
      refine ⟨x • (Int.castRingHom R ∘ c), ?_⟩
      have w271445 : (Int.castRingHom R).mapMatrix (J (Fin g) ℤ) = J (Fin g) R := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have s0 : ∀ i j, x • (Int.castRingHom R).mapMatrix (single i j 1 : v460876 g ℤ) = single i j x := fun i j => by
        ext p q; simp [single_apply]
      rw [map_smul, ← w230028, hc, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, map_neg, w271445, transpose_single,
        transpose_single, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, smul_neg, s0, s0]
  obtain ⟨x, hx⟩ := e A
  refine ⟨(2 : R)⁻¹ • x, ?_⟩
  have := J_squared (Fin g) R
  unfold w238469 at a
  rw [map_smul, hx, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  linear_combination (norm := noncomm_ring) J (Fin g) R * a - this * A
end
section
variable {R : Type} [Field R] [CharZero R]
theorem w279557 (u : w613553 g → R) : v407895 u u = 0 := CharZero.eq_neg_self_iff.1 (w433376 u u)
omit [CharZero R] in
theorem w449308 {w : w613553 g → R} (h : w ≠ 0) : ∃ z, v407895 w z = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨J (Fin g) R *ᵥ Pi.single i (-(w i)⁻¹), by rw [w825177, dotProduct_single, mul_neg, neg_neg, mul_inv_cancel₀ hi]⟩
theorem w787581 {r w : w613553 g → R} (h : w ≠ 0) (e : v728589 r w = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := w449308 h
  have a := w777447 r w z
  rw [e, zero_mulVec, hz, one_smul] at a
  have := congrArg (v407895 · z) a
  simp only [map_zero, map_add, map_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, smul_eq_mul,
    mul_one] at this
  rwa [add_self_eq_zero.1 this.symm, zero_smul, add_zero, eq_comm] at a
theorem w105234 {A : v460876 g R} (a : w238469 A) (h : ∀ u, u ≠ 0 → A * v728589 u u - v728589 u u * A = 0) : A = 0 := w604243 fun u => by
  by_cases z : u = 0
  · rw [z, mulVec_zero, mulVec_zero]
  have := h u z
  rw [w800672 a, w547501 u, ← two_smul R] at this
  rw [w787581 z ((smul_eq_zero.1 this).resolve_left two_ne_zero), zero_mulVec]
end

theorem w608722 {b : Fin n → v460876 g ℤ} (a : w295602 n ℤ) : v886128 (v153280 ℤ b a) = v153280 ℚ b (w684624 a) := w230028 (Int.castRingHom ℚ) a
theorem w746477 {b : Fin n → v460876 g ℤ} (a : w295602 n ℚ) : toR (v153280 ℚ b a) = v153280 ℝ b (w729349 a) := w230028 (Rat.castHom ℝ) a
theorem w423111 : Function.Injective (v886128 : v460876 g ℤ → _) := Matrix.map_injective Int.cast_injective
theorem w103315 : Function.Injective (toR : v460876 g ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem w679049 {B : v460876 g ℤ} (h : w238469 (v886128 B)) : w238469 B := w423111 (by
  have e : (Int.castRingHom ℚ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply]
  change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_add, map_mul, map_mul, map_zero, e]
  exact h)
theorem w875959 {b : Fin n → v460876 g ℤ} (i : Fin n) : v153280 ℚ b (Pi.single i 1) = v886128 (b i) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
theorem w978149 {R : Type} [Field R] [CharZero R] (B : v460876 g ℤ) : (v886128 B).map (Rat.cast : ℚ → R) = B.map (Int.cast : ℤ → R) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
structure w558391 (D : w063846) (b : Fin D.n → v460876 g ℤ) (π : w300491 g → w295602 D.n ℝ) : Prop extends v574918 D.L b where
  bij : Set.BijOn π (w499241 g) D.X
  w040329 : ∀ τ ∈ w499241 g, w040329 τ = (2 : ℝ) • v153280 ℝ b (π τ)
theorem w326895 {D : w063846} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {π} (h : w568521 D ρ π) : ∃ b, ρ = v153280 ℚ b ∧ w558391 D b π := by
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := h
  choose b hb using fun i => (h3 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [w684624, e]⟩
  obtain rfl : ρ = v153280 ℚ b := (Pi.basisFun ℚ _).ext fun i => by rw [Pi.basisFun_apply, hb, w875959]
  refine ⟨b, rfl, ⟨fun x y e => funext fun i => Int.cast_injective (congrFun (h1 (a₁ := w684624 x) (a₂ := w684624 y) (by
    rw [← w608722, ← w608722, e])) i), fun i => w679049 ((h2 _).2 ⟨_, hb i⟩), fun A a => ?_, fun i j => w423111 ?_⟩, h5,
    fun τ t => (w911673 τ t).trans (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hb, toR, w978149]))⟩
  · obtain ⟨x, hx⟩ := (h2 _).1 (w666946 (Int.castRingHom ℚ) a)
    obtain ⟨c, rfl⟩ := (h3 x).2 ⟨A, hx⟩
    exact ⟨c, w423111 ((w608722 c).trans hx)⟩
  · have := h4 (Pi.single i 1) (Pi.single j 1)
    rw [hb, hb, ← w810138.w047994.w231131, ← w810138.w047994.w231131] at this
    refine ((map_sub (Int.castRingHom ℚ).mapMatrix _ _).trans (this.symm.trans (congrArg _ ?_))).trans
      (w608722 (b := b) fun k => D.L.c i k j).symm
    rw [w945512, w447472, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl

theorem w728920 (l1 : v804937) (w285968 : w129794) (pt : w174642.w188430) (on : w174642.w242089) : w833556 := fun g => by
  obtain ⟨n, L, b, h⟩ := w502884 g
  have p0 : ∀ τ, ∃ x, τ ∈ w499241 g → w040329 τ = (2 : ℝ) • v153280 ℝ b x := fun τ => by
    by_cases t : τ ∈ w499241 g
    · obtain ⟨x, hx⟩ := h.w246833 ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : w174642.v748001 L (π τ₀) g 0 := ⟨fun i => v886128 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.w843041 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => w666946 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, w845736]; simp only [w978149])⟩
  have io : ∀ x, c.v463679 x = (2 : ℝ) • v153280 ℝ b x := fun x => by
    rw [w290572, w232181, Fin.sum_univ_zero, add_zero, w698773, w845736]; simp only [c, w978149]
  have w628036 : ∀ τ ∈ w499241 g, c.w878349 τ (π τ) := fun τ t => w740267 c l1 t ((hπ τ t).trans (io _).symm)
  have o := w628036 _ t₀
  have m : π τ₀ ∈ w715738 L := open w174642.w990842 in
    ⟨w778835 c (w479350 l1 o), .of_dotProduct_mulVec_pos (w735293 w804354 (w650301 _)) fun y w253539 => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w891079, ← trace_neg, ← mul_neg]
      refine w379283 (w179971 l1 w285968 o) ?_ fun e => w253539 (h.w843041 ((w105234 (h.w154094 y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := w566642 c y
        have b := w333101 c (w479350 l1 o) y
        change _ = _ * -ad L ℝ (w456816 L _ *ᵥ y)
        generalize ad L ℝ (w456816 L _ *ᵥ y) = E at *
        generalize w456816 L _ = θ at *
        linear_combination (norm := noncomm_ring) w589363 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.w246833 (w952811 u u)
        rw [← hx, ← h.w059037, e, zero_mulVec, map_zero]⟩
  refine ⟨⟨n, L, π τ₀, m⟩, v153280 ℚ b, π, h.w843041, fun A => ⟨h.w246833, fun ⟨x, e⟩ => e ▸ h.w154094 x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (w608722 c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.w059037,
    ⟨fun τ t => w174642.w990842.w309647 pt m (w628036 τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [w875959, toR, w978149]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.w020667 B (w679049 (e ▸ h.w154094 a))
    exact ⟨c, h.w843041 (e.trans (w608722 c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, w785766 c ((w628036 τ o.1.1).2.symm.trans o.2)⟩

end w581521.w234091.w236753
