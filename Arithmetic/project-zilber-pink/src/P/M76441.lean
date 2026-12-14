import P.M58596
import P.M12715
import P.M73508

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091
open Matrix Module w581521.L
variable {n m k N : ℕ}

open TensorProduct in
theorem v807956 (B : Type) [CommRing B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : B →+* A),
    ∀ b, f b = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • b = 0 :=
  ⟨ℚ ⊗[ℤ] B, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom, fun _ =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ B 1)).trans
      ⟨fun ⟨s, h⟩ => ⟨s, nonZeroDivisors.coe_ne_zero s, h⟩, fun ⟨d, a, h⟩ => ⟨⟨d, mem_nonZeroDivisors_of_ne_zero a⟩, h⟩⟩⟩
structure w153331 where
  A : Type
  [r : CommRing A]
  [a : Algebra ℚ A]
  h : (ℕ → ℤ) →+* A
  z : ∀ x, h x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ d * x N
theorem w348002 : Nonempty w153331 := by
  obtain ⟨A, _, _, f, h⟩ := v807956 (∀ N : ℕ+, ZMod N)
  refine ⟨⟨A, f.comp (Pi.ringHom fun N : ℕ+ => (Int.castRingHom (ZMod N)).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) N)), fun x =>
    (h _).trans (exists_congr fun d => and_congr_right fun _ => ?_)⟩⟩
  have e : ∀ N : ℕ, d • (x N : ZMod N) = 0 ↔ (N : ℤ) ∣ d * x N := fun N => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, zsmul_eq_mul]
  exact ⟨fun a N p => (e N).1 (congrFun a ⟨N, p⟩), fun a => funext fun N => (e N).2 (a N N.2)⟩
def w691908 : Type := w348002.some.A
instance : CommRing w691908 := w348002.some.r
instance : Algebra ℚ w691908 := w348002.some.a
def hat : (ℕ → ℤ) →+* w691908 := w348002.some.h
theorem w617143 (x : ℕ → ℤ) (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ x N) : hat x = 0 :=
  (w348002.some.z x).2 ⟨1, one_ne_zero, fun N p => (h N p).mul_left 1⟩
theorem w020316 (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') (h : hat x = 0) (N : ℕ) (p : 0 < N) :
    (N : ℤ) ∣ x N := by
  obtain ⟨d, a, h⟩ := (w348002.some.z x).1 h
  have q := Nat.mul_pos (Int.natAbs_pos.2 a) p
  have e : d * N ∣ ((d.natAbs * N : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  simpa using dvd_add (c N _ q (Dvd.intro_left _ rfl)) ((mul_dvd_mul_iff_left a).1 (e.trans (h _ q)))
instance : Nontrivial w691908 := ⟨1, 0, fun h =>
  absurd (show (2 : ℤ) ∣ 1 from w020316 1 (fun _ _ _ _ => by simp) ((map_one hat).trans h) 2 two_pos) (by decide)⟩
theorem w154095 (a : ℤ) : hat (fun _ => a) = algebraMap ℚ w691908 a := (map_intCast hat a).trans (map_intCast _ a).symm

abbrev w892880 (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev w277309 (A : w892880 m n ℤ) : w892880 m n ℚ := A.map (Int.cast : ℤ → ℚ)
section
variable {A B C : w892880 m n ℤ}
theorem w014140 : w217210 N A B ↔ A.map (Int.castRingHom (ZMod N)) = B.map (Int.castRingHom (ZMod N)) :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
theorem w608540 : w217210 N A A := w014140.2 rfl
theorem w125699 (h : w217210 N A B) : w217210 N B A := w014140.2 (w014140.1 h).symm
theorem w917721 (h : w217210 N A B) (h' : w217210 N B C) : w217210 N A C := w014140.2 ((w014140.1 h).trans (w014140.1 h'))
theorem w587449 {A' B' : w892880 n k ℤ} (h : w217210 N A B) (h' : w217210 N A' B') : w217210 N (A * A') (B * B') := w014140.2 (by
  rw [Matrix.map_mul, Matrix.map_mul, w014140.1 h, w014140.1 h'])
theorem w825642 {N' : ℕ} (d : N ∣ N') (h : w217210 N' A B) : w217210 N A B := fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem w983224 (h : w217210 N A B) (a : w295602 n ℤ) (i : Fin m) : (N : ℤ) ∣ (A *ᵥ a - B *ᵥ a) i := by
  rw [← sub_mulVec, mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (h i j).mul_right _
end
def w966720 (u : ℕ → w892880 m n ℤ) : Prop := ∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N')
def v080706 (u : ℕ → w892880 m n ℤ) : w892880 m n w691908 := (Matrix.of fun i j N => u N i j).map hat
def w573381 (x : ℕ → w295602 n ℤ) : w295602 n w691908 := hat ∘ fun i N => x N i
def w693447 : w892880 m n ℚ →ₗ[ℚ] w892880 m n w691908 := (Algebra.linearMap ℚ w691908).mapMatrix
def w342685 : w295602 n ℚ →ₗ[ℚ] w295602 n w691908 := (Algebra.linearMap ℚ w691908).compLeft (Fin n)
variable {u v : ℕ → w892880 m n ℤ}
theorem w966720.const (A : w892880 m n ℤ) : w966720 fun _ => A := fun _ _ _ _ => w608540
theorem w966720.mul {w : ℕ → w892880 n k ℤ} (a : w966720 u) (b : w966720 w) : w966720 fun N => u N * w N :=
  fun N N' p d => w587449 (a N N' p d) (b N N' p d)
theorem w966720.v121055 (a : w966720 u) (b : w966720 v) : w966720 fun N => u N - v N := fun N N' p d i j => by
  have := dvd_sub (a N N' p d i j) (b N N' p d i j)
  rwa [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm] at this
theorem w001372 (u : ℕ → w892880 m n ℤ) (w : ℕ → w892880 n k ℤ) : v080706 (fun N => u N * w N) = v080706 u * v080706 w := by
  rw [v080706, v080706, v080706, ← Matrix.map_mul]; congr 1; ext i j N; simp [mul_apply]
theorem w233433 (u v : ℕ → w892880 m n ℤ) : v080706 (fun N => u N - v N) = v080706 u - v080706 v :=
  Matrix.ext fun i j => map_sub hat (fun N => u N i j) fun N => v N i j
theorem w302944 (A : w892880 m n ℤ) : v080706 (fun _ => A) = w693447 (w277309 A) := Matrix.ext fun i j => w154095 (A i j)
theorem w254000 (h : ∀ N, 0 < N → w217210 N (u N) (v N)) : v080706 u = v080706 v :=
  sub_eq_zero.1 ((w233433 u v).symm.trans (Matrix.ext fun i j => w617143 _ fun N p => h N p i j))
theorem w545402 (a : w966720 u) (b : w966720 v) : (∀ N, 0 < N → w217210 N (u N) (v N)) ↔ v080706 u = v080706 v :=
  ⟨w254000, fun h N p i j => w020316 (fun N => (u N - v N) i j) (fun N N' p d => a.v121055 b N N' p d i j)
    (congrFun₂ ((w233433 u v).trans (sub_eq_zero.2 h)) i j) N p⟩
theorem w349372 (u : ℕ → w892880 m n ℤ) (x : ℕ → w295602 n ℤ) : w573381 (fun N => u N *ᵥ x N) = v080706 u *ᵥ w573381 x := funext fun i => by
  refine .trans (congrArg hat ?_) (hat.map_mulVec (Matrix.of fun i j N => u N i j) (fun j N => x N j) i)
  ext N; simp [mulVec, dotProduct]
theorem w331823 (a : w295602 n ℤ) : w573381 (fun _ => a) = w342685 (w684624 a) := funext fun i => w154095 (a i)
theorem w048965 {x y : ℕ → w295602 n ℤ} (h : ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (x N - y N) i) : w573381 x = w573381 y := funext fun i =>
  sub_eq_zero.1 ((map_sub hat (fun N => x N i) fun N => y N i).symm.trans (w617143 _ fun N p => h N p i))
theorem w553346 (c : w966720 u) {a : w295602 n ℤ} {b : w295602 m ℤ} :
    (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i) ↔ v080706 u *ᵥ w342685 (w684624 a) = w342685 (w684624 b) := by
  rw [← w331823, ← w331823, ← w349372]
  exact ⟨w048965, fun h N p i => w020316 (fun N => (u N *ᵥ a - b) i) (fun N N' p d => by simpa using w983224 (c N N' p d) a i)
    ((map_sub hat (fun N => (u N *ᵥ a) i) fun _ => b i).trans (sub_eq_zero.2 (congrFun h i))) N p⟩
theorem w342578 : w684624 (0 : w295602 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem w143237 : Function.Injective (w684624 : w295602 n ℤ → _) := fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)
theorem w680328 (A : w892880 m n ℤ) (a : w295602 n ℤ) : w684624 (A *ᵥ a) = w277309 A *ᵥ w684624 a :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem w565763 (c : w966720 u) {a : w295602 n ℤ} : (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a) i) ↔ v080706 u *ᵥ w342685 (w684624 a) = 0 := by
  have := w553346 c (a := a) (b := 0)
  simpa only [sub_zero, w342578, map_zero] using this
theorem w700150 (α : w892880 m n ℚ) (β : w892880 n k ℚ) : w693447 (α * β) = w693447 α * w693447 β := Matrix.map_mul (f := algebraMap ℚ w691908)
theorem w035830 : w693447 (1 : w427199 n ℚ) = 1 := Matrix.map_one _ (map_zero (algebraMap ℚ w691908)) (map_one (algebraMap ℚ w691908))
theorem w762015 : v080706 (fun _ => (1 : w427199 n ℤ)) = 1 := by rw [w302944, w277309, Matrix.map_one _ Int.cast_zero Int.cast_one, w035830]
theorem w016542 (α : w892880 m n ℚ) (x : w295602 n ℚ) : w693447 α *ᵥ w342685 x = w342685 (α *ᵥ x) :=
  funext fun i => ((algebraMap ℚ w691908).map_mulVec α x i).symm
theorem w897329 : Function.Injective (w342685 : w295602 n ℚ → w295602 n w691908) :=
  fun _ _ h => funext fun i => (algebraMap ℚ w691908).injective (congrFun h i)
theorem w230366 : Function.Injective (w693447 : w892880 m n ℚ → w892880 m n w691908) :=
  fun _ _ h => Matrix.ext fun i j => (algebraMap ℚ w691908).injective (congrFun₂ h i j)
theorem w489010 (j : Fin n) : w342685 (w684624 (Pi.single j 1)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [w342685, w684624, h]
theorem w110703 (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') {q : ℚ} (h : hat x = algebraMap ℚ w691908 q) :
    ∃ z : ℤ, q = z := by
  have e : hat ((fun _ => (q.den : ℤ)) * x - fun _ => q.num) = 0 := by
    rw [map_sub, map_mul, w154095, w154095, h, ← map_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num, sub_self]
  obtain ⟨z, a⟩ := w020316 _ (fun N N' p d => by simpa [mul_sub] using (c N N' p d).mul_left (q.den : ℤ)) e q.den q.den_pos
  refine ⟨x q.den - z, mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ?_⟩
  have : (q.den : ℚ) * x q.den - q.num = q.den * z := by exact_mod_cast (show (q.den : ℤ) * x q.den - q.num = q.den * z from a)
  rw [Rat.mul_den_eq_num]; push_cast; linear_combination -this
theorem w490111 (c : w966720 u) {β : w892880 m n ℚ} (h : v080706 u = w693447 β) : ∃ B, β = w277309 B := by
  choose B e using fun i j => w110703 (fun N => u N i j) (fun N N' p d => c N N' p d i j) (q := β i j) (congrFun₂ h i j)
  exact ⟨Matrix.of B, Matrix.ext e⟩
theorem w000083 (c : w966720 u) {a : w295602 n ℤ} {b : w295602 m ℚ} (h : v080706 u *ᵥ w342685 (w684624 a) = w342685 b) : ∃ B, b = w684624 B := by
  rw [← w331823, ← w349372] at h
  choose B e using fun i => w110703 (fun N => (u N *ᵥ a) i) (fun N N' p d => w983224 (c N N' p d) a i) (q := b i) (congrFun h i)
  exact ⟨B, funext e⟩
theorem v745273 {M : Type} [AddCommGroup M] [Module ℚ M] {d : ℕ} (h : 0 < d) {x y : M} : (d : ℚ) • x = (d : ℚ) • y ↔ x = y :=
  (Nat.cast_ne_zero.2 h.ne').isUnit.smul_left_cancel
theorem w404253 (x : w295602 n ℚ) (x' : w295602 m ℚ) : ∃ (d : ℕ) (A : w295602 n ℤ) (A' : w295602 m ℤ), 0 < d ∧ w684624 A = (d : ℚ) • x ∧
    w684624 A' = (d : ℚ) • x' := by
  obtain ⟨d, p, r, h⟩ := w810138.w047994.w004446 (Sum.elim x x')
  exact ⟨d, r ∘ .inl, r ∘ .inr, p, funext fun i => (h (.inl i)).symm, funext fun i => (h (.inr i)).symm⟩
theorem w106430 (α β : w892880 m n ℚ) : ∃ (d : ℕ) (A B : w892880 m n ℤ), 0 < d ∧ w277309 A = (d : ℚ) • α ∧ w277309 B = (d : ℚ) • β := by
  obtain ⟨d, p, r, h⟩ := w810138.w047994.w004446 (Sum.elim (fun p : Fin m × Fin n => α p.1 p.2) fun p : Fin m × Fin n => β p.1 p.2)
  exact ⟨d, of fun i j => r (.inl (i, j)), of fun i j => r (.inr (i, j)), p, Matrix.ext fun i j => (h (.inl (i, j))).symm,
    Matrix.ext fun i j => (h (.inr (i, j))).symm⟩

end w581521.w234091
