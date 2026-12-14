module

public import P.M01480
public import P.M39168

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace w357961.w080701.w669686
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def w239135 (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem w754535 (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (w239135 A φ z).1 = push A φ z.1 := rfl
@[simp] theorem w860478 (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem v405171.w177245 (hP : v405171 K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, w239135 A φ z = w239135 A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure w063955 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  w301728 : ∀ a b, e (a + b) = e a * e b
  w314360 : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace w063955
variable (p : w063955 K A)

def w488423 (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem w745959 (φ : P →ₐ[K] R) (α : P) : push A φ (p.w488423 α) = p.w488423 (φ α) := by
  simp [w488423, map_sum]

theorem w627992 (a : K) : (p.w488423 (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.w314360, TensorProduct.tmul_sum, w488423]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem w212139 (a : K) : (p.w488423 a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.w627992 a

theorem w307434 : (p.w488423 (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.w301728 0 0
  have := p.w627992 (R := R) 0
  rwa [map_zero, h] at this

theorem w907110 [Infinite K] (a b : R) : (p.w488423 (a + b) : R ⊗[K] A) = p.w488423 a * p.w488423 b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := w278811 (K := K) 1 1 a b
  have : (p.w488423 (a' + b') : v893965 K ⊗[K] A) = p.w488423 a' * p.w488423 b' := w860632.ext fun ψ => by
    simp [w745959, w212139, p.w301728]
  simpa [w745959] using congrArg (push A φ) this

def v791575 [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.w488423 α, p.w488423 (-α), by rw [← w907110, add_neg_cancel, w307434], by rw [← w907110, neg_add_cancel, w307434]⟩

variable [Infinite K]
@[simp] theorem w131661 (α : R) : (p.v791575 α).1 = p.w488423 α := rfl
theorem w329248 (a b : R) : p.v791575 (a + b) = p.v791575 a * p.v791575 b := Units.ext (p.w907110 a b)
theorem w493270 (φ : P →ₐ[K] R) (α : P) : w239135 A φ (p.v791575 α) = p.v791575 (φ α) := Units.ext (p.w745959 φ α)
theorem w571095 (a : K) : p.v791575 (algebraMap K R a) = const R (p.e a) := Units.ext (p.w627992 a)
theorem w252756 (a : K) : p.v791575 a = const K (p.e a) := p.w571095 a
end w063955

def w342951 {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem w050451 {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : w345583 u v t = w342951 u v t := by
  simp [w345583, w342951]

theorem w305232 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem w501547 (a : R) : (w059592 a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem w586176 (a : R) : (w427728 a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem w293990 (t : Rˣ) : (w812066 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem w809256 (a b : R) : w059592 (a + b) = w059592 a * w059592 b := by
  apply w305232
  simp [w501547]

theorem w365834 (a b : R) : w427728 (a + b) = w427728 a * w427728 b := by
  apply w305232
  simp [w586176, add_comm]

theorem w358331 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (w059592 a) = w059592 (f a) := by
  apply w305232
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem w532011 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (w427728 a) = w427728 (f a) := by
  apply w305232
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem w327746 (t : Rˣ) : ((w342951 w059592 w427728 t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [w342951, w501547, w586176]

theorem w336674 (t : Rˣ) (a : R) :
    w342951 w059592 w427728 t * w059592 a = w427728 (-a * (t⁻¹ : Rˣ) ^ 2) * w342951 w059592 w427728 t := by
  apply w305232
  simp [w327746, w501547, w586176, pow_two, mul_assoc, mul_comm a]

theorem w424789 (t : Rˣ) (b : R) :
    w342951 w059592 w427728 t * w427728 b = w059592 (-(t ^ 2 * b)) * w342951 w059592 w427728 t := by
  apply w305232
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [w327746, w501547, w586176, this]

theorem w389606 (t : Rˣ) : w342951 w059592 w427728 t * (w342951 w059592 w427728 1)⁻¹ = w812066 t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply w305232
  simp [w327746, w293990]

theorem w378397 (s t : Rˣ) : w812066 (s * t) = w812066 s * w812066 t := by
  apply w305232
  simp [w293990, mul_comm]

structure v208099 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : w063955 K A
  v : w063955 K A
  w061605 : ∀ a, u.e a = ρ (w059592 a)
  w280679 : ∀ a, v.e a = ρ (w427728 a)

namespace v208099
variable [Infinite K] (r : v208099 K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := w342951 r.u.v791575 r.v.v791575 t

theorem w088066 (φ : P →ₐ[K] R) (t : Pˣ) : w239135 A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, w342951, w063955.w493270]

theorem w094664 (t : Kˣ) : r.n₀ t = const K (r.ρ (w342951 w059592 w427728 t)) := by
  simp only [n₀, w342951, w063955.w252756, r.w061605, r.w280679, map_mul]

theorem w208867 (t : Rˣ) (a : R) : r.n₀ t * r.u.v791575 a = r.v.v791575 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := w278811 (K := K) 1 t a 0
  have : r.n₀ t' * r.u.v791575 a' = r.v.v791575 (-a' * (t'⁻¹ : (v893965 K)ˣ) ^ 2) * r.n₀ t' := w860632.w177245 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (w336674 (Units.map (ψ : v893965 K →* K) t') (ψ a'))
    simpa [w088066, w063955.w493270, w094664, w063955.w252756, r.w061605, r.w280679] using this
  simpa [w088066, w063955.w493270] using congrArg (w239135 A φ) this

theorem w356832 (t : Rˣ) (b : R) : r.n₀ t * r.v.v791575 b = r.u.v791575 (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := w278811 (K := K) 1 t b 0
  have : r.n₀ t' * r.v.v791575 b' = r.u.v791575 (-(t' ^ 2 * b')) * r.n₀ t' := w860632.w177245 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (w424789 (Units.map (ψ : v893965 K →* K) t') (ψ b'))
    simpa [w088066, w063955.w493270, w094664, w063955.w252756, r.w061605, r.w280679] using this
  simpa [w088066, w063955.w493270] using congrArg (w239135 A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem w381777 (φ : P →ₐ[K] R) (t : Pˣ) : w239135 A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, w088066]

theorem w934278 (t : Kˣ) : r.h₀ t = const K (r.ρ (w812066 t)) := by
  simp only [h₀, w094664, ← w389606, map_mul, map_inv]

theorem w488474 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := w278811 (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := w860632.w177245 fun ψ => by
    simp [w381777, w934278, w378397]
  simpa [w381777] using congrArg (w239135 A φ) this

theorem w433982 (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (w812066 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := w278811 (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : v893965 K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (v893965 K)ˣ) : v893965 K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : v893965 K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, w118101, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (v893965 K)ˣ) : v893965 K) ⊗ₜ π i := w860632.ext fun ψ => by
    rw [hp, ← w754535, w381777, w934278, w860478, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← w754535, w381777]

theorem w599980 (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (w059592 a) = r.u.v791575 a) ∧
      (∀ b, ϱ (w427728 b) = r.v.v791575 b) ∧ (∀ t, ϱ (w812066 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), w345583 r.u.v791575 r.v.v791575 t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    w050451 r.u.v791575 r.v.v791575 (Units.mk0 t ht)
  have hw₁ : w345583 r.u.v791575 r.v.v791575 (1 : F) = r.n₀ 1 := w050451 r.u.v791575 r.v.v791575 (1 : Fˣ)
  obtain ⟨ϱ, hu, w573381⟩ := w685308 (F := F) r.u.v791575 r.v.v791575 r.u.w329248 r.v.w329248
    (fun t ht a => by rw [hw t ht, w208867]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, w356832]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.w488474 _ _).symm)
  refine ⟨ϱ, hu, w573381, fun t => ?_, fun g => ?_⟩
  · simp only [← w389606, h₀, n₀, w342951, map_mul, map_inv, hu, w573381]
  · have := MonoidHom.eq_of_eqOn_dense (w271858 (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, w358331, hu, w063955.w571095, r.w061605]
        · simp only [MonoidHom.comp_apply, w532011, w573381, w063955.w571095, r.w280679])
    exact DFunLike.congr_fun this g
end v208099
end w357961.w080701.w669686
