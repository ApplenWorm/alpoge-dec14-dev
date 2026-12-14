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

theorem v405171.w177245 (hP : v405171 K P) {z z' : (P ⊗[K] A)ˣ}
    (h : ∀ φ : P →ₐ[K] K, w239135 A φ z = w239135 A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => by rw [← w754535, ← w754535, h φ])

private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : v893965 K →ₐ[K] R) s t a b,
      push A φ (f (v893965 K) s t a b) =
        f R (Units.map (φ : v893965 K →* R) s) (Units.map (φ : v893965 K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : v893965 K →ₐ[K] R) s t a b,
      push A φ (g (v893965 K) s t a b) =
        g R (Units.map (φ : v893965 K →* R) s) (Units.map (φ : v893965 K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := w278811 (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (w860632.ext fun ψ => by rw [hf, hg, hK])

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
  rw [w488423, p.w314360, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem w212139 (a : K) : (p.w488423 a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.w627992 (R := K) a

private theorem w265309 : p.e 0 = 1 := by simpa using p.w301728 0 0

theorem w307434 : (p.w488423 (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), w627992, w265309]
  rfl

theorem w907110 [Infinite K] (a b : R) : (p.w488423 (a + b) : R ⊗[K] A) = p.w488423 a * p.w488423 b :=
  transfer (fun _ _ _ _ _ a b => p.w488423 (a + b)) (fun _ _ _ _ _ a b => p.w488423 a * p.w488423 b)
    (fun _ _ _ φ _ _ a b => by rw [w745959, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, w745959, w745959])
    (fun _ _ a b => by
      rw [w212139, w212139, w212139, p.w301728, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

def v791575 [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.w488423 α, p.w488423 (-α), by rw [← p.w907110, add_neg_cancel, p.w307434],
    by rw [← p.w907110, neg_add_cancel, p.w307434]⟩

variable [Infinite K]
@[simp] theorem w131661 (α : R) : (p.v791575 α).1 = p.w488423 α := rfl
theorem w329248 (a b : R) : p.v791575 (a + b) = p.v791575 a * p.v791575 b := Units.ext (p.w907110 a b)
theorem w493270 (φ : P →ₐ[K] R) (α : P) : w239135 A φ (p.v791575 α) = p.v791575 (φ α) :=
  Units.ext (by rw [w754535, w131661, w131661, w745959])
theorem w571095 (a : K) : p.v791575 (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [w131661, w860478, w627992])
theorem w252756 (a : K) : p.v791575 a = const K (p.e a) :=
  Units.ext (by rw [w131661, w860478, w212139])
end w063955

def w342951 {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem w050451 {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    w345583 u v t = w342951 u v t := by
  simp [w345583, w342951]

theorem w305232 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem w501547 (a : R) : (w059592 a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem w586176 (a : R) : (w427728 a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem w293990 (t : Rˣ) :
    (w812066 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem w153699 (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem w809256 (a b : R) : w059592 (a + b) = w059592 a * w059592 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w153699, w501547]

theorem w365834 (a b : R) : w427728 (a + b) = w427728 a * w427728 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w153699, w586176, add_comm]

theorem w358331 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (w059592 a) = w059592 (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w501547, SpecialLinearGroup.map_apply_coe]

theorem w532011 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (w427728 a) = w427728 (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w586176, SpecialLinearGroup.map_apply_coe]

theorem w327746 (t : Rˣ) :
    ((w342951 w059592 w427728 t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w342951, w153699, w501547, w586176]

theorem w336674 (t : Rˣ) (a : R) :
    w342951 w059592 w427728 t * w059592 a = w427728 (-a * (t⁻¹ : Rˣ) ^ 2) * w342951 w059592 w427728 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w153699, w327746, w501547, w586176]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem w424789 (t : Rˣ) (b : R) :
    w342951 w059592 w427728 t * w427728 b = w059592 (-(t ^ 2 * b)) * w342951 w059592 w427728 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w153699, w327746, w501547, w586176]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem w389606 (t : Rˣ) : w342951 w059592 w427728 t * (w342951 w059592 w427728 1)⁻¹ = w812066 t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w153699, w327746, w293990]

theorem w378397 (s t : Rˣ) : w812066 (s * t) = w812066 s * w812066 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w153699, w293990, mul_comm]

structure v208099 (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : w063955 K A
  v : w063955 K A
  w061605 : ∀ a, u.e a = ρ (w059592 a)
  w280679 : ∀ a, v.e a = ρ (w427728 a)

namespace v208099
variable [Infinite K] (r : v208099 K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := w342951 r.u.v791575 r.v.v791575 t

theorem w088066 (φ : P →ₐ[K] R) (t : Pˣ) :
    w239135 A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, w342951, w063955.w493270, Units.coe_map_inv]

theorem w094664 (t : Kˣ) : r.n₀ t = const K (r.ρ (w342951 w059592 w427728 t)) := by
  simp only [n₀, w342951, w063955.w252756, r.w061605, r.w280679, map_mul]

theorem w208867 (t : Rˣ) (a : R) : r.n₀ t * r.u.v791575 a = r.v.v791575 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.v791575 a).1)
    (fun R _ _ _ t a _ => (r.v.v791575 (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← w754535, map_mul, r.w088066, r.u.w493270])
    (fun _ _ _ φ _ t a _ => by
      rw [← w754535, map_mul, r.w088066, r.v.w493270]
      simp)
    (fun _ t a _ => by
      rw [r.w094664, r.u.w252756, r.v.w252756, r.w061605, r.w280679]
      simp only [← map_mul, w336674])
    R 1 t a 0

theorem w356832 (t : Rˣ) (b : R) : r.n₀ t * r.v.v791575 b = r.u.v791575 (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.v791575 b).1)
    (fun _ _ _ _ t b _ => (r.u.v791575 (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← w754535, map_mul, r.w088066, r.v.w493270])
    (fun _ _ _ φ _ t b _ => by
      rw [← w754535, map_mul, r.w088066, r.u.w493270]
      simp)
    (fun _ t b _ => by
      rw [r.w094664, r.u.w252756, r.v.w252756, r.w061605, r.w280679]
      simp only [← map_mul, w424789])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem w381777 (φ : P →ₐ[K] R) (t : Pˣ) :
    w239135 A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, w088066]

theorem w934278 (t : Kˣ) : r.h₀ t = const K (r.ρ (w812066 t)) := by
  simp only [h₀, w094664, ← map_inv, ← map_mul, w389606]

theorem w488474 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← w754535, r.w381777, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← w754535, map_mul, r.w381777, r.w381777])
    (fun s t _ _ => by rw [w934278, w934278, w934278, w378397, map_mul, map_mul])
    R s t 0 0

theorem w433982 (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (w812066 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← w754535, r.w381777])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, w118101, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [w934278, w860478, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

theorem w599980 (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (w059592 a) = r.u.v791575 a) ∧
      (∀ b, ϱ (w427728 b) = r.v.v791575 b) ∧ (∀ t, ϱ (w812066 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, w345583 r.u.v791575 r.v.v791575 (t : F) = r.n₀ t := fun t => w050451 _ _ t
  obtain ⟨ϱ, hl, hu⟩ := w685308 (F := F) r.u.v791575 r.v.v791575 r.u.w329248 r.v.w329248
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.w208867]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.w356832])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.w488474 _ _).symm)
  have hd : ∀ t, ϱ (w812066 t) = r.h₀ t := fun t => by
    simp [← w389606, w342951, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (w271858 (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [w358331, hl, r.u.w571095, r.w061605]
  · simp [w532011, hu, r.v.w571095, r.w280679]
end v208099
end w357961.w080701.w669686
