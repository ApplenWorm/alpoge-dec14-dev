import P.M68268
import P.M73971
import P.M64153

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix NumberField MvPolynomial

def w696800 (ζ : w687479) {g N M s : ℕ} (w : v892385 (Fin g) s → v892385 (Fin g) N → w687479) :
    Prop := ∃ (e : w687479 →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = w244397 (1 / M ^ 2) ∧ w021954 Ω ∧ κ ≠ 0 ∧ ∀ l b,
    v779970 N Ω (v422919 M (w881019 l)) b = κ * e (w l b)

namespace w838412

variable {g k m m' : ℕ} (c : w838412 g k m) (c' : w838412 g k m')

structure w514595 (ζ : w687479) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, w881019 a = q • t) → a ∈ c.classes
  table : w696800 ζ (M := w019135 g k) c.table

def w231021 (q d : ℕ) (S : Set (w920138 g k × w920138 g k)) : Prop :=
  (∀ l, (∃ t, w881019 l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → w687479,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t,
        c.value (μ t) p.1) * c'.value i p.2

def w891620 (s : RingAut w687479) (l l' : w920138 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure v926264 (K : w158202) (q d : ℕ) (S : Set (w920138 g k × w920138 g k)) :
    Prop where
  zero : ∃ p ∈ S, w881019 p.1 = 0 ∧ w881019 p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S,
    (∃ t, w881019 p'.1 = 2 • (w881019 p.1 + (8 * k * w019135 g k) • t)) ∧
    ∃ t, w881019 p'.2 = 2 • (w881019 p.2 + (8 * k * w019135 g k) • t)
  w050415 : ∀ s : w115993 K, ∀ p ∈ S, ∃ p' ∈ S, c.w891620 s.1 p.1 p'.1 ∧
    c'.w891620 s.1 p.2 p'.2
  forward : c.w231021 c' q d S
  backward : c'.w231021 c q d (Prod.swap ⁻¹' S)

def w403563 (K : w158202) (q d : ℕ) : Prop := ∃ S, c.v926264 c' K q d S

end w838412

def w710810 : Prop :=
  ∀ (K : w158202) [NumberField K] n n' g k m m' q d ζ (c : w838412 g k m)
  (c' : w838412 g k m') (A B : w440208 K), c.v225906 K n → c'.v225906 K n' →
    c.w514595 ζ q (w289046 g q d) →
    c'.w514595 ζ q (w289046 g q d) → c.w012522 A → c'.w012522 B → c.w403563 c' K q d →
      w926949 A B

variable (β : ℕ → ℕ)

def w350811 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, w418149 (β n) n fun {K A e g} F =>
  ∀ (B : w440208 K) (F' : w683817 B e g) χ E E', w063272 χ →
    w223412 F.complex E k.factorial →
    w223412 F'.complex E' k.factorial → (∀ s, w403993 (F.law s) (χ s) E E) →
    (∀ s, w403993 (F'.law s) (χ s) E' E') → w926949 A B →
      ∃ a : Matrix (v589840 g) (v589840 g) ℤ, IsUnit a ∧
      v551114 F.complex F'.complex a ∧ (∀ s, w290905 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def w073910 (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : w158202) [NumberField K] n r r' g k m m' q R ζ (c : w838412 g k m)
  (c' : w838412 g k m') (A B : w440208 K), Module.finrank ℚ K ≤ min (β n) n →
    (discr K).natAbs ≤ n → g ≤ β n →
    w205631 (β n) n A → c.v225906 K r → c'.v225906 K r' → c.w514595 ζ q R → c'.w514595 ζ q R →
      c.w012522 A → c'.w012522 B →
      w926949 A B → c.w403563 c' K q (D n q)

def w591331 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : w158202) [NumberField K] n (A : w440208 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → w205631 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * w019135 (w752377 A) k ^ 2) →
      ∃ m, ∃ c : w838412 (w752377 A) k m, c.v225906 K n ∧ c.v721114 (H n k) ∧ c.w012522 A ∧
        c.w514595 ζ (q n) R

structure w051455 (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : v748001 g q C ⊥
  ψ : Fin m → w340506 (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  w175774 : cover.w528823 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace w051455

variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  (Y : w051455 g q m C Γ) (Y' : w051455 g q m' C' Γ)

def w817967 (a : w340506 (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def w124139 (e : w687479 →+* ℂ) (c : w838412 g k m) : Prop :=
  ∀ i l, Y.ψ i (v422919 (w019135 g k) (w881019 l)) = e (c.value i l)

structure w920197 (U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    w635763 Y'.cover.Ω (U a) = T *ᵥ w635763 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 →
    Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def w581457 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.w817967 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i,
      eval (Y.w817967 a) (G i) = c * Y'.w817967 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.w817967 a) Q = 0) → ∀ a, eval (Y.w817967 a) Q = 0

structure w127666 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  w050415 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (w289046 g q d) (Prod.fst '' S)
  w898501 : ∃ G, Y.w581457 Y' d S G

def v076777 (U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)) : Set (C × C') :=
  Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end w051455

variable {K : w158202} {A : w440208 K} {e : w687479 →+* ℂ} {g q m : ℕ}
    (F : w683817 A e g)

def w683817.w528823 (Y : w051455 g q m (w511088 A (e.comp (algebraMap K w687479)))
    (w523151 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a,
    Y.cover.map a = F.exp (N *ᵥ w635763 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).v036027 = CategoryTheory.CategoryStruct.comp
      (w134788 (σ.1 : ℂ →+* ℂ)) P.v036027

structure w683817.w232148 (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (v589840 g →
    ℝ) ≃ₗ[ℝ] w340506 (Fin g))
    (E : Matrix (v589840 g) (v589840 g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ w635763 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : v589840 g → ℤ, ∃ l, T (fun i => x i) = w099752 l
  form : ∀ x y, w040172 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end w595962

end

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix

variable {K : w158202} {A : w440208 K} {e : w687479 →+* ℂ} {g q : ℕ} (F : w683817 A e g)

private theorem w836993.w175013 {P : Matrix (Fin g) (v589840 g) ℂ} {j B C : Matrix (v589840 g)
    (v589840 g) ℝ} (h : w836993 P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i =>
    congrFun₂ e i v)) u

private theorem w188754 (B C : Matrix (v589840 g) (v589840 g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) :=
      Matrix.map_mul (f := Complex.ofRealHom)

private theorem w688178 (B C : Matrix (v589840 g) (v589840 g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem w200013 (C : Matrix (v589840 g) (v589840 g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem w127447 (C : Matrix (v589840 g) (v589840 g) ℤ) :
    (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [w688178, w688178, transpose_map]

private theorem w730182 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (v589840 g)
    (v589840 g) ℤ}
    (hP : N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.w154870.2.1 (by
  have cast (x : v589840 g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem w098006 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (v589840 g)
    (v589840 g) ℤ}
    (hP : N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.w232148 Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (v589840 g → ℝ) ≃ₗ[ℝ] w340506 (Fin g) :=
    (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (w730182 F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) :
    T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, w635763]
    congr 3 <;> exact funext fun i => by simp [hT, w903786, mulVec, dotProduct]
  · ext <;> simp [hT, w099752, mulVec, dotProduct]
  · rw [w127447, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, w040172, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem w131220 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) :
    w635763 Ω (w099752 l) = w382696 Ω *ᵥ fun i =>
      ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, w635763]
  congr 2

theorem w683817.w789526 {Γ} (X : v748001 g q (w511088 A (e.comp (algebraMap K w687479)))
    Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ w635763 X.Ω a)) :
    ∃ T E, F.w232148 X.Ω N T E ∧ w223412 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.w499241.w643088
  obtain ⟨j, hj, w596128⟩ := w974556 X.w499241
  have first (u : v589840 g) :
    ∃ c : v589840 g → ℤ, N *ᵥ (w382696 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ w635763 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, w131220 X.Ω l ▸ e⟩
  have second (u : v589840 g) : ∃ d : v589840 g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * w382696 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : v589840 g → ℤ) ∘ Sum.inl, (Pi.single u 1 : v589840 g →
      ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, w131220, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * w382696 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ :
    ∃ C : Matrix (v589840 g) (v589840 g) ℤ, N * (w382696 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ :
    ∃ D : Matrix (v589840 g) (v589840 g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * w382696 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (v589840 g) (v589840 g) ℝ} (h : N * (w382696 X.Ω * B.map ((↑) : ℝ →
    ℂ)) =
      N * (w382696 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.w175013 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (v589840 g) (v589840 g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ →
    ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have w359147 : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, w688178, w188754, w200013, w200013,
      ← Matrix.mul_assoc (w382696 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have w671894 : D * C = q • 1 :=
    Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.w154870.w175013 (by
    dsimp only
    rw [scalar, w688178, w188754, w200013, w200013, ← Matrix.mul_assoc, hD,
      Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [w188754, w188754, w200013, ← Matrix.mul_assoc (w382696 _),
      ← Matrix.mul_assoc, hC,
      F.w154870.1, ← Matrix.mul_assoc (w382696 _), hj.1, Matrix.smul_mul, Matrix.mul_smul,
        hC])
  obtain ⟨T, hT⟩ := w098006 F hC
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero))
    le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, w596128.alternating, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, mul_assoc]
  · have := w596128.positive.conjTranspose_mul_mul_same (w730182 F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul,
      mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← w127447] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, w359147,
      transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared,
        neg_neg, mul_one, w671894,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem w683817.w868534 {E : Matrix (v589840 g) (v589840 g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
      ∃ Ω N T, w021954 Ω ∧ N.det ≠ 0 ∧ F.w232148 Ω N T E := by
  obtain ⟨Ω, N, C, w976298, hN, hP, rfl⟩ := w756920 F.w154870 alt pos
  obtain ⟨T, hT⟩ := w098006 F hP
  exact ⟨Ω, N, T, w976298, hN, hT⟩

end w595962

end

section

open w403962.w730371
namespace w595962

open Filter Topology

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem w990700 {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g →
    ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) :
      ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem w100347.w340748 (h : w100347 f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.w196662 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have w079063 : AnalyticOnNhd ℂ Φ Set.univ :=
    w261537 isOpen_univ hΦ.differentiableOn
  have w975834 : AnalyticOnNhd ℂ f Set.univ :=
    w261537 isOpen_univ h.differentiable.differentiableOn
  have w656684 : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (w079063 0 trivial)
  have w305471 : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have w801325 : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, p₀] using w656684.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (w801325.comp two).sub (two.comp w801325)
  have lin := w990700 w656684.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [w305471, two.eventually w305471,
      small.eventually (w100347.v959405 h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have w592850 : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ :=
    fun z _ => (w975834 _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (w592850 z trivial) j).smul (w079063 z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (w079063 z trivial) j).smul (w592850 z trivial)) (by
      filter_upwards [w305471, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem w924299 {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

end w595962

end

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix

theorem w637779 :
    ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → w687479) (y : ℕ → w687479)
    (ζ : w687479) (e : w687479 →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = w244397 (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (v325453 (N * M) g (w744872 M g j) (w625787 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), w021954 Ω ∧ κ ≠ 0 ∧
      ∀ (l : v892385 (Fin g) (N * M)) (b : v892385 (Fin g) N),
        v779970 N Ω (v422919 M (w881019 l)) b = κ * e (W (w865754 l)
          (w865754 b))) ↔
      ((w418408.w351299 fun b => y (w418408.v686755 g M b) ≠ 0) ∧
        w418408.w118311 ζ (D (g + M)) (T (g + M)) fun b => y (w418408.v686755 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, w930221 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := w418408.w762239
  obtain ⟨A, hA, -, w837217⟩ := w418408.Cone.w015379
  refine ⟨D, fun n => A n * (D n + 1), hD,
    Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ w376869 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : v892385 (Fin g) M) :
    w498431 Ω (w940000 (w560311 c)) = w071700 M Ω c :=
    congrArg _ (by ext <;> simp [w680086, w940000, w560311])
  have rule {κ} (w568087 : κ ≠ 0) (L B) :
      w930221 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ w930221 g N M ζ W L B := by
    simp only [w930221]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' w568087, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, w568087, w⟩ => ?_, fun ⟨⟨w794211, w228561⟩, w⟩ => ?_⟩
  · have col (r : v892385 (Fin g) M) :
      w071700 M Ω r = κ * e (W (v325453 (N * M) g (w744872 M g (w865754 r))
        (w625787 M g (w865754 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [w944069 h, w360844,
        show w680086 (0 : v892385 (Fin g) N) = 0 by
          ext <;> simp [w680086], ← w052982 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (w753958 r),
        ← w052982 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (w498431 Ω) (w881204 r)).trans
        (.trans (b := w498431 Ω (v422919 M (w881019 (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [w040172, v325453, w244397] using this
    have v (r : v892385 (Fin g) M) :
      w498431 Ω (w940000 (w560311 r)) = κ * e (y (w418408.v686755 g M r)) := by
      rw [val, hy _ (w418408.v686755 g M r).2]
      exact col r
    refine ⟨⟨fun b => (w418408.Cone.w663579 (w376869.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB =>
        ?_⟩
    · have := w837217 g M l (.trans (by decide) (w376869.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, w418408.v179119, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e
          (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [w418408.Cone.w271768, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ),
        ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left
        (Finset.prod_ne_zero_iff.2 fun _ _ => w568087))
    · obtain ⟨l, hl⟩ := (w418408.v686755 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (w418408.v686755 g N).surjective ⟨B, hB⟩
      obtain rfl : w865754 l = L := congrArg Fin.val hl
      obtain rfl : w865754 b = B := congrArg Fin.val hb
      exact (rule w568087 _ _).1 (z ▸ (w125004 hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, w568087, h, v⟩ :=
    null g M w687479 e ζ z (w376869.trans hM) M₀ _ w794211 fun l le x hx => w228561 l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, w568087, fun l b => (w125004 (W := fun L B => κ * e (W L B)) hM h (fun r =>
    (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (w418408.v686755 g M r).2)))) l b).1 (z ▸ (rule w568087 _ _).2
      (w _ (w418408.v686755 g _ l).2 _ (w418408.v686755 g _ b).2))⟩

theorem w696800.w412611 {ζ : w687479} {g N M : ℕ} {w : v892385 (Fin g) (N * M) →
    v892385 (Fin g) N → w687479}
    (h : w696800 ζ (M := M) w) (M₀ : M ≠ 0) (w376869 : 8 ∣ N) (hM : N ∣ M) {e : w687479 →+* ℂ}
      (he : e ζ = w244397 (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), w021954 Ω ∧ κ ≠ 0 ∧ ∀ l b,
      v779970 N Ω (v422919 M (w881019 l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := w637779
  obtain ⟨e', Ω, κ, w681963, k⟩ := h
  have inj (s : ℕ) : Function.Injective (w865754 : v892385 (Fin g) s → ℕ) :=
    Fin.val_injective.comp (w418408.v686755 g s).injective
  obtain ⟨W, hW⟩ :
    ∃ W : ℕ → ℕ → w687479, ∀ l b, w l b = W (w865754 l) (w865754 b) :=
    ⟨Function.extend w865754 (fun l => Function.extend w865754 (w l) 0) 0,
      fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ w376869 hM he fun _ _ =>
    rfl).2 ((key g N M W _ ζ e' M₀ w376869 hM w681963 fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end w595962

end
