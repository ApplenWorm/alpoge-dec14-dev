import P.M49788
import P.M17161

set_option autoImplicit false

noncomputable section
namespace w228282.w240050
open Matrix Complex w810138 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {G : ℕ}
def w674330 (G : ℕ) : Matrix (w613553 G) (Fin G) ℂ := fromRows 1 0
def w367541 (G : ℕ) : Matrix (Fin G) (w613553 G) ℂ := fromCols 0 1
def o153732 (Δ : w300491 G) : v460876 G ℂ := fromBlocks 0 Δ 0 0

theorem w298746 (T : w300491 G) : w674330 G * w805591 T + w073643 T * w367541 G = 1 := by
  rw [w674330, w367541, w805591, w073643, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add, ← fromBlocks_one]
  simp
theorem w856237 (T : w300491 G) : w805591 T * w073643 T = 0 := by simp [w805591, w073643, fromCols_mul_fromRows]
theorem w520858 (Δ : w300491 G) : o153732 Δ * o153732 Δ = 0 := by simp [o153732, fromBlocks_multiply]
theorem w534527 (Δ : w300491 G) : o153732 (-Δ) = -o153732 Δ := by simp [o153732, fromBlocks_neg]
theorem w052624 (T Δ : w300491 G) : w805591 (T + Δ) = w805591 T * (1 - o153732 Δ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, w805591, w805591, o153732, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp
  ring
theorem w693656 (T Δ : w300491 G) : w073643 (T + Δ) = (1 + o153732 Δ) * w073643 T := by
  rw [Matrix.add_mul, Matrix.one_mul, w073643, w073643, o153732, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

def w085608 (T : w300491 G) : v460876 G ℂ →ₗ[ℂ] w300491 G where
  toFun A := w805591 T * A * w073643 T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp
def v414535 (T : w300491 G) : v460876 G ℂ →ₗ[ℂ] Matrix (Fin G) (w613553 G) ℂ × Matrix (w613553 G) (Fin G) ℂ where
  toFun A := (w805591 T * A, A * w073643 T)
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t A := by simp

theorem w937148 (U : Submodule ℂ (v460876 G ℂ)) (T : w300491 G) : w439201 U T = finrank ℂ (U.map (w085608 T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (w085608 T)))
theorem w263380 (U : Submodule ℂ (v460876 G ℂ)) (T : w300491 G) : w928543 U T = finrank ℂ (U.map (v414535 T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (v414535 T)))
theorem w796677 (𝔩 : Lie G) (T : w300491 G) : w228282.w457948 𝔩 T = w439201 (w228282.v015092 𝔩) T := by
  rw [w937148, w228282.v015092, Submodule.map_span, Set.image_image]
  rfl

theorem w292241 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V) : finrank ℂ (U.map f) + finrank ℂ ↥(U ⊓ LinearMap.ker f) = finrank ℂ U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype), LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem w067689 (T : w300491 G) (J : v460876 G ℂ) (h1 : J * w073643 T = I • w073643 T) (h2 : w805591 T * J = -I • w805591 T) (h3 : J * J = -1) :
    LinearMap.ker (w085608 T) = LinearMap.ker (ad J * ad J - (2 * I) • ad J) ∧
    LinearMap.ker (v414535 T) = LinearMap.ker (ad J - (2 * I) • 1) := by
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have hL : ∀ {n : Type} (Z : Matrix (w613553 G) n ℂ), w805591 T * Z = 0 ↔ J * Z - I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => v193183 i0 ?_⟩
    · have : Z = w073643 T * (w367541 G * Z) := by
        conv_lhs => rw [← Matrix.one_mul Z, ← w298746 T, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
          zero_add, Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc J, h1, Matrix.smul_mul, sub_self]
    · have := congrArg (w805591 T * ·) h
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero] at this
      linear_combination (norm := module) -this
  have hR : ∀ Z : v460876 G ℂ, Z * w073643 T = 0 ↔ Z * J + I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => v193183 i0 ?_⟩
    · have : Z = Z * w674330 G * w805591 T := by
        conv_lhs => rw [← Matrix.mul_one Z, ← w298746 T, Matrix.mul_add, ← Matrix.mul_assoc Z (w073643 T), h,
          Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      rw [this, Matrix.mul_assoc _ _ J, h2, Matrix.mul_smul, neg_smul, neg_add_cancel]
    · have := congrArg (· * w073643 T) h
      simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul] at this
      linear_combination (norm := module) this
  have l1 : ∀ A, J * (J * A) = -A := fun A => by rw [← mul_assoc, h3, neg_one_mul]
  have w079641 : ∀ A, A * J * J = -A := fun A => by rw [mul_assoc, h3, mul_neg_one]
  refine ⟨Submodule.ext fun A => ?_, Submodule.ext fun A => ?_⟩
  · show w805591 T * A * w073643 T = 0 ↔ ad J (ad J A) - (2 * I) • ad J A = 0
    rw [Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.sub_mul, hR]
    have : ad J (ad J A) - (2 * I) • ad J A = (-2 : ℂ) • ((J * A - I • A) * J + I • (J * A - I • A)) := by
      simp only [v620455, mul_sub, sub_mul, l1, w079641, smul_mul_assoc, mul_assoc J A J]
      linear_combination (norm := module) -((2 * I_mul_I) • A)
    rw [this, smul_eq_zero, or_iff_right (by norm_num)]
  · show (w805591 T * A, A * w073643 T) = 0 ↔ J * A - A * J - (2 * I) • A = 0
    rw [Prod.mk_eq_zero, hL, hR]
    refine ⟨fun h => by linear_combination (norm := module) h.1 - h.2, fun h => ?_⟩
    have a := congrArg (J * ·) h
    have b := congrArg (· * J) h
    simp only [mul_sub, sub_mul, l1, w079641, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, mul_assoc J A J] at a b
    have c : J * A + A * J = 0 := v193183 i0 (by linear_combination (norm := module) -a - b)
    exact ⟨v193183 two_ne_zero (by linear_combination (norm := module) c + h),
      v193183 two_ne_zero (by linear_combination (norm := module) c - h)⟩

theorem shift (U : Submodule ℂ (v460876 G ℂ)) (hb : ∀ A ∈ U, ∀ B ∈ U, ad A B ∈ U) (T Δ : w300491 G) (h : o153732 Δ ∈ U) :
    w439201 U (T + Δ) ≤ w439201 U T ∧ w928543 U (T + Δ) ≤ w928543 U T := by
  have e := w520858 Δ
  have st : ∀ A ∈ U, (1 - o153732 Δ) * A * (1 + o153732 Δ) ∈ U := fun A a => by
    convert add_mem (sub_mem a (hb _ h _ a)) (U.smul_mem (2 : ℂ)⁻¹ (hb _ h _ (hb _ h _ a))) using 1
    have : ad (o153732 Δ) (ad (o153732 Δ) A) = (2 : ℂ) • -(o153732 Δ * A * o153732 Δ) := by
      rw [two_smul]
      simp only [v620455]
      linear_combination (norm := noncomm_ring) e * A + A * e
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, v620455]
    noncomm_ring
  have e1 : (1 + o153732 Δ) * (1 - o153732 Δ) = 1 := by linear_combination (norm := noncomm_ring) -e
  simp only [w937148, w263380]
  constructor
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, st A a, ?_⟩
    show w805591 T * ((1 - o153732 Δ) * A * (1 + o153732 Δ)) * w073643 T = w805591 (T + Δ) * A * w073643 (T + Δ)
    simp only [w052624, w693656, Matrix.mul_assoc]
  · let Ψ : Matrix (Fin G) (w613553 G) ℂ × Matrix (w613553 G) (Fin G) ℂ →ₗ[ℂ]
        Matrix (Fin G) (w613553 G) ℂ × Matrix (w613553 G) (Fin G) ℂ :=
      { toFun := fun p => (p.1 * (1 - o153732 Δ), (1 + o153732 Δ) * p.2)
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul p.1,
          Matrix.mul_add _ p.2, Prod.mk_add_mk]
        map_smul' := fun t p => by simp }
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le Ψ _)
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, ⟨_, st A a, rfl⟩, Prod.ext ?_ ?_⟩
    · show w805591 T * ((1 - o153732 Δ) * A * (1 + o153732 Δ)) * (1 - o153732 Δ) = w805591 (T + Δ) * A
      simp only [w052624, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show (1 + o153732 Δ) * ((1 - o153732 Δ) * A * (1 + o153732 Δ) * w073643 T) = A * w073643 (T + Δ)
      simp only [w693656, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem w128584 (A B : v460876 G ℚ) : w228282.toC (A * B) = w228282.toC A * w228282.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w945738 (A B : v460876 G ℚ) : w228282.toC (A - B) = w228282.toC A - w228282.toC B := by ext; simp [w228282.toC]

theorem w267521 (𝔩 : Lie G) : ∀ A ∈ w228282.v015092 𝔩, ∀ B ∈ w228282.v015092 𝔩, ad A B ∈ w228282.v015092 𝔩 := by
  have k : ∀ A : v460876 G ℂ, (∀ B ∈ 𝔩, ad A (w228282.toC B) ∈ w228282.v015092 𝔩) → ∀ B ∈ w228282.v015092 𝔩, ad A B ∈ w228282.v015092 𝔩 := fun A h =>
    show w228282.v015092 𝔩 ≤ (w228282.v015092 𝔩).comap (ad A) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact h B b)
  refine fun A a => k A fun B b => ?_
  have := neg_mem (k (w228282.toC B) (fun C c => Submodule.subset_span ⟨_, 𝔩.lie_mem b c, by
    rw [Ring.lie_def, w945738, w128584, w128584, v620455]⟩) A a)
  rwa [v620455, neg_sub] at this

theorem w963228 (𝔩 : Lie G) : w228282.v015092 𝔩 ≤ w199037 (w228282.v015092 𝔩) := Submodule.span_le.2 (by
  rintro _ ⟨B, b, rfl⟩
  refine Submodule.subset_span ⟨B, b, ?_⟩
  ext
  simp [w391106, w228282.toC])

theorem w551462 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem w666946 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : v460876 G R} (h : w238469 a) : w238469 (a.map f) := by
  have := congrArg (fun A : v460876 G R => A.map f) h
  simpa only [w238469, Matrix.map_add _ (map_add f), Matrix.map_mul, w551462, transpose_map,
    Matrix.map_zero _ (map_zero f)] using this

def w852854 (G : ℕ) : Submodule ℂ (v460876 G ℂ) where
  carrier := {a | w238469 a}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, w238469, transpose_add] at a b ⊢
    linear_combination (norm := noncomm_ring) a + b
  zero_mem' := by simp [w238469]
  smul_mem' t A a := by
    simp only [Set.mem_setOf_eq, w238469, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at a ⊢
    rw [a, smul_zero]
end

variable {g r : ℕ}

theorem w116514 {R : Type} {A B : v460876 (g + r) R} (h : ∀ x y, A (w694113 g r x) (w694113 g r y) = B (w694113 g r x) (w694113 g r y)) :
    A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
  exact h i j

theorem w338618 {R : Type} [Field R] (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w228282.w599178 r R) (x y) :
    v602622 c a v S (w694113 g r x) (w694113 g r y) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) x y := by
  simp only [v602622, w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem w728194 {R S : Type} [Field R] [Field S] (f : R →+* S) (c : R) (a : v460876 g R) (v : w772616 g r R) (s : w228282.w599178 r R) :
    (v602622 c a v s).map f = v602622 (f c) (a.map f) (v.map f) (s.map f) := by
  refine w116514 fun x y => ?_
  rw [Matrix.map_apply, w338618, w338618, ← w551462 f, ← transpose_map, ← Matrix.map_mul]
  generalize vᵀ * J (Fin g) R = w
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f]

def w906864 (g r : ℕ) (R : Type) [Field R] : (R × v460876 g R × w772616 g r R × w228282.w599178 r R) →ₗ[R] v460876 (g + r) R where
  toFun p := v602622 p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := w116514 fun x y => by
    simp only [Matrix.add_apply, w338618]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [Matrix.add_mul, add_mul, add_comm]
  map_smul' t p := w116514 fun x y => by
    simp only [Matrix.smul_apply, w338618]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [mul_assoc]

def w176804 (g r : ℕ) (R : Type) [Field R] : w772616 g r R →ₗ[R] w772616 g r R →ₗ[R] w228282.w599178 r R := LinearMap.mk₂ R w601501
  (fun p p' q => by simp only [w601501, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [w601501, smul_sub])
  (fun p q q' => by simp only [w601501, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [w601501, smul_sub])

theorem w240889 (m1 : w819929) {A : v460876 (g + r) ℚ} (h : w155687 A) : ∃ c a v S, w238469 a ∧ A = v602622 c a v S := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨a, v, S, w456038, -, w475049⟩ := ((m1 g r).2.1 ℚ A (-c)).1 ⟨h1, by simpa using h2⟩
  exact ⟨_, a, v, S, w456038, w475049⟩

def v627290 (m1 : w819929) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, w155687 A) : v479324 (w613553 (g + r)) (w613553 g) (Fin r) where
  el := w906864 g r ℂ
  w601501 := w176804 g r ℂ
  sp := w852854 g
  h := w228282.v015092 𝔥
  alt p := sub_self _
  inj c a b S h := (((m1 g r).1 ℂ c 0 0 a 0 b 0 S 0).2.1.1 (h.trans (map_zero (w906864 g r ℂ)).symm)).2
  w059037 c a b S c' a' b' S' h h' := ((m1 g r).1 ℂ c c' 0 a a' b b' S S').2.2.2.2 h h'
  conj c a b S := w728194 (starRingEnd ℂ) c a b S
  w477689 a h a' h' := by
    have k : w238469 a := h
    have k' : w238469 a' := h'
    show w238469 (a * a' - a' * a)
    simp only [w238469, transpose_sub, transpose_mul] at k k' ⊢
    linear_combination (norm := noncomm_ring) a'ᵀ * k - aᵀ * k' - k' * a + k * a'
  par A h := by
    have : w228282.v015092 𝔥 ≤ ((w852854 g).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).map (w906864 g r ℂ) :=
      Submodule.span_le.2 (by
        rintro _ ⟨B, b, rfl⟩
        obtain ⟨c, a, v, S, k, rfl⟩ := w240889 m1 (hp B b)
        exact ⟨(_, _, _, _), w666946 (Rat.castHom ℂ) k, (w728194 (Rat.castHom ℂ) c a v S).symm⟩)
    obtain ⟨p, k, rfl⟩ := this h
    exact ⟨_, _, _, _, k, rfl⟩
  hb := w267521 𝔥
  hc := w963228 𝔥

theorem w203413 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) : v708981 (A * B) = v708981 A * v708981 B :=
  Matrix.map_mul (f := ofRealHom)

theorem w494303 (w258653 : w781981) {T : w300491 (g + r)} (h : T ∈ w982834 g r) :
    w779923 T * w073643 T = I • w073643 T ∧ w805591 T * w779923 T = -I • w805591 T ∧ w779923 T * w779923 T = -1 := by
  obtain ⟨d, k, -⟩ := w258653 g r T h
  have u := mul_nonsing_inv _ d.isUnit
  have u' := nonsing_inv_mul _ d.isUnit
  refine ⟨((k _).2 rfl).1, ?_, ?_⟩
  · have z : ∀ Z : w300491 (g + r), fromCols (0 : w300491 (g + r)) Z * (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) =
        -I • fromCols (0 : w300491 (g + r)) Z := fun Z => by
      rw [fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    have : w805591 T * w676138 T * (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) = -I • (w805591 T * w676138 T) := by
      rw [w676138, mul_fromCols, w856237]
      exact z _
    rw [w779923, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  · have : (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
      rw [← fromBlocks_one, fromBlocks_neg]
      simp [fromBlocks_multiply, smul_smul]
    rw [w779923]
    generalize (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) = D at this
    linear_combination (norm := noncomm_ring) (w676138 T * D) * u' * (D * (w676138 T)⁻¹) + w676138 T * this * (w676138 T)⁻¹ - u

theorem w646030 (l1 : v804937) (m1 : w819929) (w258653 : w781981) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, w155687 A) {T : w300491 (g + r)}
    (h : T ∈ w982834 g r) : ∃ x y, (v627290 m1 𝔥 hp).w806778 (w779923 T) (v708981 (w040329 (v918804 T))) x y := by
  obtain ⟨w456038, w475049, -⟩ := (l1 g).1 (v918804 T) h.2
  have sq : v708981 (w040329 (v918804 T)) * v708981 (w040329 (v918804 T)) = -1 := by
    rw [← w203413, w456038]
    ext i j
    simp [v708981, one_apply, apply_ite]
  refine ⟨_, _, (w258653 g r T h).2.2.1, (w494303 w258653 h).2.2, sq, by ext; simp [w391106, v708981], w666946 ofRealHom w475049, ?_⟩
  rw [w203413, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sq, Matrix.neg_mul, Matrix.one_mul]
  linear_combination (norm := module) I_mul_I • v708981 (w340883 T)

def w305029 (g r : ℕ) (R : Type) [Field R] : v460876 (g + r) R →ₗ[R] v460876 g R where
  toFun := w769232
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem w455591 (l1 : v804937) (w166225 : w556393) (w811016 : w753698) (m1 : w819929) (w258653 : w781981) (w475316 : w149117) (𝔥 : Lie (g + r)) (T₀ : w300491 (g + r))
    (h₀ : w228282.w668408 𝔥 T₀) (T : w300491 (g + r)) (hT : T ∈ w982834 g r) :
    w228282.w668408 𝔥 T ↔ w439201 (w228282.v015092 𝔥) T ≤ w439201 (w228282.v015092 𝔥) T₀ ∧ w928543 (w228282.v015092 𝔥) T ≤ w928543 (w228282.v015092 𝔥) T₀ := by
  obtain ⟨a1, hp, a3⟩ := h₀
  obtain ⟨x₀, y₀, P₀⟩ := w646030 l1 m1 w258653 𝔥 hp a1
  obtain ⟨x, y, P⟩ := w646030 l1 m1 w258653 𝔥 hp hT
  have w057762 : ∀ T ∈ w982834 g r, w439201 (w228282.v015092 𝔥) T + finrank ℂ ((v627290 m1 𝔥 hp).v436134 (w779923 T)) = finrank ℂ (w228282.v015092 𝔥) ∧
      w928543 (w228282.v015092 𝔥) T + finrank ℂ ((v627290 m1 𝔥 hp).v575289 (w779923 T)) = finrank ℂ (w228282.v015092 𝔥) := fun T h => by
    obtain ⟨w747348, w583709, w462446⟩ := w494303 w258653 h
    obtain ⟨c1, c2⟩ := w067689 T _ w747348 w583709 w462446
    rw [w937148, w263380, v479324.v436134, v479324.v575289, ← c1, ← c2]
    exact ⟨w292241 _ _, w292241 _ _⟩
  obtain ⟨r1, r2⟩ := w057762 T hT
  obtain ⟨w080042, w773159⟩ := w057762 T₀ a1
  refine ⟨fun h => ?_, fun h => ⟨hT, hp, ?_⟩⟩
  · have e := ((w475316 g r 𝔥 T₀ ⟨a1, hp, fun A a => w267521 𝔥 _ a3 _ (Submodule.subset_span ⟨A, a, rfl⟩)⟩).2.1 T
      ⟨hT, sub_mem h.2.2 a3⟩).2.2
    rw [w796677, w796677] at e
    have := (P₀.v387518 P h.2.2).1
    omega
  have hf := (P.v387518 P₀ a3).2 (by omega)
  have w855738 : ∀ (R : Type) [Field R] (c : R) (a : v460876 g R) (v : w772616 g r R) S, w769232 (v602622 c a v S) = a :=
    fun R _ c a v S => ((m1 g r).1 R c 0 0 a 0 v 0 S 0).2.2.1
  let 𝔨 : Lie g :=
    { 𝔥.toSubmodule.map (w305029 g r ℚ) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨_, 𝔥.lie_mem a b, ?_⟩
        obtain ⟨c, a', v, S, k, rfl⟩ := w240889 m1 (hp A a)
        obtain ⟨c', b', v', S', k', rfl⟩ := w240889 m1 (hp B b)
        show w769232 (_ * _ - _ * _) = w769232 _ * w769232 _ - w769232 _ * w769232 _
        rw [((m1 g r).1 ℚ c c' 0 a' b' v v' S S').2.2.2.2 k k', w855738, w855738, w855738] }
  have w292559 : w810138.v015092 𝔨 = (w228282.v015092 𝔥).map (w305029 g r ℂ) := by
    rw [w228282.v015092, Submodule.map_span, Set.image_image]
    show Submodule.span ℂ (_ '' (w305029 g r ℚ '' _)) = _
    rw [Set.image_image]
    rfl
  have rk : ∀ Y, Y ∈ w398963 𝔨 ↔ v708981 Y ∈ (w228282.v015092 𝔥).map (w305029 g r ℂ) := fun Y => by
    have := ((w166225 g).2.2 𝔨).1 Y 0
    rw [show w810138.toC (0 : v460876 g ℝ) = 0 by ext; simp [w810138.toC], smul_zero, add_zero, w292559] at this
    exact ⟨fun k => this.2 ⟨k, zero_mem _⟩, fun k => (this.1 k).1⟩
  have w076561 : w522554 𝔨 := by
    rintro _ ⟨A, a, rfl⟩
    obtain ⟨c, a', v, S, k, rfl⟩ := w240889 m1 (hp A a)
    show w238469 (w769232 (v602622 c a' v S))
    rw [w855738]
    exact k
  have w196419 : w810138.w668408 𝔨 (v918804 T₀) := ⟨a1.2, w076561, (rk _).2 ⟨_, a3, by rw [P₀.eq]; exact w855738 ℂ _ _ _ _⟩⟩
  obtain ⟨-, -, n1, w570428, -⟩ := (w811016 g _).2.1 𝔨 w196419
  have w119547 := (w570428 _).1 ((n1 (v918804 T)).2 ⟨hT.2, w076561, fun A a => by
    obtain ⟨B, b, e⟩ := (rk (toR A)).1 (Submodule.subset_span ⟨A, a, rfl⟩)
    obtain ⟨c, a', v, S, -, rfl⟩ := (v627290 m1 𝔥 hp).par B b
    obtain ⟨v', S', k⟩ := P.norm hf b
    have e' : a' = v708981 (toR A) := (w855738 ℂ c a' v S).symm.trans e
    refine (rk _).2 ⟨_, k, (w855738 ℂ _ _ _ _).trans ?_⟩
    rw [e', v620455, ← w203413, ← w203413]
    ext
    simp [v708981]⟩)
  obtain ⟨B, b, e⟩ := (rk _).1 w119547.2.2
  obtain ⟨c, a', v, S, -, rfl⟩ := (v627290 m1 𝔥 hp).par B b
  have e' : a' = v708981 (w040329 (v918804 T)) := (w855738 ℂ c a' v S).symm.trans e
  have w := add_mem b ((v627290 m1 𝔥 hp).h.smul_mem ((1 + c * I) / 2) (sub_mem a3 ((v627290 m1 𝔥 hp).hc _ a3)))
  rw [P₀.eq, v479324.conj, P₀.re, ← map_sub, ← map_smul, ← map_add, e'] at w
  refine P.v509008 hf (b := v + ((1 + c * I) / 2) • (x₀ - w391106 x₀)) (S := S + ((1 + c * I) / 2) • (y₀ - w391106 y₀)) ?_
  refine Eq.mp (congrArg (fun p => (v627290 m1 𝔥 hp).el p ∈ (v627290 m1 𝔥 hp).h) ?_) w
  refine Prod.ext ?_ (Prod.ext (by simp) rfl)
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, conj_I, smul_eq_mul]
  linear_combination c * I_mul_I

end w228282.w240050
