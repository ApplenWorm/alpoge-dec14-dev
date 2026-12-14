import P.M40100
import Mathlib.Analysis.Complex.Cardinality

namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem w022179 (he : e * e = e) :
    ∃ (r : ℕ) (A : Matrix (Fin r) κ ℤ) (B : Matrix κ (Fin r) ℤ), B * A = e ∧ A * B = 1 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range e.mulVecLin)
  let a : (κ → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.rangeRestrict
  let c : (Fin r → ℤ) →ₗ[ℤ] (κ → ℤ) := (LinearMap.range e.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : c ∘ₗ a = Matrix.toLin' e := by
      refine LinearMap.ext fun x => ?_
      simp [a, c, Matrix.toLin'_apply]
    rw [this, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have : e.mulVecLin.rangeRestrict (c x) = b.equivFun.symm x := by
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      refine Subtype.ext ?_
      change e *ᵥ (b.equivFun.symm x).1 = _
      rw [← hy, mulVecLin_apply, mulVec_mulVec, he]
    change b.equivFun (e.mulVecLin.rangeRestrict (c x)) = x
    rw [this, LinearEquiv.apply_symm_apply]

theorem w030019 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ v610481 Ω ↔ ∃ m : Fin g ⊕ Fin g → ℤ, w382696 Ω *ᵥ (fun i => (m i : ℂ)) = z := Iff.rfl

omit [DecidableEq κ] in
theorem w836993.v193183 {P : Matrix (Fin g) κ ℂ} (p : w836993 P j) {ι : Type} {X Y : Matrix κ ι ℝ}
    (h : P * X.map ((↑) : ℝ → ℂ) = P * Y.map ((↑) : ℝ → ℂ)) : X = Y := by
  ext a b
  refine congrFun (p.2.1 (a₁ := fun i => X i b) (a₂ := fun i => Y i b) ?_) a
  funext c
  exact congrFun (congrFun h c) b

theorem w836993.v806608 {P : Matrix (Fin g) κ ℂ} (p : w836993 P j) : j * j = -1 := by
  refine p.v193183 ?_
  have h1 : (j * j).map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * j.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : (-1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = -1 := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [h1, h2, ← Matrix.mul_assoc, p.1, Matrix.smul_mul, p.1, smul_smul]
  simp

theorem w235788 {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {T : Matrix (Fin g) (Fin g) ℂ} (h : ∀ z, T *ᵥ z - z ∈ Λ) : T = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun z => ?_
  by_contra hz
  rw [one_mulVec, ← sub_eq_zero] at hz
  have inj : Function.Injective fun s : ℂ => s • (T *ᵥ z - z) := smul_left_injective ℂ hz
  have : (Set.univ : Set ℂ).Countable := by
    refine (c.preimage_of_injOn (f := fun s : ℂ => s • (T *ᵥ z - z)) inj.injOn).mono fun s _ => ?_
    have := h (s • z)
    rwa [mulVec_smul, ← smul_sub] at this
  exact not_countable_complex this

theorem w990474 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (H : ∀ z, Q *ᵥ M *ᵥ z - z ∈ Λ) : Q * M = 1 :=
  w235788 c fun z => mulVec_mulVec z Q M ▸ H z

section w792449

variable {α β γ : Type} [Fintype β]

theorem w357599 (R : Type) [Ring R] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
    (X * Y).map ((↑) : ℤ → R) = X.map ((↑) : ℤ → R) * Y.map ((↑) : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem w132942 (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype β] in
theorem w715680 (X : Matrix α β ℤ) : (X.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = X.map (↑) := by
  ext; simp

theorem w600240 (X : Matrix α β ℤ) (x : β → ℝ) :
    X.map ((↑) : ℤ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

theorem w735170 (R : Type) [Ring R] (X : Matrix α β ℤ) (x : β → ℤ) :
    X.map ((↑) : ℤ → R) *ᵥ ((↑) ∘ x) = (↑) ∘ (X *ᵥ x) := by
  ext; simp [mulVec, dotProduct]

end w792449

theorem w836993.w306530 {P : Matrix (Fin g) κ ℂ} {Λ : AddSubgroup (Fin g → ℂ)} (p : w836993 P j)
    (alt : Eᵀ = -E) (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) (w502884 : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, P *ᵥ ((↑) ∘ m) = z)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    w705118 Λ k := by
  obtain ⟨Ω, M, C, w976298, hM, hP, hE⟩ := w756920 p alt pos
  have inj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM))
  refine ⟨Ω, M, w976298, hM, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨m, hm⟩ := (w502884 _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, w735170] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := w030019.1 hz
    obtain ⟨x, hx⟩ := p.2.2 (M *ᵥ w382696 Ω *ᵥ fun i => (m i : ℂ))
    obtain ⟨j', p', -⟩ := w974556 w976298
    have hx' : P *ᵥ (fun i => (x i : ℂ)) = M *ᵥ w382696 Ω *ᵥ fun i => (m i : ℂ) := hx
    have hC : C.map ((↑) : ℤ → ℝ) *ᵥ x = (↑) ∘ m := by
      rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, w600240] at hx'
      refine p'.2.1 ?_
      simpa using inj hx'
    obtain ⟨w, hw⟩ := ker x ((Cᵀ * -J (Fin g) ℤ) *ᵥ m) (by
      rw [← hE, w357599, ← mulVec_mulVec x, hC, w735170])
    refine (w502884 _).2 ⟨w, ?_⟩
    rw [← hx', ← mulVec_smul]
    congr 1
    funext i
    have := congrFun hw i
    simp only [Pi.smul_apply, nsmul_eq_mul, Function.comp_apply] at this ⊢
    exact_mod_cast this.symm

theorem w836993.w030040 {Ω T : Matrix (Fin g) (Fin g) ℂ} {j} (p : w836993 (w382696 Ω) j)
    (hT : ∀ z ∈ v610481 Ω, T *ᵥ z ∈ v610481 Ω) :
    ∃ e ∈ w731685 j, w382696 Ω * e.map ((↑) : ℤ → ℂ) = T * w382696 Ω := by
  choose m hm using fun a => w030019.1 (hT _ (w030019.2 ⟨Pi.single a 1, rfl⟩))
  have he : w382696 Ω * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * w382696 Ω := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  generalize (Matrix.of fun a b => m b a) = e at he
  refine ⟨e, Subring.mem_comap.2 (Subring.mem_centralizer_iff.2 fun x hx => ?_), he⟩
  obtain rfl : j = x := hx.symm
  change j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j
  refine p.v193183 ?_
  rw [w132942, w132942, w715680, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem w008825 (sq : j * j = -1) (k₀ : k ≠ 0) (w059609 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
  refine w059609.posDef_iff_isUnit.2 (IsUnit.mul ?_ (mulVec_injective_iff_isUnit.1 ?_))
  · rw [isUnit_transpose]
    exact isUnit_of_mul_isUnit_left (sq ▸ isUnit_one.neg)
  · refine (injective_iff_map_eq_zero (E.map ((↑) : ℤ → ℝ)).mulVecLin).2 fun x hx => ?_
    funext i
    by_contra hi
    have hi' : x i ≠ 0 := hi
    have k' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    obtain ⟨z, hz⟩ := ker ((2 * k * x i)⁻¹ • x) 0 (by
      rw [mulVec_smul, ← mulVecLin_apply, hx]; ext; simp)
    have h := congrFun hz i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Function.comp_apply] at h
    have : (1 : ℝ) = 2 * z i := by rw [← h]; field_simp
    have : (1 : ℤ) = 2 * z i := by exact_mod_cast this
    omega

theorem w532867 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (w762839 : Q * M = 1)
    (hQ : ∀ z ∈ v610481 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ v610481 Ω) {j}
    (p : w836993 (w382696 Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ w731685 j, e * e = e → w350330 j e k) : w705118 Λ k := by
  obtain ⟨e, w221971, he⟩ := p.w030040 (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := w382696 Ω with hP
  have w955793 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w762839, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.v193183 ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [w715680, w715680, w357599, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, w955793]
  obtain ⟨G, alt, w961495, w059609, ker⟩ := all e w221971 idem
  obtain ⟨r, A, B, w418024, AB⟩ := w022179 idem
  have eB : e * B = B := by rw [← w418024, Matrix.mul_assoc, AB, Matrix.mul_one]
  have w659517 : eᵀ * G = G := by
    have := congrArg transpose w961495
    rwa [transpose_mul, alt, Matrix.mul_neg, neg_inj] at this
  have w915428 : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← w357599, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have w769884 : ∀ x : Fin r → ℝ, e.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = B.map ((↑) : ℤ → ℝ) *ᵥ x :=
    fun x => by rw [mulVec_mulVec, ← w357599, eB]
  have w736521 : ∀ (x : Fin r → ℝ) (y : _ → ℤ), G.map (↑) *ᵥ B.map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => by
    obtain ⟨z, hz⟩ := ker _ y hy
    refine ⟨A *ᵥ z, ?_⟩
    rw [← w735170, ← hz, w769884, mulVec_smul, w915428]
  have w443008 : w836993 (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [w132942, w132942, w715680, w715680, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← w357599, w418024, w955793, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← w357599, eB,
          ← mulVec_mulVec, w600240]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← w915428 x, ← w915428 y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← w600240, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← w357599, w418024, w955793,
        ← mulVec_mulVec, hy', mulVec_mulVec, w762839, one_mulVec]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, w418024, w659517]
  have w638935 : ∀ (x : Fin r → ℝ) (y : Fin r → ℤ), (Bᵀ * G * B).map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => w736521 x (Aᵀ *ᵥ y) (by
    rw [mulVec_mulVec, ← w357599, ← AE, w357599, ← mulVec_mulVec x, hy, w735170])
  refine w443008.w306530 (E := Bᵀ * G * B) ?_ (w008825 w443008.v806608 k₀ ?_ w638935) (fun z => ?_) w638935
  · rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := w059609.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A), ← w357599, AE,
      w357599, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := w030019.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← w735170, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← w357599, w418024, w955793,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, w762839, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, w735170]
      exact hQ _ (w030019.2 ⟨_, rfl⟩)

theorem w957564.w306530 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : w957564 Λ Ω) {j} (p : w836993 (w382696 Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ w731685 j, e * e = e → w350330 j e k) : w705118 Λ k := by
  obtain ⟨-, M, Q, w762839, hQ, hM⟩ := f
  exact w532867 w762839 hQ hM p k₀ all

end w595962
