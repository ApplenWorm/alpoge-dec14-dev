import P.M90018
import P.M63759

set_option autoImplicit false
noncomputable section
namespace w872523.P.w348661
open Matrix

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem w275827 (R : Type) [Ring R] (N : ℕ) : v930430 R (N • (1 : Matrix ι ι ℤ)) = N • (1 : Matrix ι ι R) := by
  ext i j; simp only [v930430, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem v193183 (w512847 : w023956) (n : ℕ+) {κ : Type} {A B : Matrix κ ι w603599} (h : (n : ℕ) • A = (n : ℕ) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply] at h1
  have h2 : ((n : ℕ) : ℤ) • (A i j - B i j) = 0 := by
    rw [smul_sub, natCast_zsmul, natCast_zsmul, h1, sub_self]
  exact sub_eq_zero.1 (w512847.2.1 _ _ (by exact_mod_cast n.ne_zero) h2)

theorem v728609 (N : ℕ) (w314287 : 0 < N) {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (P : Matrix a b ℤ) (Q : Matrix b a ℤ) (hPQ : P * Q = N • 1) : Fintype.card a ≤ Fintype.card b := by
  have hu : IsUnit (P.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ)) := by
    rw [← Matrix.map_mul, hPQ, Matrix.isUnit_iff_isUnit_det]
    have e : (N • (1 : Matrix a a ℤ)).map (Int.castRingHom ℚ) = (N : ℚ) • (1 : Matrix a a ℚ) := by
      ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [e, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (isUnit_iff_ne_zero.2 (by exact_mod_cast w314287.ne')).pow _
  calc Fintype.card a = _ := (Matrix.rank_of_isUnit _ hu).symm
    _ ≤ (P.map (Int.castRingHom ℚ)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card b := Matrix.rank_le_card_width _

theorem v728589 (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (w314287 : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ T T' : Matrix ι ι ℤ, T * T' = N • 1 ∧ T' * T = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, T *ᵥ y = x := by
  obtain ⟨r, B, C, hBC, hCB, hm⟩ := w581521.w418758.w502884 O N h
  have hr : Fintype.card ι = r :=
    le_antisymm ((v728609 N w314287 B C hBC).trans (by simp)) (by simpa using v728609 N w314287 C B hCB)
  let e : ι ≃ Fin r := Fintype.equivFinOfCardEq hr
  have w573381 : ∀ y, B.submatrix id e *ᵥ y = B *ᵥ (y ∘ e.symm) := fun y => by
    rw [Matrix.submatrix_mulVec_equiv]; rfl
  refine ⟨B.submatrix id e, C.submatrix e id, ?_, ?_, fun x => ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hBC, Matrix.submatrix_id_id]
  · have : C.submatrix e id * B.submatrix id e = (C * B).submatrix e e := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl ι) _]; rfl
    rw [this, hCB]; ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  · rw [hm]; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y ∘ e, by rw [w573381]; congr 1; ext k; simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨_, (w573381 y).symm⟩
end

section
variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem v044035 (w512847 : w023956) (L : w911996 Γ ι) (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (hS : Stab L n H) :
    ∃ L₁ : w911996 Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤, T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧
      ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q := by
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let f : (ι → ℤ) →+ (ι → ZMod n) :=
    { toFun := fun m i => (m i : ZMod n), map_zero' := by ext; simp, map_add' := fun a b => by ext; simp }
  let O : Submodule ℤ (ι → ℤ) := (H.comap f).toIntSubmodule
  have hO : ∀ m, m ∈ O ↔ (fun i => (m i : ZMod n)) ∈ H := fun m => Iff.rfl
  have hN : ∀ x, (n : ℕ) • x ∈ O := fun x => by
    rw [hO]; convert H.zero_mem using 1; ext i; simp
  obtain ⟨T, T', h1, h2, hm⟩ := v728589 O n n.pos hN
  let φ : w603599 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w603599.subtype
  have hrd : ∀ (M : Matrix ι ι w603599), w293067 n M = M.map φ := fun M => rfl
  have hz : ∀ A : Matrix ι ι ℤ, (v930430 w603599 A).map φ = A.map (Int.cast : ℤ → ZMod n) := fun A => by
    ext a b; exact map_intCast φ _
  have hk : ∀ s i k, ((v930430 w603599 T' * L.ρ s * v930430 w603599 T) i k).1 n = 0 := by
    intro s i k
    have hp : (fun j => ((T j k : ℤ) : ZMod n)) ∈ H :=
      (hO (fun j => T j k)).1 ((hm _).2 ⟨Pi.single k 1, by ext j; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    have hq := hS s _ hp
    obtain ⟨w, hw⟩ : ∃ w, w = w293067 n (L.ρ s) *ᵥ (fun j => ((T j k : ℤ) : ZMod n)) := ⟨_, rfl⟩
    rw [← hw] at hq
    let m : ι → ℤ := fun j => ((w j).val : ℤ)
    have hmw : (fun j => ((m j : ℤ) : ZMod n)) = w := by ext j; simp [m]
    obtain ⟨q, hq'⟩ := (hm m).1 ((hO m).2 (by rw [hmw]; exact hq))
    have e1 : T' *ᵥ m = (n : ℕ) • q := by
      rw [← hq', Matrix.mulVec_mulVec, h2]
      simp
    have h3 : w293067 n (v930430 w603599 T' * L.ρ s * v930430 w603599 T) =
        T'.map (Int.cast : ℤ → ZMod n) * w293067 n (L.ρ s) * T.map (Int.cast : ℤ → ZMod n) := by
      simp only [hrd, Matrix.map_mul, hz]
    have hx : ((v930430 w603599 T' * L.ρ s * v930430 w603599 T) i k).1 n = ((T'.map (Int.cast : ℤ → ZMod n)) *ᵥ w) i := by
      rw [hw, Matrix.mulVec_mulVec]; exact congrFun (congrFun h3 i) k
    have e2 : ((T'.map (Int.cast : ℤ → ZMod n)) *ᵥ w) i = (((T' *ᵥ m) i : ℤ) : ZMod n) := by
      rw [← hmw]; simp [mulVec, dotProduct]
    rw [hx, e2, e1]; simp
  have w157548 : ∀ s i k, ∃ y : w603599, (v930430 w603599 T' * L.ρ s * v930430 w603599 T) i k = (n : ℕ) • y := fun s i k =>
    (w512847.2.2.1 n _).1 (hk s i k)
  choose Y hY using w157548
  have hP : ∀ s, (n : ℕ) • Matrix.of (Y s) = v930430 w603599 T' * L.ρ s * v930430 w603599 T := fun s =>
    Matrix.ext fun i k => (hY s i k).symm
  have w414016 : v930430 w603599 T * v930430 w603599 T' = (n : ℕ) • 1 := by rw [← w099627, h1, w275827]
  have w933929 : v930430 w603599 T' * v930430 w603599 T = (n : ℕ) • 1 := by rw [← w099627, h2, w275827]
  have w063228 : v930430 ℝ T * v930430 ℝ T' = (n : ℕ) • 1 := by rw [← w099627, h1, w275827]
  have hr : ∀ M : Matrix ι ι ℝ, (1 / (n : ℝ)) • ((n : ℕ) • M) = M := fun M => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by exact_mod_cast n.ne_zero), one_smul]
  let ρ₁ : Γ →* Matrix ι ι w603599 :=
    { toFun := fun s => Matrix.of (Y s)
      map_one' := v193183 w512847 n (by rw [hP, map_one, Matrix.mul_one, w933929])
      map_mul' := fun s t => v193183 w512847 n (v193183 w512847 n (by
        have e : (n : ℕ) • ((n : ℕ) • (Matrix.of (Y s) * Matrix.of (Y t))) =
            ((n : ℕ) • Matrix.of (Y s)) * ((n : ℕ) • Matrix.of (Y t)) := by rw [smul_mul_assoc, mul_smul_comm]
        rw [e, hP, hP, hP, map_mul,
          show v930430 w603599 T' * L.ρ s * v930430 w603599 T * (v930430 w603599 T' * L.ρ t * v930430 w603599 T) =
            v930430 w603599 T' * L.ρ s * (v930430 w603599 T * v930430 w603599 T') * L.ρ t * v930430 w603599 T by simp only [Matrix.mul_assoc], w414016]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc])) }
  obtain ⟨L₁, w513829, hQ⟩ : ∃ L₁ : w911996 Γ ι, L₁.j = (1 / (n : ℝ)) • (v930430 ℝ T' * L.j * v930430 ℝ T) ∧
      ∀ s, (n : ℕ) • L₁.ρ s = v930430 w603599 T' * L.ρ s * v930430 w603599 T := ⟨⟨_, ρ₁⟩, rfl, hP⟩
  refine ⟨L₁, T, ⟨?_, fun s _ => ?_⟩, T', ⟨?_, fun s _ => ?_⟩, h2, h1, fun m => ?_⟩
  · rw [w513829, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w063228, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, hr]
  · exact v193183 w512847 n (by rw [← Matrix.mul_smul, hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w414016, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul])
  · rw [w513829, Matrix.smul_mul, Matrix.mul_assoc, w063228, Matrix.mul_smul, Matrix.mul_one, hr]
  · exact (v193183 w512847 n (by rw [← Matrix.smul_mul, hQ, Matrix.mul_assoc, w414016, Matrix.mul_smul, Matrix.mul_one])).symm
  · exact (hO m).symm.trans ((hm m).trans ⟨fun ⟨q, hq⟩ => ⟨q, hq.symm⟩, fun ⟨q, hq⟩ => ⟨q, hq.symm⟩⟩)
end

end w872523.P.w348661

theorem w872523.P.w313001 (w208075 : w872523.w023956) : w872523.w627975 := fun _ _ _ _ _ L n H hS => w872523.P.w348661.v044035 w208075 L n H hS
