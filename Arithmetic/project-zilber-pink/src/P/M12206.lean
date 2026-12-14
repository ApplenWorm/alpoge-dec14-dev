import P.M10160

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091
open Matrix Module w581521.L

theorem w322659 (D : w063846) (a b : w295602 D.n ℚ) : v027078 D (w342685 a) (w342685 b) = algebraMap ℚ w691908 (v027078 D a b) := by
  rw [v027078, v027078, w549512, w016542]; exact ((algebraMap ℚ w691908).map_dotProduct _ _).symm
theorem w744350 (D : w063846) (φ : w691908 →ₗ[ℚ] ℚ) (y : w295602 D.n w691908) : ad D.L ℚ (φ ∘ y) = (ad D.L w691908 y).map φ := by
  ext i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum, smul_eq_mul, mul_comm _ (Int.cast _), ← zsmul_eq_mul,
    map_zsmul, Function.comp]
theorem w296876 {m n : ℕ} {g : w892880 m n w691908} (h : ∀ x, ∃ b, g *ᵥ w342685 x = w342685 b) : ∃ β, g = w693447 β := by
  choose b e using fun j => h (w684624 (Pi.single j 1))
  simp only [w489010, mulVec_single_one] at e
  exact ⟨of fun i j => b j i, Matrix.ext fun i j => congrFun (e j) i⟩

theorem w265582 : w692049 := fun D u u' w => by
  simp only [w880908 w.c, w880908 w.symm.c, w394899 w.c w.c]
  refine ⟨fun a a' h => ⟨by rw [← h, w.symm.w136914], fun c => by rw [map_smul, map_smul, mulVec_smul, h], fun b b' h' =>
    ⟨by rw [map_add, map_add, mulVec_add, h, h'], by rw [← w016542, ← w016542, ← w418018, ← w418018, w.h.w059037, h, h'],
      (algebraMap ℚ w691908).injective (by rw [← w322659, ← w322659, ← h, ← h', w.k]), fun e => w897329 (by rw [← h, ← h', e])⟩,
    fun U U' c p => w690374.1 (h ▸ (w304861 w.c).1 c _ (w690374.2 p)), by rw [← w418018, ← w418018, w.h, h], fun A e => ?_⟩,
    fun U U' h => w150641 w.c fun x p => ?_, fun a B h => ?_, fun α β Q h => ?_⟩
  · subst e
    obtain ⟨B, rfl⟩ := w000083 w.c h
    exact ⟨B, rfl, (w553346 w.c).2 h⟩
  · obtain ⟨b, q, e⟩ := h x p
    exact e ▸ w690374.2 q
  · obtain ⟨φ, p⟩ := w780557
    have e : ad D.L w691908 (v080706 u *ᵥ w342685 a) = w693447 B := by rw [w.h.w819044 w.i, w418018, h, mul_assoc, w.i, mul_one]
    have e' : B = ad D.L ℚ (φ ∘ (v080706 u *ᵥ w342685 a)) := by rw [w744350, e]; exact Matrix.ext fun i j => (p _).symm
    exact ⟨_, v709014 fun ψ => w304938 D.mem (by rw [w744350, w744350 D ψ, w418018, ← e', e]), e'⟩
  · induction Q using Polynomial.induction_on with
    | C c => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, w035830, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
    | add p q a b => simp only [map_add, mul_add, add_mul, a, b]
    | monomial j c a =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval β), Polynomial.aeval_X, Polynomial.aeval_X, w700150, w700150,
        ← mul_assoc, a, mul_assoc, h, mul_assoc]

theorem w095186 : w971240 := fun D D' u u' v v' α w w' => by
  simp only [w880908 w.c, w880908 w'.c, w394899 w.c w'.c, w665648 w.c w'.c, w304861 w.c, w304861 w.symm.c]
  have t : ∀ U U' (β : w892880 D'.n D.n ℚ), (∀ y ∈ w986635 U, v080706 v *ᵥ w693447 α *ᵥ y = w693447 β *ᵥ v080706 u *ᵥ y) → (∀ y ∈ w986635 U, v080706 u *ᵥ y ∈ w986635 U') →
      (∀ y ∈ w986635 U', v080706 u' *ᵥ y ∈ w986635 U) → v743419 v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧
        v743419 v' (U'.map β.mulVecLin) (U.map α.mulVecLin) := fun U U' β h c c' => by
    refine ⟨w150641 w'.c ?_, w150641 w'.symm.c ?_⟩ <;> rintro _ ⟨x, p, rfl⟩ <;> rw [mulVecLin_apply, ← w016542]
    · rw [h _ (w690374.2 p)]; exact w100415 (fun z q => Submodule.mem_map_of_mem (f := β.mulVecLin) q) (c _ (w690374.2 p))
    · rw [← w.w136914 (w342685 x), ← h _ (c' _ (w690374.2 p)), w'.symm.w136914]
      exact w100415 (fun z q => Submodule.mem_map_of_mem (f := α.mulVecLin) q) (c' _ (w690374.2 p))
  refine ⟨fun β h => ⟨?_, fun l x => w230366 ?_⟩, fun U U' β h c => ⟨t U U' β h c, fun V i i' s => ?_⟩⟩
  · obtain ⟨a, b⟩ := t ⊤ ⊤ β (fun y _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (fun _ _ => w420314 _) fun _ _ => w420314 _
    rw [Submodule.map_top, Submodule.map_top] at a b
    exact le_antisymm (k D' v' v w'.symm _ _ b).1 (k D' v v' w' _ _ a).1
  · have e : w693447 β = v080706 v * (w693447 α * v080706 u') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, w.i, Matrix.mul_one]
    have l' := w033987 (L := D.L) (L' := D'.L) (g :=                 w693447 α) fun a => by rw [w016542, w418018, w418018, ← w700150, ← w700150, l]
    rw [w700150, w700150, ← w418018, ← w418018, ← w016542,           e, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      w.symm.h, ← Matrix.mul_assoc (w693447 α), l', Matrix.mul_assoc, ← Matrix.mul_assoc (v080706 v), w'.h, Matrix.mul_assoc]
  · have c' := (v037707 w.i c (Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl i').trans
      (Submodule.finrank_add_eq_of_isCompl i).symm)).le).1
    have e : ∀ a ∈ U', (v080706 v * w693447 α * v080706 u') *ᵥ w342685 a = w342685 (β *ᵥ a) := fun a p => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (c' _ (w690374.2 p)), w.w136914, w016542]
    obtain ⟨β₁, f⟩ := w296876 (g := v080706 v * w693447 α * v080706 u') fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (i'.sup_eq_top.ge (Submodule.mem_top (x := x)))
      obtain ⟨r, z, r'⟩ := s b q
      refine ⟨β *ᵥ a + z, ?_⟩
      rw [map_add, map_add, mulVec_add, e a p, ← r, ← mulVec_mulVec, w.symm.w136914, ← mulVec_mulVec, w016542, r']
    exact ⟨β₁, by rw [← f, Matrix.mul_assoc, w.symm.i, Matrix.mul_one], fun a p => w897329 (by rw [← w016542, ← f, e a p])⟩

end w581521.w234091
