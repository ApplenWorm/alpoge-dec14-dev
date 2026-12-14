import P.M01729
import P.M98206

namespace w595962

open Matrix w357067.w664428 CategoryTheory

section
open w217432 v790910 w242173.K AlgebraicGeometry

variable {K : w870640} {A B : w589644 K} {e : w340002 →+* ℂ} {U : A.X.left.Opens} {U' : B.X.left.Opens}
  {t : Fin (dim A) → Γ(A.X.left, U)} {t' : Fin (dim B) → Γ(B.X.left, U')}
  {u : (Fin (dim A) → ℂ) →+ w632472 A e} {u' : (Fin (dim B) → ℂ) →+ w632472 B e}

theorem w035832 {φ : w207321 A →+ w207321 B} (h : w921563 φ) (x : w236420 (U := U) t u)
    (x' : w236420 (U := U') t' u') : ∃ T : Matrix _ _ ℂ, ∀ z, w588463.ext h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := w357067.w409063.w783021 h ⟨U, t, fun σ => w053720 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => w053720 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem w420026 {V} {s : Fin (dim A) → _} {v : _ →+ w632472 A e} (x : w236420 (U := U) t u)
    (y : w236420 (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (w035832 (w967872 A) x y).imp fun T h z => Eq.trans (w300491.ext ?_) (h z)
  have : w588463.v207258 (w967872 A) = Limits.pullback.fst _ _ := w588463.w962062
    ((w588463.w832917 _).trans Limits.pullback.condition.symm) fun P => (w588463.w886410 _ P).trans (w588463.w042697 _ _ _).symm
  change _ = w588463.v762676 e rfl (u z) ≫ w588463.v207258 (w967872 A)
  rw [this, w588463.w042697]

theorem w302840 [NumberField K] (x : w236420 (U := U) t u) (x' : w236420 (U := U') t' u')
    {T : Matrix (Fin (dim B)) (Fin (dim A)) ℂ} (k : ∀ z, u z = 0 → u' (T *ᵥ z) = 0) : ∃ φ : w207321 A →+ w207321 B,
      w921563 φ ∧ ∀ P z, w300491.map A e rfl P = u z → w300491.map B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, _, b⟩ := w043553 A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := w043553 B hε rfl
  obtain ⟨j, r, -⟩ := b.w464246
  obtain ⟨j', r', -⟩ := b'.w464246
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, w513829⟩ := w420026 y x
  obtain ⟨J', hJ'⟩ := w420026 x' y'
  obtain ⟨f, hf⟩ : ∃ f : w632472 A e →+ w632472 B e, ∀ z, f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ := w320139 f fun σ s => r.v048702 r' Y.w457948 (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, w513829, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem w136485 {φ ψ : w207321 A →+ w207321 B} (h : w921563 φ) (k : w921563 ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (w046219 (h.add k.v480196) fun P p => add_neg_eq_zero.2 (z P p))

end

open w807688

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem w229515 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem w072622 (p : w836993 P j) (p' : w836993 P' j') {a : Matrix κ κ ℤ} :
    v551114 j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ → ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [v551114, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [w229515]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← w229515, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end w595962
