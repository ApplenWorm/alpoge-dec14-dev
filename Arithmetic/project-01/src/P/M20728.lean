import P.M74162

set_option autoImplicit false
noncomputable section

namespace w872523.P.w900565
open Matrix w807688 w357067.w664428 CategoryTheory w595962

theorem w528086 {κ ι : Type} [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M.map Complex.ofReal *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem w454910 {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Complex.ofReal_sum]

theorem w255639 {κ ι : Type} [Fintype κ] [Fintype ι] {n n' : ℕ} {P : Matrix (Fin n) κ ℂ}
    {P' : Matrix (Fin n') ι ℂ} {j : Matrix κ κ ℝ} {j' : Matrix ι ι ℝ} (p : w836993 P j) (p' : w836993 P' j')
    {a : Matrix ι κ ℤ} :
    a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) ↔
      ∃ T : Matrix (Fin n') (Fin n) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  rw [cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have split : ∀ {m : ℕ} (Q : Matrix (Fin m) κ ℂ), Q * j.map Complex.ofReal = Complex.I • Q → ∀ x : κ → ℂ,
        Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q x => by
      have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
          (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
        rw [w528086]
        funext i
        simp
      rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext i
      simp [mul_comm Complex.I]
    have e1 : c.map Complex.ofReal * j.map Complex.ofReal = j'.map Complex.ofReal * c.map Complex.ofReal :=
      (w454910 c j).symm.trans ((congrArg (Matrix.map · Complex.ofReal) h).trans (w454910 j' c))
    have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      rw [split (P' * c.map Complex.ofReal)
          (by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]) x,
        p.2.1 (a₂ := 0) (((split P p.1 x).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin n => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ),
      Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · have L2 : P' *ᵥ ((c * j).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [w454910, mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul, smul_mulVec]
    have w678882 : P' *ᵥ ((j' * c).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [w454910, mulVec_mulVec, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul, ← h, smul_mulVec]
    exact ((congrArg (P' *ᵥ ·) (w528086 (c * j) x)).symm.trans L2).trans
      ((congrArg (P' *ᵥ ·) (w528086 (j' * c) x)).symm.trans w678882).symm

variable {K : w870640} {A B : w807688.w589644 K} {e : w340002 →+* ℂ} {g g' : ℕ}

theorem w321975 (F : w595962.w683817 A e g) (F' : w595962.w683817 B e g') {φ : w807688.w207321 A →+ w807688.w207321 B}
    (h : w595962.w633309 φ) : ∃ T : Matrix (Fin g') (Fin g) ℂ, ∀ P z, w807688.w300491.map A e rfl P = F.exp z →
      w807688.w300491.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := w595962.w035832 (A := w321856 A) (B := w321856 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
    ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩
  exact ⟨T, fun P z p => (v790910.w588463.v249376 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

theorem w364122 [NumberField K] (F : w595962.w683817 A e g) (F' : w595962.w683817 B e g')
    {T : Matrix (Fin g') (Fin g) ℂ} (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ φ : w807688.w207321 A →+ w807688.w207321 B, w595962.w633309 φ ∧
      ∀ P z, w807688.w300491.map A e rfl P = F.exp z → w807688.w300491.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact w595962.w302840 (A := w321856 A) (B := w321856 B) (u := F.exp) (u' := F'.exp)
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩ k

theorem w869264 {F : w595962.w683817 A e g} {F' : w595962.w683817 B e g'} {φ : w807688.w207321 A →+ w807688.w207321 B}
    {T : Matrix (Fin g') (Fin g) ℂ} {a : Matrix (w595962.v589840 g') (w595962.v589840 g) ℤ}
    (hT : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, w807688.w300491.map A e rfl P = F.exp z → w807688.w300491.map B e rfl (φ P) = F'.exp (T *ᵥ z)) (P : w807688.w207321 A)
    (x : w595962.v589840 g → ℝ) (hx : w807688.w300491.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ))) :
    w807688.w300491.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  rw [k P _ hx, mulVec_mulVec, hT, ← mulVec_mulVec]
  refine congrArg (fun v => F'.exp (F'.period *ᵥ v)) ?_
  funext i
  simp [mulVec, dotProduct, Complex.ofReal_sum]

theorem w583188 [NumberField K] (F : w595962.w683817 A e g) (F' : w595962.w683817 B e g')
    {a : Matrix (w595962.v589840 g') (w595962.v589840 g) ℤ} (h : a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ)) :
    ∃ φ : w807688.w207321 A →+ w807688.w207321 B, w595962.w633309 φ ∧
      ∀ P (x : w595962.v589840 g → ℝ), w807688.w300491.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        w807688.w300491.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, hT⟩ := (w255639 F.w154870 F'.w154870).1 h
  obtain ⟨φ, p, k⟩ := w364122 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, w869264 hT k⟩

theorem w889251 (F : w595962.w683817 A e g) (F' : w595962.w683817 B e g') {φ : w807688.w207321 A →+ w807688.w207321 B}
    (h : w595962.w633309 φ) :
    ∃ a : Matrix (w595962.v589840 g') (w595962.v589840 g) ℤ, a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ) ∧
      ∀ P (x : w595962.v589840 g → ℝ), w807688.w300491.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        w807688.w300491.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, k⟩ := w321975 F F' h
  choose c hc using fun l : w595962.v589840 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (w255639 F.w154870 F'.w154870).2 ⟨T, hT⟩, w869264 hT k⟩

end w872523.P.w900565

theorem w872523.P.v957874 : w872523.w013658 := by
  unfold w872523.w013658 w872523.v973332
  intro K _ A B e g g' F F'
  exact ⟨fun a h => w900565.w583188 F F' h, fun φ h => w900565.w889251 F F' h⟩
