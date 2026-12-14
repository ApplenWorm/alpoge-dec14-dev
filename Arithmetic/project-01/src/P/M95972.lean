import P.M83250
import P.M49118
import P.M07928
set_option autoImplicit false

noncomputable section
namespace w249175.P
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Additive

theorem w033409.v957874 {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ w632472 A e} (h : w062698 A Ω j)
    {φ : v790910.w207321 A →+ v790910.w207321 A} (hφ : v790910.w921563 φ) : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a a' P, w443008 Ω a' = N *ᵥ w443008 Ω a →
      j a = v790910.w300491.map A e rfl P → j a' = v790910.w300491.map A e rfl (φ P) := by
  obtain ⟨rfl, -, -, U, t, u, N, x, n0, hj⟩ := h
  obtain ⟨T, hT⟩ := w595962.w035832 hφ x x
  refine ⟨N⁻¹ * T * N, fun a a' P ha hP => ?_⟩
  have e1 : N *ᵥ w443008 Ω a' = T *ᵥ (N *ᵥ w443008 Ω a) := by
    rw [ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit n0), Matrix.one_mul]
  rw [hj, e1, ← hT, ← hj, hP]
  exact v790910.w588463.v249376 hφ rfl rfl P

theorem w033409.w497304 {K : w870640} (A : w589644 K) {R R' : Type} [Field R] [Field R'] {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : v790910.w300491 A i) (f : A.X ⟶ A.X) : (v790910.w300491.map A ψ h P).hom ≫ f = (v790910.w300491.map A ψ h (ofMul (P.hom ≫ f))).hom :=
  Category.assoc (v790910.w985940 ψ h) P.hom f

theorem w033409.v784864 {K : w870640} {A : w589644 K} (f : A.X ⟶ A.X) (φ : v790910.w207321 A →+ v790910.w207321 A) (h : ∀ P, (φ P).v207258 = P.v207258 ≫ f.left) : v790910.w921563 φ :=
  ⟨pullback.fst _ _ ≫ f.left, ((Category.assoc _ _ _).trans (congrArg _ (Over.w f))).trans pullback.condition,
    fun P s q _ => (h P).trans ((congrArg (· ≫ f.left) q.symm).trans (Category.assoc _ _ _))⟩

theorem w051849 : w249175.w826379 := by
  intro K _ A m c s f hf
  have add : ∀ P P' : w207321 A, push f (P + P') = push f P + push f P' := fun P P' => MonObj.mul_comp (M := A.toOver) (N := A.toOver) P.hom P'.hom f
  refine ⟨add, fun γ P => w033409.w497304 (w691979 A) (γ.1 : w340002 →+* w340002) (RingHom.ext fun z => γ.2 z z.2) P f,
    fun P => (w033409.w497304 (w691979 A) (i := RingHom.id K) (algebraMap K w340002) (RingHom.comp_id _) P f).symm, ?_⟩
  obtain ⟨N, hN⟩ := w033409.v957874 s.emb.tr (w033409.v784864 (A := w691979 A) f (AddMonoidHom.mk' (push f) add) fun _ => rfl)
  have on : ∀ z, ∃ a, w443008 s.X.Ω a = z := fun z => by
    obtain ⟨a, b, h⟩ := w033409.w069986 s.X.Ω s.emb.tr.sg.2 z
    exact ⟨(a, b), h⟩
  refine ⟨N, fun z P h => ?_⟩
  obtain ⟨a, rfl⟩ := on z
  obtain ⟨a', h'⟩ := on (N *ᵥ w443008 s.X.Ω a)
  rw [← h']
  exact (s.emb.w779923.2 a' _).2 (hN a a' P h' ((s.emb.w779923.2 a P).1 h))
end w249175.P
