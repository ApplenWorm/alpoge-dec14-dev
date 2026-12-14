import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M16361
import P.M15157
import P.M37638
import P.M69450
import P.M34617
import P.M68081

namespace w357067.w409063

open w309431
open w217432 v790910 Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem w462507 {K : w870640} {A : w589644 K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : w300491 A i) :
    w300491.map A ψ' h' (w300491.map A ψ h P) = w300491.map A χ h'' P := by
  subst w
  apply w300491.ext
  show CategoryTheory.CategoryStruct.comp (w756521 ψ')
    (CategoryTheory.CategoryStruct.comp (w756521 ψ) P.v207258) = _
  rw [← CategoryTheory.Category.assoc, v739701.w463656]
  rfl

variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits w412742 w041941 TensorProduct w505485
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem w783021 {F : w870640} {B : w589644 F} {φ : v790910.w207321 A →+ v790910.w207321 B} (h : w921563 φ) (a : w289150 A) (b : w289150 B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) w340002, ∀ (e : w340002 →+* ℂ) σ σ' (p : e.comp (algebraMap K w340002) = σ)
      (p' : e.comp (algebraMap F w340002) = σ') (u : _ →+ w300491 A σ) (v : _ →+ w300491 B σ'), w236420 a.t u → w236420 b.t v →
        ∀ z, w588463.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := w219878 A
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, w407711⟩ := a.exp (e₀.comp (algebraMap K w340002))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F w340002))
  obtain ⟨c, hc⟩ := C.v511422 (C.v490969.1 (u₀.map_zero ▸ w407711.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] w340002)) ⟶ w588463.w199037 A := pullback.lift
    (v657442 (includeLeft (R := K) (S := K) (B := w340002)).toRingHom ≫ w384715 C.θ)
    (v657442 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show w384715 C.θ ≫ A.X.hom = v657442 (algebraMap K C.S) from Over.w C.θ,
        ← w795110, ← w795110]
      exact congrArg v657442 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : w340002 →+* Ω) (P : w300491 A (e.comp (algebraMap K w340002)))
      (w : C.S ⊗[K] w340002 →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.v207258 = v657442 z ≫ w384715 C.θ → (w588463.ext h e rfl rfl P).v207258 = v657442 w ≫ j ≫ w588463.v207258 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ w588463.v207258 h) (pullback.hom_ext ?_ ?_)
    · rw [w588463.w042697, Category.assoc, pullback.lift_fst, ← Category.assoc, ← w795110, h3]
      exact congrArg (v657442 · ≫ _) (RingHom.ext h1).symm
    · rw [w588463.w270225, Category.assoc, pullback.lift_snd, ← w795110]
      exact congrArg v657442 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (v657442 (productMap ((Algebra.ofId K w340002).comp C.o) (AlgHom.id K w340002)).toRingHom ≫
      j ≫ w588463.v207258 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id w340002) 0 _ ((Algebra.ofId K w340002).comp C.o).toRingHom (by simp) (by simp)
      (congrArg w384715 C.v433296), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (w300491.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (v657442 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    v851782 (w603148 C.o fun a => w764152 (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K w340002), ?_⟩
  rintro e _ _ rfl rfl u v hu w573381 z
  obtain ⟨L, M, l1, w079641, w166225⟩ := hc _ _ u (w042382 hu)
  obtain rfl := hu.deriv.unique w079641
  obtain ⟨-, c2⟩ := w841299 w166225
  obtain ⟨Z, z0, w617143, w020316, w209388⟩ := C.w500023 (w042382 hu)
  obtain ⟨Y, w223984, y2⟩ : ∃ Y : _ → C.S ⊗[K] w340002 →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K w340002)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, w617143 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have w501625 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← w223984, ← y2 x, ← map_mul]
    simp
  have w822701 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [w501625] using (w020316 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have w253539 : Y 0 = e.comp (productMap ((Algebra.ofId K w340002).comp C.o) (AlgHom.id K w340002)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [w501625, z0]
      | add a b h k => simp only [map_add, h, k]
  have w372155 : ∀ᶠ x in 𝓝 0, (((w588463.ext h e rfl rfl).comp u) x).v207258 = v657442 (Y x) ≫ j ≫ w588463.v207258 h :=
    w209388.mono fun x hx => key e _ _ _ (w223984 x) (y2 x) hx
  have hw : w750543 ((w588463.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨w456038, w475049⟩ := w528248 _ w822701 (w372155.self_of_nhds ▸ hs) s
    exact ⟨(w456038.and w372155).mono fun x hx => hx.2 ▸ hx.1,
      w475049.congr_of_eventuallyEq (w372155.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.w499379 _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact w573381.mem)).2.hasFDerivAt
  refine ((w505485.v044035 w573381).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (w209388.mono fun x hx => by simp only [hx, C.w395293])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (w372155.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y w253539 y2 w822701, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, w223984, ← k, w862183.t]

theorem w325211 {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : w536585.w946834 u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end w357067.w409063
