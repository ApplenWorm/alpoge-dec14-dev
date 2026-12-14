import P.M79516
import P.M21189
import P.M63005
set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open Matrix w581521.w380013 w581521.w380013.w559729 PowerSeries

namespace w719490
variable {n l : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A : Type} [CommRing A] {Z : w295602 n A}
theorem w237472 (G : w161820 H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.w846479, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.v224196 • (ad H.L A Z * ad H.L A Z)
theorem w321692 (G : w161820 H μ A) (t : ad H.L A Z ^ 3 = 0) (z : w734571 H Λ Z) : w231902 H Λ (ex H Z) := by
  have s : w467740 H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (w237472 G t)), fun x => ?_⟩,
    ((w752984 (H := H) (S := Λ) Λ.zero_mem _).add s).add (w467740.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.w343292, zero_mulVec, L.w611040] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.w512220, L.w758509, L.w343292]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := w766342 G.w042391.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.v224196 • (a * (b * a) - b * (a * a))
end w719490

theorem w719490.w430093 {n l : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] (G : w161820 H μ A) (τ : A →+* B) (Z : w295602 n A) :
    (ex H Z).map τ = ex H (τ ∘ Z) := by
  have i : τ (Ring.inverse 2) = Ring.inverse 2 := left_inv_eq_right_inv (a := 2)
    (by rw [← map_ofNat τ 2, ← map_mul, G.v224196, map_one]) ((mul_comm _ _).trans (G.map τ).v224196)
  rw [ex, ex, w600122, ← i]
  ext
  simp [sq, mul_apply, one_apply, apply_ite τ]

theorem w719490.w833574 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B) (p : ℕ) :
    ∃ d : w927134 B, (d : B → B) = δ ∧ d p = 0 := ⟨δ.restrictScalars ℤ, rfl, δ.map_natCast p⟩

theorem w719490.w259627 (s : w681938) {p m : ℕ} {A R : Type} [CommRing A] [IsAddTorsionFree A] [CommRing R] (hp : p.Prime) (w042049 : 3 < p) (pd : w590302 p A)
    (g : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → w161820 s.H s.μ A) (a : w151962 s.s.N m R) (x : R →+* A)
    (Z : w295602 s.s.N A) (ok : a.v364617 p s.H s.μ ⊤) (t : ad s.H.L _ Z ^ 3 = 0) : ∃ ψ : R →+* A⟦X⟧, constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = C (x c)) ∧ w897359 s a.t a.A ψ ((p : A) • Z) ∧ ∀ ev : A⟦X⟧ →ₐ[A] A,
      ∃ Y, w568236 s.H a (Ideal.span {(p : A)}) x (ev.toRingHom.comp ψ) Y ∧ w925180 s.H s.μ (Y * ex s.H ((ev X * p) • Z)) := by
  have pd' : w590302 p (PowerSeries A) := w442963.v758983 pd
  have P := w568236.w206300 hp (by omega) pd
  have P' := w568236.w206300 hp (by omega) pd'
  have G := g _ _ pd.2 (Ideal.mem_span_singleton_self _)
  have G' := g _ _ pd'.2 (Ideal.mem_span_singleton_self _)
  have := pd'.2
  have o := w568236.w254398 ok
  obtain ⟨ε, hε⟩ := ok.w076561
  have t' : ∀ u : PowerSeries A, ad s.H.L _ (u • (C ∘ Z)) ^ 3 = 0 := fun u => by
    rw [L.w758509, smul_pow, w600122, ← RingHom.mapMatrix_apply, ← map_pow, t, map_zero, smul_zero]
  have w862646 := w719490.w237472 G' (t' ((p : A⟦X⟧) * X))
  rw [← neg_smul] at w862646
  obtain ⟨Z', ⟨w617143, w020316⟩, -⟩ := G'.w100519 P'.2.1 (IsAdicComplete.le_jacobson_bot _ P'.2.2.2.2.1) (w719490.w321692 (Λ := ⊤) G' (t' (-((p : A⟦X⟧) * X))) fun _ _ => trivial)
    (w568236.low fun i j => by
      rw [ex, add_assoc, add_sub_cancel_left, L.w758509, smul_pow, ← mul_neg, sq]
      exact dvd_add ((dvd_mul_right _ _).mul_right _) ((((dvd_mul_right _ _).mul_right _).mul_right _).mul_left _))
  obtain ⟨ψ, ⟨w457948, Y, w223984, y2⟩, -⟩ := o.w542260 hp P' G' ε hε (C.comp x) Z' w617143
  have w501625 : w925180 s.H s.μ (Y * ex s.H (((p : A⟦X⟧) * X) • (C ∘ Z))) := w304167 w020316 (by
    rw [det_mul]
    exact ((isUnit_det_of_right_inverse w862646).mul (isUnit_det_of_left_inverse (G'.w881410 (Λ := ⊤)
      (w734571.smul (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : w476069.v574918 _)}) w617143 _)))).isRegular) (by
      rwa [mul_assoc, ← mul_assoc (ex _ _), mul_eq_one_comm.1 w862646, one_mul])
  have w910061 : ∀ f : PowerSeries A →+* A, (∀ u, f (C u) = u) → w568236 s.H a (Ideal.span {(p : A)}) x (f.comp ψ) (Y.map f) ∧
      w925180 s.H s.μ (Y.map f * ex s.H ((f X * p) • Z)) := fun f h => by
    have b := w568236.w660661 f (w568236.v011502 f) w223984
    have d := w384863 w501625 f
    rw [show f.comp (C.comp x) = x from RingHom.ext fun r => h _] at b
    rw [Matrix.map_mul, w719490.w430093 G', show f ∘ _ = (f X * p) • Z from funext fun i => by simp [h, mul_comm]] at d
    exact ⟨b, d⟩
  have m0 : v974137 (Ideal.span {(p : A)}) x x := fun _ => by rw [sub_self]; exact zero_mem _
  obtain ⟨Y₀, t0, u0⟩ := o.w649965 hp P m0
  obtain rfl : Y₀ = 1 := (o.w609755 hp P m0 t0).1.1.1.mul_left_cancel ((u0 _ (o.w948337 hp P m0 t0 m0 t0)).trans (mul_one _).symm)
  obtain ⟨w747348, w583709⟩ := w910061 constantCoeff constantCoeff_C
  rw [constantCoeff_X, zero_mul, zero_smul] at w583709
  have e0 : constantCoeff.comp ψ = x := (o.w542260 hp P G ε hε x 0 fun _ h => (h rfl).elim).unique ⟨w747348.1, _, w747348, by rwa [smul_zero]⟩
    ⟨m0, 1, t0, by rw [smul_zero, one_mul, show ex s.H 0 = 1 by simp [ex, L.w611040]]; exact w801746.2 (w752984 (zero_mem _) _)⟩
  rw [e0] at w747348
  obtain ⟨d, hd, d0⟩ := w719490.w833574 (derivative (R := A)) p
  refine ⟨ψ, e0, fun c h => derivative.ext (by
      rw [derivative_C, ← hd, o.v113546 (x := ψ) (Ideal.mem_span_singleton_self _) d c]; simp [h])
    (DFunLike.congr_fun e0 c), ⟨Y, u0 _ w747348, ?_, ?_⟩, fun ev => ⟨_, w910061 ev ev.commutes⟩⟩
  · convert w501625 using 3
    funext i
    simp [mul_left_comm, mul_assoc]
  · have := o.w589231 hp P' w457948 w223984 (d := d) d0 (w568236.w560396 d)
    rw [w373940, hd, Finset.sum_eq_zero fun j _ => by rw [RingHom.comp_apply, derivative_C, zero_smul], L.w611040, mul_zero,
      add_zero] at this
    exact this

theorem w547500 (w644784 : w460388) : w651126 := fun s => by
  obtain ⟨c, c0, g⟩ := v392561 s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨w042049, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact w719490.w259627 e.tow681938 e.v.hp.1 w042049 (w644784.2 p e).2.2.1 g
end w581521.w438664
