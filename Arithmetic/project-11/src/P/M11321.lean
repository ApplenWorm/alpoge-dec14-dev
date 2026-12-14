import P.M91043
import P.M26491

noncomputable section
namespace w403962.w820376.v621234
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w047766
open v349639

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B)

theorem w895456 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : w957938.w320435 𝓜 c T Θ v) :
    w957938.w320435 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, w002467
      (fun g => f (c g)) (fun i => f (T i)) P = f (w002467 c T P) := fun P => by
    rw [w002467, w002467, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, w678977
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (w678977 c T Θ a) :=
      fun a => by
    rw [w678977, w678977, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem w843271 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : w215010 I c) : w215010 I
        fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem w717205 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : v129527 K dep) :
    ev K dep (w317477 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (w317477 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [w695311, w711854.w995281 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem w850502 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : w300491 p ι S)
    (Q : v129527 K dep) : ev K dep (w300491.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (w968919 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def w363190 : Ideal (v129527 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ v957260 p 1 J})

abbrev w343906 : Type := v129527 S (fun _ : Fin s => n) ⧸ w363190 p S s n t

def w511317 : w300491 p (Fin s) (w343906 p S s n t) := w300491.map (Ideal.Quotient.mk _) (w317477 p _ S)

def w584929 : WittVector p S →+* WittVector p (w343906 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem w970789 {K : Type} [CommRing K] [Algebra K S] (Q : v129527 K fun _ : Fin s => n) :
    ev K _ (w511317 p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← w717205 p]
  exact (w968919 (Ideal.Quotient.mkₐ K (w363190 p S s n t)) (w317477 p _ S) Q).symm

omit [Fact p.Prime] in
theorem v642294 (x : S) : Ideal.Quotient.mk (w363190 p S s n t) (C x) =
    algebraMap S (w343906 p S s n t) x := rfl

theorem w485408 {P P' : v129527 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (w363190 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : v174850 fun _ : Fin s => n}
    (w513829 : v957260 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, w363190, mem_ideal_span_monomial_image] at h
  by_contra w713276
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 w713276)
  have : v957260 p 1 J' ≤ v957260 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, w763942]
    exact le_add_of_nonneg_right (w073840 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ v957260 p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : w487073.w241067 Φ B s)

def w834502 {A : Type} [CommRing A] [Algebra K A]
    (ρ : w300491 p Φ (v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : w300491 p Φ A) (ε : w300491 p (Fin s) A) : w300491 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : v973332 (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end w047766

end w403962.w820376.v621234
