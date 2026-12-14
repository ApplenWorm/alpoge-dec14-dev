module
public import P.M72428

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355.w304926
open w439130.w966260.Core MvPolynomial

section
variable {K S ι : Type} [CommRing K] [CommRing S] {Γ : Subring (K × S)}

theorem w915665 (h : w313858 Γ) {a : K} {c c' : S} (h₁ : (a, c) ∈ Γ) (h₂ : (a, c') ∈ Γ) : c = c' :=
  sub_eq_zero.1 (h _ (by simpa using Γ.sub_mem h₁ h₂))

theorem w409726 {x : ι → K} {y : ι → S} (h : ∀ i, (x i, y i) ∈ Γ) (P : MvPolynomial ι ℤ) :
    (aeval x P, aeval y P) ∈ Γ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast, map_intCast, map_intCast]
    exact intCast_mem Γ a
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Γ.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact Γ.mul_mem hP (h i)

theorem w591109 {A : Type} [CommRing A] (e : A →+* K) (he : Function.Injective e) (ρ : A →+* S) :
    ∃ Γ : Subring (K × S), w313858 Γ ∧ ∀ a, (e a, ρ a) ∈ Γ := by
  refine ⟨(e.prod ρ).range, ?_, fun a => ⟨a, rfl⟩⟩
  rintro c ⟨a, ha⟩
  obtain rfl : a = 0 := he ((congrArg Prod.fst ha).trans (map_zero e).symm)
  exact (congrArg Prod.snd ha).symm.trans (map_zero ρ)

theorem w872022 (T : ι → S) :
    (w294026 Empty.elim T).comp (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom = (aeval T).toRingHom :=
  MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by simp [w294026]

theorem w302548 (T : ι → S) (P : MvPolynomial ι ℤ) : w294026 Empty.elim T (rename .inr P) = aeval T P :=
  DFunLike.congr_fun (w872022 T) P

theorem w879174 (T : ι → S) (Θ : S) (q : Polynomial (MvPolynomial ι ℤ)) :
    w634623 Empty.elim T Θ (q.map (rename .inr).toRingHom) = q.eval₂ (aeval T).toRingHom Θ := by
  rw [w634623, Polynomial.eval₂_map, w872022]
end

theorem w836630 {X b s : ℕ} {Φ : Type} {Θ : w658516 s} {f : Φ → w947883 Θ}
    (R : v540362 X b Θ f) {S : Type} [CommRing S] {T : Fin s → S} {ϑ : S} {v : Φ → S}
    (h₁ : IsUnit (aeval T R.dl)) (h₂ : (minpoly (w222586 s) Θ).eval₂ (aeval T).toRingHom ϑ = 0)
    (h₃ : ∀ φ, aeval T R.dl * v φ = (R.el φ).eval₂ (aeval T).toRingHom ϑ) :
    ∃ Γ : Subring (w947883 Θ × S), w313858 Γ ∧ (∀ i, (w577011 _ i, T i) ∈ Γ) ∧ ∀ φ, (f φ, v φ) ∈ Γ := by
  obtain ⟨-, -, ρ, hT, w573381⟩ := R.spec S T ϑ v h₁ h₂ h₃
  obtain ⟨Γ, h, hΓ⟩ := @w591109 _ _ _ _ R.A R.ring R.ι R.inj ρ
  exact ⟨Γ, h, fun i => R.lift.1 i ▸ hT i ▸ hΓ _, fun φ => R.lift.2 φ ▸ w573381 φ ▸ hΓ _⟩

end w439130.w966260.w930355.w304926
