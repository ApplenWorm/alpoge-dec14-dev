import P.M71712
import P.M18837

noncomputable section

namespace w403962.w506519

open MvPolynomial w759676

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def w770573 {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : w440855 K R s H} {B : Type} [DecidableEq B] (𝒯 : w591980 p K Φ g B)
    (η : B → Fin m → w049458 R s m) (N : ℕ) (Q₀ : w049458 R s m) :
    ℕ → B → w049458 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      v225764 (𝒯.pos β) (η β) (𝒯.exchange β h).w608686 N
        (w770573 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : w440855 K R s H} {B : Type} [DecidableEq B] (𝒯 : w591980 p K Φ g B)
  (η : B → Fin m → w049458 R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem w987744 {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem w847278 (Q₀ : w049458 R s m) (n : ℕ) :
    w770573 p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [w770573]

omit [CharP K p] in
private theorem w434509 (Q₀ : w049458 R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    w770573 p K 𝒯 η N Q₀ (n + 1) β =
      v225764 (𝒯.pos β) (η β) (𝒯.exchange β h).w608686 N
        (w770573 p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [w770573, h]

omit [CharP K p] in
theorem w516885 (n : ℕ) (β : B) :
    ∃ L : w049458 R s m →ₗ[R] w049458 R s m, ∀ Q₀,
      w770573 p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, w847278]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).w608686 ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [w434509 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem w259458 (Q₀ : w049458 R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    w770573 p K 𝒯 η N Q₀ n β = w770573 p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [w987744 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [w770573]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [w770573]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [w434509 𝒯 η N Q₀ n h, w434509 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem w204340 (Q₀ : w049458 R s m) {β : B} (h : β ≠ 𝒯.root) :
    w770573 p K 𝒯 η N Q₀ (𝒯.depth β) β =
      v225764 (𝒯.pos β) (η β) (𝒯.exchange β h).w608686 N
      (w770573 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, w434509 𝒯 η N Q₀ r h,
    w259458 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem w823582
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (w761600 p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : w049458 R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.w281707 p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (w770573 p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [w847278, 𝒯.w075627]
  have w615373 : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with w573381
    · rw [w573381]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.w979661 β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 w573381 _ v.2.isLt).symm
  have w432643 : z.f (𝒯.exchange β hr).w094605 ^ N * z.f (𝒯.exchange β hr).w608686 ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, w376939, map_one, one_pow]
  have w332115 := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (w770573 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at w332115
  rw [w204340 𝒯 η N Q₀ hr, v225764, eval₂_mul, eval₂_C, aeval_eq_bind₁, w332115, w615373,
    𝒯.w270071 β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (w770573 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * w432643

end w403962.w506519
