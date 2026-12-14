import P.M78491
import P.M76026
set_option autoImplicit false

namespace w675311.F.w966260
open MvPolynomial
variable {N : ℕ} {E : Type} [Field E] {I : Ideal (v288669 N E)}
attribute [local instance] gradedAlgebra

theorem hom : (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ↔ I.IsHomogeneous (homogeneousSubmodule (Fin N) E) :=
  ⟨fun h m f q => (decomposition.decompose'_apply f m).symm.subst (motive := (· ∈ I)) (h f q m),
    fun h f q m => (decomposition.decompose'_apply f m).subst (motive := (· ∈ I)) (h m q)⟩

theorem v489398 [Infinite E] (hS : ∀ f, (∀ l, X l * f ∈ I) → f ∈ I) : ∃ l : v288669 N E, l.IsHomogeneous 1 ∧ ∀ f, l * f ∈ I → f ∈ I := by
  classical
  have fin : Finite (associatedPrimes (v288669 N E) (v288669 N E ⧸ I)) := associatedPrimes.finite _ _
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun P : associatedPrimes (v288669 N E) (v288669 N E ⧸ I) =>
    (P.1.restrictScalars E).comap (homogeneousSubmodule (Fin N) E 1).subtype) fun P h => by
      obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.1 P.2
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hf : f ∈ I := hS f fun l => by
        have h1 : X l ∈ P.1 := Submodule.eq_top_iff'.1 h ⟨X l, isHomogeneous_X E l⟩
        rw [hx, Submodule.mem_colon_singleton] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.1 h1
      refine hp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      rw [hx, Submodule.mem_colon_singleton, Ideal.Quotient.eq_zero_iff_mem.2 hf]
      simp
  refine ⟨l, l.2, fun f hf => by_contra fun h => ?_⟩
  obtain ⟨P, hP, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (v288669 N E) (Ideal.Quotient.mk I f) (mt Ideal.Quotient.eq_zero_iff_mem.1 h)
  exact hl ⟨P, hP⟩ (le (Submodule.mem_colon_singleton.2 (Ideal.Quotient.eq_zero_iff_mem.2 hf)))

theorem v122109 [Infinite E] (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) :
    ∃ (l : v288669 N E) (e : ℕ), l.IsHomogeneous 1 ∧ ∀ k ≥ e, ∀ f : v288669 N E, f.IsHomogeneous k → l * f ∈ I → f ∈ I := by
  obtain ⟨e, he⟩ := w570399.w865349 (S := v609327 I) (fun _ h => h) h
  obtain ⟨l, l1, hl⟩ := v489398 (I := v609327 I) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, l1, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩

theorem v467638 [Infinite E] (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∃ e, w837952 e I := by
  obtain ⟨l, e, l1, a⟩ := v122109 h
  obtain ⟨l', e', w079641, b⟩ := v122109 (hom.2 ((hom.1 h).sup (Ideal.homogeneous_span _ {l} fun x m => ⟨1, m ▸ l1⟩)))
  exact ⟨max e e', w813879 N _ E I l l' l1 w079641 h fun k hk f hf => ⟨a k (le_of_max_le_left hk) f hf, b k (le_of_max_le_right hk) f hf⟩⟩

theorem all (fb : w962625) (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∃ e, w837952 e I := by
  classical
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists _ I).1 (hom.1 h)
  obtain ⟨e₀, r⟩ := v467638 (I := I.map (map (algebraMap E (AlgebraicClosure E)))) (hom.2 (by
    rw [hS, Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨x, m, q⟩, -, rfl⟩, rfl⟩
    exact ⟨m, IsHomogeneous.map q _⟩))
  obtain ⟨w747348, w583709, -⟩ := fb N E (AlgebraicClosure E) I
  have up : ∀ f, v795985 I f → v795985 (I.map (map (algebraMap E (AlgebraicClosure E)))) (map (algebraMap E _) f) := fun f q =>
    w583709.ge (Ideal.mem_map_of_mem _ (I := v609327 I) q)
  refine ⟨e₀, fun k hk => ⟨fun f a q => w747348.le ((r k hk).1 _ (a.map _) (up f q)), fun e g a q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := (r k hk).2 e (fun l => map (algebraMap E _) (g l)) (fun l => (a l).map _) fun l l' => by simpa using up _ (q l l')
  obtain ⟨π, p⟩ := (Algebra.linearMap E (AlgebraicClosure E)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E _).injective)
  obtain ⟨u, u1, w780697⟩ := (fb N E (AlgebraicClosure E) (v609327 I)).2.2 (Fin 2) _ (fun l => ![g l, -X l ^ e]) ![map (algebraMap E _) 1, f] π fun l => by
    simpa [sub_eq_add_neg] using w583709.le (f2 l)
  have u0 : u 0 = 1 := MvPolynomial.ext _ _ fun α => (u1 0 α).trans ((congrArg π (coeff_map _ _ α)).trans (LinearMap.congr_fun p _))
  refine ⟨u 1, fun α n => f1 fun z => n ((u1 1 α).trans ((congrArg π z).trans π.map_zero)), fun l => ?_⟩
  have := w780697 l
  rw [Fin.sum_univ_two, u0, mul_one] at this
  rw [sub_eq_add_neg, ← neg_mul]
  exact this

end w675311.F.w966260
