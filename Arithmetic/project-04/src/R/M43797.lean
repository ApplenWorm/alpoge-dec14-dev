import Mathlib
import R.M68617
import R.M69369
import R.M86516
import R.M67315
import R.M97060
import R.M91027
import R.M19502
import R.M59561
import R.M17238

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w270353 {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem w910880 (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (w498641 m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => w677404 m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [w891421] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (w246968 m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ w214820
    exact (w677404 m ({a} : Finset (Fin m))).injective w214820
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := w695951 m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, w772701 m S a hb2 ht, ht⟩

namespace w526329

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem w766484 (C : w526329 p τ I c) :
    C.w345594.w065798.comap C.w345594.w065798.subschemeι = ⊥ :=
  w270353 C.w345594.w065798

theorem w577034 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.w778591 =
      (Scheme.Hom.ker C.w023789).comap C.w345594.w065798.subschemeι := by
  have h := Scheme.Hom.ker_comp C.w778591 C.w345594.w065798.subschemeι
  rw [C.w672936] at h
  rw [h, w711317]

theorem w758617 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    w626325 (C.w345594.w065798.subschemeι ≫ C.proj ≫ p) C.w778591
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    w302673.w308291.w531592 C.w345594 (C.w023789.base x)
  have w775804 : C.w023789.base x ∈ C.w345594.w615074 i := by
    rw [← hy]
    exact Set.mem_range_self y
  have w986301 : C.w345594.w463622.base (C.w023789.base x) ∈ C.w345594.w187987 i := by
    rw [← hy]
    exact w302673.w308291.w716700 C.w345594 i y
  have h1 : τ.base (C.w762513.base x)
      = C.w345594.w463622.base (C.w023789.base x) := by
    have h0 : C.w762513 ≫ τ = C.w023789 ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.w245282 ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, w965006⟩ | ⟨n, ch, S, j, hcard, w839087, w441061, hloc⟩
  · exfalso
    refine w965006 (C.w762513.base x) ?_
    rw [h1]
    exact w986301
  · have w581553 : IsAffineOpen (C.w345594.w615074 i) :=
      w302673.w308291.w157209 C.w345594 i (C.w949835 i)
    have w876289 : Scheme.Hom.ker C.w023789
        = (Scheme.Hom.ker τ).comap C.w345594.w463622 := C.w765844
    have hH : w360251 C.w345594.w065798 (C.w345594.w615074 i) =
        (C.w345594.w286156 i ch).w230504 {j} := by
      rw [w302673.w308291.w521422 C.w345594 i,
        w302673.w308291.w934427 C.w345594 i ch {j}, hloc]
    have h2 := w302673.w308291.w175619
      C.w345594 i (Scheme.Hom.ker τ)
    have h3 := w302673.w308291.w934427 C.w345594 i ch S
    have w512847 : w360251 (Scheme.Hom.ker C.w023789) (C.w345594.w615074 i) =
        (C.w345594.w286156 i ch).w230504 S := by
      rw [w876289, h3]
      exact h2.trans (by rw [w441061])
    have hb : C.w345594.w065798.subschemeι.base (C.w778591.base x)
        = C.w023789.base x := by
      have h4 := congrArg (fun f : C.w245282 ⟶ C.w345594.v333875 => f.base x)
        C.w672936
      simpa using h4
    refine ⟨C.w345594.w065798.subschemeι ⁻¹ᵁ C.w345594.w615074 i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.w345594.w286156 i ch).w417310 w581553 C.w345594.w065798 {j} hH,
      w498641 n S j, ?_, ?_⟩
    · show C.w345594.w065798.subschemeι.base (C.w778591.base x) ∈
        C.w345594.w615074 i
      rw [hb]
      exact w775804
    · rw [w910880 n S j w839087, hcard]
    · rw [C.w577034]
      exact w589519 (C.w345594.w286156 i ch)
        w581553 (Scheme.Hom.ker C.w023789) C.w345594.w065798 S j w512847 hH

theorem w449906 (C : w526329 p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.w778591 := by
  have w876289 : Scheme.Hom.ker C.w023789
      = (Scheme.Hom.ker τ).comap C.w345594.w463622 := C.w765844
  have w036682 : Scheme.Hom.ker C.w023789 = C.w345594.w065798 := by
    rw [w876289]
    refine w302673.w308291.w476081 C.w345594 (fun i => ?_)
    have e1 : C.w345594.w065798.comap (C.w345594.w415246 i)
        = C.w345594.w083489 i :=
      w302673.w308291.w473708 C.w345594 i
    have e2 : ((Scheme.Hom.ker τ).comap C.w345594.w463622).comap
          (C.w345594.w415246 i)
        = w360251 (Scheme.Hom.ker τ) (C.w345594.w187987 i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        w302673.w308291.w556927 C.w345594 i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, w965006⟩ | ⟨n, ch, S, j, hcard, w839087, w441061, hloc⟩
    · rw [hloc]
      exact w274199 τ (C.w345594.w187987 i) w965006
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at w839087
        rw [w839087]
      rw [w441061, hloc, hS]
  have w638540 : Scheme.Hom.ker C.w778591 = ⊥ := by
    rw [C.w577034, w036682, C.w766484]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr w638540

end w526329

end w947660

end
