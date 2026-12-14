import Mathlib
import R.M25534
import R.M66304
import R.M53536
import R.M28711
import R.M68617
import R.M33954
import R.M86799
import R.M97060
import R.M33473
import R.M97966
import R.M29553
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w454549 {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : closure C = C :=
  hmax (closure C) hC.closure (hS.closure_subset_iff.mpr hCS) subset_closure

theorem w232211 {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : IsClosed C := by
  have h1 : IsIrreducible (closure C) := hC.closure
  have h2 : closure C ⊆ S := hS.closure_subset_iff.mpr hCS
  have h3 : C ⊆ closure C := subset_closure
  have h : closure C = C := hmax (closure C) h1 h2 h3
  exact closure_eq_iff_isClosed.mp h

theorem w095363 {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : ∃ ξ : X, closure ({ξ} : Set X) = C := by
  have w646953 : IsClosed C := w232211 hC hCS hmax hS
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC w646953
  exact ⟨ξ, hξ⟩

theorem w295886 {X : Scheme.{u}} {C S : Set X}
    (_hC : IsIrreducible C) (w866926 : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) {ξ w005195 : X} (hξ : closure ({ξ} : Set X) = C) (w474137 : w005195 ∈ S)
    (hspec : ξ ∈ closure ({w005195} : Set X)) : w005195 = ξ := by
  have hirr : IsIrreducible (closure ({w005195} : Set X)) :=
    (isIrreducible_singleton (x := w005195)).closure
  have hsub : closure ({w005195} : Set X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr w474137)
  have w535141 : C ⊆ closure ({w005195} : Set X) := by
    rw [← hξ]
    exact closure_minimal (Set.singleton_subset_iff.mpr hspec) isClosed_closure
  have heq : closure ({w005195} : Set X) = C := hmax _ hirr hsub w535141
  have w005232 : closure ({w005195} : Set X) = closure ({ξ} : Set X) := by rw [heq, hξ]
  exact (inseparable_iff_closure_eq.mpr w005232).eq

def w762553 {T : Type*} (f : T →₀ ℕ) : ℕ := f.sum fun _ n => n

theorem w570524 {T : Type*} : w762553 (0 : T →₀ ℕ) = 0 := by
  simp [w762553]

theorem w991241 {T : Type*} (f g : T →₀ ℕ) : w762553 (f + g) = w762553 f + w762553 g := by
  show (f + g).sum (fun _ n => n) = f.sum (fun _ n => n) + g.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem w891556 {T : Type*} [DecidableEq T] (t : T) (n : ℕ) :
    w762553 (Finsupp.single t n) = n := by
  show (Finsupp.single t n).sum (fun _ m => m) = n
  exact Finsupp.sum_single_index rfl

def w880880 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f : T →₀ ℕ) : A :=
  f.prod fun t n => x t ^ n

theorem w510260 {A : Type*} [CommRing A] {T : Type*} (x : T → A) :
    w880880 x (0 : T →₀ ℕ) = 1 := by
  simp [w880880]

theorem w571053 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f g : T →₀ ℕ) :
    w880880 x (f + g) = w880880 x f * w880880 x g := by
  show (f + g).prod (fun t n => x t ^ n)
      = f.prod (fun t n => x t ^ n) * g.prod (fun t n => x t ^ n)
  exact Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b₁ b₂ => pow_add (x a) b₁ b₂)

theorem w938067 {A : Type*} [CommRing A] {T : Type*} [DecidableEq T] (x : T → A)
    (t : T) (n : ℕ) : w880880 x (Finsupp.single t n) = x t ^ n := by
  show (Finsupp.single t n).prod (fun t m => x t ^ m) = x t ^ n
  exact Finsupp.prod_single_index (pow_zero (x t))

theorem w709783 {A B : Type*} [CommRing A] [CommRing B] {T : Type*} (φ : A →+* B)
    (x : T → A) (f : T →₀ ℕ) : φ (w880880 x f) = w880880 (fun t => φ (x t)) f := by
  classical
  simp [w880880, Finsupp.prod, map_prod, map_pow]

private theorem w965731 {A : Type*} [CommRing A] {T : Type*}
    (x : T → A) (I : Ideal A) (hx : ∀ t : T, x t ∈ I) (g : T → ℕ) (s : Finset T) :
    (∏ t ∈ s, x t ^ g t) ∈ I ^ (∑ t ∈ s, g t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx a) (g a)) ih

theorem w927618 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (I : Ideal A)
    (hx : ∀ t : T, x t ∈ I) (f : T →₀ ℕ) : w880880 x f ∈ I ^ w762553 f := by
  have h1 : w880880 x f = ∏ t ∈ f.support, x t ^ f t := rfl
  have h2 : w762553 f = ∑ t ∈ f.support, f t := rfl
  rw [h1, h2]
  exact w965731 x I hx (fun t => f t) f.support

def w856757 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) : A :=
  x s ^ (c - w762553 f) * w880880 (fun t : ↥(S.erase s) => x t.1) f

private theorem w342112 {A B : Type*} [CommRing A] [CommRing B]
    {T : Type*} (φ : A →+* B) (u : T → A) (v : T → B) (b : B)
    (h : ∀ t : T, φ (u t) = v t * b) (f : T →₀ ℕ) :
    φ (w880880 u f) = w880880 v f * b ^ w762553 f := by
  classical
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp only [w510260, w570524, pow_zero, mul_one, map_one]
  · intro p q hp hq
    simp only [w571053, w991241, map_mul, hp, hq, pow_add]
    ring
  · intro t n
    simp only [w938067, w891556, map_pow, h, mul_pow]

theorem w058668 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m)
    (w398641 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : w762553 f ≤ c) :
    φ (w856757 x S s c f) =
      y s ^ c * w880880 (fun t : ↥(S.erase s) => y t.1) f := by
  have w990265 : ∀ t : ↥(S.erase s), φ (x t.1) = y t.1 * y s := by
    intro t
    obtain ⟨w082701, htS⟩ := Finset.mem_erase.mp t.2
    exact hφ t.1 htS w082701
  have w295639 : w856757 x S s c f
      = x s ^ (c - w762553 f) * w880880 (fun t : ↥(S.erase s) => x t.1) f := rfl
  have key := w342112 φ (fun t : ↥(S.erase s) => x t.1)
      (fun t : ↥(S.erase s) => y t.1) (y s) w990265 f
  rw [w295639, map_mul, map_pow, w398641, key]
  have hc : y s ^ c = y s ^ (c - w762553 f) * y s ^ w762553 f := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  rw [hc]
  ring

def w883188 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) : Ideal A :=
  Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, w762553 f ≤ c ∧ a = w856757 x S s c f}

private theorem w407679 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) :
    w883188 x S s c =
      Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, w762553 f ≤ c ∧
        a = w856757 x S s c f} := rfl

private theorem w645288 {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ)
    (hf : w762553 f ≤ c) :
    w856757 x S s c f ∈ w883188 x S s c := by
  rw [w407679 x S s c]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

private theorem w033488 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : w762553 f ≤ c) :
    w856757 x S s c f * x s ∈ w883188 x S s (c + 1) := by
  have h1 : c + 1 - w762553 f = (c - w762553 f) + 1 := by omega
  have h2 : w856757 x S s c f * x s = w856757 x S s (c + 1) f := by
    simp only [w856757, h1, pow_succ]
    ring
  rw [h2]
  exact w645288 x S s (c + 1) f (hf.trans (Nat.le_succ c))

private theorem w701241 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : w762553 f ≤ c)
    (t : ↥(S.erase s)) :
    w856757 x S s c f * x t.1 ∈ w883188 x S s (c + 1) := by
  have w795580 : w762553 (f + Finsupp.single t 1) = w762553 f + 1 := by
    rw [w991241, w891556]
  have h3 : c + 1 - (w762553 f + 1) = c - w762553 f := by omega
  have h2 : w856757 x S s c f * x t.1
      = w856757 x S s (c + 1) (f + Finsupp.single t 1) := by
    simp only [w856757, w795580, h3, w571053, w938067, pow_one]
    ring
  rw [h2]
  refine w645288 x S s (c + 1) (f + Finsupp.single t 1) ?_
  rw [w795580]
  omega

private theorem w466979 {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (i : Fin m) (hi : i ∈ S) (r : A)
    (hr : r ∈ w883188 x S s c) :
    r * x i ∈ w883188 x S s (c + 1) := by
  have key : w883188 x S s c ≤
      Submodule.comap (LinearMap.mulRight A (x i)) (w883188 x S s (c + 1)) := by
    rw [w407679 x S s c]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨f, hf, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    by_cases his : i = s
    · have hx : w856757 x S s c f * x i = w856757 x S s c f * x s := by rw [his]
      rw [hx]
      exact w033488 x S s c f hf
    · exact w701241 x S s c f hf ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩
  have h := key hr
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  exact h

private theorem w922700 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (r : A) (hr : r ∈ w883188 x S s c)
    (y : A) (hy : y ∈ Ideal.span (x '' (S : Set (Fin m)))) :
    r * y ∈ w883188 x S s (c + 1) := by
  have key : Ideal.span (x '' (S : Set (Fin m))) ≤
      Submodule.comap (LinearMap.mulRight A r) (w883188 x S s (c + 1)) := by
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    rw [mul_comm (x i) r]
    exact w466979 x S s c i (Finset.mem_coe.mp hi) r hr
  have h := key hy
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  rw [mul_comm r y]
  exact h

theorem w615785 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (_hs : s ∈ S) (c : ℕ) :
    Ideal.span (x '' (S : Set (Fin m))) ^ c ≤ w883188 x S s c := by
  induction c with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      have h0 : (1 : A) = w856757 x S s 0 0 := by
        simp [w856757, w570524, w510260]
      rw [h0]
      exact w645288 x S s 0 0 w570524.le
  | succ c ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro r hr y hy
      exact w922700 x S s c r (ih hr) y hy

private theorem w228730 {R : Type*} [CommRing R] (P : Ideal R)
    (σ : Type*) :
    Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
  rw [MvPolynomial.ker_map, Ideal.mk_ker]

theorem w899829 {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (σ : Type*) :
    (Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P).IsPrime := by
  have hdom : IsDomain (R ⧸ P) := inferInstance
  have w133394 : IsDomain (MvPolynomial σ (R ⧸ P)) := inferInstance
  rw [w228730 P σ]
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro hmem
    have h1 : (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) 1 = 0 := RingHom.mem_ker.mp hmem
    rw [map_one] at h1
    have h2 := congrArg (fun f : MvPolynomial σ (R ⧸ P) => MvPolynomial.constantCoeff f) h1
    simp only [map_one, map_zero] at h2
    exact one_ne_zero h2
  · intro x y hxy
    rw [RingHom.mem_ker, map_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl (RingHom.mem_ker.mpr h)
    · exact Or.inr (RingHom.mem_ker.mpr h)

private theorem w435816 {R : Type*} [CommRing R] {σ : Type*}
    (w728383 : Ideal (MvPolynomial σ R)) [w728383.IsPrime]
    (w159613 : ∀ K : Ideal (MvPolynomial σ R), K.IsPrime → K ≤ w728383 → w728383 ≤ K)
    {p : MvPolynomial σ R} (hp : p ∈ w728383) (d : σ →₀ ℕ) :
    MvPolynomial.C (p.coeff d) ∈ w728383 := by
  have hq : (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) w728383).IsPrime :=
    Ideal.comap_isPrime (MvPolynomial.C : R →+* MvPolynomial σ R) w728383
  have hle : Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R)
      (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) w728383) ≤ w728383 :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have w112245 := w159613 _
    (w899829 (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) w728383) σ) hle
  exact Ideal.mem_comap.mp ((MvPolynomial.mem_map_C_iff.mp (w112245 hp)) d)

private theorem w274868 {R : Type*} [CommRing R] {σ : Type*}
    (f : σ →₀ ℕ) (r : R) :
    MvPolynomial.C r * w880880 (fun t : σ => (MvPolynomial.X t : MvPolynomial σ R)) f
      = MvPolynomial.monomial f r :=
  MvPolynomial.monomial_eq.symm

theorem w111976 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {m : ℕ} (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S)
    (w398641 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (hy : y s ∈ nonZeroDivisors B)
    (e : (B ⧸ Ideal.span {y s}) ≃+*
      MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
    (heC : ∀ a : A, e (Ideal.Quotient.mk (Ideal.span {y s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a))
    (heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {y s}) (y t.1)) = MvPolynomial.X t)
    (P : Ideal B) [P.IsPrime] (w883883 : y s ∈ P)
    (w083501 : ∀ Q : Ideal B, Q.IsPrime → Q ≤ P → y s ∈ Q → P ≤ Q)
    (c : ℕ) (J : Ideal A) (w513829 : J ≤ Ideal.span (x '' (S : Set (Fin m))) ^ c)
    (J' : Ideal B) (w322790 : J' ≤ P)
    (w428092 : Ideal.map φ J ≤ Ideal.span {y s ^ c} * J') :
    J ≤ Ideal.comap φ P ^ (c + 1) := by
  classical
  obtain ⟨Ψ, w459201, hΨ⟩ :
      ∃ Ψ : B →+* MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))),
        Function.Surjective Ψ ∧
          ∀ b : B, Ψ b = e (Ideal.Quotient.mk (Ideal.span {y s}) b) := by
    refine ⟨e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {y s})), ?_, ?_⟩
    · intro q
      obtain ⟨z, hz⟩ := e.surjective q
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨b, ?_⟩
      show e (Ideal.Quotient.mk (Ideal.span {y s}) b) = q
      rw [hb, hz]
    · intro b
      simp
  have w358223 : Ψ (y s) = 0 := by
    rw [hΨ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (y s)), map_zero]
  have w800569 : ∀ a : A, Ψ (φ a)
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a) := by
    intro a
    rw [hΨ]
    exact heC a
  have w563723 : ∀ t : ↥(S.erase s), Ψ (y t.1) = MvPolynomial.X t := by
    intro t
    rw [hΨ]
    exact heX t
  have w990265 : (fun t : ↥(S.erase s) => Ψ (y t.1))
      = fun t : ↥(S.erase s) => (MvPolynomial.X t :
        MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m))))) := funext w563723
  have w436213 : RingHom.ker Ψ ≤ P := by
    intro b hb
    have w055743 : Ψ b = 0 := RingHom.mem_ker.mp hb
    rw [hΨ] at w055743
    have hb1 : (Ideal.Quotient.mk (Ideal.span {y s})) b = 0 := by
      apply e.injective
      rw [w055743, map_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr w883883)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb1)
  have w665434 : Ideal.comap Ψ (Ideal.map Ψ P) ≤ P := by
    intro b hb
    obtain ⟨p0, w309611, w503008⟩ :=
      (Ideal.mem_map_iff_of_surjective Ψ w459201).mp (Ideal.mem_comap.mp hb)
    have w777486 : b - p0 ∈ RingHom.ker Ψ := by
      rw [RingHom.mem_ker, map_sub, w503008, sub_self]
    have w182475 : (b - p0) + p0 ∈ P := P.add_mem (w436213 w777486) w309611
    simpa using w182475
  have hPprime : (Ideal.map Ψ P).IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
          ∈ Ideal.map Ψ P := by
        rw [htop]
        exact Submodule.mem_top
      have h2 : (1 : B) ∈ Ideal.comap Ψ (Ideal.map Ψ P) := by
        rw [Ideal.mem_comap, map_one]
        exact h1
      have w730649 : P = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact w665434 h2
      exact Ideal.IsPrime.ne_top ‹P.IsPrime› w730649
    · intro p q hpq
      obtain ⟨b, rfl⟩ := w459201 p
      obtain ⟨b', rfl⟩ := w459201 q
      have hb : b * b' ∈ P := by
        apply w665434
        rw [Ideal.mem_comap, map_mul]
        exact hpq
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hb with h | h
      · exact Or.inl (Ideal.mem_map_of_mem Ψ h)
      · exact Or.inr (Ideal.mem_map_of_mem Ψ h)
  have w159613 : ∀ K : Ideal (MvPolynomial ↥(S.erase s)
      (A ⧸ Ideal.span (x '' (S : Set (Fin m))))),
      K.IsPrime → K ≤ Ideal.map Ψ P → Ideal.map Ψ P ≤ K := by
    intro K hK hle
    have := hK
    have h2 : Ideal.comap Ψ K ≤ P := le_trans (Ideal.comap_mono hle) w665434
    have h3 : y s ∈ Ideal.comap Ψ K := by
      rw [Ideal.mem_comap, w358223]
      exact K.zero_mem
    have h4 := w083501 (Ideal.comap Ψ K) (Ideal.comap_isPrime Ψ K) h2 h3
    exact le_trans (Ideal.map_mono h4) (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hxQ : ∀ i ∈ S, x i ∈ Ideal.comap φ P := by
    intro i hi
    rw [Ideal.mem_comap]
    by_cases h : i = s
    · rw [h, w398641]
      exact w883883
    · rw [hφ i hi h]
      exact Ideal.mul_mem_left _ _ w883883
  have w734215 : ∀ f : ↥(S.erase s) →₀ ℕ, w762553 f ≤ c →
      w856757 x S s c f ∈ Ideal.comap φ P ^ c := by
    intro f hf
    have h1 : x s ^ (c - w762553 f) ∈ Ideal.comap φ P ^ (c - w762553 f) :=
      Ideal.pow_mem_pow (hxQ s hs) _
    have h2 : w880880 (fun t : ↥(S.erase s) => x t.1) f ∈ Ideal.comap φ P ^ w762553 f :=
      w927618 (fun t : ↥(S.erase s) => x t.1) (Ideal.comap φ P)
        (fun t => hxQ t.1 (Finset.mem_of_mem_erase t.2)) f
    have h3 := Ideal.mul_mem_mul h1 h2
    rw [← pow_add, Nat.sub_add_cancel hf] at h3
    exact h3
  intro a ha
  have haM : a ∈ w883188 x S s c :=
    w615785 x S s hs c (w513829 ha)
  have w693895 : a ∈ Submodule.span A
      {b : A | ∃ f : ↥(S.erase s) →₀ ℕ, w762553 f ≤ c ∧ b = w856757 x S s c f} := haM
  obtain ⟨cf, w201757, w763439⟩ := Submodule.mem_span_set.mp w693895
  have hex : ∀ g ∈ cf.support, ∃ f : ↥(S.erase s) →₀ ℕ,
      w762553 f ≤ c ∧ g = w856757 x S s c f := by
    intro g hg
    exact w201757 (Finset.mem_coe.mpr hg)
  choose! w435020 w547617 hfeq using hex
  have hinj : ∀ g ∈ cf.support, ∀ g' ∈ cf.support, w435020 g = w435020 g' → g = g' := by
    intro g hg g' hg' hgg
    have e1 := hfeq g hg
    rw [hgg] at e1
    exact e1.trans (hfeq g' hg').symm
  have hsum : a = ∑ i ∈ cf.support, cf i * i := by
    rw [← w763439]
    simp [Finsupp.sum, smul_eq_mul]
  have ha' : a = ∑ i ∈ cf.support, cf i * w856757 x S s c (w435020 i) := by
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← hfeq i hi]
  have hφa : φ a = y s ^ c *
      ∑ i ∈ cf.support, φ (cf i) * w880880 (fun t : ↥(S.erase s) => y t.1) (w435020 i) := by
    rw [ha', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, w058668 φ x y S s w398641 hφ c (w435020 i) (w547617 i hi)]
    ring
  have w178822 : φ a ∈ Ideal.span {y s ^ c} * J' := w428092 (Ideal.mem_map_of_mem φ ha)
  obtain ⟨j, w018972, w851637⟩ := Ideal.mem_span_singleton_mul.mp w178822
  have w652257 : (∑ i ∈ cf.support, φ (cf i) *
      w880880 (fun t : ↥(S.erase s) => y t.1) (w435020 i)) = j := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hy c)).mp ?_
    rw [← hφa]
    exact w851637.symm
  have w734126 : (∑ i ∈ cf.support, φ (cf i) *
      w880880 (fun t : ↥(S.erase s) => y t.1) (w435020 i)) ∈ P := by
    rw [w652257]
    exact w322790 w018972
  have w266654 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        w880880 (fun t : ↥(S.erase s) => y t.1) (w435020 i))
      = ∑ i ∈ cf.support, MvPolynomial.monomial (w435020 i)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, w800569, w709783, w990265]
    exact w274868 (w435020 i) _
  have hcoeff : ∀ g₀ ∈ cf.support,
      (∑ i ∈ cf.support, MvPolynomial.monomial (w435020 i)
            (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i))).coeff (w435020 g₀)
        = Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g₀) := by
    intro g₀ hg₀
    have w424931 : ∀ g ∈ cf.support, g ≠ g₀ →
        (MvPolynomial.monomial (w435020 g)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g))).coeff (w435020 g₀) = 0 := by
      intro g hg w713276
      have hne' : w435020 g ≠ w435020 g₀ := fun hh => w713276 (hinj g hg g₀ hg₀ hh)
      rw [MvPolynomial.coeff_monomial, if_neg hne']
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem g₀ hg₀ w424931,
      MvPolynomial.coeff_monomial]
    simp
  have w736101 : ∀ g ∈ cf.support, cf g ∈ Ideal.comap φ P := by
    intro g hg
    have h1 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        w880880 (fun t : ↥(S.erase s) => y t.1) (w435020 i)) ∈ Ideal.map Ψ P :=
      Ideal.mem_map_of_mem Ψ w734126
    rw [w266654] at h1
    have h2 := w435816 (Ideal.map Ψ P) w159613 h1 (w435020 g)
    rw [hcoeff g hg] at h2
    have h3 : Ψ (φ (cf g)) ∈ Ideal.map Ψ P := by
      rw [w800569]
      exact h2
    exact Ideal.mem_comap.mpr (w665434 (Ideal.mem_comap.mpr h3))
  rw [ha']
  refine Ideal.sum_mem _ ?_
  intro i hi
  have h3 : (Ideal.comap φ P) ^ (c + 1)
      = (Ideal.comap φ P) * (Ideal.comap φ P) ^ c := by
    rw [pow_succ, mul_comm]
  rw [h3]
  exact Ideal.mul_mem_mul (w736101 i hi) (w734215 (w435020 i) (w547617 i hi))

private theorem w855737 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) :
    Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (hU.primeIdealOf x).asIdeal
      ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) := by
  have := hU.isLocalization_stalk x
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hU.primeIdealOf x).asIdeal a).mpr ha

private theorem w250503 {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (x : ↥U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  constructor
  · intro hx
    exact w644406 I hU x.2 hx
  · intro hx
    rw [w049242, w259104 I (x : X) ⟨U, hU⟩ x.2]
    exact le_trans (Ideal.map_mono hx) (w855737 hU x)

private theorem w010630 {X : Scheme.{u}} (J : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) (n : ℕ)
    (h : J.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal ^ n) :
    ((n : ℕ) : ℕ∞) ≤ w900427 J (x : X) := by
  rw [w159193, w259104 J (x : X) ⟨U, hU⟩ x.2]
  calc Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (J.ideal ⟨U, hU⟩)
      ≤ Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          ((hU.primeIdealOf x).asIdeal ^ n) := Ideal.map_mono h
    _ = (Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          (hU.primeIdealOf x).asIdeal) ^ n := Ideal.map_pow _ _ _
    _ ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) ^ n :=
        Ideal.pow_right_mono (w855737 hU x) n

private theorem w899716 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = q := by
  refine ⟨hU.isoSpec.inv.base q, ?_⟩
  have h0 := congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f.base q) hU.isoSpec.inv_hom_id
  exact h0

theorem w799881 {k : Type u} [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X₁]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hE : w537593 p Z E)
    (π : X₁ ⟶ X) (hπ : w718279 π Z)
    (J : X.IdealSheafData) (c : ℕ)
    (w472461 : ∀ x : X, x ∈ Z.support → w900427 J x = (c : ℕ∞))
    (J' : X₁.IdealSheafData)
    (w592256 : w642662 π Z ^ c * J' = J.comap π)
    (C : Set X₁)
    (w714616 : IsIrreducible C)
    (w535141 : C ⊆ ((w642662 π Z).support : Set X₁))
    (w357194 : ∀ T : Set X₁, IsIrreducible T →
      T ⊆ ((w642662 π Z).support : Set X₁) → C ⊆ T → T = C) :
    ¬ (C ⊆ (J'.support : Set X₁)) := by
  classical
  intro w103892
  have w260515 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    w283135 Z E hE
  have hclosed : IsClosed ((w642662 π Z).support : Set X₁) :=
    (w642662 π Z).support.2
  obtain ⟨ξ, hξ⟩ := w095363 w714616 w535141 w357194 hclosed
  have w353267 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure rfl
  have w813229 : ξ ∈ (w642662 π Z).support := w535141 w353267
  have w743141 : ξ ∈ J'.support := w103892 w353267
  have w023101 : π.base ξ ∈ Z.support := by
    have h1 : ξ ∈ (Z.comap π).support := by
      rw [← w319826 π Z]; exact w813229
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨U, hU, m, cc, S, w453528, w477261⟩ :=
    w418315 p Z (π.base ξ) w023101
  have hZU : w360251 Z U = cc.w230504 S :=
    w171447 hU cc Z S w477261
  have w272338 : ξ ∈ (TopologicalSpace.Opens.map π.base).obj U := w453528
  obtain ⟨s, hs, w485426⟩ := w286857 π cc S hπ hZU ξ w272338
  set B := w966279 π cc S hπ hZU s hs with w332491
  have hV : IsAffineOpen B.domain := w543043 hU hπ hZU hs
  set φ := (π.appLE U B.domain B.w806573).hom with w121837
  set P : Ideal Γ(X₁, B.domain) := (hV.primeIdealOf ⟨ξ, w485426⟩).asIdeal with w799076
  have hPprime : P.IsPrime := (hV.primeIdealOf ⟨ξ, w485426⟩).isPrime
  have w681078 : (w642662 π Z).ideal ⟨B.domain, hV⟩
      = Ideal.span {B.w667821.v724479 s} :=
    w440079 hU hπ hZU hs
  have w883883 : B.w667821.v724479 s ∈ P := by
    have h := (w250503 (w642662 π Z) hV ⟨ξ, w485426⟩).mp w813229
    rw [w681078] at h
    exact h (Ideal.mem_span_singleton_self _)
  have w322790 : J'.ideal ⟨B.domain, hV⟩ ≤ P :=
    (w250503 J' hV ⟨ξ, w485426⟩).mp w743141
  have w398641 : φ (cc.v724479 s) = B.w667821.v724479 s := B.w724764
  have hφ : ∀ i ∈ S, i ≠ s → φ (cc.v724479 i) = B.w667821.v724479 i * B.w667821.v724479 s := by
    intro i hi his
    exact B.w198486 i hi his
  have hy : B.w667821.v724479 s ∈ nonZeroDivisors Γ(X₁, B.domain) :=
    w224341 hV B.w667821 s
  set e0 := w511594 hU hπ hZU hs with he0
  set e : (Γ(X₁, B.domain) ⧸ Ideal.span {B.w667821.v724479 s}) ≃+*
      MvPolynomial ↥(S.erase s)
        (Γ(X, U) ⧸ Ideal.span (cc.v724479 '' (S : Set (Fin m)))) :=
    e0.trans (MvPolynomial.mapEquiv (↥(S.erase s)) (Ideal.quotEquivOfEq w477261)) with w768611
  have heC : ∀ a : Γ(X, U), e (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.v724479 '' (S : Set (Fin m)))) a) := by
    intro a
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}) (φ a))
        = MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
      w617014 hU hπ hZU hs a
    show MvPolynomial.map (Ideal.quotEquivOfEq w477261).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}) (φ a)))
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.v724479 '' (S : Set (Fin m)))) a)
    rw [h1, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Ideal.quotEquivOfEq_mk w477261 a)
  have heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}) (B.w667821.v724479 t.1))
        = MvPolynomial.X t := by
    intro t
    obtain ⟨w082701, htS⟩ := Finset.mem_erase.mp t.2
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}) (B.w667821.v724479 t.1))
        = MvPolynomial.X ⟨t.1, Finset.mem_erase.mpr ⟨w082701, htS⟩⟩ :=
      w127518 hU hπ hZU hs t.1 htS w082701
    show MvPolynomial.map (Ideal.quotEquivOfEq w477261).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}) (B.w667821.v724479 t.1)))
      = MvPolynomial.X t
    rw [h1]
    exact MvPolynomial.map_X _ _
  have w083501 : ∀ Q : Ideal Γ(X₁, B.domain), Q.IsPrime → Q ≤ P → B.w667821.v724479 s ∈ Q → P ≤ Q := by
    intro Q hQ hQP w879846
    have := hQ
    obtain ⟨pt, w167635⟩ := w899716 hV ⟨Q, hQ⟩
    have w536973 : (pt : X₁) ∈ (w642662 π Z).support := by
      rw [w250503 (w642662 π Z) hV pt, w167635, w681078]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr w879846)
    have hcont : Continuous (hV.fromSpec.base) := hV.fromSpec.base.hom.continuous
    have w877342 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ≤ hV.primeIdealOf ⟨ξ, w485426⟩ := hQP
    have hmem : hV.primeIdealOf ⟨ξ, w485426⟩ ∈
        closure ({(⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))} :
          Set (PrimeSpectrum Γ(X₁, B.domain))) :=
      (PrimeSpectrum.le_iff_mem_closure _ _).mp w877342
    have w484438 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, w485426⟩) = ξ :=
      hV.fromSpec_primeIdealOf ⟨ξ, w485426⟩
    have w606310 : hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) = (pt : X₁) := by
      rw [← w167635]
      exact hV.fromSpec_primeIdealOf pt
    have hpre : IsClosed (hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁))) :=
      IsClosed.preimage hcont isClosed_closure
    have w409527 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ∈
        hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁)) := by
      show hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))
        ∈ closure ({(pt : X₁)} : Set X₁)
      rw [w606310]
      exact subset_closure rfl
    have w145499 := closure_minimal (Set.singleton_subset_iff.mpr w409527) hpre hmem
    have h2 : ξ ∈ closure ({(pt : X₁)} : Set X₁) := by
      have h3 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, w485426⟩)
          ∈ closure ({(pt : X₁)} : Set X₁) := w145499
      rwa [w484438] at h3
    have hxx := w295886 w714616 w535141 w357194 hclosed
      hξ w536973 h2
    have w974870 : pt = (⟨ξ, w485426⟩ : ↥(B.domain)) := Subtype.ext hxx
    rw [w974870] at w167635
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal w167635)
  have w250858 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ w185976 J c := by
    intro x hx _
    rw [w995370]
    exact le_of_eq (w472461 x hx).symm
  have w729380 : J.ideal ⟨U, hU⟩ ≤ Ideal.span (cc.v724479 '' (S : Set (Fin m))) ^ c := by
    have h := w684531 p hU cc Z S hZU c J w250858
    rw [w477261] at h
    exact h
  have w428092 : Ideal.map φ (J.ideal ⟨U, hU⟩)
      ≤ Ideal.span {B.w667821.v724479 s ^ c} * J'.ideal ⟨B.domain, hV⟩ := by
    have h1 : (J.comap π).ideal ⟨B.domain, hV⟩ = Ideal.map φ (J.ideal ⟨U, hU⟩) :=
      AlgebraicGeometry.Scheme.IdealSheafData.w513275 J π ⟨U, hU⟩
        ⟨B.domain, hV⟩ B.w806573
    have h2 : ((w642662 π Z) ^ c * J').ideal ⟨B.domain, hV⟩
        = ((w642662 π Z).ideal ⟨B.domain, hV⟩) ^ c * J'.ideal ⟨B.domain, hV⟩ := by
      rw [show ((w642662 π Z) ^ c * J').ideal ⟨B.domain, hV⟩
          = ((w642662 π Z) ^ c).ideal ⟨B.domain, hV⟩ * J'.ideal ⟨B.domain, hV⟩ from rfl,
        AlgebraicGeometry.Scheme.IdealSheafData.ideal_pow]
      rfl
    rw [← h1, ← w592256, h2, w681078, ← Ideal.span_singleton_pow]
  have w471838 := w111976 φ cc.v724479 B.w667821.v724479 S s hs w398641 hφ hy
    e heC heX P w883883 w083501 c (J.ideal ⟨U, hU⟩) w729380 (J'.ideal ⟨B.domain, hV⟩) w322790 w428092
  have w190737 : (Ideal.comap φ P).IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨w189535, w389336⟩ :=
    w899716 hU ⟨Ideal.comap φ P, w190737⟩
  have w064906 : (w189535 : X) ∈ Z.support := by
    rw [w250503 Z hU w189535, w389336, w477261]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    show cc.v724479 i ∈ Ideal.comap φ P
    rw [Ideal.mem_comap]
    by_cases his : i = s
    · subst his
      rw [w398641]
      exact w883883
    · rw [hφ i hiS his]
      exact Ideal.mul_mem_left _ _ w883883
  have horder : ((c + 1 : ℕ) : ℕ∞) ≤ w900427 J (w189535 : X) := by
    refine w010630 J hU w189535 (c + 1) ?_
    rw [w389336]
    exact w471838
  rw [w472461 _ w064906] at horder
  have hcc : c + 1 ≤ c := by exact_mod_cast horder
  omega

end w947660

end
