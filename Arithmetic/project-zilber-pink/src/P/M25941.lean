import Mathlib
import P.M94191

set_option autoImplicit false
noncomputable section
namespace w581521.w704916
open Matrix MvPolynomial
open w933418 (v088177)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : v088177} {n N : ℕ}

theorem w459534 (P : w544874 A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : w295602 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [w544874.ad, v654344, Matrix.sum_apply, map_sum]

theorem w806116 (L : w148367 N) (ψ : B →+* B') (x : w295602 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem w022896 (ψ : B →+* B') : (w454723 s B).map ψ = w454723 s B' := by
  ext i j; by_cases h : i = j <;> simp [w454723, diagonal_apply, h]

theorem w133674 (L : w148367 N) (g : w427199 N B) (x : w295602 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem w003236 (P : w544874 A s.N n) (φ : A →+* B) (i : Fin s.N) : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
  simp [w544874.ad, v654344, Pi.single_apply]

theorem w898019 {P : w544874 A s.N n} {φ : A →+* B} {g : w427199 s.N B} (hu : IsUnit g)
    (hb : ∀ i, g * (P.c i).map φ = ad s.L B (fun a => g a i) * g) (hd : g * P.ad φ (φ ∘ P.h) = w454723 s B * g) :
    w452882 P φ g := by
  refine ⟨hu, fun x => ?_, hd⟩
  calc g * P.ad φ x = ∑ i, x i • (g * (P.c i).map φ) := by
        simp [w544874.ad, v654344, Matrix.mul_sum, Matrix.mul_smul]
    _ = ∑ i, x i • (ad s.L B (fun a => g a i) * g) := by simp only [hb]
    _ = ad s.L B (g *ᵥ x) * g := by rw [w133674, Finset.sum_mul]; simp [Matrix.smul_mul]

theorem w061120 {P : w544874 A s.N n} {φ : A →+* B} {g : w427199 s.N B} (h : w452882 P φ g) (i : Fin s.N) :
    g * (P.c i).map φ = ad s.L B (fun a => g a i) * g := by
  have e := h.2.1 (Pi.single i 1)
  rw [w003236] at e
  have h2 : g *ᵥ Pi.single i 1 = fun a => g a i := by funext a; simp [mulVec_single]
  rwa [h2] at e

variable (A N) in
abbrev w473675 := MvPolynomial (Fin N × Fin N) A

variable (A N) in
def w978492 : w427199 N (w473675 A N) := Matrix.of fun i j => X (i, j)

variable (P : w544874 A s.N n)

def w173714 : Ideal (w473675 A s.N) := Ideal.span
  ({r | ∃ i a b, r = (w978492 A s.N * (P.c i).map (algebraMap A (w473675 A s.N)) -
      ad s.L (w473675 A s.N) (fun a => w978492 A s.N a i) * w978492 A s.N) a b} ∪
    {r | ∃ a b, r = (w978492 A s.N * P.ad (algebraMap A (w473675 A s.N)) (algebraMap A _ ∘ P.h) - w454723 s (w473675 A s.N) * w978492 A s.N) a b})

abbrev w967794 (w : w473675 A s.N) := Localization.Away (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * w))

def w863218 (w : w473675 A s.N) : w473675 A s.N →+* w967794 P w :=
  (algebraMap (w473675 A s.N ⧸ w173714 P) (w967794 P w)).comp (Ideal.Quotient.mk (w173714 P))

def w286628 (w : w473675 A s.N) : A →+* w967794 P w := (w863218 P w).comp (algebraMap A (w473675 A s.N))

def w072996 (w : w473675 A s.N) : w427199 s.N (w967794 P w) := (w978492 A s.N).map (w863218 P w)

theorem w438760 (f : w473675 A s.N →+* B) (i : Fin s.N) :
    (w978492 A s.N * (P.c i).map (algebraMap A (w473675 A s.N)) - ad s.L (w473675 A s.N) (fun a => w978492 A s.N a i) * w978492 A s.N).map f =
      (w978492 A s.N).map f * (P.c i).map (f.comp (algebraMap A (w473675 A s.N))) -
        ad s.L B (fun a => (w978492 A s.N).map f a i) * (w978492 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, w806116, Matrix.map_map]
  rfl

theorem w062842 (f : w473675 A s.N →+* B) :
    (w978492 A s.N * P.ad (algebraMap A (w473675 A s.N)) (algebraMap A _ ∘ P.h) - w454723 s (w473675 A s.N) * w978492 A s.N).map f =
      (w978492 A s.N).map f * P.ad (f.comp (algebraMap A (w473675 A s.N))) (f.comp (algebraMap A (w473675 A s.N)) ∘ P.h) -
        w454723 s B * (w978492 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, w459534, w022896]
  rfl

theorem w753343 (f : w473675 A s.N →+* B) (hf : w452882 P (f.comp (algebraMap A (w473675 A s.N))) ((w978492 A s.N).map f)) :
    w173714 P ≤ RingHom.ker f := by
  rw [w173714, Ideal.span_le]
  rintro r (⟨i, a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · have hz := w438760 P f i
    rw [w061120 hf i, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e
  · have hz := w062842 P f
    rw [hf.2.2, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e

theorem w745556 (w : w473675 A s.N) : w452882 P (w286628 P w) (w072996 P w) := by
  have hq : ∀ r ∈ w173714 P, w863218 P w r = 0 := fun r hr => by
    simp only [w863218, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hunit : IsUnit (w863218 P w ((w978492 A s.N).det * w)) :=
    IsLocalization.Away.algebraMap_isUnit (S := w967794 P w) (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * w))
  refine w898019 ?_ (fun i => ?_) ?_
  · rw [isUnit_iff_isUnit_det, w072996, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [map_mul (w863218 P w)] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  · have e := w438760 P (w863218 P w) i
    have z : (w978492 A s.N * (P.c i).map (algebraMap A (w473675 A s.N)) - ad s.L (w473675 A s.N) (fun a => w978492 A s.N a i) * w978492 A s.N).map
        (w863218 P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm
  · have e := w062842 P (w863218 P w)
    have z : (w978492 A s.N * P.ad (algebraMap A (w473675 A s.N)) (algebraMap A _ ∘ P.h) - w454723 s (w473675 A s.N) * w978492 A s.N).map
        (w863218 P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inr ⟨a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm

theorem w132660 (w : w473675 A s.N) (y₁ y₂ : w967794 P w →+* B) (h : y₁.comp (w863218 P w) = y₂.comp (w863218 P w)) : y₁ = y₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * w))) ?_
  refine Ideal.Quotient.ringHom_ext ?_
  simpa only [w863218, RingHom.comp_assoc] using h

theorem w255635 (w : w473675 A s.N) (y₁ y₂ : w967794 P w →+* B) (h1 : y₁.comp (w286628 P w) = y₂.comp (w286628 P w))
    (h2 : (w072996 P w).map y₁ = (w072996 P w).map y₂) : y₁ = y₂ := by
  refine w132660 P w y₁ y₂ (MvPolynomial.ringHom_ext (fun a => ?_) (fun w842588 => ?_))
  · have := congrArg (fun f : A →+* B => f a) h1
    simpa [w286628, MvPolynomial.algebraMap_eq] using this
  · have := congrFun (congrFun h2 w842588.1) w842588.2
    simpa [w072996, w978492] using this

theorem w690961 (w : w473675 A s.N) (φ : A →+* B) (g : w427199 s.N B) (hg : w452882 P φ g)
    (hw : IsUnit (MvPolynomial.eval₂Hom φ (fun w842588 : Fin s.N × Fin s.N => g w842588.1 w842588.2) w)) :
    ∃! y : w967794 P w →+* B, y.comp (w286628 P w) = φ ∧ (w072996 P w).map y = g := by
  set ev := MvPolynomial.eval₂Hom φ (fun w842588 : Fin s.N × Fin s.N => g w842588.1 w842588.2) with w000881
  have w991109 : (w978492 A s.N).map ev = g := by ext i j; simp [w978492, ev]
  have w397073 : ev.comp (algebraMap A (w473675 A s.N)) = φ := by ext a; simp [ev, MvPolynomial.algebraMap_eq]
  have hgi : w452882 P (ev.comp (algebraMap A (w473675 A s.N))) ((w978492 A s.N).map ev) := by rw [w991109, w397073]; exact hg
  have w441061 := w753343 P ev hgi
  set w521630 := Ideal.Quotient.lift (w173714 P) ev (fun a ha => (RingHom.mem_ker).1 (w441061 ha)) with w597734
  have hu : IsUnit (w521630 (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * w))) := by
    rw [w597734, Ideal.Quotient.lift_mk, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, w991109]
    exact ((isUnit_iff_isUnit_det _).mp hg.1).mul hw
  set y := IsLocalization.Away.lift (S := w967794 P w) (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * w)) hu with hy
  have w415551 : y.comp (w863218 P w) = ev := by
    ext r
    · simp [y, w863218, w521630, IsLocalization.Away.lift, IsLocalization.lift_eq]
    · simp [y, w863218, w521630, IsLocalization.Away.lift, IsLocalization.lift_eq]
  refine ⟨y, ⟨?_, ?_⟩, fun y' ⟨h1, h2⟩ => w255635 P w y' y ?_ ?_⟩
  · rw [w286628, ← RingHom.comp_assoc, w415551, w397073]
  · rw [w072996, Matrix.map_map, ← RingHom.coe_comp, w415551, w991109]
  · rw [h1, w286628, ← RingHom.comp_assoc, w415551, w397073]
  · rw [h2, w072996, Matrix.map_map, ← RingHom.coe_comp, w415551, w991109]

theorem w173002 {φ : A →+* B} {g : w427199 s.N B} (h : w452882 P φ g) (ψ : B →+* B') :
    w452882 P (ψ.comp φ) (g.map ψ) := by
  refine w898019 (h.1.map (RingHom.mapMatrix ψ)) (fun i => ?_) ?_
  · have e := congrArg (fun M => M.map ψ) (w061120 h i)
    simp only [Matrix.map_mul, w806116, Matrix.map_map] at e
    exact e
  · have e := congrArg (fun M => M.map ψ) h.2.2
    simp only [Matrix.map_mul, w459534, w022896] at e
    simpa [Function.comp_def] using e

theorem w503328 (w : w473675 A s.N) (y : w967794 P w →+* B) (r : w473675 A s.N) :
    MvPolynomial.eval₂Hom (y.comp (w286628 P w)) (fun w842588 : Fin s.N × Fin s.N => (w072996 P w).map y w842588.1 w842588.2) r =
      y (w863218 P w r) := by
  have : MvPolynomial.eval₂Hom (y.comp (w286628 P w)) (fun w842588 : Fin s.N × Fin s.N => (w072996 P w).map y w842588.1 w842588.2) =
      y.comp (w863218 P w) := MvPolynomial.ringHom_ext (fun a => by simp [w286628, MvPolynomial.algebraMap_eq])
    (fun w842588 => by simp [w072996, w978492])
  exact congrArg (fun f : w473675 A s.N →+* B => f r) this

theorem w427005 (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) (h : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  obtain ⟨c', hc'⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hj : b * c - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hc', map_one]
  have w610183 : (b * c - 1) * (b * c - 1) = 0 := by
    have : (b * c - 1) * (b * c - 1) ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hj hj
    rwa [hI, Ideal.mem_bot] at this
  have h1 : b * (c * (1 - (b * c - 1))) = 1 := by linear_combination -w610183
  exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩

theorem w680340 (hW : w317263) (P : w544874 A s.N s.m) (w112801 : P.v364617) (w : w473675 A s.N) (h2 : IsUnit (2 : w967794 P w))
    (hk : IsUnit (w825663 s.L (w967794 P w)).det) : (w286628 P w).FormallySmooth := by
  letI := (w286628 P w).toAlgebra
  show Algebra.FormallySmooth A (w967794 P w)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have w876090 : (f : w967794 P w →+* B ⧸ I).comp (w286628 P w) = (Ideal.Quotient.mk I).comp (algebraMap A B) := by
    ext a
    have := f.commutes a
    simp only [RingHom.algebraMap_toAlgebra] at this
    simp [this, Ideal.Quotient.algebraMap_eq]
  set gb := (w072996 P w).map (f : w967794 P w →+* B ⧸ I) with hgb
  have w270644 : w452882 P ((Ideal.Quotient.mk I).comp (algebraMap A B)) gb := by
    rw [← w876090]; exact w173002 P (w745556 P w) _
  set g : w427199 s.N B := fun i j => (Ideal.Quotient.mk_surjective (gb i j)).choose with hg
  have w435969 : g.map (Ideal.Quotient.mk I) = gb := by
    ext i j; exact (Ideal.Quotient.mk_surjective (gb i j)).choose_spec
  have w916552 : w265173 s B := by
    constructor
    · refine w427005 I hI _ ?_
      have := h2.map (f : w967794 P w →+* B ⧸ I)
      have e : (f : w967794 P w →+* B ⧸ I) 2 = Ideal.Quotient.mk I 2 := by rw [map_ofNat, map_ofNat]
      rwa [e] at this
    · refine w427005 I hI _ ?_
      have := hk.map (f : w967794 P w →+* B ⧸ I)
      rw [RingHom.map_det] at this ⊢
      have e1 : (RingHom.mapMatrix (f : w967794 P w →+* B ⧸ I)) (w825663 s.L (w967794 P w)) = w825663 s.L (B ⧸ I) := by
        ext i j; simp [w825663]
      have e2 : (RingHom.mapMatrix (Ideal.Quotient.mk I)) (w825663 s.L B) = w825663 s.L (B ⧸ I) := by
        ext i j; simp [w825663]
      rwa [e1, ← e2] at this
  have w743437 : I * I = ⊥ := by rw [← pow_two]; exact hI
  obtain ⟨g', w328426, w198044⟩ := hW s A B P (algebraMap A B) w112801 w916552 I g w743437 (by rw [w435969]; exact w270644)
  have w762236 : g'.map (Ideal.Quotient.mk I) = gb := by
    rw [← w435969]; ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (w198044 i j)
  have hw : IsUnit (MvPolynomial.eval₂Hom (algebraMap A B) (fun w842588 : Fin s.N × Fin s.N => g' w842588.1 w842588.2) w) := by
    refine w427005 I hI _ ?_
    have e : Ideal.Quotient.mk I (MvPolynomial.eval₂Hom (algebraMap A B) (fun w842588 : Fin s.N × Fin s.N => g' w842588.1 w842588.2) w) =
        (f : w967794 P w →+* B ⧸ I) (w863218 P w w) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, ← w503328 P w (f : w967794 P w →+* B ⧸ I) w,
        MvPolynomial.coe_eval₂Hom, w876090]
      congr 1
      funext w842588
      simp only [Function.comp_apply]
      rw [← hgb, ← w762236, Matrix.map_apply]
    rw [e]
    refine IsUnit.map _ ?_
    have hu := IsLocalization.Away.algebraMap_isUnit (S := w967794 P w)
      (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * w))
    have : w863218 P w ((w978492 A s.N).det * w) = w863218 P w (w978492 A s.N).det * w863218 P w w := map_mul _ _ _
    exact isUnit_of_mul_isUnit_right (this ▸ hu)
  obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := w690961 P w (algebraMap A B) g' w328426 hw
  have hcomm : ∀ a, y (algebraMap A (w967794 P w) a) = algebraMap A B a := fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun h : A →+* B => h a) hy1
  let y' : w967794 P w →ₐ[A] B := { toRingHom := y, commutes' := hcomm }
  refine ⟨y', ?_⟩
  apply AlgHom.coe_ringHom_injective
  refine w255635 P w _ _ ?_ ?_
  · rw [w876090]; ext a
    have := congrArg (fun h : A →+* B => h a) hy1
    simp only [RingHom.comp_apply] at this
    show Ideal.Quotient.mk I (y (w286628 P w a)) = Ideal.Quotient.mk I (algebraMap A B a)
    rw [this]
  · rw [← hgb, ← w762236, ← hy2, Matrix.map_map]
    rfl

theorem w508198 : (w173714 P).FG := by
  refine Submodule.fg_span (Set.Finite.union ?_ ?_)
  · have : {r | ∃ i a b, r = (w978492 A s.N * (P.c i).map (algebraMap A (w473675 A s.N)) -
        ad s.L (w473675 A s.N) (fun a => w978492 A s.N a i) * w978492 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N × Fin s.N => (w978492 A s.N * (P.c t.1).map (algebraMap A (w473675 A s.N)) -
          ad s.L (w473675 A s.N) (fun a => w978492 A s.N a t.1) * w978492 A s.N) t.2.1 t.2.2) := by
      ext r; constructor
      · rintro ⟨i, a, b, rfl⟩; exact ⟨(i, a, b), rfl⟩
      · rintro ⟨⟨i, a, b⟩, rfl⟩; exact ⟨i, a, b, rfl⟩
    rw [this]; exact Set.finite_range _
  · have : {r | ∃ a b, r = (w978492 A s.N * P.ad (algebraMap A (w473675 A s.N)) (algebraMap A (w473675 A s.N) ∘ P.h) -
        w454723 s (w473675 A s.N) * w978492 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N => (w978492 A s.N * P.ad (algebraMap A (w473675 A s.N))
          (algebraMap A (w473675 A s.N) ∘ P.h) - w454723 s (w473675 A s.N) * w978492 A s.N) t.1 t.2) := by
      ext r; constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    rw [this]; exact Set.finite_range _

theorem w695195 (w : w473675 A s.N) : (w286628 P w).FinitePresentation := by
  refine RingHom.FinitePresentation.comp ?_ (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine RingHom.FinitePresentation.comp ?_
    (RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact w508198 P))
  exact RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * w)))

theorem w293354 (hW : w317263) (P : w544874 A s.N s.m) (w112801 : P.v364617) (u : w473675 A s.N) (N₀ : ℕ)
    (hN : (w825663 s.L ℤ).det ∣ (N₀ : ℤ)) (h2 : 2 ∣ N₀) : (w286628 P (C (N₀ : A) * u)).Smooth := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := w967794 P (C (N₀ : A) * u))
    (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * (C (N₀ : A) * u)))
  have e : algebraMap _ (w967794 P (C (N₀ : A) * u)) (Ideal.Quotient.mk (w173714 P) ((w978492 A s.N).det * (C (N₀ : A) * u)))
      = w863218 P _ (w978492 A s.N).det * ((N₀ : w967794 P (C (N₀ : A) * u)) * w863218 P _ u) := by
    rw [← RingHom.comp_apply, ← w863218, map_mul (w863218 P _), map_mul (w863218 P _),
      map_natCast (C : A →+* w473675 A s.N) N₀, map_natCast (w863218 P _) N₀]
  rw [e] at hu
  have hN' : IsUnit (N₀ : w967794 P (C (N₀ : A) * u)) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu)
  rw [RingHom.smooth_def]
  refine ⟨w680340 hW P w112801 _ ?_ ?_, w695195 P _⟩
  · refine isUnit_of_dvd_unit ?_ hN'
    have := Nat.cast_dvd_cast (α := w967794 P (C (N₀ : A) * u)) h2
    simpa using this
  · have w568829 : w825663 s.L (w967794 P (C (N₀ : A) * u)) = (Int.castRingHom _).mapMatrix (w825663 s.L ℤ) := by
      ext i j; simp [w825663]
    rw [w568829, ← RingHom.map_det]
    refine isUnit_of_dvd_unit ?_ hN'
    have := map_dvd (Int.castRingHom (w967794 P (C (N₀ : A) * u))) hN
    simpa using this

end

theorem w924235 {R : Type} [CommRing R] [IsReduced R] [hft : Algebra.FiniteType ℤ R]
    (htf : ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0) (r : R) (h : ∀ y : R →+* ℂ, y r = 0) : r = 0 := by
  classical
  by_contra hr
  let M : Submonoid R := Submonoid.powers r ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom R)
  have h0 : (0 : R) ∉ M := by
    intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := Submonoid.mem_sup.mp hm
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨n, hn, rfl⟩ := hb
    have e : ((n : ℤ) : R) * r ^ k = 0 := by rw [mul_comm]; simpa using hab
    exact hr (IsNilpotent.eq_zero ⟨k, htf n _ (nonZeroDivisors.ne_zero hn) e⟩)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap R T 0 = algebraMap R T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : R →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap R T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap R T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : R) : R) ∈ M := fun n hn =>
    Submonoid.mem_sup_right ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra w143865
    have hu := hunit _ (hint n (by exact_mod_cast w143865))
    have : y₀ ((n : ℤ) : R) = 0 := by simpa using hn
    exact hu.ne_zero this
  have hr' : IsUnit (y₀ r) := hunit r (Submonoid.mem_sup_left (Submonoid.mem_powers r))
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨insert (y₀ r)⁻¹ (s.image y₀), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(insert (y₀ r)⁻¹ (s.image y₀)) : Set (T ⧸ m))
    have hR : ∀ a : R, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    have hinv : (y₀ r)⁻¹ ∈ S := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨b, hb, c, hc, rfl⟩ := Submonoid.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := hb
    obtain ⟨n, hn, rfl⟩ := hc
    have w143865 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have w286368 : y₀ ((n : ℤ) : R) = ((n : ℚ) : T ⧸ m) := by simp
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) =
        y₀ a * ((y₀ r)⁻¹) ^ k * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      have hu2 : y₀ (r ^ k * Int.castRingHom R n) ≠ 0 := (hunit _ hx).ne_zero
      have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) *
          y₀ (r ^ k * Int.castRingHom R n) = y₀ a := by
        show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap R T _) = Ideal.Quotient.mk m (algebraMap R T a)
        rw [← map_mul]
        congr 1
        exact IsLocalization.mk'_spec T a ⟨_, hx⟩
      have hyr : y₀ r ≠ 0 := hr'.ne_zero
      have w941284 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
        have := (hunit _ (hint n w143865)).ne_zero
        simpa using this
      rw [← key]
      simp only [map_mul, map_pow, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast]
      field_simp
      rw [map_intCast, one_div, inv_pow]
      field_simp
    rw [e]
    exact S.mul_mem (S.mul_mem (hR a) (S.pow_mem hinv k)) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have := h ((ι : T ⧸ m →+* ℂ).comp y₀)
  rw [RingHom.comp_apply] at this
  exact (hr'.map (ι : T ⧸ m →+* ℂ)).ne_zero this

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : v088177} {n N : ℕ}

def w454641 (g : w427199 N B) : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B :=
  eval₂Hom (C : B →+* MvPolynomial (Fin N) B) (g.map C *ᵥ X)

theorem w332343 (a b : w427199 N B) (F : MvPolynomial (Fin N) B) :
    w454641 b (w454641 a F) = w454641 (a * b) F := by
  have : (w454641 b).comp (w454641 a) = w454641 (a * b) := by
    unfold w454641
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact congrArg (fun f : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B => f F) this

theorem w521709 (F : MvPolynomial (Fin N) B) : w454641 (1 : w427199 N B) F = F := by
  unfold w454641
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  have : eval₂Hom (C : B →+* MvPolynomial (Fin N) B) X = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  rw [this]; rfl

theorem w538306 (g : w427199 N B) (Q : MvPolynomial (Fin N) ℤ) :
    w582664 (Int.castRingHom B) g Q = w454641 g (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold w582664 w454641
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem w882801 (g : w427199 N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (w582664 (Int.castRingHom B) g Q) = w582664 (Int.castRingHom B') (g.map ψ) Q := by
  unfold w582664
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem w982262 (g : w427199 N B) (F : MvPolynomial (Fin N) B) (ψ : B →+* B') :
    MvPolynomial.map ψ (w454641 g F) = w454641 (g.map ψ) (MvPolynomial.map ψ F) := by
  unfold w454641
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    MvPolynomial.map_comp_C]
  congr 1
  funext i; simp [mulVec, dotProduct, map_sum]

theorem w576421 (g : w427199 N B) (hg : IsUnit g) (ψ : B →+* B') : (g⁻¹).map ψ = (g.map ψ)⁻¹ := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero ψ) (map_one ψ)]

variable (P : w544874 A s.N n)

def w079134 (φ : A →+* B) (g : w427199 s.N B) (Q : MvPolynomial (Fin s.N) ℤ) : MvPolynomial (Fin s.N) B :=
  w454641 g⁻¹ (MvPolynomial.map φ (P.τ Q)) - MvPolynomial.map (Int.castRingHom B) Q

theorem w299587 (φ : A →+* B) (g : w427199 s.N B) (hg : IsUnit g) (Q) (ψ : B →+* B') :
    MvPolynomial.map ψ (w079134 P φ g Q) = w079134 P (ψ.comp φ) (g.map ψ) Q := by
  rw [w079134, w079134, map_sub, w982262, w576421 g hg, MvPolynomial.map_map, MvPolynomial.map_map,
    show ψ.comp (Int.castRingHom B) = Int.castRingHom B' from RingHom.ext_int _ _]

theorem w753807 {φ : A →+* B} {g : w427199 s.N B} (hg : IsUnit g) {Q : MvPolynomial (Fin s.N) ℤ} :
    w079134 P φ g Q = 0 ↔ w582664 (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q) := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  rw [w079134, sub_eq_zero, w538306]
  constructor
  · intro h
    rw [← h, w332343, nonsing_inv_mul _ hd, w521709]
  · intro h
    rw [← h, w332343, mul_nonsing_inv _ hd, w521709]

theorem w295600 {φ : A →+* B} {g g' : w427199 s.N B} (hg : w452882 P φ g) (hg' : w452882 P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_⟩
  set v := g'⁻¹ *ᵥ y with w573381
  have hy : y = g' *ᵥ v := by rw [w573381, mulVec_mulVec, e2, one_mulVec]
  have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
    rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
  rw [k', ← mulVec_mulVec, ← w573381]
  calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
    _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]

theorem w395298 (a b : w427199 N B) (Q : MvPolynomial (Fin N) ℤ) :
    w582664 (Int.castRingHom B) (a * b) Q = w454641 b (w582664 (Int.castRingHom B) a Q) := by
  rw [w538306, w538306, w332343]

def w153021 (δ : w427199 N ℚ) (Q : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℚ :=
  w582664 (Int.castRingHom ℚ) δ Q - MvPolynomial.map (Int.castRingHom ℚ) Q

theorem w965568 {l : ℕ} (H : w692049.w555103 s.N l) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (hL : s.L = H.L)
    (hinv : v601406 H 𝒬) (S : Finset (w427199 s.N ℚ))
    (hS : ∀ g, w581521.Lie.v298013 H.L g → ∃ δ ∈ S, ∃ k ∈ w476069.G H ⊤ ⊤, g = k * w933418.v083616 δ)
    (ε : A →+* ℂ) (g : w427199 s.N ℂ) (hg : w452882 P ε g) (hε : ∃ g', v463352 P 𝒬 ε g') :
    ∃ δ ∈ S, ∀ Q ∈ 𝒬, w079134 P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (w153021 δ Q) := by
  obtain ⟨g', hg'⟩ := hε
  obtain ⟨⟨c, hc⟩, -, -⟩ := hinv
  have w705839 : w476069.v364617 c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos c).ne')⟩
  obtain ⟨hu, ha⟩ := w295600 P hg'.1 hg
  obtain ⟨δ, hδ, k, hk, hak⟩ := hS (g' * g⁻¹) ⟨hu, by rw [← hL]; exact ha⟩
  obtain ⟨-, w699658⟩ := (hc ℂ w705839 k).1.1 hk
  refine ⟨δ, hδ, fun Q hQ => ?_⟩
  rw [w079134, ← hg'.2 Q hQ, w538306, w332343, ← w538306, hak, w395298, w699658 Q hQ, ← w538306,
    w153021, map_sub, w882801, MvPolynomial.map_map,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  rfl

theorem w255779 {R₁ : Type} [CommRing R₁] [IsReduced R₁] [Algebra.FiniteType ℤ R₁]
    (htf : ∀ (m : ℤ) (r : R₁), m ≠ 0 → (m : R₁) * r = 0 → r = 0) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ))
    (ι : A →+* R₁) (g : w427199 s.N R₁) (hg : IsUnit g) (S : Finset (w427199 s.N ℚ))
    (w107972 : ∀ y : R₁ →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬, w079134 P (y.comp ι) (g.map y) Q =
      MvPolynomial.map (Rat.castHom ℂ) (w153021 δ Q))
    (Q : MvPolynomial (Fin s.N) ℤ) (hQ : Q ∈ 𝒬) (m : Fin s.N →₀ ℕ) :
    ∏ v ∈ S.image (fun δ => (w153021 δ Q).coeff m),
      ((v.den : R₁) * (w079134 P ι g Q).coeff m - (v.num : R₁)) = 0 := by
  refine w924235 htf _ fun y => ?_
  obtain ⟨δ, hδ, hy⟩ := w107972 y
  have hc : y ((w079134 P ι g Q).coeff m) = (((w153021 δ Q).coeff m : ℚ) : ℂ) := by
    have e1 := congrArg (fun p => p.coeff m) (w299587 P ι g hg Q y)
    simp only [MvPolynomial.coeff_map] at e1
    rw [e1, hy Q hQ, MvPolynomial.coeff_map]
    all_goals simp
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ hδ) ?_
  rw [map_sub, map_mul, map_natCast, map_intCast, hc]
  have hd : (((w153021 δ Q).coeff m).den : ℂ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  rw [Rat.cast_def]
  have h3 : (((w153021 δ Q).coeff m).den : ℂ) * ((((w153021 δ Q).coeff m).num : ℂ) / (((w153021 δ Q).coeff m).den : ℂ)) =
      (((w153021 δ Q).coeff m).num : ℂ) := by field_simp
  rw [h3, sub_self]

end

section
variable {A : Type} [CommRing A] {s : v088177}

theorem w057691 (hR : w931662) [IsDomain A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) : IsReduced R := by
  letI := ι.toAlgebra
  exact hR A R hs

theorem w727308 [Algebra.FiniteType ℤ A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.FinitePresentation) :
    Algebra.FiniteType ℤ R := by
  letI := ι.toAlgebra
  haveI : Algebra.FinitePresentation A R := hs
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem w822501 [IsDomain A] [CharZero A] [IsNoetherianRing A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) :
    ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0 := by
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hs
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  intro m r hm h
  have w934791 : (m : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) w934791
  apply hreg
  simp only [Algebra.smul_def, map_intCast, smul_zero, mul_zero]
  exact h

theorem w643284 (hW : w317263) (hR : w931662) {l : ℕ} (H : w692049.w555103 s.N l) (μ : Fin l → ℤ)
    (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : w544874 A s.N s.m) (sh : w681938 s H μ 𝒬) (ok : P.v364617) (hC : ∀ ε : A →+* ℂ, ∃ g, v463352 P 𝒬 ε g) :
    ∃ (N₁ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : w427199 s.N R), 0 < N₁ ∧ ι.Smooth ∧ v463352 P 𝒬 ι g₀ ∧
      ∀ (k : Type) [Field k] (x : A →+* k), (N₁ : k) ≠ 0 → ∀ g, v463352 P 𝒬 x g →
        ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨hL, w592180, -⟩ := sh.w739279
  have hinv := sh.inv
  obtain ⟨-, ⟨S, hS⟩, -⟩ := sh.inv
  have hdk : (w825663 s.L ℤ).det ≠ 0 := by
    have h := w592180.w825663
    rw [← hL] at h
    intro h0; apply h
    have : w825663 s.L ℚ = (Int.castRingHom ℚ).mapMatrix (w825663 s.L ℤ) := by ext i j; simp [w825663]
    rw [this, ← RingHom.map_det, h0, map_zero]
  set W : Finset ℚ := (𝒬 ×ˢ S).biUnion (fun p => (w153021 p.2 p.1).coeffs) with w591657
  set N₁ : ℕ := 2 * (w825663 s.L ℤ).det.natAbs * ∏ v ∈ W, v.num.natAbs with hN₁
  have w339715 : ∀ v ∈ W, v ≠ 0 := fun v w573381 => by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp w573381
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hp
    exact MvPolynomial.mem_support_iff.mp hm
  have w556946 : 0 < N₁ := Nat.mul_pos (Nat.mul_pos two_pos (Int.natAbs_pos.mpr hdk))
    (Finset.prod_pos fun v w573381 => Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (w339715 v w573381)))
  have w215671 : (w825663 s.L ℤ).det ∣ (N₁ : ℤ) := by
    rw [hN₁]; push_cast
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by simp : (w825663 s.L ℤ).det ∣ |(w825663 s.L ℤ).det|) _) _
  have w287166 : 2 ∣ N₁ := by rw [hN₁, mul_assoc]; exact Dvd.intro _ rfl
  have w559370 := w293354 hW P ok 1 N₁ w215671 w287166
  haveI : IsReduced (w967794 P (C (N₁ : A) * 1)) := w057691 hR _ w559370
  have w703557 := w727308 _ (RingHom.smooth_def.mp w559370).2
  haveI : Algebra.FiniteType ℤ (w967794 P (C (N₁ : A) * 1)) := by
    convert w703557
    exact Subsingleton.elim _ _
  have htf := w822501 _ w559370
  have hg₁ : IsUnit (w072996 P (C (N₁ : A) * 1)) := (w745556 P _).1
  have w107972 : ∀ y : w967794 P (C (N₁ : A) * 1) →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬,
      w079134 P (y.comp (w286628 P _)) ((w072996 P _).map y) Q = MvPolynomial.map (Rat.castHom ℂ) (w153021 δ Q) :=
    fun y => w965568 P H 𝒬 hL hinv S hS _ _ (w173002 P (w745556 P _) y) (hC _)
  have hF := w255779 P htf 𝒬 (w286628 P _) (w072996 P _) hg₁ S w107972
  set R₁ := w967794 P (C (N₁ : A) * 1) with hR₁
  set ι₁ := w286628 P (C (N₁ : A) * 1) with hι₁
  set g₁ := w072996 P (C (N₁ : A) * 1) with w395444
  set U : R₁ := ∏ Q ∈ 𝒬, ∏ m ∈ (w079134 P ι₁ g₁ Q).support,
    ∏ v ∈ (S.image (fun δ => (w153021 δ Q).coeff m)).erase 0, ((v.den : R₁) * (w079134 P ι₁ g₁ Q).coeff m - (v.num : R₁))
    with w119769
  have hU : IsUnit (algebraMap R₁ (Localization.Away U) U) := IsLocalization.Away.algebraMap_isUnit U
  have w157548 : ∀ Q ∈ 𝒬, ∀ m ∈ (w079134 P ι₁ g₁ Q).support, IsUnit (algebraMap R₁ (Localization.Away U)
      (∏ v ∈ (S.image (fun δ => (w153021 δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (w079134 P ι₁ g₁ Q).coeff m - (v.num : R₁)))) := fun Q hQ m hm =>
    isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem (fun m => ∏ v ∈ (S.image (fun δ => (w153021 δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (w079134 P ι₁ g₁ Q).coeff m - (v.num : R₁))) hm).trans
      (Finset.dvd_prod_of_mem (fun Q => ∏ m ∈ (w079134 P ι₁ g₁ Q).support,
        ∏ v ∈ (S.image (fun δ => (w153021 δ Q).coeff m)).erase 0,
          ((v.den : R₁) * (w079134 P ι₁ g₁ Q).coeff m - (v.num : R₁))) hQ))) hU
  have hc0 : ∀ Q ∈ 𝒬, ∀ m, algebraMap R₁ (Localization.Away U) ((w079134 P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    by_cases hm : m ∈ (w079134 P ι₁ g₁ Q).support
    · have w133356 := hF Q hQ m
      have hu := w157548 Q hQ m hm
      by_cases h0 : (0 : ℚ) ∈ S.image (fun δ => (w153021 δ Q).coeff m)
      · rw [← Finset.mul_prod_erase _ _ h0] at w133356
        have e0 : (((0 : ℚ).den : R₁) * (w079134 P ι₁ g₁ Q).coeff m - ((0 : ℚ).num : R₁)) =
            (w079134 P ι₁ g₁ Q).coeff m := by simp
        rw [e0] at w133356
        have := congrArg (algebraMap R₁ (Localization.Away U)) w133356
        rw [map_mul (algebraMap R₁ (Localization.Away U)), map_zero (algebraMap R₁ (Localization.Away U))] at this
        exact hu.mul_left_eq_zero.mp this
      · rw [Finset.erase_eq_of_notMem h0] at hu
        have := congrArg (algebraMap R₁ (Localization.Away U)) w133356
        rw [map_zero (algebraMap R₁ (Localization.Away U))] at this
        rw [this] at hu
        haveI : Subsingleton (Localization.Away U) := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
        exact Subsingleton.elim _ _
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero (algebraMap R₁ (Localization.Away U))]
  have w511274 : IsUnit (g₁.map (algebraMap R₁ (Localization.Away U))) := hg₁.map (RingHom.mapMatrix _)
  have w040647 : v463352 P 𝒬 ((algebraMap R₁ (Localization.Away U)).comp ι₁) (g₁.map (algebraMap R₁ (Localization.Away U))) := by
    refine ⟨w173002 P (w745556 P _) _, fun Q hQ => ?_⟩
    rw [← w753807 P w511274, ← w299587 P ι₁ g₁ hg₁ Q]
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact hc0 Q hQ m
  have w697396 : ((algebraMap R₁ (Localization.Away U)).comp ι₁).Smooth :=
    RingHom.Smooth.comp w559370 ((RingHom.smooth_algebraMap (R := R₁) (S := Localization.Away U)).mpr
      (Algebra.Smooth.of_isLocalization_Away U))
  refine ⟨N₁, Localization.Away U, inferInstance, (algebraMap R₁ (Localization.Away U)).comp ι₁,
    g₁.map (algebraMap R₁ (Localization.Away U)), w556946, w697396, w040647, ?_⟩
  intro k _ x hN g hg
  have hw : IsUnit (MvPolynomial.eval₂Hom x (fun w842588 : Fin s.N × Fin s.N => g w842588.1 w842588.2) (C (N₁ : A) * 1)) := by
    have e : MvPolynomial.eval₂Hom x (fun w842588 : Fin s.N × Fin s.N => g w842588.1 w842588.2) (C (N₁ : A) * 1) = (N₁ : k) := by
      simp
    rw [e]
    exact isUnit_iff_ne_zero.mpr hN
  obtain ⟨y₁, ⟨hy1, hy2⟩, w003997⟩ := w690961 P _ x g hg.1 hw
  have w647932 : ∀ Q ∈ 𝒬, ∀ m, y₁ ((w079134 P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    have e1 := congrArg (fun p => p.coeff m) (w299587 P ι₁ g₁ hg₁ Q y₁)
    simp only [MvPolynomial.coeff_map] at e1
    have e2 : y₁.comp ι₁ = x := hy1
    have w694113 : g₁.map y₁ = g := hy2
    rw [e1, e2, w694113, (w753807 P hg.1.1).mpr (hg.2 Q hQ)]
    all_goals simp
  have hyU : IsUnit (y₁ U) := by
    rw [isUnit_iff_ne_zero, w119769, map_prod y₁, Finset.prod_ne_zero_iff]
    intro Q hQ
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro m hm
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro v w573381
    rw [map_sub y₁, map_mul y₁, map_natCast y₁, map_intCast y₁, w647932 Q hQ m, mul_zero, zero_sub, neg_ne_zero]
    obtain ⟨w961853, w012497⟩ := Finset.mem_erase.mp w573381
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp w012497
    have w002246 : (w153021 δ Q).coeff m ∈ W :=
      Finset.mem_biUnion.mpr ⟨(Q, δ), Finset.mem_product.mpr ⟨hQ, hδ⟩, MvPolynomial.coeff_mem_coeffs _ w961853⟩
    intro h0
    apply hN
    have hd : ((w153021 δ Q).coeff m).num.natAbs ∣ N₁ := by
      rw [hN₁]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ w002246) _
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul]
    have : ((((w153021 δ Q).coeff m).num.natAbs : ℕ) : k) = 0 := by
      rw [← Int.cast_natCast]
      rcases Int.natAbs_eq ((w153021 δ Q).coeff m).num with e | e
      · rw [← e]; exact h0
      · rw [show ((((w153021 δ Q).coeff m).num.natAbs : ℕ) : ℤ) = -((w153021 δ Q).coeff m).num by omega, Int.cast_neg, h0,
          neg_zero]
    rw [this, zero_mul]
  have hy₂ : (IsLocalization.Away.lift U hyU).comp (algebraMap R₁ (Localization.Away U)) = y₁ :=
    IsLocalization.Away.lift_comp U hyU
  refine ⟨IsLocalization.Away.lift U hyU, ⟨?_, ?_⟩, fun y ⟨h1, h2⟩ => ?_⟩
  · rw [← RingHom.comp_assoc, hy₂, hy1]
  · rw [Matrix.map_map, ← RingHom.coe_comp, hy₂, hy2]
  · apply IsLocalization.ringHom_ext (Submonoid.powers U)
    rw [hy₂]
    refine w003997 _ ⟨?_, ?_⟩
    · rw [RingHom.comp_assoc]; exact h1
    · rw [RingHom.coe_comp, ← Matrix.map_map]; exact h2

end

theorem w959692 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : v088177} {n : ℕ} {P : w544874 A s.N n}
    {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : w427199 s.N B}
    (h : v463352 P 𝒬 φ g) (ψ : B →+* B') : v463352 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨w173002 P h.1 ψ, fun Q hQ => ?_⟩
  rw [← w882801, h.2 Q hQ, MvPolynomial.map_map]

theorem w523794 {A : Type} [CommRing A] [IsDomain A] [CharZero A] [hft : Algebra.FiniteType ℤ A] (J : Ideal A)
    (w513829 : ∀ n : ℤ, n ≠ 0 → (n : A) ∉ J) : ∃ ε : A →+* ℂ, J ≤ RingHom.ker ε := by
  classical
  let M : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  let T := Localization M
  have w031074 : J.map (algebraMap A T) ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ J.map (algebraMap A T) := htop ▸ Submodule.mem_top
    obtain ⟨⟨j, t⟩, w268762⟩ := (IsLocalization.mem_map_algebraMap_iff M T).mp h1
    rw [one_mul] at w268762
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp w268762
    obtain ⟨n, hn, hnt⟩ := Submonoid.mem_map.mp t.2
    obtain ⟨n', hn', hnc⟩ := Submonoid.mem_map.mp c.2
    have hc0 : (c : A) ≠ 0 := by
      rw [← hnc]; exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn')
    have w271128 : (t : A) = j := mul_left_cancel₀ hc0 hc
    apply w513829 n (nonZeroDivisors.ne_zero hn)
    have e : ((n : ℤ) : A) = j := by rw [← w271128, ← hnt]; rfl
    rw [e]; exact j.2
  obtain ⟨m, hm, w812727⟩ := Ideal.exists_le_maximal _ w031074
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : A →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap A T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap A T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : A) : A) ∈ M := fun n hn =>
    Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra w143865
    have hu := hunit _ (hint n (by exact_mod_cast w143865))
    have : y₀ ((n : ℤ) : A) = 0 := by simpa using hn
    exact hu.ne_zero this
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨s.image y₀, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(s.image y₀) : Set (T ⧸ m))
    have hR : ∀ a : A, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set A) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hx
    have w143865 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) *
        y₀ (Int.castRingHom A n) = y₀ a := by
      show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap A T _) = Ideal.Quotient.mk m (algebraMap A T a)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T a ⟨_, hx⟩
    have w941284 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
      have := (hunit _ (hint n w143865)).ne_zero
      simpa using this
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) =
        y₀ a * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      rw [← key]
      simp only [map_mul, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast, map_intCast]
      field_simp
    rw [e]
    exact S.mul_mem (hR a) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ m →+* ℂ).comp y₀, fun j hj => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply]
  have : y₀ j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (w812727 (Ideal.mem_map_of_mem _ hj))
  rw [this, map_zero]

def w444680 : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] [IsAlgClosed k] [Algebra A R],
  Algebra.FiniteType A R → ∀ (x : A →+* k) (q : Ideal R), q.IsPrime → q.comap (algebraMap A R) = RingHom.ker x →
    ∃ y : R →+* k, y.comp (algebraMap A R) = x

theorem w180772 (hW : w317263) (hR : w931662) (hP : w444680) : w804198 := by
  intro s l H μ 𝒬 A _ _ _ _ P sh ok hC
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N₁, R, _, ι, g₀, hN₁, w387345, hiso, huniq⟩ := w643284 hW hR H μ 𝒬 P sh ok hC
  have hlift : ∀ ε : A →+* ℂ, ∃ y : R →+* ℂ, y.comp ι = ε := fun ε => by
    obtain ⟨g, hg⟩ := hC ε
    obtain ⟨y, ⟨h1, -⟩, -⟩ := huniq ℂ ε (by exact_mod_cast hN₁.ne') g hg
    exact ⟨y, h1⟩
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := w387345
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap A R)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  set Z := (Set.range (PrimeSpectrum.comap (algebraMap A R)))ᶜ with w508491
  have w512847 : IsClosed Z := hopen.isOpen_range.isClosed_compl
  set J := PrimeSpectrum.vanishingIdeal Z with w094489
  have w781847 : PrimeSpectrum.zeroLocus (J : Set A) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, w512847.closure_eq]
  have w513829 : ∃ n : ℤ, n ≠ 0 ∧ (n : A) ∈ J := by
    by_contra w713276
    push_neg at w713276
    obtain ⟨ε, hε⟩ := w523794 J w713276
    obtain ⟨y, hy⟩ := hlift ε
    have hmem : (⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩ : PrimeSpectrum A) ∈ Z := by
      rw [← w781847, PrimeSpectrum.mem_zeroLocus]; exact hε
    apply hmem
    refine ⟨⟨RingHom.ker y, RingHom.ker_isPrime y⟩, ?_⟩
    ext a
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, RingHom.algebraMap_toAlgebra]
    rw [← hy, RingHom.comp_apply]
  obtain ⟨M₀, w140021, w481482⟩ := w513829
  refine ⟨N₁ * M₀.natAbs, R, inferInstance, ι, g₀, Nat.mul_pos hN₁ (Int.natAbs_pos.mpr w140021), w387345, hiso, ?_⟩
  intro k _ x hN
  have hN1 : (N₁ : k) ≠ 0 := fun h => hN (by rw [Nat.cast_mul, h, zero_mul])
  have hM : (M₀ : k) ≠ 0 := by
    intro h
    apply hN
    rw [Nat.cast_mul, ← Int.cast_natCast (M₀.natAbs)]
    rcases Int.natAbs_eq M₀ with e | e
    · rw [← e, h, mul_zero]
    · rw [show ((M₀.natAbs : ℕ) : ℤ) = -M₀ by omega, Int.cast_neg, h, neg_zero, mul_zero]
  refine ⟨fun hac => ?_, fun g hg => huniq k x hN1 g hg⟩
  have hp : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A) ∉ Z := by
    rw [← w781847, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    have := hsub w481482
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_intCast] at this
    exact hM this
  obtain ⟨q, hq⟩ := not_not.mp hp
  have hq' : q.asIdeal.comap (algebraMap A R) = RingHom.ker x := by
    have := congrArg PrimeSpectrum.asIdeal hq
    simpa using this
  obtain ⟨y, hy⟩ := hP A R k inferInstance x q.asIdeal q.2 hq'
  refine ⟨g₀.map y, ?_⟩
  have hy' : y.comp ι = x := hy
  rw [← hy']
  exact w959692 hiso y

theorem w846611 : w444680 := by
  intro A R k _ _ _ _ _ hft x q hq w255491
  classical
  haveI := hq
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  let π : A →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap A R)
  have hπ : ∀ a, π a = 0 ↔ x a = 0 := fun a => by
    rw [← RingHom.mem_ker (f := x), ← w255491, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  let M : Submonoid (R ⧸ q) := (RingHom.ker x).primeCompl.map π
  have h0 : (0 : R ⧸ q) ∉ M := by
    intro hm
    obtain ⟨a, ha, h⟩ := Submonoid.mem_map.mp hm
    exact ha ((hπ a).mp h)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap (R ⧸ q) T 0 = algebraMap (R ⧸ q) T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨n, hn⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ n) := Ideal.Quotient.field n
  let y₀ : R ⧸ q →+* T ⧸ n := (Ideal.Quotient.mk n).comp (algebraMap (R ⧸ q) T)
  have hunit : ∀ z ∈ M, IsUnit (y₀ z) := fun z hz => by
    show IsUnit ((Ideal.Quotient.mk n) (algebraMap (R ⧸ q) T z))
    exact (IsLocalization.map_units T (⟨z, hz⟩ : M)).map (Ideal.Quotient.mk n)
  let e : A ⧸ RingHom.ker x →+* T ⧸ n := Ideal.Quotient.lift (RingHom.ker x) (y₀.comp π) (fun a ha => by
    have : π a = 0 := (hπ a).mpr (RingHom.mem_ker.mp ha)
    simp [this])
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    by_contra w713276
    have ha : a ∉ RingHom.ker x := fun h => w713276 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hu := hunit (π a) (Submonoid.mem_map.mpr ⟨a, ha, rfl⟩)
    exact hu.ne_zero hz
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := (IsFractionRing.lift he).toAlgebra
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) k := (IsFractionRing.lift (RingHom.kerLift_injective x)).toAlgebra
  have w076856 : ∀ a, y₀ (π a) = algebraMap (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
      (algebraMap (A ⧸ RingHom.ker x) (FractionRing (A ⧸ RingHom.ker x)) (Ideal.Quotient.mk _ a)) := fun a => by
    rw [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    refine ⟨⟨s.image (y₀.comp (Ideal.Quotient.mk q)), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin (FractionRing (A ⧸ RingHom.ker x))
      (↑(s.image (y₀.comp (Ideal.Quotient.mk q))) : Set (T ⧸ n))
    have hE : ∀ a : A, y₀ (π a) ∈ S := fun a => by rw [w076856]; exact S.algebraMap_mem _
    have hR : ∀ r : R, y₀ (Ideal.Quotient.mk q r) ∈ S := by
      intro r
      have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
      induction hr using Algebra.adjoin_induction with
      | mem r hr => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
      | algebraMap a => exact hE a
      | add r t _ _ hr ht => simpa using S.add_mem hr ht
      | mul r t _ _ hr ht => simpa using S.mul_mem hr ht
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨d, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hu := hunit m hm
    have key : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) * y₀ m =
        y₀ (Ideal.Quotient.mk q r) := by
      show Ideal.Quotient.mk n _ * Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _) =
        Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T _ ⟨m, hm⟩
    have hinv : (y₀ m)⁻¹ ∈ S := by
      obtain ⟨a, -, rfl⟩ := Submonoid.mem_map.mp hm
      rw [w076856, ← map_inv₀]
      exact S.algebraMap_mem _
    have e2 : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) =
        y₀ (Ideal.Quotient.mk q r) * (y₀ m)⁻¹ := by
      rw [← key, mul_assoc, mul_inv_cancel₀ hu.ne_zero, mul_one]
    rw [e2]
    exact S.mul_mem (hR r) hinv
  haveI : Module.Finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Algebra.IsAlgebraic (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    Algebra.IsAlgebraic.of_finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Module.IsTorsionFree (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    first
      | exact DivisionSemiring.to_moduleIsTorsionFree
      | exact Module.DivisionSemiring.to_moduleIsTorsionFree
      | exact (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
      | exact (Algebra.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
  let ι : T ⧸ n →ₐ[FractionRing (A ⧸ RingHom.ker x)] k := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ n →+* k).comp (y₀.comp (Ideal.Quotient.mk q)), ?_⟩
  ext a
  show ι (y₀ (π a)) = x a
  rw [w076856, ι.commutes, RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
  rfl

theorem w254020 (hW : w317263) (hR : w931662) : w804198 := w180772 hW hR w846611

end w581521.w704916
