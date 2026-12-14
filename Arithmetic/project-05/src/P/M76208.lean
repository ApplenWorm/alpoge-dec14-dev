module
public import P.M98386
public import P.M81211

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119
open w357961.w560388.w846893.w270500 (w405203 w195429 w023259 w682818 w772912)

namespace w867010

section w225906
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem w652207 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) (z : w300491 p ι S) :
    ev K w103486 (fun k => z (φ k)) = (ev K dep z).comp (rename (w405203 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, w695311, w695311]
  rfl

theorem w434257 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K w103486}
    (hQ : Q ∈ w360719 p w103486 K (fun k => ω (φ k)) γ) : rename (w405203 φ h) Q ∈ w360719 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ v957260 p ω _
  rw [w772912]
  exact hQ (mem_support_iff.2 hb)

end w225906

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
theorem w029887 :
    w126839 p K d r m i =
      rename (w405203 (fun y : w667447 r => (y, i)) (w103486 := w049505 r m) (dep := w025609 d r m) fun _ => rfl) :=
  w195429 (p := p) _

theorem w174701 (y : w667447 r) :
    WittVector.map (w126839 p K d r m i).toRingHom (w317477 p (w049505 r m) K y) = w317477 p (w025609 d r m) K (y, i) := by
  rw [w029887]
  exact w023259 _ y

theorem w499121 :
    (WittVector.map (p := p) (w126839 p K d r m i).toRingHom).comp (WittVector.map (p := p) (C : K →+* v129527 K (w049505 r m))) =
      WittVector.map (p := p) (C : K →+* v129527 K (w025609 d r m)) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (w126839 p K d r m i).commutes (x.coeff n)

theorem w778438 (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    w300491.map (w126839 p K d r m i : v129527 K (w049505 r m) →+* v129527 K (w025609 d r m)) (w479220 p K r m (ρ i)) =
      fun j => w247660 p K d r m ρ (j, i) := by
  funext j
  simp only [w300491.map, w479220, w247660]
  rw [eval₂_comp_left]
  have h := w499121 p K d r m i
  simp only [AlgHom.toRingHom_eq_coe] at h
  rw [h]
  congr 1
  funext y
  exact w174701 p K d r m i y

theorem w883460 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    (w635708 p K r m k (ρ i)).map (w126839 p K d r m i).toLinearMap ≤ w402618 p K d r m k ρ := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (w405203 (fun j : Fin 5 => (j, i))
    (w103486 := fun _ : Fin 5 => m + 1) (dep := fun _ : Fin 5 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨w434257 (ω := 1) _ _ hA'.1, w682818 (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [w968919, w778438, w652207 (w103486 := fun _ : Fin 5 => m + 1)
    (dep := fun _ : Fin 5 × Fin d => m + 1) (fun j : Fin 5 => (j, i)) (fun _ => rfl) (w247660 p K d r m ρ),
    AlgHom.comp_apply]

theorem w224726 (f : MvPolynomial (w667447 r) K) :
    w126839 p K d r m i (w199037 p (w049505 r m) K f) = w199037 p (w025609 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (w126839 p K d r m i).comp (w199037 p (w049505 r m) K) =
      (w199037 p (w025609 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w199037, w199037, aeval_X, aeval_X, map_pow,
      ← w174701 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
theorem w140974 (τ : w667447 r → ℝ) (x : ℝ) (Q : v129527 K (w049505 r m)) (hQ : Q ∈ w271546 p (w049505 r m) K τ x) :
    w126839 p K d r m i Q ∈ w271546 p (w025609 d r m) K (fun y => τ y.1) x := by
  rw [w029887]
  exact w682818 (ω := fun y : w667447 r × Fin d => τ y.1) _ hQ

end w867010

open w867010 in
theorem w573113 : w867010 := fun p _ K _ d r m k ρ i =>
  ⟨w883460 p K d r m i k ρ, w224726 p K d r m i,
    fun τ x Q hQ => w140974 p K d r m i τ x Q hQ⟩

end w439130.w000119.w851393
