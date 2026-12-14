import P.M10078
import P.M95534

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace w675311.W.w492572

variable {N n : ℕ} {A : Type} [CommRing A] {I : Ideal (v288669 N A)}

theorem w431415 {a b e : ℕ} {γ : w915440 N n a A} (h : w487496 n a b e I γ) (k : Type) [Field k] (φ : A →+* k)
    (x : Fin N → k) (h0 : x ≠ 0) (hx : ∀ f ∈ I, eval₂ φ x f = 0) : ∃ w, w012146 (n := n) I φ x w := by
  obtain ⟨w, -, h1, h2, -⟩ := h.2 k φ x h0 hx
  exact ⟨w, h1, h2⟩

theorem w721748 (h : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w, w012146 (n := n) I φ x w) : w487496 n 0 0 0 I fun _ _ => 1 := by
  refine ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun k _ φ x h0 hx => ?_⟩
  obtain ⟨w, h1, h2⟩ := h k φ x h0 hx
  exact ⟨w, 1, h1, h2, one_ne_zero, fun _ _ => by simp⟩

theorem hom {d : ℕ} (h : ∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) (f : v288669 N A) (hf : f ∈ I)
    (m : ℕ) : homogeneousComponent m f ∈ I := by
  classical
  refine (h _).2 fun l => ?_
  obtain ⟨e, he⟩ := (h f).1 hf l
  refine ⟨e, ?_⟩
  let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := A)
  have h1 := Ideal.homogeneous_span (homogeneousSubmodule (Fin N) A) {g | g ∈ I ∧ g.IsHomogeneous d}
    (fun g hg => ⟨d, hg.2⟩) (m + e) he
  erw [decomposition.decompose'_apply] at h1
  rwa [mul_comm, w771673.w378918 f _ (by simpa using (isHomogeneous_X A l).pow e) (Nat.le_add_left e m), Nat.add_sub_cancel,
    mul_comm] at h1

theorem up {d D : ℕ} (hD : d ≤ D) (h : ∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) (f : v288669 N A) :
    f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous D}) f := by
  refine ⟨fun hf l => ?_, fun hf => (h f).2 fun l => ?_⟩
  · obtain ⟨e, he⟩ := (h f).1 hf l
    refine ⟨D - d + e, ?_⟩
    rw [pow_add, mul_assoc]
    refine Submodule.span_induction (p := fun g _ => X l ^ (D - d) * g ∈ Ideal.span {g | g ∈ I ∧ g.IsHomogeneous D})
      (fun g hg => Ideal.subset_span ⟨I.mul_mem_left _ hg.1, ?_⟩) (by simp) (fun g g' _ _ h1 h2 => ?_)
      (fun c g _ h1 => ?_) he
    · have h1 := ((isHomogeneous_X A l).pow (D - d)).mul hg.2
      rwa [one_mul, Nat.sub_add_cancel hD] at h1
    · rw [mul_add]; exact add_mem h1 h2
    · rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ h1
  · obtain ⟨e, he⟩ := hf l
    obtain ⟨e', w681963⟩ := (h _).1 (Ideal.span_le.2 (fun g hg => hg.1) he) l
    exact ⟨e' + e, by rwa [pow_add, mul_assoc]⟩

theorem w563238 (hS : w341306.w711768) (w841755 : w582685) (g : GL (Fin N) A) {k : Type} [Field k] (φ : A →+* k)
    (h : ∃ P : Ideal (v288669 N k), P.IsPrime ∧ (∀ f, f ∈ P ↔ v795985 (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0) :
    ∃ P : Ideal (v288669 N k), P.IsPrime ∧ (∀ f, f ∈ P ↔ v795985 ((move g I).map (map φ)) f) ∧
      ∀ f ∈ P, f.IsHomogeneous 1 → f = 0 := by
  obtain ⟨P, h1, h2, h3⟩ := h
  obtain rfl : P = v609327 (I.map (map φ)) := Ideal.ext h2
  rw [(w841755 N A I g).2.2.2.2.2.1 k φ]
  generalize Matrix.GeneralLinearGroup.map φ g = g'
  generalize I.map (map φ) = M at *
  have hm : ∀ f, f ∈ v609327 (move g' M) ↔ w341306.subst (g'⁻¹).val f ∈ v609327 M := fun f => by
    rw [(w841755 N k M g').2.2.2.1, ← (w841755 N k (v609327 M) g').2.1, (w771673.w462102 hS g' f).1]
  refine ⟨v609327 (move g' M), ⟨fun e => h1.ne_top ?_, fun {f f'} hf => ?_⟩, fun _ => Iff.rfl, fun f hf hh => ?_⟩
  · rw [Ideal.eq_top_iff_one] at e ⊢
    simpa [w341306.subst] using (hm 1).1 e
  · rw [hm, hm]
    exact h1.mem_or_mem (by simpa [w341306.subst] using (hm _).1 hf)
  · rw [← (w771673.w462102 hS g' f).1, h3 _ ((hm f).1 hf) ((hS N k f).2.2.1 _ 1 hh)]
    simp [w341306.subst]

theorem v817012 {B k : Type} [CommRing B] [CommRing k] (ψ : A →+* B) (φ : B →+* k) :
    (I.map (map ψ)).map (map φ) = I.map (map (φ.comp ψ)) := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun f => map_map ψ φ f

theorem w630204 {R : Type} [CommRing R] (P : Ideal (v288669 N R)) [P.IsPrime] : ∃ (L : Type) (_ : Field L) (ψ : R →+* L)
    (x : Fin N → L), ∀ f, eval₂ ψ x f = 0 ↔ f ∈ P := by
  let η : v288669 N R →+* FractionRing (v288669 N R ⧸ P) := (algebraMap (v288669 N R ⧸ P) _).comp (Ideal.Quotient.mk P)
  refine ⟨_, inferInstance, η.comp C, fun i => η (X i), fun f => ?_⟩
  have e : eval₂ (η.comp C) (fun i => η (X i)) f = η f :=
    (eval₂_comp_left η C X f).symm.trans (congrArg η (eval₂_eta f))
  rw [e, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ (IsFractionRing.injective (v288669 N R ⧸ P) _)

theorem v779970 [Nontrivial A] (h : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (v288669 N k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ v795985 (I.map (map φ)) f)) : ∃ (L : Type) (_ : Field L) (ψ : A →+* L) (x : Fin N → L), w662836 I ψ x := by
  obtain ⟨𝔪, w944744⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field 𝔪
  obtain ⟨P, h1, h2⟩ := h (A ⧸ 𝔪) (Ideal.Quotient.mk 𝔪)
  obtain ⟨L, _, ψ, x, hx⟩ := w630204 P
  refine ⟨L, inferInstance, ψ.comp (Ideal.Quotient.mk 𝔪), x, fun h0 => h1.ne_top ?_, fun f hf => ?_⟩
  · refine (Ideal.eq_top_iff_one _).2 ((h2 1).2 fun l => ?_)
    obtain ⟨e, he⟩ := (h2 (X l)).1 ((hx _).1 (by rw [eval₂_X, h0]; rfl)) l
    exact ⟨e + 1, by rwa [mul_one, pow_succ]⟩
  · rw [← eval₂_map]
    exact (hx _).2 ((h2 _).2 (v191352.w654590 _ (Ideal.mem_map_of_mem _ hf)))

theorem le {k : Type} [Field k] {w : Fin (n + 1) → Fin N → k} (h : LinearIndependent k w) : n + 1 ≤ N := by
  simpa using h.fintype_card_le_finrank

end w675311.W.w492572
