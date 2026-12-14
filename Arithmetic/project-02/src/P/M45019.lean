module
public import P.M48503
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w842550
open MvPolynomial Pointwise

theorem w777687 (S : w192698) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {w101355 : S.G.v294081 Ω} {ξ : Fin (S.r + 1) → Ω} (w755951 : w101355.v753664 ξ)
    {w327128 : S.G.v294081 C} {η : Fin (S.r + 1) → C} (w611706 : w327128.v753664 η) (w546134 : w309589 C ξ η)
    {H : AddSubgroup (S.G.v294081 S.E)}
    (hH : S.w213036 (w101355 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) w327128) = H)
    (hstab : H ≤ S.w885065 w101355) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : v178736 σ)
    (w739220 : w101355.w662836 σ) (A : Subalgebra S.E Ω) (φ : A →ₐ[S.E] S.E) (w892859 : ∀ l, ξ l ∈ A)
    (w355243 : ∀ l, algebraMap C Ω (η l) ∈ A) {P Q : S.G.v294081 S.E} (hP : P.v753664 fun l => φ ⟨ξ l, w892859 l⟩)
    (hQ : Q.v753664 fun l => φ ⟨algebraMap C Ω (η l), w355243 l⟩) : P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).w662836 σ := by
  classical
  have w030306 : ∀ (t : Fin (S.r + 1) → A) (q : MvPolynomial (Fin (S.r + 1)) S.E),
      aeval (fun l => (t l : Ω)) q = 0 → aeval (fun l => φ (t l)) q = 0 := by
    intro t q hq
    have h2 : A.val (aeval t q) = aeval (fun l => (t l : Ω)) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval t A.val) q
    have h1 : aeval t q = 0 := Subtype.val_injective (by
      change A.val (aeval t q) = A.val 0
      rw [h2, hq, map_zero])
    have h3 : φ (aeval t q) = aeval (fun l => φ (t l)) q := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ) q
    rw [← h3, h1, map_zero]
  have hspec : ∀ {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] (X : S.G.v294081 K) (p : S.G.v294081 S.E)
      (t : Fin (S.r + 1) → K) (s : Fin (S.r + 1) → S.E), X.v753664 t → p.v753664 s →
      (∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval t q = 0 → aeval s q = 0) → X.w440010 S.E p := by
    intro K _ _ _ X p t s hX hp h q e hq h0
    have w348626 : v178736 (fun _ : Unit => q) := fun _ => ⟨e, hq⟩
    have h1 := (hX.w660725 w348626).1 (fun _ => h0) ()
    exact (hp.w660725 w348626).2 (fun _ => h q h1) ()
  obtain ⟨J, w513829, -⟩ := S.w255103 A.val Subtype.val_injective φ
  have hPJ : (w101355, P) ∈ J := (w513829 _ _).2 ⟨fun l => ⟨ξ l, w892859 l⟩, w755951, hP⟩
  have w686241 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) w327128, Q) ∈ J :=
    (w513829 _ _).2 ⟨fun l => ⟨algebraMap C Ω (η l), w355243 l⟩, S.G.w508735 S.homogeneous _ w611706, hQ⟩
  obtain ⟨t, w523957, w152184⟩ := (w513829 _ _).1 (J.sub_mem hPJ w686241)
  refine ⟨?_, fun b hb => ?_⟩
  · have h : P - Q ∈ S.w213036 (w101355 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) w327128) :=
      hspec _ _ _ _ w523957 w152184 fun q hq => w030306 t q hq
    rw [hH] at h
    exact h
  ·
    have w669947 : Q ∈ S.w213036 w101355 := by
      refine hspec _ _ _ _ w755951 hQ fun q hq => w030306 (fun l => ⟨algebraMap C Ω (η l), w355243 l⟩) q ?_
      have h1 : aeval η (map (algebraMap S.E C) q) = 0 := w546134 _ (by rw [aeval_map_algebraMap]; exact hq)
      rw [aeval_map_algebraMap] at h1
      change aeval (algebraMap C Ω ∘ η) q = 0
      rw [aeval_algebraMap_apply, h1, map_zero]
    have hbs : b +ᵥ S.w213036 w101355 = S.w213036 w101355 := AddAction.mem_stabilizer_iff.1 (hstab hb)
    have hQb : Q + b ∈ S.w213036 w101355 := by
      rw [← hbs, add_comm]
      exact Set.vadd_mem_vadd_set w669947
    intro i
    obtain ⟨e, he⟩ := hσ i
    have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact w739220 i)
    rwa [aeval_map_algebraMap] at h

end w387988.w430892.w842550
