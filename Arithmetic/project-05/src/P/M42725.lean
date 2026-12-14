module
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open MvPolynomial Pointwise

theorem w152779 (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) {w101355 w801913 : S.G.v294081 Ω} {ξ η : Fin (S.r + 1) → Ω} (w755951 : w101355.v753664 ξ)
    (hQW : w801913.v753664 η) (w892859 : ∀ l, ξ l ∈ A) (w355243 : ∀ l, η l ∈ A) {H : AddSubgroup (S.G.v294081 S.E)}
    (hH : S.w213036 (w101355 - w801913) = H) (hstab : H ≤ S.w885065 w101355) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : v178736 σ) (w739220 : w101355.w662836 σ) {P Q : S.G.v294081 S.E}
    (hP : P.v753664 fun l => φ ⟨ξ l, w892859 l⟩) (hQ : Q.v753664 fun l => φ ⟨η l, w355243 l⟩) :
    P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).w662836 σ := by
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
  have w686241 : (w801913, Q) ∈ J := (w513829 _ _).2 ⟨fun l => ⟨η l, w355243 l⟩, hQW, hQ⟩
  obtain ⟨t, w523957, w152184⟩ := (w513829 _ _).1 (J.sub_mem hPJ w686241)
  have hPQ : P - Q ∈ H := by
    have h : P - Q ∈ S.w213036 (w101355 - w801913) := hspec _ _ _ _ w523957 w152184 fun q hq => w030306 t q hq
    rwa [hH] at h
  refine ⟨hPQ, fun b hb => ?_⟩
  have w972230 : P ∈ S.w213036 w101355 :=
    hspec _ _ _ _ w755951 hP fun q hq => w030306 (fun l => ⟨ξ l, w892859 l⟩) q hq
  have hc : b - (P - Q) ∈ H := H.sub_mem hb hPQ
  have hbs : (b - (P - Q)) +ᵥ S.w213036 w101355 = S.w213036 w101355 := AddAction.mem_stabilizer_iff.1 (hstab hc)
  have hQb : Q + b ∈ S.w213036 w101355 := by
    have h : b - (P - Q) + P = Q + b := by abel
    rw [← hbs, ← h]
    exact Set.vadd_mem_vadd_set w972230
  intro i
  obtain ⟨e, he⟩ := hσ i
  have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact w739220 i)
  rwa [aeval_map_algebraMap] at h

end w387988.w430892.w736963
