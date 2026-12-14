import P.M22223
import P.M52822
import P.M09985
import P.M06321
import P.M12838
import P.M35897
import P.M80944
import P.M47392
import P.M95344
import P.M50845
import P.M01538
import P.M17814
import P.M23113

noncomputable section

namespace w439130.w402975

open Polynomial IntermediateField Module V V.w618655 w387988.w897473

theorem w213923 : w057554.w040873 :=
  have h := w562601 w165410 v394382 (w836144 v394382)
  w057554.w932223 h.2 fun k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩ => by
    have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
    exact (h.1 k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w508246 [CharZero k] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    [Algebra k L] (h : w030724 k K) {ι : Type} [Fintype ι] (x : ι → K) (i₀ : ι) (hx : Transcendental k (x i₀))
    (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : ι → F | w440010 x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) : 2 ≤ w236986 k K := by
  by_contra! lt
  obtain ⟨𝓑, hB, -⟩ := w165410 k K h _ hx
  have := w057554.w932223.w741593 h _ hx
  have : CharZero k⟮x i₀⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨u, hu⟩ := Field.exists_primitive_element k⟮x i₀⟯ K
  have int : IsIntegral k⟮x i₀⟯ u := Algebra.IsIntegral.isIntegral u
  obtain ⟨G, -, deg, root⟩ := w854409 hx int
  have hG : w887255 G (x i₀) u := ⟨hx, by rw [← adjoin_simple_adjoin_simple, hu, restrictScalars_top], root,
    deg ▸ minpoly.natDegree_pos int, by rw [deg, ← adjoin.finrank int, hu, finrank_top']⟩
  obtain ⟨E, _, _, _, _, emb, hE, adj, lin, w107538⟩ := w097847 k K L h
  obtain ⟨D, D₁, D₂⟩ := w107538 0 𝓑.D
  have hGE := w772305.w717149 emb lin hE adj D (fun c => by rw [D₁]; simp) 𝓑.D D₂ (hB ▸ 𝓑.w308399) hG
  obtain ⟨Γ, hΓ⟩ := w843312.w384414 (w830669 w165410 v394382) (w836144 v394382) v738330
    w843312.v791119 k K G _ u h hG
  let z : v294081 k L := ⟨⊤, (algebraMap k L).comp (⊤ : Subring k).subtype⟩
  have eq : w236986 L E = w236986 k K := hΓ L z ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩ E _ _
    (by rw [w772305.w698637 z fun c => by simp [v294081.val, z]]; exact hGE)
  have val : ∀ H : MvPolynomial ι ℤ, MvPolynomial.aeval (fun i => emb (x i)) H = emb (MvPolynomial.aeval x H) :=
    fun H => (MvPolynomial.comp_aeval_apply x emb.toRingHom.toIntAlgHom H).symm
  obtain ⟨F, hF, inf⟩ := v896483 (w213923 L E hE (show w236986 L E ≤ 1 by omega) (w990081 hE))
    (fun i => emb (x i)) i₀ hGE.transcendental ρ (by rw [val]; simpa using hρ)
  have : NumberField F := @NumberField.mk F _ _ hF
  exact inf ((fin F).subset fun z hz => ⟨fun H hH => hz.1 H (by rw [val, hH, map_zero]), hz.2⟩)

theorem w634746 : w266270 := by
  intro k K _ _ _ _ _ ι _ x i ρ hC ht hρ fin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) := Algebra.IsAlgebraic.trans ℚ k _
  obtain ⟨𝓑, hB, -⟩ := w165410 k K hC _ ht
  obtain ⟨s₁, s₂, h⟩ := w437526.w583003 (w836144 v394382) 𝓑
    (w508246 (AlgebraicClosure k) hC x i ht ρ hρ fin)
  rw [← hB]
  exact ⟨𝓑.D, s₁, s₂, 𝓑.w308399, h⟩

end w439130.w402975
