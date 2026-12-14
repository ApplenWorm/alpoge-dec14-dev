import P.M18148
import P.M76037

set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 Topology

namespace w675311
namespace w774034
variable {N : ℕ} {A B K J J' : Type} [CommRing A] [CommRing B] [Field K] (φ : A →+* B) (ψ : B →+* K)

theorem w862330 (G : J → v288669 N A) : gen (w910061 φ G) = (gen G).map (map φ : v288669 N A →+* v288669 N B) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem w195787 (G : J → v288669 N A) (x : Fin N → K) : w662836 (gen (w910061 φ G)) ψ x ↔ w662836 (gen G) (ψ.comp φ) x := by
  rw [w862330]
  refine and_congr_right' ⟨fun h f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), fun h f m => ?_⟩
  have l : (gen G).map (map φ : v288669 N A →+* v288669 N B) ≤ RingHom.ker (eval₂Hom ψ x) :=
    Ideal.map_le_iff_le_comap.2 fun g q => (eval₂_map φ x ψ g).trans (h g q)
  exact l m

theorem w646946 (G : J → v288669 N A) (x w : Fin N → K) (h : w ∈ v466447 (gen (w910061 φ G)) ψ x) : w ∈ v466447 (gen G) (ψ.comp φ) x := fun f m => by
  have := h (map φ f) ((w862330 φ G).ge (Ideal.mem_map_of_mem _ m))
  simpa only [pderiv_map, eval₂_map] using this

variable {σ : v088177} (P : w689945 σ A)

theorem w362726 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.w910061 φ).v749107 ψ β x i = P.v749107 (ψ.comp φ) β x i :=
  funext fun j => by simp only [w689945.v749107, w689945.w910061, eval₂_map]

theorem w008630 (β : Fin σ.q) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    (P.w910061 φ).v489398 ψ β x w = P.v489398 (ψ.comp φ) β x w := by
  simp only [w689945.v489398, w689945.w910061, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map]

theorem w462212 {G : J → v288669 σ.N A} {G' : J' → v288669 σ.N' A} (h : w039318 G G' P) : w039318 (w910061 φ G) (w910061 φ G') (P.w910061 φ) := by
  refine ⟨fun β => ⟨(h.hom β).1.map φ, (h.hom β).2.1.map φ, fun i => ⟨congrArg (map φ) ((h.hom β).2.2 i).1, fun j => (((h.hom β).2.2 i).2 j).map φ⟩⟩,
    fun K _ ψ x o => ?_⟩
  have e : ∀ β, eval₂ ψ x ((P.w910061 φ).h β) = eval₂ (ψ.comp φ) x (P.h β) := fun β => eval₂_map φ x ψ _
  obtain ⟨a, b⟩ := h.w715738 K (ψ.comp φ) x ((w195787 φ ψ G' x).1 o)
  simp only [e, w362726, w008630, w195787]
  exact ⟨a, fun β n => ⟨(b β n).1, fun β' n' => ⟨((b β n).2 β' n').1, fun w t => ((b β n).2 β' n').2 w fun c => w646946 φ ψ G' x _ (t c)⟩⟩⟩

theorem w204705 {n d a b : ℕ} {G : J → v288669 N A} (h : w128340 n d a b G) : w128340 n d 0 0 G := by
  obtain ⟨e, γ, -, c⟩ := h.2.2
  refine ⟨h.1, h.2.1, 0, fun _ _ => 1, fun _ _ => ?_, fun K _ ψ x n z => ?_⟩
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · obtain ⟨w, -, i, s, -⟩ := c K ψ x n z
    exact ⟨w, 1, i, s, one_ne_zero, fun l S => by simp⟩

theorem w138185 {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : v288669 N A) (α : Fin N →₀ ℕ) : (w106649 D F).coeff α = D (F.coeff α) := by
  simp only [w106649, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

end w774034

theorem w361048 : v119115 → w727392 := by
  intro o p k A J J' _ _ _ _ _ _ U Φ hU hΦ
  have holo : ∀ (N : ℕ) (f : v288669 N A), w577132 U fun y => map (Φ y : A →+* ℂ) f := by
    intro N f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨fun N n d a b G hG => ⟨w774034.w204705 hG, v972529.v220501 o.tow566127 G U (fun y => (Φ y : A →+* ℂ)) hG hU hΦ, fun q δ c y v w573381 => ?_⟩,
    fun σ G G' P h h' hP => ⟨v972529.v220501 o.tow566127 G U (fun y => (Φ y : A →+* ℂ)) h hU hΦ, v972529.v220501 o.tow566127 G' U (fun y => (Φ y : A →+* ℂ)) h' hU hΦ,
      fun β => ⟨holo _ _, holo _ _, fun _ _ => holo _ _⟩, fun y _ => w774034.w462212 _ P hP⟩⟩
  funext j
  ext α
  simp only [w219778, v680926, w910061, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    w774034.w138185, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact w573381 _
  · have h0 : (G j).coeff α = 0 := by
      refine (hG.1 j).coeff_eq_zero fun w795580 => hα ?_
      rw [w276638, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans w795580, Finset.subset_univ _⟩
    simp [h0]

end w675311
