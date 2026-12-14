import P.M25056
import P.M66836

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V.w618655
open Fintype (card)

namespace w805625

variable {τ Ψ : Type} [Fintype Ψ]

def w149695 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem w572795 {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem w081013 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (w149695 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [w149695, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g :=
      fun f => (w408800.v483322.w450958.w663916 h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [w572795, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem w221640 {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : v992012 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change w408800.v483322.w450958.w526300 _ ≤ _
    rw [w408800.v483322.w450958.w289370]
    simpa using Nat.one_le_two_pow

theorem w037989 {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : v992012 e num)
    (hd : v992012 e den)
    (hk : k ≤ g) : v992012 (g * e) (num ^ k * den ^ (g - k)) := by
  have := w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w266155 hn k)
      (w408800.v483322.w450958.w266155 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem w567050 {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, v992012 G (T a)) :
    v992012 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change w408800.v483322.w450958.w526300 _ ≤ _
    have w220495 : ∀ a ∈ s, w408800.v483322.w450958.w526300 (C (c a) * T a) ≤ (c a).natAbs * 2 ^
        G := fun a ha => by
      refine (w408800.v483322.w450958.w748342 _ _).trans ?_
      rw [C_apply, w408800.v483322.w450958.w289370]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc w408800.v483322.w450958.w526300 (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^
          G :=
          (w408800.v483322.w450958.w856059 _ _).trans (Finset.sum_le_sum w220495)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem w317928 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, v992012 e (num f) ∧ v992012 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : v992012 g h) :
    v992012 (g + (g + card Ψ * (g * e))) (w149695 g num den h) := by
  refine w567050 h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    w408800.v483322.w450958.w248387 (w221640 hh.1 ha) ?_
  have := w408800.v483322.w450958.w524220 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      w037989 (hnd f).1 (hnd f).2 ((w408800.v483322.w450958.w663916 h
          ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end w805625

theorem w444820 : w805625 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw w596255 h hh h0
  have hK := w805625.w081013 num den hh.1 y q fun f => (hy f).2
  have hS := w805625.w081013 num den hh.1 w q' fun f => (hw f).2
  have hB : v992012 (2 * (g + 1) * (card Ψ * e + 1)) (w805625.w149695 g num den h) :=
    w408800.v483322.w450958.w586498
        (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (w805625.w317928 num den hnd hh)
  have h1 := w596255 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end w403962.w820376.v477383
