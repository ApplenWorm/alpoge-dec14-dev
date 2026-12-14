module
public import P.M81822

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w010874

theorem w705692 (S : w192698) (hC : w366495) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.v079265 o ζ) (Φ : S.ω.w126505 o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (w543378 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {L : Type} [Field L] [Algebra S.k L] (x : Fin (S.r + 1) → L) (hx : S.ω.w402805 b x)
    (D : Derivation S.k L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.v080867 a b x D * aeval x (d a l) := by
  obtain ⟨K₀, _, _, _, _, Z, -, w512847⟩ := w192698.w976134 hC S hgen
  let Ω := AlgebraicClosure L
  let w508956 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := w508956.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (w508956.commutes c).symm
  obtain ⟨D₁, w731726⟩ := w671996.w924966 (E := S.k) (C := L) (K := Ω) D
  have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
    w671996.w787316 D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
  obtain ⟨w231642, w838659⟩ := w671996.w141057 (E := S.k) (C := S.E) (K := Ω) D₁ hE
  have hc : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap L Ω (x m)) p = algebraMap L Ω (aeval x p) := fun p =>
    w883088.w075495 (IsScalarTower.toAlgHom S.k L Ω) x p
  have w535796 : S.ω.w402805 b fun m => algebraMap L Ω (x m) :=
    ⟨hx.1, show algebraMap L Ω (x b) = 1 by rw [hx.2.1, map_one], fun i => by rw [hc, hx.2.2 i, map_zero]⟩
  have key := w123264 S hgen Φ hb w543378 d hd w512847 _ w535796 w231642 l
  apply (algebraMap L Ω).injective
  rw [← w731726, ← w838659, key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [w473788.v080867, map_mul, map_sum, hc, w838659, w731726]

end w010874

theorem w063549 : w010874 := by
  intro hC w647901 k _ _ r ι ρ hρ ω G w217862 w005232 K _ _ o ζ hgen b hb
  classical
  by_cases w543378 : ζ b = 0
  · refine ⟨fun _ _ => 0, fun L _ _ x hx D l => absurd ?_ (one_ne_zero (α := L))⟩
    obtain ⟨P, hP⟩ := w473788.v294081.w345183 (ω := ω) hρ hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
    have h0 := hgen.2.2 L P (X b) 1 (isHomogeneous_X k b) (by simp [w543378])
    obtain ⟨u, -, hxu⟩ := (w473788.v294081.w627354 P).w317189 hP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact this
  obtain ⟨Φ⟩ := w647901 k r ι ρ hρ ω G w217862 w005232 K o ζ hgen
  have hreg := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hreg
  choose h hh using hreg
  obtain ⟨lam, w605702⟩ := w010874.w004575 Φ.independent
  refine ⟨fun a l => ∑ j, C (lam a j) * h j l, fun L _ _ x hx D l => ?_⟩
  have hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
      Φ.D i (ζ l / ζ b) := by
    intro i l
    have e1 : ∀ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
        ∑ j, algebraMap k K (Φ.e i a * lam a j) * aeval (fun m => ζ m / ζ b) (h j l) := fun a => by
      simp only [map_sum, map_mul, aeval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, w605702]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp)]
    rw [if_pos rfl, map_one, one_mul, hh]
  exact w010874.w705692
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := w217862, closed := w005232,
      E := AlgebraicClosure k } hC hgen Φ hb w543378 _ hd x hx D l

end w387988.w430892
