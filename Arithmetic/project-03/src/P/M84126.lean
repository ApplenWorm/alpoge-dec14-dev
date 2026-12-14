module
public import P.M04309
public import Q.M31110

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

theorem w356656 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (n : ℕ) (x y : WittVector p S) (a : Fin n → ℕ) :
    ∏ j : Fin n, (x + y).coeff j ^ a j ∈ Submodule.span K
      {z | ∃ b c : Fin n → ℕ, ∑ i : Fin n, (b i + c i) * p ^ (i : ℕ) = ∑ j : Fin n, a j * p ^ (j : ℕ) ∧
        z = ∏ i : Fin n, x.coeff i ^ b i * y.coeff i ^ c i} := by
  classical
  set w : Fin 2 × Fin n → ℕ := fun v => p ^ (v.2 : ℕ) with hw
  set N : ℕ := ∑ j : Fin n, a j * p ^ (j : ℕ) with hN
  let gen : Fin 2 → WittVector p (MvPolynomial (Fin 2 × Fin n) ℤ) := fun t =>
    WittVector.mk p fun j => if h : j < n then X (t, ⟨j, h⟩) else 0
  have hgen : ∀ (u : Fin 2 × Fin n → ℤ) (s : ℤ), (∀ v, u v = s * (p : ℤ) ^ (v.2 : ℕ)) →
      ∀ (t : Fin 2) (m : ℕ), w548559.w265716 (w548559.w178168 ℤ u) s m (gen t) := by
    intro u s hu t m j _
    simp only [gen, WittVector.coeff_mk]
    split_ifs with h
    · have := w548559.w901833 (R := ℤ) u (t, ⟨j, h⟩)
      rwa [hu] at this
    · exact zero_mem _
  let Q : MvPolynomial (Fin 2 × Fin n) ℤ := ∏ j : Fin n, (gen 0 + gen 1).coeff j ^ a j
  have hQ : ∀ (u : Fin 2 × Fin n → ℤ) (s : ℤ), (∀ v, u v = s * (p : ℤ) ^ (v.2 : ℕ)) →
      Q ∈ (w548559.w178168 ℤ u).F (s * N) := by
    intro u s hu
    have hj : ∀ j : Fin n, (gen 0 + gen 1).coeff j ∈ (w548559.w178168 ℤ u).F (s * (p : ℤ) ^ (j : ℕ)) :=
      fun j => ((hgen u s hu 0 j).add (hgen u s hu 1 j)) j le_rfl
    have := w548559.w560912.v227210 (w548559.w178168 ℤ u) (t := Finset.univ) fun j _ => w548559.w560912.pow _ (hj j) (a j)
    convert this using 2
    rw [hN]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hwt : ∀ m ∈ Q.support, Finsupp.weight w m = N := by
    intro m hm
    have h1 := hQ (fun v => (w v : ℤ)) 1 (fun v => by simp [hw])
    have h2 := hQ (fun v => -(w v : ℤ)) (-1) (fun v => by simp [hw])
    rw [one_mul] at h1
    rw [neg_one_mul] at h2
    exact le_antisymm (w548559.w335715.1 h1 m hm) (w548559.w978790.1 h2 m hm)
  let z : Fin 2 → WittVector p S := ![x, y]
  let g : Fin 2 × Fin n → S := fun v => (z v.1).coeff v.2
  let φ : MvPolynomial (Fin 2 × Fin n) ℤ →+* S := eval₂Hom (Int.castRingHom S) g
  have w428092 : ∀ t, WittVector.truncate n (WittVector.map φ (gen t)) = WittVector.truncate n (z t) := by
    intro t
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    simp [gen, φ, g, i.2]
  have hcoeff : ∀ j : Fin n, (x + y).coeff j = φ ((gen 0 + gen 1).coeff j) := by
    intro j
    have e : WittVector.truncate n (WittVector.map φ (gen 0 + gen 1)) = WittVector.truncate n (x + y) := by
      rw [map_add, map_add, w428092 0, w428092 1, map_add]
      rfl
    have h := congrArg (TruncatedWittVector.coeff j) e
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h.symm
  have w728137 : ∏ j : Fin n, (x + y).coeff j ^ a j = φ Q := by
    simp only [Q, map_prod, map_pow, hcoeff]
  rw [w728137, Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [coe_eval₂Hom, eval₂_monomial, eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (Submodule.subset_span ?_) _
  rw [Set.mem_setOf_eq]
  refine ⟨fun i => m (0, i), fun i => m (1, i), ?_, ?_⟩
  · have e := hwt m hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
      Fin.sum_univ_two] at e
    simp only [smul_eq_mul, hw] at e
    rw [← e]
    simp only [add_mul, Finset.sum_add_distrib]
  · rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fin.prod_univ_two,
      ← Finset.prod_mul_distrib]
    rfl

end w439130.v447140
